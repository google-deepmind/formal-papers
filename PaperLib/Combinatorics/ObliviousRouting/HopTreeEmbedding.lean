/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ObliviousRouting.HopConstrained

import PaperLib.Combinatorics.ObliviousRouting.HopPaddedTree
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Haeupler–Hershkowitz–Zuzic Hop-Constrained Partial Tree Embedding Theorem

This module provides base cases, hypothesis-sharpness counterexamples, an unconditional proof under
standard Lean axioms of the Haeupler–Hershkowitz–Zuzic hop-constrained partial tree embedding
theorem (`SimpleGraph.haeuplerHershkowitzZuzic_partialEmbeddingDistrib`), and its standard
specializations:

## Main declarations

* Base cases:
  `SimpleGraph.exists_pure_hopPartialEmbeddingDistrib_completeGraph_fin_two`,
  `SimpleGraph.exists_pure_hopPartialEmbeddingDistrib_completeGraph_unit`.
* Hypothesis-sharpness counterexamples and `K_3` threshold:
  `SimpleGraph.not_exists_hopPartialEmbeddingDistrib_bot_fin_two`,
  `SimpleGraph.not_exists_hopPartialEmbeddingDistrib_top_fin_three_eps_zero_beta_lt_two`,
  `SimpleGraph.exists_pure_hopPartialEmbeddingDistrib_top_fin_three_beta_one`.
* Main theorem (under standard Lean axioms):
  `SimpleGraph.haeuplerHershkowitzZuzic_partialEmbeddingDistrib`.
* Specializations:
  `SimpleGraph.haeuplerHershkowitzZuzic_partialEmbeddingDistrib_one`,
  `SimpleGraph.haeuplerHershkowitzZuzic_partialEmbeddingDistrib_expected_walk_weight`,
  `SimpleGraph.haeuplerHershkowitzZuzic_partialTreeEmbedding_expected_walk_weight`,
  `SimpleGraph.haeuplerHershkowitzZuzic_partialEmbeddingDistrib_unit`.

## References

* Mohsen Ghaffari, Bernhard Haeupler, Goran Zuzic, *Hop-Constrained Oblivious Routing*,
  arXiv:2011.10446 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped BigOperators ENNReal

namespace SimpleGraph

universe u

section Helpers

private lemma ofWeightedSpanningTree_glueWalk_length {V : Type*} {G T0 : SimpleGraph V}
    (hT : T0.IsTree) (hle : T0 ≤ G) (w : Sym2 V → ℝ)
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {u v : (WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle w hw).vertices}
    (q : (WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle w hw).tree.Walk u v) :
    ((WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle w hw).glueWalk q).length =
      q.length := by
  induction q with
  | nil => simp
  | cons hadj _ ih =>
    rw [PartialTreeEmbedding.glueWalk_cons, Walk.length_append, Walk.length_cons, ih]
    have hel : ((WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle w hw).edgePath
        hadj).length = 1 := rfl
    omega

private lemma ofWeightedSpanningTree_weight_const_one {V : Type*} {G T0 : SimpleGraph V}
    (hT : T0.IsTree) (hle : T0 ≤ G) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ (1 : ℝ)) :
    ∀ {u v : (WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle (fun _ ↦ 1) hw).vertices}
      (q : (WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle (fun _ ↦ 1) hw).tree.Walk
        u v),
      q.weight (fun a b ↦
        (WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle (fun _ ↦ 1) hw).treeWeight
          s(a, b)) = (q.length : ℝ)
  | _, _, Walk.nil => by simp
  | u', _, Walk.cons (v := w') _ q' => by
    have h1 : (WeightedPartialTreeEmbedding.ofWeightedSpanningTree hT hle (fun _ ↦ 1)
        hw).treeWeight s(u', w') = 1 := rfl
    rw [Walk.weight_cons, h1, ofWeightedSpanningTree_weight_const_one hT hle hw q',
      Walk.length_cons, Nat.cast_succ, add_comm]

private lemma walk_weight_const_one {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]

private lemma pure_indicator_tsum_toReal_eq_one {α : Type*} (T : α) {S : Set α} (hT : T ∈ S) :
    (∑' T' : α, S.indicator (PMF.pure T) T').toReal = 1 := by
  classical
  rw [tsum_eq_single T (fun _ hne ↦ by simp [Set.indicator_apply, hne])]
  simp [hT]

private lemma pure_pairDist_summable_tsum {V : Type*} {G : SimpleGraph V}
    (T : G.WeightedPartialTreeEmbedding) (u v : V) :
    Summable (fun T' : G.WeightedPartialTreeEmbedding ↦
      ((PMF.pure T) T').toReal * T'.pairDist u v) ∧
    (∑' T' : G.WeightedPartialTreeEmbedding,
      ((PMF.pure T) T').toReal * T'.pairDist u v) = T.pairDist u v := by
  classical
  have hne : ∀ T' ≠ T, ((PMF.pure T) T').toReal * T'.pairDist u v = 0 := fun _ h ↦ by simp [h]
  refine ⟨summable_of_ne_finset_zero (s := {T}) fun T' hT' ↦ hne T' (by simpa using hT'), ?_⟩
  rw [tsum_eq_single T hne]; simp

private lemma length_le_glueWalk_length {V : Type*} {G : SimpleGraph V}
    (T : G.PartialTreeEmbedding) :
    ∀ {u v : T.vertices} (q : T.tree.Walk u v), q.length ≤ (T.glueWalk q).length
  | _, _, Walk.nil => le_rfl
  | _, _, Walk.cons hadj q => by
    rw [PartialTreeEmbedding.glueWalk_cons, Walk.length_append, Walk.length_cons]
    have hpos : 1 ≤ (T.edgePath hadj).length :=
      Nat.pos_of_ne_zero fun hz ↦ hadj.ne (Subtype.ext (Walk.eq_of_length_eq_zero hz))
    have ih := length_le_glueWalk_length T q
    omega

private lemma adj_of_walk_length_eq_one {α : Type*} {H : SimpleGraph α}
    {x y : α} (p : H.Walk x y) (hp : p.length = 1) : H.Adj x y := by
  cases p with
  | nil => simp at hp
  | cons hadj q => cases q with | nil => exact hadj | cons _ _ => simp at hp

private lemma pmf_map_indicator_tsum {α β : Type*} (μ : PMF α) (φ : α → β) (S : Set β) :
    ∑' b : β, S.indicator (μ.map φ) b = ∑' a : α, (φ ⁻¹' S).indicator μ a := by
  classical
  have h1 : ∀ b : β, S.indicator (μ.map φ) b =
      ∑' a : α, if b = φ a then (φ ⁻¹' S).indicator μ a else 0 := fun b ↦ by
    by_cases hb : b ∈ S
    · simp only [Set.indicator_of_mem hb, PMF.map_apply]
      exact tsum_congr fun a ↦ by split_ifs with h <;> simp_all
    · simp only [Set.indicator_of_notMem hb]
      exact (tsum_eq_zero_iff.mpr fun a ↦ by split_ifs with h <;> simp_all).symm
  simp_rw [h1]; rw [tsum_comm]
  exact tsum_congr fun a ↦ by rw [tsum_eq_single (φ a) (fun _ hb ↦ by simp [hb])]; simp

private lemma pmf_map_expected_nonneg {α β : Type*} (μ : PMF α) (φ : α → β) (g : β → ℝ)
    (hg : ∀ b : β, 0 ≤ g b) (hs : Summable (fun a : α ↦ (μ a).toReal * g (φ a))) :
    Summable (fun b : β ↦ ((μ.map φ) b).toReal * g b) ∧
      ∑' b : β, ((μ.map φ) b).toReal * g b = ∑' a : α, (μ a).toReal * g (φ a) := by
  classical
  have hI : ∑' a : α, μ a * ENNReal.ofReal (g (φ a)) =
      ENNReal.ofReal (∑' a : α, (μ a).toReal * g (φ a)) := by
    simp_rw [fun a ↦ (by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (μ.apply_ne_top a)] :
      μ a * ENNReal.ofReal (g (φ a)) = ENNReal.ofReal ((μ a).toReal * g (φ a)))]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg (φ a))) hs).symm
  have hJ : ∑' b : β, (μ.map φ) b * ENNReal.ofReal (g b) =
      ∑' a : α, μ a * ENNReal.ofReal (g (φ a)) := by
    have h1 : ∀ b : β, (μ.map φ) b * ENNReal.ofReal (g b) =
        ∑' a : α, if b = φ a then μ a * ENNReal.ofReal (g (φ a)) else 0 := fun b ↦ by
      rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun a ↦ by split_ifs with h <;> simp_all
    simp_rw [h1]; rw [tsum_comm]
    exact tsum_congr fun a ↦ by rw [tsum_eq_single (φ a) (fun _ hb ↦ by simp [hb])]; simp
  have hne : ∑' b : β, (μ.map φ) b * ENNReal.ofReal (g b) ≠ ⊤ := by
    rw [hJ, hI]; exact ENNReal.ofReal_ne_top
  have hto : ∀ b : β, ((μ.map φ) b * ENNReal.ofReal (g b)).toReal =
      ((μ.map φ) b).toReal * g b := fun b ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg b)]
  refine ⟨by simpa only [hto] using ENNReal.summable_toReal hne, ?_⟩
  have htsum : ∑' b : β, ((μ.map φ) b).toReal * g b =
      (∑' b : β, (μ.map φ) b * ENNReal.ofReal (g b)).toReal := by
    simp_rw [← hto]
    exact (ENNReal.tsum_toReal_eq fun b ↦
      ENNReal.mul_ne_top ((μ.map φ).apply_ne_top b) ENNReal.ofReal_ne_top).symm
  rw [htsum, hJ, hI, ENNReal.toReal_ofReal
    (tsum_nonneg fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg (φ a)))]

end Helpers

/-! ### 1. Base Cases (under standard Lean axioms) on Complete Graphs -/

section PureBaseCases

/-- Base case (under standard Lean axioms) on $K_2$: for any polynomially bounded edge weight `w` on
`completeGraph (Fin 2)`, any `h ≥ 1`, and any `ε > 0`, the deterministic star spanning tree at `0`
yields an `h`-hop partial embedding distribution with hop stretch `1`, exclusion probability `ε`,
and distance stretch `1`. -/
theorem exists_pure_hopPartialEmbeddingDistrib_completeGraph_fin_two
    {C : ℝ} {w : Sym2 (Fin 2) → ℝ}
    (hw : (completeGraph (Fin 2)).HasPolyBoundedWeights C w)
    {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒯 : PMF ((completeGraph (Fin 2)).WeightedPartialTreeEmbedding),
      IsHopPartialEmbeddingDistrib (completeGraph (Fin 2)) (fun u v ↦ w s(u, v)) h 1 ε 1 𝒯 := by
  have hw_nonneg : ∀ ⦃a b : Fin 2⦄, (completeGraph (Fin 2)).Adj a b → 0 ≤ w s(a, b) :=
    fun _ _ hadj ↦ (hw.pos ((mem_edgeSet (G := completeGraph (Fin 2))).mpr hadj)).le
  let hle : starGraph (0 : Fin 2) ≤ completeGraph (Fin 2) := starGraph_le_iff.mpr fun _ hne ↦ hne
  let T := WeightedPartialTreeEmbedding.ofWeightedSpanningTree
    (isTree_starGraph (0 : Fin 2)) hle w hw_nonneg
  have hfin2_zero : ∀ a b : Fin 2, a ≠ b → a = 0 ∨ b = 0 := by decide
  have hfin2_eq : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide
  have hmem : ∀ x : Fin 2, x ∈ T.vertices := fun x ↦
    (PartialTreeEmbedding.ofSpanningTree_vertices (isTree_starGraph (0 : Fin 2)) hle).symm ▸
      Set.mem_univ x
  refine ⟨PMF.pure T, le_rfl, hε, le_rfl, ?_, ?_, ?_⟩
  · intro T' hT'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hT'; subst hT'
    refine ⟨WeightedPartialTreeEmbedding.ofWeightedSpanningTree_isDominating _ _ _ _,
      fun u v ↦ ?_⟩
    have hlen_le_one : (T.walk u v).length ≤ 1 := by
      by_cases huv : u = v
      · subst huv; simp
      · have hadj : T.tree.Adj u v := by
          change (starGraph (0 : Fin 2)).Adj u.val v.val
          exact starGraph_adj.mpr
            ⟨Subtype.coe_ne_coe.mpr huv, hfin2_zero u.val v.val (Subtype.coe_ne_coe.mpr huv)⟩
        rw [T.walk_adj hadj]
        have hel : (T.edgePath hadj).length = 1 := rfl
        omega
    calc ((T.walk u v).length : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hlen_le_one
      _ ≤ 1 * (h : ℝ) := by rw [one_mul]; exact_mod_cast hh
  · intro v; rw [pure_indicator_tsum_toReal_eq_one T (hmem v)]; linarith
  · intro u v d hd
    have hsing := pure_pairDist_summable_tsum T u v
    refine ⟨hsing.1, hsing.2.le.trans ?_⟩
    rw [one_mul]
    by_cases huv : u = v
    · subst huv; rw [T.pairDist_self]
      have hnn := hopWeightedDist_nonneg hw_nonneg h u u; rw [hd] at hnn
      exact WithTop.coe_nonneg.mp hnn
    · have hadj : T.tree.Adj ⟨u, hmem u⟩ ⟨v, hmem v⟩ := by
        change (starGraph (0 : Fin 2)).Adj u v; exact starGraph_adj.mpr ⟨huv, hfin2_zero u v huv⟩
      rw [T.pairDist_of_mem (hmem u) (hmem v), T.treeDist_adj hadj]
      have hwt : T.treeWeight s(⟨u, hmem u⟩, ⟨v, hmem v⟩) = w s(u, v) := rfl
      rw [hwt]
      obtain ⟨p, _, _, hp_eq⟩ := exists_isPath_length_le_weight_eq_hopWeightedDist hw_nonneg
        ⟨(by exact huv : (completeGraph (Fin 2)).Adj u v).toWalk, by simpa [Adj.toWalk] using hh⟩
      rw [hp_eq, WithTop.coe_eq_coe] at hd; rw [← hd]
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ x _ hadj_ux q =>
        have hxv : x = v := hfin2_eq u x v (by exact hadj_ux) huv; subst hxv
        have hq : 0 ≤ q.weight (fun a b ↦ w s(a, b)) := q.weight_nonneg hw_nonneg
        rw [Walk.weight_cons]; linarith

/-- Unit-weight base case (under standard Lean axioms) on `completeGraph V` for any nonempty
finite `V : Type u`:
unit edge weights satisfy `HasPolyBoundedWeights 0 (fun _ ↦ 1)`, and a star spanning tree gives
an `h`-hop partial embedding distribution with `β = 2` and `α = 2` for every `h ≥ 1` and
`ε > 0`. -/
theorem exists_pure_hopPartialEmbeddingDistrib_completeGraph_unit
    {V : Type u} [Fintype V] [Nonempty V] {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    (completeGraph V).HasPolyBoundedWeights 0 (fun _ ↦ 1) ∧
      ∃ 𝒯 : PMF ((completeGraph V).WeightedPartialTreeEmbedding),
        IsHopPartialEmbeddingDistrib (completeGraph V) (fun _ _ ↦ (1 : ℝ)) h 2 ε 2 𝒯 := by
  classical
  have hw : (completeGraph V).HasPolyBoundedWeights 0 (fun _ ↦ 1) :=
    (hasPolyBoundedWeights_iff _ _ _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩
  refine ⟨hw, ?_⟩
  let r : V := Classical.arbitrary V
  let hle : starGraph r ≤ completeGraph V := starGraph_le_iff.mpr fun _ hne ↦ hne
  let T := WeightedPartialTreeEmbedding.ofWeightedSpanningTree
    (isTree_starGraph r) hle (fun _ ↦ 1) (fun _ _ _ ↦ zero_le_one)
  have hmem : ∀ x : V, x ∈ T.vertices := fun x ↦
    (PartialTreeEmbedding.ofSpanningTree_vertices (isTree_starGraph r) hle).symm ▸ Set.mem_univ x
  have hpath_le : ∀ a b : T.vertices, (T.isTree.uniquePath a b).length ≤ 2 := by
    intro a b
    have hex : ∃ q : T.tree.Walk a b, q.length ≤ 2 := by
      by_cases hab : a = b
      · subst hab; exact ⟨Walk.nil, Nat.zero_le 2⟩
      · by_cases har : a.val = r
        · have hadj : T.tree.Adj a b := starGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hab, Or.inl har⟩
          exact ⟨hadj.toWalk, by simp [Adj.toWalk]⟩
        · by_cases hbr : b.val = r
          · have hadj : T.tree.Adj a b :=
              starGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hab, Or.inr hbr⟩
            exact ⟨hadj.toWalk, by simp [Adj.toWalk]⟩
          · have h1 : T.tree.Adj a ⟨r, hmem r⟩ := starGraph_adj.mpr ⟨har, Or.inr rfl⟩
            have h2 : T.tree.Adj ⟨r, hmem r⟩ b := starGraph_adj.mpr ⟨Ne.symm hbr, Or.inl rfl⟩
            exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp⟩
    obtain ⟨q, hq⟩ := hex
    rw [(T.isTree.uniquePath_eq_of_isPath q.bypass_isPath).symm]
    exact (Walk.length_bypass_le_length q).trans hq
  refine ⟨PMF.pure T, by norm_num, hε, by norm_num, ?_, ?_, ?_⟩
  · intro T' hT'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hT'; subst hT'
    refine ⟨WeightedPartialTreeEmbedding.ofWeightedSpanningTree_isDominating _ _ _ _,
      fun a b ↦ ?_⟩
    have hlen : (T.walk a b).length ≤ 2 := by
      rw [PartialTreeEmbedding.walk_def, ofWeightedSpanningTree_glueWalk_length]
      exact hpath_le a b
    have h2 : ((T.walk a b).length : ℝ) ≤ 2 := by exact_mod_cast hlen
    have hh' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith
  · intro v; rw [pure_indicator_tsum_toReal_eq_one T (hmem v)]; linarith
  · intro u v d hd
    have hsing := pure_pairDist_summable_tsum T u v
    refine ⟨hsing.1, hsing.2.le.trans ?_⟩
    by_cases huv : u = v
    · subst huv; rw [T.pairDist_self]
      have hnn := hopWeightedDist_nonneg (G := completeGraph V) (fun _ _ _ ↦ zero_le_one) h u u
      rw [hd] at hnn; have hd0 : 0 ≤ d := WithTop.coe_nonneg.mp hnn; linarith
    · rw [T.pairDist_of_mem (hmem u) (hmem v), WeightedPartialTreeEmbedding.treeDist_def,
        ofWeightedSpanningTree_weight_const_one]
      have htd : ((T.isTree.uniquePath ⟨u, hmem u⟩ ⟨v, hmem v⟩).length : ℝ) ≤ 2 := by
        exact_mod_cast hpath_le ⟨u, hmem u⟩ ⟨v, hmem v⟩
      obtain ⟨p, _, _, hp_eq⟩ := exists_isPath_length_le_weight_eq_hopWeightedDist
        (fun _ _ _ ↦ zero_le_one)
        ⟨(by exact huv : (completeGraph V).Adj u v).toWalk, by simpa [Adj.toWalk] using hh⟩
      rw [hp_eq, WithTop.coe_eq_coe] at hd
      have hp1 : 1 ≤ p.length := Nat.pos_of_ne_zero fun hz ↦ huv (Walk.eq_of_length_eq_zero hz)
      have hd1 : 1 ≤ d := by rw [← hd, walk_weight_const_one]; exact_mod_cast hp1
      linarith

end PureBaseCases

/-! ### 2. Sharpness Counterexamples (under standard Lean axioms) and $K_3$ Threshold -/

section SharpnessWitnesses

/-- Hypothesis-sharpness counterexample (dropping completeness of the graph): on the edgeless
graph `⊥ : SimpleGraph (Fin 2)`, unit edge weights trivially satisfy `HasPolyBoundedWeights 0`, yet
no `h`-hop partial embedding distribution can exist for any `ε < 1 / 2` because no partial tree
embedding can cover both `0` and `1`. -/
theorem not_exists_hopPartialEmbeddingDistrib_bot_fin_two
    {h : ℕ} {β ε α : ℝ} (hε : ε < 1 / 2) :
    (⊥ : SimpleGraph (Fin 2)).HasPolyBoundedWeights 0 (fun _ ↦ 1) ∧
      ¬ ∃ 𝒯 : PMF ((⊥ : SimpleGraph (Fin 2)).WeightedPartialTreeEmbedding),
        IsHopPartialEmbeddingDistrib (⊥ : SimpleGraph (Fin 2))
          (fun _ _ ↦ (1 : ℝ)) h β ε α 𝒯 := by
  refine ⟨⟨le_rfl, fun _ he ↦ by simp at he⟩, ?_⟩
  rintro ⟨𝒯, h𝒯⟩
  let S0 : Set ((⊥ : SimpleGraph (Fin 2)).WeightedPartialTreeEmbedding) :=
    {T | (0 : Fin 2) ∈ T.vertices}
  let S1 : Set ((⊥ : SimpleGraph (Fin 2)).WeightedPartialTreeEmbedding) :=
    {T | (1 : Fin 2) ∈ T.vertices}
  have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun T h0 h1 ↦ by
    cases T.walk ⟨0, h0⟩ ⟨1, h1⟩ with | cons hadj _ => exact hadj
  have hsum_le : ∑' T, S0.indicator 𝒯 T + ∑' T, S1.indicator 𝒯 T ≤ 1 := by
    rw [← tsum_add, ← 𝒯.tsum_coe]
    refine tsum_le_tsum fun T ↦ ?_
    by_cases h0 : T ∈ S0
    · simp [h0, fun h1 ↦ Set.disjoint_left.mp hdisj h0 h1]
    · by_cases h1 : T ∈ S1 <;> simp [h0, h1]
  have hne_top : ∑' T, S0.indicator 𝒯 T + ∑' T, S1.indicator 𝒯 T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hsum_le
  have hreal_le : (∑' T, S0.indicator 𝒯 T).toReal + (∑' T, S1.indicator 𝒯 T).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add (not_or.mp (ENNReal.add_eq_top.not.mp hne_top)).1
      (not_or.mp (ENNReal.add_eq_top.not.mp hne_top)).2]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_le)
  linarith [h𝒯.2.2.2.2.1 0, h𝒯.2.2.2.2.1 1]

/-- Hypothesis-sharpness counterexample (dropping `0 < ε` on `K_3`): no distribution over weighted
partial tree embeddings of `completeGraph (Fin 3)` can simultaneously cover every vertex with
probability `1` (`ε = 0`) and keep all canonical tree-walk lengths strictly below `2`. -/
theorem not_exists_hopPartialEmbeddingDistrib_top_fin_three_eps_zero_beta_lt_two
    {β : ℝ} (hβ : β < 2) :
    ¬ ∃ 𝒯 : PMF ((completeGraph (Fin 3)).WeightedPartialTreeEmbedding),
      (∀ T ∈ 𝒯.support, ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ β) ∧
      (∀ v : Fin 3, (1 : ℝ) ≤
        (∑' T : (completeGraph (Fin 3)).WeightedPartialTreeEmbedding,
          ({T | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) := by
  rintro ⟨𝒯, hlen, hcov⟩
  obtain ⟨T, hT⟩ := 𝒯.support_nonempty
  have hmem : ∀ v : Fin 3, v ∈ T.vertices := fun v ↦ by
    let S : Set ((completeGraph (Fin 3)).WeightedPartialTreeEmbedding) := {T' | v ∈ T'.vertices}
    have hle1 : ∑' T', S.indicator 𝒯 T' ≤ 1 := by
      rw [← 𝒯.tsum_coe]; exact tsum_le_tsum fun T' ↦ Set.indicator_apply_le fun _ ↦ le_rfl
    have hge1 : 1 ≤ ∑' T', S.indicator 𝒯 T' := by
      have hne : ∑' T', S.indicator 𝒯 T' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
      have hof := ENNReal.ofReal_le_ofReal (hcov v)
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hne] at hof
    have hsplit : ∑' T', S.indicator 𝒯 T' + ∑' T', Sᶜ.indicator 𝒯 T' = 1 := by
      rw [← tsum_add, ← 𝒯.tsum_coe]
      exact tsum_congr fun T' ↦ by by_cases hv : T' ∈ S <;> simp [hv]
    rw [le_antisymm hle1 hge1] at hsplit
    have hcomp0 : ∑' T', Sᶜ.indicator 𝒯 T' = 0 :=
      (ENNReal.add_right_inj (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using hsplit)
    by_contra hnot
    have hle0 : 𝒯 T ≤ 0 := calc
      𝒯 T = Sᶜ.indicator 𝒯 T := by simp [S, hnot]
      _ ≤ ∑' T', Sᶜ.indicator 𝒯 T' := le_tsum _ T
      _ = 0 := hcomp0
    exact (𝒯.mem_support_iff T).mp hT (le_antisymm hle0 bot_le)
  let a : T.vertices := ⟨0, hmem 0⟩
  let b : T.vertices := ⟨1, hmem 1⟩
  let c : T.vertices := ⟨2, hmem 2⟩
  have hadj_of_ne : ∀ {x y : T.vertices}, x ≠ y → T.tree.Adj x y := fun {x y} hne ↦ by
    have hw_le : (T.walk x y).length ≤ 1 := by
      have : ((T.walk x y).length : ℝ) < 2 := (hlen T hT x y).trans_lt hβ
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hu_le := (length_le_glueWalk_length T.toPartialTreeEmbedding
      (T.isTree.uniquePath x y)).trans hw_le
    have hu_pos : 1 ≤ (T.isTree.uniquePath x y).length :=
      Nat.pos_of_ne_zero fun hz ↦ hne (Walk.eq_of_length_eq_zero hz)
    exact adj_of_walk_length_eq_one (T.isTree.uniquePath x y) (by omega)
  have hab : T.tree.Adj a b := hadj_of_ne (by simp [a, b])
  have hbc : T.tree.Adj b c := hadj_of_ne (by simp [b, c])
  have hac : T.tree.Adj a c := hadj_of_ne (by simp [a, c])
  have hp1 : (hac.toWalk).IsPath := by simp [Adj.toWalk, hac.ne]
  have hp2 : (Walk.cons hab (Walk.cons hbc Walk.nil)).IsPath := by
    rw [Walk.isPath_def]; simp [a, b, c]
  have hlen_eq := congrArg Walk.length
    ((T.isTree.uniquePath_eq_of_isPath hp1).trans (T.isTree.uniquePath_eq_of_isPath hp2).symm)
  simp [Adj.toWalk] at hlen_eq

private def finThreeEdgeEmbedding (a b : Fin 3) :
    (completeGraph (Fin 3)).WeightedPartialTreeEmbedding where
  vertices := {a, b}
  tree := starGraph (⟨a, by simp⟩ : ({a, b} : Set (Fin 3)))
  isTree := isTree_starGraph (⟨a, by simp⟩ : ({a, b} : Set (Fin 3)))
  edgePath := fun {x y} hadj ↦
    Adj.toWalk (G := completeGraph (Fin 3)) (Subtype.coe_ne_coe.mpr hadj.ne)
  edgePath_reverse := fun _ ↦ rfl
  treeWeight := fun _ ↦ 1
  treeWeight_nonneg := fun _ _ _ ↦ zero_le_one

private lemma finThreeEdgeEmbedding_tree_adj (a b : Fin 3)
    {x y : (finThreeEdgeEmbedding a b).vertices} (hxy : x ≠ y) :
    (finThreeEdgeEmbedding a b).tree.Adj x y := by
  dsimp only [finThreeEdgeEmbedding] at x y ⊢
  rw [starGraph_adj]; refine ⟨hxy, ?_⟩
  rcases x with ⟨xv, hx⟩; rcases y with ⟨yv, hy⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl
  · left; rfl
  · rcases hy with rfl | rfl
    · right; rfl
    · exact absurd rfl hxy

private lemma finThreeEdgeEmbedding_isDominating (a b : Fin 3) :
    (finThreeEdgeEmbedding a b).IsDominating (fun _ _ ↦ (1 : ℝ)) := by
  intro x y hadj
  have hlen : ((finThreeEdgeEmbedding a b).edgePath hadj).length = 1 := rfl
  rw [walk_weight_const_one, hlen, Nat.cast_one]; exact le_rfl

private lemma finThreeEdgeEmbedding_walk_length_le_one (a b : Fin 3)
    (x y : (finThreeEdgeEmbedding a b).vertices) :
    (((finThreeEdgeEmbedding a b).walk x y).length : ℝ) ≤ 1 * ((1 : ℕ) : ℝ) := by
  rw [Nat.cast_one, mul_one]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hadj := finThreeEdgeEmbedding_tree_adj a b hxy
    rw [PartialTreeEmbedding.walk_adj _ hadj]
    have hlen : ((finThreeEdgeEmbedding a b).edgePath hadj).length = 1 := rfl
    rw [hlen, Nat.cast_one]

private lemma finThreeEdgeEmbedding_pairDist_le_one (a b u v : Fin 3) :
    (finThreeEdgeEmbedding a b).pairDist u v ≤ 1 := by
  classical
  by_cases huv : u ∈ (finThreeEdgeEmbedding a b).vertices ∧ v ∈ (finThreeEdgeEmbedding a b).vertices
  · rw [(finThreeEdgeEmbedding a b).pairDist_of_mem huv.1 huv.2]
    by_cases heq : (⟨u, huv.1⟩ : (finThreeEdgeEmbedding a b).vertices) = ⟨v, huv.2⟩
    · rw [heq, WeightedPartialTreeEmbedding.treeDist_self]; exact zero_le_one
    · rw [WeightedPartialTreeEmbedding.treeDist_adj _ (finThreeEdgeEmbedding_tree_adj a b heq)]
      exact le_rfl
  · simp [WeightedPartialTreeEmbedding.pairDist_def, huv]

/-- Positive witness on $K_3$ (under standard Lean axioms): the uniform distribution over the
three single-edge subtrees on `{0, 1}`, `{1, 2}`, and `{2, 0}` achieves exact `1`-hop partial
tree embedding with hop stretch `β = 1`, exclusion probability `ε = 1 / 3`, and distance stretch
`α = 1`. -/
theorem exists_pure_hopPartialEmbeddingDistrib_top_fin_three_beta_one :
    ∃ 𝒯 : PMF ((completeGraph (Fin 3)).WeightedPartialTreeEmbedding),
      IsHopPartialEmbeddingDistrib (completeGraph (Fin 3)) (fun _ _ ↦ (1 : ℝ)) 1
        1 (1 / 3) 1 𝒯 := by
  classical
  let f : Fin 3 → (completeGraph (Fin 3)).WeightedPartialTreeEmbedding
    | 0 => finThreeEdgeEmbedding 0 1
    | 1 => finThreeEdgeEmbedding 1 2
    | 2 => finThreeEdgeEmbedding 2 0
  let μ₀ : PMF (Fin 3) := PMF.ofFintype (fun _ ↦ (3 : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let 𝒯 : PMF ((completeGraph (Fin 3)).WeightedPartialTreeEmbedding) := μ₀.map f
  refine ⟨𝒯, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_⟩
  · intro T hT
    rw [PMF.mem_support_map_iff] at hT; obtain ⟨i, _, rfl⟩ := hT
    fin_cases i
    · exact ⟨finThreeEdgeEmbedding_isDominating 0 1, finThreeEdgeEmbedding_walk_length_le_one 0 1⟩
    · exact ⟨finThreeEdgeEmbedding_isDominating 1 2, finThreeEdgeEmbedding_walk_length_le_one 1 2⟩
    · exact ⟨finThreeEdgeEmbedding_isDominating 2 0, finThreeEdgeEmbedding_walk_length_le_one 2 0⟩
  · intro v
    have hind : ∑' T : (completeGraph (Fin 3)).WeightedPartialTreeEmbedding,
        ({T | v ∈ T.vertices} : Set _).indicator 𝒯 T =
        ∑ i : Fin 3, (if v ∈ (f i).vertices then (3 : ℝ≥0∞)⁻¹ else 0) := by
      rw [pmf_map_indicator_tsum, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ({i | v ∈ (f i).vertices} : Set (Fin 3)).indicator μ₀ i =
        if v ∈ (f i).vertices then (3 : ℝ≥0∞)⁻¹ else 0
      by_cases hv : v ∈ (f i).vertices <;> simp [hv, μ₀]
    have hval : (∑' T : (completeGraph (Fin 3)).WeightedPartialTreeEmbedding,
        ({T | v ∈ T.vertices} : Set _).indicator 𝒯 T) = 2 * (3 : ℝ≥0∞)⁻¹ := by
      rw [hind, Fin.sum_univ_three]
      fin_cases v <;> simp [f, finThreeEdgeEmbedding] <;> ring
    rw [hval, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  · intro u v d hd
    have hpt_le : ∀ T : (completeGraph (Fin 3)).WeightedPartialTreeEmbedding,
        (𝒯 T).toReal * T.pairDist u v ≤ (𝒯 T).toReal := fun T ↦ by
      by_cases hT : T ∈ 𝒯.support
      · rw [PMF.mem_support_map_iff] at hT; obtain ⟨i, _, rfl⟩ := hT
        have hpd : (f i).pairDist u v ≤ 1 := by
          fin_cases i
          · exact finThreeEdgeEmbedding_pairDist_le_one 0 1 u v
          · exact finThreeEdgeEmbedding_pairDist_le_one 1 2 u v
          · exact finThreeEdgeEmbedding_pairDist_le_one 2 0 u v
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hpd
      · simp [(𝒯.apply_eq_zero_iff T).2 hT]
    have hsumm_pmf : Summable (fun T : (completeGraph (Fin 3)).WeightedPartialTreeEmbedding ↦
        (𝒯 T).toReal) := ENNReal.summable_toReal (by simp [𝒯.tsum_coe])
    have htsum_pmf : ∑' T : (completeGraph (Fin 3)).WeightedPartialTreeEmbedding,
        (𝒯 T).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq 𝒯.apply_ne_top, 𝒯.tsum_coe, ENNReal.toReal_one]
    have hsumm := Summable.of_nonneg_of_le
      (fun T ↦ mul_nonneg ENNReal.toReal_nonneg (T.pairDist_nonneg u v)) hpt_le hsumm_pmf
    refine ⟨hsumm, ?_⟩
    by_cases huv : u = v
    · subst huv
      simp_rw [WeightedPartialTreeEmbedding.pairDist_self, mul_zero, tsum_zero]
      have hnn := hopWeightedDist_nonneg (G := completeGraph (Fin 3))
        (fun _ _ _ ↦ zero_le_one) 1 u u
      rw [hd] at hnn; have hd0 : 0 ≤ d := WithTop.coe_nonneg.mp hnn; linarith
    · have hdist := hopWeightedDist_eq_coe_of_adj_one (fun _ _ ↦ (1 : ℝ))
        (by exact huv : (completeGraph (Fin 3)).Adj u v)
      rw [hdist, WithTop.coe_eq_coe] at hd; rw [← hd, one_mul]
      exact (hsumm.tsum_le_tsum hpt_le hsumm_pmf).trans_eq htsum_pmf

end SharpnessWitnesses

/-! ### 3. Haeupler–Hershkowitz–Zuzic Hop-Constrained Partial Tree Embedding Theorem -/

section HaeuplerHershkowitzZuzicProof

private lemma scaleRadius_succ (K M j : ℕ) (m : Fin M) :
    scaleRadius K M (j + 1) m = 2 * scaleRadius K M j m := by
  rw [scaleRadius_def, scaleRadius_def, Nat.cast_succ, add_sub_right_comm,
    zpow_add₀ (by norm_num), zpow_one]
  ring

private lemma scaleRadius_le_two_mul_zpow (K M j : ℕ) (m : Fin M) :
    scaleRadius K M j m ≤ 2 * (2 : ℝ) ^ ((j : ℤ) - K) := by
  rw [scaleRadius_def]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt
  have hdiv : (m.val : ℝ) / M ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast m.isLt.le)
  have hpow : 0 ≤ (2 : ℝ) ^ ((j : ℤ) - K) := by positivity
  nlinarith

private noncomputable def sepScaleTerm {V : Type*} [Fintype V] (w : Sym2 V → ℝ)
    (hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u v : V)
    (j : Fin (2 * K)) : ℝ := by
  classical
  exact if u ∈ survivingSet w hw_nn K M L h π m t ∧
      v ∈ survivingSet w hw_nn K M L h π m t ∧
      clusterCenter w hw_nn K M h π m t j.val u ≠
        clusterCenter w hw_nn K M h π m t j.val v
    then 16 * scaleRadius K M j.val m else 0

private lemma sepScaleTerm_nonneg {V : Type*} [Fintype V] (w : Sym2 V → ℝ)
    (hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u v : V)
    (j : Fin (2 * K)) : 0 ≤ sepScaleTerm w hw_nn K M L h π m t u v j := by
  classical
  dsimp only [sepScaleTerm]
  split_ifs
  · exact mul_nonneg (by norm_num) (scaleRadius_nonneg _ _ _ _)
  · exact le_rfl

private lemma pairDist_paddedWeightedEmbedding_le_sum {V : Type*} [Fintype V] [Nonempty V]
    {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (hM : 1 ≤ M) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {u v : V} (huv : u ≠ v) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    (paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t).pairDist u v ≤
      ∑ j : Fin (2 * K), sepScaleTerm w hw_nn K M L h π m t u v j := by
  classical
  intro K L
  let E := paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t
  by_cases huv_mem : u ∈ E.vertices ∧ v ∈ E.vertices
  · have hu : u ∈ survivingSet w hw_nn K M L h π m t := huv_mem.1
    have hv : v ∈ survivingSet w hw_nn K M L h π m t := huv_mem.2
    rw [WeightedPartialTreeEmbedding.pairDist_of_mem E huv_mem.1 huv_mem.2]
    let D : Finset (Fin (2 * K)) := Finset.univ.filter fun j : Fin (2 * K) ↦
      clusterCenter w hw_nn K M h π m t j.val u ≠ clusterCenter w hw_nn K M h π m t j.val v
    have hD_ne : D.Nonempty := by
      have hnot := (sameCluster_zero_iff_eq hw_poly hw_nn hC hn hh hM π m t).not.mpr huv
      rw [sameCluster_iff] at hnot
      push Not at hnot
      obtain ⟨j, _, hjL, hcc⟩ := hnot
      have hj2K : j < 2 * K := by
        rw [numScales_def] at hjL
        by_contra hge
        have hj_eq : j = 2 * K := by omega
        subst hj_eq
        exact hcc ((clusterCenter_top hw_poly hw_nn hC hn hh M π m t u).trans
          (clusterCenter_top hw_poly hw_nn hC hn hh M π m t v).symm)
      exact ⟨⟨j, hj2K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcc⟩⟩
    let jstar := D.max' hD_ne
    have hjstar_mem : jstar ∈ D := D.max'_mem hD_ne
    have hsame : sameCluster hw_nn K M L h π m t (jstar.val + 1) u v := by
      intro k hk1 hkL
      dsimp only [L] at hkL
      rw [numScales_def] at hkL
      by_cases hk2K : k = 2 * K
      · subst hk2K
        rw [clusterCenter_top hw_poly hw_nn hC hn hh M π m t u,
          clusterCenter_top hw_poly hw_nn hC hn hh M π m t v]
      · have hk_lt : k < 2 * K := by omega
        by_contra hne
        have hle := Finset.le_max' D ⟨k, hk_lt⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        change k ≤ jstar.val at hle
        omega
    have htd := treeDist_le_of_sameCluster hw_poly hw_nn hC hn hh π m t
      ⟨u, huv_mem.1⟩ ⟨v, huv_mem.2⟩ (jstar.val + 1) (by omega) hsame
    have htd16 : E.treeDist ⟨u, huv_mem.1⟩ ⟨v, huv_mem.2⟩ ≤ 16 * scaleRadius K M jstar.val m := by
      rw [scaleRadius_succ] at htd
      linarith
    refine htd16.trans ?_
    have hterm : sepScaleTerm w hw_nn K M L h π m t u v jstar =
        16 * scaleRadius K M jstar.val m := by
      dsimp only [sepScaleTerm]
      simp [hu, hv, (Finset.mem_filter.mp hjstar_mem).2]
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j : Fin (2 * K) ↦
      sepScaleTerm w hw_nn K M L h π m t u v j)
      (fun j _ ↦ sepScaleTerm_nonneg w hw_nn K M L h π m t u v j) (Finset.mem_univ jstar)
  · rw [WeightedPartialTreeEmbedding.pairDist_def]
    split_ifs with huv'
    · exact absurd huv' huv_mem
    · exact Finset.sum_nonneg fun j _ ↦ sepScaleTerm_nonneg w hw_nn K M L h π m t u v j

private lemma clusterCenter_cut_mem {V : Type*} [Fintype V] [DecidableEq V]
    {C : ℝ} {w : Sym2 V → ℝ}
    (hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {h : ℕ} (hh : 1 ≤ h) {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    (j : Fin (2 * scaleExp (Fintype.card V) C)) {u v : V} {d : ℝ}
    (hd : completeHopDist w h u v = d)
    (hu : u ∈ survivingSet w hw_nn (scaleExp (Fintype.card V) C) M
      (numScales (Fintype.card V) C) h π m t)
    (hv : v ∈ survivingSet w hw_nn (scaleExp (Fintype.card V) C) M
      (numScales (Fintype.card V) C) h π m t)
    (hne_cc : clusterCenter w hw_nn (scaleExp (Fintype.card V) C) M h π m t j.val u ≠
      clusterCenter w hw_nn (scaleExp (Fintype.card V) C) M h π m t j.val v) :
    let K := scaleExp (Fintype.card V) C
    let R := scaleRadius K M j.val m
    let ℓ := largeHops h t
    let Buv := hopBall w ℓ R u ∪ hopBall w ℓ R v
    let hBuv : Buv.Nonempty :=
      ⟨u, Finset.mem_union_left _ (self_mem_hopBall hw_nn ℓ (scaleRadius_nonneg K M j.val m) u)⟩
    let z := finArgmin π Buv hBuv
    let b := max (completeHopDist w ℓ z u) (completeHopDist w ℓ z v)
    b - d ≤ R ∧ R < b := by
  intro K R ℓ Buv hBuv z b
  let Bu := hopBall w ℓ R u
  let Bv := hopBall w ℓ R v
  have hBu : Bu.Nonempty := hopBall_nonempty hw_nn ℓ (scaleRadius_nonneg K M j.val m) u
  have hBv : Bv.Nonempty := hopBall_nonempty hw_nn ℓ (scaleRadius_nonneg K M j.val m) v
  have hz_mem : z ∈ Buv := finArgmin_mem π Buv hBuv
  have hnot_both : ¬ (z ∈ Bu ∧ z ∈ Bv) := by
    rintro ⟨hzBu, hzBv⟩
    have h1 := finArgmin_subset π hBu hBuv Finset.subset_union_left hzBu
    have h2 := finArgmin_subset π hBv hBuv Finset.subset_union_right hzBv
    exact hne_cc (h1.symm.trans h2)
  have hjL : j.val < numScales (Fintype.card V) C := by
    rw [numScales_def]; exact Nat.lt_succ_of_lt j.isLt
  have hs1 : 1 ≤ smallHops h t := one_le_smallHops hh t
  have hsle : smallHops h t ≤ ℓ := (Nat.le_add_right _ _).trans_eq (smallHops_add_eq_largeHops h t)
  rcases Finset.mem_union.mp hz_mem with hzBu | hzBv
  · have hzBv : z ∉ Bv := fun hmem ↦ hnot_both ⟨hzBu, hmem⟩
    have hz_cc : z = clusterCenter w hw_nn K M h π m t j.val u :=
      finArgmin_subset π hBu hBuv Finset.subset_union_left hzBu
    have hact : completeHopDist w (smallHops h t) z u ≤ R := by
      simpa [isClusterActive_iff, hz_cc] using hu ⟨j.val, hjL⟩
    have hle_zu : completeHopDist w ℓ z u ≤ R :=
      (completeHopDist_anti hw_nn hs1 hsle z u).trans hact
    have hle_zv : completeHopDist w ℓ z v ≤ R + d := by
      have htri := completeHopDist_triangle hw_nn hs1 hh z u v
      rw [smallHops_add_eq_largeHops h t] at htri
      linarith
    have hlt_zv : R < completeHopDist w ℓ z v := by
      simpa [Bv, mem_hopBall_iff] using hzBv
    have hmax : b = completeHopDist w ℓ z v := max_eq_right (hle_zu.trans hlt_zv.le)
    exact ⟨by linarith, by linarith⟩
  · have hzBu : z ∉ Bu := fun hmem ↦ hnot_both ⟨hmem, hzBv⟩
    have hz_cc : z = clusterCenter w hw_nn K M h π m t j.val v :=
      finArgmin_subset π hBv hBuv Finset.subset_union_right hzBv
    have hact : completeHopDist w (smallHops h t) z v ≤ R := by
      simpa [isClusterActive_iff, hz_cc] using hv ⟨j.val, hjL⟩
    have hle_zv : completeHopDist w ℓ z v ≤ R :=
      (completeHopDist_anti hw_nn hs1 hsle z v).trans hact
    have hdv : completeHopDist w h v u = d := by
      rw [completeHopDist_symm, hd]
    have hle_zu : completeHopDist w ℓ z u ≤ R + d := by
      have htri := completeHopDist_triangle hw_nn hs1 hh z v u
      rw [smallHops_add_eq_largeHops h t] at htri
      linarith
    have hlt_zu : R < completeHopDist w ℓ z u := by
      simpa [Bu, mem_hopBall_iff] using hzBu
    have hmax : b = completeHopDist w ℓ z u := max_eq_left (hle_zv.trans hlt_zu.le)
    exact ⟨by linarith, by linarith⟩

private noncomputable def hopRank {V : Type*} [Fintype V] (a : V → ℝ)
    (π₀ : V ≃ Fin (Fintype.card V)) (z : V) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).filter fun y ↦
    a y < a z ∨ (a y = a z ∧ π₀ y ≤ π₀ z)).card

private lemma one_le_hopRank {V : Type*} [Fintype V] (a : V → ℝ)
    (π₀ : V ≃ Fin (Fintype.card V)) (z : V) :
    1 ≤ hopRank a π₀ z := by
  classical
  refine Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, Or.inr ⟨rfl, le_rfl⟩⟩⟩

private lemma hopRank_le_card_filter {V : Type*} [Fintype V] (a : V → ℝ)
    (π₀ : V ≃ Fin (Fintype.card V)) {z : V} {R : ℝ} (hz : a z ≤ R) :
    hopRank a π₀ z ≤ ((Finset.univ : Finset V).filter fun y ↦ a y ≤ R).card := by
  classical
  refine Finset.card_le_card fun y hy ↦ ?_
  rcases (Finset.mem_filter.mp hy).2 with hlt | ⟨heq, _⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt.le.trans hz⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq ▸ hz⟩

private lemma hopRank_injective {V : Type*} [Fintype V] (a : V → ℝ)
    (π₀ : V ≃ Fin (Fintype.card V)) :
    Function.Injective (hopRank a π₀) := by
  classical
  let F : V → Finset V := fun z ↦
    (Finset.univ : Finset V).filter fun y ↦ a y < a z ∨ (a y = a z ∧ π₀ y ≤ π₀ z)
  have hlt_card : ∀ {x y : V}, a x < a y ∨ (a x = a y ∧ π₀ x < π₀ y) →
      hopRank a π₀ x < hopRank a π₀ y := by
    intro x y hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩)
    · rcases (Finset.mem_filter.mp hw).2 with hwx | ⟨hwx, hπwx⟩
      · rcases hxy with hlt | ⟨heq, _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl (hwx.trans hlt)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl (hwx.trans_eq heq)⟩
      · rcases hxy with hlt | ⟨heq, hπxy⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl (hwx.trans_lt hlt)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            Or.inr ⟨hwx.trans heq, hπwx.trans hπxy.le⟩⟩
    · have hy_mem : y ∈ F y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inr ⟨rfl, le_rfl⟩⟩
      have hy_not : y ∉ F x := by
        intro hyx
        rcases (Finset.mem_filter.mp hyx).2 with hyx_lt | ⟨hyx_eq, hπyx⟩
        · rcases hxy with hxy_lt | ⟨hxy_eq, _⟩ <;> linarith
        · rcases hxy with hxy_lt | ⟨hxy_eq, hπxy⟩
          · linarith
          · exact (not_le_of_gt hπxy) hπyx
      exact hy_not ((Finset.ext_iff.mp heq y).mpr hy_mem)
  intro x y heq
  by_contra hne
  rcases lt_trichotomy (a x) (a y) with hlt | heqa | hgt
  · exact (hlt_card (Or.inl hlt)).ne heq
  · have hπne : π₀ x ≠ π₀ y := fun hp ↦ hne (π₀.injective hp)
    rcases lt_or_gt_of_ne hπne with hπlt | hπgt
    · exact (hlt_card (Or.inr ⟨heqa, hπlt⟩)).ne heq
    · exact (hlt_card (Or.inr ⟨heqa.symm, hπgt⟩)).ne heq.symm
  · exact (hlt_card (Or.inl hgt)).ne heq.symm

private lemma sum_inv_hopRank_le_harmonic {V : Type*} [Fintype V] (a : V → ℝ)
    (π₀ : V ≃ Fin (Fintype.card V)) :
    ∑ z : V, ((hopRank a π₀ z : ℝ))⁻¹ ≤ (harmonic (Fintype.card V) : ℝ) := by
  classical
  have hinj := hopRank_injective a π₀
  have hsub : (Finset.univ : Finset V).image (hopRank a π₀) ⊆
      Finset.Icc 1 (Fintype.card V) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨z, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨one_le_hopRank a π₀ z, Finset.card_filter_le _ _⟩
  calc
    ∑ z : V, ((hopRank a π₀ z : ℝ))⁻¹
        = ∑ k ∈ (Finset.univ : Finset V).image (hopRank a π₀), (k : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ)⁻¹) fun x _ y _ hxy ↦ hinj hxy).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V), (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (harmonic (Fintype.card V) : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl

private lemma sum_perm_scale_pairDist_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (π₀ : V ≃ Fin (Fintype.card V)) (t : ℕ) {u v : V} (huv : u ≠ v)
    {d : ℝ} (hd : completeHopDist w h u v = d) :
    let n := Fintype.card V
    let M := numScaleShifts n C
    ∑ m : Fin M, ∑ π : (V ≃ Fin n),
      (paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t).pairDist u v ≤
        40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) * (harmonic n : ℝ) * d := by
  classical
  intro n M
  let K := scaleExp n C
  let L := numScales n C
  have hM : 1 ≤ M := one_le_numScaleShifts n C
  have hd_lb : (n : ℝ) ^ (-C) ≤ d := by
    rw [← hd]; exact rpow_neg_le_completeHopDist hw_poly hh huv
  have hd_nn : 0 ≤ d := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hd_lb
  let ℓ := largeHops h t
  let a : V → ℝ := fun z ↦ min (completeHopDist w ℓ z u) (completeHopDist w ℓ z v)
  let b : V → ℝ := fun z ↦ max (completeHopDist w ℓ z u) (completeHopDist w ℓ z v)
  have hstep1 :
      ∑ m : Fin M, ∑ π : (V ≃ Fin n),
        (paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t).pairDist u v ≤
      ∑ j : Fin (2 * K), ∑ m : Fin M, 16 * scaleRadius K M j.val m *
        (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
          u ∈ survivingSet w hw_nn K M L h π m t ∧
          v ∈ survivingSet w hw_nn K M L h π m t ∧
          clusterCenter w hw_nn K M h π m t j.val u ≠
            clusterCenter w hw_nn K M h π m t j.val v).card : ℝ) := by
    calc
      ∑ m : Fin M, ∑ π : (V ≃ Fin n),
          (paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t).pairDist u v
          ≤ ∑ m : Fin M, ∑ π : (V ≃ Fin n), ∑ j : Fin (2 * K),
              sepScaleTerm w hw_nn K M L h π m t u v j :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun π _ ↦
              pairDist_paddedWeightedEmbedding_le_sum hw_poly hw_nn hC hn hh hM π m t huv
      _ = ∑ m : Fin M, ∑ j : Fin (2 * K), ∑ π : (V ≃ Fin n),
              sepScaleTerm w hw_nn K M L h π m t u v j :=
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
      _ = ∑ j : Fin (2 * K), ∑ m : Fin M, 16 * scaleRadius K M j.val m *
            (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
              u ∈ survivingSet w hw_nn K M L h π m t ∧
              v ∈ survivingSet w hw_nn K M L h π m t ∧
              clusterCenter w hw_nn K M h π m t j.val u ≠
                clusterCenter w hw_nn K M h π m t j.val v).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            have hcongr : (∑ π : (V ≃ Fin n), sepScaleTerm w hw_nn K M L h π m t u v j) =
                ∑ π : (V ≃ Fin n), if u ∈ survivingSet w hw_nn K M L h π m t ∧
                  v ∈ survivingSet w hw_nn K M L h π m t ∧
                  clusterCenter w hw_nn K M h π m t j.val u ≠
                    clusterCenter w hw_nn K M h π m t j.val v
                then 16 * scaleRadius K M j.val m else 0 :=
              Finset.sum_congr rfl fun π _ ↦ by
                dsimp only [sepScaleTerm]
                split_ifs <;> rfl
            rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_comm]
  have hterm : ∀ (j : Fin (2 * K)) (m : Fin M),
      16 * scaleRadius K M j.val m *
        (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
          u ∈ survivingSet w hw_nn K M L h π m t ∧
          v ∈ survivingSet w hw_nn K M L h π m t ∧
          clusterCenter w hw_nn K M h π m t j.val u ≠
            clusterCenter w hw_nn K M h π m t j.val v).card : ℝ) ≤
      ∑ z : V,
        if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
          16 * scaleRadius K M j.val m *
            ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ))
        else 0 := by
    intro j m
    let R := scaleRadius K M j.val m
    let Buv := hopBall w ℓ R u ∪ hopBall w ℓ R v
    have hBuv_ne : Buv.Nonempty :=
      ⟨u, Finset.mem_union_left _ (self_mem_hopBall hw_nn ℓ (scaleRadius_nonneg K M j.val m) u)⟩
    let F := Buv.filter fun z ↦ b z - d ≤ R ∧ R < b z
    have hsub_perm : ((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
          u ∈ survivingSet w hw_nn K M L h π m t ∧
          v ∈ survivingSet w hw_nn K M L h π m t ∧
          clusterCenter w hw_nn K M h π m t j.val u ≠
            clusterCenter w hw_nn K M h π m t j.val v) ⊆
        F.biUnion fun z ↦ (Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
          finArgmin π Buv hBuv_ne = z := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hu, hv, hcc⟩
      refine Finset.mem_biUnion.mpr ⟨finArgmin π Buv hBuv_ne, ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ π, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨finArgmin_mem π Buv hBuv_ne,
        clusterCenter_cut_mem hw_nn hh π m t j hd hu hv hcc⟩
    have hdisj : (F : Set V).PairwiseDisjoint fun z ↦
        (Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦ finArgmin π Buv hBuv_ne = z := by
      intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
    have hBuv_eq : Buv = (Finset.univ : Finset V).filter fun y ↦ a y ≤ R := by
      ext y
      simp only [Buv, Finset.mem_union, mem_hopBall_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, a, min_le_iff]
    have hz_card : ∀ z ∈ F,
        (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
          finArgmin π Buv hBuv_ne = z).card : ℝ) ≤
          (Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ) := by
      intro z hz
      have hz_Buv : z ∈ Buv := (Finset.mem_filter.mp hz).1
      have hmul : (Buv.card : ℝ) * (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
          finArgmin π Buv hBuv_ne = z).card : ℝ) = Fintype.card (V ≃ Fin n) := by
        exact_mod_cast card_filter_finArgmin_eq_mul Buv hBuv_ne hz_Buv
      have hz_Buv' : z ∈ (Finset.univ : Finset V).filter fun y ↦ a y ≤ R := by
        rwa [← hBuv_eq]
      have hz_a : a z ≤ R := (Finset.mem_filter.mp hz_Buv').2
      have hle_card : (hopRank a π₀ z : ℝ) ≤ Buv.card := by
        exact_mod_cast (hopRank_le_card_filter a π₀ hz_a).trans_eq
          (congrArg Finset.card hBuv_eq.symm)
      have hr_pos : (0 : ℝ) < hopRank a π₀ z := by exact_mod_cast one_le_hopRank a π₀ z
      have hcard_eq : (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
          finArgmin π Buv hBuv_ne = z).card : ℝ) =
          (Fintype.card (V ≃ Fin n) : ℝ) / (Buv.card : ℝ) :=
        eq_div_of_mul_eq (by exact_mod_cast hBuv_ne.card_pos.ne') (by rw [mul_comm]; exact hmul)
      exact hcard_eq.le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr_pos hle_card)
    have h16R : 0 ≤ 16 * R := mul_nonneg (by norm_num) (scaleRadius_nonneg _ _ _ _)
    calc
      16 * R * (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
            u ∈ survivingSet w hw_nn K M L h π m t ∧
            v ∈ survivingSet w hw_nn K M L h π m t ∧
            clusterCenter w hw_nn K M h π m t j.val u ≠
              clusterCenter w hw_nn K M h π m t j.val v).card : ℝ)
          ≤ 16 * R * ∑ z ∈ F, (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
              finArgmin π Buv hBuv_ne = z).card : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ h16R
            exact_mod_cast (Finset.card_le_card hsub_perm).trans_eq (Finset.card_biUnion hdisj)
      _ ≤ 16 * R * ∑ z ∈ F, (Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ h16R
            exact Finset.sum_le_sum fun z hz ↦ hz_card z hz
      _ = ∑ z ∈ F, (16 * R) * ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ)) := by
            rw [Finset.mul_sum]
      _ = ∑ z : V, (if z ∈ F then (16 * R) * ((Fintype.card (V ≃ Fin n) : ℝ) /
            (hopRank a π₀ z : ℝ)) else 0) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ z : V, (if b z - d ≤ R ∧ R < b z then
            (16 * R) * ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ)) else 0) := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            split_ifs with hz1 hz2
            · exact le_rfl
            · exact absurd (Finset.mem_filter.mp hz1).2 hz2
            · positivity
            · exact le_rfl
  let δ : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ ((i : ℤ) - K)
  have hδ_pos : ∀ i : ℕ, 0 < δ i := fun _ ↦ by positivity
  have hδ_succ : ∀ i : ℕ, δ (i + 1) = 2 * δ i := fun i ↦ by
    dsimp only [δ]
    rw [show ((i + 1 : ℕ) : ℤ) - K = ((i : ℕ) : ℤ) - K + 1 by omega,
      zpow_add₀ (by norm_num), zpow_one, mul_comm]
  have hδ_mono : ∀ i : ℕ, δ i ≤ δ (i + 1) := fun i ↦ by
    rw [hδ_succ]; linarith [hδ_pos i]
  have hz_sum : ∀ z : V,
      ∑ j : Fin (2 * K), ∑ m : Fin M,
        (if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
          16 * scaleRadius K M j.val m *
            ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ))
        else 0) ≤
      (40 * (M : ℝ) * d) * ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ)) := by
    intro z
    let c_z : ℝ := (Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ)
    have hc_z : 0 ≤ c_z := by positivity
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hj_bound : ∀ j : ℕ, j < 2 * K →
        (∑ m : Fin M, if b z - d ≤ scaleRadius K M j m ∧ scaleRadius K M j m < b z then
          16 * scaleRadius K M j m else 0) ≤
        32 * (M : ℝ) *
          max 0 (min ((b z + d / 4)) (δ (j + 1)) - max (b z - d) (δ j)) := by
      intro j hj
      have hjL : j < numScales n C := by rw [numScales_def]; omega
      have hstep : δ j / M ≤ d / 4 :=
        (numScaleShifts_step_le hn hjL).trans (div_le_div_of_nonneg_right hd_lb (by norm_num))
      have hscale : ∀ m : Fin M,
          (if b z - d ≤ scaleRadius K M j m ∧ scaleRadius K M j m < b z then
            16 * scaleRadius K M j m else 0) ≤
          if b z - d ≤ (1 + (m.val : ℝ) / M) * δ j ∧
              (1 + (m.val : ℝ) / M) * δ j < (b z - d) + d then
            32 * (M : ℝ) * (δ j / M) else 0 := fun m ↦ by
        have hsr : scaleRadius K M j m = (1 + (m.val : ℝ) / M) * δ j := scaleRadius_def K M j m
        have hbz : (b z - d) + d = b z := sub_add_cancel _ _
        rw [hsr, hbz]
        split_ifs with hc
        · have hle := scaleRadius_le_two_mul_zpow K M j m
          rw [hsr] at hle
          have h32 : 16 * ((1 + (m.val : ℝ) / M) * δ j) ≤ 32 * δ j := by linarith
          have hmul : 32 * (M : ℝ) * (δ j / M) = 32 * δ j := by field_simp
          linarith
        · exact le_rfl
      have hcard := card_filter_scale_interval_mul_le hM (hδ_pos j) hstep (x := b z - d)
      have hbx : (b z - d) + 5 / 4 * d = b z + d / 4 := by ring
      rw [hbx, ← hδ_succ j] at hcard
      calc
        (∑ m : Fin M, if b z - d ≤ scaleRadius K M j m ∧ scaleRadius K M j m < b z then
              16 * scaleRadius K M j m else 0)
            ≤ ∑ m : Fin M, if b z - d ≤ (1 + (m.val : ℝ) / M) * δ j ∧
                (1 + (m.val : ℝ) / M) * δ j < (b z - d) + d then
                32 * (M : ℝ) * (δ j / M) else 0 :=
              Finset.sum_le_sum fun m _ ↦ hscale m
        _ = 32 * (M : ℝ) *
              ((((Finset.univ : Finset (Fin M)).filter fun m ↦
                b z - d ≤ (1 + (m.val : ℝ) / M) * δ j ∧
                (1 + (m.val : ℝ) / M) * δ j < (b z - d) + d).card : ℝ) * (δ j / M)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              ring
        _ ≤ 32 * (M : ℝ) *
              max 0 (min (b z + d / 4) (δ (j + 1)) - max (b z - d) (δ j)) := by
              refine mul_le_mul_of_nonneg_left hcard (by positivity)
    have hsum_j :
        (∑ j : Fin (2 * K), ∑ m : Fin M,
          if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
            16 * scaleRadius K M j.val m else 0) ≤
        40 * (M : ℝ) * d := by
      calc
        ∑ j : Fin (2 * K), ∑ m : Fin M,
            (if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
              16 * scaleRadius K M j.val m else 0)
            ≤ ∑ j : Fin (2 * K), 32 * (M : ℝ) *
                max 0 (min (b z + d / 4) (δ (j.val + 1)) - max (b z - d) (δ j.val)) :=
              Finset.sum_le_sum fun j _ ↦ hj_bound j.val j.isLt
        _ = 32 * (M : ℝ) * ∑ j ∈ Finset.range (2 * K),
                max 0 (min (b z + d / 4) (δ (j + 1)) - max (b z - d) (δ j)) := by
              rw [← Finset.mul_sum]
              congr 1
              exact Fin.sum_univ_eq_sum_range
                (fun j ↦ max 0 (min (b z + d / 4) (δ (j + 1)) - max (b z - d) (δ j))) (2 * K)
        _ ≤ 32 * (M : ℝ) * ((b z + d / 4) - (b z - d)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact sum_clamped_sub_le (by linarith) hδ_mono (2 * K)
        _ = 40 * (M : ℝ) * d := by ring
    have hfactor :
        (∑ j : Fin (2 * K), ∑ m : Fin M,
          if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
            16 * scaleRadius K M j.val m * c_z else 0) =
        (∑ j : Fin (2 * K), ∑ m : Fin M,
          if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
            16 * scaleRadius K M j.val m else 0) * c_z := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right hsum_j hc_z
  calc
    ∑ m : Fin M, ∑ π : (V ≃ Fin n),
        (paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t).pairDist u v
        ≤ ∑ j : Fin (2 * K), ∑ m : Fin M, 16 * scaleRadius K M j.val m *
            (((Finset.univ : Finset (V ≃ Fin n)).filter fun π ↦
              u ∈ survivingSet w hw_nn K M L h π m t ∧
              v ∈ survivingSet w hw_nn K M L h π m t ∧
              clusterCenter w hw_nn K M h π m t j.val u ≠
                clusterCenter w hw_nn K M h π m t j.val v).card : ℝ) := hstep1
    _ ≤ ∑ j : Fin (2 * K), ∑ m : Fin M, ∑ z : V,
          if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
            16 * scaleRadius K M j.val m *
              ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ))
          else 0 := Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦ hterm j m
    _ = ∑ z : V, ∑ j : Fin (2 * K), ∑ m : Fin M,
          if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
            16 * scaleRadius K M j.val m *
              ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ))
          else 0 := by
        simp_rw [fun j : Fin (2 * K) ↦ Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (m : Fin M) (z : V) ↦
            if b z - d ≤ scaleRadius K M j.val m ∧ scaleRadius K M j.val m < b z then
              16 * scaleRadius K M j.val m *
                ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ))
            else 0)]
        exact Finset.sum_comm
    _ ≤ ∑ z : V, (40 * (M : ℝ) * d) *
          ((Fintype.card (V ≃ Fin n) : ℝ) / (hopRank a π₀ z : ℝ)) :=
        Finset.sum_le_sum fun z _ ↦ hz_sum z
    _ = 40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) * d *
          ∑ z : V, ((hopRank a π₀ z : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        ring
    _ ≤ 40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) * d * (harmonic n : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_inv_hopRank_le_harmonic a π₀) ?_
        positivity
    _ = 40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) * (harmonic n : ℝ) * d := by ring

/-- **Haeupler–Hershkowitz–Zuzic Hop-Constrained Partial Tree Embedding Theorem**: for every
polynomial weight-bound exponent `C : ℝ`, there exist universal constants `c_hop ≥ 1` and
`c_dist ≥ 1` such that every finite nonempty complete graph `completeGraph V` with
`C`-polynomially bounded edge weights `w`, every hop budget `h ≥ 1`, and every exclusion
parameter `0 < ε < 1 / 3` admits an `h`-hop partial tree embedding distribution with hop stretch
`c_hop * (Real.log (|V| + 2)) ^ 3 / ε`, exclusion probability `ε`, and expected distance stretch
`c_dist * Real.log (|V| + 2) * Real.log (Real.log (|V| + 2) / ε)`. -/
theorem haeuplerHershkowitzZuzic_partialEmbeddingDistrib (C : ℝ) :
    ∃ c_hop c_dist : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_dist ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] {w : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights C w →
        ∀ {h : ℕ}, 1 ≤ h → ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3 →
          ∃ 𝒯 : PMF ((completeGraph V).WeightedPartialTreeEmbedding),
            IsHopPartialEmbeddingDistrib (completeGraph V) (fun u v ↦ w s(u, v)) h
              (c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε)
              ε
              (c_dist * Real.log ((Fintype.card V : ℝ) + 2) *
                Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε))
              𝒯 := by
  let C₀ := max C 0
  let c_hop := 4 * (4 * C₀ + 9) * (8 * C₀ + 20) + 1
  refine ⟨c_hop, 80, ?_, by norm_num, ?_⟩
  · have hC₀ : 0 ≤ C₀ := le_max_right C 0
    dsimp only [c_hop]; nlinarith
  · intro V _ _ w hw_poly h hh ε hε0 hε1
    classical
    have hlog1 : 1 < Real.log ((Fintype.card V : ℝ) + 2) := one_lt_log_card_add_two
    have hlog2 : 1 < Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε) :=
      one_lt_log_log_card_add_two_div hε0 hε1
    let β := c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε
    let α := 80 * Real.log ((Fintype.card V : ℝ) + 2) *
      Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε)
    have hC₀ : 0 ≤ C₀ := le_max_right C 0
    have hc_hop : 1 ≤ c_hop := by dsimp only [c_hop]; nlinarith
    have hβ1 : 1 ≤ β := by
      have hpow : 1 ≤ (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 := one_le_pow₀ hlog1.le
      have hnum : 1 ≤ c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 := by nlinarith
      rw [le_div_iff₀ hε0]; linarith
    have hα1 : 1 ≤ α := by
      have h1 : 1 ≤ 80 * Real.log ((Fintype.card V : ℝ) + 2) := by linarith
      nlinarith
    have hw_nn : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y) :=
      fun _ _ hxy ↦ (hw_poly.pos ((mem_edgeSet (G := completeGraph V)).mpr hxy)).le
    rcases subsingleton_or_nontrivial V with hsub | hnontriv
    · let r : V := Classical.arbitrary V
      let hle : starGraph r ≤ completeGraph V := starGraph_le_iff.mpr fun _ hne ↦ hne
      let T := WeightedPartialTreeEmbedding.ofWeightedSpanningTree
        (isTree_starGraph r) hle w hw_nn
      have hmem : ∀ x : V, x ∈ T.vertices := fun x ↦
        (PartialTreeEmbedding.ofSpanningTree_vertices (isTree_starGraph r) hle).symm ▸
          Set.mem_univ x
      refine ⟨PMF.pure T, hβ1, hε0, hα1, ?_, ?_, ?_⟩
      · intro T' hT'
        rw [PMF.support_pure, Set.mem_singleton_iff] at hT'
        subst hT'
        refine ⟨WeightedPartialTreeEmbedding.ofWeightedSpanningTree_isDominating _ _ _ _,
          fun a b ↦ ?_⟩
        have heq : a = b := Subtype.ext (Subsingleton.elim a.val b.val)
        subst heq
        simp only [PartialTreeEmbedding.walk_self, Walk.length_nil, Nat.cast_zero]
        exact mul_nonneg (zero_le_one.trans hβ1) (Nat.cast_nonneg h)
      · intro v
        rw [pure_indicator_tsum_toReal_eq_one T (hmem v)]
        linarith
      · intro u v d hd
        have heq : u = v := Subsingleton.elim u v
        subst heq
        have hsing := pure_pairDist_summable_tsum T u u
        refine ⟨hsing.1, hsing.2.le.trans ?_⟩
        rw [WeightedPartialTreeEmbedding.pairDist_self]
        have hnn := hopWeightedDist_nonneg hw_nn h u u
        rw [hd] at hnn
        exact mul_nonneg (zero_le_one.trans hα1) (WithTop.coe_nonneg.mp hnn)
    · have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
      have hC : 0 ≤ C := hw_poly.1
      have hC₀_eq : C₀ = C := max_eq_left hC
      let n := Fintype.card V
      let K := scaleExp n C
      let M := numScaleShifts n C
      let L := numScales n C
      let T := numHopShifts n C ε
      have hM : 1 ≤ M := one_le_numScaleShifts n C
      have hT : 1 ≤ T := one_le_numHopShifts n C ε
      let Ω := (V ≃ Fin n) × Fin M × Fin T
      have hΩ : Nonempty Ω := ⟨(Fintype.equivFin V, ⟨0, hM⟩, ⟨0, hT⟩)⟩
      let φ : Ω → (completeGraph V).WeightedPartialTreeEmbedding := fun ω ↦
        paddedWeightedEmbedding hw_poly hw_nn hC hn hh ω.1 ω.2.1 ω.2.2.val
      let 𝒯 : PMF ((completeGraph V).WeightedPartialTreeEmbedding) := (uniformFintype Ω).map φ
      refine ⟨𝒯, hβ1, hε0, hα1, ?_, ?_, ?_⟩
      · intro E hE
        rw [PMF.mem_support_map_iff] at hE
        obtain ⟨⟨π, m, t⟩, _, rfl⟩ := hE
        refine ⟨paddedWeightedEmbedding_isDominating hw_poly hw_nn hC hn hh π m t.val T t.isLt,
          fun a b ↦ ?_⟩
        have hlen := paddedWeightedEmbedding_walk_length_le
          hw_poly hw_nn hC hn hh π m t.val T t.isLt a b
        have hL_le : (L : ℝ) ≤ (4 * C + 9) * Real.log ((n : ℝ) + 2) := numScales_le hn hC
        have hT_le : (T : ℝ) ≤ (8 * C + 19) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε :=
          numHopShifts_le hn hC hε0 hε1
        have h1_le : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ 2 / ε := by
          have hpow : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := one_le_pow₀ hlog1.le
          rw [le_div_iff₀ hε0]
          linarith
        have hT1_le : (T : ℝ) + 1 ≤ (8 * C + 20) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε := by
          calc
            (T : ℝ) + 1
                ≤ (8 * C + 19) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε +
                    (Real.log ((n : ℝ) + 2)) ^ 2 / ε := add_le_add hT_le h1_le
            _ = (8 * C + 20) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε := by ring
        have h4LT_le : 4 * (L : ℝ) * ((T : ℝ) + 1) ≤ β := by
          calc
            4 * (L : ℝ) * ((T : ℝ) + 1)
                ≤ 4 * ((4 * C + 9) * Real.log ((n : ℝ) + 2)) *
                    ((8 * C + 20) * (Real.log ((n : ℝ) + 2)) ^ 2 / ε) := by
                  gcongr
            _ = (4 * (4 * C + 9) * (8 * C + 20)) * (Real.log ((n : ℝ) + 2)) ^ 3 / ε := by ring
            _ ≤ c_hop * (Real.log ((n : ℝ) + 2)) ^ 3 / ε := by
                  gcongr
                  dsimp only [c_hop]
                  rw [hC₀_eq]
                  linarith
        have hlen_r : ((paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t.val).walk a b).length ≤
            (4 * (L : ℝ) * ((T : ℝ) + 1)) * (h : ℝ) := by
          have hcast : (((paddedWeightedEmbedding hw_poly hw_nn hC hn hh π m t.val).walk a b).length
              : ℝ) ≤ ((4 * L * (T + 1) * h : ℕ) : ℝ) := by exact_mod_cast hlen
          push_cast at hcast
          linarith [hcast]
        exact hlen_r.trans (mul_le_mul_of_nonneg_right h4LT_le (Nat.cast_nonneg h))
      · intro v
        rw [toReal_tsum_indicator_uniformFintype_map φ {E | v ∈ E.vertices}]
        have hnot_le : (Nat.card {ω : Ω //
              v ∉ survivingSet w hw_nn K M L h ω.1 ω.2.1 ω.2.2.val} : ℝ) ≤
            ε * Fintype.card Ω := card_filter_not_mem_survivingSet_le hw_nn hh hε0 v
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnot_le
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset Ω))
          (p := fun ω : Ω ↦ φ ω ∈ ({E : (completeGraph V).WeightedPartialTreeEmbedding |
            v ∈ E.vertices} : Set _))
        have hnot_eq : ((Finset.univ : Finset Ω).filter fun ω ↦
            ¬ φ ω ∈ ({E : (completeGraph V).WeightedPartialTreeEmbedding |
              v ∈ E.vertices} : Set _)) =
            (Finset.univ : Finset Ω).filter fun ω ↦
              v ∉ survivingSet w hw_nn K M L h ω.1 ω.2.1 ω.2.2.val := by
          ext ω; dsimp only [φ, n, K, L]; simp [paddedWeightedEmbedding_vertices]
        rw [hnot_eq] at hpart
        have hpart_r : (((Finset.univ : Finset Ω).filter fun ω ↦
            φ ω ∈ ({E : (completeGraph V).WeightedPartialTreeEmbedding |
              v ∈ E.vertices} : Set _)).card : ℝ) +
            (((Finset.univ : Finset Ω).filter fun ω ↦
              v ∉ survivingSet w hw_nn K M L h ω.1 ω.2.1 ω.2.2.val).card : ℝ) =
            Fintype.card Ω := by exact_mod_cast hpart
        have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
        rw [le_div_iff₀ hΩ_pos]
        linarith
      · intro u v d hd
        obtain ⟨hs, heq⟩ := summable_and_tsum_uniformFintype_map φ
          (fun E ↦ E.pairDist u v) (fun E ↦ E.pairDist_nonneg u v)
        refine ⟨hs, heq.le.trans ?_⟩
        by_cases huv : u = v
        · subst huv
          have hsum0 : ∑ ω : Ω, (φ ω).pairDist u u = 0 :=
            Finset.sum_eq_zero fun ω _ ↦ WeightedPartialTreeEmbedding.pairDist_self (φ ω) u
          rw [hsum0, zero_div]
          have hnn := hopWeightedDist_nonneg hw_nn h u u
          rw [hd] at hnn
          exact mul_nonneg (zero_le_one.trans hα1) (WithTop.coe_nonneg.mp hnn)
        · have hd_eq : completeHopDist w h u v = d := completeHopDist_eq_of_eq_coe hd
          have hd_nn : 0 ≤ d := by
            have hnn := hopWeightedDist_nonneg hw_nn h u v
            rw [hd] at hnn
            exact WithTop.coe_nonneg.mp hnn
          let π₀ : V ≃ Fin n := Fintype.equivFin V
          have hsum_t : ∀ t : Fin T,
              ∑ m : Fin M, ∑ π : (V ≃ Fin n), (φ (π, m, t)).pairDist u v ≤
                40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) * (harmonic n : ℝ) * d :=
            fun t ↦ sum_perm_scale_pairDist_le hw_poly hw_nn hC hn hh π₀ t.val huv hd_eq
          have hsum_Ω : ∑ ω : Ω, (φ ω).pairDist u v ≤
              (T : ℝ) * (40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) *
                (harmonic n : ℝ) * d) := by
            have hsplit : ∑ ω : Ω, (φ ω).pairDist u v =
                ∑ t : Fin T, ∑ m : Fin M, ∑ π : (V ≃ Fin n), (φ (π, m, t)).pairDist u v := by
              rw [Fintype.sum_prod_type]
              simp_rw [Fintype.sum_prod_type]
              rw [Finset.sum_comm]
              calc
                ∑ m : Fin M, ∑ π : (V ≃ Fin n), ∑ t : Fin T, (φ (π, m, t)).pairDist u v
                    = ∑ m : Fin M, ∑ t : Fin T, ∑ π : (V ≃ Fin n),
                        (φ (π, m, t)).pairDist u v :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ t : Fin T, ∑ m : Fin M, ∑ π : (V ≃ Fin n),
                      (φ (π, m, t)).pairDist u v :=
                      Finset.sum_comm
            rw [hsplit]
            calc
              ∑ t : Fin T, ∑ m : Fin M, ∑ π : (V ≃ Fin n), (φ (π, m, t)).pairDist u v
                  ≤ ∑ _t : Fin T,
                      40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) * (harmonic n : ℝ) * d :=
                    Finset.sum_le_sum fun t _ ↦ hsum_t t
              _ = (T : ℝ) * (40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) *
                    (harmonic n : ℝ) * d) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
          have hcardΩ : (Fintype.card Ω : ℝ) =
              (Fintype.card (V ≃ Fin n) : ℝ) * (M : ℝ) * (T : ℝ) := by
            simp only [Ω, Fintype.card_prod, Fintype.card_fin]
            push_cast
            ring
          have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
          have hdiv_le : (∑ ω : Ω, (φ ω).pairDist u v) / Fintype.card Ω ≤
              40 * (harmonic n : ℝ) * d := by
            rw [div_le_iff₀ hΩ_pos]
            calc
              ∑ ω : Ω, (φ ω).pairDist u v
                  ≤ (T : ℝ) * (40 * (M : ℝ) * (Fintype.card (V ≃ Fin n) : ℝ) *
                      (harmonic n : ℝ) * d) := hsum_Ω
              _ = (40 * (harmonic n : ℝ) * d) * (Fintype.card Ω : ℝ) := by
                  rw [hcardΩ]; ring
          have hharm : (harmonic n : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
            have h1 := harmonic_le_one_add_log n
            have hlogn : Real.log n ≤ Real.log ((n : ℝ) + 2) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
            linarith
          have h80 : 40 * (harmonic n : ℝ) * d ≤ 80 * Real.log ((n : ℝ) + 2) * d := by
            have : 40 * (harmonic n : ℝ) ≤ 80 * Real.log ((n : ℝ) + 2) := by linarith
            exact mul_le_mul_of_nonneg_right this hd_nn
          have hα_mul : 80 * Real.log ((n : ℝ) + 2) * d ≤ α * d := by
            have hleft : 80 * Real.log ((n : ℝ) + 2) ≤ α := by
              have hnn : 0 ≤ 80 * Real.log ((n : ℝ) + 2) := by linarith
              calc
                80 * Real.log ((n : ℝ) + 2)
                    = (80 * Real.log ((n : ℝ) + 2)) * 1 := (mul_one _).symm
                _ ≤ (80 * Real.log ((n : ℝ) + 2)) *
                      Real.log (Real.log ((n : ℝ) + 2) / ε) :=
                    mul_le_mul_of_nonneg_left hlog2.le hnn
                _ = α := rfl
            exact mul_le_mul_of_nonneg_right hleft hd_nn
          exact hdiv_le.trans (h80.trans hα_mul)

end HaeuplerHershkowitzZuzicProof

/-! ### 4. Standard Specializations -/

section Corollaries

/-- The `1`-hop (`h = 1`) specialization of the Haeupler–Hershkowitz–Zuzic partial tree embedding
theorem. -/
theorem haeuplerHershkowitzZuzic_partialEmbeddingDistrib_one (C : ℝ) :
    ∃ c_hop c_dist : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_dist ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] {w : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights C w →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3 →
          ∃ 𝒯 : PMF ((completeGraph V).WeightedPartialTreeEmbedding),
            IsHopPartialEmbeddingDistrib (completeGraph V) (fun u v ↦ w s(u, v)) 1
              (c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε)
              ε
              (c_dist * Real.log ((Fintype.card V : ℝ) + 2) *
                Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε))
              𝒯 := by
  obtain ⟨c_hop, c_dist, hc_hop, hc_dist, hmain⟩ :=
    haeuplerHershkowitzZuzic_partialEmbeddingDistrib.{u} C
  exact ⟨c_hop, c_dist, hc_hop, hc_dist, fun {V} _ _ {w} hw {ε} hε0 hε1 ↦
    hmain hw le_rfl hε0 hε1⟩

/-- Expected `G`-walk weight corollary for weighted partial tree embeddings at `h = 1`: yields a
distribution `𝒯` over `(completeGraph V).WeightedPartialTreeEmbedding` with uniform walk-length
bound `c_hop * (Real.log (|V| + 2)) ^ 3 / ε`, vertex inclusion probability at least `1 - ε`, and
expected embedded walk weight at most
`c_dist * Real.log (|V| + 2) * Real.log (Real.log (|V| + 2) / ε) * w s(u, v)` for every pair
`u ≠ v`. -/
theorem haeuplerHershkowitzZuzic_partialEmbeddingDistrib_expected_walk_weight (C : ℝ) :
    ∃ c_hop c_dist : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_dist ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] {w : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights C w →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3 →
          ∃ 𝒯 : PMF ((completeGraph V).WeightedPartialTreeEmbedding),
            (∀ T ∈ 𝒯.support, ∀ u v : T.vertices,
              ((T.walk u v).length : ℝ) ≤
                c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε) ∧
            (∀ v : V, 1 - ε ≤
              (∑' T : (completeGraph V).WeightedPartialTreeEmbedding,
                ({T : (completeGraph V).WeightedPartialTreeEmbedding |
                  v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) ∧
            (∀ u v : V, u ≠ v →
              Summable (fun T : (completeGraph V).WeightedPartialTreeEmbedding ↦
                (𝒯 T).toReal * T.pairWalkWeight (fun x y ↦ w s(x, y)) u v) ∧
              (∑' T : (completeGraph V).WeightedPartialTreeEmbedding,
                (𝒯 T).toReal * T.pairWalkWeight (fun x y ↦ w s(x, y)) u v) ≤
                (c_dist * Real.log ((Fintype.card V : ℝ) + 2) *
                  Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε)) * w s(u, v)) := by
  obtain ⟨c_hop, c_dist, hc_hop, hc_dist, hmain⟩ :=
    haeuplerHershkowitzZuzic_partialEmbeddingDistrib_one.{u} C
  refine ⟨c_hop, c_dist, hc_hop, hc_dist, fun {V} _ _ {w} hw {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨𝒯, h𝒯⟩ := hmain hw hε0 hε1
  have hw_nonneg : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y) :=
    fun _ _ hxy ↦ (hw.pos ((mem_edgeSet (G := completeGraph V)).mpr hxy)).le
  refine ⟨𝒯, fun T hT u v ↦ by simpa using (h𝒯.2.2.2.1 T hT).2 u v, h𝒯.2.2.2.2.1,
    fun u v huv ↦ h𝒯.expected_walk_weight_le hw_nonneg
      (hopWeightedDist_eq_coe_of_adj_one (fun x y ↦ w s(x, y)) (by exact huv))⟩

/-- Projection of `haeuplerHershkowitzZuzic_partialEmbeddingDistrib_expected_walk_weight` onto
unweighted `PartialTreeEmbedding` via `𝒯.map (·.toPartialTreeEmbedding)`. -/
theorem haeuplerHershkowitzZuzic_partialTreeEmbedding_expected_walk_weight (C : ℝ) :
    ∃ c_hop c_dist : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_dist ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] {w : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights C w →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3 →
          ∃ 𝒯' : PMF ((completeGraph V).PartialTreeEmbedding),
            (∀ T ∈ 𝒯'.support, ∀ u v : T.vertices,
              ((T.walk u v).length : ℝ) ≤
                c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε) ∧
            (∀ v : V, 1 - ε ≤
              (∑' T : (completeGraph V).PartialTreeEmbedding,
                ({T : (completeGraph V).PartialTreeEmbedding |
                  v ∈ T.vertices} : Set _).indicator 𝒯' T).toReal) ∧
            (∀ u v : V, u ≠ v →
              Summable (fun T : (completeGraph V).PartialTreeEmbedding ↦
                (𝒯' T).toReal *
                  (by classical exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
                    (T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).weight (fun x y ↦ w s(x, y))
                  else 0)) ∧
              (∑' T : (completeGraph V).PartialTreeEmbedding,
                (𝒯' T).toReal *
                  (by classical exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
                    (T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).weight (fun x y ↦ w s(x, y))
                  else 0)) ≤
                (c_dist * Real.log ((Fintype.card V : ℝ) + 2) *
                  Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε)) * w s(u, v)) := by
  obtain ⟨c_hop, c_dist, hc_hop, hc_dist, hmain⟩ :=
    haeuplerHershkowitzZuzic_partialEmbeddingDistrib_expected_walk_weight.{u} C
  refine ⟨c_hop, c_dist, hc_hop, hc_dist, fun {V} _ _ {w} hw {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨𝒯, hlen, hcov, hwt⟩ := hmain hw hε0 hε1
  have hw_nonneg : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y) :=
    fun _ _ hxy ↦ (hw.pos ((mem_edgeSet (G := completeGraph V)).mpr hxy)).le
  let φ : (completeGraph V).WeightedPartialTreeEmbedding →
      (completeGraph V).PartialTreeEmbedding := fun T ↦ T.toPartialTreeEmbedding
  refine ⟨𝒯.map φ, ?_, ?_, ?_⟩
  · intro T' hT' u v
    rw [PMF.mem_support_map_iff] at hT'; obtain ⟨T, hT, rfl⟩ := hT'; exact hlen T hT u v
  · intro v
    have hind : ∑' T' : (completeGraph V).PartialTreeEmbedding,
        ({T' : (completeGraph V).PartialTreeEmbedding | v ∈ T'.vertices} : Set _).indicator
          (𝒯.map φ) T' =
        ∑' T : (completeGraph V).WeightedPartialTreeEmbedding,
          ({T : (completeGraph V).WeightedPartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator
            𝒯 T := by rw [pmf_map_indicator_tsum]; rfl
    rw [hind]; exact hcov v
  · intro u v huv
    obtain ⟨hs, hle⟩ := hwt u v huv
    let g : (completeGraph V).PartialTreeEmbedding → ℝ := fun T ↦ by
      classical
      exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
        (T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).weight (fun x y ↦ w s(x, y))
      else 0
    have hg_nn : ∀ T : (completeGraph V).PartialTreeEmbedding, 0 ≤ g T := fun T ↦ by
      classical dsimp only [g]; split_ifs
      · exact Walk.weight_nonneg hw_nonneg _
      · exact le_rfl
    have hg_eq : ∀ T : (completeGraph V).WeightedPartialTreeEmbedding,
        g (φ T) = T.pairWalkWeight (fun x y ↦ w s(x, y)) u v := fun T ↦ by
      dsimp only [g, φ]; rw [WeightedPartialTreeEmbedding.pairWalkWeight_def]
    obtain ⟨hs_map, htsum_eq⟩ := pmf_map_expected_nonneg 𝒯 φ g hg_nn
      (by simpa only [hg_eq] using hs)
    exact ⟨hs_map, by rw [htsum_eq]; simpa only [hg_eq] using hle⟩

/-- Unit-weight specialization (`C = 0`, `w = fun _ ↦ 1`) of the Haeupler–Hershkowitz–Zuzic
partial tree embedding theorem. -/
theorem haeuplerHershkowitzZuzic_partialEmbeddingDistrib_unit :
    ∃ c_hop c_dist : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_dist ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] {h : ℕ}, 1 ≤ h →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3 →
          ∃ 𝒯 : PMF ((completeGraph V).WeightedPartialTreeEmbedding),
            IsHopPartialEmbeddingDistrib (completeGraph V) (fun _ _ ↦ (1 : ℝ)) h
              (c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε)
              ε
              (c_dist * Real.log ((Fintype.card V : ℝ) + 2) *
                Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε))
              𝒯 := by
  obtain ⟨c_hop, c_dist, hc_hop, hc_dist, hmain⟩ :=
    haeuplerHershkowitzZuzic_partialEmbeddingDistrib.{u} 0
  refine ⟨c_hop, c_dist, hc_hop, hc_dist, fun {V} _ _ {h} hh {ε} hε0 hε1 ↦ ?_⟩
  exact hmain (exists_pure_hopPartialEmbeddingDistrib_completeGraph_unit hh hε0).1 hh hε0 hε1

end Corollaries

end SimpleGraph
