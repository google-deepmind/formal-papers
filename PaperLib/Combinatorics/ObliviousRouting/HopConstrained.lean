/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ObliviousRouting.PartialTreeEmbedding

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hop-Constrained Oblivious Routing and Tree-Based Congestion Transfer

This module develops infrastructure (under standard Lean axioms) for hop-constrained oblivious
routing on finite graphs:

1. **Routing schemes, expected edge flow, and congestion**: `SimpleGraph.HopRoutingScheme`,
   `SimpleGraph.PartialHopRoutingScheme`, `SimpleGraph.walkExpectedEdgeCount`,
   `SimpleGraph.hopFlowENN`, `SimpleGraph.hopCongestionENN`, cycle simplification via
   `SimpleGraph.bypassScheme`, guarded hop-constrained optimal congestion
   `SimpleGraph.optHopCongestion`, `SimpleGraph.IsHopObliviousRouting`, and
   `SimpleGraph.IsPartialHopObliviousRouting`.
2. **Unit-capacity demand $\mathcal{D}^{(1)}$ and tree-based routing reduction**:
   `SimpleGraph.d1Demand`, `SimpleGraph.optHopCongestion_d1Demand_le_two`,
   `SimpleGraph.treeBasedRouting`, and the standard Lean axioms transfer theorems
   `SimpleGraph.hopCongestionENN_treeBasedRouting_le_half_mul_of_d1Demand` and
   `SimpleGraph.hopCongestionENN_treeBasedRouting_le_of_d1Demand`.
3. **Polynomial weight bounds and logarithmic positivity**:
   `SimpleGraph.HasPolyBoundedWeights`, `SimpleGraph.one_lt_log_card_add_two`, and
   `SimpleGraph.one_lt_log_log_card_add_two_div`.
4. **Nontrivial positive and negative witnesses**: an optimal `(β = 1, α = 1)` 1-hop oblivious
   routing on `completeGraph (Fin 2)` and impossibility / `⊤`-congestion witnesses on
   `⊥ : SimpleGraph (Fin 2)`.
-/

@[expose] public section

open Finset Function
open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### 1. Hop-Constrained Routing Schemes, Expected Flow, and Congestion -/

section HopRouting

variable {V : Type*}

/-- A probabilistic routing scheme `R` assigns a probability mass function `R s t` over
`G.Walk s t` to every pair `(s, t)` of vertices. -/
abbrev HopRoutingScheme (G : SimpleGraph V) := ∀ u v : V, PMF (G.Walk u v)

/-- A partial `h`-hop routing scheme assigns a walk distribution to every pair within unweighted
hop distance `h`. -/
abbrev PartialHopRoutingScheme (G : SimpleGraph V) (h : ℕ) :=
  ∀ u v : V, G.edist u v ≤ h → PMF (G.Walk u v)

/-- Every nonempty graph admitting a `HopRoutingScheme` is connected. -/
theorem HopRoutingScheme.connected [Nonempty V] {G : SimpleGraph V} (R : G.HopRoutingScheme) :
    G.Connected :=
  ⟨fun u v ↦ ⟨(R u v).support_nonempty.some⟩⟩

/-- Expected multiplicity of edge `e : Sym2 V` under a walk distribution `μ : PMF (G.Walk u v)`,
measured in `ℝ≥0∞` so expectations always converge without truncation artifacts. -/
noncomputable def walkExpectedEdgeCount {G : SimpleGraph V} {u v : V}
    (μ : PMF (G.Walk u v)) (e : Sym2 V) : ℝ≥0∞ :=
  ∑' p : G.Walk u v, μ p * (p.edgeCount e : ℝ≥0∞)

lemma walkExpectedEdgeCount_def {G : SimpleGraph V} {u v : V}
    (μ : PMF (G.Walk u v)) (e : Sym2 V) :
    walkExpectedEdgeCount μ e = ∑' p : G.Walk u v, μ p * (p.edgeCount e : ℝ≥0∞) := rfl

@[simp, grind =]
lemma walkExpectedEdgeCount_pure {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    walkExpectedEdgeCount (PMF.pure p) e = (p.edgeCount e : ℝ≥0∞) := by
  classical
  rw [walkExpectedEdgeCount_def, tsum_eq_single p]
  · simp
  · intro q hq
    simp [hq]

/-- Expected edge multiplicity transforms linearly along `PMF.map`. -/
lemma walkExpectedEdgeCount_map {α : Type*} {G : SimpleGraph V} {u v : V}
    (μ : PMF α) (g : α → G.Walk u v) (e : Sym2 V) :
    walkExpectedEdgeCount (μ.map g) e = ∑' a : α, μ a * ((g a).edgeCount e : ℝ≥0∞) := by
  classical
  rw [walkExpectedEdgeCount_def]
  have h1 : ∀ p : G.Walk u v, (μ.map g) p * (p.edgeCount e : ℝ≥0∞) =
      ∑' a : α, if p = g a then μ a * ((g a).edgeCount e : ℝ≥0∞) else 0 := fun p ↦ by
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (g a)]
  · simp
  · intro p hp
    simp [hp]

/-- Bypassing cycles never increases expected edge multiplicity. -/
theorem walkExpectedEdgeCount_bypass_le [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (μ : PMF (G.Walk u v)) (e : Sym2 V) :
    walkExpectedEdgeCount (μ.map Walk.bypass) e ≤ walkExpectedEdgeCount μ e := by
  rw [walkExpectedEdgeCount_map, walkExpectedEdgeCount_def]
  refine tsum_le_tsum fun p ↦ ?_
  gcongr
  exact Nat.cast_le.mpr (p.edgeCount_bypass_le e)

/-- If every walk in `μ.support` has length at most `B`, then `walkExpectedEdgeCount μ e ≤ B`. -/
theorem walkExpectedEdgeCount_le_of_length_le {G : SimpleGraph V} {u v : V}
    {μ : PMF (G.Walk u v)} {B : ℝ}
    (hlen : ∀ p ∈ μ.support, (p.length : ℝ) ≤ B) (e : Sym2 V) :
    walkExpectedEdgeCount μ e ≤ ENNReal.ofReal B := by
  rw [walkExpectedEdgeCount_def]
  calc
    ∑' p : G.Walk u v, μ p * (p.edgeCount e : ℝ≥0∞)
        ≤ ∑' p : G.Walk u v, μ p * ENNReal.ofReal B := by
          refine tsum_le_tsum fun p ↦ ?_
          by_cases hp : p ∈ μ.support
          · gcongr
            have hcnt : (p.edgeCount e : ℝ) ≤ B := by
              classical
              have hc : p.edgeCount e ≤ p.length := by
                rw [Walk.edgeCount_def, ← Walk.length_edges]
                exact List.count_le_length
              exact (Nat.cast_le.mpr hc).trans (hlen p hp)
            simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcnt
          · simp [(μ.apply_eq_zero_iff p).2 hp]
    _ = ENNReal.ofReal B := by
          rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- Exact real expectation formula when every walk in `μ.support` has length at most `B`. -/
theorem walkExpectedEdgeCount_eq_ofReal_of_length_le {G : SimpleGraph V} {u v : V}
    {μ : PMF (G.Walk u v)} {B : ℝ}
    (hlen : ∀ p ∈ μ.support, (p.length : ℝ) ≤ B) (e : Sym2 V) :
    Summable (fun p : G.Walk u v ↦ (μ p).toReal * (p.edgeCount e : ℝ)) ∧
      walkExpectedEdgeCount μ e =
        ENNReal.ofReal (∑' p : G.Walk u v, (μ p).toReal * (p.edgeCount e : ℝ)) := by
  have hne : walkExpectedEdgeCount μ e ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (walkExpectedEdgeCount_le_of_length_le hlen e)
  have hsum_enn : ∑' p : G.Walk u v, μ p * (p.edgeCount e : ℝ≥0∞) ≠ ⊤ := hne
  have htoReal : ∀ p : G.Walk u v,
      (μ p * (p.edgeCount e : ℝ≥0∞)).toReal = (μ p).toReal * (p.edgeCount e : ℝ) := fun p ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hsumm : Summable (fun p : G.Walk u v ↦ (μ p).toReal * (p.edgeCount e : ℝ)) := by
    simpa only [htoReal] using ENNReal.summable_toReal hsum_enn
  refine ⟨hsumm, ?_⟩
  have htsum : ∑' p : G.Walk u v, (μ p).toReal * (p.edgeCount e : ℝ) =
      (walkExpectedEdgeCount μ e).toReal := by
    simp_rw [← htoReal]
    rw [← ENNReal.tsum_toReal_eq (fun p ↦ ENNReal.mul_ne_top (μ.apply_ne_top p)
      (ENNReal.natCast_ne_top _)), walkExpectedEdgeCount_def]
  rw [htsum, ENNReal.ofReal_toReal hne]

/-- Expected multicommodity edge flow `flow(D, R)_e` in `ℝ≥0∞`. -/
noncomputable def hopFlowENN [Fintype V] (G : SimpleGraph V) (D : V → V → ℝ)
    (R : G.HopRoutingScheme) (e : Sym2 V) : ℝ≥0∞ :=
  ∑ s : V, ∑ t : V, ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t) e

lemma hopFlowENN_def [Fintype V] (G : SimpleGraph V) (D : V → V → ℝ) (R : G.HopRoutingScheme)
    (e : Sym2 V) :
    hopFlowENN G D R e =
      ∑ s : V, ∑ t : V, ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t) e := rfl

/-- Monotonicity of `hopFlowENN` in nonnegative demands. -/
theorem hopFlowENN_mono_demand [Fintype V] {G : SimpleGraph V} {D₁ D₂ : V → V → ℝ}
    (hD : ∀ s t, D₁ s t ≤ D₂ s t) (R : G.HopRoutingScheme) (e : Sym2 V) :
    hopFlowENN G D₁ R e ≤ hopFlowENN G D₂ R e := by
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  gcongr
  exact hD s t

/-- Additivity of `hopFlowENN` under nonnegative demand sums. -/
theorem hopFlowENN_add [Fintype V] {G : SimpleGraph V} {D₁ D₂ : V → V → ℝ}
    (hD₁ : ∀ s t, 0 ≤ D₁ s t) (hD₂ : ∀ s t, 0 ≤ D₂ s t) (R : G.HopRoutingScheme) (e : Sym2 V) :
    hopFlowENN G (fun s t ↦ D₁ s t + D₂ s t) R e =
      hopFlowENN G D₁ R e + hopFlowENN G D₂ R e := by
  simp only [hopFlowENN_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ENNReal.ofReal_add (hD₁ s t) (hD₂ s t), add_mul]

/-- Scaling invariance of `hopFlowENN` for `0 ≤ γ`. -/
theorem hopFlowENN_smul [Fintype V] {G : SimpleGraph V} {γ : ℝ} (hγ : 0 ≤ γ)
    (D : V → V → ℝ) (R : G.HopRoutingScheme) (e : Sym2 V) :
    hopFlowENN G (fun s t ↦ γ * D s t) R e = ENNReal.ofReal γ * hopFlowENN G D R e := by
  simp only [hopFlowENN_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ENNReal.ofReal_mul hγ, mul_assoc]

/-- Congestion of an `ℝ≥0∞` edge flow `f` with respect to edge capacities `c : Sym2 V → ℝ`. -/
noncomputable def hopCongestionENN (G : SimpleGraph V) (c : Sym2 V → ℝ) (f : Sym2 V → ℝ≥0∞) :
    ℝ≥0∞ :=
  ⨆ e ∈ G.edgeSet, f e / ENNReal.ofReal (c e)

lemma hopCongestionENN_def (G : SimpleGraph V) (c : Sym2 V → ℝ) (f : Sym2 V → ℝ≥0∞) :
    hopCongestionENN G c f = ⨆ e ∈ G.edgeSet, f e / ENNReal.ofReal (c e) := rfl

/-- Characterization of `hopCongestionENN G c f ≤ B` under strictly positive edge capacities. -/
theorem hopCongestionENN_le_iff {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 < c e) {f : Sym2 V → ℝ≥0∞} {B : ℝ≥0∞} :
    hopCongestionENN G c f ≤ B ↔ ∀ e ∈ G.edgeSet, f e ≤ B * ENNReal.ofReal (c e) := by
  rw [hopCongestionENN_def, iSup₂_le_iff]
  refine forall₂_congr fun e he ↦ ?_
  have hpos : ENNReal.ofReal (c e) ≠ 0 := (ENNReal.ofReal_pos.mpr (hc e he)).ne'
  exact ENNReal.div_le_iff hpos ENNReal.ofReal_ne_top

/-- Triangle inequality for `hopCongestionENN`. -/
theorem hopCongestionENN_add_le (G : SimpleGraph V) (c : Sym2 V → ℝ) (f₁ f₂ : Sym2 V → ℝ≥0∞) :
    hopCongestionENN G c (fun e ↦ f₁ e + f₂ e) ≤
      hopCongestionENN G c f₁ + hopCongestionENN G c f₂ := by
  simp only [hopCongestionENN_def, iSup₂_le_iff]
  intro e he
  rw [ENNReal.add_div]
  exact add_le_add (le_iSup₂_of_le e he le_rfl) (le_iSup₂_of_le e he le_rfl)

/-- Homogeneity of `hopCongestionENN` under `a : ℝ≥0∞`. -/
theorem hopCongestionENN_smul {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 < c e) (a : ℝ≥0∞) (f : Sym2 V → ℝ≥0∞) :
    hopCongestionENN G c (fun e ↦ a * f e) = a * hopCongestionENN G c f := by
  by_cases ha : a = 0
  · subst ha; simp [hopCongestionENN_def]
  · refine le_antisymm ?_ ?_
    · rw [hopCongestionENN_le_iff hc]
      intro e he
      calc
        a * f e ≤ a * (hopCongestionENN G c f * ENNReal.ofReal (c e)) := by
          gcongr
          exact (hopCongestionENN_le_iff hc).mp le_rfl e he
        _ = (a * hopCongestionENN G c f) * ENNReal.ofReal (c e) := by ring
    · by_cases htop : a = ⊤
      · subst htop
        by_cases h0 : hopCongestionENN G c f = 0
        · simp [h0]
        · rw [ENNReal.top_mul h0]
          have hex : ∃ e ∈ G.edgeSet, f e ≠ 0 := by
            by_contra hall
            push Not at hall
            apply h0
            refine le_antisymm ?_ bot_le
            rw [hopCongestionENN_def, iSup₂_le_iff]
            intro e he
            simp [hall e he]
          obtain ⟨e, he, hfe⟩ := hex
          have htop_e : (⊤ * f e) / ENNReal.ofReal (c e) = ⊤ := by
            rw [ENNReal.top_mul hfe, ENNReal.top_div]
            simp [ENNReal.ofReal_ne_top]
          calc
            ⊤ = (⊤ * f e) / ENNReal.ofReal (c e) := htop_e.symm
            _ ≤ hopCongestionENN G c fun e ↦ ⊤ * f e := by
              rw [hopCongestionENN_def]
              exact le_iSup₂_of_le e he le_rfl
      · have hle : hopCongestionENN G c f ≤ a⁻¹ * hopCongestionENN G c (fun e ↦ a * f e) := by
          rw [hopCongestionENN_le_iff hc]
          intro e he
          have hfe := (hopCongestionENN_le_iff hc).mp
            (le_rfl : hopCongestionENN G c (fun e ↦ a * f e) ≤ _) e he
          calc
            f e = a⁻¹ * (a * f e) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel ha htop, one_mul]
            _ ≤ a⁻¹ * (hopCongestionENN G c (fun e ↦ a * f e) * ENNReal.ofReal (c e)) := by
              gcongr
            _ = (a⁻¹ * hopCongestionENN G c (fun e ↦ a * f e)) * ENNReal.ofReal (c e) := by ring
        calc
          a * hopCongestionENN G c f
              ≤ a * (a⁻¹ * hopCongestionENN G c (fun e ↦ a * f e)) := by gcongr
          _ = hopCongestionENN G c (fun e ↦ a * f e) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel ha htop, one_mul]

/-- Simplifying walks via `Walk.bypass` produces an `IsPath`-supported routing scheme with no
larger flow or congestion. -/
noncomputable def bypassScheme {G : SimpleGraph V} (R : G.HopRoutingScheme) :
    G.HopRoutingScheme :=
  fun u v ↦ by classical exact (R u v).map Walk.bypass

/-- Every walk in `(bypassScheme R u v).support` is a simple path. -/
theorem bypassScheme_isPath {G : SimpleGraph V} (R : G.HopRoutingScheme) (u v : V)
    {p : G.Walk u v} (hp : p ∈ (bypassScheme R u v).support) : p.IsPath := by
  classical
  change p ∈ ((R u v).map Walk.bypass).support at hp
  rw [PMF.support_map] at hp
  obtain ⟨q, _, rfl⟩ := hp
  exact q.bypass_isPath

/-- If `R u v` is supported on walks of length at most `B`, so is `bypassScheme R u v`. -/
theorem bypassScheme_length_le {G : SimpleGraph V} (R : G.HopRoutingScheme) {u v : V} {B : ℝ}
    (hB : ∀ q ∈ (R u v).support, (q.length : ℝ) ≤ B)
    {p : G.Walk u v} (hp : p ∈ (bypassScheme R u v).support) : (p.length : ℝ) ≤ B := by
  classical
  change p ∈ ((R u v).map Walk.bypass).support at hp
  rw [PMF.support_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (Nat.cast_le.mpr (Walk.length_bypass_le_length q)).trans (hB q hq)

/-- Bypassing cycles in `bypassScheme` never increases expected edge multiplicity. -/
theorem walkExpectedEdgeCount_bypassScheme_le {G : SimpleGraph V} (R : G.HopRoutingScheme)
    (u v : V) (e : Sym2 V) :
    walkExpectedEdgeCount (bypassScheme R u v) e ≤ walkExpectedEdgeCount (R u v) e := by
  classical
  exact walkExpectedEdgeCount_bypass_le (R u v) e

/-- Bypassing cycles never increases multicommodity edge flow. -/
theorem hopFlowENN_bypassScheme_le [Fintype V] {G : SimpleGraph V}
    (D : V → V → ℝ) (R : G.HopRoutingScheme) (e : Sym2 V) :
    hopFlowENN G D (bypassScheme R) e ≤ hopFlowENN G D R e := by
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  gcongr
  exact walkExpectedEdgeCount_bypassScheme_le R s t e

/-- Bypassing cycles never increases edge congestion. -/
theorem hopCongestionENN_bypassScheme_le [Fintype V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (D : V → V → ℝ) (R : G.HopRoutingScheme) :
    hopCongestionENN G c (hopFlowENN G D (bypassScheme R)) ≤
      hopCongestionENN G c (hopFlowENN G D R) :=
  iSup₂_le fun e he ↦ le_iSup₂_of_le e he
    (ENNReal.div_le_div_right (hopFlowENN_bypassScheme_le D R e) _)

/-- Optimal `h`-hop congestion `opt^(h)_G(D)` over routing distributions supported on walks of
length at most `h : ℕ∞` for all active demand pairs `(s, t)` (`0 < D s t`). Returns `⊤` when
some pair with positive demand has `G.edist s t > h`. -/
noncomputable def optHopCongestion [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ∞)
    (D : V → V → ℝ) : ℝ≥0∞ :=
  ⨅ (R : ∀ s t : V, 0 < D s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h}),
    hopCongestionENN G c fun e ↦
      ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
        else 0

lemma optHopCongestion_def [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ∞)
    (D : V → V → ℝ) :
    optHopCongestion G c h D =
      ⨅ (R : ∀ s t : V, 0 < D s t →
          {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h}),
        hopCongestionENN G c fun e ↦
          ∑ s : V, ∑ t : V,
            if hst : 0 < D s t then
              ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
            else 0 := rfl

private lemma optHopCongestion_le [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ∞)
    (D : V → V → ℝ)
    (R : ∀ s t : V, 0 < D s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h}) :
    optHopCongestion G c h D ≤ hopCongestionENN G c fun e ↦
      ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
        else 0 := by
  rw [optHopCongestion_def]
  exact iInf_le (fun R : ∀ s t : V, 0 < D s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h} ↦
    hopCongestionENN G c fun e ↦
      ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
        else 0) R

private lemma le_optHopCongestion_iff [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {h : ℕ∞} {D : V → V → ℝ} {B : ℝ≥0∞} :
    B ≤ optHopCongestion G c h D ↔
      ∀ R : ∀ s t : V, 0 < D s t →
          {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h},
        B ≤ hopCongestionENN G c fun e ↦
          ∑ s : V, ∑ t : V,
            if hst : 0 < D s t then
              ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
            else 0 := by
  rw [optHopCongestion_def, le_iInf_iff]

private lemma mul_optHopCongestion_eq_iInf [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (h : ℕ∞) (D : V → V → ℝ) {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) :
    a * optHopCongestion G c h D =
      ⨅ (R : ∀ s t : V, 0 < D s t →
          {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h}),
        a * hopCongestionENN G c fun e ↦
          ∑ s : V, ∑ t : V,
            if hst : 0 < D s t then
              ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
            else 0 := by
  rw [optHopCongestion_def, ENNReal.mul_iInf_of_ne ha0 hatop]

/-- If some demand pair `(s, t)` with `0 < D s t` has `(h : ℕ∞) < G.edist s t`, then
`optHopCongestion G c h D = ⊤`. -/
theorem optHopCongestion_eq_top_of_lt_edist [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {h : ℕ∞} {D : V → V → ℝ} {s t : V} (hst : 0 < D s t) (hed : h < G.edist s t) :
    optHopCongestion G c h D = ⊤ := by
  rw [optHopCongestion_def, iInf_eq_top]
  intro R
  obtain ⟨p, hp⟩ := (R s t hst).val.support_nonempty
  exact absurd (p.edist_le.trans ((R s t hst).property p hp)) hed.not_ge

/-- Any total `HopRoutingScheme` supported on `≤ h`-hop paths on active demand pairs upper-bounds
`optHopCongestion G c h D`. -/
theorem optHopCongestion_le_of_hopRoutingScheme [Fintype V] {G : SimpleGraph V}
    (c : Sym2 V → ℝ) {h : ℕ∞} {D : V → V → ℝ} {R : G.HopRoutingScheme}
    (hR : ∀ s t, 0 < D s t → ∀ p ∈ (R s t).support, (p.length : ℕ∞) ≤ h) :
    optHopCongestion G c h D ≤ hopCongestionENN G c (hopFlowENN G D R) := by
  let R' : ∀ s t : V, 0 < D s t → {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h} :=
    fun s t hst ↦ ⟨R s t, hR s t hst⟩
  refine (optHopCongestion_le G c h D R').trans_eq ?_
  congr 1; ext e
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with hst
  · rfl
  · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hst), zero_mul]

/-- Any deterministic walk family `p s t : G.Walk s t` of length `≤ h` for active demand pairs
upper-bounds `optHopCongestion G c h D`. -/
theorem optHopCongestion_le_of_walks [Fintype V] {G : SimpleGraph V} (c : Sym2 V → ℝ)
    {h : ℕ∞} {D : V → V → ℝ} (p : ∀ s t, 0 < D s t → G.Walk s t)
    (hp : ∀ s t (hst : 0 < D s t), ((p s t hst).length : ℕ∞) ≤ h) :
    optHopCongestion G c h D ≤
      hopCongestionENN G c fun e ↦
        ∑ s : V, ∑ t : V,
          if hst : 0 < D s t then ENNReal.ofReal (D s t) * ((p s t hst).edgeCount e : ℝ≥0∞)
          else 0 := by
  let R' : ∀ s t : V, 0 < D s t → {μ : PMF (G.Walk s t) // ∀ q ∈ μ.support, (q.length : ℕ∞) ≤ h} :=
    fun s t hst ↦ ⟨PMF.pure (p s t hst), fun q hq ↦ by
      have hqp : q = p s t hst := by simpa [PMF.mem_support_iff] using hq
      simpa [hqp] using hp s t hst⟩
  refine (optHopCongestion_le G c h D R').trans_eq ?_
  congr 1; ext e
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with hst
  · simp [R']
  · rfl

/-- Relaxing the hop budget `h₁ ≤ h₂` cannot increase `optHopCongestion`. -/
theorem optHopCongestion_anti_hop [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {h₁ h₂ : ℕ∞} (hh : h₁ ≤ h₂) (D : V → V → ℝ) :
    optHopCongestion G c h₂ D ≤ optHopCongestion G c h₁ D := by
  rw [le_optHopCongestion_iff]
  exact fun R ↦ optHopCongestion_le G c h₂ D fun s t hst ↦
    ⟨(R s t hst).val, fun p hp ↦ ((R s t hst).property p hp).trans hh⟩

/-- Bypassing cycles shows that `optHopCongestion` stabilizes once `h ≥ Fintype.card V`. -/
theorem optHopCongestion_eq_min_card [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (h : ℕ∞) (D : V → V → ℝ) :
    optHopCongestion G c h D = optHopCongestion G c (min h (Fintype.card V)) D := by
  refine le_antisymm (optHopCongestion_anti_hop G c (min_le_left _ _) D) ?_
  rw [le_optHopCongestion_iff]
  intro R
  classical
  let Rb : ∀ s t : V, 0 < D s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ min h (Fintype.card V)} :=
    fun s t hst ↦ ⟨(R s t hst).val.map Walk.bypass, fun p hp ↦ by
      rw [PMF.support_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have h1 : ((q.bypass).length : ℕ∞) ≤ h :=
        (Nat.cast_le.mpr (Walk.length_bypass_le_length q)).trans ((R s t hst).property q hq)
      have h2 : (q.bypass).length < Fintype.card V := q.bypass_isPath.length_lt
      exact le_min h1 (Nat.cast_le.mpr h2.le)⟩
  refine (optHopCongestion_le G c (min h (Fintype.card V)) D Rb).trans
    (iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_)
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) _
  split_ifs with hst
  · gcongr
    exact walkExpectedEdgeCount_bypass_le (R s t hst).val e
  · exact le_rfl

/-- Increasing the graph `G ≤ H` and edge capacities `c_G ≤ c_H` cannot increase
`optHopCongestion`. -/
theorem optHopCongestion_mono_graph [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    {cG cH : Sym2 V → ℝ} (hcG : ∀ e ∈ G.edgeSet, 0 < cG e)
    (hcH : ∀ e ∈ H.edgeSet, 0 < cH e) (hc_le : ∀ e ∈ G.edgeSet, cG e ≤ cH e)
    (h : ℕ∞) (D : V → V → ℝ) :
    optHopCongestion H cH h D ≤ optHopCongestion G cG h D := by
  rw [le_optHopCongestion_iff]
  intro R
  let RH : ∀ s t : V, 0 < D s t →
      {μ : PMF (H.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h} :=
    fun s t hst ↦ ⟨(R s t hst).val.map (Walk.mapLe hGH), fun p hp ↦ by
      classical
      rw [PMF.support_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simpa using (R s t hst).property q hq⟩
  refine (optHopCongestion_le H cH h D RH).trans ?_
  rw [hopCongestionENN_le_iff hcH]
  intro e heH
  by_cases heG : e ∈ G.edgeSet
  · have hflow :
        (∑ s : V, ∑ t : V, if hst : 0 < D s t then
          ENNReal.ofReal (D s t) * walkExpectedEdgeCount (RH s t hst).val e else 0) =
        (∑ s : V, ∑ t : V, if hst : 0 < D s t then
          ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e else 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with hst
      · congr 1
        rw [walkExpectedEdgeCount_map, walkExpectedEdgeCount_def]
        refine tsum_congr fun q ↦ ?_
        classical
        simp [Walk.edgeCount_def]
      · rfl
    rw [hflow]
    have hbound := (hopCongestionENN_le_iff hcG).mp
      (le_rfl : hopCongestionENN G cG (fun e ↦ ∑ s : V, ∑ t : V, if hst : 0 < D s t then
        ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e else 0) ≤ _) e heG
    refine hbound.trans ?_
    gcongr
    exact hc_le e heG
  · have hzero :
        (∑ s : V, ∑ t : V, if hst : 0 < D s t then
          ENNReal.ofReal (D s t) * walkExpectedEdgeCount (RH s t hst).val e else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs with hst
      · have hw0 : walkExpectedEdgeCount (RH s t hst).val e = 0 := by
          rw [walkExpectedEdgeCount_map, tsum_eq_zero_iff]
          intro q
          have hq0 : (q.mapLe hGH).edgeCount e = 0 := by
            classical
            simp only [Walk.edgeCount_def, Walk.edges_mapLe_eq_edges, List.count_eq_zero]
            intro hmem
            exact heG (q.edges_subset_edgeSet hmem)
          simp [hq0]
        simp [hw0]
      · rfl
    simp [hzero]

/-- Monotonicity of `optHopCongestion` in nonnegative demands `D₁ ≤ D₂`. -/
theorem optHopCongestion_mono_demand [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (h : ℕ∞) {D₁ D₂ : V → V → ℝ} (hle : ∀ s t, D₁ s t ≤ D₂ s t) :
    optHopCongestion G c h D₁ ≤ optHopCongestion G c h D₂ := by
  rw [le_optHopCongestion_iff]
  intro R
  let R₁ : ∀ s t : V, 0 < D₁ s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h} :=
    fun s t h1 ↦ R s t (lt_of_lt_of_le h1 (hle s t))
  refine (optHopCongestion_le G c h D₁ R₁).trans (iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_)
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) _
  by_cases h1 : 0 < D₁ s t
  · have h2 : 0 < D₂ s t := lt_of_lt_of_le h1 (hle s t)
    simp only [h1, h2, ↓reduceDIte, R₁]
    gcongr
    exact hle s t
  · simp [h1]

/-- Lower bound `optHopCongestion` for off-diagonal demands on finite graphs: every active pair
`s ≠ t` traverses at least one edge, so `∑_{s ≠ t} D s t ≤ n² c_max · optHopCongestion`. -/
theorem sum_offDiag_le_optHopCongestion [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {cmax : ℝ} (hcmax_pos : 0 < cmax)
    (hcmax : ∀ e ∈ G.edgeSet, c e ≤ cmax) (h : ℕ∞) (D : V → V → ℝ) :
    ENNReal.ofReal (∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, max 0 (D s t)) ≤
      ((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal cmax) * optHopCongestion G c h D := by
  classical
  by_cases hV : IsEmpty V
  · simp
  · have hnV : Nonempty V := not_isEmpty_iff.mp hV
    have ha0 : (Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal cmax ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) ?_
      exact (ENNReal.ofReal_pos.mpr hcmax_pos).ne'
    have hatop : (Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal cmax ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
    rw [mul_optHopCongestion_eq_iInf G c h D ha0 hatop, le_iInf_iff]
    intro R
    set B : ℝ≥0∞ := hopCongestionENN G c fun e ↦
      ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
        else 0
    have hsum_edges :
        ENNReal.ofReal (∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, max 0 (D s t)) ≤
          ∑ e ∈ G.edgeFinset, ∑ s : V, ∑ t : V,
            if hst : 0 < D s t then
              ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
            else 0 := by
      have hpt : ∀ s t : V, t ≠ s →
          ENNReal.ofReal (max 0 (D s t)) ≤
            if hst : 0 < D s t then
              ENNReal.ofReal (D s t) * ∑ e ∈ G.edgeFinset, walkExpectedEdgeCount (R s t hst).val e
            else 0 := by
        intro s t hts
        by_cases hst : 0 < D s t
        · simp only [hst, ↓reduceDIte, max_eq_right hst.le]
          have hsum_ge : 1 ≤ ∑ e ∈ G.edgeFinset, walkExpectedEdgeCount (R s t hst).val e := by
            simp_rw [walkExpectedEdgeCount_def]
            rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
            calc
              1 = ∑' p : G.Walk s t, (R s t hst).val p := ((R s t hst).val.tsum_coe).symm
              _ ≤ ∑' p : G.Walk s t,
                    ∑ e ∈ G.edgeFinset, (R s t hst).val p * (p.edgeCount e : ℝ≥0∞) := by
                refine tsum_le_tsum fun p ↦ ?_
                rw [← Finset.mul_sum]
                have hlen : 1 ≤ ∑ e ∈ G.edgeFinset, p.edgeCount e := by
                  rw [Walk.sum_edgeCount_eq_length]
                  exact Nat.pos_of_ne_zero fun hz ↦ hts (Walk.eq_of_length_eq_zero hz).symm
                exact le_mul_of_one_le_right' (by exact_mod_cast hlen)
          exact le_mul_of_one_le_right' hsum_ge
        · simp only [hst, ↓reduceDIte, max_eq_left (not_lt.mp hst), ENNReal.ofReal_zero]
          exact bot_le
      calc
        ENNReal.ofReal (∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, max 0 (D s t))
            = ∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, ENNReal.ofReal (max 0 (D s t)) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg
                fun _ _ ↦ le_max_left _ _)]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_left _ _)
        _ ≤ ∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s,
              if hst : 0 < D s t then
                ENNReal.ofReal (D s t) * ∑ e ∈ G.edgeFinset, walkExpectedEdgeCount (R s t hst).val e
              else 0 :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t ht ↦
              hpt s t (Finset.ne_of_mem_erase ht)
        _ ≤ ∑ s : V, ∑ t : V,
              if hst : 0 < D s t then
                ENNReal.ofReal (D s t) * ∑ e ∈ G.edgeFinset, walkExpectedEdgeCount (R s t hst).val e
              else 0 :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        _ = ∑ e ∈ G.edgeFinset, ∑ s : V, ∑ t : V,
              if hst : 0 < D s t then
                ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
              else 0 := by
            have hpush : ∀ s t : V,
                (if hst : 0 < D s t then
                  ENNReal.ofReal (D s t) * ∑ e ∈ G.edgeFinset, walkExpectedEdgeCount
                      (R s t hst).val e
                else 0) =
                ∑ e ∈ G.edgeFinset,
                  if hst : 0 < D s t then
                    ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
                  else 0 := fun s t ↦ by
              split_ifs with hst
              · rw [Finset.mul_sum]
              · simp
            simp_rw [hpush]
            have hswap : ∀ s : V,
                (∑ t : V, ∑ e ∈ G.edgeFinset,
                  if hst : 0 < D s t then
                    ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
                  else 0) =
                ∑ e ∈ G.edgeFinset, ∑ t : V,
                  if hst : 0 < D s t then
                    ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
                  else 0 := fun s ↦ Finset.sum_comm
            simp_rw [hswap]
            exact Finset.sum_comm
    refine hsum_edges.trans ?_
    have hedge_le : ∀ e ∈ G.edgeFinset,
        (∑ s : V, ∑ t : V, if hst : 0 < D s t then
          ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e else 0) ≤
        B * ENNReal.ofReal cmax := by
      intro e he
      have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
      have hb := (hopCongestionENN_le_iff hc).mp (le_rfl : B ≤ B) e he'
      refine hb.trans ?_
      gcongr
      exact hcmax e he'
    have hcard : (G.edgeFinset.card : ℝ≥0∞) ≤ (Fintype.card V : ℝ≥0∞) ^ 2 := by
      have hsurj : Function.Surjective (fun p : V × V ↦ s(p.1, p.2)) := by
        rintro ⟨a, b⟩
        exact ⟨(a, b), rfl⟩
      have hcard_nat : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
        have h1 : G.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        have h2 : Fintype.card (Sym2 V) ≤ Fintype.card (V × V) :=
          Fintype.card_le_of_surjective _ hsurj
        simpa [sq, Fintype.card_prod] using h1.trans h2
      exact_mod_cast hcard_nat
    calc
      (∑ e ∈ G.edgeFinset, ∑ s : V, ∑ t : V,
          if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).val e
          else 0)
          ≤ ∑ _e ∈ G.edgeFinset, B * ENNReal.ofReal cmax := Finset.sum_le_sum hedge_le
      _ = (G.edgeFinset.card : ℝ≥0∞) * (B * ENNReal.ofReal cmax) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ≥0∞) ^ 2 * (B * ENNReal.ofReal cmax) := by gcongr
      _ = ((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal cmax) * B := by ring

/-- An `$h$-hop oblivious routing` with hop stretch `β` and congestion approximation `α` on
capacitated graph `(G, c)`. -/
def IsHopObliviousRouting [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (β α : ℝ) (R : G.HopRoutingScheme) : Prop :=
  1 ≤ β ∧ 1 ≤ α ∧
    (∀ s t : V, G.edist s t ≤ h → ∀ p ∈ (R s t).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
    (∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
      hopCongestionENN G c (hopFlowENN G D R) ≤ ENNReal.ofReal α * optHopCongestion G c h D)

lemma isHopObliviousRouting_def [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (β α : ℝ) (R : G.HopRoutingScheme) :
    IsHopObliviousRouting G c h β α R =
      (1 ≤ β ∧ 1 ≤ α ∧
        (∀ s t : V, G.edist s t ≤ h → ∀ p ∈ (R s t).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
        (∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
          hopCongestionENN G c (hopFlowENN G D R) ≤
            ENNReal.ofReal α * optHopCongestion G c h D)) := rfl

@[simp, grind =]
lemma isHopObliviousRouting_iff [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (β α : ℝ) (R : G.HopRoutingScheme) :
    IsHopObliviousRouting G c h β α R ↔
      1 ≤ β ∧ 1 ≤ α ∧
        (∀ s t : V, G.edist s t ≤ h → ∀ p ∈ (R s t).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
        (∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
          hopCongestionENN G c (hopFlowENN G D R) ≤
            ENNReal.ofReal α * optHopCongestion G c h D) := Iff.rfl

/-- Partial-scheme formulation of `$h$-hop oblivious routing` that avoids requiring connectedness
between unreachable pairs. -/
def IsPartialHopObliviousRouting [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (β α : ℝ) (R : G.PartialHopRoutingScheme h) : Prop :=
  1 ≤ β ∧ 1 ≤ α ∧
    (∀ s t : V, ∀ hst : G.edist s t ≤ h,
      ∀ p ∈ (R s t hst).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
    (∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
      ∀ hreach : ∀ s t, 0 < D s t → G.edist s t ≤ h,
        hopCongestionENN G c (fun e ↦ ∑ s : V, ∑ t : V,
          if hst : 0 < D s t then ENNReal.ofReal (D s t) *
            walkExpectedEdgeCount (R s t (hreach s t hst)) e else 0) ≤
          ENNReal.ofReal α * optHopCongestion G c h D)

lemma isPartialHopObliviousRouting_def [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (β α : ℝ) (R : G.PartialHopRoutingScheme h) :
    IsPartialHopObliviousRouting G c h β α R =
      (1 ≤ β ∧ 1 ≤ α ∧
        (∀ s t : V, ∀ hst : G.edist s t ≤ h,
          ∀ p ∈ (R s t hst).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
        (∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
          ∀ hreach : ∀ s t, 0 < D s t → G.edist s t ≤ h,
            hopCongestionENN G c (fun e ↦ ∑ s : V, ∑ t : V,
              if hst : 0 < D s t then ENNReal.ofReal (D s t) *
                walkExpectedEdgeCount (R s t (hreach s t hst)) e else 0) ≤
              ENNReal.ofReal α * optHopCongestion G c h D)) := rfl

@[simp, grind =]
lemma isPartialHopObliviousRouting_iff [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (β α : ℝ) (R : G.PartialHopRoutingScheme h) :
    IsPartialHopObliviousRouting G c h β α R ↔
      1 ≤ β ∧ 1 ≤ α ∧
        (∀ s t : V, ∀ hst : G.edist s t ≤ h,
          ∀ p ∈ (R s t hst).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
        (∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
          ∀ hreach : ∀ s t, 0 < D s t → G.edist s t ≤ h,
            hopCongestionENN G c (fun e ↦ ∑ s : V, ∑ t : V,
              if hst : 0 < D s t then ENNReal.ofReal (D s t) *
                walkExpectedEdgeCount (R s t (hreach s t hst)) e else 0) ≤
              ENNReal.ofReal α * optHopCongestion G c h D) := Iff.rfl

/-- On any connected graph, a `PartialHopRoutingScheme` witnessing `IsPartialHopObliviousRouting`
extends canonically to a full `HopRoutingScheme` witnessing `IsHopObliviousRouting`. -/
theorem IsPartialHopObliviousRouting.exists_hopRoutingScheme [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {c : Sym2 V → ℝ} {h : ℕ} {β α : ℝ}
    {R : G.PartialHopRoutingScheme h} (hR : IsPartialHopObliviousRouting G c h β α R) :
    ∃ R' : G.HopRoutingScheme, IsHopObliviousRouting G c h β α R' := by
  classical
  let R' : G.HopRoutingScheme := fun u v ↦
    if huv : G.edist u v ≤ h then R u v huv else PMF.pure (hconn u v).some
  refine ⟨R', hR.1, hR.2.1, ?_, ?_⟩
  · intro s t hst p hp
    simp only [R', hst, ↓reduceDIte] at hp
    exact hR.2.2.1 s t hst p hp
  · intro D hD
    by_cases hreach : ∀ s t, 0 < D s t → G.edist s t ≤ h
    · refine le_trans ?_ (hR.2.2.2 D hD hreach)
      refine iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_
      refine ENNReal.div_le_div_right (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) _
      by_cases hst : 0 < D s t
      · simp [R', hreach s t hst, hst]
      · have hd0 : D s t = 0 := le_antisymm (not_lt.mp hst) (hD s t)
        simp [hd0]
    · push Not at hreach
      obtain ⟨s, t, hst, hed⟩ := hreach
      rw [optHopCongestion_eq_top_of_lt_edist G c hst hed,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith [hR.2.1])).ne']
      exact le_top

end HopRouting

/-! ### 2. The Unit-Capacity Demand $\mathcal{D}^{(1)}$ and Tree-Based Routing Transfer -/

section D1AndTreeBasedRouting

variable {V : Type*}

/-- Unit-capacity demand across every edge of `G`: `D^(1)_{u, v} = c_{u, v}` when `G.Adj u v`,
and `0` otherwise. -/
noncomputable def d1Demand (G : SimpleGraph V) (c : Sym2 V → ℝ) (u v : V) : ℝ := by
  classical exact if G.Adj u v then c s(u, v) else 0

lemma d1Demand_def (G : SimpleGraph V) (c : Sym2 V → ℝ) (u v : V) :
    d1Demand G c u v = by classical exact if G.Adj u v then c s(u, v) else 0 := rfl

@[simp, grind =]
lemma d1Demand_of_adj {G : SimpleGraph V} {c : Sym2 V → ℝ} {u v : V} (h : G.Adj u v) :
    d1Demand G c u v = c s(u, v) := by
  classical
  simp [d1Demand_def, h]

@[simp, grind =]
lemma d1Demand_of_not_adj {G : SimpleGraph V} {c : Sym2 V → ℝ} {u v : V} (h : ¬ G.Adj u v) :
    d1Demand G c u v = 0 := by
  classical
  simp [d1Demand_def, h]

/-- `d1Demand G c` is nonnegative whenever edge capacities on `G.edgeSet` are nonnegative. -/
lemma d1Demand_nonneg {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e)
    (u v : V) : 0 ≤ d1Demand G c u v := by
  classical
  by_cases h : G.Adj u v
  · simp [h, hc s(u, v) ((mem_edgeSet (G := G)).mpr h)]
  · simp [h]

/-- On a finite graph, summing `g s(u, v)` over ordered adjacent pairs `(u, v)` equals `2` times
the sum of `g e` over undirected edges `e ∈ G.edgeFinset`. -/
theorem two_mul_sum_edgeFinset_eq_sum_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Type*} [AddCommMonoid M] (g : Sym2 V → M) :
    2 • ∑ e ∈ G.edgeFinset, g e =
      ∑ u : V, ∑ v : V, if G.Adj u v then g s(u, v) else 0 := by
  classical
  have hrhs : (∑ u : V, ∑ v : V, if G.Adj u v then g s(u, v) else 0) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2), g s(p.1, p.2) := by
    rw [← Fintype.sum_prod_type' (fun u v ↦ if G.Adj u v then g s(u, v) else 0),
      Finset.sum_filter]
  have hfib_sum := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2))
    (t := G.edgeFinset) (g := fun p : V × V ↦ s(p.1, p.2)) (f := fun p : V × V ↦ g s(p.1, p.2))
    (fun p hp ↦ mem_edgeFinset.mpr ((Finset.mem_filter.mp hp).2 : G.Adj p.1 p.2))
  rw [Finset.smul_sum, hrhs, ← hfib_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨a, b⟩ := e
  have hab : G.Adj a b := by simpa using mem_edgeFinset.mp he
  have hne : a ≠ b := hab.ne
  have hfib : ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)).filter
      (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨_, hxy⟩
      exact hxy
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
  rw [hfib, Finset.sum_pair (fun h ↦ hne (Prod.ext_iff.mp h).1), two_nsmul]
  dsimp only
  congr 1
  exact congrArg g Sym2.eq_swap

/-- The direct `1`-hop routing shows `optHopCongestion G c h (d1Demand G c) ≤ 2` whenever `1 ≤ h`
and edge capacities are strictly positive. -/
theorem optHopCongestion_d1Demand_le_two [Fintype V] (G : SimpleGraph V)
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {h : ℕ∞} (hh : 1 ≤ h) :
    optHopCongestion G c h (d1Demand G c) ≤ 2 := by
  classical
  have hd_pos : ∀ s t : V, 0 < d1Demand G c s t → G.Adj s t := by
    intro s t hst
    by_contra hn
    simp [hn] at hst
  refine (optHopCongestion_le_of_walks c
    (fun s t hst ↦ (hd_pos s t hst).toWalk)
    (fun s t hst ↦ by simpa [Adj.toWalk] using hh)).trans ?_
  rw [hopCongestionENN_le_iff hc]
  intro e he
  have hf : ∀ s t : V,
      (if hst : 0 < d1Demand G c s t then
        ENNReal.ofReal (d1Demand G c s t) * (((hd_pos s t hst).toWalk).edgeCount e : ℝ≥0∞)
      else 0) =
      (if s(s, t) = e ∧ G.Adj s t then ENNReal.ofReal (c e) else 0) := by
    intro s t
    by_cases hst : 0 < d1Demand G c s t
    · have hadj := hd_pos s t hst
      by_cases hse : s(s, t) = e
      · subst hse
        have hlhs : (if hst' : 0 < d1Demand G c s t then
            ENNReal.ofReal (d1Demand G c s t) *
              (((hd_pos s t hst').toWalk).edgeCount s(s, t) : ℝ≥0∞)
            else 0) = ENNReal.ofReal (c s(s, t)) := by
          split_ifs
          simp [d1Demand_of_adj hadj, Adj.toWalk, Walk.edgeCount_cons]
        rw [hlhs]
        simp [hadj]
      · have hlhs : (if hst' : 0 < d1Demand G c s t then
            ENNReal.ofReal (d1Demand G c s t) * (((hd_pos s t hst').toWalk).edgeCount e : ℝ≥0∞)
            else 0) = 0 := by
          split_ifs
          simp [Adj.toWalk, Walk.edgeCount_cons, hse]
        rw [hlhs]
        simp [hse]
    · have hadj_false : ¬ (s(s, t) = e ∧ G.Adj s t) := by
        rintro ⟨rfl, hadj⟩
        exact hst (by simpa [d1Demand_of_adj hadj] using hc _ ((mem_edgeSet (G := G)).mpr hadj))
      simp [hst, hadj_false]
  simp_rw [hf]
  obtain ⟨a, b⟩ := e
  have hab : G.Adj a b := by simpa using he
  have hne : a ≠ b := hab.ne
  have hsum : (∑ s : V, ∑ t : V,
      if s(s, t) = s(a, b) ∧ G.Adj s t then ENNReal.ofReal (c s(a, b)) else 0) =
      2 * ENNReal.ofReal (c s(a, b)) := by
    rw [← Fintype.sum_prod_type' (fun s t ↦
      if s(s, t) = s(a, b) ∧ G.Adj s t then ENNReal.ofReal (c s(a, b)) else 0),
      ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (V × V)).filter
        (fun p ↦ s(p.1, p.2) = s(a, b) ∧ G.Adj p.1 p.2) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, _⟩; exact hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩
    rw [hfilt, Finset.sum_pair (fun h ↦ hne (Prod.ext_iff.mp h).1), two_mul]
  exact hsum.le

/-- Tree-based routing scheme induced by a distribution `𝒯` over complete partial tree embeddings.
-/
noncomputable def treeBasedRouting {G : SimpleGraph V} (𝒯 : PMF G.PartialTreeEmbedding)
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete) : G.HopRoutingScheme :=
  fun u v ↦ 𝒯.map fun T ↦ by
    classical
    exact if h : u ∈ T.vertices ∧ v ∈ T.vertices then T.walk ⟨u, h.1⟩ ⟨v, h.2⟩
    else
      let T₀ := 𝒯.support_nonempty.some
      have h₀ : T₀.vertices = Set.univ := hcomp T₀ 𝒯.support_nonempty.some_mem
      T₀.walk ⟨u, h₀.symm ▸ Set.mem_univ u⟩ ⟨v, h₀.symm ▸ Set.mem_univ v⟩

@[simp]
lemma treeBasedRouting_self {G : SimpleGraph V} (𝒯 : PMF G.PartialTreeEmbedding)
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete) (u : V) :
    treeBasedRouting 𝒯 hcomp u u = PMF.pure Walk.nil := by
  have hconst : (fun T : G.PartialTreeEmbedding ↦ by
      classical
      exact if h : u ∈ T.vertices ∧ u ∈ T.vertices then T.walk ⟨u, h.1⟩ ⟨u, h.2⟩
      else
        let T₀ := 𝒯.support_nonempty.some
        have h₀ : T₀.vertices = Set.univ := hcomp T₀ 𝒯.support_nonempty.some_mem
        T₀.walk ⟨u, h₀.symm ▸ Set.mem_univ u⟩ ⟨u, h₀.symm ▸ Set.mem_univ u⟩) =
      fun _ ↦ Walk.nil := by
    ext T
    split_ifs <;> simp
  rw [treeBasedRouting, hconst]
  exact PMF.map_const 𝒯 Walk.nil

/-- Every support walk of `treeBasedRouting 𝒯 hcomp` inherits the uniform walk-length bound `B`
of `𝒯`. -/
lemma treeBasedRouting_length_le {G : SimpleGraph V} (𝒯 : PMF G.PartialTreeEmbedding)
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete) {B : ℝ}
    (hlen : ∀ T ∈ 𝒯.support, ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ B)
    (s t : V) {p : G.Walk s t} (hp : p ∈ (treeBasedRouting 𝒯 hcomp s t).support) :
    (p.length : ℝ) ≤ B := by
  classical
  rw [treeBasedRouting, PMF.support_map] at hp
  obtain ⟨T, hT, rfl⟩ := hp
  have hc : T.vertices = Set.univ := hcomp T hT
  have hs : s ∈ T.vertices := hc.symm ▸ Set.mem_univ s
  have ht : t ∈ T.vertices := hc.symm ▸ Set.mem_univ t
  simp only [hs, ht, and_self, ↓reduceDIte]
  exact hlen T hT ⟨s, hs⟩ ⟨t, ht⟩

/-- Expected multiplicity of edge `e` under `treeBasedRouting 𝒯 hcomp u v` equals the
`𝒯`-expectation of `T.partialWalkEdgeCount e s(u, v)`. -/
lemma treeBasedRouting_walkExpectedEdgeCount {G : SimpleGraph V} (𝒯 : PMF G.PartialTreeEmbedding)
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete) (u v : V) (e : Sym2 V) :
    walkExpectedEdgeCount (treeBasedRouting 𝒯 hcomp u v) e =
      ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e s(u, v) : ℝ≥0∞) := by
  rw [treeBasedRouting, walkExpectedEdgeCount_map]
  refine tsum_congr fun T ↦ ?_
  by_cases hT : T ∈ 𝒯.support
  · have hc : T.vertices = Set.univ := hcomp T hT
    have hu : u ∈ T.vertices := hc.symm ▸ Set.mem_univ u
    have hv : v ∈ T.vertices := hc.symm ▸ Set.mem_univ v
    simp [hu, hv]
  · simp [(𝒯.apply_eq_zero_iff T).2 hT]

/-- **Sharp tree-based routing reduction**: if `treeBasedRouting 𝒯 hcomp` has `hopCongestionENN` at
most `α` on `d1Demand G c`, then for every nonnegative demand `D` its congestion on `D` is at most
`(α / 2) * optHopCongestion G c ⊤ D`. -/
theorem hopCongestionENN_treeBasedRouting_le_half_mul_of_d1Demand [Fintype V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {𝒯 : PMF G.PartialTreeEmbedding} (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    {α : ℝ} (hα : 0 ≤ α)
    (hcong : hopCongestionENN G c (hopFlowENN G (d1Demand G c) (treeBasedRouting 𝒯 hcomp)) ≤
      ENNReal.ofReal α)
    {D : V → V → ℝ} (hD : ∀ s t, 0 ≤ D s t) :
    hopCongestionENN G c (hopFlowENN G D (treeBasedRouting 𝒯 hcomp)) ≤
      ENNReal.ofReal (α / 2) * optHopCongestion G c ⊤ D := by
  classical
  set R := treeBasedRouting 𝒯 hcomp
  by_cases hα0 : α = 0
  · subst hα0
    rw [zero_div, ENNReal.ofReal_zero, zero_mul, hopCongestionENN_le_iff hc]
    intro e he
    have hD10 : hopFlowENN G (d1Demand G c) R e = 0 := by
      have hb := (hopCongestionENN_le_iff hc).mp hcong e he
      simpa using hb
    have hedge0 : ∀ T ∈ 𝒯.support, ∀ f ∈ G.edgeFinset, T.partialWalkEdgeCount e f = 0 := by
      intro T hT f hf
      obtain ⟨a, b⟩ := f
      have hab : G.Adj a b := by simpa using mem_edgeFinset.mp hf
      have hcpos : 0 < c s(a, b) := hc _ ((mem_edgeSet (G := G)).mpr hab)
      have hsum_term : ENNReal.ofReal (d1Demand G c a b) *
          walkExpectedEdgeCount (R a b) e ≤ hopFlowENN G (d1Demand G c) R e := by
        rw [hopFlowENN_def]
        calc
          ENNReal.ofReal (d1Demand G c a b) * walkExpectedEdgeCount (R a b) e
              ≤ ∑ t : V, ENNReal.ofReal (d1Demand G c a t) * walkExpectedEdgeCount (R a t) e :=
                Finset.single_le_sum
                  (f := fun t ↦ ENNReal.ofReal (d1Demand G c a t) * walkExpectedEdgeCount (R a t) e)
                  (fun _ _ ↦ bot_le) (Finset.mem_univ b)
          _ ≤ ∑ s : V, ∑ t : V,
                ENNReal.ofReal (d1Demand G c s t) * walkExpectedEdgeCount (R s t) e :=
                Finset.single_le_sum
                  (f := fun s ↦ ∑ t : V,
                    ENNReal.ofReal (d1Demand G c s t) * walkExpectedEdgeCount (R s t) e)
                  (fun _ _ ↦ bot_le) (Finset.mem_univ a)
      rw [hD10, nonpos_iff_eq_zero, mul_eq_zero] at hsum_term
      rcases hsum_term with hda | hwe
      · rw [d1Demand_of_adj hab, ENNReal.ofReal_eq_zero] at hda
        linarith
      · rw [treeBasedRouting_walkExpectedEdgeCount] at hwe
        have hT0 := tsum_eq_zero_iff.mp hwe T
        rw [mul_eq_zero] at hT0
        rcases hT0 with h𝒯0 | hcnt
        · exact absurd h𝒯0 ((𝒯.mem_support_iff T).mp hT)
        · exact Nat.cast_eq_zero.mp hcnt
    have hflow0 : hopFlowENN G D R e = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hst : 0 < D s t
      · rw [treeBasedRouting_walkExpectedEdgeCount]
        have hw0 : (∑' T : G.PartialTreeEmbedding,
            𝒯 T * (T.partialWalkEdgeCount e s(s, t) : ℝ≥0∞)) = 0 := by
          rw [tsum_eq_zero_iff]
          intro T
          by_cases hT : T ∈ 𝒯.support
          · have hT' : T.vertices = Set.univ := hcomp T hT
            let T₀ := 𝒯.support_nonempty.some
            have hT₀' : T₀.vertices = Set.univ := hcomp T₀ 𝒯.support_nonempty.some_mem
            let p := T₀.walk ⟨s, hT₀'.symm ▸ Set.mem_univ s⟩ ⟨t, hT₀'.symm ▸ Set.mem_univ t⟩
            have hle := T.edgeCount_walk_le_sum_partialWalkEdgeCount e p
              (fun x _ ↦ hT'.symm ▸ Set.mem_univ x)
              (hT'.symm ▸ Set.mem_univ s) (hT'.symm ▸ Set.mem_univ t)
            have hrhs0 : ∑ f ∈ G.edgeFinset, p.edgeCount f * T.partialWalkEdgeCount e f = 0 :=
              Finset.sum_eq_zero fun f hf ↦ by simp [hedge0 T hT f hf]
            rw [hrhs0, Nat.le_zero] at hle
            simp [T.partialWalkEdgeCount_mk e (hT'.symm ▸ Set.mem_univ s)
              (hT'.symm ▸ Set.mem_univ t), hle]
          · simp [(𝒯.apply_eq_zero_iff T).2 hT]
        simp [hw0]
      · have hd0 : D s t = 0 := le_antisymm (not_lt.mp hst) (hD s t)
        simp [hd0]
    simp [hflow0]
  · have hαpos : 0 < α / 2 :=
      lt_of_le_of_ne (div_nonneg hα zero_le_two) (fun h ↦ hα0 (by linarith))
    have ha0 : ENNReal.ofReal (α / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hαpos).ne'
    have hatop : ENNReal.ofReal (α / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_optHopCongestion_eq_iInf G c ⊤ D ha0 hatop, le_iInf_iff]
    intro P
    set B : ℝ≥0∞ := hopCongestionENN G c fun e ↦
      ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val e
        else 0
    by_cases hBtop : B = ⊤
    · rw [hBtop, ENNReal.mul_top ha0]
      exact le_top
    · rw [hopCongestionENN_le_iff hc]
      intro e he
      have hP : ∀ f ∈ G.edgeSet,
          (∑ s : V, ∑ t : V,
            if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
            else 0) ≤ B * ENNReal.ofReal (c f) :=
        (hopCongestionENN_le_iff hc).mp (le_rfl : B ≤ B)
      have hstep1 :
          hopFlowENN G D R e ≤
            ∑ f ∈ G.edgeFinset,
              (∑ s : V, ∑ t : V,
                if hst : 0 < D s t then
                  ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                else 0) *
              (∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
        have hterm : ∀ s t : V,
            ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t) e ≤
              ∑ f ∈ G.edgeFinset,
                (if hst : 0 < D s t then
                  ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                else 0) *
                (∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
          intro s t
          by_cases hst : 0 < D s t
          · simp only [hst, ↓reduceDIte]
            rw [treeBasedRouting_walkExpectedEdgeCount]
            have htree : ∀ T : G.PartialTreeEmbedding,
                𝒯 T * (T.partialWalkEdgeCount e s(s, t) : ℝ≥0∞) ≤
                  ∑ f ∈ G.edgeFinset,
                    walkExpectedEdgeCount (P s t hst).val f *
                      (𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
              intro T
              by_cases hT : T ∈ 𝒯.support
              · have hT' : T.vertices = Set.univ := hcomp T hT
                have h1 : (T.partialWalkEdgeCount e s(s, t) : ℝ≥0∞) ≤
                    ∑' p : G.Walk s t, (P s t hst).val p *
                      ∑ f ∈ G.edgeFinset,
                        (p.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
                  calc
                    (T.partialWalkEdgeCount e s(s, t) : ℝ≥0∞)
                        = ∑' p : G.Walk s t,
                            (P s t hst).val p * (T.partialWalkEdgeCount e s(s, t) : ℝ≥0∞) := by
                          rw [ENNReal.tsum_mul_right, (P s t hst).val.tsum_coe, one_mul]
                    _ ≤ ∑' p : G.Walk s t, (P s t hst).val p *
                          ∑ f ∈ G.edgeFinset,
                            (p.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
                          refine tsum_le_tsum fun p ↦ ?_
                          gcongr
                          have hle := T.edgeCount_walk_le_sum_partialWalkEdgeCount e p
                            (fun x _ ↦ hT'.symm ▸ Set.mem_univ x)
                            (hT'.symm ▸ Set.mem_univ s) (hT'.symm ▸ Set.mem_univ t)
                          rw [T.partialWalkEdgeCount_mk e (hT'.symm ▸ Set.mem_univ s)
                            (hT'.symm ▸ Set.mem_univ t)]
                          exact_mod_cast hle
                calc
                  𝒯 T * (T.partialWalkEdgeCount e s(s, t) : ℝ≥0∞)
                      ≤ 𝒯 T * ∑' p : G.Walk s t, (P s t hst).val p *
                          ∑ f ∈ G.edgeFinset,
                            (p.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
                        gcongr
                  _ = ∑' p : G.Walk s t, ∑ f ∈ G.edgeFinset,
                        𝒯 T * ((P s t hst).val p *
                          ((p.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞))) := by
                      rw [← ENNReal.tsum_mul_left]
                      refine tsum_congr fun p ↦ ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                  _ = ∑ f ∈ G.edgeFinset, walkExpectedEdgeCount (P s t hst).val f *
                        (𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
                      rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
                      refine Finset.sum_congr rfl fun f _ ↦ ?_
                      rw [walkExpectedEdgeCount_def, ← ENNReal.tsum_mul_right]
                      refine tsum_congr fun p ↦ by ring
              · simp [(𝒯.apply_eq_zero_iff T).2 hT]
            calc
              ENNReal.ofReal (D s t) *
                  ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e s(s, t) : ℝ≥0∞)
                  ≤ ENNReal.ofReal (D s t) * ∑' T : G.PartialTreeEmbedding,
                      ∑ f ∈ G.edgeFinset, walkExpectedEdgeCount (P s t hst).val f *
                        (𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
                    gcongr
                    exact htree _
              _ = ∑ f ∈ G.edgeFinset,
                    (ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f) *
                      ∑' T : G.PartialTreeEmbedding,
                        𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
                  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun f _ ↦ ?_
                  simp_rw [ENNReal.tsum_mul_left, ← mul_assoc]
          · have hd0 : D s t = 0 := le_antisymm (not_lt.mp hst) (hD s t)
            simp [hd0]
        calc
          hopFlowENN G D R e
              ≤ ∑ s : V, ∑ t : V, ∑ f ∈ G.edgeFinset,
                  (if hst : 0 < D s t then
                    ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                  else 0) *
                  (∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) :=
                Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hterm s t
          _ = ∑ f ∈ G.edgeFinset,
                (∑ s : V, ∑ t : V, if hst : 0 < D s t then
                  ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                else 0) *
                (∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
              rw [Finset.sum_comm]
              have hswap : ∑ t : V, ∑ s : V, ∑ f ∈ G.edgeFinset,
                    (if hst : 0 < D s t then
                      ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                    else 0) *
                    (∑' T : G.PartialTreeEmbedding,
                      𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) =
                  ∑ f ∈ G.edgeFinset, ∑ s : V, ∑ t : V,
                    (if hst : 0 < D s t then
                      ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                    else 0) *
                    (∑' T : G.PartialTreeEmbedding,
                      𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
                have hinner : ∀ t : V,
                    ∑ s : V, ∑ f ∈ G.edgeFinset,
                      (if hst : 0 < D s t then
                        ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                      else 0) *
                      (∑' T : G.PartialTreeEmbedding,
                        𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) =
                    ∑ f ∈ G.edgeFinset, ∑ s : V,
                      (if hst : 0 < D s t then
                        ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst).val f
                      else 0) *
                      (∑' T : G.PartialTreeEmbedding,
                        𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := fun t ↦ Finset.sum_comm
                simp_rw [hinner]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              rw [hswap]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      have hstep2 :
          (∑ f ∈ G.edgeFinset, ENNReal.ofReal (c f) *
              ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) * 2 =
            hopFlowENN G (d1Demand G c) R e := by
        have heq :
            (2 : ℕ) • ∑ f ∈ G.edgeFinset, ENNReal.ofReal (c f) *
                ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) =
              ∑ u : V, ∑ v : V, if G.Adj u v then ENNReal.ofReal (c s(u, v)) *
                ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e s(u, v) : ℝ≥0∞)
              else 0 :=
          two_mul_sum_edgeFinset_eq_sum_adj fun f ↦
            ENNReal.ofReal (c f) * ∑' T : G.PartialTreeEmbedding,
              𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)
        have heq' : hopFlowENN G (d1Demand G c) R e =
            ∑ u : V, ∑ v : V, if G.Adj u v then ENNReal.ofReal (c s(u, v)) *
              ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e s(u, v) : ℝ≥0∞)
            else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases huv : G.Adj u v
          · simp [huv, treeBasedRouting_walkExpectedEdgeCount, R]
          · simp [huv]
        rw [heq', ← heq, two_nsmul, mul_two]
      have hdiv :
          (∑ f ∈ G.edgeFinset, ENNReal.ofReal (c f) *
              ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) ≤
            ENNReal.ofReal (α / 2) * ENNReal.ofReal (c e) := by
        have hb := (hopCongestionENN_le_iff hc).mp hcong e he
        rw [← hstep2] at hb
        have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
        have hhalf : ENNReal.ofReal (α / 2) = ENNReal.ofReal α / 2 := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hα, div_eq_mul_inv]
          congr 1
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [hhalf, div_eq_mul_inv, mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹ _, ← mul_assoc]
        exact (ENNReal.le_div_iff_mul_le (Or.inl h20) (Or.inl h2top)).mpr hb
      calc
        hopFlowENN G D R e
            ≤ ∑ f ∈ G.edgeFinset, (B * ENNReal.ofReal (c f)) *
                (∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
              refine hstep1.trans (Finset.sum_le_sum fun f hf ↦ ?_)
              gcongr
              exact hP f (mem_edgeFinset.mp hf)
        _ = B * ∑ f ∈ G.edgeFinset, ENNReal.ofReal (c f) *
                (∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ B * (ENNReal.ofReal (α / 2) * ENNReal.ofReal (c e)) := by gcongr
        _ = (ENNReal.ofReal (α / 2) * B) * ENNReal.ofReal (c e) := by ring

/-- **Tree-based routing congestion transfer**: if `treeBasedRouting 𝒯 hcomp` incurs congestion at
most `α` on `d1Demand G c`, then for every nonnegative demand `D` its congestion is at most
`α * optHopCongestion G c ⊤ D`. -/
theorem hopCongestionENN_treeBasedRouting_le_of_d1Demand [Fintype V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {𝒯 : PMF G.PartialTreeEmbedding} (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    {α : ℝ} (hα : 0 ≤ α)
    (hcong : hopCongestionENN G c (hopFlowENN G (d1Demand G c) (treeBasedRouting 𝒯 hcomp)) ≤
      ENNReal.ofReal α)
    {D : V → V → ℝ} (hD : ∀ s t, 0 ≤ D s t) :
    hopCongestionENN G c (hopFlowENN G D (treeBasedRouting 𝒯 hcomp)) ≤
      ENNReal.ofReal α * optHopCongestion G c ⊤ D := by
  refine (hopCongestionENN_treeBasedRouting_le_half_mul_of_d1Demand hc hcomp hα hcong hD).trans ?_
  gcongr
  exact half_le_self hα

end D1AndTreeBasedRouting

/-! ### 3. Polynomial Weight Bounds and Logarithmic Positivity -/

section PolynomialWeights

variable {V : Type*}

/-- Polynomial aspect-ratio predicate for edge weights or capacities `w : Sym2 V → ℝ` on a finite
graph `G`: `0 ≤ C` and every edge weight lies in `[n^{-C}, n^C]`, where `n = Fintype.card V`. -/
def HasPolyBoundedWeights [Fintype V] (G : SimpleGraph V) (C : ℝ) (w : Sym2 V → ℝ) : Prop :=
  0 ≤ C ∧ ∀ e ∈ G.edgeSet,
    (Fintype.card V : ℝ) ^ (-C) ≤ w e ∧ w e ≤ (Fintype.card V : ℝ) ^ C

lemma hasPolyBoundedWeights_def [Fintype V] (G : SimpleGraph V) (C : ℝ) (w : Sym2 V → ℝ) :
    HasPolyBoundedWeights G C w = (0 ≤ C ∧ ∀ e ∈ G.edgeSet,
      (Fintype.card V : ℝ) ^ (-C) ≤ w e ∧ w e ≤ (Fintype.card V : ℝ) ^ C) := rfl

@[simp, grind =]
lemma hasPolyBoundedWeights_iff [Fintype V] (G : SimpleGraph V) (C : ℝ) (w : Sym2 V → ℝ) :
    HasPolyBoundedWeights G C w ↔ 0 ≤ C ∧ ∀ e ∈ G.edgeSet,
      (Fintype.card V : ℝ) ^ (-C) ≤ w e ∧ w e ≤ (Fintype.card V : ℝ) ^ C := Iff.rfl

/-- On any nonempty finite vertex type, polynomially bounded edge weights are strictly positive. -/
theorem HasPolyBoundedWeights.pos [Fintype V] [Nonempty V] {G : SimpleGraph V} {C : ℝ}
    {w : Sym2 V → ℝ} (hw : HasPolyBoundedWeights G C w) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    0 < w e :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) (-C)) (hw.2 e he).1

/-- Monotonicity of `HasPolyBoundedWeights` in the exponent `C`. -/
theorem HasPolyBoundedWeights.mono [Fintype V] [Nonempty V] {G : SimpleGraph V} {C₁ C₂ : ℝ}
    {w : Sym2 V → ℝ} (hw : HasPolyBoundedWeights G C₁ w) (hC : C₁ ≤ C₂) :
    HasPolyBoundedWeights G C₂ w := by
  refine ⟨hw.1.trans hC, fun e he ↦ ?_⟩
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card V : ℝ) ^ (-C₂) ≤ (Fintype.card V : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hC)
  have h2 : (Fintype.card V : ℝ) ^ C₁ ≤ (Fintype.card V : ℝ) ^ C₂ :=
    Real.rpow_le_rpow_of_exponent_le hn hC
  exact ⟨h1.trans (hw.2 e he).1, (hw.2 e he).2.trans h2⟩

/-- For every nonempty finite vertex type, `1 < Real.log (|V| + 2)`. -/
theorem one_lt_log_card_add_two [Fintype V] [Nonempty V] :
    1 < Real.log ((Fintype.card V : ℝ) + 2) := by
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hexp : Real.exp 1 < (Fintype.card V : ℝ) + 2 := by
    linarith [Real.exp_one_lt_d9]
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

/-- For every nonempty finite vertex type and `0 < ε < 1 / 3`,
`1 < Real.log (Real.log (|V| + 2) / ε)`. -/
theorem one_lt_log_log_card_add_two_div [Fintype V] [Nonempty V] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    1 < Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε) := by
  have hlog : 1 < Real.log ((Fintype.card V : ℝ) + 2) := one_lt_log_card_add_two
  have h3 : (3 : ℝ) < Real.log ((Fintype.card V : ℝ) + 2) / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith
  have hexp : Real.exp 1 < Real.log ((Fintype.card V : ℝ) + 2) / ε :=
    lt_trans (by linarith [Real.exp_one_lt_d9]) h3
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

end PolynomialWeights

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma one_le_edgeCount_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) : 1 ≤ p.edgeCount e := by
  classical
  rw [Walk.edgeCount_def]
  exact Nat.succ_le_of_lt (List.count_pos_iff.mpr he)

private lemma mem_edges_top_fin2 {a b : Fin 2} (hab : a ≠ b)
    (q : (completeGraph (Fin 2)).Walk a b) : s((0 : Fin 2), 1) ∈ q.edges := by
  induction q with
  | nil => exact absurd rfl hab
  | @cons u x v _ q' ih =>
    by_cases hxv : x = v
    · subst hxv
      fin_cases u <;> fin_cases x <;> simp_all [Sym2.eq_swap]
    · exact List.mem_cons_of_mem _ (ih hxv)

/-- Concrete `[Nontrivial]` positive witnesses on `completeGraph (Fin 2)`: exhibits a direct 1-hop
oblivious routing achieving `(β = 1, α = 1)` and verifies `HasPolyBoundedWeights` for unit
weights. -/
theorem exists_nontrivial_hopObliviousRouting_top_fin_two :
    (∃ R : (completeGraph (Fin 2)).HopRoutingScheme,
      IsHopObliviousRouting (completeGraph (Fin 2)) (fun _ ↦ 1) 1 1 1 R) ∧
      HasPolyBoundedWeights (completeGraph (Fin 2)) 0 (fun _ ↦ 1) := by
  let R : (completeGraph (Fin 2)).HopRoutingScheme := fun u v ↦
    if h : u = v then h ▸ PMF.pure Walk.nil
    else PMF.pure ((by exact h : (completeGraph (Fin 2)).Adj u v).toWalk)
  refine ⟨⟨R, le_rfl, le_rfl, ?_, ?_⟩, ⟨le_rfl, fun _ _ ↦ by norm_num⟩⟩
  · intro s t _ p hp
    by_cases hst : s = t
    · subst hst
      simp only [R, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp
    · simp only [R, hst, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp [Adj.toWalk]
  · intro D hD
    rw [ENNReal.ofReal_one, one_mul, le_optHopCongestion_iff]
    intro P
    refine iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_
    refine ENNReal.div_le_div_right ?_ _
    have hed : e = s((0 : Fin 2), 1) := by
      obtain ⟨a, b⟩ := e
      have hab : a ≠ b := by simpa using he
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    subst hed
    have hRflow : hopFlowENN (completeGraph (Fin 2)) D R s(0, 1) =
        ENNReal.ofReal (D 0 1) + ENNReal.ofReal (D 1 0) := by
      have h00 : walkExpectedEdgeCount (R 0 0) s((0 : Fin 2), 1) = 0 := by simp [R]
      have h11 : walkExpectedEdgeCount (R 1 1) s((0 : Fin 2), 1) = 0 := by simp [R]
      have h01 : walkExpectedEdgeCount (R 0 1) s((0 : Fin 2), 1) = 1 := by
        have hne : (0 : Fin 2) ≠ 1 := by decide
        simp [R, hne, Adj.toWalk, Walk.edgeCount_cons]
      have h10 : walkExpectedEdgeCount (R 1 0) s((0 : Fin 2), 1) = 1 := by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp [R, hne, Adj.toWalk, Walk.edgeCount_cons, Sym2.eq_swap]
      simp [hopFlowENN_def, Fin.sum_univ_two, h00, h01, h10, h11]
    have h01_le : ENNReal.ofReal (D 0 1) ≤
        (if h01 : 0 < D 0 1 then
          ENNReal.ofReal (D 0 1) * walkExpectedEdgeCount (P 0 1 h01).val s(0, 1)
        else 0) := by
      by_cases h01 : 0 < D 0 1
      · simp only [h01, ↓reduceDIte]
        have hge : 1 ≤ walkExpectedEdgeCount (P 0 1 h01).val s(0, 1) := by
          rw [walkExpectedEdgeCount_def]
          calc
            1 = ∑' p : (completeGraph (Fin 2)).Walk 0 1, (P 0 1 h01).val p :=
                ((P 0 1 h01).val.tsum_coe).symm
            _ ≤ ∑' p : (completeGraph (Fin 2)).Walk 0 1,
                  (P 0 1 h01).val p * (p.edgeCount s(0, 1) : ℝ≥0∞) := by
                refine tsum_le_tsum fun p ↦ le_mul_of_one_le_right' ?_
                exact_mod_cast one_le_edgeCount_of_mem_edges (mem_edges_top_fin2 (by decide) p)
        exact le_mul_of_one_le_right' hge
      · have hd0 : D 0 1 = 0 := le_antisymm (not_lt.mp h01) (hD 0 1)
        simp [hd0]
    have h10_le : ENNReal.ofReal (D 1 0) ≤
        (if h10 : 0 < D 1 0 then
          ENNReal.ofReal (D 1 0) * walkExpectedEdgeCount (P 1 0 h10).val s(0, 1)
        else 0) := by
      by_cases h10 : 0 < D 1 0
      · simp only [h10, ↓reduceDIte]
        have hge : 1 ≤ walkExpectedEdgeCount (P 1 0 h10).val s(0, 1) := by
          rw [walkExpectedEdgeCount_def]
          calc
            1 = ∑' p : (completeGraph (Fin 2)).Walk 1 0, (P 1 0 h10).val p :=
                ((P 1 0 h10).val.tsum_coe).symm
            _ ≤ ∑' p : (completeGraph (Fin 2)).Walk 1 0,
                  (P 1 0 h10).val p * (p.edgeCount s(0, 1) : ℝ≥0∞) := by
                refine tsum_le_tsum fun p ↦ le_mul_of_one_le_right' ?_
                exact_mod_cast one_le_edgeCount_of_mem_edges (mem_edges_top_fin2 (by decide) p)
        exact le_mul_of_one_le_right' hge
      · have hd0 : D 1 0 = 0 := le_antisymm (not_lt.mp h10) (hD 1 0)
        simp [hd0]
    rw [hRflow]
    simp only [Fin.sum_univ_two]
    calc
      ENNReal.ofReal (D 0 1) + ENNReal.ofReal (D 1 0)
          ≤ (if h01 : 0 < D 0 1 then
              ENNReal.ofReal (D 0 1) * walkExpectedEdgeCount (P 0 1 h01).val s(0, 1)
            else 0) +
            (if h10 : 0 < D 1 0 then
              ENNReal.ofReal (D 1 0) * walkExpectedEdgeCount (P 1 0 h10).val s(0, 1)
            else 0) := add_le_add h01_le h10_le
      _ ≤ _ := add_le_add le_add_self le_self_add

/-- Concrete `[Nontrivial]` negative witnesses on `⊥ : SimpleGraph (Fin 2)` and
`completeGraph (Fin 2)`: no `HopRoutingScheme` exists on `⊥`, `optHopCongestion` for sending unit
demand between `0` and `1` is `⊤`, and zero edge weights fail `HasPolyBoundedWeights`. -/
theorem not_exists_hopRoutingScheme_bot_fin_two :
    (IsEmpty (⊥ : SimpleGraph (Fin 2)).HopRoutingScheme) ∧
      optHopCongestion (⊥ : SimpleGraph (Fin 2)) (fun _ ↦ 1) 1
        (fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0) = ⊤ ∧
      ¬ HasPolyBoundedWeights (completeGraph (Fin 2)) 0 (fun _ ↦ 0) := by
  refine ⟨⟨fun R ↦ ?_⟩, ?_, ?_⟩
  · have hconn := R.connected (V := Fin 2)
    obtain ⟨p⟩ := hconn 0 1
    cases p with
    | cons hadj _ => exact hadj
  · refine optHopCongestion_eq_top_of_lt_edist _ _ (s := 0) (t := 1) (by simp) ?_
    have htop : (⊥ : SimpleGraph (Fin 2)).edist 0 1 = ⊤ := by
      rw [edist_eq_top_of_not_reachable]
      rintro ⟨p⟩
      cases p with
      | cons hadj _ => exact hadj
    simp [htop]
  · intro hw
    have hle := (hw.2 s((0 : Fin 2), 1) (by simp)).1
    norm_num at hle

end Witnesses

end SimpleGraph
