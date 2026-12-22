/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SteinerTree.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Euclidean Steiner Trees: Uniqueness of Minimal Fixed-Topology Realizations

This module proves Gilbert–Pollak uniqueness theorems for minimal fixed-topology realizations on
finite terminal configurations `P : Finset E` in real inner product spaces `E`, proved under
standard Lean axioms:

* uniqueness of non-degenerate degree-`3` realizations
  (`PaperLib.EuclideanGeometry.eq_of_isMinTopology_of_nondegenerate`);
* unconditional existence and uniqueness
  (`PaperLib.EuclideanGeometry.existsUnique_isMinTopology_of_affineIndependent`) when the terminal
  set `P` is affinely independent.

## Main definitions

All definitions are imported from `PaperLib.Geometry.Euclidean.SteinerTree.Basic`
(`PaperLib.EuclideanGeometry.SteinerTree`, `PaperLib.EuclideanGeometry.IsMinTopology`).

## Main results

* `PaperLib.EuclideanGeometry.eq_of_isMinTopology_of_nondegenerate`,
  `PaperLib.EuclideanGeometry.existsUnique_isMinTopology_of_affineIndependent`.

## References

* [E. N. Gilbert and H. O. Pollak, *Steiner minimal trees*][GilbertPollak1968] (1968),
  SIAM Journal on Applied Mathematics 16(1), 1–29, doi:10.1137/0116001.
* [F. K. Hwang, D. S. Richards, and P. Winter, *The Steiner Tree Problem*][HwangRichardsWinter1992]
  (1992), Annals of Discrete Mathematics 53, North-Holland, ISBN 978-0-444-89098-6.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (source licensed under CC BY
  4.0).

## Tags

Euclidean Steiner tree, fixed topology, uniqueness, strict convexity
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace PaperLib

namespace EuclideanGeometry

/-! ### Uniqueness of Minimal Fixed-Topology Realizations -/

section FixedTopologyUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `x₁, x₂ : S → E` both minimize `topologyLength P G`, then along every edge `u ~ v` of `G`
their edge difference vectors lie on a `SameRay`, so the interior combinations
`z₁ = (3/4) x₁ + (1/4) x₂` and `z₂ = (1/4) x₁ + (3/4) x₂` also minimize `topologyLength P G`,
share the exact same zero-length edges, and satisfy edgewise parallelism of `δ = f₂ - f₁`. -/
private lemma minTopology_interior_pair {P : Finset E} {S : Type*} [Fintype S]
    {G : SimpleGraph (↥P ⊕ S)} {x₁ x₂ : S → E}
    (hx₁ : IsMinTopology P G x₁) (hx₂ : IsMinTopology P G x₂) :
    let z₁ : S → E := (3 / 4 : ℝ) • x₁ + (1 / 4 : ℝ) • x₂
    let z₂ : S → E := (1 / 4 : ℝ) • x₁ + (3 / 4 : ℝ) • x₂
    let f₁ := evalPlacement P z₁
    let f₂ := evalPlacement P z₂
    let δ : ↥P ⊕ S → E := fun w ↦ f₂ w - f₁ w
    IsMinTopology P G z₁ ∧
      IsMinTopology P G z₂ ∧
      (∀ s : S, δ (.inr s) = (1 / 2 : ℝ) • (x₂ s - x₁ s)) ∧
      (∀ u v : ↥P ⊕ S, G.Adj u v →
        (f₁ u = f₁ v ↔ evalPlacement P x₁ u = evalPlacement P x₁ v ∧
          evalPlacement P x₂ u = evalPlacement P x₂ v)) ∧
      (∀ u v : ↥P ⊕ S, G.Adj u v → (f₁ u = f₁ v ↔ f₂ u = f₂ v)) ∧
      (∀ u v : ↥P ⊕ S, G.Adj u v → f₁ u ≠ f₁ v →
        ∃ c : ℝ, δ u - δ v = c • (f₁ u - f₁ v)) := by
  classical
  have hval_eq : topologyLength P G x₂ = topologyLength P G x₁ :=
    le_antisymm (hx₂ x₁) (hx₁ x₂)
  let x_mid : S → E := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hmid_eq : topologyLength P G x_mid =
      (1 / 2 : ℝ) * topologyLength P G x₁ + (1 / 2 : ℝ) * topologyLength P G x₂ := by
    have hge := hx₁ x_mid
    have hle := topologyLength_combo_le P G x₁ x₂ (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hray_edge : ∀ u v : ↥P ⊕ S, G.Adj u v →
      SameRay ℝ (evalPlacement P x₁ u - evalPlacement P x₁ v)
        (evalPlacement P x₂ u - evalPlacement P x₂ v) := by
    intro u v huv
    let a : E := evalPlacement P x₁ u - evalPlacement P x₁ v
    let b : E := evalPlacement P x₂ u - evalPlacement P x₂ v
    by_contra hnot
    have hlt_half : ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ <
        (1 / 2 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖b‖ := by
      have hle : ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ ≤
          (1 / 2 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖b‖ := by
        calc ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖
            ≤ ‖(1 / 2 : ℝ) • a‖ + ‖(1 / 2 : ℝ) • b‖ := norm_add_le _ _
          _ = (1 / 2 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖b‖ := by
              simp only [norm_smul, Real.norm_eq_abs]; norm_num
      refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      by_cases hb0 : b = 0
      · exact Or.inr (Or.inl hb0)
      have hsq : ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ ^ 2 =
          ((1 / 2 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖b‖) ^ 2 := congrArg (· ^ 2) heq
      rw [norm_add_sq_real] at hsq
      simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right] at hsq
      have hinner : ⟪a, b⟫ = ‖a‖ * ‖b‖ := by norm_num at hsq; linarith
      have hsub_sq : ‖‖b‖ • a - ‖a‖ • b‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real]
        simp only [norm_smul, Real.norm_eq_abs, abs_norm,
          real_inner_smul_left, real_inner_smul_right, hinner]
        ring
      have hsub0 : ‖b‖ • a - ‖a‖ • b = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
      exact Or.inr (Or.inr ⟨‖b‖, ‖a‖, norm_pos_iff.mpr hb0, norm_pos_iff.mpr ha0,
        sub_eq_zero.mp hsub0⟩)
    have hdiff_mid : ∀ w₁ w₂ : ↥P ⊕ S,
        evalPlacement P x_mid w₁ - evalPlacement P x_mid w₂ =
          (1 / 2 : ℝ) • (evalPlacement P x₁ w₁ - evalPlacement P x₁ w₂) +
            (1 / 2 : ℝ) • (evalPlacement P x₂ w₁ - evalPlacement P x₂ w₂) := by
      intro w₁ w₂
      rcases w₁ with p₁ | s₁ <;> rcases w₂ with p₂ | s₂ <;>
        simp only [x_mid, evalPlacement_inl, evalPlacement_inr, Pi.add_apply, Pi.smul_apply]
      · module
      · calc (p₁ : E) - ((1 / 2 : ℝ) • x₁ s₂ + (1 / 2 : ℝ) • x₂ s₂)
            = (1 : ℝ) • (p₁ : E) - ((1 / 2 : ℝ) • x₁ s₂ + (1 / 2 : ℝ) • x₂ s₂) := by rw [one_smul]
          _ = (1 / 2 : ℝ) • ((p₁ : E) - x₁ s₂) + (1 / 2 : ℝ) • ((p₁ : E) - x₂ s₂) := by module
      · calc ((1 / 2 : ℝ) • x₁ s₁ + (1 / 2 : ℝ) • x₂ s₁) - (p₂ : E)
            = ((1 / 2 : ℝ) • x₁ s₁ + (1 / 2 : ℝ) • x₂ s₁) - (1 : ℝ) • (p₂ : E) := by rw [one_smul]
          _ = (1 / 2 : ℝ) • (x₁ s₁ - (p₂ : E)) + (1 / 2 : ℝ) • (x₂ s₁ - (p₂ : E)) := by module
      · module
    have hsum_lt : topologyLength P G x_mid <
        (1 / 2 : ℝ) * topologyLength P G x₁ + (1 / 2 : ℝ) * topologyLength P G x₂ := by
      simp only [topologyLength_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨s(u, v), G.mem_edgeFinset.mpr huv, ?_⟩
      · induction e using Sym2.ind with
        | _ w₁ w₂ =>
          simp only [edgeLength_mk, dist_eq_norm, hdiff_mid w₁ w₂]
          calc ‖(1 / 2 : ℝ) • (evalPlacement P x₁ w₁ - evalPlacement P x₁ w₂) +
                  (1 / 2 : ℝ) • (evalPlacement P x₂ w₁ - evalPlacement P x₂ w₂)‖
              ≤ ‖(1 / 2 : ℝ) • (evalPlacement P x₁ w₁ - evalPlacement P x₁ w₂)‖ +
                  ‖(1 / 2 : ℝ) • (evalPlacement P x₂ w₁ - evalPlacement P x₂ w₂)‖ := norm_add_le _ _
            _ = (1 / 2 : ℝ) * ‖evalPlacement P x₁ w₁ - evalPlacement P x₁ w₂‖ +
                  (1 / 2 : ℝ) * ‖evalPlacement P x₂ w₁ - evalPlacement P x₂ w₂‖ := by
                simp only [norm_smul, Real.norm_eq_abs]; norm_num
      · simp only [edgeLength_mk, dist_eq_norm, hdiff_mid u v]
        exact hlt_half
    linarith
  let z₁ : S → E := (3 / 4 : ℝ) • x₁ + (1 / 4 : ℝ) • x₂
  let z₂ : S → E := (1 / 4 : ℝ) • x₁ + (3 / 4 : ℝ) • x₂
  have hz₁_min : IsMinTopology P G z₁ := fun y ↦ by
    calc topologyLength P G z₁
        ≤ (3 / 4 : ℝ) * topologyLength P G x₁ + (1 / 4 : ℝ) * topologyLength P G x₂ :=
          topologyLength_combo_le P G x₁ x₂ (by norm_num) (by norm_num) (by norm_num)
      _ = topologyLength P G x₁ := by rw [hval_eq]; ring
      _ ≤ topologyLength P G y := hx₁ y
  have hz₂_min : IsMinTopology P G z₂ := fun y ↦ by
    calc topologyLength P G z₂
        ≤ (1 / 4 : ℝ) * topologyLength P G x₁ + (3 / 4 : ℝ) * topologyLength P G x₂ :=
          topologyLength_combo_le P G x₁ x₂ (by norm_num) (by norm_num) (by norm_num)
      _ = topologyLength P G x₁ := by rw [hval_eq]; ring
      _ ≤ topologyLength P G y := hx₁ y
  have hdiff_z : ∀ (a b : ℝ), a + b = 1 → ∀ u v : ↥P ⊕ S,
      evalPlacement P (a • x₁ + b • x₂) u - evalPlacement P (a • x₁ + b • x₂) v =
        a • (evalPlacement P x₁ u - evalPlacement P x₁ v) +
          b • (evalPlacement P x₂ u - evalPlacement P x₂ v) := by
    intro a b hab u v
    rcases u with p₁ | s₁ <;> rcases v with p₂ | s₂ <;>
      simp only [evalPlacement_inl, evalPlacement_inr, Pi.add_apply, Pi.smul_apply]
    · calc (p₁ : E) - (p₂ : E)
          = (a + b) • ((p₁ : E) - (p₂ : E)) := by rw [hab, one_smul]
        _ = a • ((p₁ : E) - (p₂ : E)) + b • ((p₁ : E) - (p₂ : E)) := add_smul a b _
    · calc (p₁ : E) - (a • x₁ s₂ + b • x₂ s₂)
          = (a + b) • (p₁ : E) - (a • x₁ s₂ + b • x₂ s₂) := by rw [hab, one_smul]
        _ = a • ((p₁ : E) - x₁ s₂) + b • ((p₁ : E) - x₂ s₂) := by module
    · calc (a • x₁ s₁ + b • x₂ s₁) - (p₂ : E)
          = (a • x₁ s₁ + b • x₂ s₁) - (a + b) • (p₂ : E) := by rw [hab, one_smul]
        _ = a • (x₁ s₁ - (p₂ : E)) + b • (x₂ s₁ - (p₂ : E)) := by module
    · module
  have hzero_combo : ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 → ∀ u v : ↥P ⊕ S, G.Adj u v →
      (evalPlacement P (a • x₁ + b • x₂) u = evalPlacement P (a • x₁ + b • x₂) v ↔
        evalPlacement P x₁ u = evalPlacement P x₁ v ∧
          evalPlacement P x₂ u = evalPlacement P x₂ v) := by
    intro a b ha hb hab u v huv
    rw [← sub_eq_zero, hdiff_z a b hab u v,
      ← sub_eq_zero (a := evalPlacement P x₁ u), ← sub_eq_zero (a := evalPlacement P x₂ u)]
    let d₁ := evalPlacement P x₁ u - evalPlacement P x₁ v
    let d₂ := evalPlacement P x₂ u - evalPlacement P x₂ v
    change a • d₁ + b • d₂ = 0 ↔ d₁ = 0 ∧ d₂ = 0
    have hray : SameRay ℝ d₁ d₂ := hray_edge u v huv
    constructor
    · intro h0
      rcases hray with hd₁0 | hd₂0 | ⟨r₁, r₂, hr₁, hr₂, hr_eq⟩
      · refine ⟨hd₁0, ?_⟩
        rw [hd₁0, smul_zero, zero_add] at h0
        exact (smul_eq_zero.mp h0).resolve_left hb.ne'
      · refine ⟨?_, hd₂0⟩
        rw [hd₂0, smul_zero, add_zero] at h0
        exact (smul_eq_zero.mp h0).resolve_left ha.ne'
      · have hd₂ : d₂ = (r₁ / r₂) • d₁ := by
          apply smul_right_injective E hr₂.ne'
          dsimp only
          rw [smul_smul, mul_div_cancel₀ _ hr₂.ne', hr_eq]
        rw [hd₂, smul_smul, ← add_smul] at h0
        have hpos_coeff : a + b * (r₁ / r₂) ≠ 0 := by positivity
        have hd₁0 : d₁ = 0 := (smul_eq_zero.mp h0).resolve_left hpos_coeff
        exact ⟨hd₁0, by rw [hd₂, hd₁0, smul_zero]⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, smul_zero, smul_zero, add_zero]
  have hzero_z₁ := hzero_combo (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hzero_z₂ := hzero_combo (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hz₁_min, hz₂_min, ?_, hzero_z₁, fun u v huv ↦
    (hzero_z₁ u v huv).trans (hzero_z₂ u v huv).symm, ?_⟩
  · intro s
    simp only [evalPlacement_inr, Pi.add_apply, Pi.smul_apply]
    module
  · intro u v huv _
    let d₁ := evalPlacement P x₁ u - evalPlacement P x₁ v
    let d₂ := evalPlacement P x₂ u - evalPlacement P x₂ v
    have hδ_diff : (evalPlacement P z₂ u - evalPlacement P z₁ u) -
        (evalPlacement P z₂ v - evalPlacement P z₁ v) = (1 / 2 : ℝ) • (d₂ - d₁) := by
      calc (evalPlacement P z₂ u - evalPlacement P z₁ u) -
              (evalPlacement P z₂ v - evalPlacement P z₁ v)
          = (evalPlacement P z₂ u - evalPlacement P z₂ v) -
              (evalPlacement P z₁ u - evalPlacement P z₁ v) := by abel
        _ = ((1 / 4 : ℝ) • d₁ + (3 / 4 : ℝ) • d₂) -
              ((3 / 4 : ℝ) • d₁ + (1 / 4 : ℝ) • d₂) := by
            rw [hdiff_z (1 / 4) (3 / 4) (by norm_num) u v,
              hdiff_z (3 / 4) (1 / 4) (by norm_num) u v]
        _ = (1 / 2 : ℝ) • (d₂ - d₁) := by module
    have hz₁_diff : evalPlacement P z₁ u - evalPlacement P z₁ v =
        (3 / 4 : ℝ) • d₁ + (1 / 4 : ℝ) • d₂ :=
      hdiff_z (3 / 4) (1 / 4) (by norm_num) u v
    change ∃ c : ℝ, (evalPlacement P z₂ u - evalPlacement P z₁ u) -
      (evalPlacement P z₂ v - evalPlacement P z₁ v) =
        c • (evalPlacement P z₁ u - evalPlacement P z₁ v)
    rw [hδ_diff, hz₁_diff]
    have hray : SameRay ℝ d₁ d₂ := hray_edge u v huv
    rcases hray with hd₁0 | hd₂0 | ⟨r₁, r₂, hr₁, hr₂, hr_eq⟩
    · refine ⟨2, ?_⟩; rw [hd₁0]; module
    · refine ⟨-(2 / 3 : ℝ), ?_⟩; rw [hd₂0]; module
    · have hd₂ : d₂ = (r₁ / r₂) • d₁ := by
        apply smul_right_injective E hr₂.ne'
        dsimp only
        rw [smul_smul, mul_div_cancel₀ _ hr₂.ne', hr_eq]
      let denom : ℝ := 3 / 4 + (1 / 4) * (r₁ / r₂)
      have hdenom : denom ≠ 0 := by dsimp [denom]; positivity
      refine ⟨((1 / 2) * (r₁ / r₂ - 1)) / denom, ?_⟩
      rw [hd₂]
      have h1 : (3 / 4 : ℝ) • d₁ + (1 / 4 : ℝ) • ((r₁ / r₂) • d₁) = denom • d₁ := by
        dsimp [denom]; module
      have h2 : (1 / 2 : ℝ) • ((r₁ / r₂) • d₁ - d₁) = ((1 / 2) * (r₁ / r₂ - 1)) • d₁ := by
        module
      rw [h1, h2, smul_smul, div_mul_cancel₀ _ hdenom]

/-- Local Fermat impossibility at an uncollapsed degree-`3` Steiner vertex `s` of a minimal
fixed-topology realization `z₁`: two distinct incident edges cannot both be parallel to a nonzero
vector `δ₀`. -/
private lemma not_two_parallel_at_uncollapsed_steiner {P : Finset E} {S : Type*} [Fintype S]
    {G : SimpleGraph (↥P ⊕ S)} {z₁ : S → E} (hz₁ : IsMinTopology P G z₁)
    {s : S} (hdeg : (by classical exact G.degree (.inr s)) = 3)
    (hnondeg : ∀ w : ↥P ⊕ S, G.Adj (.inr s) w →
      evalPlacement P z₁ (.inr s) ≠ evalPlacement P z₁ w)
    {v₁ v₂ : ↥P ⊕ S} (hv₁ : G.Adj (.inr s) v₁) (hv₂ : G.Adj (.inr s) v₂) (hv₁₂ : v₁ ≠ v₂)
    {δ₀ : E} (hδ₀ : δ₀ ≠ 0)
    (hc₁ : ∃ c₁ : ℝ, δ₀ = c₁ • (evalPlacement P z₁ (.inr s) - evalPlacement P z₁ v₁))
    (hc₂ : ∃ c₂ : ℝ, δ₀ = c₂ • (evalPlacement P z₁ (.inr s) - evalPlacement P z₁ v₂)) :
    False := by
  classical
  let f₁ := evalPlacement P z₁
  let N : Finset (↥P ⊕ S) := G.neighborFinset (.inr s)
  have hN_card : N.card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg
  have hfermat : IsFermatPoint (fun w : ↥N ↦ f₁ w.val) (z₁ s) := by
    rw [isFermatPoint_iff]
    intro q
    let z' : S → E := Function.update z₁ s q
    have hle := hz₁ z'
    let E_inc : Finset (Sym2 (↥P ⊕ S)) := N.image (fun w ↦ s(.inr s, w))
    have hE_inc_sub : E_inc ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp hw)
    have hrest_eq : ∀ e ∈ G.edgeFinset \ E_inc,
        edgeLength (evalPlacement P z₁) e = edgeLength (evalPlacement P z') e := by
      intro e he
      obtain ⟨he_G, he_not⟩ := Finset.mem_sdiff.mp he
      rw [SimpleGraph.mem_edgeFinset] at he_G
      induction e using Sym2.ind with
      | _ a b =>
        have has : a ≠ .inr s := by
          rintro rfl
          exact he_not (Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset _ _).mpr he_G, rfl⟩)
        have hbs : b ≠ .inr s := by
          rintro rfl
          exact he_not (Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset _ _).mpr he_G.symm,
            Sym2.eq_swap⟩)
        have ha_eq : evalPlacement P z₁ a = evalPlacement P z' a := by
          cases a with
          | inl p => simp
          | inr t => simp [z', Function.update_of_ne (fun h : t = s ↦ has (h ▸ rfl))]
        have hb_eq : evalPlacement P z₁ b = evalPlacement P z' b := by
          cases b with
          | inl p => simp
          | inr t => simp [z', Function.update_of_ne (fun h : t = s ↦ hbs (h ▸ rfl))]
        simp [ha_eq, hb_eq]
    have hinj_inc : Set.InjOn (fun w : ↥P ⊕ S ↦ s((.inr s : ↥P ⊕ S), w)) (N : Set (↥P ⊕ S)) := by
      intro w₁ hw₁ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hw₂_eq⟩
      · rfl
      · exact (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hw₁) hw₂_eq.symm).elim
    have hsplit : ∀ y : S → E,
        topologyLength P G y =
          (∑ w ∈ N, dist (y s) (evalPlacement P y w)) +
            ∑ e ∈ G.edgeFinset \ E_inc, edgeLength (evalPlacement P y) e := by
      intro y
      rw [topologyLength_eq_sum, ← Finset.sum_sdiff hE_inc_sub, add_comm]
      congr 1
      rw [Finset.sum_image hinj_inc]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hN_z' : ∀ w ∈ N, evalPlacement P z' w = f₁ w := by
      intro w hw
      cases w with
      | inl p => simp [f₁]
      | inr t =>
        have hts : t ≠ s := fun h ↦ G.ne_of_adj ((G.mem_neighborFinset _ _).mp hw) (h ▸ rfl)
        simp [z', f₁, Function.update_of_ne hts]
    rw [hsplit z₁, hsplit z', Finset.sum_congr rfl fun e he ↦ (hrest_eq e he).symm] at hle
    have hsum_le : ∑ w ∈ N, dist (z₁ s) (f₁ w) ≤ ∑ w ∈ N, dist q (f₁ w) := by
      have : ∑ w ∈ N, dist (z' s) (evalPlacement P z' w) = ∑ w ∈ N, dist q (f₁ w) :=
        Finset.sum_congr rfl fun w hw ↦ by simp [z', hN_z' w hw]
      linarith
    rw [fermatObjective_eq_sum, fermatObjective_eq_sum,
      Finset.sum_coe_sort N (fun w ↦ dist (z₁ s) (f₁ w)),
      Finset.sum_coe_sort N (fun w ↦ dist q (f₁ w))]
    exact hsum_le
  have hnot_range : z₁ s ∉ Set.range (fun w : ↥N ↦ f₁ w.val) := by
    rintro ⟨w, hw⟩
    exact hnondeg w.val ((G.mem_neighborFinset _ _).mp w.property)
      ((evalPlacement_inr P z₁ s).trans hw.symm)
  have hsum_u :=
    (isFermatPoint_iff_sum_unitVec_eq_zero hnot_range).mp hfermat
  have hv₁N : v₁ ∈ N := (G.mem_neighborFinset _ _).mpr hv₁
  have hv₂N_mem : v₂ ∈ N := (G.mem_neighborFinset _ _).mpr hv₂
  have herase_card : ((N.erase v₁).erase v₂).card = 1 := by
    have hv₂N : v₂ ∈ N.erase v₁ := Finset.mem_erase.mpr ⟨hv₁₂.symm, hv₂N_mem⟩
    have h1 := Finset.card_erase_add_one hv₁N
    have h2 := Finset.card_erase_add_one hv₂N
    omega
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp herase_card
  have hv₃_er : v₃ ∈ (N.erase v₁).erase v₂ := hv₃_eq ▸ Finset.mem_singleton_self v₃
  have hv₃₂ : v₃ ≠ v₂ := (Finset.mem_erase.mp hv₃_er).1
  have hv₃₁ : v₃ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃_er).2).1
  have hv₃N : v₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃_er).2).2
  have hN_eq : N = {v₁, v₂, v₃} := by
    ext z
    rcases eq_or_ne z v₁ with rfl | hz1
    · simp [hv₁N]
    rcases eq_or_ne z v₂ with rfl | hz2
    · simp [hv₂N_mem]
    have : z ∈ N ↔ z ∈ (N.erase v₁).erase v₂ := by simp [hz1, hz2]
    rw [this, hv₃_eq]
    simp [hz1, hz2]
  let u₁ : E := unitVec (f₁ (.inr s)) (f₁ v₁)
  let u₂ : E := unitVec (f₁ (.inr s)) (f₁ v₂)
  let u₃ : E := unitVec (f₁ (.inr s)) (f₁ v₃)
  have hu₁_norm : ‖u₁‖ = 1 := norm_unitVec (hnondeg v₁ hv₁)
  have hu₂_norm : ‖u₂‖ = 1 := norm_unitVec (hnondeg v₂ hv₂)
  have hu₃_norm : ‖u₃‖ = 1 :=
    norm_unitVec (hnondeg v₃ ((G.mem_neighborFinset _ _).mp hv₃N))
  have hsum3 : u₁ + u₂ + u₃ = 0 := by
    have hfs : z₁ s = f₁ (.inr s) := (evalPlacement_inr P z₁ s).symm
    simp_rw [hfs] at hsum_u
    rw [Finset.sum_coe_sort N (fun w ↦ unitVec (f₁ (.inr s)) (f₁ w))] at hsum_u
    rw [hN_eq, Finset.sum_insert (by simp [hv₁₂, hv₃₁.symm]),
      Finset.sum_pair hv₃₂.symm, ← add_assoc] at hsum_u
    exact hsum_u
  have hu₃_neg : u₃ = -(u₁ + u₂) := eq_neg_of_add_eq_zero_right hsum3
  have hinner12 : ⟪u₁, u₂⟫ = -(1 / 2) := by
    have hsq : ‖u₁ + u₂‖ ^ 2 = 1 := by
      have : ‖u₃‖ ^ 2 = 1 := by rw [hu₃_norm]; norm_num
      rwa [hu₃_neg, norm_neg] at this
    rw [norm_add_sq_real, hu₁_norm, hu₂_norm] at hsq
    linarith
  obtain ⟨c₁, hc₁_eq⟩ := hc₁
  obtain ⟨c₂, hc₂_eq⟩ := hc₂
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ hδ₀ (by rw [hc₁_eq, h, zero_smul])
  have hc₂_ne : c₂ ≠ 0 := fun h ↦ hδ₀ (by rw [hc₂_eq, h, zero_smul])
  have hd₁_pos : 0 < dist (f₁ (.inr s)) (f₁ v₁) := dist_pos.mpr (hnondeg v₁ hv₁)
  have hd₂_pos : 0 < dist (f₁ (.inr s)) (f₁ v₂) := dist_pos.mpr (hnondeg v₂ hv₂)
  have hu₁_par : u₁ = (-(c₁ * dist (f₁ (.inr s)) (f₁ v₁))⁻¹) • δ₀ := by
    dsimp only [u₁]
    rw [unitVec_eq_smul_sub, hc₁_eq, smul_smul]
    change ((dist (f₁ (.inr s)) (f₁ v₁))⁻¹ • (f₁ v₁ - f₁ (.inr s))) =
      (-(c₁ * dist (f₁ (.inr s)) (f₁ v₁))⁻¹ * c₁) • (f₁ (.inr s) - f₁ v₁)
    have h1 : -(c₁ * dist (f₁ (.inr s)) (f₁ v₁))⁻¹ * c₁ = -(dist (f₁ (.inr s)) (f₁ v₁))⁻¹ := by
      field_simp [hc₁_ne, hd₁_pos.ne']
    rw [h1, neg_smul, ← smul_neg, neg_sub]
  have hu₂_par : u₂ = (-(c₂ * dist (f₁ (.inr s)) (f₁ v₂))⁻¹) • δ₀ := by
    dsimp only [u₂]
    rw [unitVec_eq_smul_sub, hc₂_eq, smul_smul]
    change ((dist (f₁ (.inr s)) (f₁ v₂))⁻¹ • (f₁ v₂ - f₁ (.inr s))) =
      (-(c₂ * dist (f₁ (.inr s)) (f₁ v₂))⁻¹ * c₂) • (f₁ (.inr s) - f₁ v₂)
    have h1 : -(c₂ * dist (f₁ (.inr s)) (f₁ v₂))⁻¹ * c₂ = -(dist (f₁ (.inr s)) (f₁ v₂))⁻¹ := by
      field_simp [hc₂_ne, hd₂_pos.ne']
    rw [h1, neg_smul, ← smul_neg, neg_sub]
  let a₁ : ℝ := -(c₁ * dist (f₁ (.inr s)) (f₁ v₁))⁻¹
  let a₂ : ℝ := -(c₂ * dist (f₁ (.inr s)) (f₁ v₂))⁻¹
  have hn1 : |a₁| * ‖δ₀‖ = 1 := by
    have := hu₁_norm; rwa [hu₁_par, norm_smul, Real.norm_eq_abs] at this
  have hn2 : |a₂| * ‖δ₀‖ = 1 := by
    have := hu₂_norm; rwa [hu₂_par, norm_smul, Real.norm_eq_abs] at this
  have habs_inner : |⟪u₁, u₂⟫| = 1 := by
    rw [hu₁_par, hu₂_par, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, abs_mul, abs_mul, abs_sq]
    calc |a₁| * (|a₂| * ‖δ₀‖ ^ 2) = (|a₁| * ‖δ₀‖) * (|a₂| * ‖δ₀‖) := by ring
      _ = 1 := by rw [hn1, hn2, mul_one]
  rw [hinner12] at habs_inner
  norm_num at habs_inner

/-- In any tree `G` rooted at `r₀`, every vertex `x ≠ r₀` has a unique neighbor `u` with
`G.dist r₀ u + 1 = G.dist r₀ x`, and every other neighbor `v ≠ u` satisfies
`G.dist r₀ v = G.dist r₀ x + 1` and `r₀ ∈ G.bridgeReachSet x v`. -/
private lemma tree_unique_parent_and_children_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (r₀ x : V) (hxr : x ≠ r₀) :
    ∃ u : V, G.Adj x u ∧ G.dist r₀ u + 1 = G.dist r₀ x ∧
      ∀ v : V, G.Adj x v → v ≠ u →
        G.dist r₀ v = G.dist r₀ x + 1 ∧ r₀ ∈ G.bridgeReachSet x v := by
  -- Use bridgeReachSet decomposition around x!
  have hr₀_mem : r₀ ∈ ({x}ᶜ : Set V) := hxr.symm
  rw [← hG.biUnion_bridgeReachSet_neighborSet x] at hr₀_mem
  simp only [Set.mem_iUnion, SimpleGraph.mem_neighborSet] at hr₀_mem
  obtain ⟨u, hxu, hr₀_u⟩ := hr₀_mem
  have hbr_ux := hG.isBridge_of_adj hxu.symm
  have hdist_x : G.dist r₀ u + 1 = G.dist r₀ x := by
    have h1 := hbr_ux.dist_eq_add_one_add_of_adj hxu.symm hr₀_u
      (G.self_mem_bridgeReachSet x u)
    rw [G.dist_self, add_zero] at h1
    exact h1.symm
  refine ⟨u, hxu, hdist_x, fun v hxv hvu ↦ ?_⟩
  have hdisj : Disjoint (G.bridgeReachSet u x) (G.bridgeReachSet v x) :=
    hG.pairwise_disjoint_bridgeReachSet_neighborSet x
      (i := ⟨u, hxu⟩) (j := ⟨v, hxv⟩) (fun h ↦ hvu (congrArg Subtype.val h).symm)
  have hr₀_not_v : r₀ ∉ G.bridgeReachSet v x := Set.disjoint_left.mp hdisj hr₀_u
  have hbr_xv := hG.isBridge_of_adj hxv
  have hr₀_xv : r₀ ∈ G.bridgeReachSet x v := by
    by_contra hnot
    exact hr₀_not_v
      ((hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_xv r₀).mpr hnot)
  have hdist_v := hbr_xv.dist_eq_add_one_add_of_adj hxv hr₀_xv (G.self_mem_bridgeReachSet v x)
  rw [G.dist_self, add_zero] at hdist_v
  exact ⟨hdist_v, hr₀_xv⟩

/-- **Gilbert–Pollak Fixed-Topology Uniqueness (Non-Degenerate Case)**: if `G` is a tree on
`↥P ⊕ S` (`P.Nonempty`) in which every Steiner label `s : S` has degree `3`, and `x₁ : S → E` is a
minimal realization whose edges all have nonzero Euclidean length, then `x₁` is the unique minimal
realization of `G`. -/
theorem eq_of_isMinTopology_of_nondegenerate {P : Finset E} (hP : P.Nonempty)
    {S : Type*} [Fintype S] {G : SimpleGraph (↥P ⊕ S)} (hG : G.IsTree)
    (hdeg : ∀ s : S, (by classical exact G.degree (.inr s)) = 3)
    {x₁ x₂ : S → E} (hx₁ : IsMinTopology P G x₁) (hx₂ : IsMinTopology P G x₂)
    (hnondeg : ∀ u v : ↥P ⊕ S, G.Adj u v →
      evalPlacement P x₁ u ≠ evalPlacement P x₁ v) :
    x₂ = x₁ := by
  classical
  by_contra hne
  obtain ⟨hz₁, _, hδ_inr, hzero_z₁, _, hpar⟩ := minTopology_interior_pair hx₁ hx₂
  let z₁ : S → E := (3 / 4 : ℝ) • x₁ + (1 / 4 : ℝ) • x₂
  let z₂ : S → E := (1 / 4 : ℝ) • x₁ + (3 / 4 : ℝ) • x₂
  let f₁ := evalPlacement P z₁
  let f₂ := evalPlacement P z₂
  let δ : ↥P ⊕ S → E := fun w ↦ f₂ w - f₁ w
  change ∀ u v : ↥P ⊕ S, G.Adj u v → f₁ u ≠ f₁ v → ∃ c : ℝ, δ u - δ v = c • (f₁ u - f₁ v) at hpar
  have hf₁_nondeg : ∀ u v : ↥P ⊕ S, G.Adj u v → f₁ u ≠ f₁ v := fun u v huv h0 ↦
    hnondeg u v huv ((hzero_z₁ u v huv).mp h0).1
  obtain ⟨p₀, hp₀⟩ := hP
  let r₀ : ↥P ⊕ S := .inl ⟨p₀, hp₀⟩
  have hex_mov : ∃ s : S, δ (.inr s) ≠ 0 := by
    by_contra! hall
    apply hne
    ext s
    have h0 : (1 / 2 : ℝ) • (x₂ s - x₁ s) = 0 := (hδ_inr s).symm.trans (hall s)
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  obtain ⟨s₀, hs₀⟩ := hex_mov
  let M : Finset (↥P ⊕ S) := Finset.univ.filter fun w : ↥P ⊕ S ↦ δ w ≠ 0
  have hM_ne : M.Nonempty := ⟨.inr s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ := M.exists_max_image (G.dist r₀) hM_ne
  have hδ_wmax : δ w_max ≠ 0 := (Finset.mem_filter.mp hw_max_mem).2
  obtain ⟨s_max, rfl⟩ : ∃ s_max : S, w_max = .inr s_max := by
    cases w_max with
    | inl p => simp [δ, f₁, f₂] at hδ_wmax
    | inr s => exact ⟨s, rfl⟩
  obtain ⟨u_par, hxu_par, _, hchildren⟩ :=
    tree_unique_parent_and_children_dist hG r₀ (.inr s_max) (fun h ↦ nomatch h)
  have hcard_er : ((G.neighborFinset (.inr s_max)).erase u_par).card = 2 := by
    have h1 : (G.neighborFinset (.inr s_max)).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg s_max
    have h2 := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr hxu_par)
    omega
  obtain ⟨v₁, v₂, hv₁₂, her_eq⟩ := Finset.card_eq_two.mp hcard_er
  have hv₁_er : v₁ ∈ (G.neighborFinset (.inr s_max)).erase u_par :=
    her_eq ▸ Finset.mem_insert_self v₁ {v₂}
  have hv₂_er : v₂ ∈ (G.neighborFinset (.inr s_max)).erase u_par :=
    her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
  have hv₁_adj : G.Adj (.inr s_max) v₁ :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hv₁_er).2
  have hv₂_adj : G.Adj (.inr s_max) v₂ :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hv₂_er).2
  have hδ_v₁ : δ v₁ = 0 := by
    by_contra h1
    have hm : v₁ ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hle := hw_max_ge v₁ hm
    have hgt := (hchildren v₁ hv₁_adj (Finset.mem_erase.mp hv₁_er).1).1
    omega
  have hδ_v₂ : δ v₂ = 0 := by
    by_contra h2
    have hm : v₂ ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hle := hw_max_ge v₂ hm
    have hgt := (hchildren v₂ hv₂_adj (Finset.mem_erase.mp hv₂_er).1).1
    omega
  obtain ⟨c₁, hc₁⟩ := hpar (.inr s_max) v₁ hv₁_adj (hf₁_nondeg (.inr s_max) v₁ hv₁_adj)
  obtain ⟨c₂, hc₂⟩ := hpar (.inr s_max) v₂ hv₂_adj (hf₁_nondeg (.inr s_max) v₂ hv₂_adj)
  rw [hδ_v₁, sub_zero] at hc₁
  rw [hδ_v₂, sub_zero] at hc₂
  exact not_two_parallel_at_uncollapsed_steiner hz₁ (hdeg s_max)
    (fun w hw ↦ hf₁_nondeg (.inr s_max) w hw) hv₁_adj hv₂_adj hv₁₂ hδ_wmax ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩

/-- Three points in the convex hulls of three pairwise disjoint subsets of an affinely independent
finite point set `P` cannot have nonzero collinear displacements from a common point `q`. -/
private lemma not_collinear_three_disjoint_convexHull_branches {P : Finset E}
    (haff : AffineIndependent ℝ (Subtype.val : ↥P → E))
    {P₁ P₂ P₃ : Finset ↥P}
    (h12 : Disjoint P₁ P₂) (h13 : Disjoint P₁ P₃) (h23 : Disjoint P₂ P₃)
    {p₁ p₂ p₃ q δ₀ : E}
    (hp₁ : p₁ ∈ convexHull ℝ ((Subtype.val : ↥P → E) '' (P₁ : Set ↥P)))
    (hp₂ : p₂ ∈ convexHull ℝ ((Subtype.val : ↥P → E) '' (P₂ : Set ↥P)))
    (hp₃ : p₃ ∈ convexHull ℝ ((Subtype.val : ↥P → E) '' (P₃ : Set ↥P)))
    {c₁ c₂ c₃ : ℝ}
    (heq₁ : p₁ - q = c₁ • δ₀) (heq₂ : p₂ - q = c₂ • δ₀) (heq₃ : p₃ - q = c₃ • δ₀) :
    False := by
  classical
  have hex_weights : ∀ (Q : Finset ↥P) (x : E),
      x ∈ convexHull ℝ ((Subtype.val : ↥P → E) '' (Q : Set ↥P)) →
      ∃ w : ↥P → ℝ, (∀ p ∉ Q, w p = 0) ∧ ∑ p ∈ Q, w p = 1 ∧ ∑ p ∈ Q, w p • (p : E) = x := by
    intro Q x hx
    rw [← Finset.coe_image] at hx
    obtain ⟨u, _, hu_sum, hu_eq⟩ := Finset.mem_convexHull'.mp hx
    let w : ↥P → ℝ := fun p ↦ if p ∈ Q then u (p : E) else 0
    have hinj : Set.InjOn (Subtype.val : ↥P → E) (Q : Set ↥P) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    refine ⟨w, fun p hp ↦ by simp [w, hp], ?_, ?_⟩
    · rw [← hu_sum, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [w, hp]
    · rw [← hu_eq, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [w, hp]
  obtain ⟨w₁, hw₁_zero, hw₁_sum, hw₁_eq⟩ := hex_weights P₁ p₁ hp₁
  obtain ⟨w₂, hw₂_zero, hw₂_sum, hw₂_eq⟩ := hex_weights P₂ p₂ hp₂
  obtain ⟨w₃, hw₃_zero, hw₃_sum, hw₃_eq⟩ := hex_weights P₃ p₃ hp₃
  have hlin_zero : ∀ (μ₁ μ₂ μ₃ : ℝ),
      μ₁ + μ₂ + μ₃ = 0 → μ₁ • p₁ + μ₂ • p₂ + μ₃ • p₃ = 0 →
      μ₁ = 0 ∧ μ₂ = 0 ∧ μ₃ = 0 := by
    intro μ₁ μ₂ μ₃ hsum_μ hvec_μ
    let ω : ↥P → ℝ := fun p ↦ μ₁ * w₁ p + μ₂ * w₂ p + μ₃ * w₃ p
    have hsum_univ : ∀ (Q : Finset ↥P) (w : ↥P → ℝ), (∀ p ∉ Q, w p = 0) →
        ∑ p : ↥P, w p = ∑ p ∈ Q, w p ∧
          ∑ p : ↥P, w p • (p : E) = ∑ p ∈ Q, w p • (p : E) := by
      intro Q w hw0
      refine ⟨(Finset.sum_subset (Finset.subset_univ Q) fun p _ hp ↦ hw0 p hp).symm,
        (Finset.sum_subset (Finset.subset_univ Q) fun p _ hp ↦ by
          rw [hw0 p hp, zero_smul]).symm⟩
    obtain ⟨hs1, hv1⟩ := hsum_univ P₁ w₁ hw₁_zero
    obtain ⟨hs2, hv2⟩ := hsum_univ P₂ w₂ hw₂_zero
    obtain ⟨hs3, hv3⟩ := hsum_univ P₃ w₃ hw₃_zero
    have hω_sum : ∑ p : ↥P, ω p = 0 := by
      simp only [ω, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, hs3,
        hw₁_sum, hw₂_sum, hw₃_sum, mul_one]
      exact hsum_μ
    have hω_vec : ∑ p : ↥P, ω p • (p : E) = 0 := by
      have : ∑ p : ↥P, ω p • (p : E) =
          μ₁ • ∑ p : ↥P, w₁ p • (p : E) + μ₂ • ∑ p : ↥P, w₂ p • (p : E) +
            μ₃ • ∑ p : ↥P, w₃ p • (p : E) := by
        simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [ω]; module
      rw [this, hv1, hv2, hv3, hw₁_eq, hw₂_eq, hw₃_eq]
      exact hvec_μ
    have hω_zero : ∀ p : ↥P, ω p = 0 := fun p ↦
      affineIndependent_iff.mp haff Finset.univ ω hω_sum hω_vec p (Finset.mem_univ p)
    have hμ₁ : μ₁ = 0 := by
      have : ∑ p ∈ P₁, ω p = μ₁ := by
        calc ∑ p ∈ P₁, ω p = ∑ p ∈ P₁, μ₁ * w₁ p := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              simp [ω, hw₂_zero p (Finset.disjoint_left.mp h12 hp),
                hw₃_zero p (Finset.disjoint_left.mp h13 hp)]
          _ = μ₁ * ∑ p ∈ P₁, w₁ p := (Finset.mul_sum P₁ w₁ μ₁).symm
          _ = μ₁ := by rw [hw₁_sum, mul_one]
      rw [← this]
      exact Finset.sum_eq_zero fun p _ ↦ hω_zero p
    have hμ₂ : μ₂ = 0 := by
      have : ∑ p ∈ P₂, ω p = μ₂ := by
        calc ∑ p ∈ P₂, ω p = ∑ p ∈ P₂, μ₂ * w₂ p := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              simp [ω, hw₁_zero p (Finset.disjoint_right.mp h12 hp),
                hw₃_zero p (Finset.disjoint_left.mp h23 hp)]
          _ = μ₂ * ∑ p ∈ P₂, w₂ p := (Finset.mul_sum P₂ w₂ μ₂).symm
          _ = μ₂ := by rw [hw₂_sum, mul_one]
      rw [← this]
      exact Finset.sum_eq_zero fun p _ ↦ hω_zero p
    exact ⟨hμ₁, hμ₂, by linarith⟩
  have hp₁_eq : p₁ = q + c₁ • δ₀ := eq_add_of_sub_eq' heq₁
  have hp₂_eq : p₂ = q + c₂ • δ₀ := eq_add_of_sub_eq' heq₂
  have hp₃_eq : p₃ = q + c₃ • δ₀ := eq_add_of_sub_eq' heq₃
  by_cases hc12 : c₁ = c₂
  · have hcomb : (1 : ℝ) • p₁ + (-1 : ℝ) • p₂ + (0 : ℝ) • p₃ = 0 := by
      rw [hp₁_eq, hp₂_eq, hc12]; module
    have ⟨h10, _, _⟩ := hlin_zero 1 (-1) 0 (by ring) hcomb
    norm_num at h10
  · have hcomb : (c₂ - c₃) • p₁ + (c₃ - c₁) • p₂ + (c₁ - c₂) • p₃ = 0 := by
      rw [hp₁_eq, hp₂_eq, hp₃_eq]; module
    have ⟨_, _, h30⟩ := hlin_zero (c₂ - c₃) (c₃ - c₁) (c₁ - c₂) (by ring) hcomb
    exact hc12 (sub_eq_zero.mp h30)

/-- Branch convex-hull containment for a minimal fixed-topology realization `z₁`: for any bridge
edge `a ~ b` of `G`, every vertex in `B := G.bridgeReachSet b a` is mapped by `f₁` into
`convexHull ℝ (insert (f₁ a) (↑ '' {p : ↥P | .inl p ∈ B}))`. -/
private lemma evalPlacement_mem_branch_convexHull {P : Finset E} {S : Type*} [Fintype S]
    {G : SimpleGraph (↥P ⊕ S)} (hG : G.IsTree)
    {z₁ : S → E} (hz₁ : IsMinTopology P G z₁)
    {a b : ↥P ⊕ S} (hab : G.Adj a b) :
    evalPlacement P z₁ b ∈ convexHull ℝ
      (insert (evalPlacement P z₁ a)
        ((Subtype.val : ↥P → E) '' {p : ↥P | (.inl p : ↥P ⊕ S) ∈ G.bridgeReachSet b a})) := by
  classical
  let f₁ := evalPlacement P z₁
  let B : Set (↥P ⊕ S) := G.bridgeReachSet b a
  let PB : Finset E := insert (f₁ a)
    ((Finset.univ.filter fun p : ↥P ↦ (.inl p : ↥P ⊕ S) ∈ B).image Subtype.val)
  have hPB_coe : (PB : Set E) =
      insert (f₁ a) ((Subtype.val : ↥P → E) '' {p : ↥P | (.inl p : ↥P ⊕ S) ∈ B}) := by
    ext x
    simp [PB]
  rw [← hPB_coe]
  have hPB_ne : PB.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨π, hπ_mem, hπ_fix, hπ_lip, hπ_strict⟩ :=
    exists_isMinTopology hPB_ne (⊥ : SimpleGraph (↥PB ⊕ Fin 0)) |> fun _ ↦
      -- Re-derive Hilbert projection onto convexHull ℝ (PB : Set E) directly
      exists_norm_eq_iInf_of_complete_convex
        (Finset.coe_nonempty.mpr hPB_ne).convexHull
        (PB.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isComplete
        (convex_convexHull ℝ (PB : Set E)) |> fun hproj ↦
        (⟨fun u ↦ Classical.choose (hproj u),
          fun u ↦ (Classical.choose_spec (hproj u)).1,
          fun u hu ↦ by
            have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (PB : Set E))
              (Classical.choose_spec (hproj u)).1).mp (Classical.choose_spec (hproj u)).2 u hu
            rw [real_inner_self_eq_norm_sq] at h
            exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
              (le_antisymm h (sq_nonneg _))))).symm,
          fun u v ↦ by
            let πu := Classical.choose (hproj u)
            let πv := Classical.choose (hproj v)
            have h1 := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (PB : Set E))
              (Classical.choose_spec (hproj u)).1).mp (Classical.choose_spec (hproj u)).2
              πv (Classical.choose_spec (hproj v)).1
            have h2 := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (PB : Set E))
              (Classical.choose_spec (hproj v)).1).mp (Classical.choose_spec (hproj v)).2
              πu (Classical.choose_spec (hproj u)).1
            have hcs : ‖πu - πv‖ ^ 2 ≤ ⟪u - v, πu - πv⟫ := by
              have hdiff : (u - v) - (πu - πv) = (u - πu) - (v - πv) := by abel
              have hsum : 0 ≤ ⟪(u - v) - (πu - πv), πu - πv⟫ := by
                rw [hdiff, inner_sub_left]
                have h1' : 0 ≤ ⟪u - πu, πu - πv⟫ := by
                  have : πu - πv = -(πv - πu) := by abel
                  rw [this, inner_neg_right]; linarith
                linarith
              rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum; linarith
            have hle := hcs.trans (real_inner_le_norm (u - v) (πu - πv))
            rw [dist_eq_norm, dist_eq_norm]
            by_cases h0 : ‖πu - πv‖ = 0
            · rw [h0]; exact norm_nonneg _
            · have hp : 0 < ‖πu - πv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
              nlinarith,
          fun u v hu hv ↦ by
            let πu := Classical.choose (hproj u)
            let πv := Classical.choose (hproj v)
            have hfv : πv = v := by
              have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (PB : Set E))
                (Classical.choose_spec (hproj v)).1).mp (Classical.choose_spec (hproj v)).2 v hv
              rw [real_inner_self_eq_norm_sq] at h
              exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
                (le_antisymm h (sq_nonneg _))))).symm
            change dist πu πv < dist u v
            rw [hfv, dist_eq_norm, dist_eq_norm]
            have hne : u - πu ≠ 0 := fun h ↦
              hu (sub_eq_zero.mp h ▸ (Classical.choose_spec (hproj u)).1)
            have hpos : 0 < ‖u - πu‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
            have h1 := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (PB : Set E))
              (Classical.choose_spec (hproj u)).1).mp (Classical.choose_spec (hproj u)).2 v hv
            have hexp : ‖u - v‖ ^ 2 = ‖u - πu‖ ^ 2 + ‖πu - v‖ ^ 2 - 2 * ⟪u - πu, v - πu⟫ := by
              have : u - v = (u - πu) - (v - πu) := by abel
              rw [this, norm_sub_sq_real, norm_sub_rev v πu]; ring
            by_contra! hge
            have : ‖u - v‖ ^ 2 ≤ ‖πu - v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hge 2
            linarith⟩ :
          ∃ π : E → E,
            (∀ u, π u ∈ convexHull ℝ (PB : Set E)) ∧
            (∀ u ∈ convexHull ℝ (PB : Set E), π u = u) ∧
            (∀ u v, dist (π u) (π v) ≤ dist u v) ∧
            (∀ u v, u ∉ convexHull ℝ (PB : Set E) → v ∈ convexHull ℝ (PB : Set E) →
              dist (π u) (π v) < dist u v))
  by_contra hb_not
  let z' : S → E := fun s ↦ if (.inr s : ↥P ⊕ S) ∈ B then π (z₁ s) else z₁ s
  have heval_B : ∀ w : ↥P ⊕ S,
      evalPlacement P z' w = if w ∈ B then π (f₁ w) else f₁ w := by
    intro w
    cases w with
    | inl p =>
      by_cases hpB : (.inl p : ↥P ⊕ S) ∈ B
      · have hpPB : (p : E) ∈ PB := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpB⟩, rfl⟩)
        simp [hpB, f₁, hπ_fix (p : E) (subset_convexHull ℝ (PB : Set E) hpPB)]
      · simp [hpB, f₁]
    | inr s => simp [z', f₁]
  have hbr := hG.isBridge_of_adj hab
  have ha_not_B : a ∉ B :=
    Set.disjoint_left.mp hbr.disjoint_bridgeReachSet (G.self_mem_bridgeReachSet a b)
  have hb_in_B : b ∈ B := G.self_mem_bridgeReachSet b a
  have hcross : ∀ u v : ↥P ⊕ S, G.Adj u v → u ∈ B → v ∉ B → u = b ∧ v = a := by
    intro u v huv huB hvB
    by_contra hne_ba
    have hne_sym : s(u, v) ≠ s(b, a) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_ba ⟨rfl, rfl⟩
      · exact hvB hb_in_B
    have hdel : (G.deleteEdges {s(b, a)}).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨huv, hne_sym⟩
    exact hvB (huB.trans hdel.reachable)
  have hlt : topologyLength P G z' < topologyLength P G z₁ := by
    rw [topologyLength_eq_sum, topologyLength_eq_sum]
    refine Finset.sum_lt_sum (fun e he ↦ ?_) ⟨s(b, a), G.mem_edgeFinset.mpr hab.symm, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        simp only [edgeLength_mk, heval_B u, heval_B v]
        have haK : f₁ a ∈ convexHull ℝ (PB : Set E) :=
          subset_convexHull ℝ (PB : Set E) (Finset.mem_insert_self _ _)
        have hπa : π (f₁ a) = f₁ a := hπ_fix (f₁ a) haK
        by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
        · simp only [huB, hvB, ↓reduceIte]; exact hπ_lip _ _
        · obtain ⟨hub, hva⟩ := hcross u v he huB hvB
          rw [hub, hva]
          simp only [hb_in_B, ha_not_B, ↓reduceIte]
          have hst := (hπ_strict (f₁ b) (f₁ a) hb_not haK).le
          rwa [hπa] at hst
        · obtain ⟨hvb, hua⟩ := hcross v u he.symm hvB huB
          rw [hua, hvb]
          simp only [ha_not_B, hb_in_B, ↓reduceIte]
          rw [dist_comm (f₁ a), dist_comm (f₁ a)]
          have hst := (hπ_strict (f₁ b) (f₁ a) hb_not haK).le
          rwa [hπa] at hst
        · simp only [huB, hvB, ↓reduceIte]; exact le_rfl
    · simp only [edgeLength_mk, heval_B b, heval_B a, hb_in_B, ha_not_B, ↓reduceIte]
      have haK : f₁ a ∈ convexHull ℝ (PB : Set E) :=
        subset_convexHull ℝ (PB : Set E) (Finset.mem_insert_self _ _)
      have hst := hπ_strict (f₁ b) (f₁ a) hb_not haK
      rwa [hπ_fix (f₁ a) haK] at hst
  exact not_lt_of_ge (hz₁ z') hlt

/-- **Gilbert–Pollak Fixed-Topology Existence and Uniqueness (Affinely Independent Terminals)**:
for any nonempty affinely independent finite terminal set `P` in a real inner product space `E` and
any tree `G` on `↥P ⊕ S` (`[Fintype S]`) in which every Steiner label `s : S` has degree `3`, there
exists a unique minimal realization `x : S → E` of `G`. -/
theorem existsUnique_isMinTopology_of_affineIndependent {P : Finset E} (hP : P.Nonempty)
    (haff : AffineIndependent ℝ (Subtype.val : ↥P → E))
    {S : Type*} [Fintype S] {G : SimpleGraph (↥P ⊕ S)} (hG : G.IsTree)
    (hdeg : ∀ s : S, (by classical exact G.degree (.inr s)) = 3) :
    ∃! x : S → E, IsMinTopology P G x := by
  classical
  obtain ⟨x₁, hx₁, _⟩ := exists_isMinTopology hP G
  refine ⟨x₁, hx₁, fun x₂ hx₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨hz₁, _, hδ_inr, _, hsame_zero, hpar⟩ := minTopology_interior_pair hx₁ hx₂
  let z₁ : S → E := (3 / 4 : ℝ) • x₁ + (1 / 4 : ℝ) • x₂
  let z₂ : S → E := (1 / 4 : ℝ) • x₁ + (3 / 4 : ℝ) • x₂
  let f₁ := evalPlacement P z₁
  let f₂ := evalPlacement P z₂
  let δ : ↥P ⊕ S → E := fun w ↦ f₂ w - f₁ w
  change ∀ u v : ↥P ⊕ S, G.Adj u v → f₁ u ≠ f₁ v → ∃ c : ℝ, δ u - δ v = c • (f₁ u - f₁ v) at hpar
  let G₀ : SimpleGraph (↥P ⊕ S) :=
    SimpleGraph.fromRel fun a b ↦ G.Adj a b ∧ f₁ a = f₁ b
  have hG₀_le : G₀ ≤ G := fun a b hab ↦ by
    obtain ⟨_, hrel⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hab
    rcases hrel with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact h.symm
  have hG₀_adj_iff : ∀ a b : ↥P ⊕ S, G₀.Adj a b ↔ G.Adj a b ∧ f₁ a = f₁ b := by
    intro a b
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨G.ne_of_adj h1, Or.inl ⟨h1, h2⟩⟩
  have hG₀_f₁ : ∀ {a b : ↥P ⊕ S}, G₀.Reachable a b → f₁ a = f₁ b := by
    intro a b hr
    obtain ⟨walk⟩ := hr
    induction walk with
    | nil => rfl
    | @cons x y _ hxy _ ih => exact ((hG₀_adj_iff x y).mp hxy).2.trans ih
  have hG₀_δ : ∀ {a b : ↥P ⊕ S}, G₀.Reachable a b → δ a = δ b := by
    intro a b hr
    obtain ⟨walk⟩ := hr
    induction walk with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      obtain ⟨hG_xy, hf₁_xy⟩ := (hG₀_adj_iff x y).mp hxy
      have hf₂_xy : f₂ x = f₂ y := (hsame_zero x y hG_xy).mp hf₁_xy
      have hδ_xy : δ x = δ y := by simp [δ, hf₁_xy, hf₂_xy]
      exact hδ_xy.trans ih
  have hG₀_induce_tree : ∀ w : ↥P ⊕ S,
      (G.induce {y : ↥P ⊕ S | G₀.Reachable w y}).IsTree := by
    intro w
    let C : Set (↥P ⊕ S) := {y | G₀.Reachable w y}
    let embC : G.induce C ↪g G := SimpleGraph.Embedding.induce C
    refine ⟨{ preconnected := ?_, nonempty := ⟨⟨w, SimpleGraph.Reachable.refl w⟩⟩ },
      hG.isAcyclic.comap embC.toHom embC.injective⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨walk₀⟩ := ha.symm.trans hb
    induction walk₀ with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy rest ih =>
      have hyC : y ∈ C := ha.trans hxy.reachable
      have hadj_ind : (G.induce C).Adj ⟨x, ha⟩ ⟨y, hyC⟩ := hG₀_le hxy
      exact hadj_ind.reachable.trans (ih hyC (hyC.trans rest.reachable))
  obtain ⟨p₀, hp₀⟩ := hP
  let r₀ : ↥P ⊕ S := .inl ⟨p₀, hp₀⟩
  let compRootDist (w : ↥P ⊕ S) : ℕ :=
    (Finset.univ.filter fun y : ↥P ⊕ S ↦ G₀.Reachable w y).inf'
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, SimpleGraph.Reachable.refl w⟩⟩ (G.dist r₀)
  have hex_mov : ∃ s : S, δ (.inr s) ≠ 0 := by
    by_contra! hall
    apply hne
    ext s
    have h0 : (1 / 2 : ℝ) • (x₂ s - x₁ s) = 0 := (hδ_inr s).symm.trans (hall s)
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  obtain ⟨s₀, hs₀⟩ := hex_mov
  let M : Finset (↥P ⊕ S) := Finset.univ.filter fun w : ↥P ⊕ S ↦ δ w ≠ 0
  have hM_ne : M.Nonempty := ⟨.inr s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ := M.exists_max_image compRootDist hM_ne
  let C_set : Set (↥P ⊕ S) := {y | G₀.Reachable w_max y}
  let C_fin : Finset (↥P ⊕ S) := Finset.univ.filter fun y : ↥P ⊕ S ↦ y ∈ C_set
  have hC_ne : C_fin.Nonempty :=
    ⟨w_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
  obtain ⟨r_star, hr_star_mem, hr_star_min⟩ := C_fin.exists_min_image (G.dist r₀) hC_ne
  have hr_star_C : r_star ∈ C_set := (Finset.mem_filter.mp hr_star_mem).2
  have hr_star_dist : G.dist r₀ r_star = compRootDist w_max :=
    le_antisymm (Finset.le_inf' hC_ne (G.dist r₀) fun y hy ↦ hr_star_min y hy)
      (Finset.inf'_le (G.dist r₀) hr_star_mem)
  have hδ_star : δ r_star ≠ 0 :=
    hG₀_δ hr_star_C ▸ (Finset.mem_filter.mp hw_max_mem).2
  have hC_sub_S : ∀ y ∈ C_set, ∃ s : S, y = .inr s := by
    intro y hy
    have hδy : δ y ≠ 0 := hG₀_δ hy ▸ (Finset.mem_filter.mp hw_max_mem).2
    cases y with
    | inl p => simp [δ, f₁, f₂] at hδy
    | inr s => exact ⟨s, rfl⟩
  -- Any G₀-walk inside C_set avoids every edge s(a, b) with a ∈ C_set and b ∉ C_set
  have hC_sub_bridge : ∀ a ∈ C_set, ∀ b : ↥P ⊕ S, b ∉ C_set → G.Adj a b →
      C_set ⊆ G.bridgeReachSet a b := by
    intro a ha b hb_not _ y hy
    have hreach₀ : G₀.Reachable a y := ha.symm.trans hy
    have hwalk : ∀ u z : ↥P ⊕ S, G₀.Reachable u z → u ∈ C_set →
        (G.deleteEdges {s(a, b)}).Reachable u z := by
      intro u z huz huC
      obtain ⟨wk⟩ := huz
      induction wk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ _ hx₁₂ rest ih_wk =>
        have hx₂C : x₂ ∈ C_set := huC.trans hx₁₂.reachable
        have hne_ab : s(x₁, x₂) ≠ s(a, b) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hb_not hx₂C
          · exact hb_not huC
        have hdel : (G.deleteEdges {s(a, b)}).Adj x₁ x₂ := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hG₀_le hx₁₂, hne_ab⟩
        exact hdel.reachable.trans (ih_wk hx₂C)
    exact hwalk a y hreach₀ ha
  -- Every vertex a ∈ C_set \ {r_star} has its unique parent toward r₀ inside C_set
  have hC_parent_in : ∀ a ∈ C_set, a ≠ r_star →
      ∃ u ∈ C_set, G.Adj a u ∧ G.dist r₀ u + 1 = G.dist r₀ a := by
    intro a ha har
    obtain ⟨u, hau, hdist_u, _⟩ :=
      tree_unique_parent_and_children_dist hG r₀ a (fun h ↦ by
        obtain ⟨s, hs⟩ := hC_sub_S a ha; rw [h] at hs; nomatch hs)
    refine ⟨u, ?_, hau, hdist_u⟩
    by_contra hu_not
    have hr_in_br : r_star ∈ G.bridgeReachSet a u := hC_sub_bridge a ha u hu_not hau hr_star_C
    have hbr_au := hG.isBridge_of_adj hau
    have hbr_ua := hG.isBridge_of_adj hau.symm
    have hr₀_in_u : r₀ ∈ G.bridgeReachSet u a := by
      by_contra hnot
      have hr₀_a : r₀ ∈ G.bridgeReachSet a u :=
        (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_ua r₀).mpr hnot
      have hd := hbr_au.dist_eq_add_one_add_of_adj hau hr₀_a (G.self_mem_bridgeReachSet u a)
      omega
    have hd_r := hbr_ua.dist_eq_add_one_add_of_adj hau.symm hr₀_in_u hr_in_br
    have hpos_ar : 0 < G.dist a r_star := hG.connected.pos_dist_of_ne har
    have hmin_r : G.dist r₀ r_star ≤ G.dist r₀ a :=
      hr_star_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    omega
  -- Every child b ∉ C_set of a ∈ C_set (with G.dist r₀ b = G.dist r₀ a + 1 and r₀ ∈ bridgeReachSet
  -- a b)
  -- has δ b = 0
  have hchild_stationary : ∀ a ∈ C_set, ∀ b : ↥P ⊕ S,
      b ∉ C_set → G.Adj a b → r₀ ∈ G.bridgeReachSet a b → δ b = 0 := by
    intro a ha b hb_not hab hr₀_ab
    by_contra hδb
    have hb_M : b ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hδb⟩
    have hle_max : compRootDist b ≤ compRootDist w_max := hw_max_ge b hb_M
    have hsub_br : ∀ y : ↥P ⊕ S, G₀.Reachable b y → y ∈ G.bridgeReachSet b a := by
      intro y hy
      have hwalk : ∀ u z : ↥P ⊕ S, G₀.Reachable u z → u ∉ C_set →
          (G.deleteEdges {s(b, a)}).Reachable u z := by
        intro u z huz hu_not_C
        obtain ⟨wk⟩ := huz
        induction wk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x₁ x₂ _ hx₁₂ _ ih_wk =>
          have hx₂_not : x₂ ∉ C_set := fun hx₂C ↦ hu_not_C (hx₂C.trans hx₁₂.reachable.symm)
          have hne_ba : s(x₁, x₂) ≠ s(b, a) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hx₂_not ha
            · exact hu_not_C ha
          have hdel : (G.deleteEdges {s(b, a)}).Adj x₁ x₂ := by
            rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨hG₀_le hx₁₂, hne_ba⟩
          exact hdel.reachable.trans (ih_wk hx₂_not)
      exact hwalk b y hy hb_not
    have hbr_ab := hG.isBridge_of_adj hab
    have hgt_all : ∀ y ∈ Finset.univ.filter (fun y : ↥P ⊕ S ↦ G₀.Reachable b y),
        G.dist r₀ r_star < G.dist r₀ y := by
      intro y hy
      have hy_br : y ∈ G.bridgeReachSet b a := hsub_br y (Finset.mem_filter.mp hy).2
      have hd := hbr_ab.dist_eq_add_one_add_of_adj hab hr₀_ab hy_br
      have ha_ge : G.dist r₀ r_star ≤ G.dist r₀ a :=
        hr_star_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      omega
    have hlt_inf : G.dist r₀ r_star < compRootDist b :=
      (Finset.lt_inf'_iff _).mpr hgt_all
    omega
  -- Count directed boundary edges leaving C_fin
  let Bdry : Finset ((↥P ⊕ S) × (↥P ⊕ S)) :=
    (C_fin ×ˢ C_finᶜ).filter fun e ↦ G.Adj e.1 e.2
  have hBdry_card : Bdry.card = C_fin.card + 2 := by
    have hsum_G : ∑ a ∈ C_fin, G.degree a = 3 * C_fin.card := by
      calc ∑ a ∈ C_fin, G.degree a = ∑ _ ∈ C_fin, 3 := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            obtain ⟨s, rfl⟩ := hC_sub_S a (Finset.mem_filter.mp ha).2
            exact hdeg s
        _ = 3 * C_fin.card := by simp [Nat.mul_comm]
    let IntE : Finset ((↥P ⊕ S) × (↥P ⊕ S)) :=
      (C_fin ×ˢ C_fin).filter fun e ↦ G.Adj e.1 e.2
    have hInt_card : IntE.card = 2 * (C_fin.card - 1) := by
      have htree_C := hG₀_induce_tree w_max
      have he_C := htree_C.card_edgeFinset
      have hhs_C := (G.induce C_set).sum_degrees_eq_twice_card_edges
      have hC_card_eq : Fintype.card ↥C_set = C_fin.card := by
        rw [Fintype.card_of_finset' C_fin (fun x ↦ by simp [C_fin])]
      have hsum_deg_C : ∑ x : ↥C_set, (G.induce C_set).degree x = IntE.card := by
        have hbij : IntE.card = ∑ a ∈ C_fin, (C_fin.filter (G.Adj a)).card := by
          simp only [IntE, Finset.card_filter, Finset.sum_product]
        rw [hbij]
        let eC : ↥C_set ≃ ↥C_fin :=
          Equiv.subtypeEquivRight fun x ↦ by simp [C_fin]
        rw [← Finset.sum_coe_sort C_fin, ← Fintype.sum_equiv eC]
        intro x
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ ↦ y.val)
          (fun y hy ↦ Finset.mem_filter.mpr
            ⟨by simp [C_fin, y.property], ((G.induce C_set).mem_neighborFinset _ _).mp hy⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩,
            ((G.induce C_set).mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hz).2, rfl⟩)
      dsimp only [C_set] at hC_card_eq hhs_C hsum_deg_C
      omega
    have htot_split : ∑ a ∈ C_fin, G.degree a = IntE.card + Bdry.card := by
      have h1 : IntE.card = ∑ a ∈ C_fin, (C_fin.filter (G.Adj a)).card := by
        simp only [IntE, Finset.card_filter, Finset.sum_product]
      have h2 : Bdry.card = ∑ a ∈ C_fin, (C_finᶜ.filter (G.Adj a)).card := by
        simp only [Bdry, Finset.card_filter, Finset.sum_product]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
      congr 1
      ext z
      by_cases hz : z ∈ C_fin <;> simp [hz]
    have hpos_C : 1 ≤ C_fin.card := Finset.card_pos.mpr hC_ne
    omega
  obtain ⟨u_root, hr_u_root, _, hch_r⟩ :=
    tree_unique_parent_and_children_dist hG r₀ r_star (fun h ↦ by
      obtain ⟨s, hs⟩ := hC_sub_S r_star hr_star_C; rw [h] at hs; nomatch hs)
  let ChildBdry : Finset ((↥P ⊕ S) × (↥P ⊕ S)) := Bdry.erase (r_star, u_root)
  have hChild_card : C_fin.card + 1 ≤ ChildBdry.card := by
    have := Finset.card_erase_le (s := Bdry) (a := (r_star, u_root))
    have hle : Bdry.card - 1 ≤ ChildBdry.card := Finset.pred_card_le_card_erase
    omega
  have hChild_prop : ∀ e ∈ ChildBdry,
      e.1 ∈ C_set ∧ e.2 ∉ C_set ∧ G.Adj e.1 e.2 ∧
        G.dist r₀ e.2 = G.dist r₀ e.1 + 1 ∧ r₀ ∈ G.bridgeReachSet e.1 e.2 := by
    intro ⟨a, b⟩ he
    obtain ⟨hne_ru, hb_mem⟩ := Finset.mem_erase.mp he
    obtain ⟨hab_prod, hab_adj⟩ := Finset.mem_filter.mp hb_mem
    obtain ⟨ha_fin, hb_compl⟩ := Finset.mem_product.mp hab_prod
    have haC : a ∈ C_set := (Finset.mem_filter.mp ha_fin).2
    have hb_notC : b ∉ C_set := fun h ↦
      Finset.mem_compl.mp hb_compl (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    by_cases har : a = r_star
    · subst har
      have hbu : b ≠ u_root := fun h ↦ hne_ru (h ▸ rfl)
      exact ⟨haC, hb_notC, hab_adj, hch_r b hab_adj hbu⟩
    · obtain ⟨u_a, hu_a_C, hau_a, hdist_ua⟩ := hC_parent_in a haC har
      obtain ⟨u_a', hau_a', hdist_ua', hch_a⟩ :=
        tree_unique_parent_and_children_dist hG r₀ a (fun h ↦ by
          obtain ⟨s, hs⟩ := hC_sub_S a haC; rw [h] at hs; nomatch hs)
      have hua_eq : u_a = u_a' := by
        by_contra hne_u
        have := (hch_a u_a hau_a hne_u).1
        omega
      subst hua_eq
      have hbu_a : b ≠ u_a := fun h ↦ hb_notC (h ▸ hu_a_C)
      exact ⟨haC, hb_notC, hab_adj, hch_a b hab_adj hbu_a⟩
  by_cases hC1 : C_fin.card = 1
  · -- Case |C_fin| = 1: r_star = .inr s_star has 0 collapsed edges
    have hC_eq : C_fin = {r_star} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hC1
      have hzr : r_star = z := Finset.mem_singleton.mp (hz ▸ hr_star_mem)
      exact hzr ▸ hz
    obtain ⟨s_star, hr_eq_s⟩ := hC_sub_S r_star hr_star_C
    have hnondeg_s : ∀ w : ↥P ⊕ S, G.Adj (.inr s_star) w →
        f₁ (.inr s_star) ≠ f₁ w := by
      intro w hw h0
      have hG₀_rw : G₀.Adj r_star w :=
        (hG₀_adj_iff r_star w).mpr ⟨hr_eq_s ▸ hw, hr_eq_s ▸ h0⟩
      have hw_fin : w ∈ C_fin :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hr_star_C.trans hG₀_rw.reachable⟩
      have hwr : w = r_star := Finset.mem_singleton.mp (hC_eq ▸ hw_fin)
      exact G.ne_of_adj (hr_eq_s ▸ hw) (hr_eq_s.symm.trans hwr.symm)
    have h2 : 2 ≤ ChildBdry.card := by omega
    obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨e₁, e₂, he₁₂, hS₂_eq⟩ := Finset.card_eq_two.mp hS₂_card
    have he₁_m : e₁ ∈ ChildBdry := hS₂_sub (hS₂_eq ▸ Finset.mem_insert_self e₁ {e₂})
    have he₂_m : e₂ ∈ ChildBdry :=
      hS₂_sub (hS₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    obtain ⟨ha₁C, hb₁_not, hab₁, _, hr₀_1⟩ := hChild_prop e₁ he₁_m
    obtain ⟨ha₂C, hb₂_not, hab₂, _, hr₀_2⟩ := hChild_prop e₂ he₂_m
    have ha₁_eq : e₁.1 = .inr s_star :=
      (Finset.mem_singleton.mp (hC_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁C⟩)).trans
        hr_eq_s
    have ha₂_eq : e₂.1 = .inr s_star :=
      (Finset.mem_singleton.mp (hC_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₂C⟩)).trans
        hr_eq_s
    have hb₁₂_ne : e₁.2 ≠ e₂.2 := fun h ↦
      he₁₂ (Prod.ext (ha₁_eq.trans ha₂_eq.symm) h)
    have hδ1 : δ e₁.2 = 0 := hchild_stationary e₁.1 ha₁C e₁.2 hb₁_not hab₁ hr₀_1
    have hδ2 : δ e₂.2 = 0 := hchild_stationary e₂.1 ha₂C e₂.2 hb₂_not hab₂ hr₀_2
    have h1_adj : G.Adj (.inr s_star) e₁.2 := ha₁_eq ▸ hab₁
    have h2_adj : G.Adj (.inr s_star) e₂.2 := ha₂_eq ▸ hab₂
    obtain ⟨c₁, hc₁⟩ := hpar (.inr s_star) e₁.2 h1_adj (hnondeg_s e₁.2 h1_adj)
    obtain ⟨c₂, hc₂⟩ := hpar (.inr s_star) e₂.2 h2_adj (hnondeg_s e₂.2 h2_adj)
    rw [hδ1, sub_zero] at hc₁
    rw [hδ2, sub_zero] at hc₂
    have hδ_s : δ (.inr s_star) ≠ 0 := hr_eq_s ▸ hδ_star
    exact not_two_parallel_at_uncollapsed_steiner hz₁ (hdeg s_star) hnondeg_s
      h1_adj h2_adj hb₁₂_ne hδ_s ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
  · -- Case 2 ≤ |C_fin|: at least 3 disjoint child branches, violating affine independence of P
    have hC2 : 2 ≤ C_fin.card := by
      have := Finset.card_pos.mpr hC_ne; omega
    have h3 : 3 ≤ ChildBdry.card := by omega
    obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨e₁, e₂, e₃, he₁₂, he₁₃, he₂₃, hS₃_eq⟩ := Finset.card_eq_three.mp hS₃_card
    let e_arr : Fin 3 → (↥P ⊕ S) × (↥P ⊕ S) := ![e₁, e₂, e₃]
    have he_mem : ∀ i : Fin 3, e_arr i ∈ ChildBdry := by
      intro i; fin_cases i <;> exact hS₃_sub (hS₃_eq ▸ by simp [e_arr])
    have he_inj : Function.Injective e_arr := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [e_arr] at h ⊢ <;> tauto
    let q : E := f₁ r_star
    let δ₀ : E := δ r_star
    -- Disjointness of the 3 branches B_i = G.bridgeReachSet (e_arr i).2 (e_arr i).1
    have hB_disj : ∀ i j : Fin 3, i ≠ j →
        Disjoint (G.bridgeReachSet (e_arr i).2 (e_arr i).1)
          (G.bridgeReachSet (e_arr j).2 (e_arr j).1) := by
      intro i j hij
      obtain ⟨haᵢ, hbᵢ_not, habᵢ, _, _⟩ := hChild_prop (e_arr i) (he_mem i)
      obtain ⟨haⱼ, hbⱼ_not, habⱼ, _, _⟩ := hChild_prop (e_arr j) (he_mem j)
      have hne_sym : s((e_arr i).1, (e_arr i).2) ≠ s((e_arr j).1, (e_arr j).2) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hij (he_inj (Prod.ext h1 h2))
        · exact hbⱼ_not (h1 ▸ haᵢ)
      have haᵢ_in_aj : (e_arr i).1 ∈ G.bridgeReachSet (e_arr j).1 (e_arr j).2 :=
        hC_sub_bridge (e_arr j).1 haⱼ (e_arr j).2 hbⱼ_not habⱼ haᵢ
      have hdel_ij : (G.deleteEdges {s((e_arr j).1, (e_arr j).2)}).Adj
          (e_arr i).1 (e_arr i).2 := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨habᵢ, hne_sym⟩
      have hbᵢ_in_aj : (e_arr i).2 ∈ G.bridgeReachSet (e_arr j).1 (e_arr j).2 :=
        haᵢ_in_aj.trans hdel_ij.reachable
      have haⱼ_in_ai : (e_arr j).1 ∈ G.bridgeReachSet (e_arr i).1 (e_arr i).2 :=
        hC_sub_bridge (e_arr i).1 haᵢ (e_arr i).2 hbᵢ_not habᵢ haⱼ
      refine Set.disjoint_left.mpr fun z hz_i hz_j ↦ ?_
      -- Walk in G.deleteEdges {s(b_i, a_i)} from b_i (∈ bridgeReachSet a_j b_j) to z (∈ B_j)
      -- must cross s(a_j, b_j), hence visit a_j, putting a_j ∈ B_i, contradiction!
      have hbr_j := hG.isBridge_of_adj habⱼ
      have hnot_bj : (e_arr i).2 ∉ G.bridgeReachSet (e_arr j).2 (e_arr j).1 :=
        Set.disjoint_left.mp hbr_j.disjoint_bridgeReachSet hbᵢ_in_aj
      obtain ⟨wk⟩ := hz_i
      have hvisit_aj : ∀ u w : ↥P ⊕ S,
          (G.deleteEdges {s((e_arr i).2, (e_arr i).1)}).Walk u w →
          (G.deleteEdges {s((e_arr i).2, (e_arr i).1)}).Reachable (e_arr i).2 u →
          u ∉ G.bridgeReachSet (e_arr j).2 (e_arr j).1 →
          w ∈ G.bridgeReachSet (e_arr j).2 (e_arr j).1 →
          (e_arr j).1 ∈ G.bridgeReachSet (e_arr i).2 (e_arr i).1 := by
        intro u w w_uw hreach_u hu_not hw_in
        induction w_uw with
        | nil => exact (hu_not hw_in).elim
        | @cons x₁ x₂ _ hx₁₂ rest ih_w =>
          obtain ⟨hx₁₂_G, hx₁₂_ne⟩ := SimpleGraph.deleteEdges_adj.mp hx₁₂
          by_cases hx₂_in : x₂ ∈ G.bridgeReachSet (e_arr j).2 (e_arr j).1
          · by_cases heq_j : s(x₁, x₂) = s((e_arr j).2, (e_arr j).1)
            · rcases Sym2.eq_iff.mp heq_j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hu_not (G.self_mem_bridgeReachSet _ _)).elim
              · exact hreach_u
            · have hdel_j : (G.deleteEdges {s((e_arr j).2, (e_arr j).1)}).Adj x₁ x₂ := by
                rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
                exact ⟨hx₁₂_G, heq_j⟩
              exact (hu_not (hx₂_in.trans hdel_j.symm.reachable)).elim
          · exact ih_w (hreach_u.trans hx₁₂.reachable) hx₂_in hw_in
      have haj_in_bi := hvisit_aj (e_arr i).2 z wk (SimpleGraph.Reachable.refl _) hnot_bj hz_j
      exact Set.disjoint_left.mp (hG.isBridge_of_adj habᵢ).disjoint_bridgeReachSet
        haⱼ_in_ai haj_in_bi
    -- Extract p_i ∈ conv(P_i) and c_i : ℝ with p_i - q = c_i • δ₀ for each i : Fin 3
    have hbranch_rep : ∀ i : Fin 3,
        let P_i : Finset ↥P := Finset.univ.filter fun p : ↥P ↦
          (.inl p : ↥P ⊕ S) ∈ G.bridgeReachSet (e_arr i).2 (e_arr i).1
        ∃ (p_rep : E) (c : ℝ),
          p_rep ∈ convexHull ℝ ((Subtype.val : ↥P → E) '' (P_i : Set ↥P)) ∧
          p_rep - q = c • δ₀ := by
      intro i
      dsimp only
      obtain ⟨haC, hb_not, hab, _, hr₀_ab⟩ := hChild_prop (e_arr i) (he_mem i)
      let a := (e_arr i).1
      let b := (e_arr i).2
      let B := G.bridgeReachSet b a
      let P_i : Finset ↥P := Finset.univ.filter fun p : ↥P ↦ (.inl p : ↥P ⊕ S) ∈ B
      have hfa_eq : f₁ a = q := (hG₀_f₁ haC).symm.trans (hG₀_f₁ hr_star_C)
      have hδa_eq : δ a = δ₀ := (hG₀_δ haC).symm.trans (hG₀_δ hr_star_C)
      have hfb_ne : f₁ b ≠ q := by
        intro h0
        have hG₀_ab : G₀.Adj a b := (hG₀_adj_iff a b).mpr ⟨hab, hfa_eq.trans h0.symm⟩
        exact hb_not (haC.trans hG₀_ab.reachable)
      have hδb : δ b = 0 := hchild_stationary a haC b hb_not hab hr₀_ab
      obtain ⟨t, ht⟩ := hpar a b hab (hfa_eq.symm ▸ hfb_ne.symm)
      rw [hδa_eq, hδb, sub_zero, hfa_eq] at ht
      have ht_ne : t ≠ 0 := fun h ↦ hδ_star (by change δ₀ = 0; rw [ht, h, zero_smul])
      have hfb_par : f₁ b - q = (-t⁻¹) • δ₀ := by
        rw [ht, smul_smul, neg_mul, inv_mul_cancel₀ ht_ne, neg_one_smul, neg_sub]
      -- Show P_i is nonempty by picking deepest vertex in B
      have hPi_ne : P_i.Nonempty := by
        let B_fin : Finset (↥P ⊕ S) := Finset.univ.filter (· ∈ B)
        have hB_ne : B_fin.Nonempty :=
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, G.self_mem_bridgeReachSet b a⟩⟩
        obtain ⟨y_max, hy_mem, hy_ge⟩ := B_fin.exists_max_image (G.dist r₀) hB_ne
        have hy_B : y_max ∈ B := (Finset.mem_filter.mp hy_mem).2
        cases y_max with
        | inl p => exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hy_B⟩⟩
        | inr s =>
          obtain ⟨u_p, hsu_p, _, hch_s⟩ :=
            tree_unique_parent_and_children_dist hG r₀ (.inr s) (fun h ↦ nomatch h)
          have hcard2 : ((G.neighborFinset (.inr s)).erase u_p).card = 2 := by
            have h1 : (G.neighborFinset (.inr s)).card = 3 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg s
            have h2 := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr hsu_p)
            omega
          obtain ⟨v_ch, hv_er⟩ :=
            Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset (.inr s)).erase u_p).card)
          have hsv_adj : G.Adj (.inr s) v_ch :=
            (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hv_er).2
          have hv_dist : G.dist r₀ v_ch = G.dist r₀ (.inr s) + 1 :=
            (hch_s v_ch hsv_adj (Finset.mem_erase.mp hv_er).1).1
          have hs_dist_ge : G.dist r₀ a + 1 ≤ G.dist r₀ (.inr s) := by
            have hd := (hG.isBridge_of_adj hab).dist_eq_add_one_add_of_adj hab hr₀_ab hy_B
            dsimp only [a]; omega
          have hne_ba : s((.inr s : ↥P ⊕ S), v_ch) ≠ s(b, a) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, hva⟩ | ⟨hsa, _⟩
            · rw [hva] at hv_dist; omega
            · rw [hsa] at hs_dist_ge; omega
          have hdel : (G.deleteEdges {s(b, a)}).Adj (.inr s) v_ch := by
            rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨hsv_adj, hne_ba⟩
          have hv_B : v_ch ∈ B := hy_B.trans hdel.reachable
          have hle := hy_ge v_ch (Finset.mem_filter.mpr ⟨Finset.mem_univ v_ch, hv_B⟩)
          omega
      have hmem_K := evalPlacement_mem_branch_convexHull hG hz₁ hab
      let Q_E : Finset E := P_i.image Subtype.val
      have hQE_coe : (Q_E : Set E) =
          (Subtype.val : ↥P → E) '' {p : ↥P | (.inl p : ↥P ⊕ S) ∈ B} := by
        ext x
        simp [Q_E, P_i]
      have hmem_K' : f₁ b ∈ convexHull ℝ ((insert (f₁ a) Q_E : Finset E) : Set E) := by
        rw [Finset.coe_insert, hQE_coe]
        exact hmem_K
      clear hmem_K
      rename' hmem_K' => hmem_K
      rw [hfa_eq] at hmem_K
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hmem_K
      by_cases hq_in_Q : q ∈ Q_E
      · refine ⟨f₁ b, -t⁻¹, ?_, hfb_par⟩
        rw [Finset.insert_eq_of_mem hq_in_Q, Finset.coe_image] at hmem_K
        exact hmem_K
      · rw [Finset.sum_insert hq_in_Q] at hw_sum hw_eq
        have hsum_Q_pos : 0 < ∑ x ∈ Q_E, w x := by
          by_contra! hle0
          have h0_all : ∀ x ∈ Q_E, w x = 0 := fun x hx ↦
            le_antisymm ((Finset.single_le_sum (fun y hy ↦ hw_nn y (Finset.mem_insert_of_mem hy))
              hx).trans hle0) (hw_nn x (Finset.mem_insert_of_mem hx))
          have hsum0 : ∑ x ∈ Q_E, w x = 0 := Finset.sum_eq_zero h0_all
          have hvec0 : ∑ x ∈ Q_E, w x • x = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by rw [h0_all x hx, zero_smul]
          have hwq1 : w q = 1 := by linarith
          rw [hwq1, one_smul, hvec0, add_zero] at hw_eq
          exact hfb_ne hw_eq.symm
        let S_w : ℝ := ∑ x ∈ Q_E, w x
        have hSw_ne : S_w ≠ 0 := hsum_Q_pos.ne'
        let p_rep : E := ∑ x ∈ Q_E, (w x / S_w) • x
        have hp_mem : p_rep ∈ convexHull ℝ ((Subtype.val : ↥P → E) '' (P_i : Set ↥P)) := by
          rw [← Finset.coe_image]
          refine Finset.mem_convexHull'.mpr ⟨fun x ↦ w x / S_w,
            fun x hx ↦ div_nonneg (hw_nn x (Finset.mem_insert_of_mem hx)) hsum_Q_pos.le, ?_, rfl⟩
          rw [← Finset.sum_div, div_self hSw_ne]
        have hfb_sub : f₁ b - q = S_w • (p_rep - q) := by
          have hwq : w q = 1 - S_w := by linarith
          have hp_smul : S_w • p_rep = ∑ x ∈ Q_E, w x • x := by
            dsimp only [p_rep]
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hSw_ne]
          rw [← hw_eq, hwq, ← hp_smul]
          module
        refine ⟨p_rep, (-t⁻¹) / S_w, hp_mem, ?_⟩
        apply smul_right_injective E hSw_ne
        dsimp only
        rw [← hfb_sub, hfb_par, smul_smul, mul_div_cancel₀ _ hSw_ne]
    obtain ⟨p₁, c₁, hp₁, heq₁⟩ := hbranch_rep 0
    obtain ⟨p₂, c₂, hp₂, heq₂⟩ := hbranch_rep 1
    obtain ⟨p₃, c₃, hp₃, heq₃⟩ := hbranch_rep 2
    let P_br (i : Fin 3) : Finset ↥P := Finset.univ.filter fun p : ↥P ↦
      (.inl p : ↥P ⊕ S) ∈ G.bridgeReachSet (e_arr i).2 (e_arr i).1
    have hP_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (P_br i) (P_br j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun p h1 h2 ↦
        Set.disjoint_left.mp (hB_disj i j hij)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    exact not_collinear_three_disjoint_convexHull_branches haff
      (hP_disj 0 1 (by decide)) (hP_disj 0 2 (by decide)) (hP_disj 1 2 (by decide))
      hp₁ hp₂ hp₃ heq₁ heq₂ heq₃

/-! ### 3. Private Non-Vacuity Witness -/

private theorem nonvacuity_steiner_uniqueness_fin2 :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : SteinerTree P),
      2 ≤ P.card ∧ T.IsOptimal := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hne : p₀ ≠ p₁ := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [p₀, p₁] at this
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
  have hcard : P.card = 2 := Finset.card_pair hne
  obtain ⟨T, hT⟩ := exists_isOptimal_steinerTree (Finset.insert_nonempty p₀ {p₁})
  exact ⟨P, T, by omega, hT⟩

end FixedTopologyUniqueness

end EuclideanGeometry

end PaperLib
