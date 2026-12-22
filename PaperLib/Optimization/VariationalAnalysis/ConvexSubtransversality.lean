/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.ImageSpaceDuality
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.MetricRegularity.Subtransversality
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.MinimalTime
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Convex.Cone.ErrorBound

/-!
# Convex Subtransversality, Normal Cone Calculus, and Hoffman Error Bounds

This module develops conical-hull helpers, distance-function and linear-composition subdifferential
calculus, convex coderivatives, and set subtransversality criteria in normed, Banach, and
finite-dimensional polyhedral spaces:

1. **Conic-hull helpers and distance/linear-composition subdifferential calculus**:
   `ProperCone.conicHull_empty`, `ProperCone.zero_mem_conicHull_iff`, `ProperCone.conicHull_mono`,
   `VariationalAnalysis.subdifferential_infDist_of_mem`,
   `VariationalAnalysis.dualNormalCone_eq_conicHull_subdifferential_infDist`,
   `VariationalAnalysis.subdifferential_comp_continuousLinearMap`, and
   `VariationalAnalysis.subdifferential_coe_comp_continuousLinearMap`.
2. **Convex coderivatives and subtransversality criteria**:
   `VariationalAnalysis.convexCoderivative`,
   `VariationalAnalysis.areSubtransversalAt_iff_exists_max_infDist`, the normal-cone intersection
   rule `dualNormalCone_inter_of_areSubtransversalAt`, the Banach-space interiority criterion
   `areSubtransversalAt_of_isClosed_convex_zero_mem_interior_sub`, and global Hoffman error bounds
   and subtransversality for finite-dimensional convex polyhedra in general normed spaces
   (`exists_hoffman_bound_isConvexPolyhedron`,
   `areGloballySubtransversal_of_isConvexPolyhedron_normed`,
   `areSubtransversalAt_of_isConvexPolyhedron_normed`).
3. **Non-vacuity and sharpness witnesses**: concrete intervals on $\mathbb{R}$ and a tangent
   parabola-halfspace failure of subtransversality on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ProperCone.conicHull_empty`, `ProperCone.zero_mem_conicHull_iff`, `ProperCone.conicHull_mono`.
- `VariationalAnalysis.subdifferential_infDist_of_mem`,
  `VariationalAnalysis.dualNormalCone_eq_conicHull_subdifferential_infDist`,
  `VariationalAnalysis.subdifferential_comp_continuousLinearMap`,
  `VariationalAnalysis.subdifferential_coe_comp_continuousLinearMap`.
- `VariationalAnalysis.convexCoderivative`,
  `VariationalAnalysis.areSubtransversalAt_iff_exists_max_infDist`,
  `VariationalAnalysis.dualNormalCone_inter_of_areSubtransversalAt`,
  `VariationalAnalysis.areSubtransversalAt_of_isClosed_convex_zero_mem_interior_sub`,
  `VariationalAnalysis.exists_hoffman_bound_isConvexPolyhedron`,
  `VariationalAnalysis.areGloballySubtransversal_of_isConvexPolyhedron_normed`,
  `VariationalAnalysis.areSubtransversalAt_of_isConvexPolyhedron_normed`.

## References

* Amos Uderzo, *Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion
  Constraints*, arXiv:2412.04155 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped Pointwise Topology RealInnerProductSpace

namespace ProperCone

section ConicHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The nonnegative conical hull of the empty set is empty. -/
@[simp] lemma conicHull_empty : conicHull (∅ : Set E) = ∅ := by ext v; simp

/-- Zero belongs to `ProperCone.conicHull S` if and only if `S` is nonempty. -/
lemma zero_mem_conicHull_iff {S : Set E} : (0 : E) ∈ conicHull S ↔ S.Nonempty :=
  ⟨fun ⟨_, _, s, hs, _⟩ ↦ ⟨s, hs⟩, zero_mem_conicHull⟩

/-- Monotonicity of `ProperCone.conicHull`. -/
lemma conicHull_mono {S T : Set E} (hST : S ⊆ T) : conicHull S ⊆ conicHull T :=
  fun _ hv ↦ let ⟨t, ht, s, hs, h⟩ := mem_conicHull_iff.mp hv
    mem_conicHull_iff.mpr ⟨t, ht, s, hST hs, h⟩

end ConicHull

end ProperCone

namespace VariationalAnalysis

/-! ### Distance, Normal Cone, and Linear Composition Subdifferential Calculus -/

section DistNormalComposition

variable {E X Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma strongDual_eq_zero_of_opNorm_eq_zero {ℓ : StrongDual ℝ E} (hℓ : ‖ℓ‖ = 0) :
    ℓ = 0 := by
  ext x; exact abs_eq_zero.mp (le_antisymm (by simpa [hℓ] using ℓ.le_opNorm x) (abs_nonneg _))

/-- Subdifferential of `x ↦ Metric.infDist x Ω` at `xBar ∈ Ω`:
`∂ dist(·, Ω)(xBar) = dualNormalCone Ω xBar ∩ Metric.closedBall 0 1`. -/
theorem subdifferential_infDist_of_mem {Ω : Set E} {xBar : E} (hxBar : xBar ∈ Ω) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun x ↦ (Metric.infDist x Ω : EReal)) xBar =
      dualNormalCone Ω xBar ∩ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
  ext xStar
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_inter_iff, mem_dualNormalCone_iff,
    Metric.mem_closedBall, dist_zero_right, Metric.infDist_zero_of_mem hxBar]
  change (∀ y : E, 0 + xStar (y - xBar) ≤ Metric.infDist y Ω) ↔ _
  refine ⟨fun h ↦ ⟨⟨hxBar, fun y hy ↦ ?_⟩, ?_⟩, fun ⟨hN, hnorm⟩ y ↦ ?_⟩
  · have hy' := h y; rwa [Metric.infDist_zero_of_mem hy, zero_add] at hy'
  · refine ContinuousLinearMap.opNorm_le_bound xStar zero_le_one fun v ↦ ?_
    have h1 : xStar v ≤ ‖v‖ := by
      have hv := h (xBar + v); rw [zero_add, add_sub_cancel_left] at hv
      exact hv.trans ((Metric.infDist_le_dist_of_mem hxBar).trans_eq
        (by rw [dist_eq_norm, add_sub_cancel_left]))
    have h2 : -xStar v ≤ ‖v‖ := by
      have hv := h (xBar - v); rw [zero_add, sub_sub_cancel_left, map_neg] at hv
      exact hv.trans ((Metric.infDist_le_dist_of_mem hxBar).trans_eq
        (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]))
    rw [Real.norm_eq_abs, abs_le, one_mul]; exact ⟨by linarith, h1⟩
  · rw [zero_add]
    refine (Metric.le_infDist ⟨xBar, hxBar⟩).mpr fun ω hω ↦ ?_
    have hsplit : xStar (y - xBar) = xStar (y - ω) + xStar (ω - xBar) := by
      rw [← map_add, sub_add_sub_cancel]
    have hbd : xStar (y - ω) ≤ dist y ω :=
      (le_abs_self _).trans <| (xStar.le_opNorm (y - ω)).trans <| by
        rw [← dist_eq_norm]; exact mul_le_of_le_one_left dist_nonneg hnorm
    linarith [hN.2 ω hω]

/-- Conical generation of the normal cone from the distance subdifferential at `xBar ∈ Ω`:
`dualNormalCone Ω xBar = ProperCone.conicHull (∂ dist(·, Ω)(xBar))`. -/
theorem dualNormalCone_eq_conicHull_subdifferential_infDist {Ω : Set E} {xBar : E}
    (hxBar : xBar ∈ Ω) :
    dualNormalCone Ω xBar = ProperCone.conicHull (TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun x ↦ (Metric.infDist x Ω : EReal)) xBar) := by
  rw [subdifferential_infDist_of_mem hxBar]; ext xStar; rw [ProperCone.mem_conicHull_iff]
  refine ⟨fun hxStar ↦ ?_, fun ⟨t, ht, s, ⟨hsN, _⟩, hv⟩ ↦
    mem_dualNormalCone_iff.mpr ⟨hxBar, fun y hy ↦ by
      rw [hv]; exact mul_nonpos_of_nonneg_of_nonpos ht ((mem_dualNormalCone_iff.mp hsN).2 y hy)⟩⟩
  by_cases hnorm : ‖xStar‖ = 0
  · exact ⟨1, zero_le_one, xStar, ⟨hxStar, by simp [Metric.mem_closedBall, dist_zero_right, hnorm]⟩,
      (one_smul ℝ xStar).symm⟩
  · have hpos : 0 < ‖xStar‖ := lt_of_le_of_ne (norm_nonneg xStar) (Ne.symm hnorm)
    refine ⟨‖xStar‖, hpos.le, ‖xStar‖⁻¹ • xStar, ⟨mem_dualNormalCone_iff.mpr ⟨hxBar, fun y hy ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le)
        ((mem_dualNormalCone_iff.mp hxStar).2 y hy)⟩, ?_⟩,
      by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Moreau–Rockafellar continuous linear composition rule for convex extended-real functionals:
`∂(ψ ∘ Λ)(xBar) = adjointCLM Λ '' ∂ψ(Λ xBar)` when `ψ` is bounded above near `Λ xBar`. -/
theorem subdifferential_comp_continuousLinearMap (Λ : X →L[ℝ] Y) {ψ : Y → EReal}
    (hψ_conv : Convex ℝ {q : Y × ℝ | ψ q.1 ≤ (q.2 : EReal)}) (hψ_bot : ∀ y, ψ y ≠ ⊥)
    {xBar : X} (hψ_top : ψ (Λ xBar) ≠ ⊤)
    (hψ_bdd : ∃ M : ℝ, ∀ᶠ y in 𝓝 (Λ xBar), ψ y ≤ (M : EReal)) :
    TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ ψ (Λ x)) xBar =
      adjointCLM Λ '' TauCeti.subdifferential (topDualPairing ℝ Y).flip ψ (Λ xBar) := by
  have hzero_conv : Convex ℝ {p : X × ℝ | (0 : X → EReal) p.1 ≤ (p.2 : EReal)} := by
    have hEq : {p : X × ℝ | (0 : X → EReal) p.1 ≤ (p.2 : EReal)} = Set.univ ×ˢ Set.Ici 0 := by
      ext ⟨x, r⟩; simp
    rw [hEq]; exact convex_univ.prod (convex_Ici 0)
  have hadd := TauCeti.subdifferential_add_comp_eq Λ hzero_conv hψ_conv (fun _ ↦ by simp) hψ_bot
    ⟨xBar, by simp, hψ_top, hψ_bdd⟩ xBar
  have hfun : (fun z ↦ (0 : X → EReal) z + ψ (Λ z)) = fun x ↦ ψ (Λ x) := by ext z; simp
  have hzero_sub :
      TauCeti.subdifferential (topDualPairing ℝ X).flip (0 : X → EReal) xBar = {0} := by
    ext u
    rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff, ContinuousLinearMap.ext_iff]
    refine ⟨fun ⟨_, _, hle⟩ v ↦ le_antisymm ?_ ?_, fun hu ↦ ⟨EReal.zero_ne_bot, EReal.zero_ne_top,
      fun y ↦ by simp [hu]⟩⟩
    · simpa [add_sub_cancel_left] using hle (xBar + v)
    · simpa [sub_sub_cancel_left] using hle (xBar - v)
  have hrhs : TauCeti.subdifferential (topDualPairing ℝ X).flip (0 : X → EReal) xBar +
      (fun η : StrongDual ℝ Y ↦ η.comp Λ) ''
        TauCeti.subdifferential (topDualPairing ℝ Y).flip ψ (Λ xBar) =
      adjointCLM Λ '' TauCeti.subdifferential (topDualPairing ℝ Y).flip ψ (Λ xBar) := by
    rw [hzero_sub, Set.singleton_add]
    ext ξ; simp [adjointCLM_apply]
  rwa [hfun, hrhs] at hadd

/-- Real-valued specialization of `subdifferential_comp_continuousLinearMap` at a continuity
point `Λ xBar`. -/
theorem subdifferential_coe_comp_continuousLinearMap (Λ : X →L[ℝ] Y) {ψ : Y → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) {xBar : X} (hψ_cont : ContinuousAt ψ (Λ xBar)) :
    TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (ψ (Λ x) : EReal)) xBar =
      adjointCLM Λ ''
        TauCeti.subdifferential (topDualPairing ℝ Y).flip (fun y ↦ (ψ y : EReal)) (Λ xBar) := by
  have h_epi : Convex ℝ {q : Y × ℝ | (ψ q.1 : EReal) ≤ (q.2 : EReal)} := by
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using
      convexOn_iff_convex_epigraph.mp hψ_conv
  have h_bdd : ∃ M : ℝ, ∀ᶠ y in 𝓝 (Λ xBar), (ψ y : EReal) ≤ (M : EReal) :=
    ⟨ψ (Λ xBar) + 1, (hψ_cont.eventually (gt_mem_nhds (lt_add_one (ψ (Λ xBar))))).mono
      fun _ hy ↦ EReal.coe_le_coe_iff.mpr hy.le⟩
  exact subdifferential_comp_continuousLinearMap Λ h_epi (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) h_bdd

end DistNormalComposition

/-! ### Convex Coderivatives and Subtransversality Criteria -/

section Subtransversality

section Coderivative

variable {P X : Type*} [SeminormedAddCommGroup P] [NormedSpace ℝ P]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Convex coderivative $D^* G(\bar p, \bar x)(x^*) := \{q^* \in P^* \mid
(q^*, -x^*) \in N_{\mathrm{Gr}\, G}(\bar p, \bar x)\}$ of `G : P → Set X` at `(pBar, xBar)`. -/
def convexCoderivative (G : P → Set X) (pBar : P) (xBar : X)
    (xStar : StrongDual ℝ X) : Set (StrongDual ℝ P) :=
  {qStar | qStar.coprod (-xStar) ∈ dualNormalCone (SetValuedMap.graph G) (pBar, xBar)}

/-- Definitional unfolding of `VariationalAnalysis.convexCoderivative`. -/
lemma convexCoderivative_def (G : P → Set X) (pBar : P) (xBar : X) (xStar : StrongDual ℝ X) :
    convexCoderivative G pBar xBar xStar =
      {qStar | qStar.coprod (-xStar) ∈ dualNormalCone (SetValuedMap.graph G) (pBar, xBar)} := by
  rfl

/-- Membership characterization for `VariationalAnalysis.convexCoderivative`. -/
@[simp, grind =] lemma mem_convexCoderivative_iff {G : P → Set X} {pBar : P} {xBar : X}
    {xStar : StrongDual ℝ X} {qStar : StrongDual ℝ P} :
    qStar ∈ convexCoderivative G pBar xBar xStar ↔
      qStar.coprod (-xStar) ∈ dualNormalCone (SetValuedMap.graph G) (pBar, xBar) := by
  rfl

end Coderivative

/-- Equivalence between `AreSubtransversalAt A B xBar` (sum-of-distances formulation) and the
maximum-of-distances formulation `dist(x, A ∩ B) ≤ κ max{dist(x, A), dist(x, B)}` on a closed ball
around `xBar`. -/
theorem areSubtransversalAt_iff_exists_max_infDist {E : Type*} [PseudoMetricSpace E]
    (A B : Set E) (xBar : E) :
    AreSubtransversalAt A B xBar ↔
      ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar r,
          Metric.infDist x (A ∩ B) ≤ κ * max (Metric.infDist x A) (Metric.infDist x B) := by
  rw [areSubtransversalAt_iff]
  refine ⟨fun ⟨κ, hκ, δ, hδ, hbd⟩ ↦ ⟨2 * κ, by positivity, δ, hδ, fun x hx ↦ ?_⟩,
    fun ⟨κ, hκ, r, hr, hbd⟩ ↦ ⟨κ, hκ, r, hr, fun x hx ↦ ?_⟩⟩
  · refine (hbd x hx).trans ?_
    have hsum : Metric.infDist x A + Metric.infDist x B ≤
        2 * max (Metric.infDist x A) (Metric.infDist x B) := by
      linarith [le_max_left (Metric.infDist x A) (Metric.infDist x B),
        le_max_right (Metric.infDist x A) (Metric.infDist x B)]
    exact (mul_le_mul_of_nonneg_left hsum hκ.le).trans_eq (by ring)
  · refine (hbd x hx).trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
    exact max_le (le_add_of_nonneg_right Metric.infDist_nonneg)
      (le_add_of_nonneg_left Metric.infDist_nonneg)

private lemma convexOn_infDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hSne : S.Nonempty) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x S) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨s₁, hs₁, hs₁d⟩ := (Metric.infDist_lt_iff hSne).mp
    (by linarith : Metric.infDist x₁ S < Metric.infDist x₁ S + ε / 2)
  obtain ⟨s₂, hs₂, hs₂d⟩ := (Metric.infDist_lt_iff hSne).mp
    (by linarith : Metric.infDist x₂ S < Metric.infDist x₂ S + ε / 2)
  have hdist : Metric.infDist (a • x₁ + b • x₂) S ≤ a * dist x₁ s₁ + b * dist x₂ s₂ := by
    refine (Metric.infDist_le_dist_of_mem (hS hs₁ hs₂ ha hb hab)).trans ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (a • x₁ + b • x₂) - (a • s₁ + b • s₂) = a • (x₁ - s₁) + b • (x₂ - s₂) by
        simp only [smul_sub]; abel]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hεeq : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hs₁d.le ha, mul_le_mul_of_nonneg_left hs₂d.le hb]

private lemma apply_sub_le_opNorm_mul_infDist {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {xBar : E} {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ dualNormalCone S xBar) (x : E) :
    ζ (x - xBar) ≤ ‖ζ‖ * Metric.infDist x S := by
  by_cases h0 : ‖ζ‖ = 0
  · simp [strongDual_eq_zero_of_opNorm_eq_zero h0]
  · have hpos : 0 < ‖ζ‖ := lt_of_le_of_ne (norm_nonneg ζ) (Ne.symm h0)
    suffices hdiv : ζ (x - xBar) / ‖ζ‖ ≤ Metric.infDist x S by
      rwa [div_le_iff₀ hpos, mul_comm] at hdiv
    rw [Metric.le_infDist ⟨xBar, (mem_dualNormalCone_iff.mp hζ).1⟩]
    intro w hw
    rw [div_le_iff₀ hpos, dist_eq_norm, mul_comm]
    have hsplit : ζ (x - xBar) = ζ (x - w) + ζ (w - xBar) := by rw [← map_add, sub_add_sub_cancel]
    linarith [(le_abs_self _).trans (ζ.le_opNorm (x - w)),
      (mem_dualNormalCone_iff.mp hζ).2 w hw]

/-- Normal-cone intersection rule under subtransversality: for convex `A, B : Set E`
subtransversal at `xBar ∈ A ∩ B`,
`dualNormalCone (A ∩ B) xBar = dualNormalCone A xBar + dualNormalCone B xBar`. -/
theorem dualNormalCone_inter_of_areSubtransversalAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) {xBar : E}
    (hxBar : xBar ∈ A ∩ B) (hSub : AreSubtransversalAt A B xBar) :
    dualNormalCone (A ∩ B) xBar = dualNormalCone A xBar + dualNormalCone B xBar := by
  refine Subset.antisymm (fun ζ hζ ↦ ?_) ?_
  · obtain ⟨κ, hκ, r, hr, hbd⟩ := (areSubtransversalAt_iff_exists_max_infDist A B xBar).mp hSub
    let M : ℝ := ‖ζ‖ * κ
    have hM : 0 ≤ M := mul_nonneg (norm_nonneg ζ) hκ.le
    let g : E × E → ℝ := fun q ↦ M * max (Metric.infDist q.1 A) (Metric.infDist q.2 B)
    have hg_conv : ConvexOn ℝ Set.univ g := by
      have hconvA := convexOn_infDist hA ⟨xBar, hxBar.1⟩
      have hconvB := convexOn_infDist hB ⟨xBar, hxBar.2⟩
      refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
      have hmax := max_le
        ((hconvA.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab).trans (add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
        ((hconvB.2 (mem_univ p₁.2) (mem_univ p₂.2) ha hb hab).trans (add_le_add
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))
      simp only [g, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left hmax hM).trans_eq (by ring)
    have hg_cont : Continuous g := continuous_const.mul
      ((Metric.continuous_infDist_pt (s := A)).comp continuous_fst |>.max
        ((Metric.continuous_infDist_pt (s := B)).comp continuous_snd))
    let Δ : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
    have hglobal : ∀ y : E, g (Δ xBar) + ζ (y - xBar) ≤ g (Δ y) := fun y ↦ by
      have hgxBar : g (Δ xBar) = 0 := by
        simp [g, Δ, Metric.infDist_zero_of_mem hxBar.1, Metric.infDist_zero_of_mem hxBar.2]
      rw [hgxBar, zero_add]
      let t : ℝ := min 1 (r / (‖y - xBar‖ + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr (by positivity))
      let x : E := xBar + t • (y - xBar)
      have hx_ball : x ∈ Metric.closedBall xBar r := by
        rw [Metric.mem_closedBall, dist_eq_norm, show x - xBar = t • (y - xBar) by simp [x],
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 (r / (‖y - xBar‖ + 1)))
          (norm_nonneg (y - xBar))
        exact hmul.trans (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith)
      have hlocal : ζ (x - xBar) ≤ g (Δ x) :=
        (apply_sub_le_opNorm_mul_infDist hζ x).trans
          ((mul_le_mul_of_nonneg_left (hbd x hx_ball) (norm_nonneg ζ)).trans_eq (by
            simp [g, Δ, M, mul_assoc]))
      have hcomb : Δ x = (1 - t) • Δ xBar + t • Δ y := by
        ext <;> simp [x, Δ, smul_sub, sub_smul, one_smul] <;> abel
      have hconv := hg_conv.2 (mem_univ (Δ xBar)) (mem_univ (Δ y))
        (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
      rw [← hcomb, hgxBar, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
      have hscale : t * ζ (y - xBar) = ζ (x - xBar) := by
        rw [show x - xBar = t • (y - xBar) by simp [x], map_smul, smul_eq_mul]
      exact le_of_mul_le_mul_left (hscale ▸ hlocal.trans hconv) ht_pos
    have hsub_comp : ζ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun x ↦ (g (Δ x) : EReal)) xBar := by
      rw [TauCeti.mem_subdifferential_coe_iff]; exact hglobal
    rw [subdifferential_coe_comp_continuousLinearMap Δ hg_conv hg_cont.continuousAt] at hsub_comp
    obtain ⟨ξ, hξ, rfl⟩ := hsub_comp
    rw [TauCeti.mem_subdifferential_coe_iff] at hξ
    have hgxBar : g (xBar, xBar) = 0 := by
      simp [g, Metric.infDist_zero_of_mem hxBar.1, Metric.infDist_zero_of_mem hxBar.2]
    refine ⟨ξ.comp (.inl ℝ E E), mem_dualNormalCone_iff.mpr ⟨hxBar.1, fun u hu ↦ ?_⟩,
      ξ.comp (.inr ℝ E E), mem_dualNormalCone_iff.mpr ⟨hxBar.2, fun v hv ↦ ?_⟩, ?_⟩
    · have htest := hξ (u, xBar)
      change g (xBar, xBar) + ((topDualPairing ℝ (E × E)).flip ((u, xBar) - (xBar, xBar))) ξ ≤
        g (u, xBar) at htest
      have hgu : g (u, xBar) = 0 := by
        simp [g, Metric.infDist_zero_of_mem hu, Metric.infDist_zero_of_mem hxBar.2]
      rw [hgxBar, hgu, zero_add] at htest
      simpa [show (u, xBar) - (xBar, xBar) = ContinuousLinearMap.inl ℝ E E (u - xBar) from
        by ext <;> simp] using htest
    · have htest := hξ (xBar, v)
      change g (xBar, xBar) + ((topDualPairing ℝ (E × E)).flip ((xBar, v) - (xBar, xBar))) ξ ≤
        g (xBar, v) at htest
      have hgv : g (xBar, v) = 0 := by
        simp [g, Metric.infDist_zero_of_mem hxBar.1, Metric.infDist_zero_of_mem hv]
      rw [hgxBar, hgv, zero_add] at htest
      simpa [show (xBar, v) - (xBar, xBar) = ContinuousLinearMap.inr ℝ E E (v - xBar) from
        by ext <;> simp] using htest
    · ext w; change ξ (w, 0) + ξ (0, w) = ξ (w, w); rw [← map_add]; congr 1; ext <;> simp
  · rintro _ ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    obtain ⟨hx₁, hbd₁⟩ := mem_dualNormalCone_iff.mp hξ₁
    obtain ⟨hx₂, hbd₂⟩ := mem_dualNormalCone_iff.mp hξ₂
    exact mem_dualNormalCone_iff.mpr ⟨⟨hx₁, hx₂⟩, fun y hy ↦ by
      change ξ₁ (y - xBar) + ξ₂ (y - xBar) ≤ 0; linarith [hbd₁ y hy.1, hbd₂ y hy.2]⟩

private lemma sum_geom_half_add_pow (N : ℕ) :
    (2 : ℝ)⁻¹ ^ N + ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma geom_series_mem_of_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {S : Set E} (hcl : IsClosed S) (hc : Convex ℝ S)
    {xBar : E} (hxBar : xBar ∈ S) {aSeq : ℕ → E} (ha : ∀ k, aSeq k ∈ S)
    (hbd : ∀ k, aSeq k ∈ Metric.closedBall xBar 1) :
    Summable (fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) • (aSeq k - xBar)) ∧
      xBar + ∑' k, ((2 : ℝ)⁻¹ ^ (k + 1)) • (aSeq k - xBar) ∈ S := by
  let uSeq : ℕ → E := fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) • (aSeq k - xBar)
  have hu_summ : Summable uSeq := by
    refine Summable.of_norm_bounded (g := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1))
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
        Nat.succ_injective) fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (mem_closedBall_iff_norm.mp (hbd k))
  refine ⟨hu_summ, hcl.mem_of_tendsto (tendsto_const_nhds.add hu_summ.hasSum.tendsto_sum_nat)
    (Eventually.of_forall fun N ↦ ?_)⟩
  have hsum_coeff : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ N := by
    linarith [sum_geom_half_add_pow N]
  have hEq_part : xBar + ∑ k ∈ Finset.range N, uSeq k =
      ((2 : ℝ)⁻¹ ^ N) • xBar + ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ (k + 1)) • aSeq k := by
    simp only [uSeq, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_coeff, sub_smul,
      one_smul]; abel
  rw [hEq_part]
  let w : Option (Fin N) → ℝ := fun o ↦ match o with
    | none => (2 : ℝ)⁻¹ ^ N | some k => (2 : ℝ)⁻¹ ^ (k.val + 1)
  let p : Option (Fin N) → E := fun o ↦ match o with
    | none => xBar | some k => aSeq k.val
  have hmem := hc.sum_mem (t := (Finset.univ : Finset (Option (Fin N)))) (w := w) (z := p)
    (fun i _ ↦ match i with | none => by positivity | some _ => by positivity)
    (by dsimp [w]; rw [Fintype.sum_option, Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1))]
        exact sum_geom_half_add_pow N)
    (fun i _ ↦ match i with | none => hxBar | some k => ha k.val)
  simp only [w, p, Fintype.sum_option] at hmem
  rwa [Fin.sum_univ_eq_sum_range (fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) • aSeq k) N] at hmem

private lemma closedBall_zero_subset_diff_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A B : Set E} (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) {xBar : E} (hxBar : xBar ∈ A ∩ B)
    (h0 : (0 : E) ∈ interior (A - B)) :
    ∃ δ > (0 : ℝ), Metric.closedBall (0 : E) δ ⊆
      (A ∩ Metric.closedBall xBar 1) - (B ∩ Metric.closedBall xBar 1) := by
  classical
  let A₁ : Set E := A ∩ Metric.closedBall xBar 1
  let B₁ : Set E := B ∩ Metric.closedBall xBar 1
  have hAB_sub : A - B ⊆ ⋃ n : ℕ, ((n + 1 : ℝ) • (A₁ - B₁)) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖a - xBar‖ ‖b - xBar‖)
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    let t : ℝ := (n + 1 : ℝ)⁻¹
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    let a' : E := (1 - t) • xBar + t • a
    let b' : E := (1 - t) • xBar + t • b
    have hball : ∀ u : E, ‖u - xBar‖ ≤ n → (1 - t) • xBar + t • u ∈ Metric.closedBall xBar 1 :=
      fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show (1 - t) • xBar + t • u - xBar = t • (u - xBar) by
            rw [sub_smul, one_smul, smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_le_iff₀ hn1, mul_one]
        exact hu.trans (by linarith)
    refine Set.mem_iUnion.mpr ⟨n, a' - b', Set.sub_mem_sub
      ⟨hAc hxBar.1 ha (sub_nonneg.mpr ht1) (inv_nonneg.mpr hn1.le) (sub_add_cancel 1 t),
        hball a ((le_max_left _ _).trans hn)⟩
      ⟨hBc hxBar.2 hb (sub_nonneg.mpr ht1) (inv_nonneg.mpr hn1.le) (sub_add_cancel 1 t),
        hball b ((le_max_right _ _).trans hn)⟩, ?_⟩
    change (n + 1 : ℝ) • (a' - b') = a - b
    have hdiff : a' - b' = t • (a - b) := by simp [a', b', smul_sub]
    rw [hdiff, smul_smul, mul_inv_cancel₀ hn1.ne', one_smul]
  obtain ⟨ρ₀, hρ₀, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let S : Set E := Metric.ball (0 : E) ρ₀
  have hS_open : IsOpen S := Metric.isOpen_ball
  have : BaireSpace S := hS_open.baireSpace
  let f : ℕ → Set S := fun n ↦ Subtype.val ⁻¹' closure ((n + 1 : ℝ) • (A₁ - B₁))
  have hf_cl : ∀ n, IsClosed (f n) := fun _ ↦ isClosed_closure.preimage continuous_subtypeVal
  have hf_univ : (⋃ n, f n) = Set.univ := eq_univ_iff_forall.mpr fun ⟨y, hyS⟩ ↦
    let ⟨n, hn⟩ := Set.mem_iUnion.mp (hAB_sub (hball_sub hyS))
    Set.mem_iUnion.mpr ⟨n, subset_closure hn⟩
  have hnot_nd : ∃ n, ¬ IsNowhereDense (f n) := by
    by_contra h; push Not at h
    have hemp := interior_iUnion_of_isClosed hf_cl h
    rw [hf_univ, interior_univ] at hemp
    have : Nonempty S := ⟨⟨0, Metric.mem_ball_self hρ₀⟩⟩
    exact absurd hemp (Set.univ_nonempty (α := S)).ne_empty
  obtain ⟨n, hn_nd⟩ := hnot_nd
  have hn_int : (interior (f n)).Nonempty := by
    rw [IsNowhereDense, (hf_cl n).closure_eq] at hn_nd
    exact Set.ne_empty_iff_nonempty.mp hn_nd
  let U : Set E := Subtype.val '' interior (f n)
  have hU_sub : U ⊆ S ∩ closure ((n + 1 : ℝ) • (A₁ - B₁)) := by
    rintro _ ⟨⟨y, hyS⟩, hy_int, rfl⟩
    exact ⟨hyS, (interior_subset hy_int : (⟨y, hyS⟩ : S) ∈ f n)⟩
  obtain ⟨w₀, hw₀U⟩ := hn_int.image Subtype.val
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    ((hS_open.isOpenMap_subtypeVal _ isOpen_interior).mem_nhds hw₀U)
  have hneg_w₀ : -w₀ ∈ A - B := hball_sub (by simpa [S, mem_ball_zero_iff] using (hU_sub hw₀U).1)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  let z₀ : E := (n + 1 : ℝ)⁻¹ • w₀
  let η₀ : ℝ := (n + 1 : ℝ)⁻¹ * r₀
  have hη₀ : 0 < η₀ := mul_pos (inv_pos.mpr hn1) hr₀
  let hsmulHom : E ≃ₜ E :=
    { toFun := fun v ↦ (n + 1 : ℝ) • v
      invFun := fun v ↦ (n + 1 : ℝ)⁻¹ • v
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hn1.ne', one_smul]
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hn1.ne', one_smul]
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hz₀_ball : Metric.ball z₀ η₀ ⊆ closure (A₁ - B₁) := fun z hz ↦ by
    have hscaled : (n + 1 : ℝ) • z ∈ Metric.ball w₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, show (n + 1 : ℝ) • z - w₀ = (n + 1 : ℝ) • (z - z₀) by
        simp [z₀, smul_sub, smul_smul, mul_inv_cancel₀ hn1.ne'], norm_smul,
        Real.norm_of_nonneg hn1.le]
      calc (n + 1 : ℝ) * ‖z - z₀‖ < (n + 1 : ℝ) * η₀ :=
            mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_eq_norm] using hz) hn1
        _ = r₀ := by dsimp [η₀]; field_simp
    have hsmul_eq : ∀ T : Set E, hsmulHom '' T = (n + 1 : ℝ) • T := by
      intro T; ext y; simp [hsmulHom, Set.mem_smul_set]
    have hmem_cl : (n + 1 : ℝ) • z ∈ (n + 1 : ℝ) • closure (A₁ - B₁) := by
      rw [← hsmul_eq (closure (A₁ - B₁)), hsmulHom.image_closure (A₁ - B₁), hsmul_eq]
      exact (hU_sub (hr₀_sub hscaled)).2
    obtain ⟨u, hu, hu_eq⟩ := Set.mem_smul_set.mp hmem_cl
    exact (smul_right_injective E hn1.ne' hu_eq.symm) ▸ hu
  have hneg_z₀ : -z₀ ∈ A - B := by
    have hcomb := (hAc.sub hBc) ⟨xBar, hxBar.1, xBar, hxBar.2, sub_self xBar⟩ hneg_w₀
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))) (inv_nonneg.mpr hn1.le)
      (sub_add_cancel 1 (n + 1 : ℝ)⁻¹)
    simpa [z₀, smul_neg] using hcomb
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hAB_sub hneg_z₀)
  let m : ℝ := k + 1
  have hm : 0 < m := by positivity
  have hm_mem : (-(m⁻¹) • z₀) ∈ closure (A₁ - B₁) := by
    obtain ⟨u, hu, hu_eq⟩ := Set.mem_smul_set.mp hk
    have hu' : u = -(m⁻¹) • z₀ := by
      calc u = (m⁻¹ * m) • u := by rw [inv_mul_cancel₀ hm.ne', one_smul]
        _ = m⁻¹ • (-z₀) := by rw [← smul_smul]; congr 1
        _ = -(m⁻¹) • z₀ := by rw [smul_neg, neg_smul]
    exact subset_closure (hu' ▸ hu)
  let ε : ℝ := η₀ / (m + 1)
  have hcl_ball : Metric.ball (0 : E) ε ⊆ closure (A₁ - B₁) := fun y hy ↦ by
    have hz_mem : z₀ + (m + 1) • y ∈ Metric.ball z₀ η₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) (by positivity)).trans_eq
        (mul_div_cancel₀ η₀ (by positivity))
    have hcomb := ((hAc.inter (convex_closedBall xBar 1)).sub
      (hBc.inter (convex_closedBall xBar 1))).closure hm_mem (hz₀_ball hz_mem)
      (a := m / (m + 1)) (b := 1 / (m + 1)) (by positivity) (by positivity)
      (by rw [← add_div, div_self (by positivity)])
    have hEq : (m / (m + 1)) • (-(m⁻¹) • z₀) + (1 / (m + 1)) • (z₀ + (m + 1) • y) = y := calc
      (m / (m + 1)) • (-(m⁻¹) • z₀) + (1 / (m + 1)) • (z₀ + (m + 1) • y)
        = (-(m / (m + 1) * m⁻¹) + 1 / (m + 1)) • z₀ + ((1 / (m + 1)) * (m + 1)) • y := by module
      _ = (0 : ℝ) • z₀ + (1 : ℝ) • y := by
          congr 2; · field_simp; ring
          · field_simp
      _ = y := by rw [zero_smul, zero_add, one_smul]
    rwa [hEq] at hcomb
  let δ : ℝ := ε / 4
  have hε : 0 < ε := div_pos hη₀ (by positivity)
  have hδ : 0 < δ := by positivity
  have h2δ : Metric.closedBall (0 : E) (2 * δ) ⊆ closure (A₁ - B₁) := fun w hw ↦
    hcl_ball (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by
      dsimp [δ]; linarith)))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hstep : ∀ w : E, w ∈ Metric.closedBall (0 : E) (2 * δ) →
      ∃ a ∈ A₁, ∃ b ∈ B₁, ‖w - (a - b)‖ ≤ δ := fun w hw ↦ by
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (h2δ hw) δ hδ
    rw [dist_eq_norm] at hd
    exact ⟨a, ha, b, hb, hd.le⟩
  let stepFn : E → E × E := fun w ↦
    if hw : w ∈ Metric.closedBall (0 : E) (2 * δ) then
      let h := hstep w hw; (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
    else (xBar, xBar)
  let rSeq : ℕ → E := Nat.rec ((2 : ℝ) • y) fun _ w ↦ (2 : ℝ) • (w - ((stepFn w).1 - (stepFn w).2))
  let aSeq : ℕ → E := fun k ↦ (stepFn (rSeq k)).1
  let bSeq : ℕ → E := fun k ↦ (stepFn (rSeq k)).2
  have hstep_spec : ∀ w ∈ Metric.closedBall (0 : E) (2 * δ),
      (stepFn w).1 ∈ A₁ ∧ (stepFn w).2 ∈ B₁ ∧ ‖w - ((stepFn w).1 - (stepFn w).2)‖ ≤ δ := by
    intro w hw; dsimp only [stepFn]; split_ifs
    have h1 := Classical.choose_spec (hstep w hw); have h2 := Classical.choose_spec h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  have hrSeq_bound : ∀ k : ℕ, rSeq k ∈ Metric.closedBall (0 : E) (2 * δ) := by
    intro k; induction k with
    | zero =>
      rw [mem_closedBall_zero_iff] at hy ⊢; change ‖(2 : ℝ) • y‖ ≤ 2 * δ
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left hy zero_le_two
    | succ k ih =>
      rw [mem_closedBall_zero_iff]; change ‖(2 : ℝ) • (rSeq k - (aSeq k - bSeq k))‖ ≤ 2 * δ
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hstep_spec (rSeq k) ih).2.2 zero_le_two
  have hab_mem : ∀ k : ℕ, aSeq k ∈ A₁ ∧ bSeq k ∈ B₁ :=
    fun k ↦ ⟨(hstep_spec (rSeq k) (hrSeq_bound k)).1, (hstep_spec (rSeq k) (hrSeq_bound k)).2.1⟩
  have hsum_rem : ∀ N : ℕ,
      (2 : ℝ) • y - ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ k) • (aSeq k - bSeq k) =
        ((2 : ℝ)⁻¹ ^ N) • rSeq N := by
    intro N; induction N with
    | zero => simp [rSeq]
    | succ N ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
      change ((2 : ℝ)⁻¹ ^ N) • rSeq N - ((2 : ℝ)⁻¹ ^ N) • (aSeq N - bSeq N) =
        ((2 : ℝ)⁻¹ ^ (N + 1)) • ((2 : ℝ) • (rSeq N - (aSeq N - bSeq N)))
      rw [← smul_sub, pow_succ, smul_smul]; congr 1; ring
  obtain ⟨hu_summ, haLim⟩ := geom_series_mem_of_closed_convex (hAcl.inter isClosed_closedBall)
    (hAc.inter (convex_closedBall xBar 1)) ⟨hxBar.1, Metric.mem_closedBall_self zero_le_one⟩
    (fun k ↦ (hab_mem k).1) (fun k ↦ (hab_mem k).1.2)
  obtain ⟨hv_summ, hbLim⟩ := geom_series_mem_of_closed_convex (hBcl.inter isClosed_closedBall)
    (hBc.inter (convex_closedBall xBar 1)) ⟨hxBar.2, Metric.mem_closedBall_self zero_le_one⟩
    (fun k ↦ (hab_mem k).2) (fun k ↦ (hab_mem k).2.2)
  refine ⟨_, haLim, _, hbLim, ?_⟩
  let uSeq : ℕ → E := fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) • (aSeq k - xBar)
  let vSeq : ℕ → E := fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) • (bSeq k - xBar)
  have htend_diff : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (uSeq k - vSeq k))
      atTop (𝓝 ((xBar + ∑' k, uSeq k) - (xBar + ∑' k, vSeq k))) := by
    rw [add_sub_add_left_eq_sub, ← hu_summ.tsum_sub hv_summ]
    exact (hu_summ.sub hv_summ).hasSum.tendsto_sum_nat
  have htend_y : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (uSeq k - vSeq k)) atTop (𝓝 y) := by
    have hrem_eq : ∀ N : ℕ, y - ∑ k ∈ Finset.range N, (uSeq k - vSeq k) =
        ((2 : ℝ)⁻¹ ^ (N + 1)) • rSeq N := fun N ↦ by
      have h1 : ∑ k ∈ Finset.range N, (uSeq k - vSeq k) =
          (2 : ℝ)⁻¹ • ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ k) • (aSeq k - bSeq k) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [uSeq, vSeq]; rw [pow_succ', ← smul_sub, sub_sub_sub_cancel_right, smul_smul]
      rw [h1, show y = (2 : ℝ)⁻¹ • ((2 : ℝ) • y) by rw [smul_smul]; norm_num, ← smul_sub,
        hsum_rem N, smul_smul, pow_succ']
    have hzero : Tendsto (fun N ↦ y - ∑ k ∈ Finset.range N, (uSeq k - vSeq k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
          (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const (2 * δ))
      rw [hrem_eq N, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (N + 1))]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hrSeq_bound N))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (N + 1))).trans_eq (by rw [inv_pow])
    have hsub := (tendsto_const_nhds (x := y)).sub hzero
    simpa only [sub_sub_cancel, sub_zero] using hsub
  exact tendsto_nhds_unique htend_diff htend_y

/-- **Banach-space interiority criterion for subtransversality**: if `A, B : Set E` are closed
and convex in a real Banach space `E`, `xBar ∈ A ∩ B`, and `(0 : E) ∈ interior (A - B)`, then
`AreSubtransversalAt A B xBar`. -/
theorem areSubtransversalAt_of_isClosed_convex_zero_mem_interior_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {A B : Set E}
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    {xBar : E} (hxBar : xBar ∈ A ∩ B) (h0 : (0 : E) ∈ interior (A - B)) :
    AreSubtransversalAt A B xBar := by
  have h0' : (0 : E) ∈ interior (B - A) := by
    have hEq : B - A = Neg.neg ⁻¹' (A - B) := by ext z; simp [sub_eq_add_neg]
    rw [hEq]
    exact mem_interior_iff_mem_nhds.mpr (continuous_neg.continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp h0 : A - B ∈ 𝓝 (-0 : E)))
  obtain ⟨δ, hδ, hsub⟩ :=
    closedBall_zero_subset_diff_of_zero_mem_interior hBcl hBc hAcl hAc ⟨hxBar.2, hxBar.1⟩ h0'
  refine (areSubtransversalAt_iff_exists_max_infDist A B xBar).mpr
    ⟨1 + 4 / δ, by positivity, 1, zero_lt_one, fun x hxball ↦ ?_⟩
  by_cases hxAB : x ∈ A ∩ B
  · rw [Metric.infDist_zero_of_mem hxAB]
    exact mul_nonneg (by positivity) (le_max_of_le_left Metric.infDist_nonneg)
  · let m : ℝ := max (Metric.infDist x A) (Metric.infDist x B)
    have hm_pos : 0 < m := by
      by_contra hle; push Not at hle
      have hm0 : m = 0 := le_antisymm hle (le_max_of_le_left Metric.infDist_nonneg)
      exact hxAB ⟨(hAcl.mem_iff_infDist_zero ⟨xBar, hxBar.1⟩).mpr
        (le_antisymm ((le_max_left _ _).trans_eq hm0) Metric.infDist_nonneg),
        (hBcl.mem_iff_infDist_zero ⟨xBar, hxBar.2⟩).mpr
          (le_antisymm ((le_max_right _ _).trans_eq hm0) Metric.infDist_nonneg)⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let η : ℝ := m + ε / (2 * (1 + 4 / δ))
    have hm_lt : m < η := by dsimp [η]; linarith [show 0 < ε / (2 * (1 + 4 / δ)) by positivity]
    obtain ⟨a, ha, hax⟩ := (Metric.infDist_lt_iff ⟨xBar, hxBar.1⟩).mp
      ((le_max_left _ _).trans_lt hm_lt)
    obtain ⟨b, hb, hbx⟩ := (Metric.infDist_lt_iff ⟨xBar, hxBar.2⟩).mp
      ((le_max_right _ _).trans_lt hm_lt)
    have hab_norm : ‖a - b‖ < 2 * η := calc
      ‖a - b‖ = ‖(a - x) + (x - b)‖ := by congr 1; abel
      _ ≤ ‖a - x‖ + ‖x - b‖ := norm_add_le _ _
      _ = dist x a + dist x b := by rw [dist_comm x a, dist_eq_norm, dist_eq_norm]
      _ < η + η := add_lt_add hax hbx
      _ = 2 * η := by ring
    have hη_pos : 0 < η := hm_pos.trans hm_lt
    let s : ℝ := (2 * η) / (2 * η + δ)
    have hs_pos : 0 < s := div_pos (by positivity) (by positivity)
    have hs_lt : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hw_ball : (δ / (2 * η)) • (a - b) ∈ Metric.closedBall (0 : E) δ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hab_norm.le (by positivity)).trans_eq (by field_simp)
    obtain ⟨b', hb', a', ha', hw_eq⟩ := hsub hw_ball
    change b' - a' = (δ / (2 * η)) • (a - b) at hw_eq
    let z : E := (1 - s) • a + s • a'
    have hzA : z ∈ A := hAc ha ha'.1 (sub_nonneg.mpr hs_lt.le) hs_pos.le (sub_add_cancel 1 s)
    have hzB : z ∈ B := by
      have hratio : (1 - s) / s = δ / (2 * η) := by dsimp [s]; field_simp; ring
      have hscaled : s • (b' - a') = (1 - s) • (a - b) := by
        rw [hw_eq, ← hratio, smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      have hz_eq : z = (1 - s) • b + s • b' := sub_eq_zero.mp (by
        calc z - ((1 - s) • b + s • b') = (1 - s) • (a - b) - s • (b' - a') := by
              dsimp [z]; simp only [smul_sub]; abel
          _ = 0 := by rw [hscaled, sub_self])
      rw [hz_eq]; exact hBc hb hb'.1 (sub_nonneg.mpr hs_lt.le) hs_pos.le (sub_add_cancel 1 s)
    have ha'_dist : ‖x - a'‖ ≤ 2 := calc
      ‖x - a'‖ = ‖(x - xBar) + (xBar - a')‖ := by congr 1; abel
      _ ≤ ‖x - xBar‖ + ‖xBar - a'‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (mem_closedBall_iff_norm.mp hxball)
          (by simpa [norm_sub_rev] using mem_closedBall_iff_norm.mp ha'.2)
      _ = 2 := by norm_num
    have hs_bound : s * 2 ≤ (4 / δ) * η := by
      dsimp [s]
      calc (2 * η) / (2 * η + δ) * 2 = (4 * η) / (2 * η + δ) := by ring
        _ ≤ (4 * η) / δ := div_le_div_of_nonneg_left (by positivity) hδ (by linarith)
        _ = (4 / δ) * η := by ring
    have hzx : dist x z ≤ (1 + 4 / δ) * η := by
      rw [dist_eq_norm, show x - z = (1 - s) • (x - a) + s • (x - a') by dsimp [z]; module]
      calc ‖(1 - s) • (x - a) + s • (x - a')‖ ≤ ‖(1 - s) • (x - a)‖ + ‖s • (x - a')‖ :=
            norm_add_le _ _
        _ = (1 - s) * dist x a + s * ‖x - a'‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs_lt.le),
              Real.norm_of_nonneg hs_pos.le, dist_eq_norm]
        _ ≤ 1 * η + s * 2 :=
            add_le_add (mul_le_mul (by linarith) hax.le dist_nonneg zero_le_one)
              (mul_le_mul_of_nonneg_left ha'_dist hs_pos.le)
        _ ≤ η + (4 / δ) * η := by linarith
        _ = (1 + 4 / δ) * η := by ring
    refine (Metric.infDist_le_dist_of_mem (⟨hzA, hzB⟩ : z ∈ A ∩ B)).trans_lt (hzx.trans_lt ?_)
    have hcancel : (1 + 4 / δ) * η = (1 + 4 / δ) * m + ε / 2 := by dsimp [η]; field_simp
    rw [hcancel]; change (1 + 4 / δ) * m + ε / 2 < (1 + 4 / δ) * m + ε; linarith

/-- **Global Hoffman error bound for a finite-dimensional convex polyhedron**: if
`P := {x : E | ∀ i : Fin N, g i x ≤ 0}` is nonempty in a finite-dimensional real normed space `E`,
then there exists `L > 0` such that
`Metric.infDist x P ≤ L * ⨆ i : Fin N, max (g i x) 0` for every `x : E`. -/
theorem exists_hoffman_bound_isConvexPolyhedron {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {N : ℕ} (g : Fin N → (E →ᴬ[ℝ] ℝ))
    (hne : {x : E | ∀ i, g i x ≤ 0}.Nonempty) :
    ∃ L > (0 : ℝ), ∀ x : E,
      Metric.infDist x {x : E | ∀ i, g i x ≤ 0} ≤ L * ⨆ i : Fin N, max (g i x) 0 := by
  by_cases hN : N = 0
  · subst hN; refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hP : {x : E | ∀ i : Fin 0, g i x ≤ 0} = Set.univ := by ext y; simp
    rw [hP, Metric.infDist_zero_of_mem (mem_univ x)]; simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    let d : ℕ := Module.finrank ℝ E
    let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) := toEuclidean
    let b : Fin d → Module.Dual ℝ E := fun j ↦
      (EuclideanSpace.proj j).toLinearMap.comp
        (e : E →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap
    choose C_ hC0 hCI using fun I : Finset (Fin N) ↦
      TauCeti.exists_forall_abs_apply_sub_le_of_forall_neg_le
        (fun i : I ↦ -(g i.val).contLinear.toLinearMap) b
    let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty C_
    let L : ℝ := max 1 (‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ * √(d : ℝ) * Cmax)
    refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
    let P : Set E := {z : E | ∀ i, g i z ≤ 0}
    let PH : Set (EuclideanSpace ℝ (Fin d)) := e.symm.toLinearMap ⁻¹' P
    have hPpoly : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_setOf_forall g
    obtain ⟨yBarH, hyBarH, _, hy_norm⟩ := exists_mem_innerFrechetNormalCone_of_isClosed
      (hPpoly.isClosed.preimage e.symm.continuous)
      (let ⟨p, hp⟩ := hne; ⟨e p, by simpa [PH, P] using hp⟩) (e x)
    let yBar : E := e.symm yBarH
    have he_yBar : e yBar = yBarH := e.apply_symm_apply yBarH
    let I : Finset (Fin N) := Finset.univ.filter (fun i ↦ g i yBar = 0)
    let c : ℝ := ⨆ i : Fin N, max (g i x) 0
    have hc_bdd : BddAbove (Set.range fun i : Fin N ↦ max (g i x) 0) :=
      (Set.finite_range _).bddAbove
    have hc0 : 0 ≤ c := (le_max_right (g ⟨0, hNpos⟩ x) 0).trans (le_ciSup hc_bdd ⟨0, hNpos⟩)
    obtain ⟨w', hw'_cone, hw'_bd⟩ := hCI I c hc0 (x - yBar) fun i ↦ by
      have hi0 : g i.val yBar = 0 := (Finset.mem_filter.mp i.property).2
      have hlin := (g i.val).contLinear_apply_vsub x yBar
      rw [vsub_eq_sub, vsub_eq_sub] at hlin
      rw [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, hlin, hi0, sub_zero, neg_le_neg_iff]
      exact (le_max_left _ 0).trans (le_ciSup hc_bdd i.val)
    have hdir_mem : ∃ t > (0 : ℝ), yBar + t • w' ∈ P := by
      have hstrict : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i : Fin N, i ∉ I → g i (yBar + t • w') ≤ 0 :=
        Filter.eventually_all.mpr fun i ↦ Filter.eventually_imp_distrib_left.mpr fun hi ↦ by
          have hlt : g i yBar < 0 := by
            have hyBar_i : g i yBar ≤ 0 := hyBarH i
            exact hyBar_i.lt_of_ne fun heq ↦
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          exact (((g i).continuous.continuousAt.comp
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt).eventually
              (gt_mem_nhds (by simpa using hlt))).mono fun _ ht ↦ ht.le
      obtain ⟨δt, hδt, hball_t⟩ := Metric.mem_nhds_iff.mp hstrict
      refine ⟨δt / 2, half_pos hδt, fun i ↦ ?_⟩
      by_cases hi : i ∈ I
      · have hi0 : g i yBar = 0 := (Finset.mem_filter.mp hi).2
        have hlin := (g i).contLinear_apply_vsub (yBar + (δt / 2) • w') yBar
        rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul, hi0,
          sub_zero] at hlin
        rw [← hlin]
        exact mul_nonpos_of_nonneg_of_nonpos (half_pos hδt).le (by simpa using hw'_cone ⟨i, hi⟩)
      · exact hball_t (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδt)]
          exact half_lt_self hδt) i hi
    obtain ⟨t, ht, hyt⟩ := hdir_mem
    have hinner_nonpos : ⟪e (x - yBar), e w'⟫ ≤ 0 := by
      have hdual : innerSL ℝ (e x - yBarH) ∈ dualNormalCone PH yBarH := by
        rw [dualNormalCone_eq_frechetNormalCone_of_convex
          (hPpoly.convex.linear_preimage e.symm.toLinearMap) yBarH]
        exact hy_norm
      have htest := (mem_dualNormalCone_iff.mp hdual).2 (e (yBar + t • w'))
        (by simpa [PH] using hyt)
      change ⟪e x - yBarH, e (yBar + t • w') - yBarH⟫ ≤ 0 at htest
      rw [map_add, map_smul, he_yBar, add_sub_cancel_left, real_inner_smul_right] at htest
      simpa [map_sub, he_yBar] using nonpos_of_mul_nonpos_right htest ht
    have hCI0 : 0 ≤ C_ I := hC0 I
    have hdiff_norm : ‖e (x - yBar) - e w'‖ ≤ √(d : ℝ) * C_ I * c := by
      rw [← map_sub]
      have hsum_le : ∑ j : Fin d, (e ((x - yBar) - w') j) ^ 2 ≤ ∑ _j : Fin d, (C_ I * c) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          have hj : |e ((x - yBar) - w') j| ≤ C_ I * c := hw'_bd j
          exact sq_le_sq' (by linarith [neg_abs_le (e ((x - yBar) - w') j)])
            ((le_abs_self _).trans hj)
      have hsq : ‖e ((x - yBar) - w')‖ ^ 2 ≤ (√(d : ℝ) * C_ I * c) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact hsum_le.trans_eq (by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg d)]
          ring)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have he_norm : ‖e (x - yBar)‖ ≤ √(d : ℝ) * C_ I * c := by
      have hsq : ‖e (x - yBar)‖ ^ 2 ≤ ‖e (x - yBar)‖ * (√(d : ℝ) * C_ I * c) := calc
        ‖e (x - yBar)‖ ^ 2 = ⟪e (x - yBar), e (x - yBar)⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪e (x - yBar), e (x - yBar) - e w'⟫ + ⟪e (x - yBar), e w'⟫ := by
            rw [inner_sub_right]; ring
        _ ≤ ⟪e (x - yBar), e (x - yBar) - e w'⟫ := by linarith
        _ ≤ ‖e (x - yBar)‖ * ‖e (x - yBar) - e w'‖ := real_inner_le_norm _ _
        _ ≤ ‖e (x - yBar)‖ * (√(d : ℝ) * C_ I * c) :=
            mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _)
      rcases eq_or_lt_of_le (norm_nonneg (e (x - yBar))) with h0 | hpos
      · rw [← h0]; positivity
      · rw [pow_two] at hsq; exact le_of_mul_le_mul_left hsq hpos
    have hinf : Metric.infDist x P ≤
        ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ * ‖e (x - yBar)‖ :=
      calc Metric.infDist x P ≤ dist x yBar := Metric.infDist_le_dist_of_mem hyBarH
        _ = ‖e.symm (e (x - yBar))‖ := by rw [dist_eq_norm, e.symm_apply_apply]
        _ ≤ _ := (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E).le_opNorm _
    calc Metric.infDist x P ≤
          ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ * (√(d : ℝ) * C_ I * c) :=
          hinf.trans (mul_le_mul_of_nonneg_left he_norm (norm_nonneg _))
      _ ≤ ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ * (√(d : ℝ) * Cmax * c) := by
          gcongr; exact Finset.le_sup' C_ (Finset.mem_univ I)
      _ ≤ L * c := by
          have hL_ge : ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ * √(d : ℝ) * Cmax ≤ L :=
            le_max_right (1 : ℝ) _
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hL_ge hc0

private lemma affine_le_mul_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : Fin m → (E →ᴬ[ℝ] ℝ)) {xBar : E} (hxBar : ∀ i, f i xBar ≤ 0) (i : Fin m)
    {M : ℝ} (hM_pos : 0 < M) (hM : ‖(f i).contLinear‖ ≤ M) (x : E) :
    f i x ≤ M * Metric.infDist x {z : E | ∀ j, f j z ≤ 0} := by
  rw [mul_comm, ← div_le_iff₀ hM_pos, Metric.le_infDist ⟨xBar, hxBar⟩]
  intro a ha
  rw [div_le_iff₀ hM_pos, mul_comm]
  have hdiff : f i x - f i a = (f i).contLinear (x - a) := ((f i).contLinear_apply_vsub x a).symm
  calc f i x ≤ f i x - f i a := by linarith [ha i]
    _ ≤ ‖(f i).contLinear‖ * ‖x - a‖ := hdiff ▸ (le_abs_self _).trans ((f i).contLinear.le_opNorm _)
    _ ≤ M * dist x a := by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)

/-- **Global subtransversality of finite-dimensional convex polyhedra in normed spaces** via
Hoffman's error bound. -/
theorem areGloballySubtransversal_of_isConvexPolyhedron_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A B : Set E}
    (hA : TauCeti.IsConvexPolyhedron A) (hB : TauCeti.IsConvexPolyhedron B)
    (hne : (A ∩ B).Nonempty) :
    AreGloballySubtransversal A B := by
  rw [areGloballySubtransversal_iff]
  refine ⟨hne, ?_⟩
  rw [TauCeti.isConvexPolyhedron_iff] at hA hB
  obtain ⟨n₁, g₁, rfl⟩ := hA; obtain ⟨n₂, g₂, rfl⟩ := hB
  let g : Fin (n₁ + n₂) → (E →ᴬ[ℝ] ℝ) := (Sum.elim g₁ g₂) ∘ finSumFinEquiv.symm
  have hAB_eq : {x : E | ∀ i : Fin n₁, g₁ i x ≤ 0} ∩ {x : E | ∀ j : Fin n₂, g₂ j x ≤ 0} =
      {x : E | ∀ k : Fin (n₁ + n₂), g k x ≤ 0} := by
    ext x; simp [g, finSumFinEquiv.symm.forall_congr_left, Sum.forall]
  rw [hAB_eq] at hne ⊢
  obtain ⟨L, hL, hhoff⟩ := exists_hoffman_bound_isConvexPolyhedron g hne
  obtain ⟨xBar, hxBar⟩ := hne
  have hxA : ∀ i, g₁ i xBar ≤ 0 := fun i ↦ by simpa [g] using hxBar (finSumFinEquiv (Sum.inl i))
  have hxB : ∀ j, g₂ j xBar ≤ 0 := fun j ↦ by simpa [g] using hxBar (finSumFinEquiv (Sum.inr j))
  let M : ℝ := 1 + ∑ k : Fin (n₁ + n₂), ‖(g k).contLinear‖
  have hM : 0 < M := by positivity
  refine ⟨L * M, mul_pos hL hM, fun x ↦ ?_⟩
  have hsup_le : (⨆ k : Fin (n₁ + n₂), max (g k x) 0) ≤
      M * (Metric.infDist x {x : E | ∀ i, g₁ i x ≤ 0} +
        Metric.infDist x {x : E | ∀ j, g₂ j x ≤ 0}) := by
    by_cases hzero : n₁ + n₂ = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hzero
      rw [show (⨆ k : Fin (0 + 0), max (g k x) 0) = 0 from by simp]
      exact mul_nonneg hM.le (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
    · have : Nonempty (Fin (n₁ + n₂)) := ⟨⟨0, Nat.pos_of_ne_zero hzero⟩⟩
      refine ciSup_le fun k ↦ max_le ?_
        (mul_nonneg hM.le (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg))
      have hMk : ‖(g k).contLinear‖ ≤ M := by
        have hle := Finset.single_le_sum (fun j _ ↦ norm_nonneg (g j).contLinear)
          (Finset.mem_univ k)
        dsimp [M]; linarith
      rcases hsum : finSumFinEquiv.symm k with i | j
      · have hg_eq : g k = g₁ i := by dsimp [g]; rw [hsum]; rfl
        rw [hg_eq]
        exact (affine_le_mul_infDist g₁ hxA i hM (hg_eq ▸ hMk) x).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right Metric.infDist_nonneg) hM.le)
      · have hg_eq : g k = g₂ j := by dsimp [g]; rw [hsum]; rfl
        rw [hg_eq]
        exact (affine_le_mul_infDist g₂ hxB j hM (hg_eq ▸ hMk) x).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left Metric.infDist_nonneg) hM.le)
  calc Metric.infDist x {x : E | ∀ k, g k x ≤ 0} ≤ L * ⨆ k, max (g k x) 0 := hhoff x
    _ ≤ L * (M * (_ + _)) := mul_le_mul_of_nonneg_left hsup_le hL.le
    _ = (L * M) * (_ + _) := by ring

/-- Every pair of finite-dimensional convex polyhedra in a real normed space is subtransversal at
every point when their intersection is nonempty. -/
theorem areSubtransversalAt_of_isConvexPolyhedron_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A B : Set E}
    (hA : TauCeti.IsConvexPolyhedron A) (hB : TauCeti.IsConvexPolyhedron B) {xBar : E}
    (hxBar : xBar ∈ A ∩ B) : AreSubtransversalAt A B xBar :=
  (areGloballySubtransversal_of_isConvexPolyhedron_normed hA hB ⟨xBar, hxBar⟩).areSubtransversalAt
    xBar

end Subtransversality

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive subtransversality and normal-cone intersection witness on `ℝ`:
`[0, ∞)` and `(-∞, 1]` are subtransversal at `0` with `dualNormalCone (Ici 0 ∩ Iic 1) 0 =
dualNormalCone (Ici 0) 0 + dualNormalCone (Iic 1) 0`. -/
theorem areSubtransversalAt_Ici_Iic_zero_real :
    AreSubtransversalAt (Ici (0 : ℝ)) (Iic (1 : ℝ)) 0 ∧
      dualNormalCone (Ici (0 : ℝ) ∩ Iic (1 : ℝ)) 0 =
        dualNormalCone (Ici (0 : ℝ)) 0 + dualNormalCone (Iic (1 : ℝ)) 0 := by
  have hxBar : (0 : ℝ) ∈ Ici (0 : ℝ) ∩ Iic (1 : ℝ) := ⟨le_rfl, zero_le_one⟩
  have hSub : AreSubtransversalAt (Ici (0 : ℝ)) (Iic (1 : ℝ)) 0 := by
    refine areSubtransversalAt_of_isClosed_convex_zero_mem_interior_sub isClosed_Ici (convex_Ici 0)
      isClosed_Iic (convex_Iic 1) hxBar ?_
    have hEq : Ici (0 : ℝ) - Iic (1 : ℝ) = Ici (-1 : ℝ) := by
      ext z
      refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by change -1 ≤ z; linarith [mem_Ici.mp ha, mem_Iic.mp hb],
        fun hz ↦ ⟨z + 1, by change 0 ≤ z + 1; linarith [mem_Ici.mp hz], 1, le_rfl, by ring⟩⟩
    rw [hEq, interior_Ici]; exact show (-1 : ℝ) < 0 by norm_num
  exact ⟨hSub, dualNormalCone_inter_of_areSubtransversalAt (convex_Ici 0) (convex_Iic 1) hxBar hSub⟩

/-- Negative witness for `AreSubtransversalAt`: the tangent epigraph of `t ↦ t ^ 2` and the
nonpositive halfspace `{y | y 1 ≤ 0}` in `EuclideanSpace ℝ (Fin 2)` fail subtransversality at `0`,
where their normal-cone intersection rule also fails to close. -/
theorem not_areSubtransversalAt_parabola_fin2 :
    ¬ AreSubtransversalAt
      {y : EuclideanSpace ℝ (Fin 2) | (y 0) ^ 2 ≤ y 1}
      {y : EuclideanSpace ℝ (Fin 2) | y 1 ≤ 0} 0 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {y | (y 0) ^ 2 ≤ y 1}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 ≤ 0}
  intro hSub
  obtain ⟨κ, hκ, r, hr, hbd⟩ := (areSubtransversalAt_iff_exists_max_infDist A B 0).mp hSub
  let ε : ℝ := min (r / 2) (1 / (2 * (κ + 1)))
  have hε : 0 < ε := lt_min (half_pos hr) (by positivity)
  let x : EuclideanSpace ℝ (Fin 2) := !₂[ε, 0]
  have hx_norm : ‖x‖ = ε := by
    have hsq : ‖x‖ ^ 2 = ε ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]
    nlinarith [norm_nonneg x]
  have hx_ball : x ∈ Metric.closedBall 0 r := by
    rw [mem_closedBall, dist_zero_right, hx_norm]
    exact (min_le_left _ _).trans (half_lt_self hr).le
  have hAB_eq : A ∩ B = {0} := by
    ext y; refine ⟨fun ⟨hyA, hyB⟩ ↦ ?_, fun hy ↦ by subst hy; simp [A, B]⟩
    have hy1 : y 1 = 0 := le_antisymm hyB ((sq_nonneg (y 0)).trans hyA)
    have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (hyA.trans_eq hy1) (sq_nonneg _))
    ext i; fin_cases i <;> simp [hy0, hy1]
  have hinfAB : Metric.infDist x (A ∩ B) = ε := by
    rw [hAB_eq, Metric.infDist_singleton, dist_zero_right, hx_norm]
  have hinfA : Metric.infDist x A ≤ ε ^ 2 := by
    refine (Metric.infDist_le_dist_of_mem (show !₂[ε, ε ^ 2] ∈ A by simp [A])).trans ?_
    rw [dist_eq_norm]
    have hsq : ‖x - (!₂[ε, ε ^ 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (ε ^ 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]
    nlinarith [norm_nonneg (x - (!₂[ε, ε ^ 2] : EuclideanSpace ℝ (Fin 2))), sq_nonneg ε]
  have hinfB : Metric.infDist x B = 0 := Metric.infDist_zero_of_mem (by simp [B, x])
  have hineq := hbd x hx_ball
  rw [hinfAB, hinfB, max_eq_left Metric.infDist_nonneg] at hineq
  have hineq' : ε ≤ κ * ε ^ 2 :=
    (hineq : ε ≤ κ * Metric.infDist x A).trans (mul_le_mul_of_nonneg_left hinfA hκ.le)
  have hκe : κ * ε ^ 2 < ε := calc
    κ * ε ^ 2 ≤ κ * (ε * (1 / (2 * (κ + 1)))) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le) hκ.le
    _ = ε * (κ / (2 * (κ + 1))) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) hε
    _ = ε := mul_one ε
  exact lt_irrefl ε (hineq'.trans_lt hκe)

end Witnesses

end VariationalAnalysis
