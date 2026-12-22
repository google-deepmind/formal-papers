/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Measure.Hausdorff

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic

/-!
# Automatic `C¹` Regularity of Convex Functions and `ℋ^{d-1}`-a.e. `C¹` Convex Boundaries

This module establishes two classical regularity pillars for convex functions and convex domains:

1. **Differentiability and automatic `C¹` regularity of convex functions**:
   - Almost-everywhere differentiability on measurable convex subsets
     (`ConvexOn.ae_restrict_differentiableAt`).
   - Automatic continuity of `gradient f` and `fderiv ℝ f` on `{x ∈ U | DifferentiableAt ℝ f x}`
     for a convex function `f` on an open subset `U` of any real Hilbert space, and
     `ContDiffOn ℝ 1 f V` on any open differentiable subset `V ⊆ U` of a real normed space
     (`ConvexOn.contDiffOn_one_of_differentiableOn`).
   - Singleton-subgradient characterization of differentiability in finite dimension
     (`ConvexOn.hasGradientAt_of_unique_subgradient`,
     `ConvexOn.differentiableAt_iff_existsUnique_subgradient`).

2. **`ℋ^{d-1}`-almost-everywhere `C¹` regularity of convex boundaries**:
   - Inward supporting unit normals `Set.IsInwardSupportingNormal`, uniqueness
     `Set.HasUniqueInwardNormal`, the regular boundary `Set.convexRegularBoundary`, and the
     canonical normal map `Set.inwardUnitNormal`, with strict-interior / weak-closure equivalence
     (`Set.isInwardSupportingNormal_iff_closure`) and affine-isometry equivariance.
   - Local convexity of graph functions in centered Lipschitz charts of convex sets
     (`Set.IsLipschitzChartWith.convexOn_of_convex`) and existence of centered convex Lipschitz
     charts at every frontier point (`Convex.exists_convex_isLipschitzChartWith`).
   - Exact correspondence between inward supporting normals and graph subgradients
     (`Set.IsLipschitzChartWith.isInwardSupportingNormal_iff_subgradient`), identifying
     `Set.HasUniqueInwardNormal` with `DifferentiableAt ℝ φ`
     (`Set.IsLipschitzChartWith.hasUniqueInwardNormal_iff_differentiableAt`) and expressing the
     unique inward normal via `Set.normalFromSlope`.
   - Global continuity of `Set.inwardUnitNormal` on `Set.convexRegularBoundary`
     (`Convex.continuousOn_inwardUnitNormal`), `μHE[finrank ℝ F - 1]`-nullity of
     `frontier D \ D.convexRegularBoundary`
     (`Convex.euclideanHausdorffMeasure_frontier_sdiff_convexRegularBoundary_eq_zero`,
     `Convex.ae_restrict_frontier_hasUniqueInwardNormal`, and the `EuclideanSpace ℝ (Fin d)`
     specialization), and local `C¹` convex charts on relatively open regular boundary pieces
     (`Convex.exists_contDiffOn_one_isLipschitzChartWith`).

3. **Non-vacuity and sharpness witnesses**:
   - Open unit ball `Metric.ball (0 : F) 1`, open unit square `Set.openUnitSquare2` in `ℝ²`, and
     `abs : ℝ → ℝ` at `0`.

## Main declarations

* `ConvexOn.ae_restrict_differentiableAt`,
  `ConvexOn.continuousWithinAt_gradient_differentiable`,
  `ConvexOn.continuousOn_gradient_differentiable`,
  `ConvexOn.continuousWithinAt_fderiv_differentiable`,
  `ConvexOn.continuousOn_fderiv_differentiable`,
  `ConvexOn.contDiffOn_one_of_differentiableOn`,
  `ConvexOn.hasGradientAt_of_unique_subgradient`,
  `ConvexOn.differentiableAt_iff_existsUnique_subgradient`
* `Set.IsInwardSupportingNormal`, `Set.isInwardSupportingNormal_iff`,
  `Set.isInwardSupportingNormal_iff_closure`, `Set.HasUniqueInwardNormal`,
  `Set.hasUniqueInwardNormal_def`, `Set.convexRegularBoundary`,
  `Set.mem_convexRegularBoundary`, `Set.inwardUnitNormal`,
  `Set.isInwardSupportingNormal_inwardUnitNormal`, `Set.norm_inwardUnitNormal`,
  `Set.inwardUnitNormal_eq_of_isInwardSupportingNormal`
* `Set.normalFromSlope`, `Set.norm_normalFromSlope`, `Set.normalFromSlope_injective`,
  `Set.continuous_normalFromSlope`, `Set.normalGraphEmbedding_preimage_eq_ball`
* `Set.IsLipschitzChartWith.convexOn_of_convex`,
  `Set.IsLipschitzChartWith.isInwardSupportingNormal_iff_subgradient`,
  `Set.IsLipschitzChartWith.hasUniqueInwardNormal_iff_differentiableAt`,
  `Set.IsLipschitzChartWith.inwardUnitNormal_eq_of_differentiableAt`
* `Convex.exists_convex_isLipschitzChartWith`, `Convex.continuousOn_inwardUnitNormal`,
  `Convex.euclideanHausdorffMeasure_frontier_sdiff_convexRegularBoundary_eq_zero`,
  `Convex.ae_restrict_frontier_hasUniqueInwardNormal`,
  `Convex.euclideanHausdorffMeasure_sdiff_convexRegularBoundary_eq_zero_fin`,
  `Convex.exists_contDiffOn_one_isLipschitzChartWith`
* `Set.hasUniqueInwardNormal_ball_one`, `Set.inwardUnitNormal_ball_one`,
  `Set.convexRegularBoundary_ball_one`, `Set.openUnitSquare2`,
  `Set.not_hasUniqueInwardNormal_openUnitSquare2_zero`,
  `Set.hasUniqueInwardNormal_openUnitSquare2_midpoint`, `not_continuousAt_gradient_abs_zero`

## References

* Qingyue Zhao, Kaixuan Ji, Heyang Zhao, Quanquan Gu, *Fast Rates for Offline Contextual Bandits
  with Forward-KL Regularization under Single-Policy Concentrability*, arXiv:2605.09214 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric Module Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Automatic `C¹` Regularity and Subgradient Criterion for Convex Functions -/

section ConvexFunctionRegularity

/-- A real-valued convex function on a measurable convex subset of a finite-dimensional real normed
space is differentiable almost everywhere with respect to the restricted Haar measure. -/
theorem ConvexOn.ae_restrict_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsAddHaarMeasure μ] {U : Set E} {f : E → ℝ} (hf : ConvexOn ℝ U f) (hU : MeasurableSet U) :
    ∀ᵐ x ∂(μ.restrict U), DifferentiableAt ℝ f x :=
  (ae_restrict_iff' hU).2 hf.ae_differentiableAt_of_mem

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On an open convex subset `U` of a real Hilbert space, at any differentiability point `x ∈ U`
of a convex function `f`, `gradient f x` belongs to the subdifferential of the `⊤`-extension of
`f` off `U` and satisfies `f x + ⟪y - x, gradient f x⟫_ℝ ≤ f y` for all `y ∈ U`. -/
private lemma gradient_mem_subdifferential_ite {U : Set E} [DecidablePred (· ∈ U)] {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) {x : E} (hx : x ∈ U) (hd : DifferentiableAt ℝ f x) :
    gradient f x ∈ subdifferential (innerₗ E) (fun z ↦ if z ∈ U then (f z : EReal) else ⊤) x := by
  have heq : (fun z ↦ (if z ∈ U then (f z : EReal) else ⊤).toReal) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by
      simp only [hz, ↓reduceIte, EReal.toReal_coe]
  rw [← heq.gradient_eq]
  exact gradient_toReal_mem_subdifferential (convexOn_iff_convex_epigraph_ite.1 hf) ite_ne_bot
    (by simp only [hx, ↓reduceIte, ne_eq, EReal.coe_ne_top, not_false_eq_true])
    (hd.congr_of_eventuallyEq heq)

/-- **Automatic continuity of the gradient of a convex function at a differentiability point.**
If `f : E → ℝ` is convex on an open subset `U` of a real Hilbert space and differentiable at
`x₀ ∈ U`, then `gradient f` is continuous at `x₀` within `{x ∈ U | DifferentiableAt ℝ f x}`. -/
theorem ConvexOn.continuousWithinAt_gradient_differentiable {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hd₀ : DifferentiableAt ℝ f x₀) :
    ContinuousWithinAt (gradient f) {x ∈ U | DifferentiableAt ℝ f x} x₀ := by
  classical
  let fE : E → EReal := fun x ↦ if x ∈ U then (f x : EReal) else ⊤
  have heq₀ : (fun z ↦ (fE z).toReal) =ᶠ[𝓝 x₀] f :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz ↦ by
      simp only [fE, hz, ↓reduceIte, EReal.toReal_coe]
  have hdom₀ : ∀ᶠ z in 𝓝 x₀, fE z ≠ ⊤ :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz ↦ by
      simp only [fE, hz, ↓reduceIte, ne_eq, EReal.coe_ne_top, not_false_eq_true]
  exact (tendsto_snd_subdifferentialNhds hdom₀
    (hd₀.hasGradientAt.congr_of_eventuallyEq heq₀)).comp
    (tendsto_subdifferentialNhds (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := {x ∈ U | DifferentiableAt ℝ f x}) fun x hx ↦
        gradient_mem_subdifferential_ite hf hU hx.1 hx.2))

/-- **Automatic continuity of the gradient of a convex function on its differentiability locus.** -/
theorem ConvexOn.continuousOn_gradient_differentiable {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    ContinuousOn (gradient f) {x ∈ U | DifferentiableAt ℝ f x} :=
  fun _ hx ↦ hf.continuousWithinAt_gradient_differentiable hU hx.1 hx.2

/-- **Automatic continuity of the Fréchet derivative of a convex function at a differentiability
point.** -/
theorem ConvexOn.continuousWithinAt_fderiv_differentiable {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hd₀ : DifferentiableAt ℝ f x₀) :
    ContinuousWithinAt (fderiv ℝ f) {x ∈ U | DifferentiableAt ℝ f x} x₀ := by
  simpa only [Function.comp_def, toDual_gradient] using
    (InnerProductSpace.toDual ℝ E).continuous.continuousAt.comp_continuousWithinAt
      (hf.continuousWithinAt_gradient_differentiable hU hx₀ hd₀)

/-- **Automatic continuity of the Fréchet derivative of a convex function on its differentiability
locus.** -/
theorem ConvexOn.continuousOn_fderiv_differentiable {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    ContinuousOn (fderiv ℝ f) {x ∈ U | DifferentiableAt ℝ f x} :=
  fun _ hx ↦ hf.continuousWithinAt_fderiv_differentiable hU hx.1 hx.2

end Hilbert

/-- **Automatic `C¹` regularity of a differentiable convex function.** If `f : E → ℝ` is convex on
an open subset `U` of a real normed space and differentiable on an open subset `V ⊆ U`, then `f`
is `ContDiffOn ℝ 1` on `V`. -/
theorem ConvexOn.contDiffOn_one_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U V : Set E} {f : E → ℝ} (hf : ConvexOn ℝ U f) (hU : IsOpen U)
    (hV : IsOpen V) (hVU : V ⊆ U) (hdiff : DifferentiableOn ℝ f V) : ContDiffOn ℝ 1 f V := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1) by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hV]
  refine ⟨hdiff, by simp, contDiffOn_zero.2 fun x hx ↦ ?_⟩
  exact (hf.continuousAt_fderiv (hU.mem_nhds (hVU hx))
    (Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦
      (hdiff y hy).differentiableAt (hV.mem_nhds hy))).continuousWithinAt

section FiniteDimSubgradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Singleton-subgradient differentiability criterion (sufficiency).** If a convex function
`f : E → ℝ` on an open subset `U` of a finite-dimensional real inner product space has a unique
subgradient `g₀` relative to `U` at `x₀ ∈ U`, then `f` has gradient `g₀` at `x₀`. -/
theorem ConvexOn.hasGradientAt_of_unique_subgradient {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) {x₀ g₀ : E} (hx₀ : x₀ ∈ U)
    (hg₀ : ∀ y ∈ U, f x₀ + inner ℝ (y - x₀) g₀ ≤ f y)
    (huniq : ∀ g : E, (∀ y ∈ U, f x₀ + inner ℝ (y - x₀) g ≤ f y) → g = g₀) :
    HasGradientAt f g₀ x₀ := by
  classical
  let fE : E → EReal := fun z ↦ if z ∈ U then (f z : EReal) else ⊤
  have hconvE : Convex ℝ {p : E × ℝ | fE p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hf
  have hmem_iff : ∀ {g : E},
      g ∈ subdifferential (innerₗ E) fE x₀ ↔ ∀ y ∈ U, f x₀ + inner ℝ (y - x₀) g ≤ f y := by
    intro g
    simpa only [innerₗ_apply_apply] using mem_subdifferential_ite_iff (innerₗ E) (u := f) hx₀
  have hx₀_int : x₀ ∈ interior {z | fE z ≠ ⊤} := by
    rwa [setOf_ite_ne_top, hU.interior_eq]
  have hdE : DifferentiableAt ℝ (fun z ↦ (fE z).toReal) x₀ :=
    (differentiableAt_toReal_iff_subsingleton_subdifferential hconvE ite_ne_bot hx₀_int).2
      fun g₁ hg₁ g₂ hg₂ ↦ (huniq g₁ (hmem_iff.1 hg₁)).trans (huniq g₂ (hmem_iff.1 hg₂)).symm
  have hdom : ∀ᶠ z in 𝓝 x₀, fE z ≠ ⊤ :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz ↦ by
      simp only [fE, hz, ↓reduceIte, ne_eq, EReal.coe_ne_top, not_false_eq_true]
  have hgradE : gradient (fun z ↦ (fE z).toReal) x₀ = g₀ :=
    gradient_toReal_eq_of_mem_subdifferential (hmem_iff.2 hg₀) hdom hdE
  exact (hgradE ▸ hdE.hasGradientAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz ↦ by
      simp only [fE, hz, ↓reduceIte, EReal.toReal_coe])

/-- **Singleton-subgradient characterization of differentiability.** A real convex function on an
open subset `U` of a finite-dimensional real inner product space is differentiable at `x₀ ∈ U` if
and only if it admits a unique subgradient relative to `U` at `x₀`. -/
theorem ConvexOn.differentiableAt_iff_existsUnique_subgradient {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    DifferentiableAt ℝ f x₀ ↔ ∃! g : E, ∀ y ∈ U, f x₀ + inner ℝ (y - x₀) g ≤ f y := by
  classical
  let fE : E → EReal := fun z ↦ if z ∈ U then (f z : EReal) else ⊤
  have heq : (fun z ↦ (fE z).toReal) =ᶠ[𝓝 x₀] f :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz ↦ by
      simp only [fE, hz, ↓reduceIte, EReal.toReal_coe]
  have hdom : ∀ᶠ z in 𝓝 x₀, fE z ≠ ⊤ :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz ↦ by
      simp only [fE, hz, ↓reduceIte, ne_eq, EReal.coe_ne_top, not_false_eq_true]
  have hmem_iff : ∀ g : E,
      g ∈ subdifferential (innerₗ E) fE x₀ ↔ ∀ y ∈ U, f x₀ + inner ℝ (y - x₀) g ≤ f y :=
    fun g ↦ by
      simpa only [innerₗ_apply_apply] using mem_subdifferential_ite_iff (innerₗ E) (u := f) hx₀
  refine ⟨fun hd ↦ ⟨gradient f x₀, (hmem_iff _).1 (gradient_mem_subdifferential_ite hf hU hx₀ hd),
    fun g hg ↦ ?_⟩, fun ⟨g₀, hg₀, huniq⟩ ↦
      (hf.hasGradientAt_of_unique_subgradient hU hx₀ hg₀ huniq).differentiableAt⟩
  rw [← heq.gradient_eq]
  exact (gradient_toReal_eq_of_mem_subdifferential ((hmem_iff g).2 hg) hdom
    (hd.congr_of_eventuallyEq heq)).symm

end FiniteDimSubgradient

end ConvexFunctionRegularity

/-! ### 2. Inward Supporting Normals and the Convex Regular Boundary -/

namespace Set

section InwardNormal

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A unit vector `n` is an **inward supporting normal** to a set `D` at `x` if `‖n‖ = 1` and
`0 < ⟪n, z - x⟫_ℝ` for every `z ∈ D`. -/
def IsInwardSupportingNormal (D : Set F) (x n : F) : Prop :=
  ‖n‖ = 1 ∧ ∀ z ∈ D, 0 < inner ℝ n (z - x)

@[simp]
theorem isInwardSupportingNormal_iff (D : Set F) (x n : F) :
    D.IsInwardSupportingNormal x n ↔ ‖n‖ = 1 ∧ ∀ z ∈ D, 0 < inner ℝ n (z - x) :=
  Iff.rfl

/-- For an open set `D`, strict inward support on `D` is equivalent to weak inward support on
`closure D`. -/
theorem isInwardSupportingNormal_iff_closure {D : Set F} (hopen : IsOpen D) (x n : F) :
    D.IsInwardSupportingNormal x n ↔ ‖n‖ = 1 ∧ ∀ z ∈ closure D, 0 ≤ inner ℝ n (z - x) := by
  refine and_congr_right fun hn ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · exact closure_minimal (fun w hw ↦ (h w hw).le)
      (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const)))
      hz
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z hz
    set z' : F := z - (ε / 2) • n
    have hz' : z' ∈ D := hball <| by
      rw [mem_ball, dist_eq_norm, show z' - z = -((ε / 2) • n) by simp [z'], norm_neg, norm_smul,
        Real.norm_of_nonneg (half_pos hε).le, hn, mul_one]
      linarith
    have hge := h z' (subset_closure hz')
    have hinner : inner ℝ n (z' - x) = inner ℝ n (z - x) - ε / 2 := by
      rw [show z' - x = (z - x) - (ε / 2) • n by simp [z', sub_right_comm],
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    linarith

/-- A point `x` has a **unique inward unit normal** to `D` if there is a unique inward supporting
unit normal `n` at `x`. -/
def HasUniqueInwardNormal (D : Set F) (x : F) : Prop :=
  ∃! n, D.IsInwardSupportingNormal x n

theorem hasUniqueInwardNormal_def (D : Set F) (x : F) :
    D.HasUniqueInwardNormal x ↔ ∃! n, D.IsInwardSupportingNormal x n :=
  Iff.rfl

/-- The **convex regular boundary** of `D`: the set of frontier points at which `D` admits a unique
inward supporting unit normal. -/
def convexRegularBoundary (D : Set F) : Set F :=
  {x ∈ frontier D | D.HasUniqueInwardNormal x}

@[simp]
theorem mem_convexRegularBoundary {D : Set F} {x : F} :
    x ∈ D.convexRegularBoundary ↔ x ∈ frontier D ∧ D.HasUniqueInwardNormal x :=
  Iff.rfl

theorem convexRegularBoundary_subset_frontier (D : Set F) :
    D.convexRegularBoundary ⊆ frontier D :=
  fun _ hx ↦ hx.1

/-- Canonical choice of an inward supporting unit normal of `D` at `x` (equal to the unique inward
supporting normal whenever `D.HasUniqueInwardNormal x`, and `0` when none exists). -/
def inwardUnitNormal (D : Set F) (x : F) : F := by
  classical
  exact if h : ∃ n, D.IsInwardSupportingNormal x n then h.choose else 0

/-- At a point with a unique inward normal, `inwardUnitNormal D x` is an inward supporting
normal. -/
theorem isInwardSupportingNormal_inwardUnitNormal {D : Set F} {x : F}
    (hx : D.HasUniqueInwardNormal x) : D.IsInwardSupportingNormal x (D.inwardUnitNormal x) := by
  classical
  have hex : ∃ n, D.IsInwardSupportingNormal x n := hx.exists
  simpa only [inwardUnitNormal, dite_eq_left hex] using hex.choose_spec

/-- At a point with a unique inward normal, `inwardUnitNormal D x` has unit norm. -/
theorem norm_inwardUnitNormal {D : Set F} {x : F} (hx : D.HasUniqueInwardNormal x) :
    ‖D.inwardUnitNormal x‖ = 1 :=
  (isInwardSupportingNormal_inwardUnitNormal hx).1

/-- At a point with a unique inward normal, any inward supporting normal equals
`inwardUnitNormal D x`. -/
theorem inwardUnitNormal_eq_of_isInwardSupportingNormal {D : Set F} {x n : F}
    (hx : D.HasUniqueInwardNormal x) (hn : D.IsInwardSupportingNormal x n) :
    D.inwardUnitNormal x = n :=
  hx.unique (isInwardSupportingNormal_inwardUnitNormal hx) hn

theorem inwardUnitNormal_eq_iff {D : Set F} {x n : F} (hx : D.HasUniqueInwardNormal x) :
    D.inwardUnitNormal x = n ↔ D.IsInwardSupportingNormal x n :=
  ⟨fun h ↦ h ▸ isInwardSupportingNormal_inwardUnitNormal hx,
    inwardUnitNormal_eq_of_isInwardSupportingNormal hx⟩

/-- Inward supporting normals are equivariant under surjective affine isometries. -/
theorem isInwardSupportingNormal_image_affineIsometryEquiv_iff (D : Set F)
    (e : F ≃ᵃⁱ[ℝ] G) (x n : F) :
    (e '' D).IsInwardSupportingNormal (e x) (e.linearIsometryEquiv n) ↔
      D.IsInwardSupportingNormal x n := by
  simp only [isInwardSupportingNormal_iff, LinearIsometryEquiv.norm_map, forall_mem_image]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have hsub : e z - e x = e.linearIsometryEquiv (z - x) := by
    simpa only [vsub_eq_sub] using (e.map_vsub z x).symm
  rw [hsub, e.linearIsometryEquiv.inner_map_map]

/-- Existence of a unique inward supporting normal is invariant under surjective affine
isometries. -/
theorem hasUniqueInwardNormal_image_affineIsometryEquiv_iff (D : Set F)
    (e : F ≃ᵃⁱ[ℝ] G) (x : F) :
    (e '' D).HasUniqueInwardNormal (e x) ↔ D.HasUniqueInwardNormal x := by
  constructor
  · rintro ⟨m, hm, huniq⟩
    refine ⟨e.linearIsometryEquiv.symm m, ?_, fun n hn ↦ ?_⟩
    · dsimp only
      rw [← isInwardSupportingNormal_image_affineIsometryEquiv_iff D e x]
      simpa using hm
    · have hmn := huniq _ ((isInwardSupportingNormal_image_affineIsometryEquiv_iff D e x n).2 hn)
      exact e.linearIsometryEquiv.injective (by simpa using hmn)
  · rintro ⟨n, hn, huniq⟩
    refine ⟨e.linearIsometryEquiv n,
      (isInwardSupportingNormal_image_affineIsometryEquiv_iff D e x n).2 hn, fun m hm ↦ ?_⟩
    have hnm : e.linearIsometryEquiv.symm m = n := huniq _ (by
      dsimp only
      rw [← isInwardSupportingNormal_image_affineIsometryEquiv_iff D e x]
      simpa using hm)
    exact e.linearIsometryEquiv.symm.injective (by simpa using hnm)

/-- The canonical inward unit normal is equivariant under surjective affine isometries. -/
theorem inwardUnitNormal_image_affineIsometryEquiv {D : Set F} (e : F ≃ᵃⁱ[ℝ] G) {x : F}
    (hx : D.HasUniqueInwardNormal x) :
    (e '' D).inwardUnitNormal (e x) = e.linearIsometryEquiv (D.inwardUnitNormal x) :=
  inwardUnitNormal_eq_of_isInwardSupportingNormal
    ((hasUniqueInwardNormal_image_affineIsometryEquiv_iff D e x).2 hx)
    ((isInwardSupportingNormal_image_affineIsometryEquiv_iff D e x _).2
      (isInwardSupportingNormal_inwardUnitNormal hx))

/-- The convex regular boundary transforms equivariantly under surjective affine isometries. -/
theorem convexRegularBoundary_image_affineIsometryEquiv (D : Set F) (e : F ≃ᵃⁱ[ℝ] G) :
    (e '' D).convexRegularBoundary = e '' D.convexRegularBoundary := by
  ext y
  constructor
  · intro ⟨hyF, hyU⟩
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier, e.coe_toHomeomorph] at hyF
    obtain ⟨x, hxF, rfl⟩ := hyF
    exact ⟨x, ⟨hxF, (hasUniqueInwardNormal_image_affineIsometryEquiv_iff D e x).1 hyU⟩, rfl⟩
  · rintro ⟨x, ⟨hxF, hxU⟩, rfl⟩
    refine ⟨?_, (hasUniqueInwardNormal_image_affineIsometryEquiv_iff D e x).2 hxU⟩
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier, e.coe_toHomeomorph]
    exact ⟨x, hxF, rfl⟩

end InwardNormal

/-! ### 3. Normal-from-Slope Map and Convex Epigraph Charts -/

section NormalFromSlope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The upward unit normal `(1 + ‖g‖²)⁻¹/² (1, -g)` in `WithLp 2 (ℝ × E)` associated to a slope
vector `g : E` of an epigraph `t > φ y`. -/
def normalFromSlope (g : E) : WithLp 2 (ℝ × E) :=
  (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -g)

/-- `normalFromSlope g` is always a unit vector. -/
theorem norm_normalFromSlope (g : E) : ‖normalFromSlope g‖ = 1 := by
  have hpos : 0 < 1 + ‖g‖ ^ 2 := by positivity
  have hv : ‖(WithLp.toLp 2 ((1 : ℝ), -g) : WithLp 2 (ℝ × E))‖ = Real.sqrt (1 + ‖g‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [normalFromSlope, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), hv,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne']

/-- The map `g ↦ normalFromSlope g` is injective. -/
theorem normalFromSlope_injective : Function.Injective (normalFromSlope (E := E)) := by
  intro g₁ g₂ h
  have h1 : (normalFromSlope g₁).fst = (normalFromSlope g₂).fst := congrArg WithLp.fst h
  have h2 : (normalFromSlope g₁).snd = (normalFromSlope g₂).snd := congrArg WithLp.snd h
  simp only [normalFromSlope, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    smul_eq_mul, mul_one] at h1 h2
  have hc : (Real.sqrt (1 + ‖g₁‖ ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  rw [← h1] at h2
  exact neg_injective (smul_right_injective E hc h2)

/-- The map `g ↦ normalFromSlope g` is continuous. -/
theorem continuous_normalFromSlope : Continuous (normalFromSlope (E := E)) := by
  have hc1 : Continuous fun g : E ↦ (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ :=
    Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))
      fun g ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hc2 : Continuous fun g : E ↦ (WithLp.toLp 2 ((1 : ℝ), -g) : WithLp 2 (ℝ × E)) :=
    (WithLp.prod_continuous_toLp 2 ℝ E).comp (continuous_const.prodMk continuous_neg)
  exact hc1.smul hc2

/-- Any unit vector `n` in `WithLp 2 (ℝ × E)` with strictly positive normal coordinate equals
`normalFromSlope (-(n.fst)⁻¹ • n.snd)`. -/
theorem normalFromSlope_eq_of_norm_eq_one_of_fst_pos {n : WithLp 2 (ℝ × E)}
    (hn : ‖n‖ = 1) (hfst : 0 < n.fst) :
    normalFromSlope (-(n.fst)⁻¹ • n.snd) = n := by
  have hsq : n.fst ^ 2 + ‖n.snd‖ ^ 2 = 1 := by
    have := WithLp.prod_norm_sq_eq_of_L2 n
    rw [hn, one_pow, Real.norm_eq_abs, sq_abs] at this
    exact this.symm
  have h1 : 1 + ‖(n.fst)⁻¹ • n.snd‖ ^ 2 = (n.fst ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hfst.le), mul_pow]
    field_simp [hfst.ne']
    linarith
  have hsqrt : (Real.sqrt (1 + ‖(n.fst)⁻¹ • n.snd‖ ^ 2))⁻¹ = n.fst := by
    rw [h1, Real.sqrt_inv, Real.sqrt_sq hfst.le, inv_inv]
  exact (WithLp.ext_iff 2).2
    (Prod.ext (by simp [normalFromSlope, hsqrt])
      (by simp [normalFromSlope, hsqrt, smul_smul, mul_inv_cancel₀ hfst.ne']))

end NormalFromSlope

section ConvexCharts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `Ω` is convex and `Ω.IsLipschitzChartWith L e φ a b` has its graph confined to `(-a, a)` on
`ball 0 b`, then the graph function `φ` is convex on `ball 0 b`. -/
theorem IsLipschitzChartWith.convexOn_of_convex {Ω : Set F} {L : ℝ≥0}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) (hconv : Convex ℝ Ω)
    (hbound : ∀ y ∈ ball (0 : E) b, |φ y| < a) :
    ConvexOn ℝ (ball (0 : E) b) φ := by
  refine ⟨convex_ball 0 b, fun y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
  have hUconv : Convex ℝ (e '' Ω) := hconv.affine_image e.toAffineEquiv.toAffineMap
  have hφ₁ := abs_lt.1 (hbound y₁ hy₁)
  have hφ₂ := abs_lt.1 (hbound y₂ hy₂)
  set δ : ℝ := min (a - φ y₁) (a - φ y₂)
  have hδ : 0 < δ := lt_min (sub_pos.2 hφ₁.2) (sub_pos.2 hφ₂.2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η : ℝ := min ε (δ / 2)
  have hη_pos : 0 < η := lt_min hε (half_pos hδ)
  have hη_lt₁ : φ y₁ + η < a := by
    linarith [min_le_right ε (δ / 2), min_le_left (a - φ y₁) (a - φ y₂)]
  have hη_lt₂ : φ y₂ + η < a := by
    linarith [min_le_right ε (δ / 2), min_le_right (a - φ y₁) (a - φ y₂)]
  set z₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ y₁ + η, y₁)
  set z₂ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ y₂ + η, y₂)
  have hz₁C : z₁ ∈ normalCylinder a b :=
    mem_normalCylinder.2 ⟨by simp [z₁]; linarith, by simpa [z₁] using hη_lt₁,
      by simpa [z₁] using hy₁⟩
  have hz₂C : z₂ ∈ normalCylinder a b :=
    mem_normalCylinder.2 ⟨by simp [z₂]; linarith, by simpa [z₂] using hη_lt₂,
      by simpa [z₂] using hy₂⟩
  have hz₁U : z₁ ∈ e '' Ω :=
    ⟨e.symm z₁, (hc.symm_mem_iff hz₁C).2 (by simp [z₁, hη_pos]), e.apply_symm_apply z₁⟩
  have hz₂U : z₂ ∈ e '' Ω :=
    ⟨e.symm z₂, (hc.symm_mem_iff hz₂C).2 (by simp [z₂, hη_pos]), e.apply_symm_apply z₂⟩
  set z : WithLp 2 (ℝ × E) := c₁ • z₁ + c₂ • z₂
  have hzU : z ∈ e '' Ω := hUconv hz₁U hz₂U hc₁ hc₂ hc12
  have hz_fst : z.fst = c₁ * φ y₁ + c₂ * φ y₂ + η := by
    simp only [z, z₁, z₂, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul]
    nlinarith
  have hz_snd : z.snd = c₁ • y₁ + c₂ • y₂ := by simp [z, z₁, z₂]
  have hzC : z ∈ normalCylinder a b := by
    rw [mem_normalCylinder, hz_fst, hz_snd]
    refine ⟨by nlinarith [hφ₁.1, hφ₂.1], ?_,
      mem_ball_zero_iff.1 ((convex_ball (0 : E) b) hy₁ hy₂ hc₁ hc₂ hc12)⟩
    rcases hc₁.eq_or_lt with rfl | hc₁'
    · simp only [zero_mul, zero_add] at hc12 ⊢
      rwa [hc12, one_mul]
    · nlinarith
  have hlt : φ (c₁ • y₁ + c₂ • y₂) < c₁ * φ y₁ + c₂ * φ y₂ + η := by
    have := (hc.toIsLipschitzChart.image_inter_normalCylinder.subset ⟨hzU, hzC⟩).1
    simpa only [mem_ofPred_eq, hz_fst, hz_snd] using this
  simp only [smul_eq_mul]
  linarith [min_le_left ε (δ / 2)]

omit [NormedSpace ℝ E] in
/-- If `|φ y| < a` on `ball 0 b`, then the tangential domain of `normalGraphEmbedding φ` inside
`normalCylinder a b` is precisely `ball 0 b`. -/
theorem normalGraphEmbedding_preimage_eq_ball {φ : E → ℝ} {a b : ℝ}
    (hbound : ∀ y ∈ ball (0 : E) b, |φ y| < a) :
    normalGraphEmbedding φ ⁻¹' normalCylinder a b = ball (0 : E) b := by
  ext y
  simp only [mem_preimage, mem_normalCylinder, normalGraphEmbedding_fst, normalGraphEmbedding_snd,
    mem_ball_zero_iff]
  exact ⟨fun h ↦ h.2.2, fun hy ↦
    let hlt := abs_lt.1 (hbound y (mem_ball_zero_iff.2 hy))
    ⟨hlt.1, hlt.2, hy⟩⟩

/-- When `2 * L * b < a`, every point `y ∈ ball 0 b` satisfies `|φ y| < a` for a centered
`L`-Lipschitz chart. -/
theorem IsLipschitzChartWith.abs_lt_of_two_mul_lt {Ω : Set F} {L : ℝ≥0}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) (hlt : 2 * (L : ℝ) * b < a)
    {y : E} (hy : y ∈ ball (0 : E) b) : |φ y| < a := by
  have hdist := hc.lipschitzWith.dist_le_mul y 0
  rw [hc.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at hdist
  have hyb : ‖y‖ < b := mem_ball_zero_iff.1 hy
  have hb0 : 0 < b := hc.toIsLipschitzChart.radius_pos
  calc |φ y| ≤ (L : ℝ) * ‖y‖ := hdist
    _ ≤ (L : ℝ) * b := mul_le_mul_of_nonneg_left hyb.le L.coe_nonneg
    _ ≤ 2 * (L : ℝ) * b := by nlinarith [L.coe_nonneg]
    _ < a := hlt

end ConvexCharts

section ChartNormals

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Exact correspondence between inward supporting normals and graph subgradients.**
In a centered Lipschitz chart of an open convex set `D` with `|φ y| < a` on `ball 0 b`, the
inward supporting unit normals to `D` at `x₀ = e⁻¹(φ y₀, y₀)` are precisely the images
`e.linearIsometryEquiv.symm (normalFromSlope g)` of the subgradients `g` of `φ` on `ball 0 b`
at `y₀`. -/
theorem IsLipschitzChartWith.isInwardSupportingNormal_iff_subgradient {D : Set F} {L : ℝ≥0}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : D.IsLipschitzChartWith L e φ a b) (hopen : IsOpen D) (hconv : Convex ℝ D)
    (hbound : ∀ y ∈ ball (0 : E) b, |φ y| < a) {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) b) (n : F) :
    D.IsInwardSupportingNormal (e.symm (normalGraphEmbedding φ y₀)) n ↔
      ∃ g : E, (∀ y ∈ ball (0 : E) b, φ y₀ + inner ℝ (y - y₀) g ≤ φ y) ∧
        n = e.linearIsometryEquiv.symm (normalFromSlope g) := by
  set U : Set (WithLp 2 (ℝ × E)) := e '' D
  set p₀ : WithLp 2 (ℝ × E) := normalGraphEmbedding φ y₀
  set m : WithLp 2 (ℝ × E) := e.linearIsometryEquiv n
  have hUopen : IsOpen U := e.toHomeomorph.isOpenMap D hopen
  have hUconv : Convex ℝ U := hconv.affine_image e.toAffineEquiv.toAffineMap
  have hchartU : U.IsLipschitzChartWith L (AffineIsometryEquiv.refl ℝ _) φ a b := by
    simpa only [AffineIsometryEquiv.symm_trans_self] using hc.image_affineIsometryEquiv e
  have htrans : D.IsInwardSupportingNormal (e.symm p₀) n ↔ U.IsInwardSupportingNormal p₀ m := by
    simpa only [AffineIsometryEquiv.apply_symm_apply] using
      (isInwardSupportingNormal_image_affineIsometryEquiv_iff D e (e.symm p₀) n).symm
  have hp₀C : p₀ ∈ normalCylinder a b := by
    rwa [← mem_preimage, normalGraphEmbedding_preimage_eq_ball hbound]
  have hp₀F : p₀ ∈ frontier U := by
    have : p₀ ∈ {z : WithLp 2 (ℝ × E) | z.fst = φ z.snd} ∩ normalCylinder a b :=
      ⟨by simp [p₀], hp₀C⟩
    rw [← hchartU.toIsLipschitzChart.image_frontier_inter_normalCylinder] at this
    simpa using this.1
  rw [htrans]
  constructor
  · intro hm
    have hφ₀ := abs_lt.1 (hbound y₀ hy₀)
    set δ : ℝ := (a - φ y₀) / 2
    have hδ : 0 < δ := half_pos (sub_pos.2 hφ₀.2)
    set ztop : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ y₀ + δ, y₀)
    have hztopC : ztop ∈ normalCylinder a b :=
      mem_normalCylinder.2 ⟨by simp [ztop]; linarith, by simp [ztop, δ]; linarith,
        by simpa [ztop] using hy₀⟩
    have hfst_pos : 0 < m.fst := by
      have hpos := hm.2 ztop ((hchartU.mem_iff hztopC).2 (by simp [hδ]))
      have hsub : ztop - p₀ = WithLp.toLp 2 (δ, (0 : E)) :=
        (WithLp.ext_iff 2).2 (Prod.ext (by simp [ztop, p₀]) (by simp [ztop, p₀]))
      rw [hsub, WithLp.prod_inner_apply] at hpos
      simp only [RCLike.inner_apply, conj_trivial, inner_zero_right, add_zero] at hpos
      exact pos_of_mul_pos_left (by simpa [mul_comm] using hpos) hδ.le
    set g : E := -(m.fst)⁻¹ • m.snd
    refine ⟨g, fun y hy ↦ ?_, ?_⟩
    · set p : WithLp 2 (ℝ × E) := normalGraphEmbedding φ y
      have hpC : p ∈ normalCylinder a b := by
        rwa [← mem_preimage, normalGraphEmbedding_preimage_eq_ball hbound]
      have hpCl : p ∈ closure U := by
        have : p ∈ {z : WithLp 2 (ℝ × E) | z.fst = φ z.snd} ∩ normalCylinder a b :=
          ⟨by simp [p], hpC⟩
        rw [← hchartU.toIsLipschitzChart.image_frontier_inter_normalCylinder] at this
        exact frontier_subset_closure (by simpa using this.1)
      have hle := ((isInwardSupportingNormal_iff_closure hUopen p₀ m).1 hm).2 p hpCl
      rw [WithLp.prod_inner_apply,
        show (p - p₀).ofLp.1 = φ y - φ y₀ by change (p - p₀).fst = _; simp [p, p₀],
        show (p - p₀).ofLp.2 = y - y₀ by change (p - p₀).snd = _; simp [p, p₀]] at hle
      simp only [RCLike.inner_apply, conj_trivial] at hle
      have hmul : 0 ≤ m.fst * (φ y - φ y₀ - inner ℝ (y - y₀) g) := by
        have hg_in : inner ℝ (y - y₀) g = -(m.fst)⁻¹ * inner ℝ m.snd (y - y₀) := by
          simp only [g, inner_smul_right, neg_mul, real_inner_comm m.snd (y - y₀)]
        rw [hg_in]
        have hcancel : m.ofLp.1 * (-(m.ofLp.1)⁻¹ * inner ℝ m.ofLp.2 (y - y₀)) =
            -inner ℝ m.ofLp.2 (y - y₀) := by
          change m.fst * (-(m.fst)⁻¹ * inner ℝ m.snd (y - y₀)) = -inner ℝ m.snd (y - y₀)
          field_simp [hfst_pos.ne']
        change 0 ≤ m.ofLp.1 * (φ y - φ y₀ - -(m.ofLp.1)⁻¹ * inner ℝ m.ofLp.2 (y - y₀))
        linarith
      linarith [nonneg_of_mul_nonneg_right hmul hfst_pos]
    · rw [normalFromSlope_eq_of_norm_eq_one_of_fst_pos hm.1 hfst_pos]
      exact (e.linearIsometryEquiv.symm_apply_apply n).symm
  · rintro ⟨g, hg, rfl⟩
    rw [show m = normalFromSlope g by simp [m]]
    refine ⟨norm_normalFromSlope g, fun z hz ↦ ?_⟩
    have hc_pos : 0 < (Real.sqrt (1 + ‖g‖ ^ 2))⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • p₀ + t • z) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1
      ((isOpen_normalCylinder a b).preimage hcont) 0 (by simpa using hp₀C)
    set t : ℝ := min (1 / 2) (r / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (half_pos hr)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set w : WithLp 2 (ℝ × E) := (1 - t) • p₀ + t • z
    have hwC : w ∈ normalCylinder a b := hrball <| by
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht0.le]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hwU : w ∈ U := interior_subset <|
      hUconv.openSegment_interior_closure_subset_interior (by rwa [hUopen.interior_eq])
        (frontier_subset_closure hp₀F) ⟨t, 1 - t, ht0, sub_pos.2 ht1, by ring, by rw [add_comm]⟩
    have hlt : φ w.snd < w.fst := (hchartU.mem_iff hwC).1 hwU
    have hsubg := hg w.snd (mem_ball_zero_iff.2 (mem_normalCylinder.1 hwC).2.2)
    have hw_sub : w - p₀ = t • (z - p₀) := by
      simp only [w, sub_smul, one_smul, smul_sub]
      abel
    have hstep : 0 < inner ℝ (WithLp.toLp 2 ((1 : ℝ), -g)) (w - p₀) := by
      rw [WithLp.prod_inner_apply,
        show (w - p₀).ofLp.1 = w.fst - φ y₀ by change (w - p₀).fst = _; simp [p₀],
        show (w - p₀).ofLp.2 = w.snd - y₀ by change (w - p₀).snd = _; simp [p₀]]
      simp only [RCLike.inner_apply, conj_trivial, mul_one, inner_neg_left]
      rw [real_inner_comm (w.snd - y₀) g]
      linarith
    rw [hw_sub, inner_smul_right] at hstep
    simpa only [normalFromSlope, inner_smul_left, RCLike.conj_to_real] using
      mul_pos hc_pos (pos_of_mul_pos_right hstep ht0.le)

/-- **Exact characterization of regular boundary points in a convex chart.** -/
theorem IsLipschitzChartWith.hasUniqueInwardNormal_iff_differentiableAt [FiniteDimensional ℝ E]
    {D : Set F} {L : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : D.IsLipschitzChartWith L e φ a b) (hopen : IsOpen D) (hconv : Convex ℝ D)
    (hbound : ∀ y ∈ ball (0 : E) b, |φ y| < a) {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) b) :
    D.HasUniqueInwardNormal (e.symm (normalGraphEmbedding φ y₀)) ↔ DifferentiableAt ℝ φ y₀ := by
  rw [(hc.convexOn_of_convex hconv hbound).differentiableAt_iff_existsUnique_subgradient
    isOpen_ball hy₀, hasUniqueInwardNormal_def]
  constructor
  · rintro ⟨n₀, hn₀, huniq⟩
    obtain ⟨g₀, hg₀, rfl⟩ :=
      (hc.isInwardSupportingNormal_iff_subgradient hopen hconv hbound hy₀ n₀).1 hn₀
    refine ⟨g₀, hg₀, fun g hg ↦ normalFromSlope_injective (e.linearIsometryEquiv.symm.injective
      (huniq _ ((hc.isInwardSupportingNormal_iff_subgradient hopen hconv hbound hy₀ _).2
        ⟨g, hg, rfl⟩)))⟩
  · rintro ⟨g₀, hg₀, huniq⟩
    refine ⟨e.linearIsometryEquiv.symm (normalFromSlope g₀),
      (hc.isInwardSupportingNormal_iff_subgradient hopen hconv hbound hy₀ _).2 ⟨g₀, hg₀, rfl⟩,
      fun n hn ↦ ?_⟩
    obtain ⟨g, hg, rfl⟩ :=
      (hc.isInwardSupportingNormal_iff_subgradient hopen hconv hbound hy₀ n).1 hn
    rw [huniq g hg]

/-- **Explicit inward unit normal formula in a convex chart.** At any differentiable tangential
parameter `y₀ ∈ ball 0 b`, the unique inward unit normal of `D` at
`e.symm (normalGraphEmbedding φ y₀)` equals
`e.linearIsometryEquiv.symm (normalFromSlope (gradient φ y₀))`. -/
theorem IsLipschitzChartWith.inwardUnitNormal_eq_of_differentiableAt [FiniteDimensional ℝ E]
    {D : Set F} {L : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : D.IsLipschitzChartWith L e φ a b) (hopen : IsOpen D) (hconv : Convex ℝ D)
    (hbound : ∀ y ∈ ball (0 : E) b, |φ y| < a) {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) b)
    (hd : DifferentiableAt ℝ φ y₀) :
    D.inwardUnitNormal (e.symm (normalGraphEmbedding φ y₀)) =
      e.linearIsometryEquiv.symm (normalFromSlope (gradient φ y₀)) := by
  classical
  refine inwardUnitNormal_eq_of_isInwardSupportingNormal
    ((hc.hasUniqueInwardNormal_iff_differentiableAt hopen hconv hbound hy₀).2 hd) ?_
  rw [hc.isInwardSupportingNormal_iff_subgradient hopen hconv hbound hy₀]
  refine ⟨gradient φ y₀, ?_, rfl⟩
  have hmem := gradient_mem_subdifferential_ite (hc.convexOn_of_convex hconv hbound)
    isOpen_ball hy₀ hd
  simpa only [innerₗ_apply_apply] using
    (mem_subdifferential_ite_iff (innerₗ E) (u := φ) hy₀).1 hmem

end ChartNormals

end Set

/-! ### 4. Global `ℋ^{d-1}`-a.e. `C¹` Regularity of Convex Boundaries -/

section CoordinateBridge

private def splitFirstCoord (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i ↦ x i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.fst (WithLp.ofLp p.snd))
  map_add' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (by ext i; rfl))
  map_smul' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (by ext i; rfl))
  left_inv x := by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  right_inv p := (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by ext i; simp))
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

private def finiteDimSplitEquiv (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] :
    F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ F - 1))) :=
  ((stdOrthonormalBasis ℝ F).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (Nat.sub_add_cancel (finrank_pos (R := ℝ) (M := F))).symm))).trans
    (splitFirstCoord (finrank ℝ F - 1))

end CoordinateBridge

namespace Convex

section GlobalRegularity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Existence of centered convex Lipschitz epigraph charts.** Every frontier point of an open
convex subset `D` of a nontrivial finite-dimensional real inner product space `F` admits a
centered `L`-Lipschitz boundary chart `(e, φ, a, b)` modeled on
`EuclideanSpace ℝ (Fin (finrank ℝ F - 1))` with `2 * L * b < a`, `ConvexOn ℝ (ball 0 b) φ`, and
`normalGraphEmbedding φ ⁻¹' normalCylinder a b = ball 0 b`. -/
theorem exists_convex_isLipschitzChartWith [Nontrivial F] {D : Set F}
    (hconv : Convex ℝ D) (hopen : IsOpen D) {x : F} (hx : x ∈ frontier D) :
    ∃ (L : ℝ≥0) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ F - 1))))
      (φ : EuclideanSpace ℝ (Fin (finrank ℝ F - 1)) → ℝ) (a b : ℝ),
      e x = 0 ∧ D.IsLipschitzChartWith L e φ a b ∧ 2 * (L : ℝ) * b < a ∧
        ConvexOn ℝ (ball 0 b) φ ∧
        normalGraphEmbedding φ ⁻¹' normalCylinder a b = ball 0 b := by
  have hLip := hconv.isLipschitzDomain_of_affineIsometryEquiv hopen
    (finiteDimSplitEquiv F).toAffineIsometryEquiv
  obtain ⟨L, hAt⟩ := (Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.1 hLip) x hx
  obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 hAt
  obtain ⟨b', -, hchart', hlt⟩ := hchart.exists_mono_radii_two_mul_lt
  have hbound : ∀ y ∈ ball 0 b', |φ y| < a := fun _ hy ↦ hchart'.abs_lt_of_two_mul_lt hlt hy
  exact ⟨L, e, φ, a, b', hex, hchart', hlt, hchart'.convexOn_of_convex hconv hbound,
    normalGraphEmbedding_preimage_eq_ball hbound⟩

/-- **Continuity of the inward unit normal on the convex regular boundary.** For every open convex
subset `D` of a finite-dimensional real inner product space, `D.inwardUnitNormal` is continuous on
`D.convexRegularBoundary`. -/
theorem continuousOn_inwardUnitNormal {D : Set F} (hconv : Convex ℝ D) (hopen : IsOpen D) :
    ContinuousOn D.inwardUnitNormal D.convexRegularBoundary := by
  by_cases hnt : Nontrivial F
  · intro x₀ hx₀
    obtain ⟨L, e, φ, a, b, hex₀, hchart, hlt, hφconv, -⟩ :=
      hconv.exists_convex_isLipschitzChartWith hopen hx₀.1
    have hbound : ∀ y ∈ ball 0 b, |φ y| < a := fun _ hy ↦ hchart.abs_lt_of_two_mul_lt hlt hy
    set W : Set F := e ⁻¹' normalCylinder a b
    have hW_nhds : W ∈ 𝓝 x₀ := hchart.toIsLipschitzChart.preimage_normalCylinder_mem_nhds hex₀
    have hgraph_eq : ∀ {x : F}, x ∈ frontier D → x ∈ W →
        e.symm (normalGraphEmbedding φ (e x).snd) = x := fun {x} hxF hxW ↦ by
      apply e.injective
      rw [e.apply_symm_apply]
      have hfst := hchart.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hxF hxW
      exact (WithLp.ext_iff 2).2 (Prod.ext (by simp [hfst]) (by simp))
    let S : Set (EuclideanSpace ℝ (Fin (finrank ℝ F - 1))) :=
      {y ∈ ball 0 b | DifferentiableAt ℝ φ y}
    let g : F → F := fun x ↦ e.linearIsometryEquiv.symm (normalFromSlope (gradient φ (e x).snd))
    have hmaps : MapsTo (fun x ↦ (e x).snd) (D.convexRegularBoundary ∩ W) S := by
      intro x ⟨⟨hxF, hxU⟩, hxW⟩
      have hys : (e x).snd ∈ ball 0 b := mem_ball_zero_iff.2 (mem_normalCylinder.1 hxW).2.2
      refine ⟨hys, ?_⟩
      rwa [← hchart.hasUniqueInwardNormal_iff_differentiableAt hopen hconv hbound hys,
        hgraph_eq hxF hxW]
    have hg_cont : ContinuousWithinAt g (D.convexRegularBoundary ∩ W) x₀ := by
      have hproj : ContinuousWithinAt (fun x ↦ (e x).snd) (D.convexRegularBoundary ∩ W) x₀ :=
        ((WithLp.continuous_snd _ _ _).comp e.continuous).continuousWithinAt
      have hgrad := hφconv.continuousOn_gradient_differentiable isOpen_ball _
        (hmaps ⟨hx₀, mem_of_mem_nhds hW_nhds⟩)
      exact (e.linearIsometryEquiv.symm.continuous.comp
        continuous_normalFromSlope).continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (g := gradient φ) (f := fun x ↦ (e x).snd) hgrad hproj hmaps)
    have hEqOn : EqOn D.inwardUnitNormal g (D.convexRegularBoundary ∩ W) := by
      intro x ⟨⟨hxF, hxU⟩, hxW⟩
      have hys : (e x).snd ∈ ball 0 b := mem_ball_zero_iff.2 (mem_normalCylinder.1 hxW).2.2
      simpa only [hgraph_eq hxF hxW] using
        hchart.inwardUnitNormal_eq_of_differentiableAt hopen hconv hbound hys
          (hmaps ⟨⟨hxF, hxU⟩, hxW⟩).2
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds hW_nhds)).1
      (hg_cont.congr hEqOn (hEqOn ⟨hx₀, mem_of_mem_nhds hW_nhds⟩))
  · have : Subsingleton F := not_nontrivial_iff_subsingleton.1 hnt
    exact fun _ hx₀ ↦ absurd hx₀.1 (by simp)

/-- **Singular boundary of a convex domain has `ℋ^{d-1}`-measure zero.** For every open convex
subset `D` of a finite-dimensional real inner product space `F`, the set of frontier points lacking
a unique inward unit normal has zero `(finrank ℝ F - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_frontier_sdiff_convexRegularBoundary_eq_zero
    [MeasurableSpace F] [BorelSpace F] {D : Set F} (hconv : Convex ℝ D) (hopen : IsOpen D) :
    μHE[finrank ℝ F - 1] (frontier D \ D.convexRegularBoundary) = 0 := by
  classical
  by_cases hnt : Nontrivial F
  · let E := EuclideanSpace ℝ (Fin (finrank ℝ F - 1))
    choose L e φ a b hex hchart hlt hφconv hpre using fun x : frontier D ↦
      hconv.exists_convex_isLipschitzChartWith hopen x.property
    obtain ⟨c, hcs, hc_cnt, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := frontier D)
      (f := fun x ↦ if hx : x ∈ frontier D then
        e ⟨x, hx⟩ ⁻¹' normalCylinder (a ⟨x, hx⟩) (b ⟨x, hx⟩) else ∅)
      fun x hx ↦ by
        simpa only [dite_eq_left hx] using mem_nhdsWithin_of_mem_nhds
          ((hchart ⟨x, hx⟩).toIsLipschitzChart.preimage_normalCylinder_mem_nhds (hex ⟨x, hx⟩))
    have hsub : frontier D \ D.convexRegularBoundary ⊆
        ⋃ x ∈ c, (frontier D \ D.convexRegularBoundary) ∩
          (if hx : x ∈ frontier D then
            e ⟨x, hx⟩ ⁻¹' normalCylinder (a ⟨x, hx⟩) (b ⟨x, hx⟩) else ∅) :=
      fun z hz ↦ let ⟨x, hxc, hzx⟩ := mem_iUnion₂.1 (hcov hz.1); mem_iUnion₂.2 ⟨x, hxc, hz, hzx⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff hc_cnt).2 fun x hxc ↦ ?_)
    have hx : x ∈ frontier D := hcs hxc
    simp only [dite_eq_left hx]
    set p : frontier D := ⟨x, hx⟩
    have hbound : ∀ y ∈ ball (0 : E) (b p), |φ p y| < a p :=
      fun _ hy ↦ (hchart p).abs_lt_of_two_mul_lt (hlt p) hy
    set bad : Set E := {y ∈ ball (0 : E) (b p) | ¬ DifferentiableAt ℝ (φ p) y}
    have hbad_vol : volume bad = 0 := by
      have hae := ae_iff.1 ((hφconv p).ae_differentiableAt_of_mem (μ := (volume : Measure E)))
      convert hae using 2; ext y; simp [bad]
    have hpatch_sub : (frontier D \ D.convexRegularBoundary) ∩
        (e p ⁻¹' normalCylinder (a p) (b p)) ⊆
        (fun y ↦ (e p).symm (normalGraphEmbedding (φ p) y)) '' bad := by
      intro z ⟨⟨hzF, hznot⟩, hzC⟩
      have hmem_im : z ∈ frontier D ∩ (e p) ⁻¹' normalCylinder (a p) (b p) := ⟨hzF, hzC⟩
      rw [← (hchart p).image_boundaryParametrization, hpre p] at hmem_im
      obtain ⟨y, hyb, rfl⟩ := hmem_im
      exact ⟨y, ⟨hyb, fun hd ↦ hznot ⟨hzF,
        ((hchart p).hasUniqueInwardNormal_iff_differentiableAt hopen hconv hbound hyb).2 hd⟩⟩, rfl⟩
    refine measure_mono_null hpatch_sub ?_
    simpa only [finrank_euclideanSpace_fin] using
      ((hchart p).euclideanHausdorffMeasure_image_boundaryParametrization_eq_zero_iff bad).2
        hbad_vol
  · have : Subsingleton F := not_nontrivial_iff_subsingleton.1 hnt
    simp

/-- **Almost-everywhere uniqueness of the inward unit normal on a convex boundary.** -/
theorem ae_restrict_frontier_hasUniqueInwardNormal [MeasurableSpace F] [BorelSpace F]
    {D : Set F} (hconv : Convex ℝ D) (hopen : IsOpen D) :
    ∀ᵐ x ∂((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier D)),
      D.HasUniqueInwardNormal x := by
  rw [ae_restrict_iff' isClosed_frontier.measurableSet, ae_iff]
  convert hconv.euclideanHausdorffMeasure_frontier_sdiff_convexRegularBoundary_eq_zero hopen
    using 2
  ext x
  simp only [mem_ofPred_eq, not_imp, Set.mem_sdiff, mem_convexRegularBoundary]
  tauto

/-- Specialization of singular-boundary nullity to `EuclideanSpace ℝ (Fin d)` with explicit
Hausdorff dimension `d - 1`. -/
theorem euclideanHausdorffMeasure_sdiff_convexRegularBoundary_eq_zero_fin
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ D) (hopen : IsOpen D) :
    μHE[d - 1] (frontier D \ D.convexRegularBoundary) = 0 := by
  simpa only [finrank_euclideanSpace_fin] using
    hconv.euclideanHausdorffMeasure_frontier_sdiff_convexRegularBoundary_eq_zero hopen

/-- **Local `C¹` convex epigraph charts on relatively open regular boundary sets.** If `D` is an
open convex subset of a nontrivial finite-dimensional real inner product space `F`, `W` is open,
and every point of `W ∩ frontier D` has a unique inward supporting normal, then every
`x ∈ W ∩ frontier D` admits a centered convex Lipschitz chart whose graph function is `C¹`
(`ContDiffOn ℝ 1`) on `ball 0 b`. -/
theorem exists_contDiffOn_one_isLipschitzChartWith [Nontrivial F] {D W : Set F}
    (hconv : Convex ℝ D) (hopen : IsOpen D) (hW : IsOpen W)
    (hreg : W ∩ frontier D ⊆ D.convexRegularBoundary) {x : F} (hx : x ∈ W ∩ frontier D) :
    ∃ (L : ℝ≥0) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ F - 1))))
      (φ : EuclideanSpace ℝ (Fin (finrank ℝ F - 1)) → ℝ) (a b : ℝ),
      e x = 0 ∧ D.IsLipschitzChartWith L e φ a b ∧
        ConvexOn ℝ (ball 0 b) φ ∧ ContDiffOn ℝ 1 φ (ball 0 b) := by
  obtain ⟨L, e, φ, a, b, hex, hchart, hlt, hφconv, -⟩ :=
    hconv.exists_convex_isLipschitzChartWith hopen hx.2
  have hbound : ∀ y ∈ ball 0 b, |φ y| < a := fun _ hy ↦ hchart.abs_lt_of_two_mul_lt hlt hy
  have h0_mem : (fun y ↦ e.symm (normalGraphEmbedding φ y)) 0 ∈ W := by
    have h0 : normalGraphEmbedding φ 0 = 0 :=
      (WithLp.ext_iff 2).2 (Prod.ext (by simp [hchart.apply_zero]) (by simp))
    dsimp only
    rw [h0, e.symm_apply_eq.2 hex.symm]
    exact hx.1
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1
    (hW.preimage hchart.lipschitzWith_boundaryParametrization.continuous) 0 h0_mem
  set b' : ℝ := min b r
  have hb' : 0 < b' := lt_min hchart.toIsLipschitzChart.radius_pos hr
  have hchart' : D.IsLipschitzChartWith L e φ a b' :=
    hchart.mono_radii hchart.toIsLipschitzChart.height_pos hb' le_rfl (min_le_left _ _)
  have hbound' : ∀ y ∈ ball 0 b', |φ y| < a :=
    fun y hy ↦ hbound y (ball_subset_ball (min_le_left _ _) hy)
  have hφconv' : ConvexOn ℝ (ball 0 b') φ :=
    hφconv.subset (ball_subset_ball (min_le_left _ _)) (convex_ball 0 b')
  have hdiff : DifferentiableOn ℝ φ (ball 0 b') := fun y hy ↦ by
    have hyW : e.symm (normalGraphEmbedding φ y) ∈ W :=
      hrW (ball_subset_ball (min_le_right _ _) hy)
    have hyF : e.symm (normalGraphEmbedding φ y) ∈ frontier D := by
      have hmem : y ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b' := by
        rwa [normalGraphEmbedding_preimage_eq_ball hbound']
      exact (hchart'.image_boundaryParametrization.subset ⟨y, hmem, rfl⟩).1
    exact ((hchart'.hasUniqueInwardNormal_iff_differentiableAt hopen hconv hbound' hy).1
      (hreg ⟨hyW, hyF⟩).2).differentiableWithinAt
  exact ⟨L, e, φ, a, b', hex, hchart', hφconv',
    hφconv'.contDiffOn_one_of_differentiableOn isOpen_ball isOpen_ball Subset.rfl hdiff⟩

end GlobalRegularity

end Convex

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace Set

section BallWitness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every boundary point `x` of the open unit ball `Metric.ball (0 : F) 1` has `-x` as its unique
inward supporting unit normal. -/
theorem hasUniqueInwardNormal_ball_one {x : F} (hx : x ∈ Metric.sphere (0 : F) 1) :
    (Metric.ball (0 : F) 1).HasUniqueInwardNormal x ∧
      (Metric.ball (0 : F) 1).IsInwardSupportingNormal x (-x) := by
  have hxnorm : ‖x‖ = 1 := by simpa using hx
  have hneg : (Metric.ball (0 : F) 1).IsInwardSupportingNormal x (-x) := by
    refine ⟨by simp [hxnorm], fun z hz ↦ ?_⟩
    have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hcs : inner ℝ x z ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
    rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hxnorm] at *
    linarith
  refine ⟨⟨-x, hneg, fun n hn ↦ ?_⟩, hneg⟩
  have hcl := ((isInwardSupportingNormal_iff_closure isOpen_ball x n).1 hn).2
  have hle := hcl (-n) (by
    rw [closure_ball (0 : F) one_ne_zero, mem_closedBall_zero_iff, norm_neg, hn.1])
  rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, hn.1] at hle
  have hsq : ‖n + x‖ ^ 2 ≤ 0 := by rw [norm_add_sq_real, hn.1, hxnorm]; linarith
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (by nlinarith [norm_nonneg (n + x)]))

/-- The canonical inward unit normal of the open unit ball at `x ∈ Metric.sphere 0 1` is `-x`. -/
theorem inwardUnitNormal_ball_one {x : F} (hx : x ∈ Metric.sphere (0 : F) 1) :
    (Metric.ball (0 : F) 1).inwardUnitNormal x = -x :=
  inwardUnitNormal_eq_of_isInwardSupportingNormal (hasUniqueInwardNormal_ball_one hx).1
    (hasUniqueInwardNormal_ball_one hx).2

/-- The convex regular boundary of the open unit ball `Metric.ball (0 : F) 1` is the entire unit
sphere `Metric.sphere (0 : F) 1`. -/
theorem convexRegularBoundary_ball_one :
    (Metric.ball (0 : F) 1).convexRegularBoundary = Metric.sphere (0 : F) 1 := by
  ext x
  rw [mem_convexRegularBoundary, frontier_ball (0 : F) one_ne_zero]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, (hasUniqueInwardNormal_ball_one hx).1⟩⟩

end BallWitness

section SquareWitness

/-- The open unit square `(0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def openUnitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}

@[simp]
theorem mem_openUnitSquare2 {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openUnitSquare2 ↔ 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 :=
  Iff.rfl

private lemma isOpen_openUnitSquare2 : IsOpen openUnitSquare2 := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj 1).continuous
  exact (isOpen_lt continuous_const hc0).inter
    ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)))

private lemma mem_closure_openUnitSquare2_edge {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    WithLp.toLp 2 ![a, (0 : ℝ)] ∈ closure openUnitSquare2 := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (1 / 4) (ε / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  set a' : ℝ := if a ≤ 1 / 2 then a + δ else a - δ
  have ha'_mem : 0 < a' ∧ a' < 1 := by
    dsimp only [a']
    split_ifs with h
    · exact ⟨by linarith [ha.1], by linarith [min_le_left (1 / 4 : ℝ) (ε / 4)]⟩
    · exact ⟨by linarith [min_le_left (1 / 4 : ℝ) (ε / 4)], by linarith [ha.2]⟩
  have ha'_diff : |a - a'| = δ := by dsimp only [a']; split_ifs <;> simp [abs_of_pos hδ0]
  refine ⟨WithLp.toLp 2 ![a', δ],
    ⟨ha'_mem.1, ha'_mem.2, hδ0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, ?_⟩
  rw [dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, ha'_diff, zero_sub, abs_neg, abs_of_pos hδ0]
  nlinarith [min_le_right (1 / 4 : ℝ) (ε / 4)]

/-- At the corner `0` of the open unit square in `ℝ²`, `0` belongs to the frontier yet fails
`HasUniqueInwardNormal` because both standard basis vectors are distinct inward supporting
normals. -/
theorem not_hasUniqueInwardNormal_openUnitSquare2_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier openUnitSquare2 ∧
      ¬ openUnitSquare2.HasUniqueInwardNormal 0 := by
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
    ext i; fin_cases i <;> simp
  have h0_fr : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier openUnitSquare2 := by
    rw [isOpen_openUnitSquare2.frontier_eq]
    exact ⟨h0_eq ▸ mem_closure_openUnitSquare2_edge ⟨le_rfl, by norm_num⟩, by simp⟩
  refine ⟨h0_fr, fun huniq ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : openUnitSquare2.IsInwardSupportingNormal 0 e₀ :=
    ⟨by simp [e₀], fun z hz ↦ by simpa [e₀, EuclideanSpace.inner_single_left] using hz.1⟩
  have he₁ : openUnitSquare2.IsInwardSupportingNormal 0 e₁ :=
    ⟨by simp [e₁], fun z hz ↦ by simpa [e₁, EuclideanSpace.inner_single_left] using hz.2.2.1⟩
  have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (huniq.unique he₀ he₁)
  simp [e₀, e₁] at h01

/-- At the edge midpoint `(1/2, 0)` of the open unit square in `ℝ²`, the boundary is regular with
unique inward unit normal `e₁ = (0, 1)`. -/
theorem hasUniqueInwardNormal_openUnitSquare2_midpoint :
    WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∈ openUnitSquare2.convexRegularBoundary ∧
      openUnitSquare2.inwardUnitNormal (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) =
        EuclideanSpace.single 1 1 := by
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hp_fr : p ∈ frontier openUnitSquare2 := by
    rw [isOpen_openUnitSquare2.frontier_eq]
    exact ⟨mem_closure_openUnitSquare2_edge ⟨by norm_num, by norm_num⟩, by simp [p]⟩
  have he₁ : openUnitSquare2.IsInwardSupportingNormal p e₁ :=
    ⟨by simp [e₁], fun z hz ↦ by simpa [e₁, p, EuclideanSpace.inner_single_left] using hz.2.2.1⟩
  have huniq : openUnitSquare2.HasUniqueInwardNormal p := by
    refine ⟨e₁, he₁, fun n hn ↦ ?_⟩
    have hcl := ((isInwardSupportingNormal_iff_closure isOpen_openUnitSquare2 p n).1 hn).2
    have h1 := hcl (WithLp.toLp 2 ![1, 0]) (mem_closure_openUnitSquare2_edge ⟨by norm_num, le_rfl⟩)
    have h0 := hcl (WithLp.toLp 2 ![0, 0]) (mem_closure_openUnitSquare2_edge ⟨le_rfl, by norm_num⟩)
    have hmid := hn.2 (WithLp.toLp 2 ![1 / 2, 1 / 2])
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1 h0 hmid
    simp only [p, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial] at h1 h0 hmid
    have hn0 : n 0 = 0 := by linarith
    have hnsq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq n
      rw [hn.1, one_pow, Fin.sum_univ_two] at this
      simpa only [Real.norm_eq_abs, sq_abs] using this.symm
    have hn1 : n 1 = 1 := by nlinarith
    ext i; fin_cases i <;> simp [e₁, hn0, hn1]
  exact ⟨⟨hp_fr, huniq⟩, inwardUnitNormal_eq_of_isInwardSupportingNormal huniq he₁⟩

end SquareWitness

end Set

/-- **Sharpness of differentiability at `x₀` in automatic gradient continuity.** The convex
function `abs : ℝ → ℝ` has gradient `1` on `(0, ∞)` and `-1` on `(-∞, 0)`, so `gradient abs` fails
to be continuous at `0`. -/
theorem not_continuousAt_gradient_abs_zero :
    ConvexOn ℝ (Set.univ : Set ℝ) (abs : ℝ → ℝ) ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧
      ¬ ContinuousAt (gradient (abs : ℝ → ℝ)) 0 := by
  have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  refine ⟨hconv, not_differentiableAt_abs_zero, fun hcont ↦ ?_⟩
  have hpos : ∀ x : ℝ, 0 < x → gradient (abs : ℝ → ℝ) x = 1 := fun x hx ↦ by
    have hd : HasDerivAt (abs : ℝ → ℝ) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ abs_of_pos ht)
    simp [gradient_eq_deriv, hd.deriv]
  have hneg : ∀ x : ℝ, x < 0 → gradient (abs : ℝ → ℝ) x = -1 := fun x hx ↦ by
    have hd : HasDerivAt (abs : ℝ → ℝ) (-1) x := (hasDerivAt_neg x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ abs_of_neg ht)
    simp [gradient_eq_deriv, hd.deriv]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
  have h1 := hball (x := δ / 2) (by
    rw [dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]; linarith)
  have h2 := hball (x := -(δ / 2)) (by
    rw [dist_zero_right, norm_neg, Real.norm_of_nonneg (half_pos hδ).le]; linarith)
  rw [hpos (δ / 2) (half_pos hδ), Real.dist_eq] at h1
  rw [hneg (-(δ / 2)) (neg_lt_zero.2 (half_pos hδ)), Real.dist_eq] at h2
  linarith [abs_lt.1 h1, abs_lt.1 h2]

end Witnesses

end
