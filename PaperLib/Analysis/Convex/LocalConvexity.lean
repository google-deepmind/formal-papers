/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Local Convexity, Piecewise Gluing, and Local Subdifferentials

Locally convex functions on open subsets of real normed spaces, local subdifferentials, one- and
multi-dimensional gluing principles, and extension of convexity from a convex subset across a
global convex minorant:

1. **Definitions and basic API**: `Convex.IsLocallyConvexOn`, `Convex.localSubdifferential`, and
   `Convex.localInnerSubdifferential`, with exact-subdifferential embeddings and gradient singleton
   bounds.
2. **One-dimensional gluing**: `Convex.convexOn_Icc_of_convexOn_Icc_split`,
   `Convex.convexOn_Icc_piecewise`, and `Convex.contDiffOn_one_Icc_piecewise` across matching
   one-sided derivatives, and `Convex.convexOn_Icc_of_convexOn_Icc_overlap` across overlapping
   closed intervals.
3. **Local-to-global convexity & local subgradient equivalence**:
   `Convex.convexOn_segment_of_isLocallyConvexOn`, `Convex.convexOn_of_isLocallyConvexOn`,
   `Convex.isLocallyConvexAt_iff_ball_nonempty_localSubdifferential`, and the Hilbert-space form
   `Convex.isLocallyConvexAt_iff_ball_nonempty_localInnerSubdifferential`.
4. **Differentiable union across a convex closure & minorant extension**:
   `Convex.isLocallyConvexOn_interior_union_closure` (with `ContDiffOn ℝ 1` form
   `Convex.isLocallyConvexOn_interior_union_closure_of_contDiffOn`) and
   `Convex.convexOn_univ_of_convexOn_of_minorant`.
5. **Non-vacuity and sharpness witnesses**: piecewise quadratic gluing on `ℝ`, radially truncated
   quadratic on `EuclideanSpace ℝ (Fin 2)` via `isLocallyConvexOn_interior_union_closure`, and
   counterexamples showing necessity of slope matching, strict overlap, and boundary
   differentiability.

## Main declarations

* `Convex.IsLocallyConvexOn`, `Convex.isLocallyConvexOn_def`, `Convex.isLocallyConvexOn_iff`,
  `Convex.IsLocallyConvexOn.exists_convexOn_ball`, `Convex.IsLocallyConvexOn.mono`,
  `Convex.isLocallyConvexOn_of_convexOn`.
* `Convex.localSubdifferential`, `Convex.mem_localSubdifferential_iff`,
  `Convex.subset_localSubdifferential`, `Convex.IsLocallyConvexOn.localSubdifferential_nonempty`.
* `Convex.localInnerSubdifferential`, `Convex.mem_localInnerSubdifferential_iff`,
  `Convex.innerSL_mem_localSubdifferential`, `Convex.subset_localInnerSubdifferential`,
  `Convex.localInnerSubdifferential_subset_singleton_gradient`.
* `Convex.convexOn_Icc_of_convexOn_Icc_split`, `Convex.convexOn_Icc_piecewise`,
  `Convex.contDiffOn_one_Icc_piecewise`, `Convex.convexOn_Icc_of_convexOn_Icc_overlap`.
* `Convex.convexOn_segment_of_isLocallyConvexOn`, `Convex.convexOn_of_isLocallyConvexOn`,
  `Convex.convexOn_ball_of_nonempty_localSubdifferential`,
  `Convex.isLocallyConvexAt_iff_ball_nonempty_localSubdifferential`,
  `Convex.isLocallyConvexOn_iff_nonempty_localSubdifferential`,
  `Convex.isLocallyConvexAt_iff_ball_nonempty_localInnerSubdifferential`.
* `Convex.isLocallyConvexOn_interior_union_closure`,
  `Convex.isLocallyConvexOn_interior_union_closure_of_contDiffOn`,
  `Convex.convexOn_univ_of_convexOn_of_minorant`.
* `Convex.convexOn_piecewiseSqRight_Icc`, `Convex.not_convexOn_negAbs_Icc`,
  `Convex.convexOn_normSubOnePosSq_fin_two`, `Convex.not_isLocallyConvexAt_negAbs_zero`.

## References

* Florian Behr, Georg Dolzmann, Klaus Hackl, Ghina Jezdan, *Analytical and numerical relaxation
  results for models in soil mechanics*, arXiv:2212.11783 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Convex

/-! ### 1. Local Convexity and Local Subdifferentials -/

section Defs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real function `f : E → ℝ` is locally convex on `Ω : Set E` if every `x ∈ Ω` admits an
open ball `Metric.ball x r ⊆ Ω` on which `f` is convex. -/
def IsLocallyConvexOn (Ω : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f

theorem isLocallyConvexOn_def (Ω : Set E) (f : E → ℝ) :
    IsLocallyConvexOn Ω f ↔
      ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f := Iff.rfl

theorem isLocallyConvexOn_iff {Ω : Set E} {f : E → ℝ} :
    IsLocallyConvexOn Ω f ↔
      ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f := Iff.rfl

/-- Extract a convex open ball around `x ∈ Ω` from `IsLocallyConvexOn Ω f`. -/
theorem IsLocallyConvexOn.exists_convexOn_ball {Ω : Set E} {f : E → ℝ}
    (h : IsLocallyConvexOn Ω f) {x : E} (hx : x ∈ Ω) :
    ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f :=
  h x hx

/-- Restricting local convexity to an open subset `U ⊆ Ω`. -/
theorem IsLocallyConvexOn.mono {U Ω : Set E} {f : E → ℝ}
    (h : IsLocallyConvexOn Ω f) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsLocallyConvexOn U f := by
  intro x hxU
  obtain ⟨r₁, hr₁, hball₁, hconv₁⟩ := h x (hsub hxU)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂, ?_⟩
  exact hconv₁.subset (Metric.ball_subset_ball (min_le_left _ _)) (convex_ball x (min r₁ r₂))

@[simp]
theorem isLocallyConvexOn_empty (f : E → ℝ) : IsLocallyConvexOn (∅ : Set E) f :=
  fun _ hx ↦ hx.elim

/-- Any function convex on an open set `Ω` is locally convex on `Ω`. -/
theorem isLocallyConvexOn_of_convexOn {Ω : Set E} {f : E → ℝ}
    (hΩ : IsOpen Ω) (hf : ConvexOn ℝ Ω f) : IsLocallyConvexOn Ω f := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨r, hr, hball, hf.subset hball (convex_ball x r)⟩

/-- Continuous dual local subdifferential `∂_loc f(x)` within `Ω`: continuous linear functionals `ℓ`
supporting `f` from below on some ball `Metric.ball x r ⊆ Ω`. -/
def localSubdifferential (f : E → ℝ) (Ω : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {ℓ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∀ y ∈ Metric.ball x r, f x + ℓ (y - x) ≤ f y}

theorem mem_localSubdifferential_iff {f : E → ℝ} {Ω : Set E} {x : E} {ℓ : StrongDual ℝ E} :
    ℓ ∈ localSubdifferential f Ω x ↔
      ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∀ y ∈ Metric.ball x r, f x + ℓ (y - x) ≤ f y :=
  Iff.rfl

/-- Every global continuous dual subgradient at `x ∈ Ω` lies in the local subdifferential when `Ω`
is open at `x`. -/
theorem subset_localSubdifferential {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip (fun y ↦ (f y : EReal)) x ⊆
      localSubdifferential f Ω x := by
  intro ℓ hℓ
  rw [TauCeti.mem_subdifferential_coe_iff] at hℓ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨r, hr, hball, fun y _ ↦ hℓ y⟩

/-- A continuous locally convex function has nonempty local subdifferential at every point
of `Ω`. -/
theorem IsLocallyConvexOn.localSubdifferential_nonempty {Ω : Set E} {f : E → ℝ}
    (hcont : ContinuousOn f Ω) (hloc : IsLocallyConvexOn Ω f) {x : E} (hx : x ∈ Ω) :
    (localSubdifferential f Ω x).Nonempty := by
  classical
  obtain ⟨r, hr, hball, hconv⟩ := hloc x hx
  have hx_ball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hx_int : x ∈ interior (Metric.ball x r) := by
    rwa [Metric.isOpen_ball.interior_eq]
  have hf_cont : ContinuousAt f x :=
    (hcont.continuousWithinAt hx).continuousAt
      (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hball)
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite hconv hx_int hf_cont
  rw [TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip hx_ball] at hℓ
  exact ⟨ℓ, r, hr, hball, fun y hy ↦ by simpa using hℓ y hy⟩

end Defs

section InnerSubdiff

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product local subdifferential `∂_loc f(x)` within `Ω`: vectors `v : E` satisfying
`f x + ⟪v, y - x⟫_ℝ ≤ f y` on some ball `Metric.ball x r ⊆ Ω`. -/
def localInnerSubdifferential (f : E → ℝ) (Ω : Set E) (x : E) : Set E :=
  {v | ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∀ y ∈ Metric.ball x r, f x + ⟪v, y - x⟫_ℝ ≤ f y}

theorem mem_localInnerSubdifferential_iff {f : E → ℝ} {Ω : Set E} {x v : E} :
    v ∈ localInnerSubdifferential f Ω x ↔
      ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∀ y ∈ Metric.ball x r, f x + ⟪v, y - x⟫_ℝ ≤ f y :=
  Iff.rfl

/-- Embedding an inner-product local subgradient `v` into `localSubdifferential` via
`innerSL ℝ v`. -/
theorem innerSL_mem_localSubdifferential {f : E → ℝ} {Ω : Set E} {x v : E}
    (hv : v ∈ localInnerSubdifferential f Ω x) :
    innerSL ℝ v ∈ localSubdifferential f Ω x := by
  obtain ⟨r, hr, hball, hsub⟩ := hv
  exact ⟨r, hr, hball, fun y hy ↦ by simpa only [innerSL_apply_apply] using hsub y hy⟩

/-- On a Hilbert space, `v` is an inner local subgradient iff `toDual ℝ E v` is a dual local
subgradient. -/
theorem mem_localInnerSubdifferential_iff_toDual_mem [CompleteSpace E]
    {f : E → ℝ} {Ω : Set E} {x v : E} :
    v ∈ localInnerSubdifferential f Ω x ↔
      InnerProductSpace.toDual ℝ E v ∈ localSubdifferential f Ω x := by
  simp only [mem_localInnerSubdifferential_iff, mem_localSubdifferential_iff,
    InnerProductSpace.toDual_apply_apply]

/-- Every global inner-product subgradient at `x ∈ Ω` belongs to `localInnerSubdifferential` when
`Ω` is open at `x`. -/
theorem subset_localInnerSubdifferential {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {x : E}
    (hx : x ∈ Ω) :
    TauCeti.subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x ⊆
      localInnerSubdifferential f Ω x := by
  intro v hv
  rw [TauCeti.mem_subdifferential_coe_iff] at hv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨r, hr, hball, fun y _ ↦ by simpa only [innerₗ_apply_apply, real_inner_comm] using hv y⟩

/-- If `f` has gradient `g` at `x`, then `localInnerSubdifferential f Ω x ⊆ {g}`. -/
theorem localInnerSubdifferential_subset_singleton_gradient [CompleteSpace E]
    {f : E → ℝ} {Ω : Set E} {x g : E} (hg : HasGradientAt f g x) :
    localInnerSubdifferential f Ω x ⊆ {g} := by
  intro v ⟨r, hr, _, hsub⟩
  rw [mem_singleton_iff]
  refine ext_inner_right ℝ fun u ↦ ?_
  by_cases hu : u = 0
  · simp [hu]
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) ⟪g, u⟫_ℝ 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
  have hderiv_v : ∀ t : ℝ, |t| < r / ‖u‖ → ⟪v, u⟫_ℝ * t ≤ f (x + t • u) - f x := by
    intro t ht
    have hball : x + t • u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ hnorm_pos).mp ht
    have h1 := hsub (x + t • u) hball
    rw [add_sub_cancel_left, real_inner_smul_right] at h1
    linarith
  have hle : ⟪v, u⟫_ℝ ≤ ⟪g, u⟫_ℝ := by
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ⟪v, u⟫_ℝ ≤ t⁻¹ • (f (x + (0 + t) • u) - f (x + (0 : ℝ) • u)) := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hr hnorm_pos)] with t ht
      rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht.1]
      exact hderiv_v t (by rw [abs_of_pos ht.1]; exact ht.2)
    exact ge_of_tendsto hline.tendsto_slope_zero_right hslope
  have hge : ⟪g, u⟫_ℝ ≤ ⟪v, u⟫_ℝ := by
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ⟪v, -u⟫_ℝ ≤ t⁻¹ • (f (x + (0 + t) • (-u)) - f (x + (0 : ℝ) • (-u))) := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hr hnorm_pos)] with t ht
      have ht_mem : x + (-t) • u ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos ht.1]
        exact (lt_div_iff₀ hnorm_pos).mp ht.2
      have h1 := hsub (x + (-t) • u) ht_mem
      rw [add_sub_cancel_left, real_inner_smul_right] at h1
      rw [zero_add, zero_smul, add_zero, smul_neg, ← neg_smul, smul_eq_mul, inv_mul_eq_div,
        le_div_iff₀ ht.1, inner_neg_right]
      linarith
    have hline_neg : HasDerivAt (fun t : ℝ ↦ f (x + t • (-u))) ⟪g, -u⟫_ℝ 0 := by
      have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (-u)) (-u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-u)).const_add x
      have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
    have hneg := ge_of_tendsto hline_neg.tendsto_slope_zero_right hslope
    simp only [inner_neg_right] at hneg
    linarith
  linarith

end InnerSubdiff

/-! ### 2. One-Dimensional Gluing Principles -/

section OneDimGluing

/-- **Gluing convex functions at an interior transition point**: if `f : ℝ → ℝ` is convex on
`[a, c]` and `[c, b]` (`a < c < b`) and its left derivative `m₁` at `c` is at most its right
derivative `m₂` at `c`, then `f` is convex on `[a, b]`. -/
theorem convexOn_Icc_of_convexOn_Icc_split {f : ℝ → ℝ} {a c b m₁ m₂ : ℝ}
    (hac : a < c) (hcb : c < b)
    (hl : ConvexOn ℝ (Icc a c) f) (hr : ConvexOn ℝ (Icc c b) f)
    (hl' : HasDerivWithinAt f m₁ (Icc a c) c)
    (hr' : HasDerivWithinAt f m₂ (Icc c b) c) (hm : m₁ ≤ m₂) :
    ConvexOn ℝ (Icc a b) f := by
  have hla : ∀ x ∈ Ico a c, (f c - f x) / (c - x) ≤ m₂ := fun x hx ↦ by
    have h := hl.slope_le_of_hasDerivWithinAt (Ico_subset_Icc_self hx)
      (right_mem_Icc.mpr hac.le) hx.2 hl'
    rw [slope_def_field] at h
    exact h.trans hm
  have hra : ∀ z ∈ Ioc c b, m₂ ≤ (f z - f c) / (z - c) := fun z hz ↦ by
    have h := hr.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr hcb.le)
      (Ioc_subset_Icc_self hz) hz.1 hr'
    rwa [slope_def_field] at h
  have avg : ∀ {u v w : ℝ}, u < v → v < w →
      (f w - f u) / (w - u) * (w - u) =
        (f v - f u) / (v - u) * (v - u) + (f w - f v) / (w - v) * (w - v) := by
    intro u v w huv hvw
    rw [div_mul_cancel₀ _ (sub_pos.mpr (huv.trans hvw)).ne',
      div_mul_cancel₀ _ (sub_pos.mpr huv).ne',
      div_mul_cancel₀ _ (sub_pos.mpr hvw).ne']
    ring
  refine convexOn_of_slope_mono_adjacent (convex_Icc a b) fun {x y z} hx hz hxy hyz ↦ ?_
  rcases le_or_gt z c with hzc | hcz
  · exact hl.slope_mono_adjacent ⟨hx.1, (hxy.trans hyz).le.trans hzc⟩
      ⟨hx.1.trans (hxy.trans hyz).le, hzc⟩ hxy hyz
  rcases le_or_gt c x with hcx | hxc
  · exact hr.slope_mono_adjacent ⟨hcx, (hxy.trans hyz).le.trans hz.2⟩
      ⟨hcx.trans (hxy.trans hyz).le, hz.2⟩ hxy hyz
  rcases lt_trichotomy y c with hyc | rfl | hcy
  · refine (hl.slope_mono_adjacent ⟨hx.1, hxc.le⟩ (right_mem_Icc.mpr hac.le) hxy hyc).trans ?_
    have h₁ := hla y ⟨hx.1.trans hxy.le, hyc⟩
    have h₂ := hra z ⟨hcz, hz.2⟩
    have h := avg hyc hcz
    refine le_of_mul_le_mul_right ?_ (sub_pos.mpr hyz)
    rw [h]
    linarith [mul_le_mul_of_nonneg_right (h₁.trans h₂) (sub_pos.mpr hcz).le]
  · exact (hla x ⟨hx.1, hxc⟩).trans (hra z ⟨hcz, hz.2⟩)
  · refine le_trans ?_
      (hr.slope_mono_adjacent (left_mem_Icc.mpr hcb.le) ⟨hcz.le, hz.2⟩ hcy hyz)
    have h₁ := hla x ⟨hx.1, hxc⟩
    have h₂ := hra y ⟨hcy, hyz.le.trans hz.2⟩
    have h := avg hxc hcy
    refine le_of_mul_le_mul_right ?_ (sub_pos.mpr hxy)
    rw [h]
    linarith [mul_le_mul_of_nonneg_right (h₁.trans h₂) (sub_pos.mpr hxc).le]

/-- Piecewise convex gluing of `f₁` on `[a, c]` and `f₂` on `[c, b]` agreeing at `c` with
`f₁'(c⁻) ≤ f₂'(c⁺)`. -/
theorem convexOn_Icc_piecewise {f₁ f₂ : ℝ → ℝ} {a c b m₁ m₂ : ℝ}
    (hac : a < c) (hcb : c < b)
    (h₁ : ConvexOn ℝ (Icc a c) f₁) (h₂ : ConvexOn ℝ (Icc c b) f₂)
    (hval : f₁ c = f₂ c)
    (hd₁ : HasDerivWithinAt f₁ m₁ (Icc a c) c)
    (hd₂ : HasDerivWithinAt f₂ m₂ (Icc c b) c) (hm : m₁ ≤ m₂) :
    ConvexOn ℝ (Icc a b) (fun x ↦ if x ≤ c then f₁ x else f₂ x) := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ c then f₁ x else f₂ x
  have hl : ConvexOn ℝ (Icc a c) f :=
    h₁.congr fun x hx ↦ by simp [f, hx.2]
  have hr : ConvexOn ℝ (Icc c b) f := by
    refine h₂.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hcx
    · simp [f, hval]
    · simp [f, not_le.mpr hcx]
  have hl' : HasDerivWithinAt f m₁ (Icc a c) c :=
    hd₁.congr (fun x hx ↦ by simp [f, hx.2]) (by simp [f])
  have hr' : HasDerivWithinAt f m₂ (Icc c b) c := by
    refine hd₂.congr (fun x hx ↦ ?_) (by simp [f, hval])
    rcases eq_or_lt_of_le hx.1 with rfl | hcx
    · simp [f, hval]
    · simp [f, not_le.mpr hcx]
  exact convexOn_Icc_of_convexOn_Icc_split hac hcb hl hr hl' hr' hm

/-- Piecewise `C¹` gluing of `f₁` on `[a, c]` and `f₂` on `[c, b]` agreeing in value and one-sided
derivative at `c`. -/
theorem contDiffOn_one_Icc_piecewise {f₁ f₂ : ℝ → ℝ} {a c b : ℝ}
    (hac : a < c) (hcb : c < b)
    (h₁ : ContDiffOn ℝ 1 f₁ (Icc a c)) (h₂ : ContDiffOn ℝ 1 f₂ (Icc c b))
    (hval : f₁ c = f₂ c)
    (hder : derivWithin f₁ (Icc a c) c = derivWithin f₂ (Icc c b) c) :
    ContDiffOn ℝ 1 (fun x ↦ if x ≤ c then f₁ x else f₂ x) (Icc a b) := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ c then f₁ x else f₂ x
  have hub : Icc a b = Icc a c ∪ Icc c b := (Icc_union_Icc_eq_Icc hac.le hcb.le).symm
  have hu₁ : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc hac
  have hu₂ : UniqueDiffOn ℝ (Icc c b) := uniqueDiffOn_Icc hcb
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc (hac.trans hcb)
  obtain ⟨hd₁_diff, hd₁_cont⟩ := (contDiffOn_one_iff_derivWithin hu₁).mp h₁
  obtain ⟨hd₂_diff, hd₂_cont⟩ := (contDiffOn_one_iff_derivWithin hu₂).mp h₂
  have hderiv_union :
      HasDerivWithinAt f (derivWithin f₁ (Icc a c) c) (Icc a b) c := by
    have hL : HasDerivWithinAt f (derivWithin f₁ (Icc a c) c) (Icc a c) c :=
      (hd₁_diff c (right_mem_Icc.mpr hac.le)).hasDerivWithinAt.congr
        (fun x hx ↦ by simp [f, hx.2]) (by simp [f])
    have hR : HasDerivWithinAt f (derivWithin f₁ (Icc a c) c) (Icc c b) c := by
      have h2 := (hd₂_diff c (left_mem_Icc.mpr hcb.le)).hasDerivWithinAt
      rw [← hder] at h2
      refine h2.congr (fun x hx ↦ ?_) (by simp [f, hval])
      rcases eq_or_lt_of_le hx.1 with rfl | hcx
      · simp [f, hval]
      · simp [f, not_le.mpr hcx]
    rw [hub]
    exact hL.union hR
  have hf_diff : DifferentiableOn ℝ f (Icc a b) := by
    intro x hx
    rcases lt_trichotomy x c with hxc | rfl | hcx
    · have hev : f =ᶠ[𝓝[Icc a b] x] f₁ := by
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hxc)] with y hy
        simp [f, hy.le]
      have hsub : Icc a c ∈ 𝓝[Icc a b] x := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hxc)]
          with y hy hyc
        exact ⟨hy.1, hyc.le⟩
      have hd₁x := DifferentiableWithinAt.mono_of_mem_nhdsWithin (hd₁_diff x ⟨hx.1, hxc.le⟩) hsub
      exact hd₁x.congr_of_eventuallyEq hev (by simp [f, hxc.le])
    · exact hderiv_union.differentiableWithinAt
    · have hev : f =ᶠ[𝓝[Icc a b] x] f₂ := by
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hcx)] with y hy
        simp [f, not_le.mpr hy]
      have hsub : Icc c b ∈ 𝓝[Icc a b] x := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hcx)]
          with y hy hyc
        exact ⟨hyc.le, hy.2⟩
      have hd₂x := DifferentiableWithinAt.mono_of_mem_nhdsWithin (hd₂_diff x ⟨hcx.le, hx.2⟩) hsub
      exact hd₂x.congr_of_eventuallyEq hev (by simp [f, not_le.mpr hcx])
  have hcont_left : ContinuousOn (derivWithin f (Icc a b)) (Icc a c) := by
    refine hd₁_cont.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.2 with hxc_eq | hxc
    · rw [hxc_eq]
      exact hderiv_union.derivWithin (hu c ⟨hac.le, hcb.le⟩)
    · have h1 := (hf_diff x ⟨hx.1, hxc.le.trans hcb.le⟩).hasDerivWithinAt
      have hev : f₁ =ᶠ[𝓝[Icc a c] x] f := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [f, hy.2]
      have hsub : HasDerivWithinAt f₁ (derivWithin f (Icc a b) x) (Icc a c) x :=
        ((h1.mono (Icc_subset_Icc_right hcb.le)).congr_of_eventuallyEq hev (by simp [f, hxc.le]))
      exact (hsub.derivWithin (hu₁ x hx)).symm
  have hcont_right : ContinuousOn (derivWithin f (Icc a b)) (Icc c b) := by
    refine hd₂_cont.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with hcx_eq | hcx
    · rw [← hcx_eq, ← hder]
      exact hderiv_union.derivWithin (hu c ⟨hac.le, hcb.le⟩)
    · have h2 := (hf_diff x ⟨hac.le.trans hcx.le, hx.2⟩).hasDerivWithinAt
      have hev : f₂ =ᶠ[𝓝[Icc c b] x] f := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hcy
        · simp [f, hval]
        · simp [f, not_le.mpr hcy]
      have hsub : HasDerivWithinAt f₂ (derivWithin f (Icc a b) x) (Icc c b) x :=
        ((h2.mono (Icc_subset_Icc_left hac.le)).congr_of_eventuallyEq hev
          (by simp [f, not_le.mpr hcx]))
      exact (hsub.derivWithin (hu₂ x hx)).symm
  have hcont_un : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    (hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc).mono hub.subset
  exact (contDiffOn_one_iff_derivWithin hu).mpr ⟨hf_diff, hcont_un⟩

/-- **Overlapping-interval convex gluing**: if `a₁ < b₁ < a₂ < b₂` and `f` is continuous on
`[a₁, b₂]` and convex on `[a₁, a₂]` and on `[b₁, b₂]`, then `f` is convex on `[a₁, b₂]`. -/
theorem convexOn_Icc_of_convexOn_Icc_overlap {f : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁b₁ : a₁ < b₁) (hb₁a₂ : b₁ < a₂) (ha₂b₂ : a₂ < b₂)
    (hcont : ContinuousOn f (Icc a₁ b₂))
    (h₁ : ConvexOn ℝ (Icc a₁ a₂) f) (h₂ : ConvexOn ℝ (Icc b₁ b₂) f) :
    ConvexOn ℝ (Icc a₁ b₂) f := by
  refine ⟨convex_Icc a₁ b₂, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have key : ∀ {x y : ℝ}, x ∈ Icc a₁ b₂ → y ∈ Icc a₁ b₂ → x ≤ y →
      ∀ t ∈ Icc (0 : ℝ) 1, f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * f y := by
    intro x y hx hy hxy t ht
    rcases le_or_gt y a₂ with hya₂ | ha₂y
    · have hy₁ : y ∈ Icc a₁ a₂ := ⟨hy.1, hya₂⟩
      have hx₁ : x ∈ Icc a₁ a₂ := ⟨hx.1, hxy.trans hya₂⟩
      simpa [smul_eq_mul] using h₁.2 hx₁ hy₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rcases le_or_gt b₁ x with hb₁x | hxb₁
    · have hx₂ : x ∈ Icc b₁ b₂ := ⟨hb₁x, hx.2⟩
      have hy₂ : y ∈ Icc b₁ b₂ := ⟨hb₁x.trans hxy, hy.2⟩
      simpa [smul_eq_mul] using h₂.2 hx₂ hy₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hxy_lt : x < y := hxb₁.trans (hb₁a₂.trans ha₂y)
    let L : ℝ → ℝ := fun u ↦ ((y - u) / (y - x)) * f x + ((u - x) / (y - x)) * f y
    let G : ℝ → ℝ := fun u ↦ f u - L u
    have hL_aff : ∀ p q α β : ℝ, α + β = 1 → L (α * p + β * q) = α * L p + β * L q := by
      intro p q α β hab
      have hne : y - x ≠ 0 := (sub_pos.mpr hxy_lt).ne'
      field_simp [hne]
      rw [show α = 1 - β by linarith]
      ring
    have hG_conv₁ : ConvexOn ℝ (Icc a₁ a₂) G := by
      refine ⟨convex_Icc a₁ a₂, fun p hp q hq α β hα hβ hab ↦ ?_⟩
      simp only [G, smul_eq_mul, hL_aff p q α β hab]
      have hf_ineq := h₁.2 hp hq hα hβ hab
      simp only [smul_eq_mul] at hf_ineq
      linarith
    have hG_conv₂ : ConvexOn ℝ (Icc b₁ b₂) G := by
      refine ⟨convex_Icc b₁ b₂, fun p hp q hq α β hα hβ hab ↦ ?_⟩
      simp only [G, smul_eq_mul, hL_aff p q α β hab]
      have hf_ineq := h₂.2 hp hq hα hβ hab
      simp only [smul_eq_mul] at hf_ineq
      linarith
    have hGx : G x = 0 := by
      have hne : y - x ≠ 0 := (sub_pos.mpr hxy_lt).ne'
      simp [G, L, div_self hne]
    have hGy : G y = 0 := by
      have hne : y - x ≠ 0 := (sub_pos.mpr hxy_lt).ne'
      simp [G, L, div_self hne]
    have hG_cont : ContinuousOn G (Icc x y) :=
      (hcont.mono (Icc_subset_Icc hx.1 hy.2)).sub (by fun_prop)
    obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, left_mem_Icc.mpr hxy⟩ hG_cont
    have hG_le_zero : G ((1 - t) * x + t * y) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hGu₀_pos : 0 < G u₀ := hpos.trans_le (hmax ⟨by nlinarith [ht.1, ht.2, hxy],
        by nlinarith [ht.1, ht.2, hxy]⟩)
      have hx_lt_u₀ : x < u₀ := lt_of_le_of_ne hu₀.1 fun h ↦ by linarith [h ▸ hGx]
      have hu₀_lt_y : u₀ < y := lt_of_le_of_ne hu₀.2 fun h ↦ by linarith [h ▸ hGy]
      rcases lt_or_ge u₀ a₂ with hu₀a₂ | ha₂u₀
      · have hxa₁ : x ∈ Icc a₁ a₂ := ⟨hx.1, (hxb₁.trans hb₁a₂).le⟩
        have ha₂_mem : a₂ ∈ Icc a₁ a₂ := ⟨(ha₁b₁.trans hb₁a₂).le, le_rfl⟩
        have ha₂_xy : a₂ ∈ Icc x y := ⟨(hxb₁.trans hb₁a₂).le, ha₂y.le⟩
        let β : ℝ := (u₀ - x) / (a₂ - x)
        have ha₂_sub_x : 0 < a₂ - x := by linarith
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) ha₂_sub_x.le
        have hα0 : 0 ≤ 1 - β :=
          sub_nonneg.mpr ((div_le_one ha₂_sub_x).mpr (sub_le_sub_right hu₀a₂.le x))
        have hα_pos : 0 < 1 - β :=
          sub_pos.mpr ((div_lt_one ha₂_sub_x).mpr (sub_lt_sub_right hu₀a₂ x))
        have hu₀_eq : u₀ = (1 - β) * x + β * a₂ := by
          dsimp only [β]; field_simp [ha₂_sub_x.ne']; ring
        have hcomb := hG_conv₁.2 hxa₁ ha₂_mem hα0 hβ0 (sub_add_cancel 1 β)
        simp only [smul_eq_mul, ← hu₀_eq, hGx, mul_zero, zero_add] at hcomb
        have hGa₂_le : G a₂ ≤ G u₀ := hmax ha₂_xy
        nlinarith
      · have hb₁_mem : b₁ ∈ Icc b₁ b₂ := ⟨le_rfl, (hb₁a₂.trans ha₂b₂).le⟩
        have hy_mem : y ∈ Icc b₁ b₂ := ⟨(hb₁a₂.trans ha₂y).le, hy.2⟩
        have hb₁_xy : b₁ ∈ Icc x y := ⟨hxb₁.le, (hb₁a₂.trans ha₂y).le⟩
        have hb₁_lt_u₀ : b₁ < u₀ := hb₁a₂.trans_le ha₂u₀
        let α : ℝ := (y - u₀) / (y - b₁)
        have hy_sub_b₁ : 0 < y - b₁ := by linarith
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hy_sub_b₁.le
        have hβ0 : 0 ≤ 1 - α :=
          sub_nonneg.mpr ((div_le_one hy_sub_b₁).mpr (sub_le_sub_left hb₁_lt_u₀.le y))
        have hβ_pos : 0 < 1 - α :=
          sub_pos.mpr ((div_lt_one hy_sub_b₁).mpr (sub_lt_sub_left hb₁_lt_u₀ y))
        have hu₀_eq : u₀ = α * b₁ + (1 - α) * y := by
          dsimp only [α]; field_simp [hy_sub_b₁.ne']; ring
        have hcomb := hG_conv₂.2 hb₁_mem hy_mem hα0 hβ0 (add_sub_cancel α 1)
        simp only [smul_eq_mul, ← hu₀_eq, hGy, mul_zero, add_zero] at hcomb
        have hGb₁_le : G b₁ ≤ G u₀ := hmax hb₁_xy
        nlinarith
    have hL_val : L ((1 - t) * x + t * y) = (1 - t) * f x + t * f y := by
      have hne : y - x ≠ 0 := (sub_pos.mpr hxy_lt).ne'
      simp only [L]
      field_simp [hne]
      ring
    linarith [hG_le_zero, hL_val]
  rcases le_total x y with hxy | hyx
  · rw [show u = 1 - v by linarith]
    simpa [smul_eq_mul] using key hx hy hxy v ⟨hv, by linarith⟩
  · have hswap := key hy hx hyx u ⟨hu, by linarith⟩
    rw [show 1 - u = v by linarith] at hswap
    simpa [smul_eq_mul, add_comm] using hswap

end OneDimGluing

/-! ### 3. Local-to-Global Convexity and Local Subgradient Equivalence -/

section LocalToGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lineMap_continuousOn_Icc {S : Set E} {f : E → ℝ} (hcont : ContinuousOn f S)
    {u v : E} (huv : segment ℝ u v ⊆ S) :
    ContinuousOn (fun t : ℝ ↦ f ((1 - t) • u + t • v)) (Icc 0 1) :=
  hcont.comp (by fun_prop) fun t ht ↦
    huv ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

private lemma lineMap_step_mem_ball {u v : E} (huv : u ≠ v) {t₀ r : ℝ} (hr : 0 < r) {s : ℝ}
    (hs : |s| ≤ r / (2 * ‖v - u‖)) :
    (1 - (t₀ + s)) • u + (t₀ + s) • v ∈ Metric.ball ((1 - t₀) • u + t₀ • v) r := by
  have hnorm : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huv))
  have hdiff : ((1 - (t₀ + s)) • u + (t₀ + s) • v) - ((1 - t₀) • u + t₀ • v) = s • (v - u) := by
    module
  rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
  calc |s| * ‖v - u‖ ≤ (r / (2 * ‖v - u‖)) * ‖v - u‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = r / 2 := by field_simp [hnorm.ne']
    _ < r := half_lt_self hr

/-- Shared segment extremum contradiction: if `φ(t) = f((1-t)u + tv) - ((1-t)fu + tfv)` is
continuous on `[0, 1]` and attains a strictly positive maximum `M` at `t₀ := sSup {t | φ t = M}`,
then around `x₀ = (1-t₀)u + t₀v` no ball admits a supporting affine minorant or convexity. -/
private lemma convex_segment_of_midpoint_bound {Ω : Set E} {f : E → ℝ}
    (hcont_seg : ∀ u v : E, segment ℝ u v ⊆ Ω →
      ContinuousOn (fun t : ℝ ↦ f ((1 - t) • u + t • v)) (Icc 0 1))
    (hmid : ∀ {u v : E}, u ≠ v → segment ℝ u v ⊆ Ω → ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∃ δ > 0, δ < t₀ ∧ δ < 1 - t₀ ∧
        2 * f ((1 - t₀) • u + t₀ • v) ≤
          f ((1 - (t₀ - δ)) • u + (t₀ - δ) • v) + f ((1 - (t₀ + δ)) • u + (t₀ + δ) • v))
    {u v : E} (huv : segment ℝ u v ⊆ Ω) :
    ∀ t ∈ Icc (0 : ℝ) 1, f ((1 - t) • u + t • v) ≤ (1 - t) * f u + t * f v := by
  intro t ht
  by_cases huv_eq : u = v
  · subst huv_eq
    have : (1 - t) • u + t • u = u := by rw [← add_smul]; simp
    rw [this]; nlinarith
  let φ : ℝ → ℝ := fun s ↦ f ((1 - s) • u + s • v) - ((1 - s) * f u + s * f v)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := (hcont_seg u v huv).sub (by fun_prop)
  obtain ⟨m_t, hm_t, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hφ_cont
  set M : ℝ := φ m_t
  by_contra hlt
  push Not at hlt
  have hφ_pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr hlt) (hmax ht)
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | φ s = M}
  have hS_ne : S.Nonempty := ⟨m_t, hm_t, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, fun s hs ↦ hs.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S :=
    (hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem hS_ne hS_bdd
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ by linarith [h ▸ hφ0, ht₀_mem.2]
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by linarith [h ▸ hφ1, ht₀_mem.2]
  obtain ⟨δ, hδ_pos, hδ_L, hδ_R, hmidpoint⟩ := hmid huv_eq huv t₀ ⟨ht₀_pos, ht₀_lt⟩
  have htL_mem : t₀ - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have htR_mem : t₀ + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hφ_mid : 2 * M ≤ φ (t₀ - δ) + φ (t₀ + δ) := by
    rw [← ht₀_mem.2]
    simp only [φ] at hmidpoint ⊢
    linarith
  have hφL_le : φ (t₀ - δ) ≤ M := hmax htL_mem
  have hφR_lt : φ (t₀ + δ) < M := by
    refine lt_of_le_of_ne (hmax htR_mem) fun heq ↦ ?_
    have hle : t₀ + δ ≤ t₀ := le_csSup hS_bdd ⟨htR_mem, heq⟩
    linarith
  linarith

/-- **Local convexity implies convexity along any segment contained in `Ω`**: if `f` is continuous
and locally convex on `Ω`, and `segment ℝ a b ⊆ Ω`, then `f` is convex on `segment ℝ a b`. -/
theorem convexOn_segment_of_isLocallyConvexOn {Ω : Set E} {f : E → ℝ}
    (hcont : ContinuousOn f Ω) (hloc : IsLocallyConvexOn Ω f)
    {a b : E} (hseg : segment ℝ a b ⊆ Ω) :
    ConvexOn ℝ (segment ℝ a b) f := by
  have hcont_seg : ∀ u v : E, segment ℝ u v ⊆ Ω →
      ContinuousOn (fun t : ℝ ↦ f ((1 - t) • u + t • v)) (Icc 0 1) :=
    fun u v huv ↦ lineMap_continuousOn_Icc hcont huv
  have hmid : ∀ {u v : E}, u ≠ v → segment ℝ u v ⊆ Ω → ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∃ δ > 0, δ < t₀ ∧ δ < 1 - t₀ ∧
        2 * f ((1 - t₀) • u + t₀ • v) ≤
          f ((1 - (t₀ - δ)) • u + (t₀ - δ) • v) + f ((1 - (t₀ + δ)) • u + (t₀ + δ) • v) := by
    intro u v huv huvΩ t₀ ht₀
    set x₀ : E := (1 - t₀) • u + t₀ • v
    have hx₀ : x₀ ∈ Ω :=
      huvΩ ⟨1 - t₀, t₀, sub_nonneg.mpr ht₀.2.le, ht₀.1.le, sub_add_cancel 1 t₀, rfl⟩
    obtain ⟨r, hr, _, hconv⟩ := hloc x₀ hx₀
    have hnorm : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huv))
    set δ : ℝ := min (min (t₀ / 2) ((1 - t₀) / 2)) (r / (2 * ‖v - u‖))
    have hδ : 0 < δ := lt_min (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2)))
      (div_pos hr (by positivity))
    have hδ_le : δ ≤ r / (2 * ‖v - u‖) := min_le_right _ _
    have hL := lineMap_step_mem_ball huv (t₀ := t₀) hr (by rwa [abs_neg, abs_of_pos hδ])
    have hR := lineMap_step_mem_ball huv (t₀ := t₀) hr (by rwa [abs_of_pos hδ])
    have hmid_eq : (1 / 2 : ℝ) • ((1 - (t₀ - δ)) • u + (t₀ - δ) • v) +
        (1 / 2 : ℝ) • ((1 - (t₀ + δ)) • u + (t₀ + δ) • v) = x₀ := by
      simp only [x₀]; module
    have hineq :=
      (hconv.2) hL hR (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hineq
    rw [sub_eq_add_neg]
    rw [← sub_eq_add_neg, hmid_eq] at hineq
    refine ⟨δ, hδ, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self ht₀.1)),
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr ht₀.2))),
      by linarith⟩
  refine ⟨convex_segment a b, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  have hxy : segment ℝ x y ⊆ Ω := ((convex_segment a b).segment_subset hx hy).trans hseg
  rw [show c = 1 - d by linarith]
  simpa [smul_eq_mul] using
    convex_segment_of_midpoint_bound hcont_seg hmid hxy d ⟨hd, by linarith⟩

/-- **Local convexity implies global convexity on a convex set**. -/
theorem convexOn_of_isLocallyConvexOn {Ω : Set E} {f : E → ℝ}
    (hconv : Convex ℝ Ω) (hcont : ContinuousOn f Ω) (hloc : IsLocallyConvexOn Ω f) :
    ConvexOn ℝ Ω f := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hseg : segment ℝ x y ⊆ Ω := hconv.segment_subset hx hy
  exact (convexOn_segment_of_isLocallyConvexOn hcont hloc hseg).2
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) ha hb hab

/-- **Ball convexity from local subgradients**: if `f` is continuous on `Metric.ball x r` and
admits a local subgradient in `Ω` at every point of `Metric.ball x r`, then `f` is convex on
`Metric.ball x r`. -/
theorem convexOn_ball_of_nonempty_localSubdifferential {Ω : Set E} {f : E → ℝ}
    {x : E} {r : ℝ} (hcont : ContinuousOn f (Metric.ball x r))
    (hsub : ∀ y ∈ Metric.ball x r, (localSubdifferential f Ω y).Nonempty) :
    ConvexOn ℝ (Metric.ball x r) f := by
  have hcont_seg : ∀ u v : E, segment ℝ u v ⊆ Metric.ball x r →
      ContinuousOn (fun t : ℝ ↦ f ((1 - t) • u + t • v)) (Icc 0 1) :=
    fun u v huv ↦ lineMap_continuousOn_Icc hcont huv
  have hmid : ∀ {u v : E}, u ≠ v → segment ℝ u v ⊆ Metric.ball x r → ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∃ δ > 0, δ < t₀ ∧ δ < 1 - t₀ ∧
        2 * f ((1 - t₀) • u + t₀ • v) ≤
          f ((1 - (t₀ - δ)) • u + (t₀ - δ) • v) + f ((1 - (t₀ + δ)) • u + (t₀ + δ) • v) := by
    intro u v huv huv_ball t₀ ht₀
    set y₀ : E := (1 - t₀) • u + t₀ • v
    have hy₀ : y₀ ∈ Metric.ball x r :=
      huv_ball ⟨1 - t₀, t₀, sub_nonneg.mpr ht₀.2.le, ht₀.1.le, sub_add_cancel 1 t₀, rfl⟩
    obtain ⟨ℓ, ρ, hρ, _, hℓ⟩ := hsub y₀ hy₀
    have hnorm : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huv))
    set δ : ℝ := min (min (t₀ / 2) ((1 - t₀) / 2)) (ρ / (2 * ‖v - u‖))
    have hδ : 0 < δ := lt_min (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2)))
      (div_pos hρ (by positivity))
    have hδ_le : δ ≤ ρ / (2 * ‖v - u‖) := min_le_right _ _
    have hL := hℓ _ (lineMap_step_mem_ball huv (t₀ := t₀) hρ (by rwa [abs_neg, abs_of_pos hδ]))
    have hR := hℓ _ (lineMap_step_mem_ball huv (t₀ := t₀) hρ (by rwa [abs_of_pos hδ]))
    have hdiffL : ((1 - (t₀ - δ)) • u + (t₀ - δ) • v) - y₀ = (-δ) • (v - u) := by
      simp only [y₀]; module
    have hdiffR : ((1 - (t₀ + δ)) • u + (t₀ + δ) • v) - y₀ = δ • (v - u) := by
      simp only [y₀]; module
    have hL' : f y₀ + ℓ (((1 - (t₀ - δ)) • u + (t₀ - δ) • v) - y₀) ≤
        f ((1 - (t₀ - δ)) • u + (t₀ - δ) • v) := by
      simpa [sub_eq_add_neg] using hL
    rw [hdiffL, map_smul, smul_eq_mul] at hL'
    rw [hdiffR, map_smul, smul_eq_mul] at hR
    refine ⟨δ, hδ, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self ht₀.1)),
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr ht₀.2))),
      by linarith⟩
  refine ⟨convex_ball x r, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have huv : segment ℝ u v ⊆ Metric.ball x r := (convex_ball x r).segment_subset hu hv
  rw [show a = 1 - b by linarith]
  simpa [smul_eq_mul] using
    convex_segment_of_midpoint_bound hcont_seg hmid huv b ⟨hb, by linarith⟩

/-- **Local convexity vs local subgradients**: `f` is convex on some ball `Metric.ball x r ⊆ Ω`
iff `∂_loc f(y)` is nonempty on some ball `Metric.ball x r ⊆ Ω`. -/
theorem isLocallyConvexAt_iff_ball_nonempty_localSubdifferential {Ω : Set E} {f : E → ℝ}
    (hcont : ContinuousOn f Ω) {x : E} :
    (∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f) ↔
      ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ y ∈ Metric.ball x r, (localSubdifferential f Ω y).Nonempty := by
  constructor
  · rintro ⟨r, hr, hball, hconv⟩
    refine ⟨r, hr, hball, fun y hy ↦ ?_⟩
    have hloc_ball := isLocallyConvexOn_of_convexOn Metric.isOpen_ball hconv
    obtain ⟨ℓ, ρ, hρ, hρ_sub, hℓ⟩ :=
      hloc_ball.localSubdifferential_nonempty (hcont.mono hball) hy
    exact ⟨ℓ, ρ, hρ, hρ_sub.trans hball, hℓ⟩
  · rintro ⟨r, hr, hball, hsub⟩
    exact ⟨r, hr, hball,
      convexOn_ball_of_nonempty_localSubdifferential (hcont.mono hball) hsub⟩

/-- Global open-set form: a continuous function on an open set `Ω` is locally convex on `Ω` iff
`localSubdifferential f Ω x` is nonempty at every `x ∈ Ω`. -/
theorem isLocallyConvexOn_iff_nonempty_localSubdifferential {Ω : Set E} {f : E → ℝ}
    (hΩ : IsOpen Ω) (hcont : ContinuousOn f Ω) :
    IsLocallyConvexOn Ω f ↔ ∀ x ∈ Ω, (localSubdifferential f Ω x).Nonempty := by
  refine ⟨fun hloc x hx ↦ hloc.localSubdifferential_nonempty hcont hx, fun hsub x hx ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact (isLocallyConvexAt_iff_ball_nonempty_localSubdifferential hcont).mpr
    ⟨r, hr, hball, fun y hy ↦ hsub y (hball hy)⟩

/-- Inner-product local subdifferential characterization on a real Hilbert space. -/
theorem isLocallyConvexAt_iff_ball_nonempty_localInnerSubdifferential {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set F} {f : F → ℝ} (hcont : ContinuousOn f Ω) {x : F} :
    (∃ r > 0, Metric.ball x r ⊆ Ω ∧ ConvexOn ℝ (Metric.ball x r) f) ↔
      ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ y ∈ Metric.ball x r, (localInnerSubdifferential f Ω y).Nonempty := by
  rw [isLocallyConvexAt_iff_ball_nonempty_localSubdifferential hcont]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun y _ ↦ ?_
  constructor
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨(InnerProductSpace.toDual ℝ F).symm ℓ,
      (mem_localInnerSubdifferential_iff_toDual_mem.mpr (by simpa using hℓ))⟩
  · rintro ⟨v, hv⟩
    exact ⟨InnerProductSpace.toDual ℝ F v, mem_localInnerSubdifferential_iff_toDual_mem.mp hv⟩

end LocalToGlobal

/-! ### 4. Differentiable Union Across a Convex Closure & Minorant Extension -/

section UnionAndMinorant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Differentiable union across a convex closure**: if `B` and `C` are open sets with `C` convex,
`f` is locally convex on `B ∪ C`, and `f` is continuous and differentiable on
`Ω := interior (B ∪ closure C)`, then `f` is locally convex on `Ω`. -/
theorem isLocallyConvexOn_interior_union_closure {B C : Set E} {f : E → ℝ}
    (hB : IsOpen B) (hC : IsOpen C) (hCconv : Convex ℝ C)
    (hcont : ContinuousOn f (interior (B ∪ closure C)))
    (hloc : IsLocallyConvexOn (B ∪ C) f)
    (hdiff : ∀ x ∈ interior (B ∪ closure C), DifferentiableAt ℝ f x) :
    IsLocallyConvexOn (interior (B ∪ closure C)) f := by
  let Ω : Set E := interior (B ∪ closure C)
  have hΩ_open : IsOpen Ω := isOpen_interior
  refine (isLocallyConvexOn_iff_nonempty_localSubdifferential hΩ_open hcont).mpr fun y hy ↦ ?_
  by_cases hyBC : y ∈ B ∪ C
  · have hBC_sub : B ∪ C ⊆ Ω :=
      interior_maximal (union_subset_union_right B subset_closure) (hB.union hC)
    obtain ⟨ℓ, r, hr, hball, hℓ⟩ :=
      (hloc.localSubdifferential_nonempty (hcont.mono hBC_sub) hyBC)
    exact ⟨ℓ, r, hr, hball.trans hBC_sub, hℓ⟩
  · have hy_clC : y ∈ closure C := by
      rcases interior_subset hy with hyB | hyC
      · exact False.elim (hyBC (Or.inl hyB))
      · exact hyC
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ_open y hy
    set r : ℝ := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hball : Metric.ball y r ⊆ Ω :=
      (Metric.ball_subset_ball (by change r₀ / 2 ≤ r₀; linarith)).trans hball₀
    have hcl_ball : Metric.closedBall y r ⊆ Ω :=
      (Metric.closedBall_subset_ball (by change r₀ / 2 < r₀; linarith)).trans hball₀
    let D : Set E := Metric.ball y r ∩ C
    have hD_conv_f : ConvexOn ℝ D f :=
      convexOn_of_isLocallyConvexOn ((convex_ball y r).inter hCconv)
        (hcont.mono (inter_subset_left.trans hball))
        (hloc.mono (Metric.isOpen_ball.inter hC) (inter_subset_right.trans subset_union_right))
    have hclD_sub_Ω : closure D ⊆ Ω :=
      (closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall).trans hcl_ball
    have hclD_conv_f : ConvexOn ℝ (closure D) f :=
      ConvexOn.closure_of_continuousOn hD_conv_f (hcont.mono hclD_sub_Ω)
    have hball_clC_sub : Metric.ball y r ∩ closure C ⊆ closure D := by
      intro u ⟨hu_ball, hu_cl⟩
      rw [mem_closure_iff_nhds]
      intro U hU
      have hU' : U ∩ Metric.ball y r ∈ 𝓝 u :=
        Filter.inter_mem hU (Metric.isOpen_ball.mem_nhds hu_ball)
      obtain ⟨w, ⟨hwU, hw_ball⟩, hwC⟩ := mem_closure_iff_nhds.mp hu_cl _ hU'
      exact ⟨w, hwU, hw_ball, hwC⟩
    have hclC_ball_conv : ConvexOn ℝ (Metric.ball y r ∩ closure C) f :=
      hclD_conv_f.subset hball_clC_sub ((convex_ball y r).inter hCconv.closure)
    refine ⟨fderiv ℝ f y, r, hr, hball, fun z hz ↦ ?_⟩
    by_cases hzy : z = y
    · subst hzy; simp
    let γ : ℝ → E := fun t ↦ y + t • (z - y)
    let φ : ℝ → ℝ := fun t ↦ f (γ t)
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball y r := by
      intro t ht
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hz_dist : ‖z - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz_dist
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      hcont.comp (by fun_prop) fun t ht ↦ hball (hγ_ball t ht)
    let K : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure C}
    have hK_ne : K.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, by simpa [γ] using hy_clC⟩
    have hK_bdd : BddAbove K := ⟨1, fun t ht ↦ ht.1.2⟩
    have hK_closed : IsClosed K := isClosed_Icc.inter (isClosed_closure.preimage (by fun_prop))
    set t₀ : ℝ := sSup K
    have ht₀_mem : t₀ ∈ K := hK_closed.csSup_mem hK_ne hK_bdd
    have hγ_clC : ∀ t ∈ Icc 0 t₀, γ t ∈ closure C := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | htt₀
      · exact ht₀_mem.2
      have ht₀_pos : 0 < t₀ := ht.1.trans_lt htt₀
      let α : ℝ := t / t₀
      have hα_mul : t₀ * α = t := mul_div_cancel₀ t ht₀_pos.ne'
      have hconv_pt : γ t = (1 - α) • y + α • γ t₀ := by
        simp only [γ]
        calc y + t • (z - y) = y + (α * t₀) • (z - y) := by rw [mul_comm, hα_mul]
          _ = (1 - α) • y + α • (y + t₀ • (z - y)) := by module
      rw [hconv_pt]
      exact hCconv.closure hy_clC ht₀_mem.2 (sub_nonneg.mpr ((div_le_one ht₀_pos).mpr ht.2))
        (div_nonneg ht.1 ht₀_pos.le) (sub_add_cancel 1 α)
    have hφ_left : ConvexOn ℝ (Icc 0 t₀) φ := by
      refine ⟨convex_Icc 0 t₀, fun s hs t ht a b ha hb hab ↦ ?_⟩
      have hcomb_eq : γ (a • s + b • t) = a • γ s + b • γ t := by
        simp only [γ, smul_eq_mul]; rw [show a = 1 - b by linarith]; module
      simp only [φ, hcomb_eq]
      exact hclC_ball_conv.2 ⟨hγ_ball s ⟨hs.1, hs.2.trans ht₀_mem.1.2⟩, hγ_clC s hs⟩
        ⟨hγ_ball t ⟨ht.1, ht.2.trans ht₀_mem.1.2⟩, hγ_clC t ht⟩ ha hb hab
    have hφ_conv01 : ConvexOn ℝ (Icc 0 1) φ := by
      rcases eq_or_lt_of_le ht₀_mem.1.2 with ht₀1 | ht₀_lt
      · simpa [ht₀1] using hφ_left
      have hIoo_sub_B : ∀ t ∈ Ioo t₀ 1, γ t ∈ B := fun t ht ↦ by
        have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩
        rcases interior_subset (hball (hγ_ball t ht1)) with hB_mem | hcl_mem
        · exact hB_mem
        · exact absurd (le_csSup hK_bdd ⟨ht1, hcl_mem⟩) (not_le.mpr ht.1)
      have hφ_loc : IsLocallyConvexOn (Ioo t₀ 1) φ := by
        intro t ht
        obtain ⟨ρ', hρ', _, hconv'⟩ :=
          (hloc.mono hB subset_union_left).exists_convexOn_ball (hIoo_sub_B t ht)
        have hnorm_zy : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
        set δ : ℝ := min (min (t - t₀) (1 - t)) (ρ' / ‖z - y‖)
        have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
          (div_pos hρ' hnorm_zy)
        have hγ_sub : ∀ s ∈ Metric.ball t δ, γ s ∈ Metric.ball (γ t) ρ' := fun s hs ↦ by
          have hdiff : γ s - γ t = (s - t) • (z - y) := by simp only [γ]; module
          rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
          have hs_d : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
          calc |s - t| * ‖z - y‖ < δ * ‖z - y‖ := mul_lt_mul_of_pos_right hs_d hnorm_zy
            _ ≤ (ρ' / ‖z - y‖) * ‖z - y‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_zy.le
            _ = ρ' := div_mul_cancel₀ _ hnorm_zy.ne'
        refine ⟨δ, hδ, fun s hs ↦ ?_, ⟨convex_ball t δ, fun u hu v hv a b ha hb hab ↦ ?_⟩⟩
        · rw [Real.ball_eq_Ioo] at hs
          have h1 : δ ≤ t - t₀ := (min_le_left _ _).trans (min_le_left _ _)
          have h2 : δ ≤ 1 - t := (min_le_left _ _).trans (min_le_right _ _)
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · have hcomb_eq : γ (a • u + b • v) = a • γ u + b • γ v := by
            simp only [γ, smul_eq_mul]; rw [show a = 1 - b by linarith]; module
          simp only [φ, hcomb_eq]
          exact hconv'.2 (hγ_sub u hu) (hγ_sub v hv) ha hb hab
      have hφ_Ioo_cont : ContinuousOn φ (Ioo t₀ 1) :=
        hφ_cont.mono fun t ht ↦ ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩
      have hφ_right : ConvexOn ℝ (Icc t₀ 1) φ := by
        rw [← closure_Ioo ht₀_lt.ne]
        exact ConvexOn.closure_of_continuousOn
          (convexOn_of_isLocallyConvexOn (convex_Ioo t₀ 1) hφ_Ioo_cont hφ_loc)
          (by rw [closure_Ioo ht₀_lt.ne]; exact hφ_cont.mono (Icc_subset_Icc_left ht₀_mem.1.1))
      rcases eq_or_lt_of_le ht₀_mem.1.1 with ht₀0 | ht₀_pos
      · simpa [ht₀0] using hφ_right
      · have hγ_deriv : HasDerivAt γ (z - y) t₀ := by
          have h := ((hasDerivAt_id t₀).smul_const (z - y)).const_add y
          simpa [γ] using h
        have hdiff_t₀ : HasDerivAt φ ((fderiv ℝ f (γ t₀)) (z - y)) t₀ :=
          HasFDerivAt.comp_hasDerivAt t₀
            (hdiff (γ t₀) (hball (hγ_ball t₀ ht₀_mem.1))).hasFDerivAt hγ_deriv
        exact convexOn_Icc_of_convexOn_Icc_split ht₀_pos ht₀_lt hφ_left hφ_right
          hdiff_t₀.hasDerivWithinAt hdiff_t₀.hasDerivWithinAt le_rfl
    have hγ_deriv0 : HasDerivAt γ (z - y) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
      simpa [γ] using h
    have hy_eq : γ 0 = y := by simp [γ]
    have hf0 : HasFDerivAt f (fderiv ℝ f y) (γ 0) := by
      rw [hy_eq]; exact (hdiff y hy).hasFDerivAt
    have hdiff0 : HasDerivAt φ ((fderiv ℝ f y) (z - y)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hf0 hγ_deriv0
    have hslope := hφ_conv01.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one hdiff0.hasDerivWithinAt
    rw [slope_def_field] at hslope
    simp only [φ, γ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
    linarith

/-- Corollary of `isLocallyConvexOn_interior_union_closure` using `ContDiffOn ℝ 1` and global
continuity. -/
theorem isLocallyConvexOn_interior_union_closure_of_contDiffOn {B C : Set E} {f : E → ℝ}
    (hB : IsOpen B) (hC : IsOpen C) (hCconv : Convex ℝ C)
    (hcont : Continuous f) (hloc : IsLocallyConvexOn (B ∪ C) f)
    (hc1 : ContDiffOn ℝ 1 f (interior (B ∪ closure C))) :
    IsLocallyConvexOn (interior (B ∪ closure C)) f :=
  isLocallyConvexOn_interior_union_closure hB hC hCconv hcont.continuousOn hloc
    fun x hx ↦ (hc1.differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_interior.mem_nhds hx)

private lemma minorant_left_endpoint_bound {φ ψ : ℝ → ℝ} {S : Set ℝ} {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hbS : b ∈ S)
    (hφ_cont : Continuous φ) (hψ_conv : ConvexOn ℝ univ ψ)
    (hle : ∀ t, ψ t ≤ φ t) (heq : ∀ t ∉ S, ψ t = φ t) :
    let t₀ := sInf (S ∩ Icc 0 1)
    φ t₀ ≤ (1 - t₀) * φ 0 + t₀ * φ 1 := by
  intro t₀
  let I : Set ℝ := S ∩ Icc 0 1
  have hbI : b ∈ I := ⟨hbS, hb.1.le, hb.2.le⟩
  have hI_ne : I.Nonempty := ⟨b, hbI⟩
  have ht₀_ge : 0 ≤ t₀ := le_csInf hI_ne fun t ht ↦ ht.2.1
  have ht₀_le : t₀ ≤ b := csInf_le ⟨0, fun t ht ↦ ht.2.1⟩ hbI
  by_cases h0 : 0 ∈ S
  · have ht₀0 : t₀ = 0 :=
      le_antisymm (csInf_le ⟨0, fun t ht ↦ ht.2.1⟩ ⟨h0, le_rfl, zero_le_one⟩) ht₀_ge
    simp [ht₀0]
  · by_cases ht₀0 : t₀ = 0
    · simp [ht₀0]
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge (Ne.symm ht₀0)
      have hψ_cont : Continuous ψ := continuousOn_univ.mp (hψ_conv.continuousOn isOpen_univ)
      have hI_bdd : BddBelow I := ⟨0, fun t ht ↦ ht.2.1⟩
      have h_eq_Ico : Set.EqOn φ ψ (Ico 0 t₀) := fun s hs ↦ by
        have hs_not : s ∉ S := fun hsS ↦ by
          have hsI : s ∈ I := ⟨hsS, hs.1, hs.2.le.trans (ht₀_le.trans hb.2.le)⟩
          exact not_lt_of_ge (csInf_le hI_bdd hsI) hs.2
        exact (heq s hs_not).symm
      have hφ_lim : Filter.Tendsto ψ (𝓝[Ico 0 t₀] t₀) (𝓝 (φ t₀)) :=
        hφ_cont.continuousWithinAt.tendsto.congr'
          (eventually_nhdsWithin_of_forall fun s hs ↦ h_eq_Ico hs)
      have hψ_lim := (hψ_cont.continuousWithinAt (s := Ico 0 t₀) (x := t₀)).tendsto
      have : (𝓝[Ico 0 t₀] t₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀_pos.ne]
        exact right_mem_Icc.mpr ht₀_pos.le
      have hφ_eq_ψ : φ t₀ = ψ t₀ := tendsto_nhds_unique hφ_lim hψ_lim
      have h1t : 0 ≤ 1 - t₀ := sub_nonneg.mpr (ht₀_le.trans hb.2.le)
      calc φ t₀ = ψ t₀ := hφ_eq_ψ
        _ ≤ (1 - t₀) * ψ 0 + t₀ * ψ 1 := by
            simpa [smul_eq_mul] using
              hψ_conv.2 (mem_univ 0) (mem_univ 1) h1t ht₀_ge (sub_add_cancel 1 t₀)
        _ ≤ (1 - t₀) * φ 0 + t₀ * φ 1 := by
            have h0le := hle 0
            have h1le := hle 1
            nlinarith

/-- **Extension of convexity via a global convex minorant**: if `Ω : Set E` is convex, `f : E → ℝ`
is continuous and convex on `Ω`, and `g : E → ℝ` is convex on `Set.univ` with `g ≤ f` everywhere
and `g = f` outside `Ω`, then `f` is convex on `Set.univ`. -/
theorem convexOn_univ_of_convexOn_of_minorant {Ω : Set E} {f g : E → ℝ}
    (hΩ : Convex ℝ Ω) (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Ω f)
    (hg_conv : ConvexOn ℝ univ g) (hle : ∀ x, g x ≤ f x) (heq : ∀ x ∉ Ω, g x = f x) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb_lt : b < 1 := by linarith
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  let ψ : ℝ → ℝ := fun t ↦ g (γ t)
  by_cases hp : γ b ∉ Ω
  · have h_fg : φ b = ψ b := (heq _ hp).symm
    calc φ b = ψ b := h_fg
      _ ≤ (1 - b) * g x + b * g y := hg_conv.2 (mem_univ x) (mem_univ y) ha hb_pos.le hab
      _ ≤ (1 - b) * f x + b * f y := by gcongr <;> exact hle _
  push Not at hp
  have hφ_cont : Continuous φ := hf_cont.comp (by fun_prop)
  have hψ_conv : ConvexOn ℝ univ ψ :=
    (hg_conv.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)).congr fun t _ ↦ by
      simp [ψ, γ, AffineMap.lineMap_apply_module]
  let S : Set ℝ := {t : ℝ | γ t ∈ Ω}
  have hS_eq : S = (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) ⁻¹' Ω := by
    ext t
    have hpt : γ t = (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) t := by
      simp [γ, AffineMap.lineMap_apply_module]
    simp [S, hpt]
  have hS_conv : Convex ℝ S :=
    hS_eq ▸ Convex.affine_preimage (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) hΩ
  let I : Set ℝ := S ∩ Icc 0 1
  have hI_conv : Convex ℝ I := hS_conv.inter (convex_Icc 0 1)
  have hI_ne : I.Nonempty := ⟨b, hp, hb_pos.le, hb_lt.le⟩
  set t₀ : ℝ := sInf I
  set t₁ : ℝ := sSup I
  have ht₀_le : t₀ ≤ b := csInf_le ⟨0, fun t ht ↦ ht.2.1⟩ ⟨hp, hb_pos.le, hb_lt.le⟩
  have ht₁_ge : b ≤ t₁ := le_csSup ⟨1, fun t ht ↦ ht.2.2⟩ ⟨hp, hb_pos.le, hb_lt.le⟩
  have h_end₀ : φ t₀ ≤ (1 - t₀) * φ 0 + t₀ * φ 1 :=
    minorant_left_endpoint_bound ⟨hb_pos, hb_lt⟩ hp hφ_cont hψ_conv (fun t ↦ hle _)
      (fun t ht ↦ heq _ ht)
  have h_end₁ : φ t₁ ≤ (1 - t₁) * φ 0 + t₁ * φ 1 := by
    let φ' : ℝ → ℝ := fun t ↦ φ (1 - t)
    let ψ' : ℝ → ℝ := fun t ↦ ψ (1 - t)
    let S' : Set ℝ := {t : ℝ | 1 - t ∈ S}
    have hψ'_conv : ConvexOn ℝ univ ψ' :=
      (hψ_conv.comp_affineMap (AffineMap.lineMap (1 : ℝ) 0 : ℝ →ᵃ[ℝ] ℝ)).congr fun t _ ↦ by
        simp [ψ', AffineMap.lineMap_apply_module]
    have hb'_mem : 1 - b ∈ S' := by simpa [S', S] using hp
    have hφ'_cont : Continuous φ' := hφ_cont.comp (by fun_prop)
    have h_flip := minorant_left_endpoint_bound (S := S') ⟨sub_pos.mpr hb_lt, by linarith⟩
      hb'_mem hφ'_cont hψ'_conv (fun t ↦ hle _)
      (fun t ht ↦ heq _ (by simpa [S', S] using ht))
    have h_sInf_flip : sInf (S' ∩ Icc 0 1) = 1 - t₁ := by
      have hI'_eq : S' ∩ Icc 0 1 = (fun t ↦ 1 - t) '' I := by
        ext s; constructor
        · rintro ⟨hsS', hs0, hs1⟩
          exact ⟨1 - s, ⟨hsS', by linarith, by linarith⟩, by ring⟩
        · rintro ⟨t, ⟨htS, ht0, ht1⟩, rfl⟩
          exact ⟨by simpa [S'] using htS, by linarith, by linarith⟩
      have hI_bdd : BddAbove I := ⟨1, fun s hs ↦ hs.2.2⟩
      have hbdd_flip : BddBelow ((fun t ↦ 1 - t) '' I) :=
        ⟨0, by rintro _ ⟨t, ht, rfl⟩; linarith [ht.2.2]⟩
      rw [hI'_eq]
      refine le_antisymm ?_ (le_csInf (hI_ne.image _) ?_)
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨u, huI, hu_gt⟩ := exists_lt_of_lt_csSup hI_ne (sub_lt_self t₁ hε)
        have hle_u : sInf ((fun t ↦ 1 - t) '' I) ≤ 1 - u :=
          csInf_le hbdd_flip (mem_image_of_mem _ huI)
        linarith
      · rintro _ ⟨t, htI, rfl⟩
        exact sub_le_sub_left (le_csSup hI_bdd htI) 1
    rw [h_sInf_flip] at h_flip
    dsimp only [φ'] at h_flip
    simp only [sub_sub_cancel, sub_zero, sub_self] at h_flip
    linarith
  rcases eq_or_lt_of_le (ht₀_le.trans ht₁_ge) with ht₀₁ | ht₀_lt_t₁
  · have hbt₀ : b = t₀ := le_antisymm (ht₀₁ ▸ ht₁_ge) ht₀_le
    simpa [φ, γ, ← hbt₀, smul_eq_mul] using h_end₀
  · have hIoo_sub : Ioo t₀ t₁ ⊆ S := by
      intro s hs
      obtain ⟨u, huI, hus⟩ := exists_lt_of_csInf_lt hI_ne hs.1
      obtain ⟨v, hvI, hsv⟩ := exists_lt_of_lt_csSup hI_ne hs.2
      exact (hI_conv.ordConnected.out huI hvI ⟨hus.le, hsv.le⟩).1
    have hφ_Ioo : ConvexOn ℝ (Ioo t₀ t₁) φ := by
      refine ⟨convex_Ioo t₀ t₁, fun s hs t ht α β hα hβ hαβ ↦ ?_⟩
      have hcomb : γ (α • s + β • t) = α • γ s + β • γ t := by
        simp only [γ, smul_eq_mul]; rw [show α = 1 - β by linarith]; module
      simp only [φ, hcomb]
      exact hf_conv.2 (hIoo_sub hs) (hIoo_sub ht) hα hβ hαβ
    have hφ_Icc : ConvexOn ℝ (Icc t₀ t₁) φ := by
      rw [← closure_Ioo ht₀_lt_t₁.ne]
      exact ConvexOn.closure_of_continuousOn hφ_Ioo hφ_cont.continuousOn
    let α : ℝ := (t₁ - b) / (t₁ - t₀)
    let β : ℝ := (b - t₀) / (t₁ - t₀)
    have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht₀_lt_t₁
    have hmid_ineq := hφ_Icc.2 (left_mem_Icc.mpr ht₀_lt_t₁.le)
      (right_mem_Icc.mpr ht₀_lt_t₁.le)
      (div_nonneg (sub_nonneg.mpr ht₁_ge) hdt.le)
      (div_nonneg (sub_nonneg.mpr ht₀_le) hdt.le)
      (by field_simp [hdt.ne']; ring)
    have hb_eq : α • t₀ + β • t₁ = b := by
      simp only [α, β, smul_eq_mul]; field_simp [hdt.ne']; ring
    rw [hb_eq] at hmid_ineq
    have hcomb_lin : α * ((1 - t₀) * φ 0 + t₀ * φ 1) + β * ((1 - t₁) * φ 0 + t₁ * φ 1) =
        (1 - b) * φ 0 + b * φ 1 := by
      simp only [α, β]; field_simp [hdt.ne']; ring
    have h_end_bound : α * φ t₀ + β * φ t₁ ≤
        α * ((1 - t₀) * φ 0 + t₀ * φ 1) + β * ((1 - t₁) * φ 0 + t₁ * φ 1) := by gcongr
    have h_res : φ b ≤ (1 - b) * φ 0 + b * φ 1 :=
      (hmid_ineq.trans (by simpa [smul_eq_mul] using h_end_bound)).trans_eq hcomb_lin
    simpa [φ, γ, smul_eq_mul] using h_res

end UnionAndMinorant

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive witness for 1D `C¹` piecewise gluing: `fun t ↦ if t ≤ 0 then 0 else t ^ 2` is convex
and `C¹` on `[-1, 1]`. -/
theorem convexOn_piecewiseSqRight_Icc :
    ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun t ↦ if t ≤ 0 then (0 : ℝ) else t ^ 2) ∧
      ContDiffOn ℝ 1 (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else t ^ 2) (Icc (-1 : ℝ) 1) := by
  have h₁ : ConvexOn ℝ (Icc (-1 : ℝ) 0) (fun _ ↦ (0 : ℝ)) := convexOn_const 0 (convex_Icc _ _)
  have h₂ : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ 2) :=
    (strictConvexOn_pow (by norm_num : 2 ≤ 2)).convexOn.subset
      (fun t ht ↦ mem_Ici.mpr ht.1) (convex_Icc 0 1)
  have hd₁ : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc (-1 : ℝ) 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
  have hd₂ : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) 0 (Icc (0 : ℝ) 1) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
  have hval : (fun _ : ℝ ↦ (0 : ℝ)) 0 = (fun t : ℝ ↦ t ^ 2) 0 := by norm_num
  refine ⟨convexOn_Icc_piecewise (by norm_num) (by norm_num) h₁ h₂ hval hd₁ hd₂ le_rfl, ?_⟩
  refine contDiffOn_one_Icc_piecewise (by norm_num) (by norm_num)
    contDiffOn_const (contDiffOn_id.pow 2) hval ?_
  have hu₁ := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 (right_mem_Icc.mpr (by norm_num))
  have hu₂ := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 (left_mem_Icc.mpr (by norm_num))
  rw [hd₁.derivWithin hu₁, hd₂.derivWithin hu₂]

/-- Sharpness witness for Lemma 2 (`convexOn_Icc_of_convexOn_Icc_split`) and Lemma 5
(`convexOn_Icc_of_convexOn_Icc_overlap`): `-|t|` is continuous and convex on both `[-1, 0]` and
`[0, 1]` separately, yet fails convexity on `[-1, 1]` because its left derivative `+1` exceeds its
right derivative `-1` (and `[-1, 0]`, `[0, 1]` do not strictly overlap). -/
theorem not_convexOn_negAbs_Icc :
    ConvexOn ℝ (Icc (-1 : ℝ) 0) (fun t ↦ -|t|) ∧
      ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ -|t|) ∧
      ¬ ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun t ↦ -|t|) := by
  have h1 : ConvexOn ℝ (Icc (-1 : ℝ) 0) (fun t ↦ -|t|) :=
    (convexOn_id (convex_Icc (-1 : ℝ) 0)).congr fun t ht ↦ by simp [abs_of_nonpos ht.2]
  have h2 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ -|t|) :=
    ((concaveOn_id (convex_Icc (0 : ℝ) 1)).neg).congr fun t ht ↦ by simp [abs_of_nonneg ht.1]
  refine ⟨h1, h2, fun hc ↦ ?_⟩
  have hmid := hc.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [smul_eq_mul] at hmid

/-- Sharpness witness for Lemma 3 (`isLocallyConvexOn_interior_union_closure`): on
`B = Ioo 0 1` and `C = Ioo (-1) 0`, `-|t|` is affine (hence locally convex) on `B ∪ C`, yet is not
locally convex on `interior (B ∪ closure C) = Ioo (-1) 1` since differentiability fails at `0`. -/
theorem not_isLocallyConvexAt_negAbs_zero :
    IsLocallyConvexOn (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) (fun t ↦ -|t|) ∧
      ¬ IsLocallyConvexOn (interior (Ioo (0 : ℝ) 1 ∪ closure (Ioo (-1 : ℝ) 0))) (fun t ↦ -|t|) := by
  have hlocC : IsLocallyConvexOn (Ioo (-1 : ℝ) 0) (fun t ↦ -|t|) :=
    isLocallyConvexOn_of_convexOn isOpen_Ioo <|
      (convexOn_id (convex_Ioo (-1 : ℝ) 0)).congr fun t ht ↦ by simp [abs_of_nonpos ht.2.le]
  have hlocB : IsLocallyConvexOn (Ioo (0 : ℝ) 1) (fun t ↦ -|t|) :=
    isLocallyConvexOn_of_convexOn isOpen_Ioo <|
      ((concaveOn_id (convex_Ioo (0 : ℝ) 1)).neg).congr fun t ht ↦ by simp [abs_of_nonneg ht.1.le]
  refine ⟨fun x hx ↦ ?_, fun hloc ↦ ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨r, hr, hball, hc⟩ := hlocC x hx
      exact ⟨r, hr, hball.trans subset_union_left, hc⟩
    · obtain ⟨r, hr, hball, hc⟩ := hlocB x hx
      exact ⟨r, hr, hball.trans subset_union_right, hc⟩
  · have h0 : (0 : ℝ) ∈ interior (Ioo (0 : ℝ) 1 ∪ closure (Ioo (-1 : ℝ) 0)) := by
      have hsub : Ioo (-1 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 ∪ closure (Ioo (-1 : ℝ) 0) := by
        intro x hx
        rcases le_or_gt x 0 with hx0 | hx0
        · right; rw [closure_Ioo (by norm_num)]; exact ⟨hx.1.le, hx0⟩
        · left; exact ⟨hx0, hx.2⟩
      exact (interior_maximal hsub isOpen_Ioo) ⟨by norm_num, by norm_num⟩
    obtain ⟨r, hr, _, hconv⟩ := hloc 0 h0
    set t : ℝ := r / 2
    have ht_pos : 0 < t := half_pos hr
    have hL : -t ∈ Metric.ball (0 : ℝ) r := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
      exact half_lt_self hr
    have hR : t ∈ Metric.ball (0 : ℝ) r := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hr
    have hmid :=
      (hconv.2) hL hR (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_neg, neg_add_cancel, abs_zero, neg_zero] at hmid
    have habs : |t| = t := abs_of_pos ht_pos
    have habs_neg : |-t| = t := by rw [abs_neg, habs]
    linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `f x = (max (‖x‖ - 1) 0) ^ 2` vanishes on
the open unit disk `C = Metric.ball 0 1`, is `C¹` globally, and is proved globally convex via
`isLocallyConvexOn_interior_union_closure` and `convexOn_of_isLocallyConvexOn`. -/
theorem convexOn_normSubOnePosSq_fin_two :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (max (‖x‖ - 1) 0) ^ 2) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (max (‖x‖ - 1) 0) ^ 2
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let B : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ
  have hB : IsOpen B := Metric.isClosed_closedBall.isOpen_compl
  have hC : IsOpen C := Metric.isOpen_ball
  have hCconv : Convex ℝ C := convex_ball 0 1
  have hloc : IsLocallyConvexOn (B ∪ C) f := by
    intro x hx
    rcases hx with hxB | hxC
    · have h1 : 1 < ‖x‖ := by simpa [B] using hxB
      let r : ℝ := (‖x‖ - 1) / 2
      have hr : 0 < r := half_pos (sub_pos.mpr h1)
      have hball_sub : Metric.ball x r ⊆ B := fun y hy ↦ by
        simp only [B, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        have hyx : ‖x - y‖ < r := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
          exact hy
        have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
          calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
            _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
        dsimp only [r] at hyx
        linarith
      refine ⟨r, hr, hball_sub.trans subset_union_left, convex_ball x r, ?_⟩
      intro u hu v hv a b ha hb hab
      have hu1 : 1 ≤ ‖u‖ := le_of_lt (by simpa [B] using hball_sub hu)
      have hv1 : 1 ≤ ‖v‖ := le_of_lt (by simpa [B] using hball_sub hv)
      have huv1 : 1 ≤ ‖a • u + b • v‖ := le_of_lt (by
        simpa [B] using hball_sub ((convex_ball x r) hu hv ha hb hab))
      have heq : ∀ z : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖z‖ → f z = (‖z‖ - 1) ^ 2 := fun z hz ↦ by
        simp [f, max_eq_left (sub_nonneg.mpr hz)]
      rw [heq u hu1, heq v hv1, heq _ huv1]
      have hnorm : ‖a • u + b • v‖ - 1 ≤ a * (‖u‖ - 1) + b * (‖v‖ - 1) := by
        have htri := norm_add_le (a • u) (b • v)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
        nlinarith [hab]
      have hsq : (a * (‖u‖ - 1) + b * (‖v‖ - 1)) ^ 2 ≤
          a * (‖u‖ - 1) ^ 2 + b * (‖v‖ - 1) ^ 2 := by
        have hpow := (strictConvexOn_pow (by norm_num : 2 ≤ 2)).convexOn
        simpa [smul_eq_mul] using hpow.2 (mem_Ici.mpr (sub_nonneg.mpr hu1))
          (mem_Ici.mpr (sub_nonneg.mpr hv1)) ha hb hab
      exact (pow_le_pow_left₀ (sub_nonneg.mpr huv1) hnorm 2).trans hsq
    · obtain ⟨r, hr, hball_C⟩ := Metric.isOpen_iff.mp hC x hxC
      refine ⟨r, hr, hball_C.trans subset_union_right, convex_ball x r, ?_⟩
      intro u hu v hv a b ha hb hab
      have heq0 : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ C → f z = 0 := fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := by simpa [C, Metric.mem_ball, dist_zero_right] using hz
        simp [f, max_eq_right (sub_nonpos.mpr hz1.le)]
      have hm_eq := heq0 _ (hball_C ((convex_ball x r) hu hv ha hb hab))
      rw [heq0 u (hball_C hu), heq0 v (hball_C hv), hm_eq]
      simp
  have h_union_eq : interior (B ∪ closure C) = Set.univ := by
    have huniv : B ∪ closure C = Set.univ := by
      ext x
      rw [closure_ball 0 one_ne_zero]
      simp [B]
    rw [huniv, interior_univ]
  have hf_cont : Continuous f := ((continuous_norm.sub continuous_const).max continuous_const).pow 2
  have hf_diff : ∀ x ∈ interior (B ∪ closure C), DifferentiableAt ℝ f x := by
    intro x _
    rcases lt_trichotomy ‖x‖ 1 with hx1 | hx1 | hx1
    · have h0 : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(continuous_norm.continuousAt (x := x)).eventually
          (eventually_lt_nhds hx1)] with y hy
        dsimp only [f]
        rw [max_eq_right (sub_nonpos.mpr hy.le), sq, mul_zero]
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq h0
    · have hf0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hε] with h hh
        rw [Metric.mem_ball, dist_zero_right] at hh
        have hfx : f x = 0 := by simp [f, hx1]
        have hsub_le : max (‖x + h‖ - 1) 0 ≤ ‖h‖ :=
          max_le (by linarith [norm_add_le x h]) (norm_nonneg h)
        have hfy : ‖f (x + h)‖ ≤ ‖h‖ ^ 2 := by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (le_max_right _ _) hsub_le 2
        have hbd : ‖f (x + h)‖ ≤ ε * ‖h‖ := by
          calc ‖f (x + h)‖ ≤ ‖h‖ ^ 2 := hfy
            _ = ‖h‖ * ‖h‖ := sq ‖h‖
            _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
        simpa only [zero_apply, hfx, sub_zero] using hbd
      exact hf0.differentiableAt
    · have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx1
      have hf_eq : f =ᶠ[𝓝 x] fun y ↦ (‖y‖ - 1) ^ 2 := by
        filter_upwards [(continuous_norm.continuousAt (x := x)).eventually
          (eventually_gt_nhds hx1)] with y hy
        dsimp only [f]
        rw [max_eq_left (sub_nonneg.mpr hy.le)]
      have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
        (contDiffAt_norm ℝ (n := 1) (x := x) hx0).differentiableAt one_ne_zero
      have hdiff_gt : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ - 1) ^ 2) x :=
        (hnorm_diff.sub (differentiableAt_const (1 : ℝ))).pow 2
      exact hdiff_gt.congr_of_eventuallyEq hf_eq
  have hloc_univ := isLocallyConvexOn_interior_union_closure hB hC hCconv hf_cont.continuousOn
    hloc hf_diff
  rw [h_union_eq] at hloc_univ
  exact convexOn_of_isLocallyConvexOn convex_univ hf_cont.continuousOn hloc_univ

end Witnesses

end Convex
