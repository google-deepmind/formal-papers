/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.SmoothGauge
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.GradientCluster
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Extremal Boundary Slope and Relative Boundary Subdifferentials

On an open convex domain `Ω` in a finite-dimensional real inner product space `E`, every convex
function `u : E → ℝ` extends canonically to a lower semicontinuous proper convex function
`lscConvexExt Ω u : E → EReal` via boundary lower limits along `𝓝[Ω] x` on `frontier Ω` and `⊤`
outside `closure Ω`. Its inner-product subdifferential `relSubdiff Ω u` agrees in `Ω` with the
interior subdifferential of `u` and, at boundary points equipped with an outward unit normal `ν x`
and tangential gradient `gτ x`, either is empty or forms a closed outward normal half-ray governed
by the `EReal`-valued extremal boundary slope `extremalBoundarySlope Ω u ν gτ x`.

## Main declarations

* `TauCeti.lscConvexExt`, `TauCeti.lscConvexExt_eq_of_mem`,
  `TauCeti.lscConvexExt_eq_top_of_notMem_closure`, `TauCeti.lscConvexExt_eq_ite_closure`,
  `TauCeti.convex_epigraph_lscConvexExt`, `TauCeti.lowerSemicontinuous_lscConvexExt`.
* `TauCeti.relSubdiff`, `TauCeti.mem_relSubdiff_iff`,
  `TauCeti.relSubdiff_eq_subdifferential_of_mem`, `TauCeti.relSubdiff_eq_ray_of_hasFDerivAt`,
  `TauCeti.relSubdiff_eq_ray_of_contDiffOn`.
* `TauCeti.extremalBoundarySlope`, `TauCeti.extremalBoundarySlope_ne_bot`,
  `TauCeti.add_toReal_extremalBoundarySlope_smul_mem_relSubdiff`,
  `TauCeti.relSubdiff_eq_normal_ray`, `TauCeti.relSubdiff_eq_empty_of_extremalBoundarySlope_eq_top`,
  `TauCeti.extremalBoundarySlope_eq_iSup`, `TauCeti.measurable_extremalBoundarySlope`.
* `TauCeti.interiorNormalDeriv`, `TauCeti.interiorNormalDeriv_zero_right`,
  `TauCeti.radial_slope_compatibility`.
* `TauCeti.subgradientImage_ite_subset_closure_convexHull_gradient`.
* `TauCeti.exists_unitBall_quadratic_extremalBoundarySlope_eq_one`,
  `TauCeti.exists_unitBall_hemisphere_extremalBoundarySlope_eq_top`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal Gradient

namespace TauCeti

/-! ### 1. Canonical Lower Semicontinuous Convex Extension and Relative Boundary Subdifferential -/

section LscConvexExt

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- The canonical lower semicontinuous extension of `u : X → ℝ` from `Ω : Set X` to `X → EReal`,
equal to `(u x : EReal)` on `Ω`, `liminf (fun y ↦ (u y : EReal)) (𝓝[Ω] x)` on `frontier Ω`, and
`⊤` outside `Ω ∪ frontier Ω`. -/
def lscConvexExt (Ω : Set X) (u : X → ℝ) (x : X) : EReal := by
  classical
  exact if x ∈ Ω then (u x : EReal)
    else if x ∈ frontier Ω then liminf (fun y ↦ (u y : EReal)) (𝓝[Ω] x) else ⊤

theorem lscConvexExt_def (Ω : Set X) (u : X → ℝ) (x : X) :
    lscConvexExt Ω u x = by
      classical
      exact if x ∈ Ω then (u x : EReal)
        else if x ∈ frontier Ω then liminf (fun y ↦ (u y : EReal)) (𝓝[Ω] x) else ⊤ := (rfl)

@[simp, grind =]
theorem lscConvexExt_eq_of_mem {Ω : Set X} {u : X → ℝ} {x : X} (hx : x ∈ Ω) :
    lscConvexExt Ω u x = (u x : EReal) := by classical simp [lscConvexExt_def, hx]

/-- On `frontier Ω \ Ω`, `lscConvexExt Ω u x` is the boundary `liminf` along `𝓝[Ω] x`. -/
theorem lscConvexExt_eq_liminf_of_mem_frontier {Ω : Set X} {u : X → ℝ} {x : X}
    (hxΩ : x ∉ Ω) (hxf : x ∈ frontier Ω) :
    lscConvexExt Ω u x = liminf (fun y ↦ (u y : EReal)) (𝓝[Ω] x) := by
  classical simp [lscConvexExt_def, hxΩ, hxf]

/-- For open `Ω`, on `frontier Ω`, `lscConvexExt Ω u x` equals the `liminf` along `𝓝[Ω] x`. -/
theorem lscConvexExt_eq_liminf_of_isOpen {Ω : Set X} (hΩ : IsOpen Ω) {u : X → ℝ} {x : X}
    (hxf : x ∈ frontier Ω) : lscConvexExt Ω u x = liminf (fun y ↦ (u y : EReal)) (𝓝[Ω] x) :=
  lscConvexExt_eq_liminf_of_mem_frontier (fun hx ↦ hxf.2 (hΩ.interior_eq.symm ▸ hx)) hxf

@[simp, grind =]
theorem lscConvexExt_eq_top_of_notMem_closure {Ω : Set X} {u : X → ℝ} {x : X}
    (hx : x ∉ closure Ω) : lscConvexExt Ω u x = ⊤ := by
  have hxΩ : x ∉ Ω := fun h ↦ hx (subset_closure h)
  have hxf : x ∉ frontier Ω := fun h ↦ hx (frontier_subset_closure h)
  classical simp [lscConvexExt_def, hxΩ, hxf]

/-- When `u` is continuous on `closure Ω`, `lscConvexExt Ω u` equals `(u x : EReal)` on
`closure Ω` and `⊤` outside `closure Ω`. -/
theorem lscConvexExt_eq_ite_closure {Ω : Set X} {u : X → ℝ}
    (hu : ContinuousOn u (closure Ω)) (x : X) :
    lscConvexExt Ω u x = by classical exact if x ∈ closure Ω then (u x : EReal) else ⊤ := by
  classical
  by_cases hxc : x ∈ closure Ω
  · simp only [hxc, ↓reduceIte]
    by_cases hxΩ : x ∈ Ω
    · exact lscConvexExt_eq_of_mem hxΩ
    · rw [lscConvexExt_eq_liminf_of_mem_frontier hxΩ ⟨hxc, fun hi ↦ hxΩ (interior_subset hi)⟩]
      have : NeBot (𝓝[Ω] x) := mem_closure_iff_nhdsWithin_neBot.1 hxc
      exact (continuous_coe_real_ereal.continuousAt.tendsto.comp
        ((hu x hxc).mono subset_closure)).liminf_eq
  · simp [hxc]

/-- For `u` continuous on `closure Ω`, `lscConvexExt Ω u x = (u x : EReal)` on `closure Ω`. -/
theorem lscConvexExt_eq_of_mem_closure {Ω : Set X} {u : X → ℝ}
    (hu : ContinuousOn u (closure Ω)) {x : X} (hx : x ∈ closure Ω) :
    lscConvexExt Ω u x = (u x : EReal) := by
  have h := lscConvexExt_eq_ite_closure hu x; classical simpa [hx] using h

/-- If `u` is bounded below on `Ω`, then `lscConvexExt Ω u` never takes the value `⊥`. -/
theorem lscConvexExt_ne_bot_of_bddBelow {Ω : Set X} {u : X → ℝ} (hbdd : BddBelow (u '' Ω))
    (x : X) : lscConvexExt Ω u x ≠ ⊥ := by
  obtain ⟨m, hm⟩ := hbdd
  by_cases hxΩ : x ∈ Ω
  · simp [hxΩ]
  · by_cases hxf : x ∈ frontier Ω
    · rw [lscConvexExt_eq_liminf_of_mem_frontier hxΩ hxf]
      have : NeBot (𝓝[Ω] x) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hxf)
      refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_liminf_of_le (by isBoundedDefault) ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy using EReal.coe_le_coe_iff.2 (hm ⟨y, hy, rfl⟩)
    · classical simp [lscConvexExt_def, hxΩ, hxf]

end Topological

section ConvexTopological

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space, for an open convex set `Ω` and a convex
function `u` on `Ω`, `lscConvexExt Ω u` never takes the value `⊥`. -/
theorem lscConvexExt_ne_bot {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (x : E) : lscConvexExt Ω u x ≠ ⊥ := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨p, hp⟩ := hu.exists_forall_add_inner_le hΩ hx₀
    by_cases hxΩ : x ∈ Ω
    · simp [hxΩ]
    · by_cases hxf : x ∈ frontier Ω
      · rw [lscConvexExt_eq_liminf_of_mem_frontier hxΩ hxf]
        have : NeBot (𝓝[Ω] x) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hxf)
        refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (u x₀ - ‖p‖ * (‖x - x₀‖ + 1)))
          (le_liminf_of_le (by isBoundedDefault) ?_)
        filter_upwards [Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one))] with y ⟨hyΩ, hyb⟩
        rw [EReal.coe_le_coe_iff]
        have hyx : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hyb
        have hnorm : ‖y - x₀‖ ≤ ‖x - x₀‖ + 1 :=
          (show ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ by congr 1; abel) ▸
            (norm_add_le _ _).trans (by linarith)
        linarith [hp y hyΩ, (neg_le_abs _).trans ((abs_real_inner_le_norm (y - x₀) p).trans
          ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg p)).trans_eq (mul_comm _ _)))]
      · classical simp [lscConvexExt_def, hxΩ, hxf]

private theorem epigraph_lscConvexExt_eq_closure {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) :
    {p : E × ℝ | lscConvexExt Ω u p.1 ≤ (p.2 : EReal)} =
      closure {p : E × ℝ | p.1 ∈ Ω ∧ u p.1 ≤ p.2} := by
  have hcont_int : ContinuousOn u Ω := hΩ.interior_eq ▸ hu.continuousOn_interior
  ext ⟨x, t⟩; simp only [mem_ofPred_eq]; constructor
  · intro hle
    by_cases hxΩ : x ∈ Ω
    · exact subset_closure ⟨hxΩ, EReal.coe_le_coe_iff.1 (lscConvexExt_eq_of_mem hxΩ ▸ hle)⟩
    · by_cases hxf : x ∈ frontier Ω
      · rw [lscConvexExt_eq_liminf_of_mem_frontier hxΩ hxf] at hle
        rw [Metric.mem_closure_iff]; intro ε hε
        have hlt : liminf (fun y ↦ (u y : EReal)) (𝓝[Ω] x) < ((t + ε / 2 : ℝ) : EReal) :=
          hle.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
        obtain ⟨y, hy_lt, hyΩ, hyd⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
          ).and_eventually (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hε))))).exists
        rw [EReal.coe_lt_coe_iff] at hy_lt
        refine ⟨(y, max (u y) t), ⟨hyΩ, le_max_left _ _⟩, ?_⟩
        rw [Prod.dist_eq]; refine max_lt (by rw [dist_comm]; linarith [Metric.mem_ball.1 hyd]) ?_
        rcases le_total (u y) t with hyt | hty
        · simpa [max_eq_right hyt] using hε
        · rw [max_eq_left hty, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      · have htop : lscConvexExt Ω u x = ⊤ := by classical simp [lscConvexExt_def, hxΩ, hxf]
        exact absurd (top_le_iff.1 (htop ▸ hle)) (EReal.coe_ne_top t)
  · intro hcl
    have hxc : x ∈ closure Ω := Metric.mem_closure_iff.2 fun ε hε ↦ by
      obtain ⟨⟨y, _⟩, ⟨hyΩ, -⟩, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
      rw [Prod.dist_eq, max_lt_iff] at hdist; exact ⟨y, hyΩ, hdist.1⟩
    by_cases hxΩ : x ∈ Ω
    · rw [lscConvexExt_eq_of_mem hxΩ, EReal.coe_le_coe_iff]; by_contra! hgt
      have hδ : 0 < (u x - t) / 2 := half_pos (sub_pos.2 hgt)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((hcont_int.continuousAt
        (hΩ.mem_nhds hxΩ)).eventually (Metric.ball_mem_nhds (u x) hδ))
      obtain ⟨⟨y, s⟩, ⟨_, hys⟩, hdist⟩ :=
        Metric.mem_closure_iff.1 hcl (min r ((u x - t) / 2)) (lt_min hr hδ)
      dsimp only at hys; rw [Prod.dist_eq, max_lt_iff] at hdist; dsimp only at hdist
      have huy : |u y - u x| < (u x - t) / 2 := by
        simpa [Real.dist_eq] using
          hball (by rw [dist_comm]; exact hdist.1.trans_le (min_le_left _ _))
      have hts : |t - s| < (u x - t) / 2 := by
        simpa [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _)
      linarith [(abs_lt.1 huy).1, (abs_lt.1 hts).1]
    · rw [lscConvexExt_eq_liminf_of_mem_frontier hxΩ ⟨hxc, fun hi ↦ hxΩ (interior_subset hi)⟩]
      refine EReal.ge_of_forall_gt_iff_ge.1 fun m hm ↦ EReal.coe_le_coe_iff.2 ?_
      by_contra! htm
      have hε : 0 < (m - t) / 2 := half_pos (sub_pos.2 htm)
      obtain ⟨U, hU_nhds, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (eventually_lt_of_lt_liminf hm (by isBoundedDefault))
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU_nhds
      obtain ⟨⟨y, s⟩, ⟨hyΩ, hys⟩, hdist⟩ :=
        Metric.mem_closure_iff.1 hcl (min r ((m - t) / 2)) (lt_min hr hε)
      dsimp only at hyΩ hys; rw [Prod.dist_eq, max_lt_iff] at hdist; dsimp only at hdist
      have hmu : m < u y := EReal.coe_lt_coe_iff.1 (hUV ⟨hrU (by
        rw [Metric.mem_ball, dist_comm]; exact hdist.1.trans_le (min_le_left _ _)), hyΩ⟩)
      have hts : |t - s| < (m - t) / 2 := by
        simpa [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _)
      linarith [(abs_lt.1 hts).1]

/-- For an open convex set `Ω` and a convex function `u` on `Ω`, `lscConvexExt Ω u` has convex
real epigraph. -/
theorem convex_epigraph_lscConvexExt {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) :
    Convex ℝ {p : E × ℝ | lscConvexExt Ω u p.1 ≤ (p.2 : EReal)} := by
  rw [epigraph_lscConvexExt_eq_closure hΩ hu]; exact hu.convex_epigraph.closure

/-- For an open convex set `Ω` and a convex function `u` on `Ω`, `lscConvexExt Ω u` is globally
lower semicontinuous on `E`. -/
theorem lowerSemicontinuous_lscConvexExt {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) : LowerSemicontinuous (lscConvexExt Ω u) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  induction y with
  | bot => exact (show lscConvexExt Ω u ⁻¹' Iic ⊥ = ∅ by ext z; simp [lscConvexExt_ne_bot hΩ hu z])
      ▸ isClosed_empty
  | top => exact (show lscConvexExt Ω u ⁻¹' Iic ⊤ = univ by ext z; simp) ▸ isClosed_univ
  | coe r =>
    change IsClosed ((fun z : E ↦ (z, r)) ⁻¹' {p : E × ℝ | lscConvexExt Ω u p.1 ≤ (p.2 : EReal)})
    rw [epigraph_lscConvexExt_eq_closure hΩ hu]
    exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)

end ConvexTopological

end LscConvexExt

section RelSubdiff

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The relative boundary subdifferential `relSubdiff Ω u x` of `u : E → ℝ` on `Ω : Set E` at
`x : E`, defined as `subdifferential (innerₗ E) (lscConvexExt Ω u) x`. -/
def relSubdiff (Ω : Set E) (u : E → ℝ) (x : E) : Set E :=
  subdifferential (innerₗ E) (lscConvexExt Ω u) x

theorem relSubdiff_def (Ω : Set E) (u : E → ℝ) (x : E) :
    relSubdiff Ω u x = subdifferential (innerₗ E) (lscConvexExt Ω u) x := (rfl)

@[simp, grind =]
theorem mem_relSubdiff_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ relSubdiff Ω u x ↔ p ∈ subdifferential (innerₗ E) (lscConvexExt Ω u) x := Iff.rfl

/-- `relSubdiff Ω u x` is always a convex set. -/
theorem convex_relSubdiff (Ω : Set E) (u : E → ℝ) (x : E) : Convex ℝ (relSubdiff Ω u x) :=
  convex_subdifferential (innerₗ E) (lscConvexExt Ω u) x

/-- `relSubdiff Ω u x` is always a closed set. -/
theorem isClosed_relSubdiff (Ω : Set E) (u : E → ℝ) (x : E) : IsClosed (relSubdiff Ω u x) :=
  isClosed_subdifferential (innerₗ E)
    (fun z ↦ (continuous_const.inner continuous_id).congr fun y ↦ (innerₗ_apply_apply z y).symm)
    (lscConvexExt Ω u) x

@[simp, grind =]
theorem relSubdiff_eq_empty_of_notMem_closure {Ω : Set E} {u : E → ℝ} {x : E}
    (hx : x ∉ closure Ω) : relSubdiff Ω u x = ∅ :=
  subdifferential_eq_empty_of_eq_top (innerₗ E) (lscConvexExt_eq_top_of_notMem_closure hx)

/-- When `u` is continuous on `closure Ω` and `x ∈ closure Ω`, `p ∈ relSubdiff Ω u x` if and only
if `u x + ⟪p, z - x⟫_ℝ ≤ u z` holds for every `z ∈ closure Ω`. -/
theorem mem_relSubdiff_iff_forall_mem_closure {Ω : Set E} {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) {x p : E} (hx : x ∈ closure Ω) :
    p ∈ relSubdiff Ω u x ↔ ∀ z ∈ closure Ω, u x + ⟪p, z - x⟫_ℝ ≤ u z := by
  classical
  rw [relSubdiff_def, funext (lscConvexExt_eq_ite_closure hu),
    mem_subdifferential_innerₗ_ite_iff hx]

/-- When `u` is continuous on `closure Ω` and `x ∈ closure Ω`, `p ∈ relSubdiff Ω u x` if and only
if `u x + ⟪p, z - x⟫_ℝ ≤ u z` holds for every `z ∈ Ω`. -/
theorem mem_relSubdiff_iff_forall_mem_of_continuousOn {Ω : Set E} {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) {x p : E} (hx : x ∈ closure Ω) :
    p ∈ relSubdiff Ω u x ↔ ∀ z ∈ Ω, u x + ⟪p, z - x⟫_ℝ ≤ u z := by
  rw [mem_relSubdiff_iff_forall_mem_closure hu hx]
  exact ⟨fun h z hz ↦ h z (subset_closure hz), fun h z hz ↦ le_on_closure h
    (continuousOn_const.add
      ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn)) hu hz⟩

/-- **Interior consistency of the relative boundary subdifferential**: at every `x ∈ Ω`,
`relSubdiff Ω u x` coincides with the subdifferential of `u` extended by `⊤` outside `Ω`. -/
theorem relSubdiff_eq_subdifferential_of_mem {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
    {x : E} (hx : x ∈ Ω) :
    relSubdiff Ω u x =
      subdifferential (innerₗ E) (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) x := by
  ext p
  rw [mem_relSubdiff_iff, mem_subdifferential_innerₗ_ite_iff hx, mem_subdifferential_iff,
    lscConvexExt_eq_of_mem hx]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
  · have hy' := h y
    rwa [lscConvexExt_eq_of_mem hy, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hy'
  · by_cases hyΩ : y ∈ Ω
    · rw [lscConvexExt_eq_of_mem hyΩ, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact h y hyΩ
    · by_cases hyf : y ∈ frontier Ω
      · rw [lscConvexExt_eq_liminf_of_mem_frontier hyΩ hyf]
        have : NeBot (𝓝[Ω] y) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hyf)
        have hc : Continuous fun z : E ↦ ((u x + innerₗ E (z - x) p : ℝ) : EReal) :=
          continuous_coe_real_ereal.comp (continuous_const.add
            ((continuous_id.sub continuous_const).inner continuous_const))
        have htend : Tendsto (fun z : E ↦ ((u x + innerₗ E (z - x) p : ℝ) : EReal))
            (𝓝[Ω] y) (𝓝 ((u x + innerₗ E (y - x) p : ℝ) : EReal)) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [← EReal.coe_add, ← htend.liminf_eq]
        refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [self_mem_nhdsWithin] with z hzΩ
        rw [EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm]; exact h z hzΩ
      · have htop : lscConvexExt Ω u y = ⊤ := by classical simp [lscConvexExt_def, hyΩ, hyf]
        exact htop ▸ le_top

/-- Adding a nonnegative multiple of an outward supporting vector `v` (satisfying
`∀ z ∈ closure Ω, ⟪v, z - x⟫_ℝ ≤ 0`) preserves membership in `relSubdiff Ω u x`. -/
theorem add_smul_mem_relSubdiff_of_nonneg {Ω : Set E} {u : E → ℝ} {x p v : E}
    (hp : p ∈ relSubdiff Ω u x) (hsupp : ∀ z ∈ closure Ω, ⟪v, z - x⟫_ℝ ≤ 0)
    {s : ℝ} (hs : 0 ≤ s) : p + s • v ∈ relSubdiff Ω u x := by
  rw [mem_relSubdiff_iff, mem_subdifferential_iff] at hp ⊢
  refine ⟨hp.1, hp.2.1, fun z ↦ ?_⟩
  by_cases hzc : z ∈ closure Ω
  · set r : ℝ := (lscConvexExt Ω u x).toReal
    have hr : lscConvexExt Ω u x = r := (EReal.coe_toReal hp.2.1 hp.1).symm
    have hle : ((r + innerₗ E (z - x) (p + s • v) : ℝ) : EReal) ≤
        ((r + innerₗ E (z - x) p : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      simp only [innerₗ_apply_apply, inner_add_right, inner_smul_right]
      nlinarith [real_inner_comm (z - x) v ▸ hsupp z hzc]
    rw [hr, ← EReal.coe_add]
    exact hle.trans (by simpa only [hr, ← EReal.coe_add] using hp.2.2 z)
  · exact (lscConvexExt_eq_top_of_notMem_closure hzc) ▸ le_top

/-- **Tangential curve test for boundary subgradients.** If `u` is continuous on `closure Ω`,
`p ∈ relSubdiff Ω u x`, and `γ : ℝ → E` satisfies `γ 0 = x`, `γ t ∈ closure Ω` near `0`,
`HasDerivAt γ τ 0`, and `HasDerivAt (u ∘ γ) (⟪g, τ⟫_ℝ) 0`, then `⟪p, τ⟫_ℝ = ⟪g, τ⟫_ℝ`. -/
theorem inner_eq_of_mem_relSubdiff_of_curve {Ω : Set E} {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) {x p g τ : E} (hx : x ∈ closure Ω)
    (hp : p ∈ relSubdiff Ω u x) {γ : ℝ → E} (hγ0 : γ 0 = x)
    (hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ closure Ω)
    (hγ' : HasDerivAt γ τ 0) (huγ' : HasDerivAt (u ∘ γ) (⟪g, τ⟫_ℝ) 0) :
    ⟪p, τ⟫_ℝ = ⟪g, τ⟫_ℝ := by
  have hsub := (mem_relSubdiff_iff_forall_mem_closure hu hx).1 hp
  have hmin : IsLocalMin (fun t : ℝ ↦ u (γ t) - ⟪p, γ t - x⟫_ℝ) 0 := by
    filter_upwards [hγ_mem] with t ht
    have ht' := hsub (γ t) ht
    simp only [hγ0, sub_self, inner_zero_right, sub_zero]; linarith
  have hp' : HasDerivAt (fun t : ℝ ↦ ⟪p, γ t - x⟫_ℝ) ⟪p, τ⟫_ℝ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).inner ℝ (hγ'.sub_const x)
  linarith [hmin.hasDerivAt_eq_zero (huγ'.sub hp')]

private theorem orth_decomp_of_tangential {ν : E} (hν_norm : ‖ν‖ = 1) {g p : E}
    (htan : ∀ τ : E, ⟪τ, ν⟫_ℝ = 0 → ⟪p, τ⟫_ℝ = ⟪g, τ⟫_ℝ) : p = g + ⟪p - g, ν⟫_ℝ • ν := by
  set w := p - g - ⟪p - g, ν⟫_ℝ • ν
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm,
      one_pow, mul_one, sub_self]
  have hw_self : ⟪w, w⟫_ℝ = 0 := by
    have hexp : ⟪w, w⟫_ℝ = ⟪p, w⟫_ℝ - ⟪g, w⟫_ℝ - ⟪p - g, ν⟫_ℝ * ⟪ν, w⟫_ℝ := by
      conv_lhs => rw [show w = p - g - ⟪p - g, ν⟫_ℝ • ν from rfl]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    rw [hexp, htan w hw_orth, real_inner_comm w ν, hw_orth, mul_zero, sub_self, sub_zero]
  calc p = g + ⟪p - g, ν⟫_ℝ • ν + w := by dsimp only [w]; abel
    _ = g + ⟪p - g, ν⟫_ℝ • ν := by rw [inner_self_eq_zero.1 hw_self, add_zero]

end InnerProduct

section HilbertRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Boundary subdifferential of a differentiable-up-to-boundary convex function.** Let `Ω` be an
open convex subset of a real Hilbert space `E`, let `u : E → ℝ` be convex on `Ω` with
`HasFDerivAt u (fderiv ℝ u z) z` and continuous `∇ u` on `closure Ω`, and let `x ∈ frontier Ω` have
outward unit normal `ν x` supporting `closure Ω`, an inward normal ray entering `Ω`, and tangential
curves realizing every `τ` orthogonal to `ν x`. Then `relSubdiff Ω u x = {∇ u x + s • ν x | 0 ≤ s}`.
-/
theorem relSubdiff_eq_ray_of_hasFDerivAt {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω))
    (hfderiv : ∀ z ∈ closure Ω, HasFDerivAt u (fderiv ℝ u z) z)
    (hgrad_cont : ContinuousOn (∇ u) (closure Ω))
    {x : E} (hxf : x ∈ frontier Ω) {ν : E → E} (hν_norm : ‖ν x‖ = 1)
    (hsupp : ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0)
    (hinward : ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, x - r • ν x ∈ Ω)
    (htan : ∀ τ : E, ⟪τ, ν x⟫_ℝ = 0 →
      ∃ γ : ℝ → E, γ 0 = x ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) ∧ HasDerivAt γ τ 0) :
    relSubdiff Ω u x = {q : E | ∃ s : ℝ, 0 ≤ s ∧ q = ∇ u x + s • ν x} := by
  have hxc : x ∈ closure Ω := frontier_subset_closure hxf
  have hdux : HasFDerivAt u (fderiv ℝ u x) x := hfderiv x hxc
  have hgrad_mem : ∇ u x ∈ relSubdiff Ω u x := by
    rw [mem_relSubdiff_iff_forall_mem_of_continuousOn hu_cont hxc]; intro z hzΩ
    have hle_on : ∀ y ∈ Ω, u y + ⟪∇ u y, z - y⟫_ℝ ≤ u z := fun y hyΩ ↦ by
      classical
      exact (mem_subdifferential_innerₗ_ite_iff hyΩ).1
        ((mem_subdifferential_innerₗ_ite_iff_eq_gradient hu_conv hΩ hyΩ
          (hfderiv y (subset_closure hyΩ)).differentiableAt).2 rfl) z hzΩ
    exact le_on_closure hle_on
      (hu_cont.add (hgrad_cont.inner (continuousOn_const.sub continuousOn_id)))
      continuousOn_const hxc
  ext p; simp only [mem_ofPred_eq]; constructor
  · intro hp
    have hp_eq := orth_decomp_of_tangential hν_norm (g := ∇ u x) fun τ hτ ↦ by
      obtain ⟨γ, hγ0, hγf, hγ'⟩ := htan τ hτ
      have hduxγ : HasFDerivAt u (fderiv ℝ u x) (γ 0) := hγ0.symm ▸ hdux
      have huγ' : HasDerivAt (u ∘ γ) (⟪∇ u x, τ⟫_ℝ) 0 := by
        simpa only [inner_gradient_left] using hduxγ.comp_hasDerivAt (0 : ℝ) hγ'
      exact inner_eq_of_mem_relSubdiff_of_curve hu_cont hxc hp hγ0
        (hγf.mono fun _ ht ↦ frontier_subset_closure ht) hγ' huγ'
    refine ⟨⟪p - ∇ u x, ν x⟫_ℝ, ?_, hp_eq⟩
    obtain ⟨r₀, hr₀, hray⟩ := hinward
    have hsub := (mem_relSubdiff_iff_forall_mem_of_continuousOn hu_cont hxc).1 hp
    have hrad_deriv : HasDerivAt (fun r : ℝ ↦ u (x - r • ν x)) (-⟪∇ u x, ν x⟫_ℝ) 0 := by
      have hpath : HasDerivAt (fun r : ℝ ↦ x - r • ν x) (-ν x) 0 := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id (0 : ℝ)).smul_const (ν x)).neg.const_add x
      simpa only [Function.comp_def, map_neg, inner_gradient_left] using
        (show HasFDerivAt u (fderiv ℝ u x) (x - (0 : ℝ) • ν x) by simpa using hdux
          ).comp_hasDerivAt (0 : ℝ) hpath
    have hlim : Tendsto (fun r : ℝ ↦ (u (x - r • ν x) - u x) / r) (𝓝[>] 0)
        (𝓝 (-⟪∇ u x, ν x⟫_ℝ)) :=
      hrad_deriv.tendsto_slope_zero_right.congr'
        (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul])
    have hle_lim : -⟪p, ν x⟫_ℝ ≤ -⟪∇ u x, ν x⟫_ℝ := ge_of_tendsto hlim <| by
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
      have hmem := hsub (x - r • ν x) (hray r hr)
      have hin : ⟪p, x - r • ν x - x⟫_ℝ = -r * ⟪p, ν x⟫_ℝ := by
        rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right]; ring
      rw [hin] at hmem; rw [le_div_iff₀ hr.1]; linarith
    rw [inner_sub_left]; linarith
  · rintro ⟨s, hs, rfl⟩; exact add_smul_mem_relSubdiff_of_nonneg hgrad_mem hsupp hs

/-- Specialization of `relSubdiff_eq_ray_of_hasFDerivAt` when `u` is `C¹` on an open neighborhood
`U` containing `closure Ω`. -/
theorem relSubdiff_eq_ray_of_contDiffOn {Ω U : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    (hC1 : ContDiffOn ℝ 1 u U) {x : E} (hxf : x ∈ frontier Ω) {ν : E → E}
    (hν_norm : ‖ν x‖ = 1) (hsupp : ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0)
    (hinward : ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, x - r • ν x ∈ Ω)
    (htan : ∀ τ : E, ⟪τ, ν x⟫_ℝ = 0 →
      ∃ γ : ℝ → E, γ 0 = x ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) ∧ HasDerivAt γ τ 0) :
    relSubdiff Ω u x = {q : E | ∃ s : ℝ, 0 ≤ s ∧ q = ∇ u x + s • ν x} :=
  relSubdiff_eq_ray_of_hasFDerivAt hΩ hu_conv (hC1.continuousOn.mono hΩU)
    (fun _ hz ↦ ((hC1.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hΩU hz))).hasFDerivAt)
    ((((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hC1.continuousOn_fderiv_of_isOpen hU le_rfl)).congr fun _ _ ↦ rfl).mono hΩU)
    hxf hν_norm hsupp hinward htan

end HilbertRay

end RelSubdiff

/-! ### 2. Extremal Boundary Slope, Normal Ray Characterization, and Borel Measurability -/

section ExtremalBoundarySlope

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extremal boundary slope `extremalBoundarySlope Ω u ν gτ x`, defined in `EReal` as the
infimum of `(r : EReal)` over all `r : ℝ` such that `gτ x + r • ν x ∈ relSubdiff Ω u x` (taking
the value `⊤` when no such `r` exists). -/
def extremalBoundarySlope (Ω : Set E) (u : E → ℝ) (ν gτ : E → E) (x : E) : EReal :=
  sInf {a : EReal | ∃ r : ℝ, a = (r : EReal) ∧ gτ x + r • ν x ∈ relSubdiff Ω u x}

theorem extremalBoundarySlope_def (Ω : Set E) (u : E → ℝ) (ν gτ : E → E) (x : E) :
    extremalBoundarySlope Ω u ν gτ x =
      sInf {a : EReal | ∃ r : ℝ, a = (r : EReal) ∧ gτ x + r • ν x ∈ relSubdiff Ω u x} := (rfl)

/-- Every admissible normal slope `r` with `gτ x + r • ν x ∈ relSubdiff Ω u x` bounds
`extremalBoundarySlope Ω u ν gτ x` from above. -/
theorem extremalBoundarySlope_le_of_mem {Ω : Set E} {u : E → ℝ} {ν gτ : E → E} {x : E} {r : ℝ}
    (hr : gτ x + r • ν x ∈ relSubdiff Ω u x) :
    extremalBoundarySlope Ω u ν gτ x ≤ (r : EReal) := sInf_le ⟨r, rfl, hr⟩

@[simp, grind =]
theorem extremalBoundarySlope_eq_top_iff {Ω : Set E} {u : E → ℝ} {ν gτ : E → E} {x : E} :
    extremalBoundarySlope Ω u ν gτ x = ⊤ ↔
      ∀ r : ℝ, gτ x + r • ν x ∉ relSubdiff Ω u x := by
  rw [extremalBoundarySlope_def, sInf_eq_top]
  refine ⟨fun h r hr ↦ EReal.coe_ne_top r (h (r : EReal) ⟨r, rfl, hr⟩), ?_⟩
  rintro h _ ⟨r, rfl, hr⟩; exact absurd hr (h r)

@[simp, grind =]
theorem extremalBoundarySlope_eq_top_of_notMem_closure {Ω : Set E} {u : E → ℝ} {ν gτ : E → E}
    {x : E} (hx : x ∉ closure Ω) : extremalBoundarySlope Ω u ν gτ x = ⊤ :=
  extremalBoundarySlope_eq_top_iff.2 fun _ ↦
    relSubdiff_eq_empty_of_notMem_closure hx (u := u) ▸ notMem_empty _

/-- Inward-ray lower bound: if `u` is continuous on `closure Ω`, `x ∈ closure Ω`, `‖ν x‖ = 1`,
`⟪gτ x, ν x⟫_ℝ = 0`, and `x - r₀ • ν x ∈ closure Ω` with `0 < r₀`, then
`(u x - u (x - r₀ • ν x)) / r₀ ≤ extremalBoundarySlope Ω u ν gτ x`. -/
theorem secant_le_extremalBoundarySlope {Ω : Set E} {u : E → ℝ} {ν gτ : E → E} {x : E}
    (hu : ContinuousOn u (closure Ω)) (hx : x ∈ closure Ω)
    (hν_norm : ‖ν x‖ = 1) (hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hmem : x - r₀ • ν x ∈ closure Ω) :
    (((u x - u (x - r₀ • ν x)) / r₀ : ℝ) : EReal) ≤ extremalBoundarySlope Ω u ν gτ x := by
  rw [extremalBoundarySlope_def]; refine le_sInf ?_; rintro _ ⟨r, rfl, hr⟩
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hr₀]
  have hsub := (mem_relSubdiff_iff_forall_mem_closure hu hx).1 hr (x - r₀ • ν x) hmem
  have hin : ⟪gτ x + r • ν x, x - r₀ • ν x - x⟫_ℝ = -r * r₀ := by
    rw [sub_sub_cancel_left, inner_add_left, inner_neg_right, inner_neg_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hgτ_orth,
      real_inner_self_eq_norm_sq, hν_norm]
    ring
  rw [hin] at hsub; linarith

/-- **Extremal boundary slope is never `-∞`.** Whenever `u` is continuous on `closure Ω`,
`‖ν x‖ = 1`, `⟪gτ x, ν x⟫_ℝ = 0`, and `∃ r > 0, x - r • ν x ∈ Ω`, one has
`extremalBoundarySlope Ω u ν gτ x ≠ ⊥`. -/
theorem extremalBoundarySlope_ne_bot {Ω : Set E} {u : E → ℝ} {ν gτ : E → E} {x : E}
    (hu : ContinuousOn u (closure Ω)) (hν_norm : ‖ν x‖ = 1) (hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0)
    (hinward : ∃ r > (0 : ℝ), x - r • ν x ∈ Ω) :
    extremalBoundarySlope Ω u ν gτ x ≠ ⊥ := by
  by_cases hxc : x ∈ closure Ω
  · obtain ⟨r₀, hr₀, hxr₀⟩ := hinward
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (secant_le_extremalBoundarySlope hu hxc hν_norm hgτ_orth hr₀ (subset_closure hxr₀))
  · exact extremalBoundarySlope_eq_top_of_notMem_closure hxc ▸ top_ne_bot

private theorem eq_add_inner_smul_of_tangential {Ω : Set E} {u : E → ℝ} {ν gτ : E → E}
    {x p : E} (hν_norm : ‖ν x‖ = 1) (hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0)
    (htan : ∀ p' ∈ relSubdiff Ω u x, ∀ τ : E, ⟪τ, ν x⟫_ℝ = 0 → ⟪p', τ⟫_ℝ = ⟪gτ x, τ⟫_ℝ)
    (hp : p ∈ relSubdiff Ω u x) : p = gτ x + ⟪p, ν x⟫_ℝ • ν x := by
  have heq := orth_decomp_of_tangential hν_norm (htan p hp)
  rwa [inner_sub_left, hgτ_orth, sub_zero] at heq

/-- **Attainment of the extremal boundary slope.** When `u` is continuous on `closure Ω`,
`‖ν x‖ = 1`, `⟪gτ x, ν x⟫_ℝ = 0`, `∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0`,
`∃ r > 0, x - r • ν x ∈ Ω`, and `extremalBoundarySlope Ω u ν gτ x < ⊤`, the infimum is attained:
`gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x ∈ relSubdiff Ω u x`. -/
theorem add_toReal_extremalBoundarySlope_smul_mem_relSubdiff {Ω : Set E} {u : E → ℝ}
    {ν gτ : E → E} {x : E} (hu : ContinuousOn u (closure Ω))
    (hν_norm : ‖ν x‖ = 1) (hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0)
    (hsupp : ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0)
    (hinward : ∃ r > (0 : ℝ), x - r • ν x ∈ Ω)
    (hq_lt : extremalBoundarySlope Ω u ν gτ x < ⊤) :
    gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x ∈ relSubdiff Ω u x := by
  set q := extremalBoundarySlope Ω u ν gτ x
  have hq_coe : ((q.toReal : ℝ) : EReal) = q :=
    EReal.coe_toReal hq_lt.ne (extremalBoundarySlope_ne_bot hu hν_norm hgτ_orth hinward)
  set q₀ := q.toReal
  have hseq_mem : ∀ n : ℕ, gτ x + (q₀ + 1 / ((n : ℝ) + 1)) • ν x ∈ relSubdiff Ω u x := fun n ↦ by
    have hlt : q < ((q₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hq_coe, EReal.coe_lt_coe_iff]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨r, rfl, hr_mem⟩, hr_lt⟩ := sInf_lt_iff.1 hlt
    rw [EReal.coe_lt_coe_iff] at hr_lt
    have hle : q₀ ≤ r :=
      EReal.coe_le_coe_iff.1 (hq_coe.symm ▸ extremalBoundarySlope_le_of_mem hr_mem)
    rw [show gτ x + (q₀ + 1 / ((n : ℝ) + 1)) • ν x =
      (gτ x + r • ν x) + (q₀ + 1 / ((n : ℝ) + 1) - r) • ν x by rw [sub_smul]; abel]
    exact add_smul_mem_relSubdiff_of_nonneg hr_mem hsupp (by linarith)
  have htend_n : Tendsto (fun n : ℕ ↦ q₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 q₀) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact (isClosed_relSubdiff Ω u x).mem_of_tendsto
    (tendsto_const_nhds.add (htend_n.smul_const (ν x))) (Eventually.of_forall hseq_mem)

/-- **Boundary subdifferential ray representation.** Suppose `u` is continuous on `closure Ω`,
`‖ν x‖ = 1`, `⟪gτ x, ν x⟫_ℝ = 0`, `∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0`, `∃ r > 0, x - r • ν x ∈ Ω`,
and every `p ∈ relSubdiff Ω u x` matches `gτ x` on vectors orthogonal to `ν x`. Then
`relSubdiff Ω u x = {gτ x + a • ν x | extremalBoundarySlope Ω u ν gτ x ≤ (a : EReal)}`, which
equals `{gτ x + a • ν x | q.toReal ≤ a}` when `q < ⊤` and `∅` when `q = ⊤`. -/
theorem relSubdiff_eq_normal_ray {Ω : Set E} {u : E → ℝ} {ν gτ : E → E} {x : E}
    (hu : ContinuousOn u (closure Ω))
    (hν_norm : ‖ν x‖ = 1) (hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0)
    (hsupp : ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0)
    (hinward : ∃ r > (0 : ℝ), x - r • ν x ∈ Ω)
    (htan : ∀ p ∈ relSubdiff Ω u x, ∀ τ : E, ⟪τ, ν x⟫_ℝ = 0 → ⟪p, τ⟫_ℝ = ⟪gτ x, τ⟫_ℝ) :
    relSubdiff Ω u x =
      {p : E | ∃ a : ℝ, extremalBoundarySlope Ω u ν gτ x ≤ (a : EReal) ∧
        p = gτ x + a • ν x} := by
  set q := extremalBoundarySlope Ω u ν gτ x
  ext p; simp only [mem_ofPred_eq]; constructor
  · intro hp
    have hp_eq := eq_add_inner_smul_of_tangential hν_norm hgτ_orth htan hp
    exact ⟨⟪p, ν x⟫_ℝ, extremalBoundarySlope_le_of_mem (hp_eq ▸ hp), hp_eq⟩
  · rintro ⟨a, ha, rfl⟩
    have hq_lt : q < ⊤ := ha.trans_lt (EReal.coe_lt_top a)
    have hq_bot : q ≠ ⊥ := extremalBoundarySlope_ne_bot hu hν_norm hgτ_orth hinward
    have hqa : q.toReal ≤ a := EReal.coe_le_coe_iff.1 (EReal.coe_toReal hq_lt.ne hq_bot ▸ ha)
    rw [show gτ x + a • ν x = (gτ x + q.toReal • ν x) + (a - q.toReal) • ν x by rw [sub_smul]; abel]
    exact add_smul_mem_relSubdiff_of_nonneg
      (add_toReal_extremalBoundarySlope_smul_mem_relSubdiff hu hν_norm hgτ_orth hsupp hinward hq_lt)
      hsupp (sub_nonneg.2 hqa)

/-- When `extremalBoundarySlope Ω u ν gτ x = ⊤` under the tangential hypothesis, `relSubdiff Ω u x`
is empty. -/
theorem relSubdiff_eq_empty_of_extremalBoundarySlope_eq_top {Ω : Set E} {u : E → ℝ}
    {ν gτ : E → E} {x : E} (hν_norm : ‖ν x‖ = 1) (hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0)
    (htan : ∀ p ∈ relSubdiff Ω u x, ∀ τ : E, ⟪τ, ν x⟫_ℝ = 0 → ⟪p, τ⟫_ℝ = ⟪gτ x, τ⟫_ℝ)
    (hq : extremalBoundarySlope Ω u ν gτ x = ⊤) : relSubdiff Ω u x = ∅ :=
  eq_empty_of_forall_notMem fun p hp ↦ extremalBoundarySlope_eq_top_iff.1 hq ⟪p, ν x⟫_ℝ
    ((eq_add_inner_smul_of_tangential hν_norm hgτ_orth htan hp) ▸ hp)

/-- **Supremum formula for the extremal boundary slope.** Suppose `Ω` is nonempty, `u` is
continuous on `closure Ω`, `x ∈ frontier Ω`, and `∀ z ∈ Ω, ⟪ν x, z - x⟫_ℝ < 0`. Then
`extremalBoundarySlope Ω u ν gτ x` equals
`⨆ z : Ω, (((u x + ⟪gτ x, z.1 - x⟫_ℝ - u z.1) / (-⟪ν x, z.1 - x⟫_ℝ) : ℝ) : EReal)`. -/
theorem extremalBoundarySlope_eq_iSup {Ω : Set E} (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    {ν gτ : E → E} {x : E} (hu : ContinuousOn u (closure Ω)) (hxf : x ∈ frontier Ω)
    (hstrict : ∀ z ∈ Ω, ⟪ν x, z - x⟫_ℝ < 0) :
    extremalBoundarySlope Ω u ν gτ x =
      ⨆ z : Ω, (((u x + ⟪gτ x, z.val - x⟫_ℝ - u z.val) / (-⟪ν x, z.val - x⟫_ℝ) : ℝ) : EReal) := by
  have hxc : x ∈ closure Ω := frontier_subset_closure hxf
  set S : EReal :=
    ⨆ z : Ω, (((u x + ⟪gτ x, z.val - x⟫_ℝ - u z.val) / (-⟪ν x, z.val - x⟫_ℝ) : ℝ) : EReal)
  have hmem_iff (r : ℝ) : gτ x + r • ν x ∈ relSubdiff Ω u x ↔ S ≤ (r : EReal) := by
    rw [mem_relSubdiff_iff_forall_mem_of_continuousOn hu hxc]; dsimp only [S]; rw [iSup_le_iff]
    refine ⟨fun h ⟨z, hzΩ⟩ ↦ ?_, fun h z hzΩ ↦ ?_⟩
    · rw [EReal.coe_le_coe_iff, div_le_iff₀ (neg_pos.2 (hstrict z hzΩ))]
      have hz := h z hzΩ; rw [inner_add_left, real_inner_smul_left] at hz; linarith
    · have hz := h ⟨z, hzΩ⟩
      rw [EReal.coe_le_coe_iff, div_le_iff₀ (neg_pos.2 (hstrict z hzΩ))] at hz
      rw [inner_add_left, real_inner_smul_left]; linarith
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  have hS_ne_bot : S ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup
    (fun z : Ω ↦ (((u x + ⟪gτ x, z.val - x⟫_ℝ - u z.val) / (-⟪ν x, z.val - x⟫_ℝ) : ℝ) : EReal))
    ⟨z₀, hz₀⟩)
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne S ⊤ with hS_top | hS_ne_top
    · exact hS_top ▸ le_top
    · have hs : S = (S.toReal : EReal) := (EReal.coe_toReal hS_ne_top hS_ne_bot).symm
      exact hs ▸ extremalBoundarySlope_le_of_mem ((hmem_iff S.toReal).2 (hs.symm ▸ le_rfl))
  · rw [extremalBoundarySlope_def]
    refine le_sInf ?_; rintro _ ⟨r, rfl, hr⟩; exact (hmem_iff r).1 hr

end InnerProduct

section Measurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Borel measurability of the extremal boundary slope.** Let `Ω ⊆ E` be a nonempty subset of a
finite-dimensional real inner product space, let `u` be continuous on `closure Ω`, let
`ν, gτ : E → E` be continuous on `frontier Ω`, and suppose `∀ x ∈ frontier Ω, ∀ z ∈ Ω,
⟪ν x, z - x⟫_ℝ < 0`. Then `fun x : frontier Ω ↦ extremalBoundarySlope Ω u ν gτ x.1` is Borel
measurable. -/
theorem measurable_extremalBoundarySlope {Ω : Set E} (hΩ_ne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω))
    {ν gτ : E → E} (hν : ContinuousOn ν (frontier Ω)) (hgτ : ContinuousOn gτ (frontier Ω))
    (hstrict : ∀ x ∈ frontier Ω, ∀ z ∈ Ω, ⟪ν x, z - x⟫_ℝ < 0) :
    Measurable (fun x : frontier Ω ↦ extremalBoundarySlope Ω u ν gτ x.val) := by
  have : Nonempty Ω := hΩ_ne.to_subtype
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq Ω
  have heq : (fun x : frontier Ω ↦ extremalBoundarySlope Ω u ν gτ x.val) =
      fun x : frontier Ω ↦ ⨆ n : ℕ, (((u x.val + ⟪gτ x.val, (d n).val - x.val⟫_ℝ - u (d n).val) /
        (-⟪ν x.val, (d n).val - x.val⟫_ℝ) : ℝ) : EReal) := by
    funext ⟨x, hxf⟩
    rw [extremalBoundarySlope_eq_iSup hΩ_ne hu hxf (hstrict x hxf)]
    refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun n ↦ le_iSup
      (fun z : Ω ↦ (((u x +
          ⟪gτ x, z.val - x⟫_ℝ - u z.val) / (-⟪ν x, z.val - x⟫_ℝ) : ℝ) : EReal)) (d n))
    set φ : Ω → EReal := fun w ↦
      (((u x + ⟪gτ x, w.val - x⟫_ℝ - u w.val) / (-⟪ν x, w.val - x⟫_ℝ) : ℝ) : EReal)
    have hφ_cont : Continuous φ := continuous_coe_real_ereal.comp <| Continuous.div
      ((continuous_const.add (continuous_const.inner
        (continuous_subtypeVal.sub continuous_const))).sub
          ((hu.mono subset_closure).comp_continuous continuous_subtypeVal fun w ↦ w.property))
      ((continuous_const.inner (continuous_subtypeVal.sub continuous_const)).neg)
      fun w ↦ (neg_pos.2 (hstrict x hxf w.val w.property)).ne'
    exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact le_iSup (fun n ↦ φ (d n)) n)
      (isClosed_le hφ_cont continuous_const) (hd_dense z)
  rw [heq]
  refine Measurable.iSup fun n ↦
    continuous_coe_real_ereal.measurable.comp (Continuous.measurable ?_)
  exact Continuous.div
    ((((hu.mono frontier_subset_closure).comp_continuous continuous_subtypeVal fun x ↦
        x.property).add
      ((hgτ.comp_continuous continuous_subtypeVal fun x ↦ x.property).inner
        (continuous_const.sub continuous_subtypeVal))).sub continuous_const)
    (((hν.comp_continuous continuous_subtypeVal fun x ↦ x.property).inner
      (continuous_const.sub continuous_subtypeVal)).neg)
    fun x ↦ (neg_pos.2 (hstrict x.val x.property (d n).val (d n).property)).ne'

end Measurable

end ExtremalBoundarySlope

/-! ### 3. Interior Normal Derivative and Radial-Slope Compatibility -/

section InteriorNormalDeriv

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The interior normal derivative `interiorNormalDeriv u ν x`, defined as the one-sided limit
`limUnder (𝓝[>] (0 : ℝ)) (fun r ↦ (u x - u (x - r • ν x)) / r)`. -/
def interiorNormalDeriv (u : E → ℝ) (ν : E → E) (x : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun r ↦ (u x - u (x - r • ν x)) / r)

theorem interiorNormalDeriv_def (u : E → ℝ) (ν : E → E) (x : E) :
    interiorNormalDeriv u ν x =
      limUnder (𝓝[>] (0 : ℝ)) (fun r ↦ (u x - u (x - r • ν x)) / r) := (rfl)

@[simp, grind =]
theorem interiorNormalDeriv_zero_right (u : E → ℝ) (x : E) :
    interiorNormalDeriv u 0 x = 0 :=
  (by simp : Tendsto (fun r : ℝ ↦ (u x - u (x - r • (0 : E))) / r) (𝓝[>] 0) (𝓝 0)).limUnder_eq

end Defs

section RadialSlope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial-slope compatibility and Lipschitz boundary subgradient theorem.** For open convex
`Ω ⊆ E`, convex `u : E → ℝ` on `Ω` that is `K`-Lipschitz on `closure Ω`, and `x ∈ frontier Ω` with
`‖ν x‖ = 1`, `⟪gτ x, ν x⟫_ℝ = 0`, an inward normal step entering `Ω`, and tangential agreement of
`relSubdiff Ω u x` with `gτ x`:
1. `(relSubdiff Ω u x).Nonempty`,
2. `extremalBoundarySlope Ω u ν gτ x ≠ ⊤` and `extremalBoundarySlope Ω u ν gτ x ≠ ⊥`,
3. `(u x - u (x - r • ν x)) / r → (extremalBoundarySlope Ω u ν gτ x).toReal` as `r → 0⁺`
   (so `interiorNormalDeriv u ν x = (extremalBoundarySlope Ω u ν gτ x).toReal`),
4. `|interiorNormalDeriv u ν x| ≤ K`. -/
theorem radial_slope_compatibility {Ω : Set E} {u : E → ℝ} {K : ℝ≥0}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_lip : LipschitzOnWith K u (closure Ω))
    {ν gτ : E → E} {x : E} (hxf : x ∈ frontier Ω)
    (hν_norm : ‖ν x‖ = 1) (hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0)
    (hinward : ∃ r > (0 : ℝ), x - r • ν x ∈ Ω)
    (htan : ∀ p ∈ relSubdiff Ω u x, ∀ τ : E, ⟪τ, ν x⟫_ℝ = 0 → ⟪p, τ⟫_ℝ = ⟪gτ x, τ⟫_ℝ) :
    (relSubdiff Ω u x).Nonempty ∧
      extremalBoundarySlope Ω u ν gτ x ≠ ⊤ ∧
      extremalBoundarySlope Ω u ν gτ x ≠ ⊥ ∧
      Tendsto (fun r : ℝ ↦ (u x - u (x - r • ν x)) / r) (𝓝[>] 0)
        (𝓝 (extremalBoundarySlope Ω u ν gτ x).toReal) ∧
      interiorNormalDeriv u ν x = (extremalBoundarySlope Ω u ν gτ x).toReal ∧
      |interiorNormalDeriv u ν x| ≤ (K : ℝ) := by
  have hxc : x ∈ closure Ω := frontier_subset_closure hxf
  have hu_cont : ContinuousOn u (closure Ω) := hu_lip.continuousOn
  have hu_cl : ConvexOn ℝ (closure Ω) u := hu_conv.closure_of_continuousOn hu_cont
  obtain ⟨r₀, hr₀, hxr₀⟩ := hinward
  have hray_Ω : ∀ r ∈ Ioo (0 : ℝ) r₀, x - r • ν x ∈ Ω := fun r hr ↦ by
    have hcomb : (1 - r / r₀) • x + (r / r₀) • (x - r₀ • ν x) = x - r • ν x := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ r hr₀.ne', sub_smul, one_smul]; abel
    have hmem := hu_conv.1.combo_closure_interior_mem_interior hxc (hΩ.interior_eq.symm ▸ hxr₀)
      (sub_nonneg.2 ((div_le_one hr₀).2 hr.2.le)) (div_pos hr.1 hr₀) (sub_add_cancel 1 (r / r₀))
    rwa [hcomb, hΩ.interior_eq] at hmem
  set S_sec : Set ℝ := (fun r : ℝ ↦ (u (x + r • (-ν x)) - u x) / r) '' Ioo (0 : ℝ) r₀
  have hS_ne : S_sec.Nonempty := ⟨_, ⟨r₀ / 2, ⟨half_pos hr₀, half_lt_self hr₀⟩, rfl⟩⟩
  have hsec_lip : ∀ r ∈ Ioo (0 : ℝ) r₀, |(u (x - r • ν x) - u x) / r| ≤ (K : ℝ) := fun r hr ↦ by
    have hdist := hu_lip.dist_le_mul (x - r • ν x) (subset_closure (hray_Ω r hr)) x hxc
    rw [Real.dist_eq, show dist (x - r • ν x) x = r by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hν_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos hr.1]] at hdist
    rwa [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
  have hS_bdd : BddBelow S_sec := ⟨-(K : ℝ), by
    rintro _ ⟨r, hr, rfl⟩; simpa [smul_neg, ← sub_eq_add_neg] using (abs_le.1 (hsec_lip r hr)).1⟩
  set μ : ℝ := sInf S_sec
  have htend_fwd : Tendsto (fun r : ℝ ↦ (u (x - r • ν x) - u x) / r) (𝓝[>] 0) (𝓝 μ) := by
    refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun m hm ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
      exact hl.trans_le (by simpa [smul_neg, ← sub_eq_add_neg] using csInf_le hS_bdd ⟨r, hr, rfl⟩)
    · obtain ⟨_, ⟨t, ht, rfl⟩, htm⟩ := exists_lt_of_csInf_lt hS_ne hm
      filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
      have ht_cl : x + t • (-ν x) ∈ closure Ω := by
        simpa [smul_neg, ← sub_eq_add_neg] using subset_closure (hray_Ω t ht)
      simpa [smul_neg, ← sub_eq_add_neg] using
        (secant_mono_forward hu_cl hxc hr.1 hr.2.le ht_cl).trans_lt htm
  set L : ℝ := -μ
  have htend_sec : Tendsto (fun r : ℝ ↦ (u x - u (x - r • ν x)) / r) (𝓝[>] 0) (𝓝 L) :=
    htend_fwd.neg.congr' (Eventually.of_forall fun _ ↦ by ring)
  have hL_abs : |L| ≤ (K : ℝ) := le_of_tendsto htend_sec.abs (by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (show |(u x - u (x - r • ν x)) / r| = |(u (x - r • ν x) - u x) / r| by
      rw [← abs_neg]; congr 1; ring) ▸ hsec_lip r hr)
  let rk : ℕ → ℝ := fun k ↦ r₀ / ((k : ℝ) + 2)
  have hrk_mem : ∀ k : ℕ, rk k ∈ Ioo (0 : ℝ) r₀ := fun k ↦
    ⟨by positivity, div_lt_self hr₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  have hrk_tend : Tendsto rk atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((tendsto_const_div_atTop_nhds_zero_nat r₀).comp
      (tendsto_add_atTop_nat 2)).congr fun k ↦ by simp [rk],
      Eventually.of_forall fun k ↦ (hrk_mem k).1⟩
  let xk : ℕ → E := fun k ↦ x - rk k • ν x
  have hxk_mem : ∀ k, xk k ∈ Ω := fun k ↦ hray_Ω (rk k) (hrk_mem k)
  have hsub_ex : ∀ k : ℕ, ∃ p : E, ‖p‖ ≤ (K : ℝ) ∧
      ∀ z ∈ Ω, u (xk k) + ⟪z - xk k, p⟫_ℝ ≤ u z := fun k ↦ by
    obtain ⟨p, hp⟩ := hu_conv.exists_forall_add_inner_le hΩ (hxk_mem k)
    refine ⟨p, ?_, hp⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ (xk k) (hxk_mem k)
      set δ := ε / (2 * ‖p‖)
      have hδ : 0 < δ := by positivity
      have hy_mem : xk k + δ • p ∈ Ω := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hδ]
        have heq : ε / (2 * ‖p‖) * ‖p‖ = ε / 2 := by field_simp [hp_pos.ne']
        dsimp only [δ]; linarith)
      have hsub_y := hp (xk k + δ • p) hy_mem
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hsub_y
      have hd := hu_lip.dist_le_mul (xk k + δ • p) (subset_closure hy_mem)
        (xk k) (subset_closure (hxk_mem k))
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ] at hd
      exact le_of_mul_le_mul_left (by nlinarith [(le_abs_self _).trans hd] :
        δ * ‖p‖ * ‖p‖ ≤ δ * ‖p‖ * (K : ℝ)) (mul_pos hδ hp_pos)
  choose pk hpk_norm hpk_sub using hsub_ex
  obtain ⟨p₀, -, φ, hφ_mono, hpφ_tend⟩ :=
    (isCompact_closedBall (0 : E) (K : ℝ)).tendsto_subseq fun k ↦
      mem_closedBall_zero_iff.2 (hpk_norm k)
  have hrφ0 : Tendsto (fun n ↦ rk (φ n)) atTop (𝓝 0) :=
    (hrk_tend.mono_right nhdsWithin_le_nhds).comp hφ_mono.tendsto_atTop
  have hxk_tend : Tendsto (fun n ↦ xk (φ n)) atTop (𝓝 x) := by
    simpa [xk] using tendsto_const_nhds.sub (hrφ0.smul_const (ν x))
  have hux_tend : Tendsto (fun n ↦ u (xk (φ n))) atTop (𝓝 (u x)) :=
    (hu_cont x hxc).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hxk_tend, Eventually.of_forall fun n ↦ subset_closure (hxk_mem (φ n))⟩)
  have hpφ_tend' : Tendsto (fun n ↦ pk (φ n)) atTop (𝓝 p₀) := hpφ_tend
  have hp₀_mem : p₀ ∈ relSubdiff Ω u x := by
    rw [mem_relSubdiff_iff_forall_mem_of_continuousOn hu_cont hxc]; intro z hzΩ
    refine le_of_tendsto (hux_tend.add (hpφ_tend'.inner (tendsto_const_nhds.sub hxk_tend)))
      (Eventually.of_forall fun n ↦ real_inner_comm (z - xk (φ n)) (pk (φ n)) ▸ hpk_sub (φ n) z hzΩ)
  have hp₀_inner : ⟪p₀, ν x⟫_ℝ = L := by
    refine le_antisymm ?_ ?_
    · have hsec_φ : Tendsto (fun n ↦ (u x - u (x - rk (φ n) • ν x)) / rk (φ n)) atTop (𝓝 L) :=
        htend_sec.comp (hrk_tend.comp hφ_mono.tendsto_atTop)
      refine le_of_tendsto_of_tendsto (hpφ_tend'.inner tendsto_const_nhds) hsec_φ
        (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      have hn : u (xk (φ n)) + ⟪x - xk (φ n), pk (φ n)⟫_ℝ ≤ u x :=
        le_on_closure (hpk_sub (φ n)) (continuousOn_const.add
          (((continuous_id.sub continuous_const).inner continuous_const).continuousOn)) hu_cont hxc
      have hin : ⟪x - xk (φ n), pk (φ n)⟫_ℝ = ⟪pk (φ n), ν x⟫_ℝ * rk (φ n) := by
        dsimp only [xk]; rw [sub_sub_cancel, real_inner_smul_left, real_inner_comm]; ring
      rw [hin] at hn; rw [le_div_iff₀ (hrk_mem (φ n)).1]; dsimp only [xk] at hn; linarith
    · have hfor_s : ∀ s ∈ Ioo (0 : ℝ) r₀, -⟪p₀, ν x⟫_ℝ ≤ (u (x - s • ν x) - u x) / s :=
        fun s hs ↦ by
        have hden : Tendsto (fun n ↦ s - rk (φ n)) atTop (𝓝 s) := by
          simpa using tendsto_const_nhds.sub hrφ0
        have hquot : Tendsto (fun n ↦ (u (x - s • ν x) - u (xk (φ n))) / (s - rk (φ n)))
            atTop (𝓝 ((u (x - s • ν x) - u x) / s)) :=
          (tendsto_const_nhds.sub hux_tend).div hden hs.1.ne'
        refine le_of_tendsto_of_tendsto ((hpφ_tend'.inner tendsto_const_nhds).neg) hquot ?_
        filter_upwards [hrφ0.eventually (gt_mem_nhds hs.1)] with n hn_lt
        have hsub_s := hpk_sub (φ n) (x - s • ν x) (hray_Ω s hs)
        have hin : ⟪(x - s • ν x) - xk (φ n), pk (φ n)⟫_ℝ =
            (-⟪pk (φ n), ν x⟫_ℝ) * (s - rk (φ n)) := by
          rw [show (x - s • ν x) - xk (φ n) = (rk (φ n) - s) • ν x by
            dsimp only [xk]; rw [sub_smul]; abel, real_inner_smul_left, real_inner_comm]; ring
        rw [hin] at hsub_s; rw [le_div_iff₀ (sub_pos.2 hn_lt)]; linarith
      have hμ_ge : -⟪p₀, ν x⟫_ℝ ≤ μ := ge_of_tendsto htend_fwd
        (by filter_upwards [Ioo_mem_nhdsGT hr₀] with s hs using hfor_s s hs)
      change -μ ≤ ⟪p₀, ν x⟫_ℝ; linarith
  have hp₀_decomp : gτ x + L • ν x ∈ relSubdiff Ω u x := by
    have heq := eq_add_inner_smul_of_tangential hν_norm hgτ_orth htan hp₀_mem
    rw [hp₀_inner] at heq; exact heq ▸ hp₀_mem
  set q := extremalBoundarySlope Ω u ν gτ x
  have hq_eq : q = (L : EReal) := le_antisymm (extremalBoundarySlope_le_of_mem hp₀_decomp) <| by
    refine le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp htend_sec) ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact secant_le_extremalBoundarySlope hu_cont hxc hν_norm hgτ_orth hr.1
      (subset_closure (hray_Ω r hr))
  have hq_toReal : q.toReal = L := by rw [hq_eq, EReal.toReal_coe]
  have hlim_eq : interiorNormalDeriv u ν x = L := htend_sec.limUnder_eq
  exact ⟨⟨p₀, hp₀_mem⟩, hq_eq ▸ EReal.coe_ne_top L, hq_eq ▸ EReal.coe_ne_bot L,
    hq_toReal ▸ htend_sec, hlim_eq.trans hq_toReal.symm, hlim_eq ▸ hL_abs⟩

end RadialSlope

end InteriorNormalDeriv

/-! ### 4. Closed Convex Hull of Gradients -/

section GradientHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Subgradient image lies in the closed convex hull of gradients.**
For an open convex set `Ω ⊆ E` in a finite-dimensional real inner product space and a convex
function `u : E → ℝ` on `Ω`, every interior subgradient belongs to the closure of the convex hull
of `(∇ u) '' {x ∈ Ω | DifferentiableAt ℝ u x}`. -/
theorem subgradientImage_ite_subset_closure_convexHull_gradient
    {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u) :
    subgradientImage (innerₗ E) (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) Ω ⊆
      closure (convexHull ℝ ((∇ u) '' {x ∈ Ω | DifferentiableAt ℝ u x})) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set f : E → EReal := fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤
  have hsub := (subgradientImage_subset_closedConvexHull_of_ae_mem (ρ := Measure.addHaar)
    (f := f) (U := Ω) (Y := (∇ u) '' {x ∈ Ω | DifferentiableAt ℝ u x})
    (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot hΩ
    (Eventually.of_forall fun z hz ↦ by simp [f, hz]) ?_).2
  · rwa [closedConvexHull_eq_closure_convexHull] at hsub
  · filter_upwards [hu.ae_differentiableAt_of_mem] with z hz hzΩ
    have hEq : (fun x' ↦ (f x').toReal) =ᶠ[𝓝 z] u :=
      Filter.eventually_of_mem (hΩ.mem_nhds hzΩ) fun x' hx' ↦ by simp [f, hx']
    have hgrad : ∇ (fun x' ↦ (f x').toReal) z = ∇ u z := by
      simp only [gradient, hEq.fderiv_eq]
    exact ⟨z, ⟨hzΩ, hz hzΩ⟩, hgrad.symm⟩

end GradientHull

/-! ### 5. Positive and Negative Witnesses on Nontrivial Spaces -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

private theorem exists_unit_frontier_unitBall :
    ∃ x ∈ frontier (Metric.ball (0 : E) 1), ‖x‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hx_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv_pos), inv_mul_cancel₀ hv_pos.ne']
  exact ⟨‖v‖⁻¹ • v, by rwa [frontier_ball (0 : E) one_ne_zero, mem_sphere_zero_iff_norm], hx_norm⟩

/-- **Positive witness (finite boundary slope on the unit ball).** On a nontrivial real inner
product space `E`, `u y = (1 / 2 : ℝ) * ‖y‖ ^ 2` on `Ω = Metric.ball (0 : E) 1` (`ν = id`, `gτ = 0`)
is convex and at unit boundary points satisfies `extremalBoundarySlope Ω u id 0 x = 1` and
`interiorNormalDeriv u id x = 1`. -/
theorem exists_unitBall_quadratic_extremalBoundarySlope_eq_one :
    ∃ x ∈ frontier (Metric.ball (0 : E) 1),
      ‖x‖ = 1 ∧
      ConvexOn ℝ (Metric.ball (0 : E) 1) (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
      extremalBoundarySlope (Metric.ball (0 : E) 1)
        (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) id 0 x = 1 ∧
      interiorNormalDeriv (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) id x = 1 := by
  obtain ⟨x, hxf, hx_norm⟩ := exists_unit_frontier_unitBall (E := E)
  have hxc : x ∈ closure (Metric.ball (0 : E) 1) := frontier_subset_closure hxf
  set u : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hu_cont : ContinuousOn u (closure (Metric.ball (0 : E) 1)) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hu_conv : ConvexOn ℝ (Metric.ball (0 : E) 1) u := by
    refine ⟨convex_ball (0 : E) 1, fun y _ z _ a b ha hb hab ↦ ?_⟩
    dsimp only [u, smul_eq_mul]
    have hnorm : ‖a • y + b • z‖ ≤ a * ‖y‖ + b * ‖z‖ := (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb])
    have hid : a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2 - (a * ‖y‖ + b * ‖z‖) ^ 2 = a * b * (‖y‖ - ‖z‖) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖y‖ - ‖z‖))]
  have hmem_one : (0 : E → E) x + (1 : ℝ) • id x ∈ relSubdiff (Metric.ball (0 : E) 1) u x := by
    rw [mem_relSubdiff_iff_forall_mem_of_continuousOn hu_cont hxc]; intro z _
    simp only [Pi.zero_apply, zero_add, one_smul, id_eq]; dsimp only [u]
    have hsq : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm] at hsq
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have htend_sec : Tendsto (fun r : ℝ ↦ (u x - u (x - r • id x)) / r) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun r : ℝ ↦ 1 - r / 2) (𝓝 (0 : ℝ)) (𝓝 (1 - (0 : ℝ) / 2)) :=
      (continuous_const.sub (continuous_id.div_const 2)).tendsto 0
    rw [zero_div, sub_zero] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hux : u x = 1 / 2 := by dsimp only [u]; rw [hx_norm]; ring
    have huxr : u (x - r • id x) = 1 / 2 * (1 - r) ^ 2 := by
      rw [show x - r • id x = (1 - r) • x by simp [sub_smul]]
      dsimp only [u]; rw [norm_smul, hx_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hux, huxr]; field_simp [hr.ne']; ring
  have hq_ge : (1 : EReal) ≤ extremalBoundarySlope (Metric.ball (0 : E) 1) u id 0 x := by
    refine le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp htend_sec) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    refine secant_le_extremalBoundarySlope hu_cont hxc (by simpa using hx_norm) (by simp) hr.1
      (subset_closure ?_)
    rw [Metric.mem_ball, dist_zero_right, show x - r • id x = (1 - r) • x by simp [sub_smul],
      norm_smul, hx_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hr.2])]
    linarith [hr.1]
  exact ⟨x, hxf, hx_norm, hu_conv, le_antisymm (extremalBoundarySlope_le_of_mem hmem_one) hq_ge,
    htend_sec.limUnder_eq⟩

/-- **Negative witness (infinite boundary slope and empty boundary subdifferential).** On a
nontrivial real inner product space `E`, `u y = -√(1 - ‖y‖ ^ 2)` on `Ω = Metric.ball (0 : E) 1` is
convex on `Ω` and continuous on `closure Ω`, yet at unit boundary points has
`extremalBoundarySlope Ω u id 0 x = ⊤` and `relSubdiff Ω u x = ∅`. -/
theorem exists_unitBall_hemisphere_extremalBoundarySlope_eq_top :
    ∃ x ∈ frontier (Metric.ball (0 : E) 1),
      ‖x‖ = 1 ∧
      ConvexOn ℝ (Metric.ball (0 : E) 1) (fun y : E ↦ -Real.sqrt (1 - ‖y‖ ^ 2)) ∧
      ContinuousOn (fun y : E ↦ -Real.sqrt (1 - ‖y‖ ^ 2))
        (closure (Metric.ball (0 : E) 1)) ∧
      extremalBoundarySlope (Metric.ball (0 : E) 1)
        (fun y : E ↦ -Real.sqrt (1 - ‖y‖ ^ 2)) id 0 x = ⊤ ∧
      relSubdiff (Metric.ball (0 : E) 1) (fun y : E ↦ -Real.sqrt (1 - ‖y‖ ^ 2)) x = ∅ := by
  obtain ⟨x, hxf, hx_norm⟩ := exists_unit_frontier_unitBall (E := E)
  have hxc : x ∈ closure (Metric.ball (0 : E) 1) := frontier_subset_closure hxf
  set u : E → ℝ := fun y ↦ -Real.sqrt (1 - ‖y‖ ^ 2)
  have hu_cont : ContinuousOn u (closure (Metric.ball (0 : E) 1)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).neg.continuousOn
  have hu_conv : ConvexOn ℝ (Metric.ball (0 : E) 1) u := by
    refine ⟨convex_ball (0 : E) 1, fun y hy z hz a b ha hb hab ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy hz
    have hnorm : ‖a • y + b • z‖ ≤ a * ‖y‖ + b * ‖z‖ := (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb])
    have hw_sq : ‖a • y + b • z‖ ^ 2 ≤ (a * ‖y‖ + b * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    set sy := Real.sqrt (1 - ‖y‖ ^ 2); set sz := Real.sqrt (1 - ‖z‖ ^ 2)
    have hsy_sq : sy ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
    have hsz_sq : sz ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
    have hcs_sq : (a * sy + b * sz) ^ 2 + (a * ‖y‖ + b * ‖z‖) ^ 2 ≤ 1 := by
      have hid : 1 - ((a * sy + b * sz) ^ 2 + (a * ‖y‖ + b * ‖z‖) ^ 2) =
          a * b * ((sy - sz) ^ 2 + (‖y‖ - ‖z‖) ^ 2) := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        have hexp1 : 1 - ((a * sy + (1 - a) * sz) ^ 2 + (a * ‖y‖ + (1 - a) * ‖z‖) ^ 2) =
            1 - (a ^ 2 * (sy ^ 2 + ‖y‖ ^ 2) + (1 - a) ^ 2 * (sz ^ 2 + ‖z‖ ^ 2) +
              2 * a * (1 - a) * (sy * sz + ‖y‖ * ‖z‖)) := by ring
        have hexp2 : a * (1 - a) * ((sy - sz) ^ 2 + (‖y‖ - ‖z‖) ^ 2) =
            a * (1 - a) * ((sy ^ 2 + ‖y‖ ^ 2) + (sz ^ 2 + ‖z‖ ^ 2) -
              2 * (sy * sz + ‖y‖ * ‖z‖)) := by ring
        rw [hexp1, hexp2, hsy_sq, hsz_sq]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb)
        (add_nonneg (sq_nonneg (sy - sz)) (sq_nonneg (‖y‖ - ‖z‖)))]
    have hle : a * sy + b * sz ≤ Real.sqrt (1 - ‖a • y + b • z‖ ^ 2) :=
      (Real.le_sqrt (by positivity) (by nlinarith)).2 (by nlinarith)
    dsimp only [u, smul_eq_mul]; linarith
  have hrel_empty : relSubdiff (Metric.ball (0 : E) 1) u x = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    set r := ⟪p, x⟫_ℝ; set δ : ℝ := 1 / (r ^ 2 + 2)
    have hδ_pos : 0 < δ := by positivity
    have hd_mul : (r ^ 2 + 2) * δ = 1 := by
      dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < r ^ 2 + 2).ne']
    have hδ_lt : δ < 1 := by nlinarith [sq_nonneg r]
    have hmem_δ : x - δ • x ∈ Metric.ball (0 : E) 1 := by
      rw [Metric.mem_ball, dist_zero_right, show x - δ • x = (1 - δ) • x by simp [sub_smul],
        norm_smul, hx_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hsub := (mem_relSubdiff_iff_forall_mem_of_continuousOn hu_cont hxc).1 hp (x - δ • x) hmem_δ
    have huxd : u (x - δ • x) = -Real.sqrt (2 * δ - δ ^ 2) := by
      rw [show x - δ • x = (1 - δ) • x by simp [sub_smul]]
      dsimp only [u]; rw [norm_smul, hx_norm, mul_one, Real.norm_eq_abs, sq_abs]; congr 2; ring
    have hin : ⟪p, x - δ • x - x⟫_ℝ = -r * δ := by
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right]; dsimp only [r]; ring
    rw [show u x = 0 by simp [u, hx_norm], huxd, hin] at hsub
    have hsec : Real.sqrt (2 * δ - δ ^ 2) ≤ |r| * δ := by nlinarith [le_abs_self r]
    have hsq := (Real.sq_sqrt (by nlinarith)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsec 2)
    rw [mul_pow, sq_abs] at hsq
    have hdiv : 2 - δ ≤ r ^ 2 * δ :=
      le_of_mul_le_mul_left (by nlinarith : δ * (2 - δ) ≤ δ * (r ^ 2 * δ)) hδ_pos
    nlinarith [mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ r ^ 2 + 2)]
  exact ⟨x, hxf, hx_norm, hu_conv, hu_cont,
    extremalBoundarySlope_eq_top_iff.2 fun r ↦ hrel_empty ▸ notMem_empty _, hrel_empty⟩

end Witnesses

end TauCeti

end
