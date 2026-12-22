/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Local Planar Geometry for Free-Discontinuity Problems

This module collects reusable planar geometric, analytic, and geometric measure-theoretic tools
used in local competitor constructions for free-discontinuity variational problems such as the
Mumford--Shah functional:

1. **Jordan pocket topology on `ℂ`**: given a Jordan curve `Γ ⊆ ℂ`, its bounded complementary
   component `MeasureTheory.jordanInterior Γ = TauCeti.filledHull Γ \ Γ` is a nonempty, open,
   bounded, connected set with frontier `Γ` and closure `TauCeti.filledHull Γ`. If `Γ` lies in a
   closed ball, then its interior lies in the open ball and the closure meets the boundary sphere
   only inside `Γ`; if `Γ` lies on a sphere, then `Γ` is the entire sphere and its interior is the
   open ball.
2. **Smooth radial bump cutoff and quadratic Dirichlet energy bound**: rescaling Mathlib's
   `ContDiffBump` produces smooth cutoffs supported in `Metric.ball x (2 * δ)`, equal to `1` on
   `Metric.closedBall x δ`, with gradient bounded by `C / δ`. For any `C¹` function `f` on
   `Metric.ball x R`, cutting off `f - f x` yields a `C¹` competitor agreeing with `f` on
   `Metric.ball x δ` and with the constant `f x` outside `Metric.ball x (2 * δ)`, whose Dirichlet
   energy on `Metric.ball x (2 * δ)` is bounded by `C * δ ^ 2` uniformly in `0 < δ < R / 2`.
3. **1-Lipschitz radial Hausdorff length lower bound**: projecting a connected set `S` onto the
   radial distance from `x ∈ S` shows that if `S` reaches distance at least `δ` from `x`, then
   `ENNReal.ofReal δ ≤ μH[1] (S ∩ Metric.ball x δ)`.

## Main declarations

* `MeasureTheory.jordanInterior`: the bounded complementary component `TauCeti.filledHull Γ \ Γ`.
* `MeasureTheory.isOpen_jordanInterior`, `MeasureTheory.isBounded_jordanInterior`,
  `MeasureTheory.isConnected_jordanInterior`, `MeasureTheory.nonempty_jordanInterior`,
  `MeasureTheory.frontier_jordanInterior`, `MeasureTheory.closure_jordanInterior`: basic Jordan
  curve theorem API for `MeasureTheory.jordanInterior`.
* `MeasureTheory.jordanInterior_subset_ball_of_subset_closedBall`: a Jordan curve contained in a
  closed ball encloses a pocket inside the open ball whose closure meets the boundary sphere only
  along the curve.
* `MeasureTheory.eq_sphere_of_isJordanCurve_subset_sphere`: a Jordan curve contained in a circle
  equals that circle and encloses the open disk.
* `MeasureTheory.rescaledBump`, `MeasureTheory.planarRadialBump`: smooth rescaled bump cutoffs with
  inverse-radius gradient bounds (`MeasureTheory.exists_norm_fderiv_rescaledBump_le`,
  `MeasureTheory.exists_norm_fderiv_planarRadialBump_le`).
* `MeasureTheory.exists_contDiffOn_gapCutoff_dirichlet_le`: quadratic Dirichlet energy estimate
  for local `C¹` radial cutoffs in the plane.
* `MeasureTheory.hausdorffMeasure_one_inter_ball_ge_of_isConnected`: radial projection lower bound
  for `1`-dimensional Hausdorff measure of connected sets.
* `MeasureTheory.jordanInterior_sphere_eq_ball`, `MeasureTheory.zero_mem_jordanInterior_unitSphere`,
  `MeasureTheory.not_isJordanCurve_unitSegment`,
  `MeasureTheory.jordanInterior_unitSegment_eq_empty`,
  `MeasureTheory.hausdorffMeasure_one_unitSegment_inter_ball_ge`: positive and negative witnesses.

## References

* Francesco Deangelis, Camillo De Lellis, Matteo Focardi, *A remark on the global minimality of
  the cracktip*, arXiv:2610.33900 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Bornology Metric Set Topology
open scoped ContDiff ENNReal MeasureTheory NNReal

/-! ## Jordan pocket topology on `ℂ` -/

/-- The **Jordan interior** (bounded complementary region) of a subset `Γ ⊆ ℂ`, defined as
`TauCeti.filledHull Γ \ Γ`. For a Jordan curve `Γ`, this is the unique bounded connected component
of `Γᶜ`. -/
noncomputable def jordanInterior (Γ : Set ℂ) : Set ℂ :=
  TauCeti.filledHull Γ \ Γ

/-- Definitional unfolding of `MeasureTheory.jordanInterior`. -/
theorem jordanInterior_def (Γ : Set ℂ) :
    jordanInterior Γ = TauCeti.filledHull Γ \ Γ := by
  rfl

@[simp, grind =]
theorem mem_jordanInterior_iff {Γ : Set ℂ} {z : ℂ} :
    z ∈ jordanInterior Γ ↔ z ∈ TauCeti.filledHull Γ ∧ z ∉ Γ :=
  Iff.rfl

/-- The Jordan interior is contained in the filled hull. -/
theorem jordanInterior_subset_filledHull (Γ : Set ℂ) :
    jordanInterior Γ ⊆ TauCeti.filledHull Γ :=
  sdiff_subset

/-- The Jordan interior is disjoint from the curve itself. -/
theorem disjoint_jordanInterior (Γ : Set ℂ) :
    Disjoint (jordanInterior Γ) Γ :=
  disjoint_sdiff_left

/-- The union of `MeasureTheory.jordanInterior Γ` with `Γ` recovers `TauCeti.filledHull Γ`. -/
theorem jordanInterior_union_self (Γ : Set ℂ) :
    jordanInterior Γ ∪ Γ = TauCeti.filledHull Γ :=
  sdiff_union_of_subset TauCeti.subset_filledHull

/-- The interior of a Jordan curve in `ℂ` is open. -/
theorem isOpen_jordanInterior {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    IsOpen (jordanInterior Γ) :=
  hΓ.isClosed.isOpen_filledHull_sdiff

/-- The interior of a Jordan curve in `ℂ` is bounded. -/
theorem isBounded_jordanInterior {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    IsBounded (jordanInterior Γ) :=
  (TauCeti.isBounded_filledHull.mpr hΓ.isCompact.isBounded).subset
    (jordanInterior_subset_filledHull Γ)

/-- The interior of a Jordan curve in `ℂ` is connected. -/
theorem isConnected_jordanInterior {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    IsConnected (jordanInterior Γ) :=
  hΓ.isConnected_filledHull_sdiff

/-- The interior of a Jordan curve in `ℂ` is nonempty. -/
theorem nonempty_jordanInterior {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    (jordanInterior Γ).Nonempty :=
  hΓ.nonempty_filledHull_sdiff

/-- The topological frontier of the interior of a Jordan curve in `ℂ` is the curve itself. -/
theorem frontier_jordanInterior {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    frontier (jordanInterior Γ) = Γ :=
  hΓ.frontier_filledHull_sdiff

/-- The closure of the interior of a Jordan curve in `ℂ` is its filled hull. -/
theorem closure_jordanInterior {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    closure (jordanInterior Γ) = TauCeti.filledHull Γ :=
  hΓ.closure_filledHull_sdiff

/-- The topological interior of the filled hull of a Jordan curve in `ℂ` is its Jordan interior. -/
theorem interior_filledHull_eq_jordanInterior {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) :
    interior (TauCeti.filledHull Γ) = jordanInterior Γ :=
  hΓ.interior_filledHull

/-- Any closed ball containing a Jordan curve in `ℂ` has strictly positive radius. -/
theorem pos_of_isJordanCurve_subset_closedBall {Γ : Set ℂ} {c : ℂ} {r : ℝ}
    (hΓ : TauCeti.IsJordanCurve Γ) (hsub : Γ ⊆ closedBall c r) : 0 < r := by
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.mp hΓ.not_subsingleton
  have hdp : dist p c ≤ r := hsub hp
  have hdq : dist q c ≤ r := hsub hq
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  linarith [dist_triangle_right p q c]

/-- If a Jordan curve `Γ ⊆ ℂ` lies in `Metric.closedBall c r`, then its Jordan interior lies in
`Metric.ball c r`, and the closure of its Jordan interior intersects `Metric.sphere c r` only inside
`Γ`. -/
theorem jordanInterior_subset_ball_of_subset_closedBall {Γ : Set ℂ} {c : ℂ} {r : ℝ}
    (hΓ : TauCeti.IsJordanCurve Γ) (hsub : Γ ⊆ closedBall c r) :
    jordanInterior Γ ⊆ ball c r ∧ closure (jordanInterior Γ) ∩ sphere c r ⊆ Γ := by
  have hr : 0 < r := pos_of_isJordanCurve_subset_closedBall hΓ hsub
  have hfill : TauCeti.filledHull Γ ⊆ closedBall c r :=
    (TauCeti.filledHull_subset_closedConvexHull hΓ.nonempty).trans
      (closedConvexHull_min hsub (convex_closedBall c r) isClosed_closedBall)
  have hopen : jordanInterior Γ ⊆ ball c r := by
    rw [← interior_closedBall c hr.ne']
    exact interior_maximal ((jordanInterior_subset_filledHull Γ).trans hfill)
      (isOpen_jordanInterior hΓ)
  refine ⟨hopen, ?_⟩
  intro z hz
  rw [closure_jordanInterior hΓ] at hz
  by_contra hzΓ
  have hzb : z ∈ ball c r := hopen ⟨hz.1, hzΓ⟩
  exact (mem_ball.mp hzb).ne (mem_sphere.mp hz.2)

/-- Two Jordan curves in `ℂ` with one contained in the other must coincide. -/
theorem eq_of_isJordanCurve_subset {Γ₁ Γ₂ : Set ℂ}
    (h₁ : TauCeti.IsJordanCurve Γ₁) (h₂ : TauCeti.IsJordanCurve Γ₂) (hsub : Γ₁ ⊆ Γ₂) :
    Γ₁ = Γ₂ := by
  by_contra hne
  exact h₁.not_isPreconnected_compl
    (h₂.isConnected_compl_of_ne hsub h₁.isCompact
      h₁.isConnected.isPreconnected hne).isPreconnected

/-- The Jordan interior of a circle `Metric.sphere c r` of nonnegative radius is
`Metric.ball c r`. -/
theorem jordanInterior_sphere_eq_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    jordanInterior (sphere c r) = ball c r := by
  rw [jordanInterior_def, TauCeti.filledHull_sphere c hr, closedBall_sdiff_sphere]

/-- If a Jordan curve `Γ ⊆ ℂ` is contained in `Metric.sphere c r`, then `Γ = Metric.sphere c r`
and `MeasureTheory.jordanInterior Γ = Metric.ball c r`. -/
theorem eq_sphere_of_isJordanCurve_subset_sphere {Γ : Set ℂ} {c : ℂ} {r : ℝ}
    (hΓ : TauCeti.IsJordanCurve Γ) (hsub : Γ ⊆ sphere c r) :
    Γ = sphere c r ∧ jordanInterior Γ = ball c r := by
  have hr : 0 < r :=
    pos_of_isJordanCurve_subset_closedBall hΓ (hsub.trans sphere_subset_closedBall)
  have hΓeq : Γ = sphere c r :=
    eq_of_isJordanCurve_subset hΓ (TauCeti.isJordanCurve_sphere c hr) hsub
  exact ⟨hΓeq, hΓeq ▸ jordanInterior_sphere_eq_ball c hr.le⟩

/-! ## Smooth radial bump cutoff and quadratic Dirichlet energy bound -/

section BumpCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

/-- Rescaled smooth bump function centered at `x` with scale `δ > 0`, obtained by translating and
dilating a unit-scale bump `b : ContDiffBump (0 : E)`. -/
noncomputable def rescaledBump (b : ContDiffBump (0 : E)) (x : E) (δ : ℝ) (z : E) : ℝ :=
  b (δ⁻¹ • (z - x))

/-- Definitional unfolding of `MeasureTheory.rescaledBump`. -/
theorem rescaledBump_def (b : ContDiffBump (0 : E)) (x : E) (δ : ℝ) :
    rescaledBump b x δ = fun z ↦ b (δ⁻¹ • (z - x)) := by
  rfl

@[simp, grind =]
theorem rescaledBump_apply (b : ContDiffBump (0 : E)) (x : E) (δ : ℝ) (z : E) :
    rescaledBump b x δ z = b (δ⁻¹ • (z - x)) := by
  rfl

/-- A rescaled bump function is everywhere nonnegative. -/
theorem rescaledBump_nonneg (b : ContDiffBump (0 : E)) (x : E) (δ : ℝ) (z : E) :
    0 ≤ rescaledBump b x δ z :=
  b.nonneg

/-- A rescaled bump function is everywhere bounded above by `1`. -/
theorem rescaledBump_le_one (b : ContDiffBump (0 : E)) (x : E) (δ : ℝ) (z : E) :
    rescaledBump b x δ z ≤ 1 :=
  b.le_one

/-- A rescaled bump function is infinitely smooth. -/
theorem contDiff_rescaledBump (b : ContDiffBump (0 : E)) (x : E) (δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (rescaledBump b x δ) :=
  b.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

/-- A rescaled bump function equals `1` on `Metric.closedBall x (b.rIn * δ)` for `0 < δ`. -/
theorem rescaledBump_eq_one_of_mem_closedBall (b : ContDiffBump (0 : E)) (x : E) {δ : ℝ}
    (hδ : 0 < δ) {z : E} (hz : z ∈ closedBall x (b.rIn * δ)) :
    rescaledBump b x δ z = 1 := by
  apply b.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ,
    ← div_eq_inv_mul, div_le_iff₀ hδ]
  exact mem_closedBall_iff_norm.mp hz

/-- The support of `MeasureTheory.rescaledBump b x δ` for `0 < δ` is
`Metric.ball x (b.rOut * δ)`. -/
theorem support_rescaledBump (b : ContDiffBump (0 : E)) (x : E) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (rescaledBump b x δ) = ball x (b.rOut * δ) := by
  ext z
  rw [Function.mem_support, rescaledBump_apply, ← Function.mem_support, b.support_eq,
    mem_ball_zero_iff, mem_ball_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ,
    ← div_eq_inv_mul, div_lt_iff₀ hδ]

/-- A rescaled bump function vanishes outside `Metric.ball x (b.rOut * δ)` for `0 < δ`. -/
theorem rescaledBump_eq_zero_of_notMem_ball (b : ContDiffBump (0 : E)) (x : E) {δ : ℝ}
    (hδ : 0 < δ) {z : E} (hz : z ∉ ball x (b.rOut * δ)) :
    rescaledBump b x δ z = 0 := by
  by_contra hne
  exact hz ((support_rescaledBump b x hδ) ▸ Function.mem_support.mpr hne)

/-- Chain-rule formula for the Fréchet derivative of `MeasureTheory.rescaledBump`. -/
theorem fderiv_rescaledBump (b : ContDiffBump (0 : E)) (x : E) (δ : ℝ) (z : E) :
    fderiv ℝ (rescaledBump b x δ) z = δ⁻¹ • fderiv ℝ b (δ⁻¹ • (z - x)) := by
  have haff : HasFDerivAt (fun w : E ↦ δ⁻¹ • (w - x)) (δ⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).sub_const x).const_smul δ⁻¹
  have hb : HasFDerivAt (b : E → ℝ) (fderiv ℝ b (δ⁻¹ • (z - x))) (δ⁻¹ • (z - x)) :=
    (b.contDiff.differentiable one_ne_zero _).hasFDerivAt
  have hcomp : HasFDerivAt (rescaledBump b x δ)
      ((fderiv ℝ b (δ⁻¹ • (z - x))).comp (δ⁻¹ • ContinuousLinearMap.id ℝ E)) z :=
    hb.comp z haff
  rw [hcomp.fderiv]
  ext v
  simp

/-- Uniform inverse-radius gradient bound for a rescaled smooth bump function in a proper real
normed space. -/
theorem exists_norm_fderiv_rescaledBump_le [ProperSpace E] (b : ContDiffBump (0 : E)) :
    ∃ C ≥ 0, ∀ (x : E) (δ : ℝ), 0 < δ → ∀ z : E,
      ‖fderiv ℝ (rescaledBump b x δ) z‖ ≤ C / δ := by
  have hcont : Continuous (fun w : E ↦ ‖fderiv ℝ b w‖) :=
    ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) b.rOut).exists_bound_of_continuousOn
    hcont.continuousOn
  have hC0 : 0 ≤ C := by
    have h0 := hC 0 (mem_closedBall_self b.rOut_pos.le)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨C, hC0, fun x δ hδ z ↦ ?_⟩
  rw [fderiv_rescaledBump, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ, ← div_eq_inv_mul]
  gcongr
  set w : E := δ⁻¹ • (z - x)
  by_cases hw : w ∈ closedBall (0 : E) b.rOut
  · simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC w hw
  · have hzero : (b : E → ℝ) =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
      apply b.zero_of_le_dist
      rw [mem_compl_iff, mem_closedBall, not_le] at hu
      exact hu.le
    rw [hzero.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]
    exact hC0

end BumpCutoff

/-- The canonical smooth radial cutoff on `ℂ` centered at `x` with inner radius `δ` and outer
radius `2 * δ`, built by rescaling Mathlib's `ContDiffBump`. -/
noncomputable def planarRadialBump (x : ℂ) (δ : ℝ) : ℂ → ℝ :=
  rescaledBump ⟨1, 2, zero_lt_one, one_lt_two⟩ x δ

/-- Definitional unfolding of `MeasureTheory.planarRadialBump`. -/
theorem planarRadialBump_def (x : ℂ) (δ : ℝ) :
    planarRadialBump x δ = rescaledBump ⟨1, 2, zero_lt_one, one_lt_two⟩ x δ := by
  rfl

@[simp, grind =]
theorem planarRadialBump_apply (x : ℂ) (δ : ℝ) (z : ℂ) :
    planarRadialBump x δ z =
      (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℂ)) (δ⁻¹ • (z - x)) := by
  rfl

/-- `MeasureTheory.planarRadialBump x δ` is smooth. -/
theorem contDiff_planarRadialBump (x : ℂ) (δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (planarRadialBump x δ) :=
  contDiff_rescaledBump _ x δ

/-- `MeasureTheory.planarRadialBump` takes nonnegative values. -/
theorem planarRadialBump_nonneg (x : ℂ) (δ : ℝ) (z : ℂ) :
    0 ≤ planarRadialBump x δ z :=
  rescaledBump_nonneg _ x δ z

/-- `MeasureTheory.planarRadialBump` is bounded above by `1`. -/
theorem planarRadialBump_le_one (x : ℂ) (δ : ℝ) (z : ℂ) :
    planarRadialBump x δ z ≤ 1 :=
  rescaledBump_le_one _ x δ z

/-- `MeasureTheory.planarRadialBump x δ` equals `1` on `Metric.closedBall x δ` for `0 < δ`. -/
theorem planarRadialBump_eq_one_of_mem_closedBall (x : ℂ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ closedBall x δ) : planarRadialBump x δ z = 1 := by
  refine rescaledBump_eq_one_of_mem_closedBall ⟨1, 2, zero_lt_one, one_lt_two⟩ x hδ ?_
  simpa using hz

/-- `MeasureTheory.planarRadialBump x δ` equals `1` on `Metric.ball x δ` for `0 < δ`. -/
theorem planarRadialBump_eq_one_of_mem_ball (x : ℂ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ ball x δ) : planarRadialBump x δ z = 1 :=
  planarRadialBump_eq_one_of_mem_closedBall x hδ (ball_subset_closedBall hz)

/-- For `0 < δ`, the support of `MeasureTheory.planarRadialBump x δ` is `Metric.ball x (2 * δ)`. -/
theorem support_planarRadialBump (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (planarRadialBump x δ) = ball x (2 * δ) :=
  support_rescaledBump ⟨1, 2, zero_lt_one, one_lt_two⟩ x hδ

/-- For `0 < δ`, `MeasureTheory.planarRadialBump x δ` vanishes outside `Metric.ball x (2 * δ)`. -/
theorem planarRadialBump_eq_zero_of_notMem_ball (x : ℂ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∉ ball x (2 * δ)) : planarRadialBump x δ z = 0 :=
  rescaledBump_eq_zero_of_notMem_ball ⟨1, 2, zero_lt_one, one_lt_two⟩ x hδ hz

/-- Uniform inverse-radius gradient bound `‖fderiv ℝ (planarRadialBump x δ) z‖ ≤ C / δ` for all
`x z : ℂ` and `0 < δ`. -/
theorem exists_norm_fderiv_planarRadialBump_le :
    ∃ C ≥ 0, ∀ (x : ℂ) (δ : ℝ), 0 < δ → ∀ z : ℂ,
      ‖fderiv ℝ (planarRadialBump x δ) z‖ ≤ C / δ :=
  exists_norm_fderiv_rescaledBump_le ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- **Quadratic Dirichlet energy estimate for local radial cutoffs.** Given a `C¹` function
`f : ℂ → ℝ` on `Metric.ball x R` (`0 < R`), there exists `C ≥ 0` independent of `δ` such that for
every `0 < δ` with `2 * δ < R`, there is a `C¹` function `w` on `Metric.ball x R` agreeing with `f`
on `Metric.ball x δ` and with the constant `f x` outside `Metric.ball x (2 * δ)`, whose Dirichlet
energy on `Metric.ball x (2 * δ)` is at most `C * δ ^ 2`.

To keep the gradient bound uniform as `2 * δ` approaches `R`, the cutoff transitions inside
`Metric.ball x ((3 / 2) * δ) ⊆ Metric.closedBall x ((3 / 4) * R) ⊂ Metric.ball x R`. -/
theorem exists_contDiffOn_gapCutoff_dirichlet_le
    {f : ℂ → ℝ} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 1 f (ball x R)) :
    ∃ C ≥ 0, ∀ δ : ℝ, 0 < δ → 2 * δ < R →
      ∃ w : ℂ → ℝ,
        ContDiffOn ℝ 1 w (ball x R) ∧
        EqOn w f (ball x δ) ∧
        EqOn w (fun _ ↦ f x) (ball x (2 * δ))ᶜ ∧
        ∫⁻ z in ball x (2 * δ), ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C * δ ^ 2) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_fderiv_rescaledBump_le b
  have hsubR : closedBall x ((3 / 4) * R) ⊆ ball x R :=
    closedBall_subset_ball (by linarith)
  have hcontDf : ContinuousOn (fun z ↦ ‖fderiv ℝ f z‖) (closedBall x ((3 / 4) * R)) :=
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsubR).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x ((3 / 4) * R)).exists_bound_of_continuousOn hcontDf
  have hM0 : 0 ≤ M := by
    have h0 := hM x (mem_closedBall_self (by positivity))
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact (norm_nonneg _).trans h0
  have hMbound : ∀ z ∈ closedBall x ((3 / 4) * R), ‖fderiv ℝ f z‖ ≤ M := fun z hz ↦ by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM z hz
  set K : ℝ := M * ((3 / 2) * C₁ + 1)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 * Real.pi * K ^ 2, by positivity, fun δ hδ hδR ↦ ?_⟩
  let η : ℂ → ℝ := rescaledBump b x δ
  let w : ℂ → ℝ := fun z ↦ f x + η z * (f z - f x)
  have hηC1 : ContDiff ℝ 1 η := contDiff_rescaledBump b x δ
  have hwC1 : ContDiffOn ℝ 1 w (ball x R) :=
    contDiffOn_const.add (hηC1.contDiffOn.mul (hf.sub contDiffOn_const))
  have hEqIn : EqOn w f (ball x δ) := fun z hz ↦ by
    have hη1 : η z = 1 := rescaledBump_eq_one_of_mem_closedBall b x hδ (by
      simpa [b] using ball_subset_closedBall hz)
    simp [w, hη1]
  have hEqOut : EqOn w (fun _ ↦ f x) (ball x (2 * δ))ᶜ := fun z hz ↦ by
    have hz' : z ∉ ball x (b.rOut * δ) := fun h ↦
      hz (ball_subset_ball (show b.rOut * δ ≤ 2 * δ by dsimp [b]; linarith) h)
    have hη0 : η z = 0 := rescaledBump_eq_zero_of_notMem_ball b x hδ hz'
    simp [w, hη0]
  have hgrad : ∀ z ∈ ball x (2 * δ), ‖fderiv ℝ w z‖ ≤ K := by
    intro z _
    by_cases hz : z ∈ closedBall x ((3 / 2) * δ)
    · have hzR : closedBall x ((3 / 2) * δ) ⊆ closedBall x ((3 / 4) * R) :=
        closedBall_subset_closedBall (by linarith)
      have hdiffF : ∀ u ∈ closedBall x ((3 / 2) * δ), DifferentiableAt ℝ f u := fun u hu ↦
        (hf.contDiffAt (isOpen_ball.mem_nhds (hsubR (hzR hu)))).differentiableAt one_ne_zero
      have hlip : ‖f z - f x‖ ≤ M * ‖z - x‖ :=
        (convex_closedBall x ((3 / 2) * δ)).norm_image_sub_le_of_norm_fderiv_le
          hdiffF (fun u hu ↦ hMbound u (hzR hu)) (mem_closedBall_self (by positivity)) hz
      have hfz : |f z - f x| ≤ M * ((3 / 2) * δ) := by
        rw [← Real.norm_eq_abs]
        exact hlip.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hM0)
      have hdη : HasFDerivAt η (fderiv ℝ η z) z :=
        (hηC1.differentiable one_ne_zero z).hasFDerivAt
      have hdf : HasFDerivAt (fun u ↦ f u - f x) (fderiv ℝ f z) z :=
        (hdiffF z hz).hasFDerivAt.sub_const (f x)
      have hdw : HasFDerivAt w ((η z) • fderiv ℝ f z + (f z - f x) • fderiv ℝ η z) z :=
        (hdη.mul hdf).const_add (f x)
      rw [hdw.fderiv]
      have hηnonneg : 0 ≤ η z := rescaledBump_nonneg b x δ z
      have hηle1 : η z ≤ 1 := rescaledBump_le_one b x δ z
      have hdηle : ‖fderiv ℝ η z‖ ≤ C₁ / δ := hC₁ x δ hδ z
      have hdfle : ‖fderiv ℝ f z‖ ≤ M := hMbound z (hzR hz)
      calc
        ‖(η z) • fderiv ℝ f z + (f z - f x) • fderiv ℝ η z‖
          ≤ ‖(η z) • fderiv ℝ f z‖ + ‖(f z - f x) • fderiv ℝ η z‖ := norm_add_le _ _
        _ = |η z| * ‖fderiv ℝ f z‖ + |f z - f x| * ‖fderiv ℝ η z‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * M + (M * ((3 / 2) * δ)) * (C₁ / δ) := by
            gcongr
            rwa [abs_of_nonneg hηnonneg]
        _ = K := by
            dsimp [K]
            field_simp [hδ.ne']
            ring
    · have hconst : w =ᶠ[𝓝 z] fun _ ↦ f x := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with u hu
        have hu' : u ∉ ball x (b.rOut * δ) := fun h ↦ hu (ball_subset_closedBall h)
        have hη0 : η u = 0 := rescaledBump_eq_zero_of_notMem_ball b x hδ hu'
        simp [w, hη0]
      rw [hconst.fderiv_eq, fderiv_const_apply (f x), norm_zero]
      exact hK0
  refine ⟨w, hwC1, hEqIn, hEqOut, ?_⟩
  have hmono :
      ∫⁻ z in ball x (2 * δ), ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume ≤
        ∫⁻ _ in ball x (2 * δ), ENNReal.ofReal (K ^ 2) ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hgrad z hz) 2)
  refine hmono.trans ?_
  rw [setLIntegral_const, Complex.volume_ball]
  have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
    rfl
  rw [hpi, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-! ## 1-Lipschitz radial Hausdorff length lower bound -/

/-- **Radial projection lower bound for `1`-dimensional Hausdorff measure.** If `S` is a connected
subset of a normed additive group containing `x` and a point at distance at least `δ` from `x`,
then `ENNReal.ofReal δ ≤ μH[1] (S ∩ Metric.ball x δ)`.

The inequality holds for every `δ : ℝ` (trivially when `δ ≤ 0`). -/
theorem hausdorffMeasure_one_inter_ball_ge_of_isConnected
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : IsConnected S) {x : E} (hx : x ∈ S) {δ : ℝ}
    (hy : ∃ y ∈ S, δ ≤ ‖y - x‖) :
    ENNReal.ofReal δ ≤ μH[1] (S ∩ ball x δ) := by
  obtain ⟨y, hyS, hyδ⟩ := hy
  let φ : E → ℝ := dist x
  have hφ_lip : LipschitzWith 1 φ := LipschitzWith.dist_right x
  have hφ_img : Ico (0 : ℝ) δ ⊆ φ '' (S ∩ ball x δ) := by
    intro t ht
    have hconn : IsPreconnected (φ '' S) :=
      hS.isPreconnected.image φ hφ_lip.continuous.continuousOn
    have h0 : (0 : ℝ) ∈ φ '' S := ⟨x, hx, by simp [φ]⟩
    have hdy : ‖y - x‖ ∈ φ '' S := ⟨y, hyS, by
      change dist x y = ‖y - x‖
      rw [dist_comm, dist_eq_norm]⟩
    have htS : t ∈ φ '' S :=
      hconn.ordConnected.out h0 hdy ⟨ht.1, ht.2.le.trans hyδ⟩
    obtain ⟨z, hzS, hzt⟩ := htS
    refine ⟨z, ⟨hzS, ?_⟩, hzt⟩
    rw [mem_ball, dist_comm]
    change φ z < δ
    exact hzt.symm ▸ ht.2
  calc
    ENNReal.ofReal δ = volume (Ico (0 : ℝ) δ) := by simp [Real.volume_Ico]
    _ = μH[1] (Ico (0 : ℝ) δ) := by rw [MeasureTheory.hausdorffMeasure_real]
    _ ≤ μH[1] (φ '' (S ∩ ball x δ)) := measure_mono hφ_img
    _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (S ∩ ball x δ) :=
      hφ_lip.hausdorffMeasure_image_le zero_le_one (S ∩ ball x δ)
    _ = μH[1] (S ∩ ball x δ) := by simp

/-! ## Non-vacuity and negative witnesses on `ℂ` -/

/-- Positive witness: `0` lies in the Jordan interior of the unit circle `Metric.sphere 0 1`. -/
theorem zero_mem_jordanInterior_unitSphere :
    (0 : ℂ) ∈ jordanInterior (sphere (0 : ℂ) 1) := by
  rw [jordanInterior_sphere_eq_ball 0 zero_le_one]
  exact mem_ball_self zero_lt_one

/-- Negative witness: the closed unit segment `[0, 1] ⊂ ℂ` is not a Jordan curve, because its
complement in `ℂ` is connected. -/
theorem not_isJordanCurve_unitSegment :
    ¬ TauCeti.IsJordanCurve (segment ℝ (0 : ℂ) 1) := by
  intro hJ
  have hconn : IsConnected (segment ℝ (0 : ℂ) 1)ᶜ := by
    rw [← Path.range_segment (0 : ℂ) 1]
    exact (Path.segment (0 : ℂ) 1).isConnected_compl_range_of_injective
      (Path.segment_injective_of_ne zero_ne_one)
  exact hJ.not_isPreconnected_compl hconn.isPreconnected

/-- The closed unit segment `[0, 1] ⊂ ℂ` has empty Jordan interior. -/
theorem jordanInterior_unitSegment_eq_empty :
    jordanInterior (segment ℝ (0 : ℂ) 1) = ∅ := by
  have hconn : IsConnected (segment ℝ (0 : ℂ) 1)ᶜ := by
    rw [← Path.range_segment (0 : ℂ) 1]
    exact (Path.segment (0 : ℂ) 1).isConnected_compl_range_of_injective
      (Path.segment_injective_of_ne zero_ne_one)
  have hunb : ¬ IsBounded (segment ℝ (0 : ℂ) 1)ᶜ := by
    intro hb
    have hseg : IsBounded (segment ℝ (0 : ℂ) 1) := by
      rw [← Path.range_segment (0 : ℂ) 1]
      exact (isCompact_range (Path.segment (0 : ℂ) 1).continuous).isBounded
    exact NormedSpace.unbounded_univ ℝ ℂ ((hseg.union hb).subset (by simp))
  rw [jordanInterior_def, TauCeti.filledHull_eq_self hconn.isPreconnected hunb, sdiff_self]

/-- Positive witness for `MeasureTheory.hausdorffMeasure_one_inter_ball_ge_of_isConnected`: the
intersection of the unit segment with `Metric.ball 0 (1 / 2)` has `1`-dimensional Hausdorff measure
at least `1 / 2`. -/
theorem hausdorffMeasure_one_unitSegment_inter_ball_ge :
    ENNReal.ofReal (1 / 2) ≤ μH[1] (segment ℝ (0 : ℂ) 1 ∩ ball (0 : ℂ) (1 / 2)) :=
  hausdorffMeasure_one_inter_ball_ge_of_isConnected
    ((convex_segment (0 : ℂ) 1).isConnected ⟨0, left_mem_segment ℝ 0 1⟩)
    (left_mem_segment ℝ 0 1)
    ⟨1, right_mem_segment ℝ 0 1, by simp; norm_num⟩

end MeasureTheory
