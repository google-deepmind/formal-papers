/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.ConvexOrder.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Convex.Differentiability

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Relative-Interior Kernels, Barycenter Localization, and Gradient Cluster Subdifferentials

Two dual finite-dimensional convex-analytic localization principles and their gradient-cluster
characterization of convex subdifferentials:

1. **Relative-interior kernel (`ConvexAnalysis.intrinsicInteriorSubset`)**: for a set `C` and point
  `x`,
   `{y ∈ C | ∃ ε > 0, x + ε • (x - y) ∈ C}` is convex whenever `C` is convex, contains every
   subset `A ⊆ C` with `x ∈ intrinsicInterior ℝ A`, contains `x` in its own relative interior in
   finite dimension when `x ∈ C`, and is closed when `C` is closed and convex.
2. **Barycenter support localization**: in a finite-dimensional real normed Borel space, any
   probability measure `μ` with finite first moment and `μ.support ⊆ C` for closed convex `C` has
   barycenter `v = ∫ x, x ∂μ ∈ C` and satisfies `μ.support ⊆ intrinsicInteriorSubset C v`.
3. **Gradient cluster set & Rockafellar's Theorem 25.6**: for a convex `f : E → EReal` never
   attaining `⊥` with nonempty `(interior {x | f x ≠ ⊤}).Nonempty` on a finite-dimensional real
   inner product space `E`, the gradient cluster set `ConvexAnalysis.gradClusterSet f y` is closed,
   nonempty whenever `∂f(y)` is nonempty, satisfies
   `subdifferential (innerₗ E) f y = closure (convexHull ℝ (gradClusterSet f y)) +
   Optimization.normalCone (closure {x | f x ≠ ⊤}) y` when `f` is lower semicontinuous, and
   reduces to `convexHull ℝ (gradClusterSet f y)` on `interior {x | f x ≠ ⊤}`.
4. **Concrete witnesses and sharpness on `ℝ`**: interval relative-interior kernels and two-point
   barycentric measures on `[0, 1]`, `|·|` at `0` (requiring `convexHull`), `ι_{[0, ∞)}` at `0`
   (requiring `Optimization.normalCone`), and a non-lsc counterexample to subdifferential inclusion.

## Main declarations

* `ConvexAnalysis.intrinsicInteriorSubset`, `ConvexAnalysis.intrinsicInteriorSubset_def`,
  `ConvexAnalysis.mem_intrinsicInteriorSubset_iff`,
  `ConvexAnalysis.self_mem_intrinsicInteriorSubset`,
  `ConvexAnalysis.intrinsicInteriorSubset_subset`,
  `ConvexAnalysis.intrinsicInteriorSubset_eq_empty_of_notMem`,
  `ConvexAnalysis.convex_intrinsicInteriorSubset`,
  `ConvexAnalysis.subset_intrinsicInteriorSubset_of_mem_intrinsicInterior`,
  `ConvexAnalysis.subset_intrinsicInteriorSubset_of_convex_of_mem_intrinsicInterior`,
  `ConvexAnalysis.mem_intrinsicInterior_intrinsicInteriorSubset`,
  `ConvexAnalysis.mem_intrinsicInterior_iff_forall_exists_pos_add_smul_mem`,
  `ConvexAnalysis.intrinsicInteriorSubset_eq_self_iff_mem_intrinsicInterior`,
  `ConvexAnalysis.isClosed_intrinsicInteriorSubset`.
* `ConvexAnalysis.integral_mem_of_support_subset_isClosed_convex`,
  `ConvexAnalysis.support_subset_intrinsicInteriorSubset_integral`.
* `ConvexAnalysis.gradClusterSet`, `ConvexAnalysis.gradClusterSet_def`,
  `ConvexAnalysis.mem_gradClusterSet_iff`,
  `ConvexAnalysis.isClosed_gradClusterSet`, `ConvexAnalysis.gradClusterSet_subset_subdifferential`,
  `ConvexAnalysis.gradClusterSet_subset_subdifferential_of_mem_interior`,
  `ConvexAnalysis.normalCone_eq_singleton_zero_of_mem_interior`,
  `ConvexAnalysis.normalCone_closure_eq_singleton_zero_of_mem_interior`,
  `ConvexAnalysis.nonempty_gradClusterSet_of_nonempty_subdifferential`,
  `ConvexAnalysis.subdifferential_eq_closure_convexHull_gradClusterSet_add_normalCone`,
  `ConvexAnalysis.subdifferential_eq_convexHull_gradClusterSet_of_mem_interior`.
* `ConvexAnalysis.intrinsicInteriorSubset_Icc_zero_one_zero`,
  `ConvexAnalysis.intrinsicInteriorSubset_Icc_zero_one_half`,
  `ConvexAnalysis.support_barycentricBalayageMeasure_subset_Icc`,
  `ConvexAnalysis.gradClusterSet_abs_zero`,
  `ConvexAnalysis.subdifferential_abs_zero_eq_Icc`,
  `ConvexAnalysis.gradClusterSet_erealIndicator_Ici_zero`,
  `ConvexAnalysis.normalCone_Ici_zero`, `ConvexAnalysis.subdifferential_erealIndicator_Ici_zero`,
  `ConvexAnalysis.mem_gradClusterSet_and_notMem_subdifferential_of_not_lsc`.

## References

* Dmitry Kramkov, Mihai Sîrbu, *Backward martingale transport and Fitzpatrick functions in
  pseudo-Euclidean spaces*, arXiv:2209.04664 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

/-! ### 1. Relative-Interior Kernel of a Convex Set -/

section IntrinsicInteriorSubsetAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- The *relative-interior kernel* of `C : Set E` at `x : E`: the points `y ∈ C` past `x` along
the ray from `y` through `x` that still remain in `C` for some positive step `ε`. When `C` is
convex and finite-dimensional with `x ∈ C`, this is the largest convex subset of `C` containing `x`
in its relative interior. -/
def intrinsicInteriorSubset (C : Set E) (x : E) : Set E :=
  {y ∈ C | ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ C}

/-- Definitional unfolding of `ConvexAnalysis.intrinsicInteriorSubset`. -/
theorem intrinsicInteriorSubset_def (C : Set E) (x : E) :
    intrinsicInteriorSubset C x = {y ∈ C | ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ C} := rfl

/-- Membership characterization for `ConvexAnalysis.intrinsicInteriorSubset`. -/
@[simp, grind =]
theorem mem_intrinsicInteriorSubset_iff {C : Set E} {x y : E} :
    y ∈ intrinsicInteriorSubset C x ↔ y ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ C :=
  Iff.rfl

/-- Every point `x ∈ C` belongs to `intrinsicInteriorSubset C x`. -/
theorem self_mem_intrinsicInteriorSubset {C : Set E} {x : E} (hx : x ∈ C) :
    x ∈ intrinsicInteriorSubset C x :=
  ⟨hx, 1, zero_lt_one, by simpa using hx⟩

/-- `intrinsicInteriorSubset C x` is contained in `C`. -/
theorem intrinsicInteriorSubset_subset (C : Set E) (x : E) :
    intrinsicInteriorSubset C x ⊆ C := fun _ hy ↦ hy.1

/-- For a convex set `C`, if `x ∉ C`, then `intrinsicInteriorSubset C x = ∅`. -/
theorem intrinsicInteriorSubset_eq_empty_of_notMem {C : Set E} (hC : Convex ℝ C) {x : E}
    (hx : x ∉ C) : intrinsicInteriorSubset C x = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ hx ?_
  obtain ⟨hyC, ε, hε, hzC⟩ := mem_intrinsicInteriorSubset_iff.mp hy
  have hx_eq : (ε / (1 + ε)) • y + (1 / (1 + ε)) • (x + ε • (x - y)) = x := by
    have h1 : (1 + ε) ≠ 0 := by linarith
    calc (ε / (1 + ε)) • y + (1 / (1 + ε)) • (x + ε • (x - y))
        = (1 / (1 + ε)) • x + (ε / (1 + ε)) • x := by
            rw [smul_add, smul_smul, smul_sub]
            have hmul : 1 / (1 + ε) * ε = ε / (1 + ε) := by ring
            rw [hmul]
            abel
      _ = ((1 + ε) / (1 + ε)) • x := by rw [← add_smul, ← add_div]
      _ = x := by rw [div_self h1, one_smul]
  rw [← hx_eq]
  exact hC hyC hzC (by positivity) (by positivity) (by field_simp; ring)

/-- If `C` is convex, then `intrinsicInteriorSubset C x` is convex for every `x`. -/
theorem convex_intrinsicInteriorSubset {C : Set E} (hC : Convex ℝ C) (x : E) :
    Convex ℝ (intrinsicInteriorSubset C x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨hy₁C, ε₁, hε₁, hz₁⟩ := mem_intrinsicInteriorSubset_iff.mp hy₁
  obtain ⟨hy₂C, ε₂, hε₂, hz₂⟩ := mem_intrinsicInteriorSubset_iff.mp hy₂
  have hxC : x ∈ C := by
    by_contra hx
    rw [intrinsicInteriorSubset_eq_empty_of_notMem hC hx] at hy₁
    exact hy₁
  set ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hstep {y : E} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hle : ε ≤ ε₀) (hz : x + ε₀ • (x - y) ∈ C) :
      x + ε • (x - y) ∈ C := by
    have hcombo : (1 - ε / ε₀) • x + (ε / ε₀) • (x + ε₀ • (x - y)) = x + ε • (x - y) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hε₀.ne', sub_smul, one_smul]
      abel
    rw [← hcombo]
    exact hC hxC hz (sub_nonneg.mpr ((div_le_one hε₀).mpr hle)) (div_nonneg hε.le hε₀.le)
      (sub_add_cancel _ _)
  have h1 := hstep hε₁ (min_le_left _ _) hz₁
  have h2 := hstep hε₂ (min_le_right _ _) hz₂
  refine ⟨hC hy₁C hy₂C ha hb hab, ε, hε, ?_⟩
  have hcomb : a • (x + ε • (x - y₁)) + b • (x + ε • (x - y₂)) =
      x + ε • (x - (a • y₁ + b • y₂)) := by
    have hx_split : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    calc a • (x + ε • (x - y₁)) + b • (x + ε • (x - y₂))
        = (a • x + b • x) + ε • ((a • x + b • x) - (a • y₁ + b • y₂)) := by module
      _ = x + ε • (x - (a • y₁ + b • y₂)) := by rw [hx_split]
  rw [← hcomb]
  exact hC h1 h2 ha hb hab

end IntrinsicInteriorSubsetAlgebra

section IntrinsicInteriorSubsetNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Any subset `A ⊆ C` with `x ∈ intrinsicInterior ℝ A` is contained in
`intrinsicInteriorSubset C x`. -/
theorem subset_intrinsicInteriorSubset_of_mem_intrinsicInterior {C A : Set E} {x : E}
    (hAC : A ⊆ C) (hxA : x ∈ intrinsicInterior ℝ A) : A ⊆ intrinsicInteriorSubset C x := by
  intro y hyA
  have hxA_mem : x ∈ A := intrinsicInterior_subset hxA
  have hv : x - y ∈ (affineSpan ℝ A).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hxA_mem hyA
  obtain ⟨ε, hεA, hεpos⟩ := (((eventually_add_smul_mem_of_mem_intrinsicInterior hxA hv).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨hAC hyA, ε, mem_Ioi.mp hεpos, hAC hεA⟩

/-- Every convex subset `A ⊆ C` with `x ∈ intrinsicInterior ℝ A` is contained in
`intrinsicInteriorSubset C x`. -/
theorem subset_intrinsicInteriorSubset_of_convex_of_mem_intrinsicInterior {C A : Set E} {x : E}
    (_hA : Convex ℝ A) (hAC : A ⊆ C) (hxA : x ∈ intrinsicInterior ℝ A) :
    A ⊆ intrinsicInteriorSubset C x :=
  subset_intrinsicInteriorSubset_of_mem_intrinsicInterior hAC hxA

end IntrinsicInteriorSubsetNormed

section IntrinsicInteriorSubsetFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- In a finite-dimensional real normed space, if `C` is convex and `x ∈ C`, then `x` lies in
the relative interior of `intrinsicInteriorSubset C x`. -/
theorem mem_intrinsicInterior_intrinsicInteriorSubset {C : Set E} (hC : Convex ℝ C) {x : E}
    (hx : x ∈ C) : x ∈ intrinsicInterior ℝ (intrinsicInteriorSubset C x) := by
  set B : Set E := intrinsicInteriorSubset C x
  have hB_conv : Convex ℝ B := convex_intrinsicInteriorSubset hC x
  have hB_ne : B.Nonempty := ⟨x, self_mem_intrinsicInteriorSubset hx⟩
  obtain ⟨y, hy⟩ := hB_ne.intrinsicInterior hB_conv
  have hyB : y ∈ B := intrinsicInterior_subset hy
  obtain ⟨_, ε, hε, hzC⟩ := mem_intrinsicInteriorSubset_iff.mp hyB
  set z : E := x + ε • (x - y)
  have hzB : z ∈ B := by
    refine ⟨hzC, ε⁻¹, inv_pos.mpr hε, ?_⟩
    have heq : x + ε⁻¹ • (x - z) = y := by
      have hxz : x - z = -(ε • (x - y)) := by dsimp [z]; abel
      rw [hxz, smul_neg, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      abel
    rw [heq]
    exact intrinsicInteriorSubset_subset C x hyB
  have hx_seg : x ∈ openSegment ℝ y z := by
    refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
    have h1 : (1 + ε) ≠ 0 := by linarith
    dsimp [z]
    rw [smul_add, smul_smul, smul_sub]
    have hmul : 1 / (1 + ε) * ε = ε / (1 + ε) := by ring
    rw [hmul]
    calc (ε / (1 + ε)) • y + ((1 / (1 + ε)) • x + ((ε / (1 + ε)) • x - (ε / (1 + ε)) • y))
        = (1 / (1 + ε) + ε / (1 + ε)) • x := by rw [add_smul]; abel
      _ = ((1 + ε) / (1 + ε)) • x := by rw [add_div]
      _ = x := by rw [div_self h1, one_smul]
  exact hB_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hy (subset_intrinsicClosure hzB) hx_seg

/-- In a finite-dimensional real normed space, a point `x ∈ A` of a convex set `A` lies in
`intrinsicInterior ℝ A` if and only if every `y ∈ A` extends past `x` inside `A`. -/
theorem mem_intrinsicInterior_iff_forall_exists_pos_add_smul_mem {A : Set E} (hA : Convex ℝ A)
    {x : E} (hx : x ∈ A) :
    x ∈ intrinsicInterior ℝ A ↔ ∀ y ∈ A, ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ A := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · exact (mem_intrinsicInteriorSubset_iff.mp
      (subset_intrinsicInteriorSubset_of_convex_of_mem_intrinsicInterior hA Subset.rfl h hy)).2
  · have heq : intrinsicInteriorSubset A x = A :=
      Subset.antisymm (intrinsicInteriorSubset_subset A x) fun y hy ↦ ⟨hy, h y hy⟩
    simpa [heq] using mem_intrinsicInterior_intrinsicInteriorSubset hA hx

/-- For a convex set `C` in a finite-dimensional real normed space and `x ∈ C`,
`intrinsicInteriorSubset C x = C` holds if and only if `x ∈ intrinsicInterior ℝ C`. -/
theorem intrinsicInteriorSubset_eq_self_iff_mem_intrinsicInterior {C : Set E} (hC : Convex ℝ C)
    {x : E} (hx : x ∈ C) :
    intrinsicInteriorSubset C x = C ↔ x ∈ intrinsicInterior ℝ C := by
  refine ⟨fun h ↦ h ▸ mem_intrinsicInterior_intrinsicInteriorSubset hC hx, fun hxri ↦ ?_⟩
  exact Subset.antisymm (intrinsicInteriorSubset_subset C x)
    (subset_intrinsicInteriorSubset_of_convex_of_mem_intrinsicInterior hC Subset.rfl hxri)

/-- In a finite-dimensional real normed space, if `C` is closed and convex, then
`intrinsicInteriorSubset C x` is closed for every `x`. -/
theorem isClosed_intrinsicInteriorSubset {C : Set E} (hC : Convex ℝ C) (hCcl : IsClosed C)
    (x : E) : IsClosed (intrinsicInteriorSubset C x) := by
  by_cases hx : x ∈ C
  · set B : Set E := intrinsicInteriorSubset C x
    have hB_conv : Convex ℝ B := convex_intrinsicInteriorSubset hC x
    have hA_conv : Convex ℝ (closure B) := hB_conv.closure
    have hAC : closure B ⊆ C := closure_minimal (intrinsicInteriorSubset_subset C x) hCcl
    have hspan : affineSpan ℝ B = affineSpan ℝ (closure B) := by
      refine le_antisymm (affineSpan_mono ℝ subset_closure) (affineSpan_le.mpr ?_)
      exact closure_minimal (subset_affineSpan ℝ B) (affineSpan ℝ B).isClosed_of_finiteDimensional
    have hxA : x ∈ intrinsicInterior ℝ (closure B) :=
      intrinsicInterior_mono_of_affineSpan_eq subset_closure hspan
        (mem_intrinsicInterior_intrinsicInteriorSubset hC hx)
    have hcl_sub : closure B ⊆ B :=
      subset_intrinsicInteriorSubset_of_convex_of_mem_intrinsicInterior hA_conv hAC hxA
    exact closure_subset_iff_isClosed.mp hcl_sub
  · rw [intrinsicInteriorSubset_eq_empty_of_notMem hC hx]
    exact isClosed_empty

end IntrinsicInteriorSubsetFiniteDim

/-! ### 2. Barycenter Inclusion and Support Localization -/

section BarycenterSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- If `C` is closed and convex and `μ` has a finite first moment with `μ.support ⊆ C`, then the
barycenter `∫ x, x ∂μ` belongs to `C`. -/
theorem integral_mem_of_support_subset_isClosed_convex {C : Set E} (hC : Convex ℝ C)
    (hCcl : IsClosed C) {μ : Measure E} (hμ : ProbabilityTheory.HasFiniteFirstMoment μ)
    (hsupp : μ.support ⊆ C) : (∫ x, x ∂μ) ∈ C := by
  have := hμ.isProbabilityMeasure
  exact hC.integral_mem hCcl
    (Filter.Eventually.mono μ.support_mem_ae fun _ hx ↦ hsupp hx) hμ.integrable_id

/-- If `C` is closed and convex and `μ` has a finite first moment with `μ.support ⊆ C`, then
`μ.support` lies inside `intrinsicInteriorSubset C (∫ x, x ∂μ)`. -/
theorem support_subset_intrinsicInteriorSubset_integral {C : Set E} (hC : Convex ℝ C)
    (hCcl : IsClosed C) {μ : Measure E} (hμ : ProbabilityTheory.HasFiniteFirstMoment μ)
    (hsupp : μ.support ⊆ C) : μ.support ⊆ intrinsicInteriorSubset C (∫ x, x ∂μ) := by
  have := hμ.isProbabilityMeasure
  set v : E := ∫ x, x ∂μ
  set D : Set E := closure (convexHull ℝ μ.support)
  have hsupp_D : μ.support ⊆ D := (subset_convexHull ℝ μ.support).trans subset_closure
  have hD_conv : Convex ℝ D := (convex_convexHull ℝ μ.support).closure
  have hD_cl : IsClosed D := isClosed_closure
  have hD_C : D ⊆ C := closure_minimal (convexHull_min hsupp hC) hCcl
  have hvD : v ∈ D := integral_mem_of_support_subset_isClosed_convex hD_conv hD_cl hμ hsupp_D
  have hD_ne : D.Nonempty := (μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)).mono hsupp_D
  have hv_ri : v ∈ intrinsicInterior ℝ D := by
    by_contra hv_not_ri
    set V := (affineSpan ℝ D).direction
    set S : Set V := {w : V | v + (w : E) ∈ D}
    have hS_conv : Convex ℝ S := convex_setOf_add_mem hD_conv
    have h0_not_int : (0 : V) ∉ interior S := by
      intro h0
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
      refine hv_not_ri (mem_intrinsicInterior_iff_eventually.mpr ⟨subset_affineSpan ℝ D hvD, ?_⟩)
      filter_upwards [Metric.ball_mem_nhds v hr] with y hy hyA
      have hy_dir : y - v ∈ V :=
        AffineSubspace.vsub_mem_direction hyA (subset_affineSpan ℝ D hvD)
      have hw : (⟨y - v, hy_dir⟩ : V) ∈ ball (0 : V) r := by
        rw [mem_ball, dist_zero_right]
        change ‖y - v‖ < r
        simpa [dist_eq_norm] using mem_ball.mp hy
      have hwS : v + (y - v) ∈ D := hball hw
      rwa [add_sub_cancel] at hwS
    obtain ⟨y₀, hy₀⟩ := hD_ne.intrinsicInterior hD_conv
    let w₀ : V := ⟨y₀ - v, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ D (intrinsicInterior_subset hy₀)) (subset_affineSpan ℝ D hvD)⟩
    have hw₀_int : w₀ ∈ interior S := by
      refine mem_interior_iff_mem_nhds.mpr ?_
      have hnhds := setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hy₀
      have hcont : Continuous fun w : V ↦ w - w₀ := continuous_id.sub continuous_const
      refine Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds (by simpa using hnhds))
        fun w hw ↦ ?_
      change y₀ + ((w - w₀ : V) : E) ∈ D at hw
      have heq : y₀ + ((w - w₀ : V) : E) = v + (w : E) := by
        change y₀ + ((w : E) - (y₀ - v)) = v + (w : E)
        abel
      rwa [heq] at hw
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hS_conv.interior isOpen_interior h0_not_int
    have hφ_w₀ : 0 < φ w₀ := by simpa using hφ w₀ hw₀_int
    have hφ_nonneg : ∀ w ∈ S, 0 ≤ φ w := by
      intro w hwS
      have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < φ ((1 - t) • w + t • w₀) := fun t ht ↦ by
        have hmem : (1 - t) • w + t • w₀ ∈ interior S := by
          have := hS_conv.openSegment_interior_self_subset_interior hw₀_int hwS
          exact this ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, by ring, by rw [add_comm]⟩
        simpa using hφ _ hmem
      have hc : Continuous fun t : ℝ ↦ φ ((1 - t) • w + t • w₀) := by fun_prop
      have hlim : Tendsto (fun t : ℝ ↦ φ ((1 - t) • w + t • w₀)) (𝓝[>] 0) (𝓝 (φ w)) := by
        have h0 : φ (((1 : ℝ) - 0) • w + (0 : ℝ) • w₀) = φ w := by simp
        exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact (hseg t ht).le
    obtain ⟨L, hL⟩ := φ.toLinearMap.exists_extend
    have hL_apply : ∀ w : V, L (w : E) = φ w := fun w ↦ by
      simpa using LinearMap.congr_fun hL w
    let ℓ : E →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
    have hℓ_sub : ∀ z ∈ D, ℓ v ≤ ℓ z := fun z hzD ↦ by
      have hz_dir : z - v ∈ V :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hzD) (subset_affineSpan ℝ D hvD)
      have hzS : (⟨z - v, hz_dir⟩ : V) ∈ S := by
        change v + (z - v) ∈ D
        rwa [add_sub_cancel]
      have h0le : 0 ≤ ℓ (z - v) := by
        change 0 ≤ L ((⟨z - v, hz_dir⟩ : V) : E)
        rw [hL_apply]
        exact hφ_nonneg ⟨z - v, hz_dir⟩ hzS
      rw [ℓ.map_sub] at h0le
      linarith
    have hint_ℓ : Integrable (fun x ↦ ℓ x - ℓ v) μ :=
      (ℓ.integrable_comp hμ.integrable_id).sub (integrable_const _)
    have hint_zero : ∫ x, (ℓ x - ℓ v) ∂μ = 0 := by
      have hcomp : Integrable (fun x ↦ ℓ x) μ := ℓ.integrable_comp hμ.integrable_id
      have hcomm : (∫ x, ℓ x ∂μ) = ℓ (∫ x, x ∂μ) := ℓ.integral_comp_comm hμ.integrable_id
      rw [integral_sub hcomp (integrable_const _), hcomm, integral_const, probReal_univ, one_smul]
      exact sub_self (ℓ v)
    have hae_nonneg : 0 ≤ᵐ[μ] fun x ↦ ℓ x - ℓ v :=
      Filter.Eventually.mono μ.support_mem_ae fun x hx ↦ sub_nonneg.mpr (hℓ_sub x (hsupp_D hx))
    have hae_zero : ∀ᵐ x ∂μ, ℓ x - ℓ v = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_ℓ).mp hint_zero
    have hsupp_H : μ.support ⊆ {x | ℓ x = ℓ v} :=
      μ.support_subset_of_isClosed (isClosed_eq ℓ.continuous continuous_const)
        (hae_zero.mono fun _ hx ↦ sub_eq_zero.mp hx)
    have hD_H : D ⊆ {x | ℓ x = ℓ v} :=
      closure_minimal
        (convexHull_min hsupp_H ((convex_singleton (ℓ v)).linear_preimage ℓ.toLinearMap))
        (isClosed_eq ℓ.continuous continuous_const)
    have hy₀_eq : ℓ y₀ = ℓ v := hD_H (intrinsicInterior_subset hy₀)
    have hφ0 : φ w₀ = 0 := by
      have hLw := hL_apply w₀
      change ℓ (y₀ - v) = φ w₀ at hLw
      rw [ℓ.map_sub, hy₀_eq, sub_self] at hLw
      exact hLw.symm
    linarith
  exact hsupp_D.trans
    (subset_intrinsicInteriorSubset_of_convex_of_mem_intrinsicInterior hD_conv hD_C hv_ri)

end BarycenterSupport

/-! ### 3. Gradient Cluster Sets and Rockafellar's Theorem 25.6 -/

section GradClusterSetBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The *gradient cluster set* of `f : E → EReal` at `y : E`: the set of limits
`gradient (fun x ↦ (f x).toReal) (u n) → z` along sequences `u n → y` of differentiability points
lying in `interior {x | f x ≠ ⊤}`. -/
def gradClusterSet (f : E → EReal) (y : E) : Set E :=
  {z | ∃ u : ℕ → E, Tendsto u atTop (𝓝 y) ∧
    (∀ n, u n ∈ interior {x | f x ≠ ⊤} ∧ DifferentiableAt ℝ (fun x ↦ (f x).toReal) (u n)) ∧
    Tendsto (fun n ↦ gradient (fun x ↦ (f x).toReal) (u n)) atTop (𝓝 z)}

/-- Definitional unfolding of `ConvexAnalysis.gradClusterSet`. -/
theorem gradClusterSet_def (f : E → EReal) (y : E) :
    gradClusterSet f y = {z | ∃ u : ℕ → E, Tendsto u atTop (𝓝 y) ∧
      (∀ n, u n ∈ interior {x | f x ≠ ⊤} ∧ DifferentiableAt ℝ (fun x ↦ (f x).toReal) (u n)) ∧
      Tendsto (fun n ↦ gradient (fun x ↦ (f x).toReal) (u n)) atTop (𝓝 z)} := rfl

/-- Membership characterization for `ConvexAnalysis.gradClusterSet`. -/
@[simp, grind =]
theorem mem_gradClusterSet_iff {f : E → EReal} {y z : E} :
    z ∈ gradClusterSet f y ↔ ∃ u : ℕ → E, Tendsto u atTop (𝓝 y) ∧
      (∀ n, u n ∈ interior {x | f x ≠ ⊤} ∧ DifferentiableAt ℝ (fun x ↦ (f x).toReal) (u n)) ∧
      Tendsto (fun n ↦ gradient (fun x ↦ (f x).toReal) (u n)) atTop (𝓝 z) := Iff.rfl

/-- `gradClusterSet f y` is always closed in `E`. -/
theorem isClosed_gradClusterSet (f : E → EReal) (y : E) : IsClosed (gradClusterSet f y) := by
  refine closure_subset_iff_isClosed.mp fun z hz ↦ ?_
  have hstep : ∀ n : ℕ, ∃ v : E,
      v ∈ interior {x | f x ≠ ⊤} ∧ DifferentiableAt ℝ (fun x ↦ (f x).toReal) v ∧
        dist v y < 1 / ((n : ℝ) + 1) ∧
        dist (gradient (fun x ↦ (f x).toReal) v) z < 2 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨w, hw, hw_dist⟩ := Metric.mem_closure_iff.mp hz (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨u, hu_lim, hu_diff, hg_lim⟩ := mem_gradClusterSet_iff.mp hw
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_lim (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hg_lim (1 / ((n : ℝ) + 1)) hpos
    refine ⟨u (max N₁ N₂), (hu_diff _).1, (hu_diff _).2, hN₁ _ (le_max_left _ _), ?_⟩
    have h1 := hN₂ _ (le_max_right N₁ N₂)
    have h2 : dist w z < 1 / ((n : ℝ) + 1) := by simpa [dist_comm] using hw_dist
    have hsum : 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
    linarith [dist_triangle (gradient (fun x ↦ (f x).toReal) (u (max N₁ N₂))) w z]
  choose v hv_int hv_diff hv_y hv_z using hstep
  refine ⟨v, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun n ↦ ⟨hv_int n, hv_diff n⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hv_y n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hn ↦ (hv_z n).trans_le ?_⟩
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have h2 : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    linarith

end GradClusterSetBasic

section NormalConeInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At an interior point of a set `S`, the normal cone `Optimization.normalCone S y` reduces to
`{0}`. -/
theorem normalCone_eq_singleton_zero_of_mem_interior {S : Set E} {y : E} (hy : y ∈ interior S) :
    Optimization.normalCone S y = {0} := by
  refine Subset.antisymm (fun v hv ↦ ?_)
    (singleton_subset_iff.mpr (Optimization.zero_mem_normalCone (interior_subset hy)))
  rw [mem_singleton_iff]
  by_contra hv0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set x : E := y + (r / 2 / ‖v‖) • v
  have hx_mem : x ∈ S := hball <| by
    rw [mem_ball, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2 / ‖v‖), div_mul_cancel₀ _ hvn.ne']
    linarith
  have hle := (Optimization.mem_normalCone_iff.mp hv).2 x hx_mem
  have hpos : 0 < ⟪v, x - y⟫_ℝ := by
    rw [show x - y = (r / 2 / ‖v‖) • v by simp [x], real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_eq_mul_div]
    have : r / 2 * ‖v‖ ^ 2 / ‖v‖ = (r / 2) * ‖v‖ := by field_simp [hvn.ne']
    rw [this]
    positivity
  linarith

/-- At an interior point of `S`, the normal cone to `closure S` reduces to `{0}`. -/
theorem normalCone_closure_eq_singleton_zero_of_mem_interior {S : Set E} {y : E}
    (hy : y ∈ interior S) : Optimization.normalCone (closure S) y = {0} :=
  normalCone_eq_singleton_zero_of_mem_interior (interior_mono subset_closure hy)

end NormalConeInterior

section GradClusterSubdiffInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a convex lower semicontinuous `f : E → EReal` never taking `⊥` on a complete real inner
product space, every gradient cluster point at `y` belongs to `subdifferential (innerₗ E) f y`. -/
theorem gradClusterSet_subset_subdifferential [CompleteSpace E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) (y : E) :
    gradClusterSet f y ⊆ subdifferential (innerₗ E) f y := by
  intro z hz
  obtain ⟨u, hu_lim, hu_diff, hg_lim⟩ := mem_gradClusterSet_iff.mp hz
  set g : ℕ → E := fun n ↦ gradient (fun x ↦ (f x).toReal) (u n)
  have hg_sub : ∀ n, g n ∈ subdifferential (innerₗ E) f (u n) := fun n ↦
    gradient_toReal_mem_subdifferential hconv hbot (interior_subset (hu_diff n).1) (hu_diff n).2
  have hle_dom : ∀ x' : E, f x' ≠ ⊤ →
      f y ≤ (((f x').toReal - ⟪x' - y, z⟫_ℝ : ℝ) : EReal) := by
    intro x' hx'
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    have hu_lt : ∀ᶠ n in atTop, (r : EReal) < f (u n) :=
      hu_lim.eventually (hlsc.lowerSemicontinuousAt y (r : EReal) hr2)
    have h_ineq : ∀ᶠ n in atTop, r < (f x').toReal - ⟪x' - u n, g n⟫_ℝ := by
      filter_upwards [hu_lt] with n hn
      have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hg_sub n) hx'
      simp only [innerₗ_apply_apply] at hsub
      have hrf : r < (f (u n)).toReal := by
        rw [← EReal.coe_toReal (interior_subset (hu_diff n).1) (hbot _)] at hn
        exact EReal.coe_lt_coe_iff.mp hn
      linarith
    have hlim : Tendsto (fun n ↦ (f x').toReal - ⟪x' - u n, g n⟫_ℝ) atTop
        (𝓝 ((f x').toReal - ⟪x' - y, z⟫_ℝ)) :=
      tendsto_const_nhds.sub (((tendsto_const_nhds (x := x')).sub hu_lim).inner hg_lim)
    have hge : r ≤ (f x').toReal - ⟪x' - y, z⟫_ℝ :=
      ge_of_tendsto hlim (h_ineq.mono fun _ h ↦ h.le)
    exact not_le_of_gt (EReal.coe_lt_coe_iff.mp hr1) hge
  have hy_top : f y ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle_dom (u 0) (interior_subset (hu_diff 0).1))
  refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hy_top).mpr fun x' hx' ↦ ?_
  have h := hle_dom x' hx'
  rw [← EReal.coe_toReal hy_top (hbot y), EReal.coe_le_coe_iff] at h
  rw [innerₗ_apply_apply]
  linarith

/-- At any `y ∈ interior {x | f x ≠ ⊤}`, `gradClusterSet f y ⊆ subdifferential (innerₗ E) f y`
holds in finite dimension without assuming global lower semicontinuity. -/
theorem gradClusterSet_subset_subdifferential_of_mem_interior [FiniteDimensional ℝ E]
    {f : E → EReal} (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {y : E} (hy : y ∈ interior {x | f x ≠ ⊤}) :
    gradClusterSet f y ⊆ subdifferential (innerₗ E) f y := by
  intro z hz
  obtain ⟨u, hu_lim, hu_diff, hg_lim⟩ := mem_gradClusterSet_iff.mp hz
  set g : ℕ → E := fun n ↦ gradient (fun x ↦ (f x).toReal) (u n)
  have hg_sub : ∀ n, g n ∈ subdifferential (innerₗ E) f (u n) := fun n ↦
    gradient_toReal_mem_subdifferential hconv hbot (interior_subset (hu_diff n).1) (hu_diff n).2
  have hf_cont : Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f y).toReal) :=
    ((convexOn_toReal hconv hbot).continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hy)).tendsto.comp hu_lim
  refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot
    (interior_subset hy)).mpr fun x' hx' ↦ ?_
  have h_le : ∀ n, (f (u n)).toReal + ⟪x' - u n, g n⟫_ℝ ≤ (f x').toReal := fun n ↦ by
    simpa only [innerₗ_apply_apply] using
      toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hg_sub n) hx'
  have hlim : Tendsto (fun n ↦ (f (u n)).toReal + ⟪x' - u n, g n⟫_ℝ) atTop
      (𝓝 ((f y).toReal + ⟪x' - y, z⟫_ℝ)) :=
    hf_cont.add (((tendsto_const_nhds (x := x')).sub hu_lim).inner hg_lim)
  simpa only [innerₗ_apply_apply] using le_of_tendsto hlim (Eventually.of_forall h_le)

end GradClusterSubdiffInclusion

section RockafellarHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform gradient norm bound inside a cone around `[y, z]` when `z ∈ interior {x | f x ≠ ⊤}`
and `z_star ∈ ∂f(y)`. -/
private lemma norm_gradient_le_cone_of_mem_subdifferential {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {y z_star z : E} (hz_sub : z_star ∈ subdifferential (innerₗ E) f y)
    {r_z M_z : ℝ} (hr_z : 0 < r_z) (hball : closedBall z r_z ⊆ interior {x | f x ≠ ⊤})
    (hM_z : ∀ w ∈ closedBall z r_z, ‖(f w).toReal‖ ≤ M_z)
    {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) {w : E} (hw : ‖w‖ ≤ σ * (r_z / 4)) :
    let u := y + σ • (z - y) + w
    u ∈ interior {x | f x ≠ ⊤} ∧
      (DifferentiableAt ℝ (fun x ↦ (f x).toReal) u →
        (r_z / 4) * ‖gradient (fun x ↦ (f x).toReal) u‖ ≤
          M_z - (f y).toReal - ⟪z - y, z_star⟫_ℝ + (r_z / 4) * ‖z_star‖) := by
  set D : Set E := {x | f x ≠ ⊤}
  have hD_conv : Convex ℝ D := convex_setOf_ne_top hconv
  have hyD : y ∈ D := ne_top_of_mem_subdifferential (innerₗ E) hz_sub
  set u : E := y + σ • (z - y) + w
  have hσ_ne : σ ≠ 0 := hσ.1.ne'
  have hz_ball : z + σ⁻¹ • w ∈ closedBall z r_z := by
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.1.le),
      inv_mul_le_iff₀ hσ.1]
    nlinarith [mul_pos hσ.1 hr_z]
  have hu_eq : u = y + σ • ((z + σ⁻¹ • w) - y) := by
    dsimp only [u]
    rw [show (z + σ⁻¹ • w) - y = (z - y) + σ⁻¹ • w by abel, smul_add, smul_smul,
      mul_inv_cancel₀ hσ_ne, one_smul, add_assoc]
  have hu_int : u ∈ interior D := hu_eq ▸ hD_conv.add_smul_sub_mem_interior hyD (hball hz_ball) hσ
  refine ⟨hu_int, fun hd ↦ ?_⟩
  set g : E := gradient (fun x ↦ (f x).toReal) u
  rcases eq_or_ne g 0 with hg0 | hgn
  · have hzy := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hz_sub
      (interior_subset (hball (mem_closedBall_self hr_z.le)))
    simp only [innerₗ_apply_apply] at hzy
    have hzM : (f z).toReal ≤ M_z :=
      (abs_le.mp (Real.norm_eq_abs _ ▸ hM_z z (mem_closedBall_self hr_z.le))).2
    rw [hg0, norm_zero, mul_zero]
    nlinarith [norm_nonneg z_star]
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hgn
  have hg_sub : g ∈ subdifferential (innerₗ E) f u :=
    gradient_toReal_mem_subdifferential hconv hbot (interior_subset hu_int) hd
  set z' : E := z + (r_z / 2 / ‖g‖) • g
  have hz'_ball : z' ∈ closedBall z r_z := by
    rw [mem_closedBall, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ r_z / 2 / ‖g‖), div_mul_cancel₀ _ hgn_pos.ne']
    linarith
  have hgy := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hg_sub hyD
  have hgz' := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hg_sub
    (interior_subset (hball hz'_ball))
  have hz_star_u := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hz_sub
    (interior_subset hu_int)
  simp only [innerₗ_apply_apply] at hgy hgz' hz_star_u
  have hz'_le : (f z').toReal ≤ M_z :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using hM_z z' hz'_ball)).2
  have hcomb : (1 - σ) • (y - u) + σ • (z' - u) = -w + (σ * (r_z / 2 / ‖g‖)) • g := by
    dsimp only [u, z']
    module
  have hinner_comb : (1 - σ) * ⟪y - u, g⟫_ℝ + σ * ⟪z' - u, g⟫_ℝ =
      -⟪w, g⟫_ℝ + σ * (r_z / 2) * ‖g‖ := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcomb, inner_add_left,
      inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hdiv : σ * (r_z / 2 / ‖g‖) * ‖g‖ ^ 2 = σ * (r_z / 2) * ‖g‖ := by
      field_simp [hgn_pos.ne']
    rw [hdiv]
  have hw_g : -⟪w, g⟫_ℝ ≥ -(‖w‖ * ‖g‖) := by
    have := abs_le.mp (abs_real_inner_le_norm w g)
    linarith
  have hw_z : ⟪w, z_star⟫_ℝ ≥ -(‖w‖ * ‖z_star‖) := by
    have := abs_le.mp (abs_real_inner_le_norm w z_star)
    linarith
  have hux : u - y = σ • (z - y) + w := by dsimp [u]; abel
  rw [hux, inner_add_left, real_inner_smul_left] at hz_star_u
  have hmix : (f u).toReal + ((1 - σ) * ⟪y - u, g⟫_ℝ + σ * ⟪z' - u, g⟫_ℝ) ≤
      (1 - σ) * (f y).toReal + σ * M_z := by
    have h1 := mul_le_mul_of_nonneg_left hgy (sub_nonneg.mpr hσ.2)
    have h2 := mul_le_mul_of_nonneg_left (hgz'.trans hz'_le) hσ.1.le
    nlinarith
  rw [hinner_comb] at hmix
  have hwg_le : ‖w‖ * ‖g‖ ≤ σ * (r_z / 4) * ‖g‖ :=
    mul_le_mul_of_nonneg_right hw (norm_nonneg g)
  have hwz_le : ‖w‖ * ‖z_star‖ ≤ σ * (r_z / 4) * ‖z_star‖ :=
    mul_le_mul_of_nonneg_right hw (norm_nonneg z_star)
  have hσ_mul : σ * ((r_z / 4) * ‖g‖) ≤
      σ * (M_z - (f y).toReal - ⟪z - y, z_star⟫_ℝ + (r_z / 4) * ‖z_star‖) := by
    nlinarith
  exact le_of_mul_le_mul_left hσ_mul hσ.1

/-- At an interior point of the effective domain, `gradClusterSet f y` is nonempty via
Rademacher's theorem and local compactness of subgradient images. -/
private lemma exists_mem_gradClusterSet_of_mem_interior {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {y : E} (hy_int : y ∈ interior {x | f x ≠ ⊤}) : (gradClusterSet f y).Nonempty := by
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hy_int)
  have hstep : ∀ k : ℕ, ∃ u : E, u ∈ ball y (min (r / 2) (1 / ((k : ℝ) + 1))) ∧
      DifferentiableAt ℝ (fun x ↦ (f x).toReal) u := fun k ↦ by
    have hs : 0 < min (r / 2) (1 / ((k : ℝ) + 1)) := lt_min (half_pos hr) (by positivity)
    obtain ⟨u, hu_mem, hdu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (measure_ball_pos (Measure.addHaar : Measure E) y hs).ne'
      (ae_restrict_of_ae (ae_eventually_ne_top_and_differentiableAt_toReal hconv hbot))
    have hu_int : u ∈ interior {x | f x ≠ ⊤} := hball <|
      ball_subset_closedBall (ball_subset_ball ((min_le_left _ _).trans (by linarith)) hu_mem)
    exact ⟨u, hu_mem, (hdu (interior_subset hu_int)).2⟩
  choose u hu_mem hu_diff using hstep
  have hu_int : ∀ k, u k ∈ interior {x | f x ≠ ⊤} := fun k ↦ hball <|
    ball_subset_closedBall (ball_subset_ball ((min_le_left _ _).trans (by linarith)) (hu_mem k))
  obtain ⟨R, hR⟩ := exists_norm_le_of_mem_subdifferential hconv hbot
    (isCompact_closedBall y (r / 2)) ((closedBall_subset_closedBall (by linarith)).trans hball)
  have hg_bd : ∀ k, gradient (fun x ↦ (f x).toReal) (u k) ∈ closedBall (0 : E) R := fun k ↦
    mem_closedBall_zero_iff.mpr (hR (u k) (ball_subset_closedBall (ball_subset_ball
      (min_le_left _ _) (hu_mem k))) _ (gradient_toReal_mem_subdifferential hconv hbot
      (interior_subset (hu_int k)) (hu_diff k)))
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq hg_bd
  have hu_lim : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 y) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun j hj ↦ ?_⟩
    have h1 : dist (u (φ j)) y < 1 / ((φ j : ℝ) + 1) :=
      (mem_ball.mp (hu_mem (φ j))).trans_le (min_le_right _ _)
    have hle : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; exact hj.trans (hφ_mono.id_le j))
    linarith
  exact ⟨g, fun j ↦ u (φ j), hu_lim, fun j ↦ ⟨hu_int (φ j), hu_diff (φ j)⟩, hφ_lim⟩

/-- One-dimensional secant-slope bound along a perturbed ray in `interior {x | f x ≠ ⊤}`:
if `q + w + t • e₀ ∈ interior {x | f x ≠ ⊤}` for `t ∈ [0, 2 L]` and `f.toReal` is differentiable
at `u = q + w + r • e₀` with `L < r < 2 L`, then the secant over `[0, L]` is `≤ ⟪∇f(u), e₀⟫`. -/
private lemma secant_le_inner_gradient_along_ray {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {q w e₀ : E} {L r : ℝ} (hL : 0 < L) (hr : r ∈ Ioo L (2 * L))
    (hmem : ∀ t ∈ Icc 0 (2 * L), q + w + t • e₀ ∈ interior {x | f x ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun x ↦ (f x).toReal) (q + w + r • e₀)) :
    ((f (q + w + L • e₀)).toReal - (f (q + w)).toReal) / L ≤
      ⟪gradient (fun x ↦ (f x).toReal) (q + w + r • e₀), e₀⟫_ℝ := by
  set ψ : ℝ → ℝ := fun t ↦ (f (q + w + t • e₀)).toReal
  have hψ_conv : ConvexOn ℝ (Icc 0 (2 * L)) ψ := by
    let A : ℝ →ᵃ[ℝ] E :=
      { toFun := fun t ↦ q + w + t • e₀
        linear := LinearMap.id.smulRight e₀
        map_vadd' := fun p v ↦ by simp [vadd_eq_add, add_smul]; abel }
    refine ((convexOn_toReal hconv hbot).comp_affineMap A).subset (fun t ht ↦ ?_)
      (convex_Icc 0 (2 * L))
    exact (interior_subset (hmem t ht) : A t ∈ {x | f x ≠ ⊤})
  have hψ_deriv : HasDerivAt ψ ⟪gradient (fun x ↦ (f x).toReal) (q + w + r • e₀), e₀⟫_ℝ r := by
    have hline : HasDerivAt (fun t : ℝ ↦ q + w + t • e₀) e₀ r := by
      simpa using ((hasDerivAt_id r).smul_const e₀).const_add (q + w)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt r hline
  have hr_nonneg : 0 ≤ r := by linarith [hL, hr.1]
  have h1 := hψ_conv.slope_mono_adjacent ⟨le_rfl, by positivity⟩ ⟨hr_nonneg, hr.2.le⟩ hL hr.1
  have h2 : (ψ r - ψ L) / (r - L) ≤ ⟪gradient (fun x ↦ (f x).toReal) (q + w + r • e₀), e₀⟫_ℝ := by
    simpa only [slope_def_field] using
      hψ_conv.slope_le_of_hasDerivAt ⟨hL.le, by linarith⟩ ⟨hr_nonneg, hr.2.le⟩ hr.1 hψ_deriv
  simpa only [ψ, zero_smul, add_zero, sub_zero] using h1.trans h2

/-- Single-scale sampling step for `exists_mem_gradClusterSet_inner_ge`: given `z ≠ y` in
`interior {x | f x ≠ ⊤}`, `z_star ∈ ∂f(y)`, and `k : ℕ`, finds a differentiability point `u` near
`y` with uniformly bounded gradient and directional derivative `≥ ⟪z_star, z - y⟫ - η / 2`. -/
private lemma exists_diff_point_near_of_mem_subdifferential {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {y z_star z : E} (hz_sub : z_star ∈ subdifferential (innerₗ E) f y)
    (hz_int : z ∈ interior {x | f x ≠ ⊤}) (hzy : z ≠ y)
    {r_z M_z η : ℝ} (hr_z : 0 < r_z) (hball : closedBall z r_z ⊆ interior {x | f x ≠ ⊤})
    (hM_z : ∀ w ∈ closedBall z r_z, ‖(f w).toReal‖ ≤ M_z) (hη : 0 < η) (k : ℕ) :
    let B : ℝ :=
      max 0 ((M_z - (f y).toReal - ⟪z - y, z_star⟫_ℝ + (r_z / 4) * ‖z_star‖) / (r_z / 4))
    ∃ u : E, u ∈ interior {x | f x ≠ ⊤} ∧ DifferentiableAt ℝ (fun x ↦ (f x).toReal) u ∧
      dist u y ≤ 3 / (3 * ((k : ℝ) + 1)) * ‖z - y‖ +
        (1 / (3 * ((k : ℝ) + 1))) * (r_z / 4) ∧
      ‖gradient (fun x ↦ (f x).toReal) u‖ ≤ B ∧
      ⟪z_star, z - y⟫_ℝ - η / 2 ≤ ⟪gradient (fun x ↦ (f x).toReal) u, z - y⟫_ℝ := by
  set D : Set E := {x | f x ≠ ⊤}; have hD_conv : Convex ℝ D := convex_setOf_ne_top hconv
  have hyD : y ∈ D := ne_top_of_mem_subdifferential (innerₗ E) hz_sub
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have hzy_norm : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  set e₀ : E := ‖z - y‖⁻¹ • (z - y)
  have he₀_mul : ‖z - y‖ • e₀ = z - y := by
    dsimp [e₀]; rw [smul_smul, mul_inv_cancel₀ hzy_norm.ne', one_smul]
  set s_k : ℝ := 1 / (3 * ((k : ℝ) + 1)); have hs_pos : 0 < s_k := by positivity
  have h2s_le : 2 * s_k ≤ 1 := by
    dsimp [s_k]; rw [mul_one_div, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h3s_le : 3 * s_k ≤ 1 := by
    dsimp [s_k]; rw [mul_one_div, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  set q_k : E := y + s_k • (z - y); set m_k : E := y + (2 * s_k) • (z - y)
  set L_k : ℝ := s_k * ‖z - y‖; have hL_pos : 0 < L_k := mul_pos hs_pos hzy_norm
  have hqk_int : q_k ∈ interior D :=
    hD_conv.add_smul_sub_mem_interior hyD hz_int ⟨hs_pos, by linarith⟩
  have hmk_int : m_k ∈ interior D :=
    hD_conv.add_smul_sub_mem_interior hyD hz_int ⟨by positivity, h2s_le⟩
  have hcont_f : ContinuousOn (fun x ↦ (f x).toReal) (interior D) :=
    (convexOn_toReal hconv hbot).continuousOn_interior
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp
    (hcont_f.continuousAt (isOpen_interior.mem_nhds hqk_int)) (s_k * η / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.mp
    (hcont_f.continuousAt (isOpen_interior.mem_nhds hmk_int)) (s_k * η / 4) (by positivity)
  set ρ_k : ℝ := min (s_k * (r_z / 4)) (min δ₁ δ₂)
  have hρ_pos : 0 < ρ_k := lt_min (by positivity) (lt_min hδ₁ hδ₂)
  set U_k : Set E := ⋃ r ∈ Ioo L_k (2 * L_k), ball (q_k + r • e₀) ρ_k
  have hU_open : IsOpen U_k := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hU_ne : U_k.Nonempty := ⟨q_k + ((3 / 2 : ℝ) * L_k) • e₀, mem_biUnion
    ⟨by linarith, by linarith⟩ (mem_ball_self hρ_pos)⟩
  obtain ⟨u, hu_Uk, hdu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU_open.measure_pos Measure.addHaar hU_ne).ne'
    (ae_restrict_of_ae (ae_eventually_ne_top_and_differentiableAt_toReal hconv hbot))
  obtain ⟨r, hr_Ioo, hu_ball⟩ := mem_iUnion₂.mp hu_Uk
  set w : E := u - (q_k + r • e₀)
  have hw_lt : ‖w‖ < ρ_k := by simpa [w, dist_eq_norm] using mem_ball.mp hu_ball
  have hw_cone : ‖w‖ ≤ s_k * (r_z / 4) := hw_lt.le.trans (min_le_left _ _)
  set σ : ℝ := s_k + r / ‖z - y‖
  have hdiv2 : r / ‖z - y‖ < 2 * s_k := (div_lt_iff₀ hzy_norm).mpr (by linarith [hr_Ioo.2])
  have hσ_mem : σ ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith [(lt_div_iff₀ hzy_norm).mpr hr_Ioo.1], by linarith⟩
  have hw_σ : ‖w‖ ≤ σ * (r_z / 4) := hw_cone.trans <| mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (div_nonneg (by linarith [hr_Ioo.1]) hzy_norm.le)) (by positivity)
  have hu_form : u = y + σ • (z - y) + w := by
    have hr_eq : r • e₀ = (r / ‖z - y‖) • (z - y) := by
      dsimp [e₀]; rw [smul_smul, div_eq_mul_inv]
    dsimp [w, q_k, σ]; rw [hr_eq, add_smul]; abel
  have hbd := norm_gradient_le_cone_of_mem_subdifferential hconv hbot hz_sub hr_z hball hM_z
    hσ_mem hw_σ
  rw [← hu_form] at hbd
  have hdu_diff : DifferentiableAt ℝ (fun x ↦ (f x).toReal) u := (hdu (interior_subset hbd.1)).2
  have hnorm_B : ‖gradient (fun x ↦ (f x).toReal) u‖ ≤
      max 0 ((M_z - (f y).toReal - ⟪z - y, z_star⟫_ℝ + (r_z / 4) * ‖z_star‖) / (r_z / 4)) :=
    le_trans ((le_div_iff₀' (by positivity : 0 < r_z / 4)).mpr (hbd.2 hdu_diff)) (le_max_right 0 _)
  have hdist_u : dist u y ≤
      3 / (3 * ((k : ℝ) + 1)) * ‖z - y‖ + (1 / (3 * ((k : ℝ) + 1))) * (r_z / 4) := by
    rw [dist_eq_norm, hu_form, show y + σ • (z - y) + w - y = σ • (z - y) + w by abel]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hσ_mem.1.le]
    have h3eq : 3 * s_k = 3 / (3 * ((k : ℝ) + 1)) := by dsimp [s_k]; ring
    nlinarith [norm_nonneg (z - y)]
  have hψ_mem : ∀ t ∈ Icc 0 (2 * L_k), q_k + w + t • e₀ ∈ interior D := fun t ht ↦ by
    set σt : ℝ := s_k + t / ‖z - y‖
    have hσt_mem : σt ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [div_nonneg ht.1 hzy_norm.le],
      by linarith [(div_le_iff₀ hzy_norm).mpr (by linarith [ht.2] : t ≤ 2 * s_k * ‖z - y‖)]⟩
    have hw_σt : ‖w‖ ≤ σt * (r_z / 4) := hw_cone.trans <| mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg ht.1 hzy_norm.le)) (by positivity)
    have hpt := (norm_gradient_le_cone_of_mem_subdifferential hconv hbot hz_sub hr_z hball hM_z
      hσt_mem hw_σt).1
    rwa [show q_k + w + t • e₀ = y + σt • (z - y) + w by
      have ht_eq : t • e₀ = (t / ‖z - y‖) • (z - y) := by
        dsimp [e₀]; rw [smul_smul, div_eq_mul_inv]
      dsimp [q_k, σt]; rw [ht_eq, add_smul]; abel]
  have hu_eq' : q_k + w + r • e₀ = u := by dsimp [w]; abel
  have hslope_le := secant_le_inner_gradient_along_ray hconv hbot hL_pos hr_Ioo hψ_mem
    (hu_eq' ▸ hdu_diff)
  rw [hu_eq'] at hslope_le
  have hm_eq : q_k + w + L_k • e₀ = m_k + w := by
    have hL_eq : L_k • e₀ = s_k • (z - y) := by
      dsimp [L_k, e₀]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hzy_norm.ne', mul_one]
    dsimp [q_k, m_k]; rw [hL_eq, show 2 * s_k = s_k + s_k by ring, add_smul]; abel
  rw [hm_eq] at hslope_le
  have hgrad_lb : ((f (m_k + w)).toReal - (f (q_k + w)).toReal) / s_k ≤
      ⟪gradient (fun x ↦ (f x).toReal) u, z - y⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hslope_le hzy_norm.le
    rw [← real_inner_smul_right, he₀_mul] at hmul
    rwa [show ‖z - y‖ * (((f (m_k + w)).toReal - (f (q_k + w)).toReal) / L_k) =
      ((f (m_k + w)).toReal - (f (q_k + w)).toReal) / s_k by
      dsimp [L_k]; field_simp [hs_pos.ne', hzy_norm.ne']] at hmul
  have hw1 : dist (q_k + w) q_k < δ₁ := by
    simpa [dist_self_add_left] using hw_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw2 : dist (m_k + w) m_k < δ₂ := by
    simpa [dist_self_add_left] using hw_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hc1 := abs_lt.mp (by simpa [Real.dist_eq] using hcont₁ hw1)
  have hc2 := abs_lt.mp (by simpa [Real.dist_eq] using hcont₂ hw2)
  have hψ_cont : ((f m_k).toReal - (f q_k).toReal) / s_k - η / 2 ≤
      ((f (m_k + w)).toReal - (f (q_k + w)).toReal) / s_k := by
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : (f m_k).toReal - (f q_k).toReal - s_k * (η / 2) ≤
        (f (m_k + w)).toReal - (f (q_k + w)).toReal) hs_pos.le
    rwa [sub_div, mul_div_cancel_left₀ _ hs_pos.ne'] at hdiv
  set φ : ℝ → ℝ := fun s ↦ (f (y + s • (z - y))).toReal
  have hφ_conv : ConvexOn ℝ (Icc 0 1) φ := by
    let A : ℝ →ᵃ[ℝ] E :=
      { toFun := fun s ↦ y + s • (z - y)
        linear := LinearMap.id.smulRight (z - y)
        map_vadd' := fun p v ↦ by simp [vadd_eq_add, add_smul]; abel }
    refine ((convexOn_toReal hconv hbot).comp_affineMap A).subset (fun s hs ↦ ?_) (convex_Icc 0 1)
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact (show A 0 ∈ D by simpa [A] using hyD)
    · exact (interior_subset (hD_conv.add_smul_sub_mem_interior hyD hz_int ⟨hs0, hs.2⟩) : A s ∈ D)
  have hφ_slope := hφ_conv.slope_mono_adjacent ⟨le_rfl, zero_le_one⟩ ⟨by positivity, h2s_le⟩
    hs_pos (by linarith)
  have hφ_sub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hz_sub
    (interior_subset hqk_int)
  simp only [innerₗ_apply_apply, q_k, add_sub_cancel_left, real_inner_smul_left] at hφ_sub
  have hslope_z : ⟪z_star, z - y⟫_ℝ ≤ ((f m_k).toReal - (f q_k).toReal) / s_k := by
    have h0 : φ 0 = (f y).toReal := by simp [φ]
    have h1 : φ s_k = (f q_k).toReal := by simp [φ, q_k]
    have h2 : φ (2 * s_k) = (f m_k).toReal := by simp [φ, m_k]
    rw [h0, h1, h2, sub_zero, show 2 * s_k - s_k = s_k by ring] at hφ_slope
    exact ((le_div_iff₀' hs_pos).mpr (by rw [real_inner_comm]; linarith)).trans hφ_slope
  exact ⟨u, hbd.1, hdu_diff, hdist_u, hnorm_B, by linarith⟩

/-- Directional cluster-point lower bound: for `z_star ∈ ∂f(y)` and `z ∈ interior {x | f x ≠ ⊤}`,
every direction `z - y` is approximated up to `η > 0` by some `g ∈ gradClusterSet f y`. -/
private lemma exists_mem_gradClusterSet_inner_ge {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {y z_star z : E} (hz_sub : z_star ∈ subdifferential (innerₗ E) f y)
    (hz_int : z ∈ interior {x | f x ≠ ⊤}) {η : ℝ} (hη : 0 < η) :
    ∃ g ∈ gradClusterSet f y, ⟪z_star, z - y⟫_ℝ - η ≤ ⟪g, z - y⟫_ℝ := by
  by_cases hzy : z = y
  · subst hzy
    obtain ⟨g, hg⟩ := exists_mem_gradClusterSet_of_mem_interior hconv hbot hz_int
    exact ⟨g, hg, by simp [hη.le]⟩
  obtain ⟨r_z, hr_z, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz_int)
  obtain ⟨M_z, hM_z⟩ := (isCompact_closedBall z r_z).exists_bound_of_continuousOn
    ((convexOn_toReal hconv hbot).continuousOn_interior.mono hball)
  set B : ℝ := max 0 ((M_z - (f y).toReal - ⟪z - y, z_star⟫_ℝ + (r_z / 4) * ‖z_star‖) / (r_z / 4))
  choose u hu_int hu_diff hu_dist hu_norm hu_inner using fun k : ℕ ↦
    exists_diff_point_near_of_mem_subdifferential hconv hbot hz_sub hz_int hzy hr_z hball hM_z hη k
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : E) B).tendsto_subseq fun k ↦ mem_closedBall_zero_iff.mpr (hu_norm k)
  have hu_lim : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 y) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hbound_lim : Tendsto (fun k : ℕ ↦ 3 / (3 * ((k : ℝ) + 1)) * ‖z - y‖ +
        (1 / (3 * ((k : ℝ) + 1))) * (r_z / 4)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * (‖z - y‖ + r_z / 12))
          atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (‖z - y‖ + r_z / 12)
      exact hmul.congr fun k ↦ by field_simp; ring
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbound_lim ε hε
    refine ⟨N, fun j hj ↦ ?_⟩
    have h1 := hu_dist (φ j)
    have h2 := hN (φ j) (hj.trans (hφ_mono.id_le j))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    linarith
  have hg_cluster : g ∈ gradClusterSet f y :=
    ⟨fun j ↦ u (φ j), hu_lim, fun j ↦ ⟨hu_int (φ j), hu_diff (φ j)⟩, hφ_lim⟩
  have hle_final : ⟪z_star, z - y⟫_ℝ - η / 2 ≤ ⟪g, z - y⟫_ℝ :=
    ge_of_tendsto (hφ_lim.inner tendsto_const_nhds) (Eventually.of_forall fun j ↦ hu_inner (φ j))
  exact ⟨g, hg_cluster, by linarith⟩

end RockafellarHelpers

/-! ### 4. Rockafellar's Theorem 25.6 -/

section RockafellarTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nonemptiness of the gradient cluster set**: if `f : E → EReal` has convex real epigraph,
never attains `⊥`, and `(interior {x | f x ≠ ⊤}).Nonempty`, then `gradClusterSet f y` is nonempty
at every `y` where `subdifferential (innerₗ E) f y` is nonempty. -/
theorem nonempty_gradClusterSet_of_nonempty_subdifferential {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {x | f x ≠ ⊤}).Nonempty) {y : E}
    (hy_sub : (subdifferential (innerₗ E) f y).Nonempty) : (gradClusterSet f y).Nonempty := by
  obtain ⟨z_star, hz_star⟩ := hy_sub
  obtain ⟨z, hz⟩ := hne
  obtain ⟨g, hg, -⟩ := exists_mem_gradClusterSet_inner_ge hconv hbot hz_star hz zero_lt_one
  exact ⟨g, hg⟩

/-- Closedness of `K + Optimization.normalCone (closure {x | f x ≠ ⊤}) y` when `K ⊆ ∂f(y)` is
closed and `(interior {x | f x ≠ ⊤}).Nonempty`. -/
private lemma isClosed_add_normalCone_of_subset_subdifferential {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {x | f x ≠ ⊤}).Nonempty) {y : E}
    {K : Set E} (hKcl : IsClosed K) (hKsub : K ⊆ subdifferential (innerₗ E) f y) :
    IsClosed (K + Optimization.normalCone (closure {x | f x ≠ ⊤}) y) := by
  set D : Set E := {x | f x ≠ ⊤}; set N : Set E := Optimization.normalCone (closure D) y
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn
    ((convexOn_toReal hconv hbot).continuousOn_interior.mono hball)
  have hbound_sub : ∀ w ∈ subdifferential (innerₗ E) f y,
      r₀ * ‖w‖ ≤ M₀ - (f y).toReal + ⟪y - x₀, w⟫_ℝ := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hwn
    · have h1 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hw (interior_subset hx₀)
      have h2 : (f x₀).toReal ≤ M₀ :=
        (abs_le.mp (Real.norm_eq_abs _ ▸ hM₀ x₀ (mem_closedBall_self hr₀.le))).2
      simp only [innerₗ_apply_apply, inner_zero_right, norm_zero, mul_zero] at h1 ⊢; linarith
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwn
    set x' : E := x₀ + (r₀ / ‖w‖) • w
    have hx'_ball : x' ∈ closedBall x₀ r₀ := by
      rw [mem_closedBall, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr₀.le hwn_pos.le), div_mul_cancel₀ _ hwn_pos.ne']
    have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hw
      (interior_subset (hball hx'_ball))
    simp only [innerₗ_apply_apply] at hsub
    have hx'_M : (f x').toReal ≤ M₀ :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using hM₀ x' hx'_ball)).2
    have hinner : ⟪x' - y, w⟫_ℝ = -⟪y - x₀, w⟫_ℝ + r₀ * ‖w‖ := by
      rw [show x' - y = -(y - x₀) + (r₀ / ‖w‖) • w by dsimp [x']; abel, inner_add_left,
        inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hwn_pos.ne']
    linarith
  have hbound_N : ∀ v ∈ N, r₀ * ‖v‖ ≤ ⟪y - x₀, v⟫_ℝ := fun v hv ↦ by
    rcases eq_or_ne v 0 with rfl | hvn
    · simp
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hvn
    set x' : E := x₀ + (r₀ / ‖v‖) • v
    have hx'_mem : x' ∈ closure D := subset_closure <| interior_subset <| hball <| by
      rw [mem_closedBall, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr₀.le hvn_pos.le), div_mul_cancel₀ _ hvn_pos.ne']
    have hv_le := (Optimization.mem_normalCone_iff.mp hv).2 x' hx'_mem
    have hinner : ⟪v, x' - y⟫_ℝ = -⟪y - x₀, v⟫_ℝ + r₀ * ‖v‖ := by
      rw [show x' - y = -(y - x₀) + (r₀ / ‖v‖) • v by dsimp [x']; abel, inner_add_right,
        inner_neg_right, real_inner_comm v (y - x₀), real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hvn_pos.ne']
    linarith
  refine isSeqClosed_iff_isClosed.mp fun s z hs_mem hs_lim ↦ ?_
  choose w hwK v hvN hsum using fun n ↦ Set.mem_add.mp (hs_mem n)
  have hbdd_sum : ∀ n, r₀ * (‖w n‖ + ‖v n‖) ≤ M₀ - (f y).toReal + ⟪y - x₀, s n⟫_ℝ := fun n ↦ by
    have h1 := hbound_sub (w n) (hKsub (hwK n)); have h2 := hbound_N (v n) (hvN n)
    rw [← hsum n, inner_add_right]; linarith
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto s hs_lim).subset_closedBall 0
  set R : ℝ := max 0 ((M₀ - (f y).toReal + ‖y - x₀‖ * C) / r₀)
  have hcs (n : ℕ) : ⟪y - x₀, s n⟫_ℝ ≤ ‖y - x₀‖ * C :=
    (real_inner_le_norm (y - x₀) (s n)).trans <| mul_le_mul_of_nonneg_left
      (by simpa [mem_closedBall_zero_iff] using hC ⟨n, rfl⟩) (norm_nonneg _)
  have hwn_bd : ∀ n, w n ∈ closedBall (0 : E) R := fun n ↦
    mem_closedBall_zero_iff.mpr <| le_trans ((le_div_iff₀' hr₀).mpr
      (by nlinarith [hbdd_sum n, hcs n, norm_nonneg (v n)])) (le_max_right 0 _)
  have hvn_bd : ∀ n, v n ∈ closedBall (0 : E) R := fun n ↦
    mem_closedBall_zero_iff.mpr <| le_trans ((le_div_iff₀' hr₀).mpr
      (by nlinarith [hbdd_sum n, hcs n, norm_nonneg (w n)])) (le_max_right 0 _)
  obtain ⟨w₀, _, φ, hφ_mono, hw_lim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq hwn_bd
  obtain ⟨v₀, _, ψ, hψ_mono, hv_lim⟩ :=
    (isCompact_closedBall (0 : E) R).tendsto_subseq (fun j ↦ hvn_bd (φ j))
  have hw₀K : w₀ ∈ K := hKcl.mem_of_tendsto (hw_lim.comp hψ_mono.tendsto_atTop)
    (Eventually.of_forall fun j ↦ hwK (φ (ψ j)))
  have hv₀N : v₀ ∈ N := (Optimization.isClosed_normalCone (closure D) y).mem_of_tendsto hv_lim
    (Eventually.of_forall fun j ↦ hvN (φ (ψ j)))
  have hsum_lim : Tendsto (fun j ↦ s (φ (ψ j))) atTop (𝓝 (w₀ + v₀)) := by
    have hadd : Tendsto (fun j ↦ w (φ (ψ j)) + v (φ (ψ j))) atTop (𝓝 (w₀ + v₀)) :=
      (hw_lim.comp hψ_mono.tendsto_atTop).add hv_lim
    exact hadd.congr fun j ↦ hsum (φ (ψ j))
  exact Set.mem_add.mpr ⟨w₀, hw₀K, v₀, hv₀N,
    tendsto_nhds_unique hsum_lim (hs_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)⟩

omit [FiniteDimensional ℝ E] in
/-- Any tangent vector `d ∈ closure (radialCone (closure D) y)` nudged inward by `δ • (x₀ - y)`
with `x₀ ∈ interior D` and `δ > 0` points directly to an interior point `z ∈ interior D`. -/
private lemma exists_mem_interior_smul_sub_eq_add_inward {D : Set E} (hD_conv : Convex ℝ D)
    {y x₀ d : E} (hx₀ : x₀ ∈ interior D) {δ : ℝ} (hδ : 0 < δ)
    (hd_tan : d ∈ closure (Optimization.radialCone (closure D) y)) :
    ∃ (t : ℝ) (z : E), 0 < t ∧ z ∈ interior D ∧ t • (z - y) = d + δ • (x₀ - y) := by
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  obtain ⟨r_rad, hr_rad_mem, hr_rad_dist⟩ :=
    Metric.mem_closure_iff.mp hd_tan (δ * r₀ / 4) (by positivity)
  obtain ⟨_, t₀, ht₀, x₁, hx₁_cl, rfl⟩ := Optimization.mem_radialCone_iff.mp hr_rad_mem
  obtain ⟨x₂, hx₂_D, hx₂_dist⟩ :=
    Metric.mem_closure_iff.mp hx₁_cl (δ * r₀ / (4 * (t₀ + 1))) (by positivity)
  have hdiff_norm : ‖d - t₀ • (x₂ - y)‖ < δ * r₀ / 2 := by
    have h1 : ‖d - t₀ • (x₁ - y)‖ < δ * r₀ / 4 := by simpa [dist_eq_norm] using hr_rad_dist
    have h2 : ‖t₀ • (x₁ - y) - t₀ • (x₂ - y)‖ < δ * r₀ / 4 := by
      rw [← smul_sub, show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, norm_smul,
        Real.norm_of_nonneg ht₀]
      rw [dist_eq_norm] at hx₂_dist
      rcases ht₀.eq_or_lt with rfl | ht₀_pos
      · rw [zero_mul]; positivity
      · refine (mul_lt_mul_of_pos_left hx₂_dist ht₀_pos).trans_le ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_pos hδ hr₀]
    calc ‖d - t₀ • (x₂ - y)‖
        = ‖(d - t₀ • (x₁ - y)) + (t₀ • (x₁ - y) - t₀ • (x₂ - y))‖ := by congr 1; abel
      _ ≤ ‖d - t₀ • (x₁ - y)‖ + ‖t₀ • (x₁ - y) - t₀ • (x₂ - y)‖ := norm_add_le _ _
      _ < δ * r₀ / 4 + δ * r₀ / 4 := add_lt_add h1 h2
      _ = δ * r₀ / 2 := by ring
  set t : ℝ := t₀ + δ; have ht_pos : 0 < t := by linarith
  set x₀' : E := x₀ + δ⁻¹ • (d - t₀ • (x₂ - y))
  have hx₀'_int : x₀' ∈ interior D := hball <| ball_subset_closedBall <| by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      inv_mul_lt_iff₀ hδ]
    nlinarith [mul_pos hδ hr₀]
  set z : E := x₂ + (δ / t) • (x₀' - x₂)
  refine ⟨t, z, ht_pos, hD_conv.add_smul_sub_mem_interior hx₂_D hx₀'_int
    ⟨div_pos hδ ht_pos, div_le_one_of_le₀ (by linarith) ht_pos.le⟩, ?_⟩
  have hzx : z - y = (1 - δ / t) • (x₂ - y) + (δ / t) • (x₀' - y) := by dsimp [z]; module
  have h1 : 1 - δ / t = t₀ / t := by dsimp [t]; field_simp [ht_pos.ne']; ring
  rw [hzx, h1, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht_pos.ne',
    mul_div_cancel₀ _ ht_pos.ne']
  dsimp [x₀']
  rw [show x₀ + δ⁻¹ • (d - t₀ • (x₂ - y)) - y = (x₀ - y) + δ⁻¹ • (d - t₀ • (x₂ - y)) by abel,
    smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  abel

/-- **Rockafellar's Theorem 25.6 (general boundary and interior form)**: for a convex lower
semicontinuous `f : E → EReal` never taking `⊥` with `(interior {x | f x ≠ ⊤}).Nonempty`, at any
`y` where `subdifferential (innerₗ E) f y` is nonempty,
`subdifferential (innerₗ E) f y = closure (convexHull ℝ (gradClusterSet f y)) +
Optimization.normalCone (closure {x | f x ≠ ⊤}) y`. -/
theorem subdifferential_eq_closure_convexHull_gradClusterSet_add_normalCone {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) (hne : (interior {x | f x ≠ ⊤}).Nonempty) {y : E}
    (hy_sub : (subdifferential (innerₗ E) f y).Nonempty) :
    subdifferential (innerₗ E) f y =
      closure (convexHull ℝ (gradClusterSet f y)) +
        Optimization.normalCone (closure {x | f x ≠ ⊤}) y := by
  set D : Set E := {x | f x ≠ ⊤}
  set K : Set E := closure (convexHull ℝ (gradClusterSet f y))
  set N : Set E := Optimization.normalCone (closure D) y
  have hD_conv : Convex ℝ D := convex_setOf_ne_top hconv
  have hS_sub : gradClusterSet f y ⊆ subdifferential (innerₗ E) f y :=
    gradClusterSet_subset_subdifferential hconv hlsc hbot y
  have hsub_cl : IsClosed (subdifferential (innerₗ E) f y) :=
    isClosed_subdifferential (innerₗ E) (fun _ ↦ continuous_const.inner continuous_id) f y
  have hK_sub : K ⊆ subdifferential (innerₗ E) f y :=
    closure_minimal (convexHull_min hS_sub (convex_subdifferential (innerₗ E) f y)) hsub_cl
  have hKN_sub : K + N ⊆ subdifferential (innerₗ E) f y := by
    rintro _ ⟨w, hwK, v, hvN, rfl⟩
    have hw_sub := hK_sub hwK
    have hy_top := ne_top_of_mem_subdifferential (innerₗ E) hw_sub
    refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hy_top).mpr fun x' hx' ↦ ?_
    have h1 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hw_sub hx'
    have h2 := (Optimization.mem_normalCone_iff.mp hvN).2 x' (subset_closure hx')
    simp only [innerₗ_apply_apply] at h1 ⊢
    rw [inner_add_right, real_inner_comm v (x' - y)]
    linarith
  refine Subset.antisymm (fun z_star hz_star ↦ ?_) hKN_sub
  by_contra hz_not
  have hKN_conv : Convex ℝ (K + N) :=
    (convex_convexHull ℝ (gradClusterSet f y)).closure.add
      (Optimization.convex_normalCone (closure D) y)
  have hKN_cl : IsClosed (K + N) :=
    isClosed_add_normalCone_of_subset_subdifferential hconv hbot hne isClosed_closure hK_sub
  obtain ⟨ℓ, c, hℓ_KN, hℓ_z⟩ := geometric_hahn_banach_closed_point hKN_conv hKN_cl hz_not
  set d : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hd_eq : ∀ u : E, ⟪d, u⟫_ℝ = ℓ u := fun u ↦ InnerProductSpace.toDual_symm_apply
  have hd_sep : (∀ u ∈ K + N, ⟪u, d⟫_ℝ < c) ∧ c < ⟪z_star, d⟫_ℝ :=
    ⟨fun u hu ↦ by rw [real_inner_comm, hd_eq]; exact hℓ_KN u hu,
      by rw [real_inner_comm, hd_eq]; exact hℓ_z⟩
  obtain ⟨w₀, hw₀S⟩ := nonempty_gradClusterSet_of_nonempty_subdifferential hconv hbot hne hy_sub
  have hw₀K : w₀ ∈ K := subset_closure (subset_convexHull ℝ _ hw₀S)
  have hd_polar : d ∈ Optimization.polarCone N := by
    intro v hvN; by_contra hpos; push Not at hpos
    have hpos' : 0 < ⟪v, d⟫_ℝ := by rwa [real_inner_comm]
    set t : ℝ := max 0 ((c - ⟪w₀, d⟫_ℝ) / ⟪v, d⟫_ℝ + 1)
    have hlt := hd_sep.1 _ ⟨w₀, hw₀K, t • v,
      Optimization.smul_mem_normalCone (le_max_left _ _) hvN, rfl⟩
    rw [inner_add_left, real_inner_smul_left] at hlt
    have h2 : c - ⟪w₀, d⟫_ℝ + ⟪v, d⟫_ℝ ≤ t * ⟪v, d⟫_ℝ := by
      have := mul_le_mul_of_nonneg_right (le_max_right 0 ((c - ⟪w₀, d⟫_ℝ) / ⟪v, d⟫_ℝ + 1)) hpos'.le
      rwa [add_mul, div_mul_cancel₀ _ hpos'.ne', one_mul] at this
    linarith
  have hy_clD : y ∈ closure D := subset_closure (ne_top_of_mem_subdifferential (innerₗ E) hz_star)
  have hd_tan : d ∈ closure (Optimization.radialCone (closure D) y) := by
    rwa [← Optimization.bouligandTangentCone_eq_closure_radialCone hD_conv.closure hy_clD,
      ← Optimization.polarCone_normalCone_eq_bouligandTangentCone hD_conv.closure hy_clD]
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_upper : ∀ u ∈ K, ⟪u, x₀ - y⟫_ℝ ≤ (f x₀).toReal - (f y).toReal := fun u huK ↦ by
    have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hK_sub huK)
      (interior_subset hx₀)
    simp only [innerₗ_apply_apply] at hsub
    rw [real_inner_comm (x₀ - y) u]; linarith
  set A : ℝ := max 0 ((f x₀).toReal - (f y).toReal)
  set gap : ℝ := (⟪z_star, d⟫_ℝ - c) / 2
  have hgap : 0 < gap := half_pos (sub_pos.mpr hd_sep.2)
  set δ : ℝ := gap / (A + |⟪z_star, x₀ - y⟫_ℝ| + 1)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  set d' : E := d + δ • (x₀ - y); set c' : ℝ := c + gap
  have hd'_K : ∀ u ∈ K, ⟪u, d'⟫_ℝ < c' := fun u huK ↦ by
    have hu_d : ⟪u, d⟫_ℝ < c :=
      hd_sep.1 u ⟨u, huK, 0, Optimization.zero_mem_normalCone hy_clD, add_zero u⟩
    have hδA : δ * A < gap := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [le_max_left 0 ((f x₀).toReal - (f y).toReal), abs_nonneg ⟪z_star, x₀ - y⟫_ℝ]
    have hu_x₀ : ⟪u, x₀ - y⟫_ℝ ≤ A := (hx₀_upper u huK).trans (le_max_right _ _)
    rw [show d' = d + δ • (x₀ - y) from rfl, inner_add_right, real_inner_smul_right]; nlinarith
  have hd'_z : c' < ⟪z_star, d'⟫_ℝ := by
    have hδz : δ * |⟪z_star, x₀ - y⟫_ℝ| < gap := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [le_max_left 0 ((f x₀).toReal - (f y).toReal), abs_nonneg ⟪z_star, x₀ - y⟫_ℝ]
    have hneg_le : -(δ * |⟪z_star, x₀ - y⟫_ℝ|) ≤ δ * ⟪z_star, x₀ - y⟫_ℝ := by
      nlinarith [neg_abs_le ⟪z_star, x₀ - y⟫_ℝ]
    have hgap2 : c' + gap = ⟪z_star, d⟫_ℝ := by dsimp [c', gap]; ring
    rw [show d' = d + δ • (x₀ - y) from rfl, inner_add_right, real_inner_smul_right]; linarith
  obtain ⟨t, z, ht_pos, hz_int, htz⟩ :=
    exists_mem_interior_smul_sub_eq_add_inward hD_conv hx₀ hδ hd_tan
  set η : ℝ := (⟪z_star, d'⟫_ℝ - c') / (2 * t)
  have hη : 0 < η := div_pos (sub_pos.mpr hd'_z) (mul_pos two_pos ht_pos)
  obtain ⟨g, hgS, hg_ineq⟩ := exists_mem_gradClusterSet_inner_ge hconv hbot hz_star hz_int hη
  have hgd' : c' < ⟪g, d'⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hg_ineq ht_pos.le
    rw [mul_sub, ← real_inner_smul_right, ← real_inner_smul_right, htz] at hmul
    have htη : t * η = (⟪z_star, d'⟫_ℝ - c') / 2 := by dsimp [η]; field_simp [ht_pos.ne']
    linarith
  exact absurd (hd'_K g (subset_closure (subset_convexHull ℝ _ hgS))) (not_lt_of_gt hgd')

/-- **Rockafellar's Theorem 25.6 (interior form)**: at every `y ∈ interior {x | f x ≠ ⊤}`,
for convex `f : E → EReal` never taking `⊥`, `subdifferential (innerₗ E) f y =
convexHull ℝ (gradClusterSet f y)` (without requiring global lower semicontinuity). -/
theorem subdifferential_eq_convexHull_gradClusterSet_of_mem_interior {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {y : E} (hy : y ∈ interior {x | f x ≠ ⊤}) :
    subdifferential (innerₗ E) f y = convexHull ℝ (gradClusterSet f y) := by
  set S : Set E := gradClusterSet f y
  set K : Set E := convexHull ℝ S
  have hS_sub : S ⊆ subdifferential (innerₗ E) f y :=
    gradClusterSet_subset_subdifferential_of_mem_interior hconv hbot hy
  have hK_sub : K ⊆ subdifferential (innerₗ E) f y :=
    convexHull_min hS_sub (convex_subdifferential (innerₗ E) f y)
  have hsub_compact : IsCompact (subdifferential (innerₗ E) f y) := by
    rw [← subgradientImage_singleton (innerₗ E) (f := f) y]
    exact isCompact_subgradientImage hconv hbot isCompact_singleton (singleton_subset_iff.mpr hy)
  have hS_compact : IsCompact S :=
    hsub_compact.of_isClosed_subset (isClosed_gradClusterSet f y) hS_sub
  have hK_cl : IsClosed K := hS_compact.convexHull.isClosed
  refine Subset.antisymm (fun z_star hz_star ↦ ?_) hK_sub
  by_contra hz_not
  obtain ⟨ℓ, c, hℓ_K, hℓ_z⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hK_cl hz_not
  set d : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hd_eq : ∀ u : E, ⟪d, u⟫_ℝ = ℓ u := fun u ↦ InnerProductSpace.toDual_symm_apply
  have hd_sep : (∀ u ∈ K, ⟪u, d⟫_ℝ < c) ∧ c < ⟪z_star, d⟫_ℝ :=
    ⟨fun u hu ↦ by rw [real_inner_comm, hd_eq]; exact hℓ_K u hu,
      by rw [real_inner_comm, hd_eq]; exact hℓ_z⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy)
  set t : ℝ := r / (2 * (‖d‖ + 1))
  have ht : 0 < t := by positivity
  set z : E := y + t • d
  have hz_int : z ∈ interior {x | f x ≠ ⊤} := by
    refine hball ?_
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hlt : t * ‖d‖ < r := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg d]
    exact hlt
  have htz : z - y = t • d := by simp [z]
  set η : ℝ := t * (⟪z_star, d⟫_ℝ - c) / 2
  have hη : 0 < η := div_pos (mul_pos ht (sub_pos.mpr hd_sep.2)) two_pos
  obtain ⟨g, hgS, hg_ineq⟩ := exists_mem_gradClusterSet_inner_ge hconv hbot hz_star hz_int hη
  rw [htz, real_inner_smul_right, real_inner_smul_right] at hg_ineq
  have hgd : c < ⟪g, d⟫_ℝ := by
    have := (div_le_div_iff_of_pos_right ht).mpr hg_ineq
    rw [sub_div, mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ ht.ne'] at this
    have h_eta : η / t = (⟪z_star, d⟫_ℝ - c) / 2 := by dsimp [η]; field_simp [ht.ne']
    linarith
  exact absurd (hd_sep.1 g (subset_convexHull ℝ S hgS)) (not_lt_of_gt hgd)

end RockafellarTheorem

/-! ### 5. Concrete Witnesses and Sharpness on `ℝ` -/

section Witnesses

/-- On `ℝ`, the relative-interior kernel of `[0, 1]` at the boundary endpoint `0` collapses to
`{0}`. -/
theorem intrinsicInteriorSubset_Icc_zero_one_zero :
    intrinsicInteriorSubset (Icc (0 : ℝ) 1) 0 = {0} := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (singleton_subset_iff.mpr (self_mem_intrinsicInteriorSubset (by norm_num)))
  obtain ⟨⟨hy0, _⟩, ε, hε, hz0, _⟩ := mem_intrinsicInteriorSubset_iff.mp hy
  rw [mem_singleton_iff]
  nlinarith [smul_eq_mul ε (0 - y)]

/-- On `ℝ`, the relative-interior kernel of `[0, 1]` at the interior point `1 / 2` is `[0, 1]`. -/
theorem intrinsicInteriorSubset_Icc_zero_one_half :
    intrinsicInteriorSubset (Icc (0 : ℝ) 1) (1 / 2) = Icc (0 : ℝ) 1 := by
  refine (intrinsicInteriorSubset_eq_self_iff_mem_intrinsicInterior (convex_Icc 0 1)
    (by norm_num)).mpr ?_
  exact interior_subset_intrinsicInterior (by rw [interior_Icc]; norm_num)

/-- Witness for barycenter support localization on `[0, 1]`: for the two-point barycentric measure
`μ = ProbabilityTheory.barycentricBalayageMeasure 0 (1 / 2) 1`, the barycenter is `1 / 2` and
`μ.support ⊆ intrinsicInteriorSubset (Icc 0 1) (∫ x, x ∂μ)`. -/
theorem support_barycentricBalayageMeasure_subset_Icc :
    let μ := ProbabilityTheory.barycentricBalayageMeasure (0 : ℝ) (1 / 2) 1
    (∫ x, x ∂μ) = 1 / 2 ∧
      μ.support ⊆ intrinsicInteriorSubset (Icc (0 : ℝ) 1) (∫ x, x ∂μ) := by
  intro μ
  have hint : (∫ x, x ∂μ) = 1 / 2 :=
    ProbabilityTheory.integral_id_barycentricBalayageMeasure (by norm_num) (by norm_num)
      (by norm_num)
  have hsupp : μ.support ⊆ Icc (0 : ℝ) 1 := by
    refine μ.support_subset_of_isClosed isClosed_Icc ?_
    change ProbabilityTheory.barycentricBalayageMeasure (0 : ℝ) (1 / 2) 1 (Icc (0 : ℝ) 1)ᶜ = 0
    rw [ProbabilityTheory.barycentricBalayageMeasure_def]
    simp [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
  have hfm : ProbabilityTheory.HasFiniteFirstMoment μ :=
    ProbabilityTheory.hasFiniteFirstMoment_barycentricBalayageMeasure (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨hint,
    support_subset_intrinsicInteriorSubset_integral (convex_Icc 0 1) isClosed_Icc hfm hsupp⟩

/-- For `x ↦ (|x| : EReal)` on `ℝ`, the gradient cluster set at `0` is `{-1, 1}`. -/
theorem gradClusterSet_abs_zero :
    gradClusterSet (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 = {-1, 1} := by
  have hreal : (fun x : ℝ ↦ ((|x| : ℝ) : EReal).toReal) = abs := by ext x; simp
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨u, _, hu_diff, hg_lim⟩ := mem_gradClusterSet_iff.mp hz
    have hmem : ∀ n, gradient (fun x : ℝ ↦ ((|x| : ℝ) : EReal).toReal) (u n) ∈
        ({-1, 1} : Set ℝ) := by
      intro n
      have hdu : DifferentiableAt ℝ abs (u n) := by simpa [hreal] using (hu_diff n).2
      have hne0 : u n ≠ 0 := fun h0 ↦ not_differentiableAt_abs_zero (h0 ▸ hdu)
      rw [hreal, gradient_eq_deriv']
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · left; exact deriv_abs_neg hneg
      · right; exact deriv_abs_pos hpos
    have hcl : IsClosed ({-1, 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
    exact hcl.mem_of_tendsto hg_lim (Eventually.of_forall hmem)
  · rcases hz with rfl | rfl
    · refine ⟨fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)), ?_, fun n ↦ ?_, ?_⟩
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      · have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
        refine ⟨by simp, ?_⟩
        simpa [hreal] using differentiableAt_abs_neg hneg
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
        rw [hreal, gradient_eq_deriv', deriv_abs_neg hneg]
    · refine ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), ?_, fun n ↦ ?_, ?_⟩
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        refine ⟨by simp, ?_⟩
        simpa [hreal] using differentiableAt_abs_pos hpos
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [hreal, gradient_eq_deriv', deriv_abs_pos hpos]

/-- Witness that `convexHull` is strictly needed in Rockafellar's interior formula: for
`f x = (|x| : EReal)` on `ℝ`, `subdifferential (innerₗ ℝ) f 0 = Icc (-1) 1` whereas
`gradClusterSet f 0 = {-1, 1}`. -/
theorem subdifferential_abs_zero_eq_Icc :
    subdifferential (innerₗ ℝ) (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 = Icc (-1 : ℝ) 1 ∧
      (0 : ℝ) ∈ subdifferential (innerₗ ℝ) (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 ∧
      (0 : ℝ) ∉ gradClusterSet (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 := by
  have habs_conv : ConvexOn ℝ (univ : Set ℝ) abs := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    calc |a • x + b • y| ≤ |a • x| + |b • y| := abs_add_le _ _
      _ = a • |x| + b • |y| := by
          simp [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hepi : Convex ℝ {p : ℝ × ℝ | ((|p.1| : ℝ) : EReal) ≤ p.2} := by
    simpa only [mem_univ, ↓reduceIte] using convexOn_iff_convex_epigraph_ite.mp habs_conv
  have hsub :
      subdifferential (innerₗ ℝ) (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 = Icc (-1 : ℝ) 1 := by
    rw [subdifferential_eq_convexHull_gradClusterSet_of_mem_interior hepi
      (fun x ↦ EReal.coe_ne_bot _) (by simp), gradClusterSet_abs_zero]
    refine Subset.antisymm (convexHull_min (by intro x hx; rcases hx with rfl | rfl <;> norm_num)
      (convex_Icc (-1 : ℝ) 1)) fun x ⟨hx1, hx2⟩ ↦ ?_
    have hmem : x ∈ segment ℝ (-1 : ℝ) 1 := by
      refine ⟨(1 - x) / 2, (1 + x) / 2, by linarith, by linarith, by ring, ?_⟩
      simp [smul_eq_mul]; ring
    exact segment_subset_convexHull (show (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp)
      (show (1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp) hmem
  refine ⟨hsub, by rw [hsub]; norm_num, ?_⟩
  rw [gradClusterSet_abs_zero]
  norm_num

/-- For `Optimization.erealIndicator (Ici 0)` on `ℝ`, `gradClusterSet ... 0 = {0}`. -/
theorem gradClusterSet_erealIndicator_Ici_zero :
    gradClusterSet (Optimization.erealIndicator (Ici (0 : ℝ))) 0 = {0} := by
  have hdom : {x : ℝ | Optimization.erealIndicator (Ici (0 : ℝ)) x ≠ ⊤} = Ici 0 := by
    ext x; simp
  have hint : interior {x : ℝ | Optimization.erealIndicator (Ici (0 : ℝ)) x ≠ ⊤} = Ioi 0 := by
    rw [hdom, interior_Ici]
  have heq_zero : ∀ x ∈ Ioi (0 : ℝ),
      gradient (fun z : ℝ ↦ (Optimization.erealIndicator (Ici (0 : ℝ)) z).toReal) x = 0 := by
    intro x hx
    have hev : (fun z : ℝ ↦ (Optimization.erealIndicator (Ici (0 : ℝ)) z).toReal) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz
      have hz' : z ∈ Ici (0 : ℝ) := le_of_lt (mem_Ioi.mp hz)
      rw [Optimization.erealIndicator_of_mem hz', EReal.toReal_zero]
    rw [hev.gradient_eq, gradient_eq_deriv', deriv_const]
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨u, _, hu_diff, hg_lim⟩ := mem_gradClusterSet_iff.mp hz
    have hconst : (fun n ↦
        gradient (fun x : ℝ ↦ (Optimization.erealIndicator (Ici (0 : ℝ)) x).toReal) (u n)) =
        fun _ ↦ (0 : ℝ) := funext fun n ↦ heq_zero _ (hint ▸ (hu_diff n).1)
    rw [hconst] at hg_lim
    exact mem_singleton_iff.mpr (tendsto_nhds_unique hg_lim tendsto_const_nhds)
  · rw [mem_singleton_iff] at hz; subst hz
    refine ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat,
      fun n ↦ ?_, ?_⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hev : (fun z : ℝ ↦ (Optimization.erealIndicator (Ici (0 : ℝ)) z).toReal) =ᶠ[
          𝓝 (1 / ((n : ℝ) + 1))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with z hz
        have hz' : z ∈ Ici (0 : ℝ) := le_of_lt (mem_Ioi.mp hz)
        rw [Optimization.erealIndicator_of_mem hz', EReal.toReal_zero]
      refine ⟨hint ▸ hpos, (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev⟩
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (heq_zero _ hpos).symm

/-- On `ℝ`, `Optimization.normalCone (Ici 0) 0 = Iic 0`. -/
theorem normalCone_Ici_zero :
    Optimization.normalCone (Ici (0 : ℝ)) 0 = Iic 0 := by
  ext v
  simp only [Optimization.mem_normalCone_iff, mem_Ici, le_refl, true_and, sub_zero,
    RCLike.inner_apply, conj_trivial, mul_comm, mem_Iic]
  refine ⟨fun h ↦ by simpa using h 1 zero_le_one,
    fun hv y hy ↦ mul_nonpos_of_nonpos_of_nonneg hv hy⟩

/-- Witness that `Optimization.normalCone` is strictly needed at boundary points in Rockafellar's
Theorem 25.6: for `f = Optimization.erealIndicator (Ici 0)` on `ℝ`, `subdifferential (innerₗ ℝ) f 0
= Iic 0`, whereas `closure (convexHull ℝ (gradClusterSet f 0)) = {0}`. -/
theorem subdifferential_erealIndicator_Ici_zero :
    subdifferential (innerₗ ℝ) (Optimization.erealIndicator (Ici (0 : ℝ))) 0 = Iic (0 : ℝ) ∧
      closure (convexHull ℝ
        (gradClusterSet (Optimization.erealIndicator (Ici (0 : ℝ))) 0)) = {0} := by
  have h1 : subdifferential (innerₗ ℝ) (Optimization.erealIndicator (Ici (0 : ℝ))) 0 = Iic 0 := by
    rw [← Optimization.erealSubdifferential_def,
      Optimization.erealSubdifferential_erealIndicator_eq_normalCone, normalCone_Ici_zero]
  have h2 : closure (convexHull ℝ
      (gradClusterSet (Optimization.erealIndicator (Ici (0 : ℝ))) 0)) = {0} := by
    rw [gradClusterSet_erealIndicator_Ici_zero, convexHull_singleton, closure_singleton]
  exact ⟨h1, h2⟩

/-- Sharpness of `LowerSemicontinuous` in `gradClusterSet_subset_subdifferential`: the convex
extended-real function taking `0` on `(0, ∞)`, `1` at `0`, and `⊤` on `(-∞, 0)` never attains `⊥`,
has `0 ∈ gradClusterSet f 0`, yet `0 ∉ subdifferential (innerₗ ℝ) f 0`. -/
theorem mem_gradClusterSet_and_notMem_subdifferential_of_not_lsc :
    let f : ℝ → EReal := fun x ↦ if 0 < x then (0 : EReal) else if x = 0 then (1 : EReal) else ⊤
    Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧ (∀ x, f x ≠ ⊥) ∧
      (0 : ℝ) ∈ gradClusterSet f 0 ∧ (0 : ℝ) ∉ subdifferential (innerₗ ℝ) f 0 := by
  intro f
  have hconv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
    have hepi : {p : ℝ × ℝ | f p.1 ≤ p.2} =
        {p : ℝ × ℝ | (0 < p.1 ∧ 0 ≤ p.2) ∨ (p.1 = 0 ∧ 1 ≤ p.2)} := by
      ext ⟨x, r⟩
      simp only [mem_ofPred_eq, f]
      by_cases hx : 0 < x
      · rw [ite_eq_left hx]
        have hx0 : x ≠ 0 := hx.ne'
        simp [hx, hx0]
      · by_cases hx0 : x = 0
        · rw [ite_eq_right hx, ite_eq_left hx0]
          simp only [hx0, lt_irrefl, false_and, true_and, false_or]
          exact EReal.coe_le_coe_iff
        · rw [ite_eq_right hx, ite_eq_right hx0]
          simp [hx, hx0]
    rw [hepi]
    rintro ⟨x₁, r₁⟩ (⟨hx₁, hr₁⟩ | ⟨hx₁, hr₁⟩) ⟨x₂, r₂⟩ (⟨hx₂, hr₂⟩ | ⟨hx₂, hr₂⟩) a b ha hb hab
    all_goals
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hr₁ hx₂ hr₂ ⊢
    · left
      rcases ha.eq_or_lt with rfl | hap
      · exact ⟨by simpa [show b = 1 by linarith] using hx₂, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    · rcases ha.eq_or_lt with rfl | hap
      · right; exact ⟨by rw [hx₂]; ring, by rw [show b = 1 by linarith]; linarith⟩
      · left; exact ⟨by rw [hx₂]; nlinarith, by nlinarith⟩
    · rcases hb.eq_or_lt with rfl | hbp
      · right; exact ⟨by rw [hx₁]; ring, by rw [show a = 1 by linarith]; linarith⟩
      · left; exact ⟨by rw [hx₁]; nlinarith, by nlinarith⟩
    · right; exact ⟨by rw [hx₁, hx₂]; ring, by nlinarith⟩
  have hbot : ∀ x, f x ≠ ⊥ := fun x ↦ by
    dsimp [f]
    by_cases h1 : 0 < x
    · rw [ite_eq_left h1]; exact EReal.coe_ne_bot 0
    · by_cases h2 : x = 0
      · rw [ite_eq_right h1, ite_eq_left h2]; exact EReal.coe_ne_bot 1
      · rw [ite_eq_right h1, ite_eq_right h2]; exact top_ne_bot
  have hdom : interior {x : ℝ | f x ≠ ⊤} = Ioi 0 := by
    have hset : {x : ℝ | f x ≠ ⊤} = Ici 0 := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici, f]
      by_cases h1 : 0 < x
      · rw [ite_eq_left h1]; exact iff_of_true (EReal.coe_ne_top 0) (le_of_lt h1)
      · by_cases h2 : x = 0
        · rw [ite_eq_right h1, ite_eq_left h2]
          exact iff_of_true (EReal.coe_ne_top 1) (le_of_eq h2.symm)
        · rw [ite_eq_right h1, ite_eq_right h2]
          exact iff_of_false (not_not.mpr rfl) fun hx0 ↦
            (lt_or_eq_of_le hx0).elim h1 (fun h ↦ h2 h.symm)
    rw [hset, interior_Ici]
  have hmem : (0 : ℝ) ∈ gradClusterSet f 0 := by
    refine ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat,
      fun n ↦ ?_, ?_⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hev : (fun x : ℝ ↦ (f x).toReal) =ᶠ[𝓝 (1 / ((n : ℝ) + 1))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with x hx
        simp [f, mem_Ioi.mp hx]
      refine ⟨hdom ▸ hpos, (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev⟩
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hev : (fun x : ℝ ↦ (f x).toReal) =ᶠ[𝓝 (1 / ((n : ℝ) + 1))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with x hx
        simp [f, mem_Ioi.mp hx]
      rw [hev.gradient_eq, gradient_eq_deriv', deriv_const]
  have hnot : (0 : ℝ) ∉ subdifferential (innerₗ ℝ) f 0 := fun h ↦ by
    have h1 := ((mem_subdifferential_iff (innerₗ ℝ)).mp h).2.2 1
    have h0 : f 0 = (1 : EReal) := by simp [f]
    have h1' : f 1 = (0 : EReal) := by simp [f]
    have hpair : (innerₗ ℝ) ((1 : ℝ) - 0) 0 = 0 := by simp
    rw [h0, h1', hpair, EReal.coe_zero, add_zero] at h1
    exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr zero_lt_one) h1
  exact ⟨hconv, hbot, hmem, hnot⟩

end Witnesses

end ConvexAnalysis
