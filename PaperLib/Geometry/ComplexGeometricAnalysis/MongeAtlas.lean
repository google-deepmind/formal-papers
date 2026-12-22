/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeOverlap
public import TauCeti.Analysis.Holder.Algebra

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Atlas Hölder Banach Spaces `AtlasHolder0` and `AtlasHolder2`

This module constructs the atlas-based Hölder Banach spaces `C^{0, α}(M)` (`AtlasHolder0`) and
`C^{2, α}(M)` (`AtlasHolder2`) over a fixed finite holomorphic atlas `A` on a compact complex
manifold `M`:
1. `HolderSpace` constructors on compact convex closed balls (`holderSpaceOfHolderOnWith`,
   `exists_holderOnWith_of_contDiffOn_one_closedBall`) and segment-integral FTC equivalence
   (`segmentIntegralCLM`, `segment_integral_of_hasFDerivAt`, `hasFDerivAt_of_segment_integral`).
2. Closed Banach subspaces `AtlasHolder0` and `AtlasHolder2`, pointwise evaluation on `M`, `C²`
   regularity on all of `chartBigBall A a`, exact agreement of jet derivatives with `fderiv` on
   all of `chartBall A a`, the continuous linear Levi-matrix map `leviEntryCLM`, smooth embeddings
   `ofSmooth`, and atlas-induced chart-extension Hölder bounds (`exists_holderOnWith_chartMap`,
   `exists_holderOnWith_iteratedFDeriv_two_bigBall`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set TauCeti TauCeti.PDE
open PaperLib.Geometry.ComplexGeometricAnalysis (contDiffOn_comp_chartPoint)
open scoped BoundedContinuousFunction ComplexConjugate ComplexOrder ContDiff Manifold
  MatrixOrder NNReal RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

/-! ### Section 1: Compact-Ball `HolderSpace` Constructors and Segment-Integral FTC -/

section SegmentFTC

variable {E₀ Y : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Build a `HolderSpace α K Y` element from a continuous `α`-Hölder function on compact `K`. -/
def holderSpaceOfHolderOnWith {X : Type*} [MetricSpace X] {α : ℝ≥0} {K : Set X}
    (hKc : IsCompact K) {f : X → Y} (hcont : ContinuousOn f K) {C : ℝ≥0}
    (hhol : HolderOnWith C α f K) : HolderSpace α K Y :=
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hhw : HolderWith C α (fun x : K ↦ f x.val) :=
    holderOnWith_univ.mp <| holderOnWith_iff_dist_le.mpr fun x _ y _ ↦
      (holderOnWith_iff_dist_le.mp hhol) x.val x.property y.val y.property
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨fun x : K ↦ f x.val, hcont.domRestrict⟩)
    hhw.memHolder

@[simp]
theorem holderSpaceOfHolderOnWith_apply {X : Type*} [MetricSpace X] {α : ℝ≥0} {K : Set X}
    (hKc : IsCompact K) {f : X → Y} (hcont : ContinuousOn f K) {C : ℝ≥0}
    (hhol : HolderOnWith C α f K) (x : K) :
    holderSpaceOfHolderOnWith hKc hcont hhol x = f x.val :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

theorem norm_holderSpaceOfHolderOnWith_le {X : Type*} [MetricSpace X] {α : ℝ≥0} {K : Set X}
    (hKc : IsCompact K) {f : X → Y} (hcont : ContinuousOn f K) {C : ℝ≥0}
    (hhol : HolderOnWith C α f K) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ K, ‖f x‖ ≤ M) :
    ‖holderSpaceOfHolderOnWith hKc hcont hhol‖ ≤ M + C := by
  refine HolderSpace.norm_le_of_norm_le_of_holderWith hM0 (fun x ↦ ?_) ?_
  · rw [holderSpaceOfHolderOnWith_apply]; exact hM x.val x.property
  · refine holderOnWith_univ.mp <| holderOnWith_iff_dist_le.mpr fun x _ y _ ↦ ?_
    rw [holderSpaceOfHolderOnWith_apply, holderSpaceOfHolderOnWith_apply]
    exact (holderOnWith_iff_dist_le.mp hhol) x.val x.property y.val y.property

/-- A `C¹` function on an open neighborhood of a compact convex closed ball `closedBall x₀ R`
is `α`-Hölder on `closedBall x₀ R` for every `α ≤ 1`. -/
theorem exists_holderOnWith_of_contDiffOn_one_closedBall [FiniteDimensional ℝ E₀]
    {α : ℝ≥0} (hα1 : α ≤ 1) {x₀ : E₀} {R : ℝ} (hR : 0 < R)
    {U : Set E₀} (hU : IsOpen U) (hsub : closedBall x₀ R ⊆ U)
    {f : E₀ → Y} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ≥0, HolderOnWith C α f (closedBall x₀ R) := by
  have hKc : IsCompact (closedBall x₀ R) := isCompact_closedBall _ _
  have hfd_cont : ContinuousOn (fderiv ℝ f) (closedBall x₀ R) :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hfd_cont
  let M' : ℝ≥0 := (max M 0).toNNReal
  have hlip : LipschitzOnWith M' f (closedBall x₀ R) :=
    (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by norm_num))
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact (hM x hx).trans (le_max_left _ _))
  refine ⟨M' * ((2 * R) ^ (1 - (α : ℝ))).toNNReal,
    holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
  have hdist_le : dist x y ≤ 2 * R := by
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ R + R := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
      _ = 2 * R := by ring
  have hdiff_nn : (0 : ℝ) ≤ 1 - (α : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα1)
  have hpow_nn : (0 : ℝ) ≤ (2 * R) ^ (1 - (α : ℝ)) := by positivity
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hpow_nn]
  by_cases hxy : dist x y = 0
  · have hEq : x = y := dist_eq_zero.mp hxy
    subst hEq
    simp only [dist_self]
    positivity
  · have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hxy_pos, sub_add_cancel, Real.rpow_one]
    calc dist (f x) (f y) ≤ (M' : ℝ) * dist x y := hlip.dist_le_mul x hx y hy
      _ = (M' : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
            conv_lhs => rw [hsplit]
      _ = (M' : ℝ) * dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring
      _ ≤ (M' : ℝ) * (2 * R) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr

/-- Continuous radial retraction of `E₀` onto `closedBall (0 : E₀) R`. -/
def radialRetract {R : ℝ} (hR : 0 < R) (x : E₀) : closedBall (0 : E₀) R :=
  ⟨(R / max ‖x‖ R) • x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmax_pos : 0 < max ‖x‖ R := lt_of_lt_of_le hR (le_max_right _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hmax_pos]
    exact mul_le_mul_of_nonneg_left (le_max_left ‖x‖ R) hR.le⟩

theorem radialRetract_of_mem {R : ℝ} (hR : 0 < R) {x : E₀}
    (hx : x ∈ closedBall (0 : E₀) R) :
    (radialRetract hR x).val = x := by
  have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  simp [radialRetract, max_eq_right hx', div_self hR.ne']

theorem continuous_radialRetract {R : ℝ} (hR : 0 < R) :
    Continuous (radialRetract (E₀ := E₀) hR) := by
  refine Continuous.subtype_mk ?_ _
  refine (continuous_const.div (continuous_norm.max continuous_const) fun x ↦ ?_).smul
    continuous_id
  exact (lt_of_lt_of_le hR (le_max_right ‖x‖ R)).ne'

/-- Clamped affine point on the segment from `x` to `y` in `closedBall 0 R`. -/
def segPt {R : ℝ} (x y : closedBall (0 : E₀) R) (t : ℝ) : closedBall (0 : E₀) R :=
  let s : ℝ := max 0 (min 1 t)
  ⟨(1 - s) • x.val + s • y.val,
    (convex_closedBall (0 : E₀) R) x.property y.property
      (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 t)))
      (le_max_left 0 (min 1 t))
      (sub_add_cancel 1 s)⟩

theorem segPt_val_of_mem_Icc {R : ℝ} (x y : closedBall (0 : E₀) R) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (segPt x y t).val = (1 - t) • x.val + t • y.val := by
  have hs : max (0 : ℝ) (min 1 t) = t := by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  simp [segPt, hs]

theorem continuous_segPt {R : ℝ} (x y : closedBall (0 : E₀) R) : Continuous (segPt x y) := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact ((continuous_const.sub hs).smul continuous_const).add (hs.smul continuous_const)

/-- Continuous linear map integrating a `HolderSpace` derivative field along the line segment
between two points `x, y : closedBall 0 R`. -/
def segmentIntegralCLM {α : ℝ≥0} {R : ℝ}
    (x y : closedBall (0 : E₀) R) :
    HolderSpace α (closedBall (0 : E₀) R) (E₀ →L[ℝ] Y) →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in (0 : ℝ)..1, g (segPt x y t) (y.val - x.val)
      map_add' := fun g₁ g₂ ↦ by
        have hint (g : HolderSpace α (closedBall (0 : E₀) R) (E₀ →L[ℝ] Y)) :
            IntervalIntegrable (fun t : ℝ ↦ g (segPt x y t) (y.val - x.val)) volume 0 1 := by
          have hc : Continuous (fun t : ℝ ↦ g (segPt x y t) (y.val - x.val)) :=
            (ContinuousLinearMap.apply ℝ Y (y.val - x.val)).continuous.comp
              (g.continuous.comp (continuous_segPt x y))
          exact hc.intervalIntegrable 0 1
        simp only [HolderSpace.add_apply, add_apply]
        exact intervalIntegral.integral_add (hint g₁) (hint g₂)
      map_smul' := fun c g ↦ by
        simp only [HolderSpace.smul_apply, smul_apply, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
    ‖y.val - x.val‖ fun g ↦ by
      have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖g (segPt x y t) (y.val - x.val)‖ ≤ ‖g‖ * ‖y.val - x.val‖ := fun t _ ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (g.norm_apply_le _) (norm_nonneg _))
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa [mul_comm] using h

@[simp]
theorem segmentIntegralCLM_apply {α : ℝ≥0} {R : ℝ}
    (x y : closedBall (0 : E₀) R)
    (g : HolderSpace α (closedBall (0 : E₀) R) (E₀ →L[ℝ] Y)) :
    segmentIntegralCLM x y g = ∫ t in (0 : ℝ)..1, g (segPt x y t) (y.val - x.val) := by
  simp [segmentIntegralCLM]

/-- FTC along segments in `closedBall 0 R` for a function with continuous derivative. -/
theorem segment_integral_of_hasFDerivAt [CompleteSpace Y] {R : ℝ}
    {f : E₀ → Y} {g : E₀ → E₀ →L[ℝ] Y}
    (hfd : ∀ z ∈ closedBall (0 : E₀) R, HasFDerivAt f (g z) z)
    (hg : ContinuousOn g (closedBall (0 : E₀) R))
    (x y : closedBall (0 : E₀) R) :
    f y.val - f x.val = ∫ t in (0 : ℝ)..1, g (segPt x y t).val (y.val - x.val) := by
  let γ : ℝ → E₀ := fun t ↦ (1 - t) • x.val + t • y.val
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ closedBall (0 : E₀) R := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (convex_closedBall (0 : E₀) R) x.property y.property (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) (g (γ t) (y.val - x.val)) t := by
    intro t ht
    have hγ_d : HasDerivAt γ (y.val - x.val) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x.val) ((-1 : ℝ) • x.val) t := by
        have h1' : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact h1'.smul_const x.val
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y.val) ((1 : ℝ) • y.val) t :=
        (hasDerivAt_id t).smul_const y.val
      convert h1.fun_add h2 using 1
      simp [sub_eq_add_neg, add_comm]
    exact (hfd (γ t) (hγ_mem t ht)).comp_hasDerivAt t hγ_d
  have hint : IntervalIntegrable (fun t : ℝ ↦ g (γ t) (y.val - x.val)) volume 0 1 := by
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hc : ContinuousOn (fun t : ℝ ↦ g (γ t) (y.val - x.val)) (Set.uIcc 0 1) :=
      (ContinuousLinearMap.apply ℝ Y (y.val - x.val)).continuous.comp_continuousOn
        (hg.comp hγ_cont.continuousOn hγ_mem)
    exact hc.intervalIntegrable (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hγ1 : γ 1 = y.val := by simp [γ]
  have hγ0 : γ 0 = x.val := by simp [γ]
  rw [Function.comp_apply, Function.comp_apply, hγ1, hγ0] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [segPt_val_of_mem_Icc x y ht]

/-- Converse FTC: a continuous pair `(f, g)` on `closedBall 0 R` satisfying the segment-integral
identity has `HasFDerivAt f (g x) x` at every interior point `x ∈ ball 0 R`. -/
theorem hasFDerivAt_of_segment_integral [CompleteSpace Y] {R : ℝ}
    {f : E₀ → Y} {g : E₀ → E₀ →L[ℝ] Y}
    (hg : ContinuousOn g (closedBall (0 : E₀) R))
    (hseg : ∀ x y : closedBall (0 : E₀) R,
      f y.val - f x.val = ∫ t in (0 : ℝ)..1, g (segPt x y t).val (y.val - x.val))
    {x : E₀} (hx : x ∈ ball (0 : E₀) R) :
    HasFDerivAt f (g x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hball_mem : ball (0 : E₀) R ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hcont_x : ContinuousAt g x :=
    hg.continuousAt (Filter.mem_of_superset hball_mem ball_subset_closedBall)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hball_mem
  obtain ⟨δ₂, hδ₂, hcont_δ⟩ := Metric.continuousAt_iff.mp hcont_x ε hε
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E₀) hδ) fun h hh ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hx_cl : x ∈ closedBall (0 : E₀) R := ball_subset_closedBall hx
  have hxh_ball : x + h ∈ ball (0 : E₀) R := by
    refine hball₁ ?_
    rw [Metric.mem_ball, dist_self_add_left]
    exact hh.trans_le (min_le_left _ _)
  have hxh_cl : x + h ∈ closedBall (0 : E₀) R := ball_subset_closedBall hxh_ball
  let xp : closedBall (0 : E₀) R := ⟨x, hx_cl⟩
  let yp : closedBall (0 : E₀) R := ⟨x + h, hxh_cl⟩
  have h1 := hseg xp yp
  have hsub : yp.val - xp.val = h := add_sub_cancel_left x h
  rw [hsub] at h1
  have h2 : g x h = ∫ _t in (0 : ℝ)..1, g x h := by simp
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ g (segPt xp yp t).val h) volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦ g (segPt xp yp t).val h) :=
      (ContinuousLinearMap.apply ℝ Y h).continuous.comp
        (hg.comp_continuous (continuous_subtypeVal.comp (continuous_segPt xp yp))
          fun t ↦ (segPt xp yp t).property)
    exact hc.intervalIntegrable 0 1
  have hdiff : f (x + h) - f x - g x h =
      ∫ t in (0 : ℝ)..1, (g (segPt xp yp t).val - g x) h := by
    rw [show f (x + h) - f x = f yp.val - f xp.val from rfl, h1, h2,
      ← intervalIntegral.integral_sub hint_g intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [sub_apply]
  change ‖f (x + h) - f x - g x h‖ ≤ ε * ‖h‖
  rw [hdiff]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(g (segPt xp yp t).val - g x) h‖ ≤ ε * ‖h‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hst := segPt_val_of_mem_Icc xp yp ⟨ht.1.le, ht.2⟩
    have hdist : dist (segPt xp yp t).val x < δ₂ := by
      rw [hst, show yp.val = x + h from rfl, show xp.val = x from rfl]
      have hsimp : (1 - t) • x + t • (x + h) - x = t • h := by
        rw [sub_smul, one_smul, smul_add]; abel
      rw [dist_eq_norm, hsimp, norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖h‖ := one_mul _
        _ < δ₂ := hh.trans_le (min_le_right _ _)
    have hgn : ‖g (segPt xp yp t).val - g x‖ ≤ ε := by
      simpa [dist_eq_norm] using (hcont_δ hdist).le
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

end SegmentFTC

/-! ### Section 2: Atlas Hölder Banach Spaces `AtlasHolder0` and `AtlasHolder2` -/

section AtlasSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The closed `ℝ`-submodule of overlap-compatible `α`-Hölder functions on a finite holomorphic
atlas. -/
def atlasHolder0Submodule {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :
    Submodule ℝ (∀ a : Fin A.N, HolderSpace α (chartBall A a) ℝ) where
  carrier := {f | ∀ (a₁ a₂ : Fin A.N) (x₁ : chartBall A a₁) (x₂ : chartBall A a₂),
    chartMap A a₁ x₁.val = chartMap A a₂ x₂.val → f a₁ x₁ = f a₂ x₂}
  zero_mem' := fun _ _ _ _ _ ↦ rfl
  add_mem' := fun hf hg a₁ a₂ x₁ x₂ h ↦ by
    rw [Pi.add_apply, HolderSpace.add_apply, Pi.add_apply, HolderSpace.add_apply,
      hf a₁ a₂ x₁ x₂ h, hg a₁ a₂ x₁ x₂ h]
  smul_mem' := fun c f hf a₁ a₂ x₁ x₂ h ↦ by
    rw [Pi.smul_apply, HolderSpace.smul_apply, Pi.smul_apply, HolderSpace.smul_apply,
      hf a₁ a₂ x₁ x₂ h]

@[simp]
theorem mem_atlasHolder0Submodule_iff {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0)
    (f : ∀ a : Fin A.N, HolderSpace α (chartBall A a) ℝ) :
    f ∈ atlasHolder0Submodule A α ↔
      ∀ (a₁ a₂ : Fin A.N) (x₁ : chartBall A a₁) (x₂ : chartBall A a₂),
        chartMap A a₁ x₁.val = chartMap A a₂ x₂.val → f a₁ x₁ = f a₂ x₂ :=
  Iff.rfl

theorem isClosed_atlasHolder0Submodule {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :
    IsClosed (atlasHolder0Submodule A α :
      Set (∀ a : Fin A.N, HolderSpace α (chartBall A a) ℝ)) := by
  have hset : (atlasHolder0Submodule A α :
        Set (∀ a : Fin A.N, HolderSpace α (chartBall A a) ℝ)) =
      ⋂ (a₁ : Fin A.N) (a₂ : Fin A.N) (x₁ : chartBall A a₁) (x₂ : chartBall A a₂)
        (_ : chartMap A a₁ x₁.val = chartMap A a₂ x₂.val),
        (fun f : ∀ a : Fin A.N, HolderSpace α (chartBall A a) ℝ ↦
          f a₁ x₁ - f a₂ x₂) ⁻¹' {0} := by
    ext f
    simp only [SetLike.mem_coe, mem_atlasHolder0Submodule_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, sub_eq_zero]
  rw [hset]
  refine isClosed_iInter fun a₁ ↦ isClosed_iInter fun a₂ ↦ isClosed_iInter fun x₁ ↦
    isClosed_iInter fun x₂ ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
  let ev₁ : (∀ a : Fin A.N, HolderSpace α (chartBall A a) ℝ) →L[ℝ] ℝ :=
    (HolderSpace.evalCLM x₁).comp (ContinuousLinearMap.proj (R := ℝ) a₁)
  let ev₂ : (∀ a : Fin A.N, HolderSpace α (chartBall A a) ℝ) →L[ℝ] ℝ :=
    (HolderSpace.evalCLM x₂).comp (ContinuousLinearMap.proj (R := ℝ) a₂)
  exact (ev₁ - ev₂).continuous.congr fun f ↦ by simp [ev₁, ev₂]

/-- The Banach space `C^{0, α}(M)` defined over a finite holomorphic atlas `A`. -/
abbrev AtlasHolder0 {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :=
  atlasHolder0Submodule A α

instance instCompleteSpaceAtlasHolder0 {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :
    CompleteSpace (AtlasHolder0 A α) :=
  (isClosed_atlasHolder0Submodule A α).completeSpace_coe

/-- Pointwise evaluation on `M` of an element of `AtlasHolder0 A α`. -/
def evalM0 {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (f : AtlasHolder0 A α) (q : M) : ℝ :=
  let a := (A.hcov q).choose
  let y := (A.hcov q).choose_spec.choose
  let hy : y ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a])
      (A.hcov q).choose_spec.choose_spec.1)
  f.val a ⟨y, hy⟩

theorem evalM0_chartMap {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (f : AtlasHolder0 A α) (a : Fin A.N) (x : chartBall A a) :
    evalM0 f (chartMap A a x.val) = f.val a x := by
  dsimp only [evalM0]
  exact f.property _ a _ x (A.hcov (chartMap A a x.val)).choose_spec.choose_spec.2

theorem abs_evalM0_le {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (f : AtlasHolder0 A α) (q : M) :
    |evalM0 f q| ≤ ‖f‖ := by
  obtain ⟨a, y, hy, rfl⟩ := A.hcov q
  have hy' : y ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
  rw [evalM0_chartMap f a ⟨y, hy'⟩]
  calc |f.val a ⟨y, hy'⟩| = ‖f.val a ⟨y, hy'⟩‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f.val a‖ := (f.val a).norm_apply_le _
    _ ≤ ‖f.val‖ := norm_le_pi_norm f.val a
    _ = ‖f‖ := Submodule.norm_coe f

theorem ext_evalM0 {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    {f g : AtlasHolder0 A α} (h : ∀ q : M, evalM0 f q = evalM0 g q) : f = g := by
  apply Subtype.ext
  funext a
  ext x
  rw [← evalM0_chartMap f a x, ← evalM0_chartMap g a x, h]

/-- Embed a smooth real function on `M` into `AtlasHolder0 A α` (for `α ≤ 1`). -/
def ofSmooth0 [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : AtlasHolder0 A α := by
  have hcd (a : Fin A.N) : ContDiffOn ℝ 1 (f ∘ chartMap A a) (chartBigBall A a) := by
    have h1 : ContDiffOn ℝ ∞ (fun x ↦ f (chartPoint A.b (A.p a) ((realifyComplex n).symm x)))
        (chartBigBall A a) := by
      have hcd_p := contDiffOn_comp_chartPoint A.b f (A.p a)
      have hmap : MapsTo (realifyComplex n).symm (chartBigBall A a)
          (chartCenter A.b (A.p a) ⁻¹' (chartAt E (A.p a)).target) :=
        fun x hx ↦ mem_target_of_mem_bigBall A a hx
      exact hcd_p.comp (realifyComplex n).symm.contDiff.contDiffOn hmap
    exact h1.of_le (by simp)
  have hhol (a : Fin A.N) :
      ∃ C : ℝ≥0, HolderOnWith C α (f ∘ chartMap A a) (chartBall A a) :=
    exists_holderOnWith_of_contDiffOn_one_closedBall hα1 (by linarith [A.hr a]) isOpen_ball
      (chartBall_subset_bigBall A a) (hcd a)
  refine ⟨fun a ↦ holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
      ((hcd a).continuousOn.mono (chartBall_subset_bigBall A a)) (hhol a).choose_spec, ?_⟩
  intro a₁ a₂ x₁ x₂ hov
  simp only [holderSpaceOfHolderOnWith_apply, Function.comp_apply, hov]

@[simp]
theorem ofSmooth0_apply [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (a : Fin A.N) (x : chartBall A a) :
    (ofSmooth0 A hα1 f).val a x = f (chartMap A a x.val) := by
  simp [ofSmooth0]

@[simp]
theorem evalM0_ofSmooth0 [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (q : M) :
    evalM0 (ofSmooth0 A hα1 f) q = f q := by
  obtain ⟨a, y, hy, rfl⟩ := A.hcov q
  have hy' : y ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
  exact (evalM0_chartMap (ofSmooth0 A hα1 f) a ⟨y, hy'⟩).trans
    (ofSmooth0_apply A hα1 f a ⟨y, hy'⟩)

/-- Ambient second-order Hölder jet on a single chart ball `chartBall A a`. -/
abbrev ChartJet {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) (a : Fin A.N) :=
  HolderSpace α (chartBall A a) ℝ ×
  HolderSpace α (chartBall A a) (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) ×
  HolderSpace α (chartBall A a)
    (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)

/-- The closed `ℝ`-submodule of overlap-compatible second-order Hölder jets satisfying the
segment-integral FTC identities on every chart ball. -/
def atlasHolder2Submodule {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :
    Submodule ℝ (∀ a : Fin A.N, ChartJet A α a) where
  carrier := {J |
    (∀ (a₁ a₂ : Fin A.N) (x₁ : chartBall A a₁) (x₂ : chartBall A a₂),
      chartMap A a₁ x₁.val = chartMap A a₂ x₂.val → (J a₁).1 x₁ = (J a₂).1 x₂) ∧
    (∀ (a : Fin A.N) (x y : chartBall A a),
      (J a).1 y - (J a).1 x = segmentIntegralCLM x y (J a).2.1) ∧
    (∀ (a : Fin A.N) (x y : chartBall A a),
      (J a).2.1 y - (J a).2.1 x = segmentIntegralCLM x y (J a).2.2)}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' := fun {J K} hJ hK ↦
    ⟨fun a₁ a₂ x₁ x₂ h ↦ by
      change (J a₁).1 x₁ + (K a₁).1 x₁ = (J a₂).1 x₂ + (K a₂).1 x₂
      rw [hJ.1 a₁ a₂ x₁ x₂ h, hK.1 a₁ a₂ x₁ x₂ h],
     fun a x y ↦ by
      change ((J a).1 y + (K a).1 y) - ((J a).1 x + (K a).1 x) =
        segmentIntegralCLM x y ((J a).2.1 + (K a).2.1)
      rw [map_add, ← hJ.2.1 a x y, ← hK.2.1 a x y]
      ring,
     fun a x y ↦ by
      change ((J a).2.1 y + (K a).2.1 y) - ((J a).2.1 x + (K a).2.1 x) =
        segmentIntegralCLM x y ((J a).2.2 + (K a).2.2)
      rw [map_add, ← hJ.2.2 a x y, ← hK.2.2 a x y]
      abel⟩
  smul_mem' := fun c {J} hJ ↦
    ⟨fun a₁ a₂ x₁ x₂ h ↦ by
      change c • (J a₁).1 x₁ = c • (J a₂).1 x₂
      rw [hJ.1 a₁ a₂ x₁ x₂ h],
     fun a x y ↦ by
      change c • (J a).1 y - c • (J a).1 x = segmentIntegralCLM x y (c • (J a).2.1)
      rw [map_smul, ← hJ.2.1 a x y, smul_sub],
     fun a x y ↦ by
      change c • (J a).2.1 y - c • (J a).2.1 x = segmentIntegralCLM x y (c • (J a).2.2)
      rw [map_smul, ← hJ.2.2 a x y, smul_sub]⟩

theorem mem_atlasHolder2Submodule_iff {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0)
    (J : ∀ a : Fin A.N, ChartJet A α a) :
    J ∈ atlasHolder2Submodule A α ↔
      (∀ (a₁ a₂ : Fin A.N) (x₁ : chartBall A a₁) (x₂ : chartBall A a₂),
        chartMap A a₁ x₁.val = chartMap A a₂ x₂.val → (J a₁).1 x₁ = (J a₂).1 x₂) ∧
      (∀ (a : Fin A.N) (x y : chartBall A a),
        (J a).1 y - (J a).1 x = segmentIntegralCLM x y (J a).2.1) ∧
      (∀ (a : Fin A.N) (x y : chartBall A a),
        (J a).2.1 y - (J a).2.1 x = segmentIntegralCLM x y (J a).2.2) :=
  Iff.rfl

theorem isClosed_atlasHolder2Submodule {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :
    IsClosed (atlasHolder2Submodule A α : Set (∀ a : Fin A.N, ChartJet A α a)) := by
  let p0 (a : Fin A.N) :
      (∀ b : Fin A.N, ChartJet A α b) →L[ℝ] HolderSpace α (chartBall A a) ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj (R := ℝ) a)
  let p1 (a : Fin A.N) :
      (∀ b : Fin A.N, ChartJet A α b) →L[ℝ]
        HolderSpace α (chartBall A a) (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj (R := ℝ) a))
  let p2 (a : Fin A.N) :
      (∀ b : Fin A.N, ChartJet A α b) →L[ℝ]
        HolderSpace α (chartBall A a)
          (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ]
            EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj (R := ℝ) a))
  let S₁ : Set (∀ a : Fin A.N, ChartJet A α a) :=
    ⋂ (a₁ : Fin A.N) (a₂ : Fin A.N) (x₁ : chartBall A a₁) (x₂ : chartBall A a₂)
      (_ : chartMap A a₁ x₁.val = chartMap A a₂ x₂.val),
      (fun J : ∀ a : Fin A.N, ChartJet A α a ↦ (J a₁).1 x₁ - (J a₂).1 x₂) ⁻¹' {0}
  let S₂ : Set (∀ a : Fin A.N, ChartJet A α a) :=
    ⋂ (a : Fin A.N) (x : chartBall A a) (y : chartBall A a),
      (fun J : ∀ a : Fin A.N, ChartJet A α a ↦
        (J a).1 y - (J a).1 x - segmentIntegralCLM x y (J a).2.1) ⁻¹' {0}
  let S₃ : Set (∀ a : Fin A.N, ChartJet A α a) :=
    ⋂ (a : Fin A.N) (x : chartBall A a) (y : chartBall A a),
      (fun J : ∀ a : Fin A.N, ChartJet A α a ↦
        (J a).2.1 y - (J a).2.1 x - segmentIntegralCLM x y (J a).2.2) ⁻¹' {0}
  have hset : (atlasHolder2Submodule A α : Set (∀ a : Fin A.N, ChartJet A α a)) =
      S₁ ∩ (S₂ ∩ S₃) := by
    ext J
    simp only [S₁, S₂, S₃, SetLike.mem_coe, mem_atlasHolder2Submodule_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
  rw [hset]
  refine (isClosed_iInter fun a₁ ↦ isClosed_iInter fun a₂ ↦ isClosed_iInter fun x₁ ↦
      isClosed_iInter fun x₂ ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_).inter
    ((isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_singleton.preimage ?_).inter
     (isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_singleton.preimage ?_))
  · exact ((((HolderSpace.evalCLM x₁).comp (p0 a₁)) -
      ((HolderSpace.evalCLM x₂).comp (p0 a₂))).continuous).congr fun J ↦ by simp [p0]
  · exact (((((HolderSpace.evalCLM y).comp (p0 a)) - ((HolderSpace.evalCLM x).comp (p0 a))) -
      ((segmentIntegralCLM x y).comp (p1 a))).continuous).congr fun J ↦ by simp [p0, p1]
  · exact (((((HolderSpace.evalCLM y).comp (p1 a)) - ((HolderSpace.evalCLM x).comp (p1 a))) -
      ((segmentIntegralCLM x y).comp (p2 a))).continuous).congr fun J ↦ by simp [p1, p2]

/-- The Banach space `C^{2, α}(M)` defined over a finite holomorphic atlas `A`. -/
abbrev AtlasHolder2 {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :=
  atlasHolder2Submodule A α

instance instCompleteSpaceAtlasHolder2 {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :
    CompleteSpace (AtlasHolder2 A α) :=
  (isClosed_atlasHolder2Submodule A α).completeSpace_coe

/-- Forgetful continuous linear inclusion `AtlasHolder2 A α →L[ℝ] AtlasHolder0 A α`. -/
def toAtlasHolder0 {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0) :
    AtlasHolder2 A α →L[ℝ] AtlasHolder0 A α :=
  ((ContinuousLinearMap.pi fun a : Fin A.N ↦
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj (R := ℝ) a)).comp
      (atlasHolder2Submodule A α).subtypeL).codRestrict
    (atlasHolder0Submodule A α) fun u ↦ u.property.1

@[simp]
theorem toAtlasHolder0_apply {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0)
    (u : AtlasHolder2 A α) (a : Fin A.N) :
    (toAtlasHolder0 A α u).val a = (u.val a).1 := by
  dsimp only [toAtlasHolder0]
  rfl

/-- Pointwise evaluation on `M` of an element of `AtlasHolder2 A α`. -/
def evalM2 {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (u : AtlasHolder2 A α) (q : M) : ℝ :=
  evalM0 (toAtlasHolder0 A α u) q

theorem evalM2_chartMap {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (u : AtlasHolder2 A α) (a : Fin A.N) (x : chartBall A a) :
    evalM2 u (chartMap A a x.val) = (u.val a).1 x :=
  evalM0_chartMap (toAtlasHolder0 A α u) a x

theorem abs_evalM2_le {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (u : AtlasHolder2 A α) (q : M) :
    |evalM2 u q| ≤ ‖u‖ := by
  obtain ⟨a, y, hy, rfl⟩ := A.hcov q
  have hy' : y ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
  rw [evalM2_chartMap u a ⟨y, hy'⟩]
  exact ((u.val a).1.norm_apply_le ⟨y, hy'⟩).trans
    ((norm_fst_le (u.val a)).trans ((norm_le_pi_norm u.val a).trans (Submodule.norm_coe u).le))

/-- Chartwise `C²` regularity of `evalM2 u ∘ chartMap A a` on `chartOpenBall A a`, together with
exact derivative formulas. -/
theorem contDiffOn_openBall_evalM2 {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0}
    (u : AtlasHolder2 A α) (a : Fin A.N) :
    ContDiffOn ℝ 2 (evalM2 u ∘ chartMap A a) (chartOpenBall A a) ∧
    (∀ x : chartBall A a, x.val ∈ chartOpenBall A a →
      fderiv ℝ (evalM2 u ∘ chartMap A a) x.val = (u.val a).2.1 x) ∧
    (∀ x : chartBall A a, x.val ∈ chartOpenBall A a →
      fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x.val = (u.val a).2.2 x) := by
  have hRa : 0 < (9 / 8) * A.r a := by linarith [A.hr a]
  let extVal : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := fun x ↦ (u.val a).1 (radialRetract hRa x)
  let extDer : EuclideanSpace ℝ (Fin (2 * n)) →
      (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) :=
    fun x ↦ (u.val a).2.1 (radialRetract hRa x)
  let extHes : EuclideanSpace ℝ (Fin (2 * n)) →
      (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) :=
    fun x ↦ (u.val a).2.2 (radialRetract hRa x)
  have hcont_der : ContinuousOn extDer (chartBall A a) :=
    ((u.val a).2.1.continuous.comp (continuous_radialRetract hRa)).continuousOn
  have hcont_hes : ContinuousOn extHes (chartBall A a) :=
    ((u.val a).2.2.continuous.comp (continuous_radialRetract hRa)).continuousOn
  have hret_eq (p : chartBall A a) : radialRetract hRa p.val = p :=
    Subtype.ext (radialRetract_of_mem hRa p.property)
  have hfd1 (x : chartBall A a) (hx : x.val ∈ chartOpenBall A a) :
      HasFDerivAt extVal ((u.val a).2.1 x) x.val := by
    have h := hasFDerivAt_of_segment_integral (f := extVal) (g := extDer) hcont_der
      (fun p q ↦ by
        simp only [extVal, extDer, hret_eq p, hret_eq q]
        have hseg := u.property.2.1 a p q
        rw [segmentIntegralCLM_apply] at hseg
        rw [hseg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [hret_eq (segPt p q t)]) hx
    simpa [extDer, hret_eq x] using h
  have hfd2 (x : chartBall A a) (hx : x.val ∈ chartOpenBall A a) :
      HasFDerivAt extDer ((u.val a).2.2 x) x.val := by
    have h := hasFDerivAt_of_segment_integral (f := extDer) (g := extHes) hcont_hes
      (fun p q ↦ by
        simp only [extDer, extHes, hret_eq p, hret_eq q]
        have hseg := u.property.2.2 a p q
        rw [segmentIntegralCLM_apply] at hseg
        rw [hseg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [hret_eq (segPt p q t)]) hx
    simpa [extHes, hret_eq x] using h
  have heq_open : EqOn (evalM2 u ∘ chartMap A a) extVal (chartOpenBall A a) := by
    intro y hy
    have hy' : y ∈ chartBall A a := ball_subset_closedBall hy
    simp only [Function.comp_apply, extVal, hret_eq ⟨y, hy'⟩]
    exact evalM2_chartMap u a ⟨y, hy'⟩
  have hder_eq (x : chartBall A a) (hx : x.val ∈ chartOpenBall A a) :
      fderiv ℝ (evalM2 u ∘ chartMap A a) x.val = (u.val a).2.1 x := by
    have hev : (evalM2 u ∘ chartMap A a) =ᶠ[𝓝 x.val] extVal :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) heq_open
    rw [hev.fderiv_eq]
    exact (hfd1 x hx).fderiv
  have hhes_eq (x : chartBall A a) (hx : x.val ∈ chartOpenBall A a) :
      fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x.val = (u.val a).2.2 x := by
    have hev : fderiv ℝ (evalM2 u ∘ chartMap A a) =ᶠ[𝓝 x.val] extDer := by
      refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ ?_
      have hy' : y ∈ chartBall A a := ball_subset_closedBall hy
      simp only [extDer, hret_eq ⟨y, hy'⟩]
      exact hder_eq ⟨y, hy'⟩ hy
    rw [hev.fderiv_eq]
    exact (hfd2 x hx).fderiv
  have hcd2 : ContDiffOn ℝ 2 (evalM2 u ∘ chartMap A a) (chartOpenBall A a) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun y hy ↦ (HasFDerivAt.congr_of_eventuallyEq
        (hfd1 ⟨y, ball_subset_closedBall hy⟩ hy)
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
          heq_open)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    have heq_f1 : EqOn (fderiv ℝ (evalM2 u ∘ chartMap A a)) extDer (chartOpenBall A a) := by
      intro y hy
      simp only [extDer, hret_eq ⟨y, ball_subset_closedBall hy⟩]
      exact hder_eq ⟨y, ball_subset_closedBall hy⟩ hy
    refine ⟨fun y hy ↦ (HasFDerivAt.congr_of_eventuallyEq
        (hfd2 ⟨y, ball_subset_closedBall hy⟩ hy)
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
          heq_f1)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    have heq_f2 : EqOn (fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)))
        extHes (chartOpenBall A a) := by
      intro y hy
      simp only [extHes, hret_eq ⟨y, ball_subset_closedBall hy⟩]
      exact hhes_eq ⟨y, ball_subset_closedBall hy⟩ hy
    exact (hcont_hes.mono ball_subset_closedBall).congr heq_f2
  exact ⟨hcd2, hder_eq, hhes_eq⟩

/-- Upgrade: `evalM2 u ∘ chartMap A a` is `C²` on the entire open ball `chartBigBall A a`. -/
theorem contDiffOn_bigBall_evalM2 [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0} (u : AtlasHolder2 A α) (a : Fin A.N) :
    ContDiffOn ℝ 2 (evalM2 u ∘ chartMap A a) (chartBigBall A a) := by
  intro x hx
  obtain ⟨a₃, y₃, hy₃_ball, hy₃_eq⟩ := A.hcov (chartMap A a x)
  have hy₃_open : y₃ ∈ chartOpenBall A a₃ :=
    ball_subset_ball (by linarith [A.hr a₃]) hy₃_ball
  have hq_src : chartMap A a x ∈ (chartAt E (A.p a₃)).source := by
    rw [← hy₃_eq, chartPoint_def]
    exact (chartAt E (A.p a₃)).map_target
      (mem_target_of_mem_chartBall A a₃ (ball_subset_closedBall hy₃_open))
  have htr_cd : ContDiffAt ℝ 2 (chartTrans A a a₃) x :=
    (contDiffAt_chartTrans A a a₃ hx hq_src).of_le (by simp)
  have htr_val : chartTrans A a a₃ x = y₃ := by
    rw [chartTrans_def, ← hy₃_eq]
    exact chartInv_chartMap A a₃
      (ball_subset_closedBall (chartBall_subset_bigBall A a₃ (ball_subset_closedBall hy₃_open)))
  have hu₃_cd : ContDiffAt ℝ 2 (evalM2 u ∘ chartMap A a₃) (chartTrans A a a₃ x) := by
    rw [htr_val]
    exact (contDiffOn_openBall_evalM2 u a₃).1.contDiffAt (isOpen_ball.mem_nhds hy₃_open)
  have hev : (evalM2 u ∘ chartMap A a) =ᶠ[𝓝 x]
      (evalM2 u ∘ chartMap A a₃) ∘ chartTrans A a a₃ :=
    (chartMap_comp_chartTrans_eventuallyEq A a a₃ hx hq_src).mono fun y hy ↦ by
      simp [Function.comp_apply, hy]
  exact ((hu₃_cd.comp x htr_cd).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Agreement of the recorded first and second derivatives of `u : AtlasHolder2 A α` with
`fderiv` of `evalM2 u ∘ chartMap A a` on all of `chartBall A a` (including the boundary). -/
theorem deriv_and_hess_eq_on_chartBall [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} {A : AyHolAtlas E M n} {α : ℝ≥0} (u : AtlasHolder2 A α) (a : Fin A.N)
    (x : chartBall A a) :
    (u.val a).2.1 x = fderiv ℝ (evalM2 u ∘ chartMap A a) x.val ∧
    (u.val a).2.2 x = fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x.val := by
  let s : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hs_pos (k : ℕ) : 0 < s k := by
    dsimp only [s]
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hs_lt (k : ℕ) : s k < 1 := by
    dsimp only [s]
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hxk_open (k : ℕ) : s k • x.val ∈ chartOpenBall A a := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs_pos k).le]
    have hx_norm : ‖x.val‖ ≤ (9 / 8) * A.r a := by
      simpa [dist_zero_right] using mem_closedBall.mp x.property
    calc s k * ‖x.val‖ ≤ s k * ((9 / 8) * A.r a) :=
          mul_le_mul_of_nonneg_left hx_norm (hs_pos k).le
      _ < 1 * ((9 / 8) * A.r a) := mul_lt_mul_of_pos_right (hs_lt k) (by linarith [A.hr a])
      _ = (9 / 8) * A.r a := one_mul _
  let xk : ℕ → chartBall A a := fun k ↦ ⟨s k • x.val, ball_subset_closedBall (hxk_open k)⟩
  have hs_tend : Tendsto s atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s] using tendsto_const_nhds.sub h0
  have hxk_tend : Tendsto xk atTop (𝓝 x) := by
    rw [tendsto_subtype_rng]
    simpa [xk] using hs_tend.smul (tendsto_const_nhds (x := x.val))
  have hxk_val_tend : Tendsto (fun k ↦ (xk k).val) atTop (𝓝 x.val) :=
    tendsto_subtype_rng.mp hxk_tend
  have hcd_big := contDiffOn_bigBall_evalM2 u a
  have hx_big : x.val ∈ chartBigBall A a := chartBall_subset_bigBall A a x.property
  have hopen_info := contDiffOn_openBall_evalM2 u a
  constructor
  · have hL : Tendsto (fun k ↦ (u.val a).2.1 (xk k)) atTop (𝓝 ((u.val a).2.1 x)) :=
      ((u.val a).2.1.continuous.tendsto x).comp hxk_tend
    have hR : Tendsto (fun k ↦ fderiv ℝ (evalM2 u ∘ chartMap A a) (xk k).val) atTop
        (𝓝 (fderiv ℝ (evalM2 u ∘ chartMap A a) x.val)) :=
      ((hcd_big.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).continuousAt
        (isOpen_ball.mem_nhds hx_big)).tendsto.comp hxk_val_tend
    have heq : (fun k ↦ (u.val a).2.1 (xk k)) =
        fun k ↦ fderiv ℝ (evalM2 u ∘ chartMap A a) (xk k).val :=
      funext fun k ↦ (hopen_info.2.1 (xk k) (hxk_open k)).symm
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  · have hL : Tendsto (fun k ↦ (u.val a).2.2 (xk k)) atTop (𝓝 ((u.val a).2.2 x)) :=
      ((u.val a).2.2.continuous.tendsto x).comp hxk_tend
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (evalM2 u ∘ chartMap A a)) (chartBigBall A a) :=
      hcd_big.fderiv_of_isOpen isOpen_ball (by norm_num)
    have hR : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) (xk k).val) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) x.val)) :=
      ((hcd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
        (isOpen_ball.mem_nhds hx_big)).tendsto.comp hxk_val_tend
    have heq : (fun k ↦ (u.val a).2.2 (xk k)) =
        fun k ↦ fderiv ℝ (fderiv ℝ (evalM2 u ∘ chartMap A a)) (xk k).val :=
      funext fun k ↦ (hopen_info.2.2 (xk k) (hxk_open k)).symm
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR

/-- Continuous `ℝ`-linear map extracting the `(p, q)` entry of the complex Levi matrix from a
second Fréchet derivative bilinear map. -/
def leviEntryMap {n : ℕ} (p q : Fin n) :
    (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) →L[ℝ] ℂ :=
  let ev (i j : Fin (2 * n)) :
      (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
  let rePart := (1 / 4 : ℝ) • (ev (realIdx p) (realIdx q) + ev (imagIdx p) (imagIdx q))
  let imPart := (1 / 4 : ℝ) • (ev (imagIdx p) (realIdx q) - ev (realIdx p) (imagIdx q))
  Complex.ofRealCLM.comp rePart +
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp imPart)

theorem leviEntryMap_fderiv_fderiv {n : ℕ} {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hu : ContDiffAt ℝ 2 u x) (p q : Fin n) :
    leviEntryMap p q (fderiv ℝ (fderiv ℝ u) x) = realifyLeviMatrix u x p q := by
  rw [realifyLeviMatrix_apply hu p q]
  simp only [leviEntryMap]
  apply Complex.ext <;> simp <;> ring

/-- Continuous linear map extracting the `(p, q)` complex Levi-matrix entry on chart `a` as an
element of `HolderSpace α (chartBall A a) ℂ`. -/
def leviEntryCLM {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0)
    (a : Fin A.N) (p q : Fin n) :
    AtlasHolder2 A α →L[ℝ] HolderSpace α (chartBall A a) ℂ :=
  (HolderSpace.compLeftL (leviEntryMap p q)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.proj (R := ℝ) a).comp (atlasHolder2Submodule A α).subtypeL)))

theorem leviEntryCLM_apply [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    {A : AyHolAtlas E M n} {α : ℝ≥0} (u : AtlasHolder2 A α)
    (a : Fin A.N) (p q : Fin n) (x : chartBall A a) :
    leviEntryCLM A α a p q u x =
      realifyLeviMatrix (evalM2 u ∘ chartMap A a) x.val p q := by
  have h1 : leviEntryCLM A α a p q u x = leviEntryMap p q ((u.val a).2.2 x) := by
    simp [leviEntryCLM]
  rw [h1, (deriv_and_hess_eq_on_chartBall u a x).2]
  exact leviEntryMap_fderiv_fderiv
    ((contDiffOn_bigBall_evalM2 u a).contDiffAt
      (isOpen_ball.mem_nhds (chartBall_subset_bigBall A a x.property)))
    p q

/-- Embed a smooth real function on `M` into `AtlasHolder2 A α` (for `α ≤ 1`). -/
def ofSmooth2 [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : AtlasHolder2 A α := by
  have hcd (a : Fin A.N) : ContDiffOn ℝ ∞ (φ ∘ chartMap A a) (chartBigBall A a) := by
    have hcd_p := contDiffOn_comp_chartPoint A.b φ (A.p a)
    have hmap : MapsTo (realifyComplex n).symm (chartBigBall A a)
        (chartCenter A.b (A.p a) ⁻¹' (chartAt E (A.p a)).target) :=
      fun x hx ↦ mem_target_of_mem_bigBall A a hx
    exact hcd_p.comp (realifyComplex n).symm.contDiff.contDiffOn hmap
  have hcd3_0 (a : Fin A.N) : ContDiffOn ℝ 3 (φ ∘ chartMap A a) (chartBigBall A a) :=
    (hcd a).of_le (by simp)
  have hcd1 (a : Fin A.N) : ContDiffOn ℝ 1 (φ ∘ chartMap A a) (chartBigBall A a) :=
    (hcd a).of_le (by simp)
  have hcd2_2 (a : Fin A.N) :
      ContDiffOn ℝ 2 (fderiv ℝ (φ ∘ chartMap A a)) (chartBigBall A a) :=
    (hcd3_0 a).fderiv_of_isOpen isOpen_ball (by norm_num)
  have hcd2 (a : Fin A.N) :
      ContDiffOn ℝ 1 (fderiv ℝ (φ ∘ chartMap A a)) (chartBigBall A a) :=
    (hcd2_2 a).of_le (by norm_num)
  have hcd3 (a : Fin A.N) :
      ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (φ ∘ chartMap A a))) (chartBigBall A a) :=
    (hcd2_2 a).fderiv_of_isOpen isOpen_ball (by norm_num)
  have hhol0 (a : Fin A.N) := exists_holderOnWith_of_contDiffOn_one_closedBall hα1
    (by linarith [A.hr a]) isOpen_ball (chartBall_subset_bigBall A a) (hcd1 a)
  have hhol1 (a : Fin A.N) := exists_holderOnWith_of_contDiffOn_one_closedBall hα1
    (by linarith [A.hr a]) isOpen_ball (chartBall_subset_bigBall A a) (hcd2 a)
  have hhol2 (a : Fin A.N) := exists_holderOnWith_of_contDiffOn_one_closedBall hα1
    (by linarith [A.hr a]) isOpen_ball (chartBall_subset_bigBall A a) (hcd3 a)
  refine ⟨fun a ↦
    (holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
        ((hcd1 a).continuousOn.mono (chartBall_subset_bigBall A a)) (hhol0 a).choose_spec,
     holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
        ((hcd2 a).continuousOn.mono (chartBall_subset_bigBall A a)) (hhol1 a).choose_spec,
     holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
        ((hcd3 a).continuousOn.mono (chartBall_subset_bigBall A a)) (hhol2 a).choose_spec),
    ?_, ?_, ?_⟩
  · intro a₁ a₂ x₁ x₂ hov
    simp only [holderSpaceOfHolderOnWith_apply, Function.comp_apply, hov]
  · intro a x y
    rw [segmentIntegralCLM_apply]
    simpa only [holderSpaceOfHolderOnWith_apply] using segment_integral_of_hasFDerivAt
      (fun z hz ↦ (((hcd1 a).contDiffAt
        (isOpen_ball.mem_nhds (chartBall_subset_bigBall A a hz))).differentiableAt
          (by norm_num)).hasFDerivAt)
      ((hcd2 a).continuousOn.mono (chartBall_subset_bigBall A a)) x y
  · intro a x y
    rw [segmentIntegralCLM_apply]
    simpa only [holderSpaceOfHolderOnWith_apply] using segment_integral_of_hasFDerivAt
      (fun z hz ↦ (((hcd2 a).contDiffAt
        (isOpen_ball.mem_nhds (chartBall_subset_bigBall A a hz))).differentiableAt
          (by norm_num)).hasFDerivAt)
      ((hcd3 a).continuousOn.mono (chartBall_subset_bigBall A a)) x y

@[simp]
theorem ofSmooth2_apply_fst [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (a : Fin A.N) (x : chartBall A a) :
    ((ofSmooth2 A hα1 φ).val a).1 x = φ (chartMap A a x.val) := by
  simp only [ofSmooth2, holderSpaceOfHolderOnWith_apply, Function.comp_apply]

@[simp]
theorem evalM2_ofSmooth2 [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (q : M) :
    evalM2 (ofSmooth2 A hα1 φ) q = φ q := by
  obtain ⟨a, y, hy, rfl⟩ := A.hcov q
  have hy' : y ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
  exact (evalM2_chartMap (ofSmooth2 A hα1 φ) a ⟨y, hy'⟩).trans
    (ofSmooth2_apply_fst A hα1 φ a ⟨y, hy'⟩)

theorem ext_evalM2 [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    {A : AyHolAtlas E M n} {α : ℝ≥0}
    {u v : AtlasHolder2 A α} (h : ∀ q : M, evalM2 u q = evalM2 v q) : u = v := by
  have heq_f : ∀ a, evalM2 u ∘ chartMap A a = evalM2 v ∘ chartMap A a := fun a ↦
    funext fun x ↦ h (chartMap A a x)
  apply Subtype.ext
  funext a
  refine Prod.ext (HolderSpace.ext fun x ↦ ?_)
    (Prod.ext (HolderSpace.ext fun x ↦ ?_) (HolderSpace.ext fun x ↦ ?_))
  · rw [← evalM2_chartMap u a x, ← evalM2_chartMap v a x, h]
  · rw [(deriv_and_hess_eq_on_chartBall u a x).1, (deriv_and_hess_eq_on_chartBall v a x).1,
      heq_f a]
  · rw [(deriv_and_hess_eq_on_chartBall u a x).2, (deriv_and_hess_eq_on_chartBall v a x).2,
      heq_f a]

/-! ### Section 3: Atlas-Induced Chart-Extension Hölder Bounds -/

/-- Every `f : AtlasHolder0 A α` pulls back to an `α`-Hölder function on `closedBall 0 R`
(for any `0 < R < 4 * A.r a`) with Hölder constant `C * ‖f‖₊`, where `C` depends only on the
atlas and `(α, a, R)`. -/
theorem exists_holderOnWith_chartMap_evalM0 [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ} (A : AyHolAtlas E M n) (α : ℝ≥0)
    (a : Fin A.N) {R : ℝ} (hR : 0 < R) (hR4 : R < 4 * A.r a) :
    ∃ C : ℝ≥0, ∀ f : AtlasHolder0 A α,
      HolderOnWith (C * ‖f‖₊) α (evalM0 f ∘ chartMap A a)
        (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R) := by
  have hK_sub : closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R ⊆ chartBigBall A a :=
    closedBall_subset_ball hR4
  have hK_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R) :=
    isCompact_closedBall _ _
  have hloc (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ closedBall 0 R) :
      ∃ (δ : ℝ) (a₃ : Fin A.N) (L : ℝ≥0), 0 < δ ∧
        (∀ y ∈ ball x (2 * δ), chartMap A a y ∈ (chartAt E (A.p a₃)).source ∧
          chartTrans A a a₃ y ∈ chartBall A a₃) ∧
        LipschitzOnWith L (chartTrans A a a₃) (ball x (2 * δ)) := by
    obtain ⟨a₃, y₃, hy₃_ball, hy₃_eq⟩ := A.hcov (chartMap A a x)
    have hy₃_open : y₃ ∈ chartOpenBall A a₃ :=
      ball_subset_ball (by linarith [A.hr a₃]) hy₃_ball
    have hq_src : chartMap A a x ∈ (chartAt E (A.p a₃)).source := by
      rw [← hy₃_eq, chartPoint_def]
      exact (chartAt E (A.p a₃)).map_target
        (mem_target_of_mem_chartBall A a₃ (ball_subset_closedBall hy₃_open))
    have htr_cd : ContDiffAt ℝ 1 (chartTrans A a a₃) x :=
      (contDiffAt_chartTrans A a a₃ (hK_sub hx) hq_src).of_le (by simp)
    have htr_val : chartTrans A a a₃ x = y₃ := by
      rw [chartTrans_def, ← hy₃_eq]
      exact chartInv_chartMap A a₃
        (ball_subset_closedBall
          (chartBall_subset_bigBall A a₃ (ball_subset_closedBall hy₃_open)))
    have hcm_cont : ContinuousAt (chartMap A a) x :=
      (continuousOn_chartMap A a).continuousAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds (hK_sub hx)) ball_subset_closedBall)
    have hopen_src : chartMap A a ⁻¹' (chartAt E (A.p a₃)).source ∈ 𝓝 x :=
      hcm_cont.preimage_mem_nhds ((chartAt E (A.p a₃)).open_source.mem_nhds hq_src)
    have hopen_tgt : chartTrans A a a₃ ⁻¹' chartOpenBall A a₃ ∈ 𝓝 x :=
      htr_cd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (htr_val ▸ hy₃_open))
    obtain ⟨U₀, hU₀_mem, hU₀_cd⟩ := htr_cd.contDiffOn le_rfl (by simp)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hopen_src hopen_tgt)
        (Filter.inter_mem hU₀_mem (isOpen_ball.mem_nhds (hK_sub hx))))
    have hcd_ball : ContDiffOn ℝ 1 (chartTrans A a a₃) (ball x ρ) :=
      hU₀_cd.mono fun y hy ↦ (hρ_sub hy).2.1
    obtain ⟨M, hM⟩ := (isCompact_closedBall x (ρ / 2)).exists_bound_of_continuousOn
      ((hcd_ball.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (closedBall_subset_ball (by linarith)))
    let L : ℝ≥0 := (max M 0).toNNReal
    have hlip : LipschitzOnWith L (chartTrans A a a₃) (closedBall x (ρ / 2)) :=
      (convex_closedBall x (ρ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ (hcd_ball.contDiffAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (by linarith) hy))).differentiableAt (by norm_num))
        (fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
          exact (hM y hy).trans (le_max_left _ _))
    refine ⟨ρ / 4, a₃, L, by positivity, fun y hy ↦ ?_,
      hlip.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))⟩
    have hyρ : y ∈ ball x ρ := ball_subset_ball (by linarith) hy
    exact ⟨(hρ_sub hyρ).1.1, ball_subset_closedBall (hρ_sub hyρ).1.2⟩
  choose δ a₃ L hδ_pos hδ_map hδ_lip using
    fun x : closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R ↦ hloc x.val x.property
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover
    (fun x : closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R ↦ ball x.val (δ x))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hmem := hs (Metric.mem_closedBall_self hR.le)
    simp [h] at hmem
  let δmin : ℝ := s.inf' hs_ne fun x ↦ δ x
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hδ_pos x
  let Lmax : ℝ≥0 := s.sup' hs_ne fun x ↦ L x
  let C : ℝ≥0 := Lmax ^ (α : ℝ) + 2 * (δmin ^ (-(α : ℝ))).toNNReal
  refine ⟨C, fun f ↦ holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
  have hC_ge1 : (Lmax : ℝ) ^ (α : ℝ) ≤ (C : ℝ) := by
    dsimp only [C]; push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hC_ge2 : 2 * δmin ^ (-(α : ℝ)) ≤ (C : ℝ) := by
    dsimp only [C]; push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  by_cases hxy : dist x y < δmin
  · have hx_cov := hs hx
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨xc, hxc_mem, hx_ball⟩ := hx_cov
    have hδ_le : δmin ≤ δ xc := Finset.inf'_le (fun z ↦ δ z) hxc_mem
    have hx2 : x ∈ ball xc.val (2 * δ xc) := ball_subset_ball (by linarith [hδ_pos xc]) hx_ball
    have hy2 : y ∈ ball xc.val (2 * δ xc) := by
      rw [Metric.mem_ball] at hx_ball ⊢
      calc dist y xc.val ≤ dist y x + dist x xc.val := dist_triangle _ _ _
        _ = dist x y + dist x xc.val := by rw [dist_comm]
        _ < δmin + δ xc := add_lt_add hxy hx_ball
        _ ≤ 2 * δ xc := by linarith
    have hmap_x := hδ_map xc x hx2
    have hmap_y := hδ_map xc y hy2
    have heq_x : evalM0 f (chartMap A a x) =
        f.val (a₃ xc) ⟨chartTrans A a (a₃ xc) x, hmap_x.2⟩ := by
      rw [← evalM0_chartMap f (a₃ xc) ⟨chartTrans A a (a₃ xc) x, hmap_x.2⟩,
        chartMap_chartInv A (a₃ xc) hmap_x.1]
    have heq_y : evalM0 f (chartMap A a y) =
        f.val (a₃ xc) ⟨chartTrans A a (a₃ xc) y, hmap_y.2⟩ := by
      rw [← evalM0_chartMap f (a₃ xc) ⟨chartTrans A a (a₃ xc) y, hmap_y.2⟩,
        chartMap_chartInv A (a₃ xc) hmap_y.1]
    dsimp only [Function.comp_apply]
    rw [heq_x, heq_y]
    have hf_hol := (f.val (a₃ xc)).holderWith_nnnorm.dist_le
      ⟨chartTrans A a (a₃ xc) x, hmap_x.2⟩ ⟨chartTrans A a (a₃ xc) y, hmap_y.2⟩
    have hnorm_le : ‖f.val (a₃ xc)‖ ≤ ‖f‖ :=
      (norm_le_pi_norm f.val (a₃ xc)).trans (Submodule.norm_coe f).le
    have hlip_xy := (hδ_lip xc).dist_le_mul x hx2 y hy2
    have hL_le : (L xc : ℝ) ≤ Lmax := Finset.le_sup' (f := fun z ↦ L z) hxc_mem
    calc dist (f.val (a₃ xc) ⟨chartTrans A a (a₃ xc) x, hmap_x.2⟩)
            (f.val (a₃ xc) ⟨chartTrans A a (a₃ xc) y, hmap_y.2⟩)
        ≤ ‖f.val (a₃ xc)‖ *
            dist (chartTrans A a (a₃ xc) x) (chartTrans A a (a₃ xc) y) ^ (α : ℝ) := by
            simpa [Subtype.dist_eq] using hf_hol
      _ ≤ ‖f‖ * ((L xc : ℝ) * dist x y) ^ (α : ℝ) := by gcongr
      _ = (L xc : ℝ) ^ (α : ℝ) * ‖f‖ * dist x y ^ (α : ℝ) := by
            rw [Real.mul_rpow (NNReal.coe_nonneg _) dist_nonneg]; ring
      _ ≤ (Lmax : ℝ) ^ (α : ℝ) * ‖f‖ * dist x y ^ (α : ℝ) := by gcongr
      _ ≤ ((C * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast; gcongr
  · have hxy' : δmin ≤ dist x y := not_lt.mp hxy
    dsimp only [Function.comp_apply]
    rw [Real.dist_eq]
    have h1_le : (1 : ℝ) ≤ δmin ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
      calc (1 : ℝ) = δmin ^ (-(α : ℝ)) * δmin ^ (α : ℝ) := by
              rw [← Real.rpow_add hδmin_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ δmin ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr
    calc |evalM0 f (chartMap A a x) - evalM0 f (chartMap A a y)|
        ≤ |evalM0 f (chartMap A a x)| + |evalM0 f (chartMap A a y)| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (abs_evalM0_le f _) (abs_evalM0_le f _)
      _ = 2 * ‖f‖ * 1 := by ring
      _ ≤ 2 * ‖f‖ * (δmin ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = (2 * δmin ^ (-(α : ℝ))) * ‖f‖ * dist x y ^ (α : ℝ) := by ring
      _ ≤ ((C * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast; gcongr

private theorem holderOnWith_clm_apply {X V₁ V₂ : Type*} [MetricSpace X]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {α C : ℝ≥0} {s : Set X} (L : V₁ →L[ℝ] V₂) {f : X → V₁}
    (hf : HolderOnWith C α f s) :
    HolderOnWith (‖L‖₊ * C) α (fun x ↦ L (f x)) s := by
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  have hf_xy := (holderOnWith_iff_dist_le.mp hf) x hx y hy
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hf_xy
  calc ‖L (f x - f y)‖ ≤ ‖L‖ * ‖f x - f y‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ((C : ℝ) * dist x y ^ (α : ℝ)) := by gcongr
    _ = ((‖L‖₊ * C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

private theorem holderOnWith_clm_comp {X V₁ V₂ V₃ : Type*} [MetricSpace X]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    {α C₁ C₂ M₁ M₂ : ℝ≥0} {s : Set X}
    {f : X → (V₂ →L[ℝ] V₃)} {g : X → (V₁ →L[ℝ] V₂)}
    (hf : HolderOnWith C₁ α f s) (hg : HolderOnWith C₂ α g s)
    (hMf : ∀ x ∈ s, ‖f x‖ ≤ M₁) (hMg : ∀ x ∈ s, ‖g x‖ ≤ M₂) :
    HolderOnWith (C₁ * M₂ + M₁ * C₂) α (fun x ↦ (f x).comp (g x)) s := by
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  have heq : (f x).comp (g x) - (f y).comp (g y) =
      (f x - f y).comp (g x) + (f y).comp (g x - g y) := by
    ext v
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [dist_eq_norm, heq]
  have hf_xy := (holderOnWith_iff_dist_le.mp hf) x hx y hy
  have hg_xy := (holderOnWith_iff_dist_le.mp hg) x hx y hy
  rw [dist_eq_norm] at hf_xy hg_xy
  calc ‖(f x - f y).comp (g x) + (f y).comp (g x - g y)‖
      ≤ ‖(f x - f y).comp (g x)‖ + ‖(f y).comp (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ :=
          add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ ≤ ((C₁ : ℝ) * dist x y ^ (α : ℝ)) * M₂ +
          M₁ * ((C₂ : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr
          · exact hMg x hx
          · exact hMf y hy
    _ = ((C₁ * M₂ + M₁ * C₂ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- Every `u : AtlasHolder2 A α` has `iteratedFDeriv ℝ 2 (evalM2 u ∘ chartMap A a)`
`α`-Hölder on every concentric closed ball `closedBall 0 ρ` (`ρ < 4 * A.r a`). -/
theorem exists_holderOnWith_iteratedFDeriv_two_bigBall
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    {A : AyHolAtlas E M n} {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : AtlasHolder2 A α) (a : Fin A.N) {ρ : ℝ} (hρ4 : ρ < 4 * A.r a) :
    ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 (evalM2 u ∘ chartMap A a))
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ρ) := by
  let V₀ := EuclideanSpace ℝ (Fin (2 * n))
  let v : V₀ → ℝ := evalM2 u ∘ chartMap A a
  have hK_sub : closedBall (0 : V₀) ρ ⊆ chartBigBall A a := closedBall_subset_ball hρ4
  have hv_cd2 : ContDiffOn ℝ 2 v (chartBigBall A a) := contDiffOn_bigBall_evalM2 u a
  have hv_cont2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (closedBall (0 : V₀) ρ) :=
    ((hv_cd2.fderiv_of_isOpen isOpen_ball (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_ball le_rfl).mono hK_sub
  suffices h :
      ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (fderiv ℝ v)) (closedBall (0 : V₀) ρ) by
    obtain ⟨C, hC⟩ := h
    exact ⟨C, (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two v).mp hC⟩
  refine exists_holderOnWith_of_locally_holder (isCompact_closedBall (0 : V₀) ρ) hv_cont2
    fun x₀ hx₀ ↦ ?_
  have hx₀_big : x₀ ∈ chartBigBall A a := hK_sub hx₀
  obtain ⟨a₃, y₃, hy₃_ball, hy₃_eq⟩ := A.hcov (chartMap A a x₀)
  have hy₃_open : y₃ ∈ chartOpenBall A a₃ :=
    ball_subset_ball (by linarith [A.hr a₃]) hy₃_ball
  have hq_src : chartMap A a x₀ ∈ (chartAt E (A.p a₃)).source := by
    rw [← hy₃_eq, chartPoint_def]
    exact (chartAt E (A.p a₃)).map_target
      (mem_target_of_mem_chartBall A a₃ (ball_subset_closedBall hy₃_open))
  let g : V₀ → V₀ := chartTrans A a a₃
  let v₃ : V₀ → ℝ := evalM2 u ∘ chartMap A a₃
  have htr_cd3 : ContDiffAt ℝ 3 g x₀ :=
    (contDiffAt_chartTrans A a a₃ hx₀_big hq_src).of_le (by simp)
  have htr_val : g x₀ = y₃ := by
    dsimp only [g]; rw [chartTrans_def, ← hy₃_eq]
    exact chartInv_chartMap A a₃
      (ball_subset_closedBall
        (chartBall_subset_bigBall A a₃ (ball_subset_closedBall hy₃_open)))
  obtain ⟨U₀, hU₀_mem, hU₀_cd⟩ := htr_cd3.contDiffOn le_rfl (by simp)
  have hcm_cont : ContinuousAt (chartMap A a) x₀ :=
    (continuousOn_chartMap A a).continuousAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx₀_big) ball_subset_closedBall)
  have hopen_src : chartMap A a ⁻¹' (chartAt E (A.p a₃)).source ∈ 𝓝 x₀ :=
    hcm_cont.preimage_mem_nhds ((chartAt E (A.p a₃)).open_source.mem_nhds hq_src)
  have hopen_tgt : g ⁻¹' chartOpenBall A a₃ ∈ 𝓝 x₀ :=
    htr_cd3.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (htr_val ▸ hy₃_open))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hopen_src hopen_tgt)
      (Filter.inter_mem hU₀_mem (isOpen_ball.mem_nhds hx₀_big)))
  have hg_cd3 : ContDiffOn ℝ 3 g (ball x₀ δ) := hU₀_cd.mono fun y hy ↦ (hδ_sub hy).2.1
  have hg_tgt : MapsTo g (ball x₀ δ) (chartOpenBall A a₃) := fun y hy ↦ (hδ_sub hy).1.2
  have hv_eq : EqOn v (v₃ ∘ g) (ball x₀ δ) := fun y hy ↦ by
    simp only [v, v₃, g, Function.comp_apply]
    rw [chartMap_chartInv A a₃ (hδ_sub hy).1.1]
  have hv₃_cd2 : ContDiffOn ℝ 2 v₃ (chartOpenBall A a₃) :=
    (contDiffOn_openBall_evalM2 u a₃).1
  have hv₃_fd_cd1 : ContDiffOn ℝ 1 (fderiv ℝ v₃) (chartOpenBall A a₃) :=
    hv₃_cd2.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hg_fd_cd2 : ContDiffOn ℝ 2 (fderiv ℝ g) (ball x₀ δ) :=
    hg_cd3.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hg_fd_cd1 : ContDiffOn ℝ 1 (fderiv ℝ g) (ball x₀ δ) := hg_fd_cd2.of_le (by norm_num)
  have hg_fd2_cd1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ g)) (ball x₀ δ) :=
    hg_fd_cd2.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hfd1_eq :
      ∀ y ∈ ball x₀ δ, fderiv ℝ v y = (fderiv ℝ v₃ (g y)).comp (fderiv ℝ g y) := by
    intro y hy
    have h1 : HasFDerivAt v₃ (fderiv ℝ v₃ (g y)) (g y) :=
      ((hv₃_cd2.contDiffAt (isOpen_ball.mem_nhds (hg_tgt hy))).differentiableAt
        (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ g y) y :=
      ((hg_cd3.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have h3 : HasFDerivAt v ((fderiv ℝ v₃ (g y)).comp (fderiv ℝ g y)) y :=
      (h1.comp y h2).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hv_eq)
    exact h3.fderiv
  have hfd2_eq : ∀ y ∈ ball x₀ δ, fderiv ℝ (fderiv ℝ v) y =
      ((compL ℝ V₀ V₀ ℝ (fderiv ℝ v₃ (g y))).comp (fderiv ℝ (fderiv ℝ g) y)) +
      (((compL ℝ V₀ V₀ ℝ).flip (fderiv ℝ g y)).comp
        ((fderiv ℝ (fderiv ℝ v₃) (g y)).comp (fderiv ℝ g y))) := by
    intro y hy
    have hc : HasFDerivAt (fun z ↦ fderiv ℝ v₃ (g z))
        ((fderiv ℝ (fderiv ℝ v₃) (g y)).comp (fderiv ℝ g y)) y :=
      (((hv₃_fd_cd1.contDiffAt (isOpen_ball.mem_nhds (hg_tgt hy))).differentiableAt
          (by norm_num)).hasFDerivAt).comp y
        (((hg_cd3.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
          (by norm_num)).hasFDerivAt)
    have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
      ((hg_fd_cd1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hev : fderiv ℝ v =ᶠ[𝓝 y] fun z ↦ (fderiv ℝ v₃ (g z)).comp (fderiv ℝ g z) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hfd1_eq
    exact ((hc.clm_comp hd).congr_of_eventuallyEq hev).fderiv
  let K₀ : Set V₀ := closedBall x₀ (δ / 2)
  have hK₀_sub : K₀ ⊆ ball x₀ δ := closedBall_subset_ball (by linarith)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall _ _
  have hc_cd1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ v₃ (g z)) (ball x₀ δ) :=
    hv₃_fd_cd1.comp (hg_cd3.of_le (by norm_num)) hg_tgt
  obtain ⟨Cc, hCc⟩ := exists_holderOnWith_of_contDiffOn_one_closedBall hα1
    (half_pos hδ) isOpen_ball hK₀_sub hc_cd1
  obtain ⟨Mc', hMc'⟩ :=
    hK₀_comp.exists_bound_of_continuousOn (hc_cd1.continuousOn.mono hK₀_sub)
  let Mc : ℝ≥0 := (max Mc' 0).toNNReal
  have hMc : ∀ y ∈ K₀, ‖fderiv ℝ v₃ (g y)‖ ≤ Mc := fun y hy ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hMc' y hy).trans (le_max_left _ _)
  obtain ⟨Cd, hCd⟩ := exists_holderOnWith_of_contDiffOn_one_closedBall hα1
    (half_pos hδ) isOpen_ball hK₀_sub hg_fd_cd1
  obtain ⟨Md', hMd'⟩ :=
    hK₀_comp.exists_bound_of_continuousOn (hg_fd_cd1.continuousOn.mono hK₀_sub)
  let Md : ℝ≥0 := (max Md' 0).toNNReal
  have hMd : ∀ y ∈ K₀, ‖fderiv ℝ g y‖ ≤ Md := fun y hy ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hMd' y hy).trans (le_max_left _ _)
  obtain ⟨CDd, hCDd⟩ := exists_holderOnWith_of_contDiffOn_one_closedBall hα1
    (half_pos hδ) isOpen_ball hK₀_sub hg_fd2_cd1
  obtain ⟨MDd', hMDd'⟩ :=
    hK₀_comp.exists_bound_of_continuousOn (hg_fd2_cd1.continuousOn.mono hK₀_sub)
  let MDd : ℝ≥0 := (max MDd' 0).toNNReal
  have hMDd : ∀ y ∈ K₀, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ MDd := fun y hy ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hMDd' y hy).trans (le_max_left _ _)
  have hg_lip : LipschitzOnWith Md g K₀ :=
    (convex_closedBall x₀ (δ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ ((hg_cd3.contDiffAt (isOpen_ball.mem_nhds (hK₀_sub hy))).differentiableAt
        (by norm_num)))
      (fun y hy ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hMd y hy)
  let Mh : ℝ≥0 := ‖(u.val a₃).2.2‖₊
  have hH₃_hol : HolderOnWith (Mh * Md ^ (α : ℝ)) α
      (fun z ↦ fderiv ℝ (fderiv ℝ v₃) (g z)) K₀ := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have hgx : g x ∈ chartOpenBall A a₃ := hg_tgt (hK₀_sub hx)
    have hgy : g y ∈ chartOpenBall A a₃ := hg_tgt (hK₀_sub hy)
    rw [(contDiffOn_openBall_evalM2 u a₃).2.2 ⟨g x, ball_subset_closedBall hgx⟩ hgx,
      (contDiffOn_openBall_evalM2 u a₃).2.2 ⟨g y, ball_subset_closedBall hgy⟩ hgy]
    have hdist_u := (u.val a₃).2.2.holderWith_nnnorm.dist_le
      ⟨g x, ball_subset_closedBall hgx⟩ ⟨g y, ball_subset_closedBall hgy⟩
    have hlip_xy := hg_lip.dist_le_mul x hx y hy
    calc dist ((u.val a₃).2.2 ⟨g x, ball_subset_closedBall hgx⟩)
            ((u.val a₃).2.2 ⟨g y, ball_subset_closedBall hgy⟩)
        ≤ (Mh : ℝ) * dist (g x) (g y) ^ (α : ℝ) := by
            simpa [Mh, Subtype.dist_eq] using hdist_u
      _ ≤ (Mh : ℝ) * ((Md : ℝ) * dist x y) ^ (α : ℝ) := by gcongr
      _ = ((Mh * Md ^ (α : ℝ) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            rw [Real.mul_rpow (NNReal.coe_nonneg _) dist_nonneg]; push_cast; ring
  have hH₃_bd : ∀ y ∈ K₀, ‖fderiv ℝ (fderiv ℝ v₃) (g y)‖ ≤ Mh := fun y hy ↦ by
    have hgy : g y ∈ chartOpenBall A a₃ := hg_tgt (hK₀_sub hy)
    rw [(contDiffOn_openBall_evalM2 u a₃).2.2 ⟨g y, ball_subset_closedBall hgy⟩ hgy]
    exact (u.val a₃).2.2.norm_apply_le _
  let L₁ := compL ℝ V₀ V₀ ℝ
  let L₂ := (compL ℝ V₀ V₀ ℝ).flip
  have hTerm1 := holderOnWith_clm_comp
    (M₁ := ‖L₁‖₊ * Mc) (M₂ := MDd)
    (holderOnWith_clm_apply L₁ hCc) hCDd
    (fun y hy ↦ (L₁.le_opNorm _).trans (by
      push_cast; exact mul_le_mul_of_nonneg_left (hMc y hy) (norm_nonneg _)))
    hMDd
  have hH₃d := holderOnWith_clm_comp (M₁ := Mh) (M₂ := Md) hH₃_hol hCd hH₃_bd hMd
  have hTerm2 := holderOnWith_clm_comp
    (M₁ := ‖L₂‖₊ * Md) (M₂ := Mh * Md)
    (holderOnWith_clm_apply L₂ hCd) hH₃d
    (fun y hy ↦ (L₂.le_opNorm _).trans (by
      push_cast; exact mul_le_mul_of_nonneg_left (hMd y hy) (norm_nonneg _)))
    (fun y hy ↦ (opNorm_comp_le _ _).trans (by
      push_cast; exact mul_le_mul (hH₃_bd y hy) (hMd y hy) (norm_nonneg _) (NNReal.coe_nonneg _)))
  obtain ⟨Csum, hSum⟩ :
      ∃ Csum : ℝ≥0, HolderOnWith Csum α
        (fun x ↦ L₁ (fderiv ℝ v₃ (g x)) ∘SL fderiv ℝ (fderiv ℝ g) x +
          L₂ (fderiv ℝ g x) ∘SL
            (fderiv ℝ (fderiv ℝ v₃) (g x) ∘SL fderiv ℝ g x)) K₀ :=
    ⟨_, hTerm1.add hTerm2⟩
  refine ⟨δ / 2, half_pos hδ, Csum, ?_⟩
  have hSum_eq : HolderOnWith Csum α (fderiv ℝ (fderiv ℝ v)) K₀ := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    rw [hfd2_eq x (hK₀_sub hx), hfd2_eq y (hK₀_sub hy)]
    exact (holderOnWith_iff_dist_le.mp hSum) x hx y hy
  exact hSum_eq.mono (Set.inter_subset_right.trans ball_subset_closedBall)

end AtlasSpaces

end TauCeti.MongeAmpere
