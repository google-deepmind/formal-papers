/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Locally Lipschitz Curves and Chruściel Causality Theory on Lorentzian Manifolds

Intrinsic locally Lipschitz curves on smooth manifolds, Rademacher's theorem in charts,
Chruściel's locally Lipschitz future/past/piecewise causal curves, conformal invariance, Lipschitz
global hyperbolicity, inextendible Lipschitz curves, and Lipschitz Cauchy surfaces.

## Main declarations

* `TauCeti.Manifold.IsLocalLipschitzCurveOn` (gluing `union_Icc`, `WithMetric` equivalence,
  Rademacher `ae_mdifferentiableAt_Icc`, FTC along smooth observables).
* `TauCeti.Manifold.IsLipFutureCausalCurveOn`, `TauCeti.Manifold.IsLipPastCausalCurveOn`,
  `TauCeti.Manifold.IsLipPiecewiseCausalCurveOn`, and conformal invariance lemmas.
* `TauCeti.Manifold.LipCausalLe`, `TauCeti.Manifold.lipCausalSegment`,
  `TauCeti.Manifold.IsLipCausalSpacetime`, `TauCeti.Manifold.IsLipGloballyHyperbolic`,
  `TauCeti.Manifold.IsInextendibleLipFutureCausalCurve`, `TauCeti.Manifold.IsLipCauchySurface`.

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Locally Lipschitz Curves on Smooth Manifolds and Rademacher's Theorem -/

section LocalLipschitzCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A curve `γ : ℝ → X` is **locally Lipschitz on `s ⊆ ℝ`** if it is continuous on `s` and, near
every `t₀ ∈ s` within `s`, it stays inside the domain of the extended chart at `γ t₀` and its
chart representation `(extChartAt I (γ t₀)) ∘ γ` is Lipschitz there. -/
def IsLocalLipschitzCurveOn (γ : ℝ → X) (s : Set ℝ) : Prop :=
  ContinuousOn γ s ∧ ∀ t₀ ∈ s, ∃ (u : Set ℝ) (C : ℝ≥0), u ∈ 𝓝[s] t₀ ∧
    MapsTo γ u (extChartAt I (γ t₀)).source ∧ LipschitzOnWith C ((extChartAt I (γ t₀)) ∘ γ) u

theorem isLocalLipschitzCurveOn_def (γ : ℝ → X) (s : Set ℝ) :
    IsLocalLipschitzCurveOn I γ s ↔ ContinuousOn γ s ∧ ∀ t₀ ∈ s, ∃ (u : Set ℝ) (C : ℝ≥0),
      u ∈ 𝓝[s] t₀ ∧ MapsTo γ u (extChartAt I (γ t₀)).source ∧
      LipschitzOnWith C ((extChartAt I (γ t₀)) ∘ γ) u := Iff.rfl

@[simp, grind =]
theorem isLocalLipschitzCurveOn_iff (γ : ℝ → X) (s : Set ℝ) :
    IsLocalLipschitzCurveOn I γ s ↔ ContinuousOn γ s ∧ ∀ t₀ ∈ s, ∃ (u : Set ℝ) (C : ℝ≥0),
      u ∈ 𝓝[s] t₀ ∧ MapsTo γ u (extChartAt I (γ t₀)).source ∧
      LipschitzOnWith C ((extChartAt I (γ t₀)) ∘ γ) u := Iff.rfl

variable {I}

theorem IsLocalLipschitzCurveOn.continuousOn {γ : ℝ → X} {s : Set ℝ}
    (h : IsLocalLipschitzCurveOn I γ s) : ContinuousOn γ s := h.1

theorem IsLocalLipschitzCurveOn.mono {γ : ℝ → X} {s t : Set ℝ}
    (h : IsLocalLipschitzCurveOn I γ s) (hts : t ⊆ s) : IsLocalLipschitzCurveOn I γ t :=
  ⟨h.1.mono hts, fun t₀ ht₀ ↦ let ⟨u, C, hu, hm, hl⟩ := h.2 t₀ (hts ht₀)
    ⟨u, C, nhdsWithin_mono t₀ hts hu, hm, hl⟩⟩

theorem IsLocalLipschitzCurveOn.congr {γ δ : ℝ → X} {s : Set ℝ}
    (h : IsLocalLipschitzCurveOn I γ s) (he : EqOn δ γ s) : IsLocalLipschitzCurveOn I δ s :=
  ⟨h.1.congr he, fun t₀ ht₀ ↦ let ⟨u, C, hu, hmaps, hlip⟩ := h.2 t₀ ht₀
    ⟨u ∩ s, C, inter_mem hu self_mem_nhdsWithin,
      fun t ht ↦ by rw [he ht.2, he ht₀]; exact hmaps ht.1, fun x hx y hy ↦ by
        simp only [Function.comp_apply, he ht₀, he hx.2, he hy.2]; exact hlip hx.1 hy.1⟩⟩

theorem IsLocalLipschitzCurveOn.comp_affine {γ : ℝ → X} {s s' : Set ℝ}
    (h : IsLocalLipschitzCurveOn I γ s) (a b : ℝ) (hmaps : MapsTo (fun t : ℝ ↦ a * t + b) s' s) :
    IsLocalLipschitzCurveOn I (fun t ↦ γ (a * t + b)) s' := by
  let φ : ℝ → ℝ := fun t ↦ a * t + b
  have hφ : LipschitzWith ‖a‖₊ φ := fun x y ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, show φ x - φ y = a * (x - y) by ring,
      abs_mul, ← Real.norm_eq_abs a, ENNReal.ofReal_mul (norm_nonneg a), ofReal_norm]; rfl
  refine ⟨h.1.comp (by fun_prop) hmaps, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨u, C, hu, hu_maps, hlip⟩ := h.2 (φ t₀) (hmaps ht₀)
  exact ⟨φ ⁻¹' u ∩ s', C * ‖a‖₊, inter_mem ((by fun_prop : Continuous φ).continuousAt
      |>.continuousWithinAt.tendsto_nhdsWithin hmaps hu) self_mem_nhdsWithin,
    fun _ ht ↦ hu_maps ht.1, fun x hx y hy ↦ (hlip hx.1 hy.1).trans <|
      (mul_le_mul_of_nonneg_left (hφ x y) zero_le).trans_eq <| by rw [ENNReal.coe_mul, mul_assoc]⟩

theorem IsLocalLipschitzCurveOn.comp_add_const {γ : ℝ → X} {s : Set ℝ}
    (h : IsLocalLipschitzCurveOn I γ s) (c : ℝ) :
    IsLocalLipschitzCurveOn I (fun t ↦ γ (t + c)) ((fun t : ℝ ↦ t + c) ⁻¹' s) := by
  simpa only [one_mul] using h.comp_affine (s' := (fun t : ℝ ↦ t + c) ⁻¹' s) 1 c fun _ ht ↦ by
    change 1 * _ + c ∈ s; rwa [one_mul]

theorem IsLocalLipschitzCurveOn.comp_sub_const {γ : ℝ → X} {s : Set ℝ}
    (h : IsLocalLipschitzCurveOn I γ s) (c : ℝ) :
    IsLocalLipschitzCurveOn I (fun t ↦ γ (t - c)) ((fun t : ℝ ↦ t - c) ⁻¹' s) := by
  simpa only [one_mul, ← sub_eq_add_neg] using h.comp_affine (s' := (fun t : ℝ ↦ t - c) ⁻¹' s) 1
    (-c) fun _ ht ↦ by change 1 * _ + -c ∈ s; rwa [one_mul, ← sub_eq_add_neg]

theorem IsLocalLipschitzCurveOn.comp_neg {γ : ℝ → X} {s : Set ℝ}
    (h : IsLocalLipschitzCurveOn I γ s) :
    IsLocalLipschitzCurveOn I (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) := by
  simpa only [neg_one_mul, add_zero] using h.comp_affine (s' := Neg.neg ⁻¹' s) (-1) 0 fun _ ht ↦ by
    change -1 * _ + 0 ∈ s; rwa [neg_one_mul, add_zero]

/-- Gluing two locally Lipschitz curves on adjacent intervals `[a, b]` and `[b, c]` yields a
locally Lipschitz curve on `[a, c]`. -/
theorem IsLocalLipschitzCurveOn.union_Icc {γ : ℝ → X} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h₁ : IsLocalLipschitzCurveOn I γ (Icc a b))
    (h₂ : IsLocalLipschitzCurveOn I γ (Icc b c)) : IsLocalLipschitzCurveOn I γ (Icc a c) := by
  refine ⟨Icc_union_Icc_eq_Icc hab hbc ▸
    h₁.1.union_of_isClosed h₂.1 isClosed_Icc isClosed_Icc, fun t₀ ht₀ ↦ ?_⟩
  rcases lt_trichotomy t₀ b with hlt | rfl | hgt
  · obtain ⟨u, C, hu, hm, hl⟩ := h₁.2 t₀ ⟨ht₀.1, hlt.le⟩
    obtain ⟨V, hVo, ht₀V, hVu⟩ := mem_nhdsWithin.mp hu
    exact ⟨u, C, mem_nhdsWithin.mpr ⟨V ∩ Iio b, hVo.inter isOpen_Iio, ⟨ht₀V, hlt⟩,
      fun _ hz ↦ hVu ⟨hz.1.1, ⟨hz.2.1, hz.1.2.le⟩⟩⟩, hm, hl⟩
  · obtain ⟨u₁, C₁, hu₁, hm₁, hl₁⟩ := h₁.2 t₀ (right_mem_Icc.mpr hab)
    obtain ⟨u₂, C₂, hu₂, hm₂, hl₂⟩ := h₂.2 t₀ (left_mem_Icc.mpr hbc)
    obtain ⟨δ₁, hδ₁, hs₁⟩ := Metric.mem_nhdsWithin_iff.mp hu₁
    obtain ⟨δ₂, hδ₂, hs₂⟩ := Metric.mem_nhdsWithin_iff.mp hu₂
    have hm1 {z} (hz : z ∈ Metric.ball t₀ (min δ₁ δ₂) ∩ Icc a c) (hle : z ≤ t₀) : z ∈ u₁ :=
      hs₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, ⟨hz.2.1, hle⟩⟩
    have hm2 {z} (hz : z ∈ Metric.ball t₀ (min δ₁ δ₂) ∩ Icc a c) (hle : t₀ ≤ z) : z ∈ u₂ :=
      hs₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, ⟨hle, hz.2.2⟩⟩
    refine ⟨Metric.ball t₀ (min δ₁ δ₂) ∩ Icc a c, max C₁ C₂,
      Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Subset.rfl⟩,
      fun t ht ↦ (le_or_gt t t₀).elim (fun h ↦ hm₁ (hm1 ht h)) (fun h ↦ hm₂ (hm2 ht h.le)),
      fun x hx y hy ↦ ?_⟩
    have ht₀₁ := hs₁ ⟨Metric.mem_ball_self hδ₁, right_mem_Icc.mpr hab⟩
    have ht₀₂ := hs₂ ⟨Metric.mem_ball_self hδ₂, left_mem_Icc.mpr hbc⟩
    set φ := extChartAt I (γ t₀) ∘ γ
    have hL : (C₁ : ℝ≥0∞) ≤ (max C₁ C₂ : ℝ≥0) := ENNReal.coe_le_coe.mpr (le_max_left _ _)
    have hR : (C₂ : ℝ≥0∞) ≤ (max C₁ C₂ : ℝ≥0) := ENNReal.coe_le_coe.mpr (le_max_right _ _)
    have hjoin {p q : ℝ} (hp : p ≤ t₀) (hq : t₀ ≤ q) (hpx : p ∈ u₁) (hqy : q ∈ u₂) :
        edist (φ p) (φ q) ≤ (max C₁ C₂ : ℝ≥0) * edist p q := by
      have hbet : edist p t₀ + edist t₀ q = edist p q := by
        simp only [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp),
          abs_of_nonpos (sub_nonpos.mpr hq), abs_of_nonpos (sub_nonpos.mpr (hp.trans hq)),
          ← ENNReal.ofReal_add (neg_nonneg.mpr (sub_nonpos.mpr hp))
            (neg_nonneg.mpr (sub_nonpos.mpr hq))]; congr 1; ring
      exact (edist_triangle _ (φ t₀) _).trans <| (add_le_add
        ((hl₁ hpx ht₀₁).trans (mul_le_mul_of_nonneg_right hL zero_le))
        ((hl₂ ht₀₂ hqy).trans (mul_le_mul_of_nonneg_right hR zero_le))).trans
        (by rw [← mul_add, hbet])
    rcases le_or_gt x t₀ with hxle | hxgt <;> rcases le_or_gt y t₀ with hyle | hygt
    · exact (hl₁ (hm1 hx hxle) (hm1 hy hyle)).trans (mul_le_mul_of_nonneg_right hL zero_le)
    · exact hjoin hxle hygt.le (hm1 hx hxle) (hm2 hy hygt.le)
    · rw [edist_comm (φ x) (φ y), edist_comm x y]
      exact hjoin hyle hxgt.le (hm1 hy hyle) (hm2 hx hxgt.le)
    · exact (hl₂ (hm2 hx hxgt.le) (hm2 hy hygt.le)).trans (mul_le_mul_of_nonneg_right hR zero_le)
  · obtain ⟨u, C, hu, hm, hl⟩ := h₂.2 t₀ ⟨hgt.le, ht₀.2⟩
    obtain ⟨V, hVo, ht₀V, hVu⟩ := mem_nhdsWithin.mp hu
    exact ⟨u, C, mem_nhdsWithin.mpr ⟨V ∩ Ioi b, hVo.inter isOpen_Ioi, ⟨ht₀V, hgt⟩,
      fun _ hz ↦ hVu ⟨hz.1.1, ⟨hz.1.2.le, hz.2.2⟩⟩⟩, hm, hl⟩

/-- Every `C¹` curve on a convex set `s ⊆ ℝ` is locally Lipschitz on `s`. -/
theorem _root_.ContMDiffOn.isLocalLipschitzCurveOn {γ : ℝ → X} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) : IsLocalLipschitzCurveOn I γ s := by
  refine ⟨hγ.continuousOn, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨K, u, hu, hlip⟩ :=
    ((contMDiffWithinAt_iff_target.mp (hγ t₀ ht₀)).2).contDiffWithinAt.exists_lipschitzOnWith hs
  exact ⟨u ∩ γ ⁻¹' (extChartAt I (γ t₀)).source, K, inter_mem hu
    ((hγ t₀ ht₀).continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (γ t₀))),
    fun _ ht ↦ ht.2, hlip.mono inter_subset_left⟩

/-- Every piecewise `C¹` curve on `[a, b]` is locally Lipschitz on `[a, b]`. -/
theorem IsPiecewiseContMDiffOn.isLocalLipschitzCurveOn {γ : ℝ → X} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) : IsLocalLipschitzCurveOn I γ (Icc a b) :=
  hγ.induction_on (fun _ _ _ h ↦ h.isLocalLipschitzCurveOn (convex_Icc _ _))
    fun _ _ _ huv hvw h₁ h₂ ↦ h₁.union_Icc huv.le hvw.le h₂

end LocalLipschitzCurve

section MetricComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

local instance instT2SpaceWithMetricLipCausal
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    [T2Space X] : T2Space (WithMetric g_R) :=
  (WithMetric.homeomorph g_R).symm.t2Space

local instance instPreconnectedSpaceWithMetricLipCausal
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    [PreconnectedSpace X] : PreconnectedSpace (WithMetric g_R) :=
  PreconnectedSpace.mk <| by
    rw [← (WithMetric.homeomorph g_R).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g_R).symm.continuous.continuousOn

local instance instT3SpaceWithMetricLipCausal
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    [T2Space X] : T3Space (WithMetric g_R) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g_R) :=
    (WithMetric.homeomorph g_R).locallyCompactSpace_iff.mpr this
  infer_instance

/-- Every curve `γ` that is Lipschitz on `[a, b]` into `WithMetric g_R` (equipped with the
Riemannian metric distance) is locally Lipschitz on `[a, b]`. -/
theorem IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric [T2Space X] [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} {K : ℝ≥0} (h :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
      LipschitzOnWith K (WithMetric.toWithMetric g_R ∘ γ) (Icc a b)) :
    IsLocalLipschitzCurveOn I γ (Icc a b) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine ⟨(WithMetric.continuous_ofWithMetric.comp_continuousOn h.continuousOn).congr
    fun _ _ ↦ rfl, fun t₀ ht₀ ↦ ?_⟩
  set x₀ : WithMetric g_R := WithMetric.toWithMetric g_R (γ t₀)
  obtain ⟨c, hc, hcu⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I <|
    inter_mem (chart_source_mem_nhds H x₀) (eventually_norm_symmL_trivializationAt_self_comp_lt E
      (fun x : WithMetric g_R ↦ TangentSpace I x) x₀ one_lt_two)
  set c' : ℝ≥0∞ := min c 1
  have hc'4_top : c' / 4 ≠ ⊤ :=
    ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) (by norm_num)
  have hr_pos : 0 < (c' / 4).toReal :=
    ENNReal.toReal_pos (ENNReal.div_pos (lt_min hc zero_lt_one).ne' (by norm_num)).ne' hc'4_top
  have hball_sub : Metric.ball x₀ (c' / 4).toReal ⊆ Metric.eball x₀ (c' / 4) := fun y hy ↦ by
    rw [Metric.mem_eball, edist_dist]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (Metric.mem_ball.mp hy)).trans_eq
      (ENNReal.ofReal_toReal hc'4_top)
  set ℓ : TangentSpace I x₀ →L[ℝ] E :=
    (LinearMap.id : TangentSpace I x₀ →ₗ[ℝ] E).toContinuousLinearMap
  have h44 : c' / 4 + c' / 4 = c' / 2 := by
    rw [← ENNReal.add_halves (c' / 2), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]; norm_num
  have h42_le : c' / 4 + c' / 2 ≤ c' :=
    (add_le_add (ENNReal.div_le_div_left (by norm_num) _) le_rfl).trans_eq (ENNReal.add_halves c')
  have hchart_lip : ∀ y ∈ Metric.eball x₀ (c' / 4), ∀ z ∈ Metric.eball x₀ (c' / 4),
      edist (extChartAt I (γ t₀) y.ofWithMetric) (extChartAt I (γ t₀) z.ofWithMetric) ≤
        2 * ‖ℓ‖₊ * edist y z := fun y hy z hz ↦ by
    rw [Metric.mem_eball, IsRiemannianManifold.out (I := I), Manifold.riemannianEDist_comm] at hy hz
    have hyz_lt : Manifold.riemannianEDist I y z < c' / 2 := Manifold.riemannianEDist_triangle
      |>.trans_lt ((ENNReal.add_lt_add (by rwa [Manifold.riemannianEDist_comm]) hz).trans_eq h44)
    have hδ : ∀ δ : ℝ≥0∞, Manifold.riemannianEDist I y z < δ → δ ≤ c' / 2 →
        edist (extChartAt I (γ t₀) y.ofWithMetric) (extChartAt I (γ t₀) z.ofWithMetric) ≤
          2 * ‖ℓ‖₊ * δ := fun δ hyδ hδc ↦ by
      obtain ⟨α, hα0, hα1, hα, hlen, -, -⟩ :=
        Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hyδ zero_lt_one
      have key := ℓ.enorm_apply_extChartAt_sub_le_mul_pathELength zero_le_one hα.contMDiffOn
        fun s hs ↦
          let hlt_c : Manifold.riemannianEDist I x₀ (α s) < c := (le_trans
            (Manifold.riemannianEDist_triangle (y := y)) (add_le_add le_rfl
              ((Manifold.riemannianEDist_le_pathELength hα.contMDiffOn hα0 rfl hs.1).trans
                (Manifold.pathELength_mono le_rfl hs.2)))).trans_lt
            ((ENNReal.add_lt_add hy (hlen.trans_le hδc)).trans_le (h42_le.trans (min_le_left _ _)))
          ⟨(hcu hlt_c).1, (hcu hlt_c).2.le⟩
      rw [hα0, hα1, WithMetric.extChartAt_apply x₀ y, WithMetric.extChartAt_apply x₀ z] at key
      change ‖extChartAt I (γ t₀) z.ofWithMetric - extChartAt I (γ t₀) y.ofWithMetric‖ₑ ≤ _ at key
      rw [← eDist_eq_eNorm_sub, edist_comm] at key
      exact key.trans <| (mul_le_mul_of_nonneg_left hlen.le zero_le).trans_eq
        (by simp only [ENNReal.ofReal_ofNat, ← eNorm_eq_nnNorm])
    rw [IsRiemannianManifold.out (I := I) y z]; have := nhdsGT_neBot_of_exists_gt ⟨c' / 2, hyz_lt⟩
    exact ge_of_tendsto ((ENNReal.Tendsto.const_mul tendsto_id (Or.inr
        (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top))).mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hyz_lt) fun δ hδm ↦ hδ δ hδm.1 hδm.2.le)
  refine ⟨Icc a b ∩ (WithMetric.toWithMetric g_R ∘ γ) ⁻¹' Metric.ball x₀ (c' / 4).toReal,
    2 * ‖ℓ‖₊ * K, inter_mem self_mem_nhdsWithin
      ((h.continuousOn t₀ ht₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds x₀ hr_pos)),
    fun t ht ↦ ?_, fun s hs t ht ↦ (hchart_lip _ (hball_sub hs.2) _ (hball_sub ht.2)).trans <|
      (mul_le_mul_of_nonneg_left (h hs.1 ht.1) zero_le).trans_eq
        (by rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]; ring)⟩
  have hyd : Manifold.riemannianEDist I x₀ (WithMetric.toWithMetric g_R (γ t)) < c := by
    rw [← IsRiemannianManifold.out (I := I), edist_comm]; exact (hball_sub ht.2).trans_le
      (((ENNReal.div_le_div_left (by norm_num) c').trans_eq (div_one c')).trans (min_le_left _ _))
  rw [extChartAt_source, ← WithMetric.mem_chartAt_source_iff x₀]; exact (hcu hyd).1

/-- Converse on compact intervals: every locally Lipschitz curve on `[a, b]` is globally Lipschitz
on `[a, b]` into `WithMetric g_R`. -/
theorem IsLocalLipschitzCurveOn.lipschitzOnWith_withMetric
    [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    ∃ K : ℝ≥0, LipschitzOnWith K (WithMetric.toWithMetric g_R ∘ γ) (Icc a b) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t₀ ht₀ ↦ ?_
  obtain ⟨u, C₀, hu, hmaps, hlip₀⟩ := hγ.2 t₀ ht₀
  set x₀ : WithMetric g_R := WithMetric.toWithMetric g_R (γ t₀)
  obtain ⟨r, hr, C₁, hlip₁⟩ := TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
    (((contMDiffWithinAt_extChartAt_symm_target_self (I := I) x₀).contMDiffAt
      (extChartAt_target_mem_nhds (I := I) x₀)).of_le le_top)
  have hpre : (extChartAt I (γ t₀) ∘ γ) ⁻¹' Metric.ball (extChartAt I x₀ x₀) r ∈ 𝓝[u] t₀ := by
    rw [WithMetric.extChartAt_apply x₀ x₀]
    exact (hlip₀.continuousOn t₀ (mem_of_mem_nhdsWithin ht₀ hu)).preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds _ hr)
  refine ⟨C₁ * C₀, _, nhdsWithin_le_of_mem hu (inter_mem self_mem_nhdsWithin hpre),
    fun s hs t ht ↦ ?_⟩
  have hinv {q} (hq : q ∈ u) : (extChartAt I x₀).symm (extChartAt I (γ t₀) (γ q)) =
      WithMetric.toWithMetric g_R (γ q) := by
    rw [WithMetric.extChartAt_symm_apply]; congr 1; exact (extChartAt I (γ t₀)).left_inv (hmaps hq)
  rw [Function.comp_apply, Function.comp_apply, ← hinv hs.1, ← hinv ht.1]
  exact (hlip₁ hs.2 ht.2).trans <| (mul_le_mul_of_nonneg_left (hlip₀ hs.1 ht.1) zero_le).trans_eq
    (by rw [ENNReal.coe_mul, mul_assoc])

end MetricComparison

section Rademacher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Manifold Rademacher theorem.** Any locally Lipschitz curve on `[a, b]` into a smooth
boundaryless manifold modelled on a finite-dimensional space is differentiable almost everywhere on
`[a, b]`. -/
theorem IsLocalLipschitzCurveOn.ae_mdifferentiableAt_Icc
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  rcases le_or_gt b a with hba | _
  · rw [Measure.restrict_eq_zero.mpr (by simp [Real.volume_Icc, hba])]; simp
  have hopen : ∀ t₀ ∈ Icc a b, ∃ r > 0, ∃ C : ℝ≥0,
      Icc a b ∩ Metric.ball t₀ r ⊆ (γ ⁻¹' (extChartAt I (γ t₀)).source) ∧
      LipschitzOnWith C ((extChartAt I (γ t₀)) ∘ γ) (Icc a b ∩ Metric.ball t₀ r) := fun t₀ ht₀ ↦
    let ⟨u, C, hu, hm, hl⟩ := hγ.2 t₀ ht₀; let ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp hu
    ⟨r, hr, C, fun t ht ↦ hm (hs (inter_comm _ _ ▸ ht)), hl.mono (inter_comm _ _ ▸ hs)⟩
  choose r hr C hsub hlip using hopen
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun t₀ ht₀ ↦ Icc a b ∩ Metric.ball t₀ (r t₀ ht₀))
    (fun t₀ ht₀ ↦ inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ (hr t₀ ht₀)))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine ae_restrict_of_ae_restrict_of_subset (s := Ioo a b)
    (t := ⋃ p ∈ F, Ioo a b ∩ Metric.ball p.val (r p.val p.property))
    (fun t ht ↦ let ⟨p, hpF, htp⟩ := mem_iUnion₂.mp (hF (Ioo_subset_Icc_self ht))
      mem_iUnion₂.mpr ⟨p, hpF, ht, htp.2⟩) ?_
  rw [ae_restrict_biUnion_finset_iff]; rintro ⟨t₀, ht₀⟩ _
  have hs_open : IsOpen (Ioo a b ∩ Metric.ball t₀ (r t₀ ht₀)) := isOpen_Ioo.inter isOpen_ball
  have hs_sub : Ioo a b ∩ Metric.ball t₀ (r t₀ ht₀) ⊆ Icc a b ∩ Metric.ball t₀ (r t₀ ht₀) :=
    inter_subset_inter_left _ Ioo_subset_Icc_self
  filter_upwards [(hlip t₀ ht₀ |>.mono hs_sub).ae_differentiableWithinAt_real
    hs_open.measurableSet, ae_restrict_mem hs_open.measurableSet] with t ht_diff hts
  have hsrc : γ t ∈ (extChartAt I (γ t₀)).source := hsub t₀ ht₀ (hs_sub hts)
  have hev : γ =ᶠ[𝓝 t] (extChartAt I (γ t₀)).symm ∘ ((extChartAt I (γ t₀)) ∘ γ) :=
    Filter.eventually_of_mem (((hγ.1 t (Ioo_subset_Icc_self hts.1)).continuousAt
      (Icc_mem_nhds hts.1.1 hts.1.2)).preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) (γ t₀)).mem_nhds hsrc)) fun _ hs' ↦
        ((extChartAt I (γ t₀)).left_inv hs').symm
  exact (((contMDiffWithinAt_extChartAt_symm_target (n := 1) (γ t₀)
    ((extChartAt I (γ t₀)).map_source hsrc)).contMDiffAt
    (extChartAt_target_mem_nhds' ((extChartAt I (γ t₀)).map_source hsrc))).mdifferentiableAt
    one_ne_zero |>.comp t (ht_diff.differentiableAt (hs_open.mem_nhds hts)).mdifferentiableAt)
    |>.congr_of_eventuallyEq hev

omit [IsManifold I ∞ X] in
/-- Composition of a locally Lipschitz curve on `[a, b]` with a `C¹` real-valued function `f` is
globally Lipschitz on `[a, b]`. -/
theorem IsLocalLipschitzCurveOn.lipschitzOnWith_comp [I.Boundaryless]
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b))
    {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ∃ K : ℝ≥0, LipschitzOnWith K (f ∘ γ) (Icc a b) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t₀ ht₀ ↦ ?_
  obtain ⟨u, C₀, hu, hmaps, hlip₀⟩ := hγ.2 t₀ ht₀
  obtain ⟨K₁, V, hV, hlip₁⟩ := ((by rw [extChartAt_to_inv]; exact hf (γ t₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 f ((extChartAt I (γ t₀)).symm (extChartAt I (γ t₀) (γ t₀)))).comp _
    ((contMDiffWithinAt_extChartAt_symm_target_self (γ t₀)).contMDiffAt
      (extChartAt_target_mem_nhds (γ t₀)))).contDiffAt.exists_lipschitzOnWith
  refine ⟨K₁ * C₀, _, nhdsWithin_le_of_mem hu (inter_mem self_mem_nhdsWithin
    ((hlip₀.continuousOn t₀ (mem_of_mem_nhdsWithin ht₀ hu)).preimage_mem_nhdsWithin hV)),
    fun s hs t ht ↦ ?_⟩
  have hinv {q} (hq : q ∈ u) : (f ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ q)) =
      (f ∘ γ) q := by simp only [Function.comp_apply, (extChartAt I (γ t₀)).left_inv (hmaps hq)]
  rw [← hinv hs.1, ← hinv ht.1]
  exact (hlip₁ hs.2 ht.2).trans <| (mul_le_mul_of_nonneg_left (hlip₀ hs.1 ht.1) zero_le).trans_eq
    (by rw [ENNReal.coe_mul, mul_assoc])

omit [IsManifold I ∞ X] in
/-- Composition of a locally Lipschitz curve on `[a, b]` with a `C¹` real-valued function is
absolutely continuous on `[a, b]`. -/
theorem IsLocalLipschitzCurveOn.absolutelyContinuousOnInterval_comp [I.Boundaryless]
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : IsLocalLipschitzCurveOn I γ (Icc a b))
    {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    AbsolutelyContinuousOnInterval (f ∘ γ) a b := by
  obtain ⟨K, hlip⟩ := hγ.lipschitzOnWith_comp hf
  rw [← uIcc_of_le hab] at hlip; exact hlip.absolutelyContinuousOnInterval

/-- Chain rule almost everywhere along a locally Lipschitz curve for any `C¹` real-valued
function. -/
theorem IsLocalLipschitzCurveOn.ae_hasDerivAt_comp [FiniteDimensional ℝ E] [I.Boundaryless]
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b))
    {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      HasDerivAt (f ∘ γ) (mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t)) t :=
  (hγ.ae_mdifferentiableAt_Icc).mono fun t hmd ↦ hasDerivAt_comp_curve
    ((hf (γ t)).mdifferentiableAt one_ne_zero) (hasMFDerivAt_curveVelocity hmd)

omit [IsManifold I ∞ X] in
/-- Fundamental theorem of calculus for `deriv (f ∘ γ)` along a locally Lipschitz curve. -/
theorem IsLocalLipschitzCurveOn.integral_deriv_comp_eq_sub [I.Boundaryless]
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : IsLocalLipschitzCurveOn I γ (Icc a b))
    {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ∫ t in a..b, deriv (f ∘ γ) t = f (γ b) - f (γ a) :=
  (hγ.absolutelyContinuousOnInterval_comp hab hf).integral_deriv_eq_sub

/-- Fundamental theorem of calculus for `mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t)` along a
locally Lipschitz curve. -/
theorem IsLocalLipschitzCurveOn.integral_mfderiv_comp_eq_sub
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : IsLocalLipschitzCurveOn I γ (Icc a b))
    {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ∫ t in a..b, mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t) = f (γ b) - f (γ a) := by
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (uIoc a b)),
      mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t) = deriv (f ∘ γ) t := by
    rw [uIoc_of_le hab]
    exact Filter.Eventually.mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      (hγ.ae_hasDerivAt_comp hf)) fun _ ht ↦ ht.deriv.symm
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
  exact hγ.integral_deriv_comp_eq_sub hab hf

end Rademacher

/-! ### 2. Chruściel's Locally Lipschitz Future, Past, and Piecewise Causal Curves -/

section LipschitzCausalCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

section

variable {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- **Chruściel's locally Lipschitz future-pointing causal curve.** A curve `γ : ℝ → X` is a
locally Lipschitz future-pointing causal curve on `[a, b]` if `a < b`, `γ` is locally Lipschitz on
`[a, b]`, and for almost every `t ∈ [a, b]`, `γ` is manifold-differentiable at `t` with
future-pointing causal velocity `curveVelocity I γ t`. -/
def IsLipFutureCausalCurveOn (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) : Prop :=
  a < b ∧ IsLocalLipschitzCurveOn I γ (Icc a b) ∧
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ IsFutureCausalVector τ (γ t) (curveVelocity I γ t)

/-- **Chruściel's locally Lipschitz past-pointing causal curve.** A curve `γ : ℝ → X` is a locally
Lipschitz past-pointing causal curve on `[a, b]` if `a < b`, `γ` is locally Lipschitz on `[a, b]`,
and for almost every `t ∈ [a, b]`, `γ` is manifold-differentiable at `t` with past-pointing causal
velocity (`-curveVelocity I γ t` is future-pointing causal). -/
def IsLipPastCausalCurveOn (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) : Prop :=
  a < b ∧ IsLocalLipschitzCurveOn I γ (Icc a b) ∧
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ IsFutureCausalVector τ (γ t) (-curveVelocity I γ t)

theorem isLipFutureCausalCurveOn_def (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsLipFutureCausalCurveOn τ γ a b ↔ a < b ∧ IsLocalLipschitzCurveOn I γ (Icc a b) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        IsFutureCausalVector τ (γ t) (curveVelocity I γ t) := Iff.rfl

@[simp, grind =]
theorem isLipFutureCausalCurveOn_iff (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsLipFutureCausalCurveOn τ γ a b ↔ a < b ∧ IsLocalLipschitzCurveOn I γ (Icc a b) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        IsFutureCausalVector τ (γ t) (curveVelocity I γ t) := Iff.rfl

theorem isLipPastCausalCurveOn_def (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsLipPastCausalCurveOn τ γ a b ↔ a < b ∧ IsLocalLipschitzCurveOn I γ (Icc a b) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        IsFutureCausalVector τ (γ t) (-curveVelocity I γ t) := Iff.rfl

@[simp, grind =]
theorem isLipPastCausalCurveOn_iff (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) :
    IsLipPastCausalCurveOn τ γ a b ↔ a < b ∧ IsLocalLipschitzCurveOn I γ (Icc a b) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        IsFutureCausalVector τ (γ t) (-curveVelocity I γ t) := Iff.rfl

theorem IsLipFutureCausalCurveOn.lt {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipFutureCausalCurveOn τ γ a b) : a < b := h.1

theorem IsLipFutureCausalCurveOn.isLocalLipschitzCurveOn {τ : TimeOrientation g} {γ : ℝ → X}
    {a b : ℝ} (h : IsLipFutureCausalCurveOn τ γ a b) :
    IsLocalLipschitzCurveOn I γ (Icc a b) := h.2.1

theorem IsLipFutureCausalCurveOn.continuousOn {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipFutureCausalCurveOn τ γ a b) : ContinuousOn γ (Icc a b) := h.2.1.continuousOn

theorem IsLipPastCausalCurveOn.lt {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipPastCausalCurveOn τ γ a b) : a < b := h.1

theorem IsLipPastCausalCurveOn.isLocalLipschitzCurveOn {τ : TimeOrientation g} {γ : ℝ → X}
    {a b : ℝ} (h : IsLipPastCausalCurveOn τ γ a b) :
    IsLocalLipschitzCurveOn I γ (Icc a b) := h.2.1

theorem IsLipPastCausalCurveOn.continuousOn {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipPastCausalCurveOn τ γ a b) : ContinuousOn γ (Icc a b) := h.2.1.continuousOn

theorem IsLipFutureCausalCurveOn.mono {τ : TimeOrientation g} {γ : ℝ → X} {a b s t : ℝ}
    (h : IsLipFutureCausalCurveOn τ γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsLipFutureCausalCurveOn τ γ s t :=
  ⟨hst, h.2.1.mono (Icc_subset_Icc has htb),
    ae_mono (Measure.restrict_mono (Icc_subset_Icc has htb) le_rfl) h.2.2⟩

theorem IsLipPastCausalCurveOn.mono {τ : TimeOrientation g} {γ : ℝ → X} {a b s t : ℝ}
    (h : IsLipPastCausalCurveOn τ γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsLipPastCausalCurveOn τ γ s t :=
  ⟨hst, h.2.1.mono (Icc_subset_Icc has htb),
    ae_mono (Measure.restrict_mono (Icc_subset_Icc has htb) le_rfl) h.2.2⟩

omit [IsManifold I ∞ X] in
private theorem ae_curveVelocity_congr_pred {γ δ : ℝ → X} {a b : ℝ}
    {P : ∀ x : X, TangentSpace I x → Prop} (he : EqOn δ γ (Icc a b))
    (h : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ P (γ t) (curveVelocity I γ t)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I δ t ∧ P (δ t) (curveVelocity I δ t) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h,
    ae_restrict_mem measurableSet_Ioo] with t ⟨hmd, hP⟩ ht
  have hnhds : δ =ᶠ[𝓝 t] γ := eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) he
  have hvel : HEq (curveVelocity I δ t) (curveVelocity I γ t) := by
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ, ← curveVelocityLiftWithin_snd,
      ← curveVelocityLiftWithin_snd,
      (hnhds.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq
        (he (Ioo_subset_Icc_self ht))]; rfl
  have hsub : ∀ {x y : X} (_ : x = y) {v : TangentSpace I x} {w : TangentSpace I y},
      HEq v w → P y w → P x v := by rintro _ _ rfl _ _ hv hw; rwa [eq_of_heq hv]
  exact ⟨hmd.congr_of_eventuallyEq hnhds, hsub (he (Ioo_subset_Icc_self ht)) hvel hP⟩

theorem IsLipFutureCausalCurveOn.congr {τ : TimeOrientation g} {γ δ : ℝ → X} {a b : ℝ}
    (h : IsLipFutureCausalCurveOn τ γ a b) (he : EqOn δ γ (Icc a b)) :
    IsLipFutureCausalCurveOn τ δ a b :=
  ⟨h.1, h.2.1.congr he, ae_curveVelocity_congr_pred (P := IsFutureCausalVector τ) he h.2.2⟩

theorem IsLipPastCausalCurveOn.congr {τ : TimeOrientation g} {γ δ : ℝ → X} {a b : ℝ}
    (h : IsLipPastCausalCurveOn τ γ a b) (he : EqOn δ γ (Icc a b)) :
    IsLipPastCausalCurveOn τ δ a b :=
  ⟨h.1, h.2.1.congr he,
    ae_curveVelocity_congr_pred (P := fun x v ↦ IsFutureCausalVector τ x (-v)) he h.2.2⟩

theorem IsLipFutureCausalCurveOn.trans {τ : TimeOrientation g} {γ : ℝ → X} {a b c : ℝ}
    (h₁ : IsLipFutureCausalCurveOn τ γ a b) (h₂ : IsLipFutureCausalCurveOn τ γ b c) :
    IsLipFutureCausalCurveOn τ γ a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.union_Icc h₁.1.le h₂.1.le h₂.2.1,
    by rw [← Icc_union_Icc_eq_Icc h₁.1.le h₂.1.le, ae_restrict_union_iff]; exact ⟨h₁.2.2, h₂.2.2⟩⟩

theorem IsLipPastCausalCurveOn.trans {τ : TimeOrientation g} {γ : ℝ → X} {a b c : ℝ}
    (h₁ : IsLipPastCausalCurveOn τ γ a b) (h₂ : IsLipPastCausalCurveOn τ γ b c) :
    IsLipPastCausalCurveOn τ γ a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.union_Icc h₁.1.le h₂.1.le h₂.2.1,
    by rw [← Icc_union_Icc_eq_Icc h₁.1.le h₂.1.le, ae_restrict_union_iff]; exact ⟨h₁.2.2, h₂.2.2⟩⟩

omit [IsManifold I ∞ X] in
private theorem ae_curveVelocity_mp {γ : ℝ → X} {a b : ℝ} {s' : Set ℝ} {φ : ℝ → ℝ}
    {P : ∀ x : X, TangentSpace I x → Prop} {k : ℝ} (hk : k * k = 1)
    (hmp : MeasureTheory.MeasurePreserving φ MeasureTheory.volume MeasureTheory.volume)
    (hmaps : MapsTo φ s' (Icc a b)) (hs' : MeasurableSet s')
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ t, HasDerivAt φ k t)
    (h : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ P (γ t) (curveVelocity I γ t)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict s'),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (φ s)) t ∧
        P (γ (φ t)) (k • curveVelocity I (fun s ↦ γ (φ s)) t) := by
  rw [ae_restrict_iff' hs']
  filter_upwards [hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Icc).mp h)]
    with t ht hmem
  obtain ⟨hmd, hP⟩ := ht (hmaps hmem)
  refine ⟨hmd.comp t (hφ_cd.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero), ?_⟩
  change P (γ (φ t)) (k • curveVelocity I (γ ∘ φ) t)
  rwa [curveVelocity_comp (hφ_deriv t) hmd, smul_smul, hk, one_smul]

omit [IsManifold I ∞ X] in
private theorem ae_curveVelocity_add_const {γ : ℝ → X} {a b c : ℝ}
    {P : ∀ x : X, TangentSpace I x → Prop}
    (h : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ P (γ t) (curveVelocity I γ t)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc (a - c) (b - c))),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (s + c)) t ∧
        P (γ (t + c)) (curveVelocity I (fun s ↦ γ (s + c)) t) := by
  simpa only [one_smul] using ae_curveVelocity_mp (P := P) (mul_one 1)
    (measurePreserving_add_right MeasureTheory.volume c) (fun _ ht ↦ ⟨by linarith [ht.1],
      by linarith [ht.2]⟩) measurableSet_Icc (contDiff_id.add contDiff_const)
    (fun t ↦ (hasDerivAt_id t).add_const c) h

theorem IsLipFutureCausalCurveOn.comp_add_const {τ : TimeOrientation g} {γ : ℝ → X} {a b c : ℝ}
    (h : IsLipFutureCausalCurveOn τ γ a b) :
    IsLipFutureCausalCurveOn τ (fun t ↦ γ (t + c)) (a - c) (b - c) :=
  ⟨sub_lt_sub_right h.1 c, (by ext t; simp [le_sub_iff_add_le] :
      (fun t : ℝ ↦ t + c) ⁻¹' Icc a b = Icc (a - c) (b - c)) ▸ h.2.1.comp_add_const c,
    ae_curveVelocity_add_const h.2.2⟩

theorem IsLipPastCausalCurveOn.comp_add_const {τ : TimeOrientation g} {γ : ℝ → X} {a b c : ℝ}
    (h : IsLipPastCausalCurveOn τ γ a b) :
    IsLipPastCausalCurveOn τ (fun t ↦ γ (t + c)) (a - c) (b - c) :=
  ⟨sub_lt_sub_right h.1 c, (by ext t; simp [le_sub_iff_add_le] :
      (fun t : ℝ ↦ t + c) ⁻¹' Icc a b = Icc (a - c) (b - c)) ▸ h.2.1.comp_add_const c,
    ae_curveVelocity_add_const (P := fun x v ↦ IsFutureCausalVector τ x (-v)) h.2.2⟩

omit [IsManifold I ∞ X] in
private theorem IsLocalLipschitzCurveOn.comp_sub_left {γ : ℝ → X} {a b c : ℝ}
    (h : IsLocalLipschitzCurveOn I γ (Icc a b)) :
    IsLocalLipschitzCurveOn I (fun t ↦ γ (c - t)) (Icc (c - b) (c - a)) :=
  (h.comp_affine (s' := Icc (c - b) (c - a)) (-1) c fun _ ht ↦ ⟨by linarith [ht.2],
    by linarith [ht.1]⟩).congr fun _ _ ↦ by dsimp only [Function.comp_apply]; ring_nf

omit [IsManifold I ∞ X] in
private theorem ae_curveVelocity_sub_left {γ : ℝ → X} {a b c : ℝ}
    {P : ∀ x : X, TangentSpace I x → Prop}
    (h : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ P (γ t) (curveVelocity I γ t)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc (c - b) (c - a))),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (c - s)) t ∧
        P (γ (c - t)) (-curveVelocity I (fun s ↦ γ (c - s)) t) := by
  have hmp : MeasureTheory.MeasurePreserving (fun t : ℝ ↦ c - t)
      MeasureTheory.volume MeasureTheory.volume := by
    rw [show (fun t : ℝ ↦ c - t) = (fun x ↦ c + x) ∘ Neg.neg from funext fun _ ↦ sub_eq_add_neg _ _]
    exact (measurePreserving_add_left _ c).comp (Measure.measurePreserving_neg _)
  simpa only [neg_one_smul] using ae_curveVelocity_mp (P := P) (by norm_num : (-1 : ℝ) * (-1) = 1)
    hmp (fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩) measurableSet_Icc
    (contDiff_const.sub contDiff_id) (fun t ↦ (hasDerivAt_id t).const_sub c) h

theorem IsLipFutureCausalCurveOn.comp_sub_left {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipFutureCausalCurveOn τ γ a b) (c : ℝ) :
    IsLipPastCausalCurveOn τ (fun t ↦ γ (c - t)) (c - b) (c - a) :=
  ⟨sub_lt_sub_left h.1 c, h.2.1.comp_sub_left, ae_curveVelocity_sub_left h.2.2⟩

theorem IsLipPastCausalCurveOn.comp_sub_left {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipPastCausalCurveOn τ γ a b) (c : ℝ) :
    IsLipFutureCausalCurveOn τ (fun t ↦ γ (c - t)) (c - b) (c - a) :=
  ⟨sub_lt_sub_left h.1 c, h.2.1.comp_sub_left, by
    simpa only [neg_neg] using
      ae_curveVelocity_sub_left (P := fun x v ↦ IsFutureCausalVector τ x (-v)) h.2.2⟩

/-- Time-reversal `t ↦ γ (a + b - t)` maps a locally Lipschitz future-pointing causal curve on
`[a, b]` to a locally Lipschitz past-pointing causal curve on `[a, b]`. -/
theorem IsLipFutureCausalCurveOn.reverse {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipFutureCausalCurveOn τ γ a b) :
    IsLipPastCausalCurveOn τ (fun t ↦ γ (a + b - t)) a b := by
  have h' := h.comp_sub_left (a + b); rwa [add_sub_cancel_right, add_sub_cancel_left] at h'

/-- Time-reversal `t ↦ γ (a + b - t)` maps a locally Lipschitz past-pointing causal curve on
`[a, b]` to a locally Lipschitz future-pointing causal curve on `[a, b]`. -/
theorem IsLipPastCausalCurveOn.reverse {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsLipPastCausalCurveOn τ γ a b) :
    IsLipFutureCausalCurveOn τ (fun t ↦ γ (a + b - t)) a b := by
  have h' := h.comp_sub_left (a + b); rwa [add_sub_cancel_right, add_sub_cancel_left] at h'

/-- Every piecewise smooth future-pointing causal curve is a locally Lipschitz future-pointing
causal curve. -/
theorem IsFutureCausalCurveOn.isLipFutureCausalCurveOn {τ : TimeOrientation g} {γ : ℝ → X}
    {a b : ℝ} (h : IsFutureCausalCurveOn τ γ a b) : IsLipFutureCausalCurveOn τ γ a b := by
  refine h.induction_on (P := fun u v ↦ IsLipFutureCausalCurveOn τ γ u v) (fun u v huv hsm hvel ↦
    ⟨huv, ((IsFutureCausalCurveOn.of_contMDiffOn huv hsm hvel).isPiecewiseContMDiffOn.of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).isLocalLipschitzCurveOn, ?_⟩)
    fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnhds : Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  refine ⟨(hsm.mdifferentiableOn (by simp) t (Ioo_subset_Icc_self ht)).mdifferentiableAt hnhds, ?_⟩
  rw [← curveVelocityWithin_of_mem_nhds hnhds]; exact hvel t (Ioo_subset_Icc_self ht)

/-- **Chruściel's locally Lipschitz piecewise causal curve.** A curve `β : ℝ → X` is locally
Lipschitz piecewise causal on `[a, b]` if there is a finite strict partition
`a = t₀ < t₁ < ... < t_{k+1} = b` such that on every closed subinterval `[tᵢ, tᵢ₊₁]`, `β` is
either locally Lipschitz future-pointing causal or locally Lipschitz past-pointing causal. -/
def IsLipPiecewiseCausalCurveOn (τ : TimeOrientation g) (β : ℝ → X) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
    p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsLipFutureCausalCurveOn τ β (p i.castSucc) (p i.succ) ∨
        IsLipPastCausalCurveOn τ β (p i.castSucc) (p i.succ)

theorem isLipPiecewiseCausalCurveOn_def (τ : TimeOrientation g) (β : ℝ → X) (a b : ℝ) :
    IsLipPiecewiseCausalCurveOn τ β a b ↔ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), p 0 = a ∧
      p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsLipFutureCausalCurveOn τ β (p i.castSucc) (p i.succ) ∨
        IsLipPastCausalCurveOn τ β (p i.castSucc) (p i.succ) := Iff.rfl

@[simp, grind =]
theorem isLipPiecewiseCausalCurveOn_iff (τ : TimeOrientation g) (β : ℝ → X) (a b : ℝ) :
    IsLipPiecewiseCausalCurveOn τ β a b ↔ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), p 0 = a ∧
      p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsLipFutureCausalCurveOn τ β (p i.castSucc) (p i.succ) ∨
        IsLipPastCausalCurveOn τ β (p i.castSucc) (p i.succ) := Iff.rfl

theorem IsLipPiecewiseCausalCurveOn.of_future {τ : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsLipFutureCausalCurveOn τ β a b) : IsLipPiecewiseCausalCurveOn τ β a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 h.lt, Fin.forall_fin_one.2 (Or.inl h)⟩

theorem IsLipPiecewiseCausalCurveOn.of_past {τ : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsLipPastCausalCurveOn τ β a b) : IsLipPiecewiseCausalCurveOn τ β a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 h.lt, Fin.forall_fin_one.2 (Or.inr h)⟩

/-- Induction over the locally Lipschitz future/past causal pieces of a piecewise causal curve. -/
@[elab_as_elim]
theorem IsLipPiecewiseCausalCurveOn.induction_on {τ : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    {P : ℝ → ℝ → Prop} (h : IsLipPiecewiseCausalCurveOn τ β a b)
    (single : ∀ u v, IsLipFutureCausalCurveOn τ β u v ∨ IsLipPastCausalCurveOn τ β u v → P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b := by
  obtain ⟨k, p, rfl, rfl, hp, hpc⟩ := h
  induction k with
  | zero => exact single _ _ (hpc 0)
  | succ k ih =>
    rw [← Fin.succ_last]
    refine join _ (p (Fin.last (k + 1)).castSucc) _ (Fin.strictMono_iff_lt_succ.mpr hp
      (Fin.castSucc_pos Fin.last_pos')) (hp (Fin.last (k + 1))) ?_
      (single _ _ (hpc (Fin.last (k + 1))))
    exact ih (fun i ↦ p i.castSucc)
      (fun i ↦ by have h' := hp i.castSucc; rwa [Fin.succ_castSucc] at h')
      (fun i ↦ by have h' := hpc i.castSucc; rwa [Fin.succ_castSucc] at h')

theorem IsLipPiecewiseCausalCurveOn.lt {τ : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsLipPiecewiseCausalCurveOn τ β a b) : a < b :=
  h.induction_on (P := fun u v ↦ u < v)
    (fun _ _ hfp ↦ hfp.elim IsLipFutureCausalCurveOn.lt IsLipPastCausalCurveOn.lt)
    fun _ _ _ _ _ huv hvw ↦ huv.trans hvw

theorem IsLipPiecewiseCausalCurveOn.isLocalLipschitzCurveOn {τ : TimeOrientation g} {β : ℝ → X}
    {a b : ℝ} (h : IsLipPiecewiseCausalCurveOn τ β a b) : IsLocalLipschitzCurveOn I β (Icc a b) :=
  h.induction_on (P := fun u v ↦ IsLocalLipschitzCurveOn I β (Icc u v))
    (fun _ _ hfp ↦ hfp.elim IsLipFutureCausalCurveOn.isLocalLipschitzCurveOn
      IsLipPastCausalCurveOn.isLocalLipschitzCurveOn)
    fun _ _ _ huv hvw ih₁ ih₂ ↦ ih₁.union_Icc huv.le hvw.le ih₂

theorem IsLipPiecewiseCausalCurveOn.continuousOn {τ : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsLipPiecewiseCausalCurveOn τ β a b) : ContinuousOn β (Icc a b) :=
  h.isLocalLipschitzCurveOn.continuousOn

private theorem IsLipPiecewiseCausalCurveOn.trans_piece {τ : TimeOrientation g} {β : ℝ → X}
    {a b c : ℝ} (h : IsLipPiecewiseCausalCurveOn τ β a b)
    (h' : IsLipFutureCausalCurveOn τ β b c ∨ IsLipPastCausalCurveOn τ β b c) :
    IsLipPiecewiseCausalCurveOn τ β a c := by
  obtain ⟨k, p, hpa, hpb, hp, hpc⟩ := h
  refine ⟨k + 1, Fin.snoc p c, by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hpa],
    Fin.snoc_last _ _, fun i ↦ Fin.lastCases
      (by rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hpb]; exact h'.elim (·.lt) (·.lt))
      (fun j ↦ by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hp j) i,
    fun i ↦ Fin.lastCases (by rwa [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hpb])
      (fun j ↦ by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hpc j) i⟩

theorem IsLipPiecewiseCausalCurveOn.trans {τ : TimeOrientation g} {β : ℝ → X} {a b c : ℝ}
    (h : IsLipPiecewiseCausalCurveOn τ β a b) (h' : IsLipPiecewiseCausalCurveOn τ β b c) :
    IsLipPiecewiseCausalCurveOn τ β a c :=
  h'.induction_on
    (P := fun u v ↦ IsLipPiecewiseCausalCurveOn τ β a u → IsLipPiecewiseCausalCurveOn τ β a v)
    (fun _ _ hfp h ↦ h.trans_piece hfp) (fun _ _ _ _ _ ih₁ ih₂ h ↦ ih₂ (ih₁ h)) h

theorem IsLipPiecewiseCausalCurveOn.mono {τ : TimeOrientation g} {β : ℝ → X} {a b s t : ℝ}
    (h : IsLipPiecewiseCausalCurveOn τ β a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsLipPiecewiseCausalCurveOn τ β s t :=
  h.induction_on (P := fun u v ↦ ∀ s t, u ≤ s → s < t → t ≤ v → IsLipPiecewiseCausalCurveOn τ β s t)
    (fun _ _ hfp s t hus hst htv ↦ hfp.elim
      (fun hf ↦ .of_future (hf.mono hus hst htv)) (fun hp ↦ .of_past (hp.mono hus hst htv)))
    (fun _ v _ _ _ ih₁ ih₂ s t hus hst htw ↦ by
      rcases le_or_gt t v with htv | hvt; · exact ih₁ s t hus hst htv
      rcases le_or_gt v s with hvs | hsv; · exact ih₂ s t hvs hst htw
      exact (ih₁ s v hus hsv le_rfl).trans (ih₂ v t le_rfl hvt htw)) s t has hst htb

theorem IsLipPiecewiseCausalCurveOn.congr {τ : TimeOrientation g} {β δ : ℝ → X} {a b : ℝ}
    (h : IsLipPiecewiseCausalCurveOn τ β a b) (he : EqOn δ β (Icc a b)) :
    IsLipPiecewiseCausalCurveOn τ δ a b :=
  h.induction_on (P := fun u v ↦ EqOn δ β (Icc u v) → IsLipPiecewiseCausalCurveOn τ δ u v)
    (fun _ _ hfp he ↦
      hfp.elim (fun hf ↦ .of_future (hf.congr he)) (fun hp ↦ .of_past (hp.congr he)))
    (fun _ _ _ huv hvw ih₁ ih₂ he ↦ (ih₁ (he.mono (Icc_subset_Icc le_rfl hvw.le))).trans
      (ih₂ (he.mono (Icc_subset_Icc huv.le le_rfl)))) he

theorem IsLipPiecewiseCausalCurveOn.comp_add_const {τ : TimeOrientation g} {β : ℝ → X} {a b c : ℝ}
    (h : IsLipPiecewiseCausalCurveOn τ β a b) :
    IsLipPiecewiseCausalCurveOn τ (fun t ↦ β (t + c)) (a - c) (b - c) :=
  h.induction_on (P := fun u v ↦ IsLipPiecewiseCausalCurveOn τ (fun t ↦ β (t + c)) (u - c) (v - c))
    (fun _ _ hfp ↦ hfp.elim (fun hf ↦ .of_future hf.comp_add_const)
      (fun hp ↦ .of_past hp.comp_add_const)) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

/-- Reversing a locally Lipschitz piecewise causal curve `β` on `[a, b]` yields a locally
Lipschitz piecewise causal curve `t ↦ β (a + b - t)` on `[a, b]`. -/
theorem IsLipPiecewiseCausalCurveOn.reverse {τ : TimeOrientation g} {β : ℝ → X} {a b : ℝ}
    (h : IsLipPiecewiseCausalCurveOn τ β a b) :
    IsLipPiecewiseCausalCurveOn τ (fun t ↦ β (a + b - t)) a b := by
  have hsub : IsLipPiecewiseCausalCurveOn τ (fun t ↦ β ((a + b) - t))
      ((a + b) - b) ((a + b) - a) := h.induction_on
    (P := fun u v ↦ IsLipPiecewiseCausalCurveOn τ (fun t ↦ β ((a + b) - t))
      ((a + b) - v) ((a + b) - u))
    (fun _ _ hfp ↦ hfp.elim (fun hf ↦ .of_past (hf.comp_sub_left (a + b)))
      (fun hp ↦ .of_future (hp.comp_sub_left (a + b)))) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₂.trans ih₁
  rwa [add_sub_cancel_right, add_sub_cancel_left] at hsub

omit [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] in
private theorem concat_piecewise_aux {P : (ℝ → X) → ℝ → ℝ → Prop}
    {β₁ β₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : P β₁ a₁ b₁) (h₂ : P β₂ a₂ b₂)
    (hlt₁ : a₁ < b₁) (hlt₂ : a₂ < b₂) (hjoin : β₁ b₁ = β₂ a₂)
    (hshift : ∀ {β a b c}, P β a b → P (fun t ↦ β (t + c)) (a - c) (b - c))
    (hcongr : ∀ {β δ a b}, P β a b → EqOn δ β (Icc a b) → P δ a b)
    (htrans : ∀ {β a b c}, P β a b → P β b c → P β a c) :
    ∃ (β : ℝ → X) (a b : ℝ), P β a b ∧ β a = β₁ a₁ ∧ β b = β₂ b₂ := by
  classical
  set shift : ℝ := a₂ - b₁; set β₂' : ℝ → X := fun t ↦ β₂ (t + shift)
  have h₂' : P β₂' b₁ (b₂ - shift) := by
    simpa only [shift, sub_sub_cancel] using hshift h₂ (c := shift)
  set β : ℝ → X := fun t ↦ if t ≤ b₁ then β₁ t else β₂' t
  have hβ₁ : EqOn β β₁ (Icc a₁ b₁) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hβ₂ : EqOn β β₂' (Icc b₁ (b₂ - shift)) := fun _ ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by subst h; simp only [β, le_rfl, ↓reduceIte, β₂', shift, add_sub_cancel]; exact hjoin)
    (fun h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_le.mpr h hn).elim)
  refine ⟨β, a₁, b₂ - shift, htrans (hcongr h₁ hβ₁) (hcongr h₂' hβ₂),
    hβ₁ (left_mem_Icc.mpr hlt₁.le), ?_⟩
  simpa only [β₂', shift, sub_add_cancel] using hβ₂ (right_mem_Icc.mpr (by dsimp [shift]; linarith))

/-- Concatenating two locally Lipschitz piecewise causal curves meeting at a common endpoint
produces a locally Lipschitz piecewise causal curve between their outer endpoints. -/
theorem IsLipPiecewiseCausalCurveOn.exists_concat {τ : TimeOrientation g}
    {β₁ β₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsLipPiecewiseCausalCurveOn τ β₁ a₁ b₁)
    (h₂ : IsLipPiecewiseCausalCurveOn τ β₂ a₂ b₂) (hjoin : β₁ b₁ = β₂ a₂) :
    ∃ (β : ℝ → X) (a b : ℝ), IsLipPiecewiseCausalCurveOn τ β a b ∧ β a = β₁ a₁ ∧ β b = β₂ b₂ :=
  concat_piecewise_aux (P := IsLipPiecewiseCausalCurveOn τ) h₁ h₂ h₁.lt h₂.lt hjoin
    (fun h ↦ h.comp_add_const) (fun h he ↦ h.congr he) fun h h' ↦ h.trans h'

end

section ConformalInvariance

variable {g g' : ContMDiffNondegenerateMetric (I := I) (M := X)}
  {τ : TimeOrientation g} {τ' : TimeOrientation g'} {φ : X → ℝ}

/-- Future causal vectors are invariant under positive conformal rescalings of `(g, τ)`. -/
theorem isFutureCausalVector_conformal_iff (hφ : ∀ x, 0 < φ x)
    (hg' : ∀ x v w, g' x v w = φ x * g x v w) (hτ' : ∀ x, τ'.timeField x = τ.timeField x)
    (x : X) (v : TangentSpace I x) : IsFutureCausalVector τ' x v ↔ IsFutureCausalVector τ x v := by
  simp only [isFutureCausalVector_iff, hg', hτ']
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨nonpos_of_mul_nonpos_right h1 (hφ x), neg_of_mul_neg_right h2 (hφ x).le⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mul_nonpos_of_nonneg_of_nonpos (hφ x).le h1, mul_neg_of_pos_of_neg (hφ x) h2⟩⟩

/-- Locally Lipschitz future-pointing causal curves are conformally invariant. -/
theorem isLipFutureCausalCurveOn_conformal_iff (hφ : ∀ x, 0 < φ x)
    (hg' : ∀ x v w, g' x v w = φ x * g x v w) (hτ' : ∀ x, τ'.timeField x = τ.timeField x)
    (γ : ℝ → X) (a b : ℝ) : IsLipFutureCausalCurveOn τ' γ a b ↔ IsLipFutureCausalCurveOn τ γ a b :=
  by simp only [isLipFutureCausalCurveOn_iff, isFutureCausalVector_conformal_iff hφ hg' hτ']

/-- Locally Lipschitz past-pointing causal curves are conformally invariant. -/
theorem isLipPastCausalCurveOn_conformal_iff (hφ : ∀ x, 0 < φ x)
    (hg' : ∀ x v w, g' x v w = φ x * g x v w) (hτ' : ∀ x, τ'.timeField x = τ.timeField x)
    (γ : ℝ → X) (a b : ℝ) : IsLipPastCausalCurveOn τ' γ a b ↔ IsLipPastCausalCurveOn τ γ a b := by
  simp only [isLipPastCausalCurveOn_iff, isFutureCausalVector_conformal_iff hφ hg' hτ']

/-- Locally Lipschitz piecewise causal curves are conformally invariant. -/
theorem isLipPiecewiseCausalCurveOn_conformal_iff (hφ : ∀ x, 0 < φ x)
    (hg' : ∀ x v w, g' x v w = φ x * g x v w) (hτ' : ∀ x, τ'.timeField x = τ.timeField x)
    (β : ℝ → X) (a b : ℝ) :
    IsLipPiecewiseCausalCurveOn τ' β a b ↔ IsLipPiecewiseCausalCurveOn τ β a b := by
  simp only [isLipPiecewiseCausalCurveOn_iff, isLipFutureCausalCurveOn_conformal_iff hφ hg' hτ',
    isLipPastCausalCurveOn_conformal_iff hφ hg' hτ']

end ConformalInvariance

end LipschitzCausalCurves

/-! ### 3. Lipschitz Causal Relation, Global Hyperbolicity, and Cauchy Surfaces -/

section LipschitzCausality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

section

variable {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- The **Lipschitz causal relation** `LipCausalLe τ x y` holds if either `x = y` or there exists
a locally Lipschitz future-pointing causal curve on some `[a, b]` from `x` to `y`. -/
def LipCausalLe (τ : TimeOrientation g) (x y : X) : Prop :=
  x = y ∨ ∃ (γ : ℝ → X) (a b : ℝ), IsLipFutureCausalCurveOn τ γ a b ∧ γ a = x ∧ γ b = y

theorem lipCausalLe_def (τ : TimeOrientation g) (x y : X) : LipCausalLe τ x y ↔
    x = y ∨ ∃ (γ : ℝ → X) (a b : ℝ), IsLipFutureCausalCurveOn τ γ a b ∧ γ a = x ∧ γ b = y :=
  Iff.rfl

@[simp, grind =]
theorem lipCausalLe_iff (τ : TimeOrientation g) (x y : X) : LipCausalLe τ x y ↔
    x = y ∨ ∃ (γ : ℝ → X) (a b : ℝ), IsLipFutureCausalCurveOn τ γ a b ∧ γ a = x ∧ γ b = y :=
  Iff.rfl

theorem LipCausalLe.refl (τ : TimeOrientation g) (x : X) : LipCausalLe τ x x := Or.inl rfl

/-- Concatenating two locally Lipschitz future-pointing causal curves meeting at a common endpoint
produces a locally Lipschitz future-pointing causal curve between their outer endpoints. -/
theorem exists_isLipFutureCausalCurveOn_concat {τ : TimeOrientation g}
    {γ₁ γ₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsLipFutureCausalCurveOn τ γ₁ a₁ b₁)
    (h₂ : IsLipFutureCausalCurveOn τ γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ (γ : ℝ → X) (a b : ℝ), IsLipFutureCausalCurveOn τ γ a b ∧ γ a = γ₁ a₁ ∧ γ b = γ₂ b₂ :=
  concat_piecewise_aux (P := IsLipFutureCausalCurveOn τ) h₁ h₂ h₁.lt h₂.lt hjoin
    (fun h ↦ h.comp_add_const) (fun h he ↦ h.congr he) fun h h' ↦ h.trans h'

theorem LipCausalLe.trans {τ : TimeOrientation g} {x y z : X}
    (hxy : LipCausalLe τ x y) (hyz : LipCausalLe τ y z) : LipCausalLe τ x z := by
  rcases hxy with rfl | ⟨γ₁, a₁, b₁, h₁, rfl, h₁b⟩; · exact hyz
  rcases hyz with rfl | ⟨γ₂, a₂, b₂, h₂, h₂a, rfl⟩; · exact Or.inr ⟨γ₁, a₁, b₁, h₁, rfl, h₁b⟩
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := exists_isLipFutureCausalCurveOn_concat h₁ h₂ (h₁b.trans h₂a.symm)
  exact Or.inr ⟨γ, a, b, hγ, ha, hb⟩

theorem CausalLe.lipCausalLe {τ : TimeOrientation g} {x y : X} (h : CausalLe τ x y) :
    LipCausalLe τ x y :=
  ((causalLe_iff τ x y).mp h).elim (· ▸ .refl τ _) fun ⟨γ, a, b, hγ, ha, hb⟩ ↦
    Or.inr ⟨γ, a, b, hγ.isLipFutureCausalCurveOn, ha, hb⟩

end

/-- The Lipschitz causal relation is conformally invariant. -/
theorem lipCausalLe_conformal_iff
    {g g' : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {τ' : TimeOrientation g'} {φ : X → ℝ} (hφ : ∀ x, 0 < φ x)
    (hg' : ∀ x v w, g' x v w = φ x * g x v w) (hτ' : ∀ x, τ'.timeField x = τ.timeField x)
    (x y : X) : LipCausalLe τ' x y ↔ LipCausalLe τ x y := by
  simp only [lipCausalLe_iff, isLipFutureCausalCurveOn_conformal_iff hφ hg' hτ']

section

variable {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- The **Lipschitz causal segment** `J_{x, y} = {z | LipCausalLe τ x z ∧ LipCausalLe τ z y}`. -/
def lipCausalSegment (τ : TimeOrientation g) (x y : X) : Set X :=
  {z : X | LipCausalLe τ x z ∧ LipCausalLe τ z y}

theorem lipCausalSegment_def (τ : TimeOrientation g) (x y : X) :
    lipCausalSegment τ x y = {z : X | LipCausalLe τ x z ∧ LipCausalLe τ z y} := by rfl

@[simp, grind =]
theorem mem_lipCausalSegment_iff (τ : TimeOrientation g) (x y z : X) :
    z ∈ lipCausalSegment τ x y ↔ LipCausalLe τ x z ∧ LipCausalLe τ z y := Iff.rfl

theorem causalSegment_subset_lipCausalSegment (τ : TimeOrientation g) (x y : X) :
    causalSegment τ x y ⊆ lipCausalSegment τ x y := fun _ hz ↦ by
  rw [mem_causalSegment_iff] at hz; exact ⟨hz.1.lipCausalLe, hz.2.lipCausalLe⟩

/-- A spacetime `(X, g, τ)` is **Lipschitz causal** if `LipCausalLe τ` is antisymmetric. -/
def IsLipCausalSpacetime (τ : TimeOrientation g) : Prop :=
  ∀ x y : X, LipCausalLe τ x y → LipCausalLe τ y x → x = y

theorem isLipCausalSpacetime_def (τ : TimeOrientation g) :
    IsLipCausalSpacetime τ ↔ ∀ x y : X, LipCausalLe τ x y → LipCausalLe τ y x → x = y := Iff.rfl

@[simp, grind =]
theorem isLipCausalSpacetime_iff (τ : TimeOrientation g) :
    IsLipCausalSpacetime τ ↔ ∀ x y : X, LipCausalLe τ x y → LipCausalLe τ y x → x = y := Iff.rfl

theorem IsLipCausalSpacetime.isCausalSpacetime {τ : TimeOrientation g}
    (h : IsLipCausalSpacetime τ) : IsCausalSpacetime τ :=
  (isCausalSpacetime_iff τ).mpr fun x y hxy hyx ↦ h x y hxy.lipCausalLe hyx.lipCausalLe

/-- **Lipschitz causality criterion.** A spacetime is Lipschitz causal if and only if it admits
no closed locally Lipschitz future-pointing causal curve. -/
theorem isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve (τ : TimeOrientation g) :
    IsLipCausalSpacetime τ ↔
      ∀ (γ : ℝ → X) (a b : ℝ), IsLipFutureCausalCurveOn τ γ a b → γ a ≠ γ b := by
  refine ⟨fun hc γ a b hγ hab ↦ ?_, fun hno x y hxy hyx ↦ ?_⟩
  · have hconst : EqOn γ (fun _ ↦ γ a) (Icc a b) := fun t ht ↦ (hc (γ a) (γ t)
      (ht.1.eq_or_lt.elim (· ▸ .refl τ _) fun h ↦ Or.inr ⟨γ, a, t, hγ.mono le_rfl h ht.2, rfl, rfl⟩)
      (ht.2.eq_or_lt.elim (· ▸ hab ▸ .refl τ _)
        fun h ↦ Or.inr ⟨γ, t, b, hγ.mono ht.1 h le_rfl, rfl, hab.symm⟩)).symm
    have : (ae (MeasureTheory.volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
      simpa [Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo] using sub_pos.mpr hγ.lt)
    have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioo a b)), False := by
      filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hγ.2.2,
        ae_restrict_mem measurableSet_Ioo] with t ⟨_, hfc⟩ ht
      exact hfc.ne_zero ((eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)
        hconst).curveVelocity_eq.trans (curveVelocity_const _))
    exact hae.exists.choose_spec
  · rcases hxy with rfl | ⟨γ₁, a₁, b₁, h₁, rfl, h₁b⟩; · rfl
    rcases hyx with rfl | ⟨γ₂, a₂, b₂, h₂, h₂a, h₂b⟩; · rfl
    obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
      exists_isLipFutureCausalCurveOn_concat h₁ h₂ (h₁b.trans h₂a.symm)
    exact (hno γ a b hγ (ha.trans (hb.trans h₂b).symm)).elim

/-- A spacetime `(X, g, τ)` is **Lipschitz globally hyperbolic** (of spatial dimension `n`) if
`g` is a Lorentzian metric of signature `(n, 1)`, `(X, g, τ)` is Lipschitz causal, and every
Lipschitz causal segment `lipCausalSegment τ x y` is compact. -/
def IsLipGloballyHyperbolic (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) : Prop :=
  IsLorentzianMetric n g ∧ IsLipCausalSpacetime τ ∧ ∀ x y : X, IsCompact (lipCausalSegment τ x y)

theorem isLipGloballyHyperbolic_def (n : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (τ : TimeOrientation g) :
    IsLipGloballyHyperbolic n g τ ↔ IsLorentzianMetric n g ∧ IsLipCausalSpacetime τ ∧
      ∀ x y : X, IsCompact (lipCausalSegment τ x y) := Iff.rfl

@[simp, grind =]
theorem isLipGloballyHyperbolic_iff (n : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (τ : TimeOrientation g) :
    IsLipGloballyHyperbolic n g τ ↔ IsLorentzianMetric n g ∧ IsLipCausalSpacetime τ ∧
      ∀ x y : X, IsCompact (lipCausalSegment τ x y) := Iff.rfl

/-- An **inextendible locally Lipschitz future-pointing causal curve** is a curve `γ : ℝ → X`
that is locally Lipschitz future-pointing causal on every `[a, b]` (`a < b`) and has no limit
in `X` as `t → +∞` or as `t → -∞`. -/
def IsInextendibleLipFutureCausalCurve (τ : TimeOrientation g) (γ : ℝ → X) : Prop :=
  (∀ a b : ℝ, a < b → IsLipFutureCausalCurveOn τ γ a b) ∧
    (¬ ∃ p : X, Tendsto γ atTop (𝓝 p)) ∧ (¬ ∃ q : X, Tendsto γ atBot (𝓝 q))

theorem isInextendibleLipFutureCausalCurve_def (τ : TimeOrientation g) (γ : ℝ → X) :
    IsInextendibleLipFutureCausalCurve τ γ ↔
      (∀ a b : ℝ, a < b → IsLipFutureCausalCurveOn τ γ a b) ∧
        (¬ ∃ p : X, Tendsto γ atTop (𝓝 p)) ∧ (¬ ∃ q : X, Tendsto γ atBot (𝓝 q)) := Iff.rfl

@[simp, grind =]
theorem isInextendibleLipFutureCausalCurve_iff (τ : TimeOrientation g) (γ : ℝ → X) :
    IsInextendibleLipFutureCausalCurve τ γ ↔
      (∀ a b : ℝ, a < b → IsLipFutureCausalCurveOn τ γ a b) ∧
        (¬ ∃ p : X, Tendsto γ atTop (𝓝 p)) ∧ (¬ ∃ q : X, Tendsto γ atBot (𝓝 q)) := Iff.rfl

theorem IsInextendibleLipFutureCausalCurve.injective {τ : TimeOrientation g}
    (hc : IsLipCausalSpacetime τ) {γ : ℝ → X} (hγ : IsInextendibleLipFutureCausalCurve τ γ) :
    Function.Injective γ := fun s t hst ↦ by
  have hno := (isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve τ).mp hc
  by_contra hne; exact (lt_or_gt_of_ne hne).elim (fun h ↦ hno γ s t (hγ.1 s t h) hst)
    fun h ↦ hno γ t s (hγ.1 t s h) hst.symm

theorem IsInextendibleFutureCausalCurve.isInextendibleLipFutureCausalCurve
    {τ : TimeOrientation g} {γ : ℝ → X} (hγ : IsInextendibleFutureCausalCurve τ γ) :
    IsInextendibleLipFutureCausalCurve τ γ := by
  rw [isInextendibleFutureCausalCurve_iff] at hγ
  exact ⟨fun a b hab ↦ (hγ.1 a b hab).isLipFutureCausalCurveOn, hγ.2⟩

/-- A subset `S ⊆ X` is a **Lipschitz Cauchy surface** if every inextendible locally Lipschitz
future-pointing causal curve meets `S` at a unique parameter value. -/
def IsLipCauchySurface (τ : TimeOrientation g) (S : Set X) : Prop :=
  ∀ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ γ → ∃! t : ℝ, γ t ∈ S

theorem isLipCauchySurface_def (τ : TimeOrientation g) (S : Set X) : IsLipCauchySurface τ S ↔
    ∀ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ γ → ∃! t : ℝ, γ t ∈ S := Iff.rfl

@[simp, grind =]
theorem isLipCauchySurface_iff (τ : TimeOrientation g) (S : Set X) : IsLipCauchySurface τ S ↔
    ∀ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ γ → ∃! t : ℝ, γ t ∈ S := Iff.rfl

theorem isLipCauchySurface_iff_existsUnique_mem_range {τ : TimeOrientation g}
    (hc : IsLipCausalSpacetime τ) (S : Set X) :
    IsLipCauchySurface τ S ↔
      ∀ γ : ℝ → X, IsInextendibleLipFutureCausalCurve τ γ → ∃! p : X, p ∈ S ∧ p ∈ range γ := by
  refine ⟨fun hS γ hγ ↦ ?_, fun hS γ hγ ↦ ?_⟩
  · obtain ⟨t, ht, huniq⟩ := hS γ hγ
    exact ⟨γ t, ⟨ht, ⟨t, rfl⟩⟩, by rintro p ⟨hpS, s, rfl⟩; rw [huniq s hpS]⟩
  · obtain ⟨p, ⟨hpS, t, rfl⟩, huniq⟩ := hS γ hγ
    exact ⟨t, hpS, fun s hs ↦ hγ.injective hc (huniq (γ s) ⟨hs, ⟨s, rfl⟩⟩)⟩

theorem IsLipCauchySurface.isCauchySurface {τ : TimeOrientation g} {S : Set X}
    (hS : IsLipCauchySurface τ S) : IsCauchySurface τ S :=
  (isCauchySurface_iff τ S).mpr fun γ hγ ↦ hS γ hγ.isInextendibleLipFutureCausalCurve

end

end LipschitzCausality

end TauCeti.Manifold

end
