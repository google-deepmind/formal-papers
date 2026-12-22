/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.CausalGeometry
public import PaperLib.Geometry.Lorentzian.TimeFunction

import PaperLib.Geometry.Lorentzian.NullWickComparison
import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Lorentzian Causality Hierarchy and Strong Causality from Time Functions

The chronological, distinguishing, and strongly causal conditions on time-oriented Lorentzian
manifolds, together with the hierarchy implications `IsTimeFunction → IsStronglyCausal →
IsDistinguishing → IsChronological` and `IsCausalSpacetime → IsChronological`.

## Main declarations

* `PaperLib.LorentzianSpacetime.IsChronological`,
  `PaperLib.LorentzianSpacetime.IsDistinguishing`,
  `PaperLib.LorentzianSpacetime.IsStronglyCausal`.
* `PaperLib.LorentzianSpacetime.IsCausalSpacetime.isChronological`,
  `PaperLib.LorentzianSpacetime.IsDistinguishing.isChronological`,
  `PaperLib.LorentzianSpacetime.IsStronglyCausal.isDistinguishing`,
  `PaperLib.LorentzianSpacetime.IsTimeFunction.isStronglyCausal`.

## References

* I. A. Galyaev, Yu. L. Sachkov, *Lorentzian problems on the Heisenberg group*, arXiv:2407.07379
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Lorentzian Manifold MeasureTheory Metric Set TauCeti.Manifold
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace PaperLib.LorentzianSpacetime

private theorem nhds_norm_sub_lt {X' F' : Type*} [TopologicalSpace X'] [SeminormedAddCommGroup F']
    {f : X' → F'} {y₀ : X'} (hf : ContinuousAt f y₀) {ε : ℝ} (hε : 0 < ε) :
    {y | ‖f y - f y₀‖ < ε} ∈ 𝓝 y₀ :=
  Filter.eventually_iff.mp <| by
    simpa only [Metric.mem_ball, dist_eq_norm] using hf.eventually (Metric.ball_mem_nhds (f y₀) hε)

private theorem nhds_clm2_norm_sub_lt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → E' →L[ℝ] E' →L[ℝ] ℝ} {y₀ : E'} (hf : ContinuousAt f y₀) {ε : ℝ} (hε : 0 < ε) :
    {y | ‖f y - f y₀‖ < ε} ∈ 𝓝 y₀ :=
  @nhds_norm_sub_lt E' (E' →L[ℝ] E' →L[ℝ] ℝ) _ ContinuousLinearMap.toSeminormedAddCommGroup
    f y₀ hf ε hε

private theorem nhds_clm2_norm_sub_symm_lt {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : E' → E' →L[ℝ] E' →L[ℝ] ℝ} {y₀ : E'} (hf : ContinuousAt f y₀)
    {ε : ℝ} (hε : 0 < ε) :
    {y | ‖f y₀ - f y‖ < ε} ∈ 𝓝 y₀ := by
  simpa only [@norm_sub_rev (E' →L[ℝ] E' →L[ℝ] ℝ)
    ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup] using
    nhds_clm2_norm_sub_lt hf hε

section ChartHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

private def chartTime (τ : TimeOrientation g) (z : X) (y : E) : E :=
  (trivializationAt E (TangentSpace I) z ⟨(extChartAt I z).symm y, τ ((extChartAt I z).symm y)⟩).2

private theorem trivializationAt_symm_chartTime (τ : TimeOrientation g) (z : X) {y : E}
    (hy : y ∈ (extChartAt I z).target) :
    (trivializationAt E (TangentSpace I) z).symm ((extChartAt I z).symm y) (chartTime τ z y) =
      τ ((extChartAt I z).symm y) :=
  (trivializationAt E (TangentSpace I) z).symm_apply_apply_mk
    (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I z).map_target hy) _

omit [IsManifold I ∞ X] in
private theorem continuousAt_extChartAt_symm [I.Boundaryless] (z : X) :
    ContinuousAt (extChartAt I z).symm (extChartAt I z z) :=
  ((contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := ∞) z).contMDiffAt
    (extChartAt_target_mem_nhds (I := I) z)).continuousAt

private theorem continuousAt_chartTime [I.Boundaryless] (τ : TimeOrientation g) (z : X) :
    ContinuousAt (chartTime τ z) (extChartAt I z z) := by
  have h := ((FiberBundle.continuousAt_totalSpace E _).mp
    (τ.contMDiff.continuous.continuousAt.comp (continuousAt_extChartAt_symm (I := I) z))).2
  dsimp only [Function.comp_apply] at h
  change ContinuousAt (fun y ↦ (trivializationAt E (TangentSpace I) z
    ⟨(extChartAt I z).symm y, τ ((extChartAt I z).symm y)⟩).2) (extChartAt I z z)
  rwa [(extChartAt I z).left_inv (mem_extChartAt_source z)] at h

private theorem continuousAt_chartMetric [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : X) :
    ContinuousAt (g.chartMetric z) (extChartAt I z z) :=
  (g.contDiffAt_chartMetric (mem_extChartAt_source z)
    (by rw [I.range_eq_univ, interior_univ]; trivial)).continuousAt

private theorem chartMetric_symm (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : X)
    {y : E} (hy : y ∈ (extChartAt I z).target) (a b : E) :
    g.chartMetric z y a b = g.chartMetric z y b a := by
  rw [g.chartMetric_apply hy, g.chartMetric_apply hy]; exact g.apply_comm _ _ _

private theorem mfderiv_extChartAt_symm_eq_symm [I.Boundaryless]
    (z : X) {y : E} (hy : y ∈ (extChartAt I z).target) (u : E) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y u =
      (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm
        ((extChartAt I z).symm y) u := by
  have hsymm := TangentBundle.symmL_trivializationAt (I := I)
    (by simpa only [extChartAt_source] using (extChartAt I z).map_target hy)
  rw [I.range_eq_univ, mfderivWithin_univ, (extChartAt I z).right_inv hy] at hsymm
  exact (DFunLike.congr_fun hsymm.symm u).trans
    (Trivialization.symmL_apply _
      (by simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
        (extChartAt I z).map_target hy) u)

private theorem chart_velocity_cone [I.Boundaryless] {τ : TimeOrientation g}
    (z : X) {γ : ℝ → X} {u v : ℝ} (huv : u < v) (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v))
    (hvel : ∀ t ∈ Icc u v, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc u v) t))
    (hmaps : MapsTo γ (Icc u v) (extChartAt I z).source) :
    let e := extChartAt I z; let φ : ℝ → E := e ∘ γ; let w : ℝ → E := derivWithin φ (Icc u v)
    ∀ t ∈ Icc u v, g.chartMetric z (φ t) (w t) (w t) ≤ 0 ∧
      g.chartMetric z (φ t) (chartTime τ z (φ t)) (w t) < 0 := by
  intro e φ w t ht
  have hm_t : φ t ∈ e.target := e.map_source (hmaps ht)
  have hsymm_t : MDifferentiableAt 𝓘(ℝ, E) I e.symm (φ t) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds hm_t)).mdifferentiableAt (by simp)
  have hφ_sm : ContDiffOn ℝ ∞ φ (Icc u v) := ((contMDiffOn_extChartAt (x := z)).comp hsm
    fun s hs ↦ by rw [← extChartAt_source (I := I) z]; exact hmaps hs).contDiffOn
  have heq_γ : EqOn γ (e.symm ∘ φ) (Icc u v) := fun s hs ↦ (e.left_inv (hmaps hs)).symm
  have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ heq_γ hs) (heq_γ ht)
  have hfc1 : IsFutureCausalVector τ (curveVelocityLiftWithin I γ (Icc u v) t).proj
      (curveVelocityLiftWithin I γ (Icc u v) t).snd := by
    rw [curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd]; exact hvel t ht
  rw [hlift, curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd] at hfc1
  have hvel_u : curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t =
      mfderiv 𝓘(ℝ, E) I e.symm (φ t) (w t) := by
    rw [curveVelocityWithin_map hsymm_t (uniqueDiffOn_Icc huv t ht)
      (hφ_sm.differentiableOn (by simp) t ht).mdifferentiableWithinAt,
      curveVelocityWithin_eq_derivWithin]
  have hfc := (isFutureCausalVector_iff τ _ _).mp hfc1
  refine ⟨?_, ?_⟩
  · have h1 : g (e.symm (φ t)) (curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t)
        (curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t) ≤ 0 := hfc.1
    rwa [hvel_u, mfderiv_extChartAt_symm_eq_symm z hm_t (w t), ← g.chartMetric_apply hm_t] at h1
  · have h2 : g (e.symm (φ t)) (τ (e.symm (φ t)))
        (curveVelocityWithin I (e.symm ∘ φ) (Icc u v) t) < 0 := hfc.2
    rwa [hvel_u, mfderiv_extChartAt_symm_eq_symm z hm_t (w t),
      ← trivializationAt_symm_chartTime τ z hm_t, ← g.chartMetric_apply hm_t] at h2

end ChartHelpers

/-! ### 3. Causality Hierarchy and Time Functions -/

section CausalityHierarchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- A spacetime `(X, g, τ)` is **chronological** if it contains no closed future-pointing
timelike curve (`¬ ChronoLt τ x x` for all `x : X`). -/
def IsChronological (τ : TimeOrientation g) : Prop := ∀ x : X, ¬ ChronoLt τ x x

theorem isChronological_def (τ : TimeOrientation g) :
    IsChronological τ ↔ ∀ x : X, ¬ ChronoLt τ x x := Iff.rfl

@[grind =] theorem isChronological_iff (τ : TimeOrientation g) :
    IsChronological τ ↔ ∀ x : X, ¬ ChronoLt τ x x := Iff.rfl

/-- A spacetime `(X, g, τ)` is **distinguishing** if both `chronoFuture τ` and
`chronoPast τ` are injective. -/
def IsDistinguishing (τ : TimeOrientation g) : Prop :=
  Function.Injective (chronoFuture τ) ∧ Function.Injective (chronoPast τ)

theorem isDistinguishing_def (τ : TimeOrientation g) : IsDistinguishing τ ↔
    Function.Injective (chronoFuture τ) ∧ Function.Injective (chronoPast τ) :=
  Iff.rfl

@[grind =] theorem isDistinguishing_iff (τ : TimeOrientation g) : IsDistinguishing τ ↔
    Function.Injective (chronoFuture τ) ∧ Function.Injective (chronoPast τ) :=
  Iff.rfl

/-- A spacetime `(X, g, τ)` is **strongly causal** if every neighborhood `U` of any point `x`
contains a neighborhood `V ⊆ U` such that no future-pointing causal curve leaves `U` and returns
to `V`. -/
def IsStronglyCausal (τ : TimeOrientation g) : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧
    ∀ (γ : ℝ → X) (a b t₁ t₂ t₃ : ℝ), IsFutureCausalCurveOn τ γ a b →
      a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ b → γ t₁ ∈ V → γ t₃ ∈ V → γ t₂ ∈ U

theorem isStronglyCausal_def (τ : TimeOrientation g) : IsStronglyCausal τ ↔
    ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ (γ : ℝ → X) (a b t₁ t₂ t₃ : ℝ),
      IsFutureCausalCurveOn τ γ a b →
      a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ b → γ t₁ ∈ V → γ t₃ ∈ V → γ t₂ ∈ U := Iff.rfl

@[grind =] theorem isStronglyCausal_iff (τ : TimeOrientation g) : IsStronglyCausal τ ↔
    ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ (γ : ℝ → X) (a b t₁ t₂ t₃ : ℝ),
      IsFutureCausalCurveOn τ γ a b →
      a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ b → γ t₁ ∈ V → γ t₃ ∈ V → γ t₂ ∈ U := Iff.rfl

private theorem isStronglyCausal_reverseTimeOrientation_iff (τ : TimeOrientation g) :
    IsStronglyCausal (reverseTimeOrientation τ) ↔ IsStronglyCausal τ := by
  have hfwd : ∀ τ' : TimeOrientation g,
      IsStronglyCausal τ' → IsStronglyCausal (reverseTimeOrientation τ') := fun τ' hs x U hU ↦ by
    obtain ⟨V, hV, hVU, hsc⟩ := hs x U hU
    refine ⟨V, hV, hVU, fun γ a b t₁ t₂ t₃ hγ h1 h2 h3 h4 hv1 hv3 ↦ ?_⟩
    have hγ' : IsFutureCausalCurveOn τ' (fun t ↦ γ (-t)) (-b) (-a) := by
      simpa only [reverseTimeOrientation_involutive] using
        (isFutureCausalCurveOn_reverse_iff (reverseTimeOrientation τ') γ a b).mpr hγ
    simpa only [neg_neg] using hsc (fun t ↦ γ (-t)) (-b) (-a) (-t₃) (-t₂) (-t₁) hγ'
      (neg_le_neg h4) (neg_le_neg h3) (neg_le_neg h2) (neg_le_neg h1)
      (by simpa only [neg_neg] using hv3) (by simpa only [neg_neg] using hv1)
  exact ⟨fun h ↦ by simpa only [reverseTimeOrientation_involutive] using hfwd _ h, hfwd τ⟩

/-- Every causal spacetime is chronological. -/
theorem IsCausalSpacetime.isChronological {τ : TimeOrientation g} (hc : IsCausalSpacetime τ) :
    IsChronological τ := fun _ h ↦ by
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := (chronoLt_iff _ _ _).mp h
  exact (isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hc γ a b hγ.isFutureCausalCurveOn
    (ha.trans hb.symm)

/-- Every distinguishing spacetime is chronological. -/
theorem IsDistinguishing.isChronological {τ : TimeOrientation g} (hd : IsDistinguishing τ) :
    IsChronological τ := by
  intro x hx
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := (chronoLt_iff _ _ _).mp hx
  have hfull : IsPiecewiseFutureTimelikeOn τ γ a b := hγ
  obtain ⟨k, p, hpa, hpb, hp, _, hvel⟩ := (isPiecewiseFutureTimelikeOn_iff _ _ _ _).mp hγ
  have hp01 : p 0 < p (0 : Fin (k + 1)).succ := hp 0
  have hp1b : p (0 : Fin (k + 1)).succ ≤ b :=
    hpb ▸ (Fin.strictMono_iff_lt_succ.mpr hp).monotone (Fin.le_last _)
  have hnc : ¬ EqOn γ (fun _ ↦ x) (Icc (p 0) (p (0 : Fin (k + 1)).succ)) := fun hc ↦ by
    have hconst : EqOn γ (fun _ ↦ γ (p 0)) (Icc (p 0) (p (0 : Fin (k + 1)).succ)) :=
      fun t ht ↦ (hc ht).trans (hc (left_mem_Icc.mpr hp01.le)).symm
    have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ hconst ht) rfl
    have hzero : curveVelocityWithin I γ (Icc (p 0) (p (0 : Fin (k + 1)).succ)) (p 0) = 0 := by
      apply eq_of_heq
      rw [← curveVelocityWithin_const (I := I)
        (s := Icc (p 0) (p (0 : Fin (k + 1)).succ)) (t := p 0) (γ (p 0)),
        ← curveVelocityLiftWithin_snd, ← curveVelocityLiftWithin_snd, hlift]; rfl
    exact (hvel 0 (p 0) (left_mem_Icc.mpr hp01.le)).isFutureCausalVector.ne_zero hzero
  obtain ⟨t₀, ht₀, hy_ne⟩ : ∃ t₀ ∈ Icc (p 0) (p (0 : Fin (k + 1)).succ), γ t₀ ≠ x := by
    by_contra hall; push Not at hall; exact hnc fun t ht ↦ hall t ht
  have hat₀ : a < t₀ := lt_of_le_of_ne (hpa ▸ ht₀.1) fun h ↦ hy_ne (h ▸ ha)
  have ht₀b : t₀ < b := lt_of_le_of_ne (ht₀.2.trans hp1b) fun h ↦ hy_ne (h ▸ hb)
  have hxy : ChronoLt τ x (γ t₀) :=
    (chronoLt_iff _ _ _).mpr ⟨γ, a, t₀, hfull.mono le_rfl hat₀ ht₀b.le, ha, rfl⟩
  have hyx : ChronoLt τ (γ t₀) x :=
    (chronoLt_iff _ _ _).mpr ⟨γ, t₀, b, hfull.mono hat₀.le ht₀b le_rfl, rfl, hb⟩
  exact hy_ne (hd.1 (Set.ext fun z ↦ by
    simp only [mem_chronoFuture_iff]
    exact ⟨fun h ↦ hyx.trans h, fun h ↦ hxy.trans h⟩)).symm

private theorem isStronglyCausal_future_injective [T2Space X] [I.Boundaryless]
    {τ : TimeOrientation g} (hs : IsStronglyCausal τ) :
    Function.Injective (chronoFuture τ) := by
  intro x y hxy; by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hy₂, hdisj⟩ := t2_separation hne
  obtain ⟨V, hV, -, hsc⟩ := hs x U₁ (hU₁.mem_nhds hx₁)
  obtain ⟨p, hpV, hxp⟩ := exists_chronoLt_mem_nhds τ x hV
  have hyp : ChronoLt τ y p := by
    rw [← mem_chronoFuture_iff, ← hxy, mem_chronoFuture_iff]; exact hxp
  obtain ⟨γ₁, a₁, b₁, hγ₁, ha₁, hb₁⟩ := (chronoLt_iff _ _ _).mp hyp
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (hγ₁.continuousOn a₁ (left_mem_Icc.mpr hγ₁.lt.le)).preimage_mem_nhdsWithin
      (hU₂.mem_nhds (ha₁ ▸ hy₂))
  let t₁ : ℝ := a₁ + min ((b₁ - a₁) / 2) (η / 2)
  have ha₁t₁ : a₁ < t₁ := by
    have : 0 < min ((b₁ - a₁) / 2) (η / 2) := lt_min (half_pos (sub_pos.mpr hγ₁.lt)) (half_pos hη)
    linarith
  have ht₁b₁ : t₁ < b₁ := by linarith [min_le_left ((b₁ - a₁) / 2) (η / 2), sub_pos.mpr hγ₁.lt]
  have hq₂ : γ₁ t₁ ∈ U₂ := hη_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha₁t₁.le)]
    linarith [min_le_right ((b₁ - a₁) / 2) (η / 2)], ha₁t₁.le, ht₁b₁.le⟩
  have hqp : ChronoLt τ (γ₁ t₁) p :=
    (chronoLt_iff _ _ _).mpr ⟨γ₁, t₁, b₁, hγ₁.mono ha₁t₁.le ht₁b₁ le_rfl, rfl, hb₁⟩
  have hxq : ChronoLt τ x (γ₁ t₁) := by
    rw [← mem_chronoFuture_iff, hxy, mem_chronoFuture_iff]
    exact (chronoLt_iff _ _ _).mpr ⟨γ₁, a₁, t₁, hγ₁.mono le_rfl ha₁t₁ ht₁b₁.le, ha₁, rfl⟩
  obtain ⟨γ₂, a₂, b₂, hγ₂, ha₂, hb₂⟩ := (chronoLt_iff _ _ _).mp hxq
  obtain ⟨γ₃, a₃, b₃, hγ₃, ha₃, hb₃⟩ := (chronoLt_iff _ _ _).mp hqp
  obtain ⟨γ, hγ, -, -, hga, hgb, hgc⟩ := exists_isFutureCausalCurveOn_concat_mid
    hγ₂.isFutureCausalCurveOn hγ₃.isFutureCausalCurveOn (hb₂.trans ha₃.symm)
  have hq₁ : γ b₂ ∈ U₁ := hsc γ a₂ (b₂ + (b₃ - a₃)) a₂ b₂ (b₂ + (b₃ - a₃)) hγ le_rfl
    hγ₂.lt.le (by linarith [hγ₃.lt]) le_rfl (by rw [hga, ha₂]; exact mem_of_mem_nhds hV)
    (by rw [hgc, hb₃]; exact hpV)
  exact hdisj.le_bot ⟨by rwa [hgb, hb₂] at hq₁, hq₂⟩

/-- Every strongly causal boundaryless Hausdorff spacetime is distinguishing. -/
theorem IsStronglyCausal.isDistinguishing [T2Space X] [I.Boundaryless]
    {τ : TimeOrientation g} (hs : IsStronglyCausal τ) : IsDistinguishing τ := by
  refine ⟨isStronglyCausal_future_injective hs, fun x y hxy ↦ ?_⟩
  have hneg : chronoFuture (reverseTimeOrientation τ) x =
      chronoFuture (reverseTimeOrientation τ) y := Set.ext fun z ↦ by
    simpa only [mem_chronoFuture_iff, mem_chronoPast_iff,
      chronoLt_reverse_iff] using Set.ext_iff.mp hxy z
  exact isStronglyCausal_future_injective
    ((isStronglyCausal_reverseTimeOrientation_iff τ).mpr hs) hneg

private theorem exists_uniform_cone_coercivity [FiniteDimensional ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {T : E → E} {y₀ e₀ : E} {U_y : Set E}
    (hU_y : U_y ∈ 𝓝 y₀) (hB_cont : ContinuousAt B y₀) (hT_cont : ContinuousAt T y₀)
    (hT_y₀ : T y₀ = e₀) (hB_e₀ : B y₀ e₀ e₀ < 0)
    (hB_ortho : ∀ u : E, u ≠ 0 → B y₀ e₀ u = 0 → 0 < B y₀ u u) :
    ∃ (r c₀ : ℝ), 0 < r ∧ 0 < c₀ ∧ closedBall y₀ r ⊆ U_y ∧
      ∀ y ∈ closedBall y₀ r, ∀ z ∈ closedBall y₀ r, ∀ w : E,
        B y w w ≤ 0 → B y (T y) w ≤ 0 →
          c₀ * ‖w‖ ≤ -(B y₀ e₀ w) ∧ (c₀ / 2) * ‖w‖ ≤ -(B z (T z) w) := by
  have he₀_ne : e₀ ≠ 0 := by rintro rfl; simp only [map_zero, lt_self_iff_false] at hB_e₀
  let u₀ : E := ‖e₀‖⁻¹ • e₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)]
  let φ : E → ℝ := fun w ↦ -(B y₀ e₀ w)
  have hφ_cont : Continuous φ := (B y₀ e₀).continuous.neg
  have hBww_cont : Continuous (fun w : E ↦ B y₀ w w) :=
    ((B y₀).continuous.comp continuous_id).clm_apply continuous_id
  let C₀ : Set E := sphere (0 : E) 1 ∩ {w | B y₀ w w ≤ 0 ∧ B y₀ e₀ w ≤ 0}
  have hC₀_comp : IsCompact C₀ := (isCompact_sphere (0 : E) 1).inter_right
    ((isClosed_le hBww_cont continuous_const).inter
      (isClosed_le (B y₀ e₀).continuous continuous_const))
  have hu₀_mem : u₀ ∈ C₀ := ⟨mem_sphere_zero_iff_norm.mpr hu₀_norm, by
    dsimp only [u₀]; rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hB_e₀.le, by
    dsimp only [u₀]; rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hB_e₀.le⟩
  obtain ⟨w₁, hw₁_mem, hw₁⟩ := hC₀_comp.exists_isMinOn ⟨u₀, hu₀_mem⟩ hφ_cont.continuousOn
  have hw₁_pos : 0 < φ w₁ := hw₁_mem.2.2.lt_or_eq.elim (fun h ↦ neg_pos.mpr h) fun heq ↦ by
    have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
      have := mem_sphere_zero_iff_norm.mp hw₁_mem.1; rw [h, norm_zero] at this; norm_num at this
    linarith [hB_ortho w₁ hw₁_ne heq, hw₁_mem.2.1]
  let c₀ : ℝ := φ w₁ / 2; have hc₀_pos : 0 < c₀ := half_pos hw₁_pos
  let D : Set E := sphere (0 : E) 1 ∩ {w | φ w ≤ c₀}
  have hD_comp : IsCompact D :=
    (isCompact_sphere (0 : E) 1).inter_right (isClosed_le hφ_cont continuous_const)
  have hnu₀_mem : -u₀ ∈ D := ⟨by simpa [mem_sphere_zero_iff_norm] using hu₀_norm, by
    have hlt0 : φ (-u₀) < 0 := by
      simp only [φ, u₀, map_neg, neg_neg, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr he₀_ne)) hB_e₀
    exact hlt0.le.trans hc₀_pos.le⟩
  let ψ : E → ℝ := fun w ↦ max (B y₀ w w) (B y₀ e₀ w)
  obtain ⟨w₂, _, hw₂⟩ := hD_comp.exists_isMinOn ⟨-u₀, hnu₀_mem⟩
    (hBww_cont.max (B y₀ e₀).continuous).continuousOn
  let m : ℝ := ψ w₂
  have hm_pos : 0 < m := by
    by_contra hle; push Not at hle
    have h1' : φ w₁ ≤ φ w₂ := hw₁ ⟨‹w₂ ∈ D›.1, (le_max_left _ _).trans hle,
      (le_max_right _ _).trans hle⟩
    have h2' : φ w₂ ≤ φ w₁ / 2 := ‹w₂ ∈ D›.2
    linarith
  have h1 : {y | ‖B y - B y₀‖ < m / 2} ∈ 𝓝 y₀ :=
    nhds_clm2_norm_sub_lt hB_cont (half_pos hm_pos)
  have h2 : {y | ‖B y (T y) - B y₀ e₀‖ < min (m / 2) (c₀ / 2)} ∈ 𝓝 y₀ := by
    rw [← hT_y₀]
    exact nhds_norm_sub_lt (hB_cont.clm_apply hT_cont) (lt_min (half_pos hm_pos) (half_pos hc₀_pos))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_y (inter_mem h1 h2))
  let r : ℝ := r₁ / 2
  have hcb_sub : closedBall y₀ r ⊆ ball y₀ r₁ := closedBall_subset_ball (half_lt_self hr₁)
  refine ⟨r, c₀, half_pos hr₁, hc₀_pos, hcb_sub.trans fun _ h ↦ (hr₁_sub h).1,
    fun y hy z hz w hBw hBTw ↦ ?_⟩
  have hunit : ∀ u : E, ‖u‖ = 1 → B y u u ≤ 0 → B y (T y) u ≤ 0 → c₀ ≤ φ u := fun u hu hBu hBTu ↦ by
    by_contra hlt; push Not at hlt
    rcases le_max_iff.mp (hw₂ ⟨mem_sphere_zero_iff_norm.mpr hu, hlt.le⟩) with hm1 | hm2
    · have hB_bd : ‖B y - B y₀‖ < m / 2 := (hr₁_sub (hcb_sub hy)).2.1
      have hdiff : |(B y - B y₀) u u| ≤ ‖B y - B y₀‖ * (‖u‖ * ‖u‖) := by
        rw [← Real.norm_eq_abs, ← mul_assoc]; exact (B y - B y₀).le_opNorm₂ u u
      rw [hu, mul_one, mul_one] at hdiff
      have hsub : (B y - B y₀) u u = B y u u - B y₀ u u := by simp only [sub_apply]
      linarith [(abs_le.mp hdiff).1]
    · have hBT_bd : ‖B y (T y) - B y₀ e₀‖ < m / 2 :=
        lt_of_lt_of_le (hr₁_sub (hcb_sub hy)).2.2 (min_le_left _ _)
      have hdiff : |(B y₀ e₀ - B y (T y)) u| ≤ ‖B y₀ e₀ - B y (T y)‖ * ‖u‖ := by
        rw [← Real.norm_eq_abs]; exact (B y₀ e₀ - B y (T y)).le_opNorm u
      rw [hu, mul_one, norm_sub_rev] at hdiff
      have hsub : (B y₀ e₀ - B y (T y)) u = B y₀ e₀ u - B y (T y) u := by simp only [sub_apply]
      linarith [(abs_le.mp hdiff).2]
  have hmain : c₀ * ‖w‖ ≤ -(B y₀ e₀ w) := by
    by_cases hw0 : w = 0
    · subst hw0; simp
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : E := ‖w‖⁻¹ • w
    have hu_n : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hcu := hunit u hu_n (by
      dsimp only [u]; rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hBw) (by
      dsimp only [u]; rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw_pos.le) hBTw)
    simp only [φ, u, map_smul, smul_eq_mul, ← mul_neg] at hcu
    exact mul_comm c₀ ‖w‖ ▸ (le_inv_mul_iff₀ hw_pos).mp hcu
  have hz_bd : ‖B z (T z) - B y₀ e₀‖ < c₀ / 2 :=
    lt_of_lt_of_le (hr₁_sub (hcb_sub hz)).2.2 (min_le_right _ _)
  have hdiff : |(B z (T z) - B y₀ e₀) w| ≤ ‖B z (T z) - B y₀ e₀‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs]; exact (B z (T z) - B y₀ e₀).le_opNorm w
  have hsub : (B z (T z) - B y₀ e₀) w = B z (T z) w - B y₀ e₀ w := by simp only [sub_apply]
  have hmul : ‖B z (T z) - B y₀ e₀‖ * ‖w‖ ≤ (c₀ / 2) * ‖w‖ :=
    mul_le_mul_of_nonneg_right hz_bd.le (norm_nonneg w)
  exact ⟨hmain, by linarith [(abs_le.mp hdiff).2]⟩

private theorem exists_strictMono_inv_Icc {α : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn α (Icc a b)) (hmono : StrictMonoOn α (Icc a b))
    (ha : α a = 0) (hb : α b = 1) :
    ∃ τ : ℝ → ℝ, τ 0 = a ∧ τ 1 = b ∧ StrictMonoOn τ (Icc 0 1) ∧ ContinuousOn τ (Icc 0 1) ∧
      MapsTo τ (Icc 0 1) (Icc a b) ∧ (∀ s ∈ Icc 0 1, α (τ s) = s) := by
  let τ : ℝ → ℝ := fun s ↦ sInf {t ∈ Icc a b | s ≤ α t}
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc a b ∧ α (τ s) = s := fun s hs ↦ by
    have hbdd : BddBelow {t ∈ Icc a b | s ≤ α t} := ⟨a, fun _ ht ↦ ht.1.1⟩
    have hτ_mem := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨b, right_mem_Icc.mpr hab.le, by simpa [hb] using hs.2⟩ hbdd
    obtain ⟨t, ht, hαt⟩ := intermediate_value_Icc hab.le hcont (by rw [ha, hb]; exact hs)
    exact ⟨hτ_mem.1, le_antisymm ((hmono.monotoneOn hτ_mem.1 ht
      (csInf_le hbdd ⟨ht, hαt.ge⟩)).trans hαt.le) hτ_mem.2⟩
  have hmono_τ : StrictMonoOn τ (Icc 0 1) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    by_contra hle; push Not at hle
    have hle' := hmono.monotoneOn (hmem s₂ hs₂).1 (hmem s₁ hs₁).1 hle
    rw [(hmem s₁ hs₁).2, (hmem s₂ hs₂).2] at hle'; linarith
  have hcont_τ : ContinuousOn τ (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]; intro F hF
    refine ⟨α '' (Icc a b ∩ F), (isCompact_Icc.inter_right hF |>.image_of_continuousOn
      (hcont.mono inter_subset_left)).isClosed, Set.ext fun s ↦ ?_⟩
    simp only [mem_inter_iff, mem_preimage, mem_image]
    exact ⟨fun ⟨hsF, hs01⟩ ↦ ⟨⟨τ s, ⟨(hmem s hs01).1, hsF⟩, (hmem s hs01).2⟩, hs01⟩,
      fun ⟨⟨t, ⟨ht, htF⟩, heq⟩, hs01⟩ ↦ ⟨by
        rwa [show τ s = t from
          hmono.injOn (hmem s hs01).1 ht ((hmem s hs01).2.trans heq.symm)], hs01⟩⟩
  refine ⟨τ, hmono.injOn (hmem 0 ⟨le_rfl, zero_le_one⟩).1 (left_mem_Icc.mpr hab.le)
      ((hmem 0 ⟨le_rfl, zero_le_one⟩).2.trans ha.symm),
    hmono.injOn (hmem 1 ⟨zero_le_one, le_rfl⟩).1 (right_mem_Icc.mpr hab.le)
      ((hmem 1 ⟨zero_le_one, le_rfl⟩).2.trans hb.symm),
    hmono_τ, hcont_τ, fun s hs ↦ (hmem s hs).1, fun s hs ↦ (hmem s hs).2⟩

private theorem widened_lorentzCone_convex_closed
    {B₀ : E →L[ℝ] E →L[ℝ] ℝ} {e₁ : E}
    (hB_ortho : ∀ u : E, u ≠ 0 → B₀ e₁ u = 0 → 0 < B₀ u u)
    (hB_symm : ∀ u v : E, B₀ u v = B₀ v u) (ε : ℝ) :
    let K : Set E := {w | B₀ w w ≤ ε * (B₀ e₁ w) ^ 2 ∧ B₀ e₁ w ≤ 0}
    Convex ℝ K ∧ IsClosed K := by
  intro K
  have hBww : Continuous (fun w : E ↦ B₀ w w) :=
    (B₀.continuous.comp continuous_id).clm_apply continuous_id
  refine ⟨fun w₁ hw₁ w₂ hw₂ c₁ c₂ hc₁ hc₂ _ ↦ ?_,
    (isClosed_le hBww (continuous_const.mul ((B₀ e₁).continuous.pow 2))).inter
      (isClosed_le (B₀ e₁).continuous continuous_const)⟩
  dsimp only [K, mem_ofPred_eq] at hw₁ hw₂ ⊢
  let α₁ : ℝ := -(B₀ e₁ w₁); let α₂ : ℝ := -(B₀ e₁ w₂)
  have hα₁ : 0 ≤ α₁ := neg_nonneg.mpr hw₁.2; have hα₂ : 0 ≤ α₂ := neg_nonneg.mpr hw₂.2
  have hlin : B₀ e₁ (c₁ • w₁ + c₂ • w₂) = -(c₁ * α₁ + c₂ * α₂) := by
    simp only [map_add, map_smul, smul_eq_mul, α₁, α₂]; ring
  refine ⟨?_, by rw [hlin]; nlinarith⟩
  have h_zero : ∀ w : E, B₀ w w ≤ ε * (B₀ e₁ w) ^ 2 → B₀ e₁ w = 0 → w = 0 := fun w hw h0 ↦ by
    by_contra hne; have := hB_ortho w hne h0; rw [h0] at hw; nlinarith
  rcases hα₁.eq_or_lt with h1 | h1_pos
  · rw [h_zero w₁ hw₁.1 (by linarith), smul_zero, zero_add]
    simp only [map_smul, smul_apply, smul_eq_mul, mul_pow]
    have := hw₂.1; nlinarith [mul_nonneg hc₂ hc₂]
  rcases hα₂.eq_or_lt with h2 | h2_pos
  · rw [h_zero w₂ hw₂.1 (by linarith), smul_zero, add_zero]
    simp only [map_smul, smul_apply, smul_eq_mul, mul_pow]
    have := hw₁.1; nlinarith [mul_nonneg hc₁ hc₁]
  have hu_nn : 0 ≤ B₀ (α₂ • w₁ - α₁ • w₂) (α₂ • w₁ - α₁ • w₂) := by
    by_cases hu0 : α₂ • w₁ - α₁ • w₂ = 0
    · simp [hu0]
    · exact (hB_ortho _ hu0 (by simp only [map_sub, map_smul, smul_eq_mul, α₁, α₂]; ring)).le
  have hexp_u : B₀ (α₂ • w₁ - α₁ • w₂) (α₂ • w₁ - α₁ • w₂) =
      α₂ ^ 2 * B₀ w₁ w₁ - 2 * α₁ * α₂ * B₀ w₁ w₂ + α₁ ^ 2 * B₀ w₂ w₂ := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hB_symm w₂ w₁]; ring
  have hexp_w : B₀ (c₁ • w₁ + c₂ • w₂) (c₁ • w₁ + c₂ • w₂) =
      c₁ ^ 2 * B₀ w₁ w₁ + 2 * c₁ * c₂ * B₀ w₁ w₂ + c₂ ^ 2 * B₀ w₂ w₂ := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB_symm w₂ w₁]; ring
  have hB₁₁ : B₀ w₁ w₁ ≤ ε * α₁ ^ 2 := by simpa [α₁] using hw₁.1
  have hB₂₂ : B₀ w₂ w₂ ≤ ε * α₂ ^ 2 := by simpa [α₂] using hw₂.1
  have hstep1 : α₁ * α₂ * B₀ (c₁ • w₁ + c₂ • w₂) (c₁ • w₁ + c₂ • w₂) ≤
      (c₁ * α₁ + c₂ * α₂) * (c₁ * α₂ * B₀ w₁ w₁ + c₂ * α₁ * B₀ w₂ w₂) := by
    have hnn := mul_nonneg (mul_nonneg hc₁ hc₂) (hexp_u ▸ hu_nn)
    rw [hexp_w]; linarith
  have hstep2 : (c₁ * α₁ + c₂ * α₂) * (c₁ * α₂ * B₀ w₁ w₁ + c₂ * α₁ * B₀ w₂ w₂) ≤
      α₁ * α₂ * (ε * (B₀ e₁ (c₁ • w₁ + c₂ • w₂)) ^ 2) := by
    rw [hlin]
    calc (c₁ * α₁ + c₂ * α₂) * (c₁ * α₂ * B₀ w₁ w₁ + c₂ * α₁ * B₀ w₂ w₂)
        ≤ (c₁ * α₁ + c₂ * α₂) * (c₁ * α₂ * (ε * α₁ ^ 2) + c₂ * α₁ * (ε * α₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB₁₁ (by positivity))
            (mul_le_mul_of_nonneg_left hB₂₂ (by positivity))) (by positivity)
      _ = α₁ * α₂ * (ε * (-(c₁ * α₁ + c₂ * α₂)) ^ 2) := by ring
  exact le_of_mul_le_mul_left (hstep1.trans hstep2) (mul_pos h1_pos h2_pos)


/-- Any time-oriented boundaryless Hausdorff Lorentzian manifold admitting a continuous time
function is strongly causal. -/
theorem IsTimeFunction.isStronglyCausal [T2Space X] [FiniteDimensional ℝ E] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {f : X → ℝ} (hf : IsTimeFunction τ f) : IsStronglyCausal τ := by
  intro x U hU; by_contra hno
  let e := extChartAt I x; let triv := trivializationAt E (TangentSpace I) x
  let B := g.chartMetric x; let y₀ : E := e x
  let T : E → E := fun y ↦ (triv ⟨e.symm y, τ (e.symm y)⟩).2; let e₀ : E := T y₀
  have hp₀ : e.symm y₀ = x := e.left_inv (mem_extChartAt_source x)
  have hm₀ : y₀ ∈ e.target := mem_of_mem_nhds (extChartAt_target_mem_nhds (I := I) x)
  have hsymm_cont : ContinuousAt e.symm y₀ :=
    ((contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds (I := I) x)).continuousAt
  have hU_y : e.target ∩ e.symm ⁻¹' interior U ∈ 𝓝 y₀ := inter_mem
    (extChartAt_target_mem_nhds (I := I) x)
    (hsymm_cont.preimage_mem_nhds (by rw [hp₀]; exact interior_mem_nhds.mpr hU))
  have hB_cont : ContinuousAt B y₀ := (g.contDiffAt_chartMetric (mem_extChartAt_source x)
    (by rw [I.range_eq_univ, interior_univ]; trivial)).continuousAt
  have hT_cont : ContinuousAt T y₀ := by
    have h2 := ((FiberBundle.continuousAt_totalSpace E _).mp
      (τ.contMDiff.continuous.continuousAt.comp hsymm_cont)).2
    dsimp only [Function.comp_apply] at h2; rwa [hp₀] at h2
  have h_ortho : ∀ y ∈ e.target, ∀ u : E, u ≠ 0 → B y (T y) u = 0 → 0 < B y u u := by
    intro y hy u hu0 h0
    have hy_src : e.symm y ∈ triv.baseSet := by
      simpa only [triv, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        e.map_target hy
    have hT_eq : triv.symm (e.symm y) (T y) = τ (e.symm y) :=
      triv.symm_apply_apply_mk hy_src (τ (e.symm y))
    have hu_ne : triv.symm (e.symm y) u ≠ 0 := by
      rw [← Bundle.Trivialization.continuousLinearEquivAt_symm_apply ℝ triv _ hy_src]
      exact (triv.continuousLinearEquivAt ℝ (e.symm y) hy_src).symm.map_eq_zero_iff.not.mpr hu0
    dsimp only [B] at h0 ⊢; rw [g.chartMetric_apply hy] at h0 ⊢; rw [hT_eq] at h0
    exact hg.pos_of_ortho_timelike (τ.timelike (e.symm y)) h0 hu_ne
  have hB_symm : ∀ y ∈ e.target, ∀ u v : E, B y u v = B y v u := fun y hy u v ↦ by
    dsimp only [B]; rw [g.chartMetric_apply hy, g.chartMetric_apply hy]; exact g.apply_comm _ _ _
  have hB_e₀ : B y₀ e₀ e₀ < 0 := by
    have hT0 : triv.symm x e₀ = τ x := by
      change triv.symm x (triv ⟨e.symm y₀, τ (e.symm y₀)⟩).2 = τ x
      rw [hp₀]; exact triv.symm_apply_apply_mk (FiberBundle.mem_baseSet_trivializationAt' x) (τ x)
    dsimp only [B]; rw [g.chartMetric_apply hm₀, hp₀, hT0]; exact τ.timelike x
  obtain ⟨r, c₀, hr, hc₀, hcb_sub, hcoerc⟩ := exists_uniform_cone_coercivity hU_y hB_cont
    hT_cont rfl hB_e₀ (h_ortho y₀ hm₀)
  let W : Set X := e.source ∩ e ⁻¹' ball y₀ r
  have hW_open : IsOpen W :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  have hW_U : W ⊆ U := fun q ⟨hq_src, hq_b⟩ ↦ by
    have := (hcb_sub (ball_subset_closedBall hq_b)).2
    rw [mem_preimage, e.left_inv hq_src] at this; exact interior_subset this
  have hexit : ∀ k : ℕ, ∃ (γ : ℝ → X) (a b t_out : ℝ), IsFutureCausalCurveOn τ γ a b ∧
      a < t_out ∧ t_out < b ∧ γ a ∈ e.source ∧ e (γ a) ∈ ball y₀ (r / (k + 2)) ∧
      γ b ∈ e.source ∧ e (γ b) ∈ ball y₀ (r / (k + 2)) ∧ γ t_out ∉ W := fun k ↦ by
    let Vk : Set X := e.source ∩ e ⁻¹' ball y₀ (r / (k + 2))
    have hVk_open : IsOpen Vk :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
    have hVk_sub : Vk ⊆ U := (inter_subset_inter_right _ (preimage_mono
      (Metric.ball_subset_ball (div_le_self hr.le (by linarith))))).trans hW_U
    have hVk_nhds : Vk ∈ 𝓝 x := hVk_open.mem_nhds ⟨mem_extChartAt_source x, by
      simpa only [mem_preimage, y₀, mem_ball, dist_self] using div_pos hr (by positivity)⟩
    have hfail : ¬ (∀ (γ : ℝ → X) (a b t₁ t₂ t₃ : ℝ), IsFutureCausalCurveOn τ γ a b →
        a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ b → γ t₁ ∈ Vk → γ t₃ ∈ Vk → γ t₂ ∈ U) :=
      fun h ↦ hno ⟨Vk, hVk_nhds, hVk_sub, h⟩
    push Not at hfail
    obtain ⟨γ, a, b, t₁, t₂, t₃, hγ, ha1, h12, h23, h3b, hv1, hv3, hnU⟩ := hfail
    have ht₂_nW : γ t₂ ∉ W := fun h ↦ hnU (hW_U h)
    have h12_lt : t₁ < t₂ := lt_of_le_of_ne h12 fun h ↦
      ht₂_nW ⟨h ▸ hv1.1, Metric.ball_subset_ball (div_le_self hr.le (by linarith)) (h ▸ hv1.2)⟩
    have h23_lt : t₂ < t₃ := lt_of_le_of_ne h23 fun h ↦
      ht₂_nW ⟨h.symm ▸ hv3.1,
        Metric.ball_subset_ball (div_le_self hr.le (by linarith)) (h.symm ▸ hv3.2)⟩
    exact ⟨γ, t₁, t₃, t₂, hγ.mono ha1 (h12_lt.trans h23_lt) h3b, h12_lt, h23_lt,
      hv1.1, hv1.2, hv3.1, hv3.2, ht₂_nW⟩
  choose γ_k a_k b_k t_out_k hγ_k hat_k htb_k ha_src ha_b hb_src hb_b htout_nW using hexit
  let K_X : Set X := e.symm '' closedBall y₀ r
  have hK_X_closed : IsClosed K_X := ((isCompact_closedBall y₀ r).image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.mono
      fun _ hy ↦ (hcb_sub hy).1)).isClosed
  let s_k : ℕ → ℝ := fun k ↦ sInf {t ∈ Icc (a_k k) (b_k k) | γ_k k t ∉ W}
  have hs_props : ∀ k, a_k k < s_k k ∧ s_k k < b_k k ∧
      MapsTo (γ_k k) (Icc (a_k k) (s_k k)) e.source ∧
      MapsTo (e ∘ γ_k k) (Icc (a_k k) (s_k k)) (closedBall y₀ r) ∧
      e (γ_k k (s_k k)) ∈ sphere y₀ r := fun k ↦ by
    let S : Set ℝ := {t ∈ Icc (a_k k) (b_k k) | γ_k k t ∉ W}
    have hS_closed : IsClosed S := ((hγ_k k).continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc hW_open.isClosed_compl
    have hS_bdd : BddBelow S := ⟨a_k k, fun _ ht ↦ ht.1.1⟩
    have hs_mem := hS_closed.csInf_mem ⟨t_out_k k, ⟨(hat_k k).le, (htb_k k).le⟩, htout_nW k⟩
      hS_bdd
    have hs_gt : a_k k < s_k k := lt_of_le_of_ne hs_mem.1.1 fun h ↦ hs_mem.2
      (show γ_k k (s_k k) ∈ W from
        h ▸ ⟨ha_src k, Metric.ball_subset_ball (div_le_self hr.le (by linarith)) (ha_b k)⟩)
    have hs_lt : s_k k < b_k k := lt_of_le_of_ne hs_mem.1.2 fun h ↦ hs_mem.2
      (show γ_k k (s_k k) ∈ W from
        h ▸ ⟨hb_src k, Metric.ball_subset_ball (div_le_self hr.le (by linarith)) (hb_b k)⟩)
    have hIco_W : ∀ t ∈ Ico (a_k k) (s_k k), γ_k k t ∈ W := fun t ht ↦ by
      by_contra hnW; exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hs_mem.1.2⟩, hnW⟩)
    have hs_KX : γ_k k (s_k k) ∈ K_X := hK_X_closed.mem_of_tendsto
      (((hγ_k k).continuousOn (s_k k) hs_mem.1).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT hs_gt)
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs_mem.1.2)))))
      (Filter.eventually_of_mem (Ico_mem_nhdsLT hs_gt) fun t ht ↦
        ⟨e (γ_k k t), ball_subset_closedBall (hIco_W t ht).2, e.left_inv (hIco_W t ht).1⟩)
    obtain ⟨ys, hys_cb, hys_eq⟩ := hs_KX
    have hs_src : γ_k k (s_k k) ∈ e.source := hys_eq ▸ e.map_target (hcb_sub hys_cb).1
    have hes_eq : e (γ_k k (s_k k)) = ys := by rw [← hys_eq, e.right_inv (hcb_sub hys_cb).1]
    refine ⟨hs_gt, hs_lt, fun t ht ↦ ht.2.eq_or_lt.elim (· ▸ hs_src) fun hlt ↦
        (hIco_W t ⟨ht.1, hlt⟩).1,
      fun t ht ↦ ht.2.eq_or_lt.elim (fun h ↦ by dsimp only [Function.comp_apply]; rwa [h, hes_eq])
        fun hlt ↦ ball_subset_closedBall (hIco_W t ⟨ht.1, hlt⟩).2, ?_⟩
    have hnb : e (γ_k k (s_k k)) ∉ ball y₀ r := fun hb ↦ hs_mem.2 ⟨hs_src, hb⟩
    rw [mem_sphere_iff_norm, ← dist_eq_norm]; rw [mem_ball] at hnb
    exact le_antisymm (by rwa [hes_eq]) (le_of_not_gt hnb)
  let L : E →L[ℝ] ℝ := -(B y₀ e₀)
  let h_k : ℕ → ℝ → ℝ := fun k t ↦ L (e (γ_k k t) - e (γ_k k (a_k k)))
  have hh_bounds : ∀ k u v, a_k k ≤ u → u < v → v ≤ s_k k →
      c₀ * ‖e (γ_k k v) - e (γ_k k u)‖ ≤ h_k k v - h_k k u ∧ 0 < h_k k v - h_k k u := by
    intro k u v hu huv hv
    obtain ⟨has, hsb, hm_src, hm_cb, _⟩ := hs_props k
    refine ((hγ_k k).mono le_rfl has hsb.le).induction_on (P := fun p q ↦ a_k k ≤ p → q ≤ s_k k →
        ∀ u v, p ≤ u → u < v → v ≤ q →
          c₀ * ‖e (γ_k k v) - e (γ_k k u)‖ ≤ L (e (γ_k k v) - e (γ_k k u)) ∧
            0 < L (e (γ_k k v) - e (γ_k k u)))
      (fun p q hpq hsm hvel hp_ak hq_sk u v hpu huv hvq ↦ ?_)
      (fun p m q hpm hmq ih₁ ih₂ hp_ak hq_sk u v hpu huv hvq ↦ ?_)
      le_rfl le_rfl u v hu huv hv
      |>.imp (fun h ↦ by simpa only [h_k, ← map_sub, sub_sub_sub_cancel_right] using h)
        (fun h ↦ by simpa only [h_k, ← map_sub, sub_sub_sub_cancel_right] using h)
    · have hpq_src : MapsTo (γ_k k) (Icc p q) e.source :=
        fun t ht ↦ hm_src ⟨hp_ak.trans ht.1, ht.2.trans hq_sk⟩
      let φ : ℝ → E := e ∘ γ_k k; let w : ℝ → E := derivWithin φ (Icc p q)
      have hφ_sm : ContDiffOn ℝ ∞ φ (Icc p q) := ((contMDiffOn_extChartAt (x := x)).comp hsm
        fun s hs ↦ by rw [← extChartAt_source (I := I) x]; exact hpq_src hs).contDiffOn
      have hw_cont : ContinuousOn w (Icc p q) :=
        hφ_sm.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) (by simp)
      have hw_coerc : ∀ t ∈ Icc p q, c₀ * ‖w t‖ ≤ L (w t) ∧ 0 < L (w t) := fun t ht ↦ by
        obtain ⟨hB1, hB2⟩ := chart_velocity_cone x hpq hsm hvel hpq_src t ht
        dsimp only [φ, w, T, triv, e] at hB1 hB2 ⊢
        have hc := (hcoerc (φ t) (hm_cb ⟨hp_ak.trans ht.1, ht.2.trans hq_sk⟩)
          y₀ (mem_closedBall_self hr.le) (w t) hB1 hB2.le).1
        have hw_ne : w t ≠ 0 := fun h0 ↦ by
          have h0' : derivWithin (e ∘ γ_k k) (Icc p q) t = 0 := h0
          rw [h0', map_zero] at hB2; exact lt_irrefl 0 hB2
        exact ⟨hc, lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hw_ne)) hc⟩
      have hint_w : IntervalIntegrable w volume u v :=
        (hw_cont.mono (Icc_subset_Icc hpu hvq)).intervalIntegrable_of_Icc huv.le
      have hftc : ∫ t in u..v, w t = φ v - φ u := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (hφ_sm.continuousOn.mono (by rw [uIcc_of_le huv.le]; exact Icc_subset_Icc hpu hvq))
        (fun t ht ↦ by
          rw [min_eq_left huv.le, max_eq_right huv.le] at ht
          exact ((hφ_sm.differentiableOn (by simp) t ⟨hpu.trans ht.1.le,
            (lt_of_lt_of_le ht.2 hvq).le⟩ |>.hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds (hpu.trans_lt ht.1) (lt_of_lt_of_le ht.2 hvq))).hasDerivWithinAt)
        hint_w
      have hint_L : ∫ t in u..v, L (w t) = L (φ v - φ u) := by
        rw [L.intervalIntegral_comp_comm hint_w, hftc]
      refine ⟨?_, ?_⟩
      · calc c₀ * ‖φ v - φ u‖ = c₀ * ‖∫ t in u..v, w t‖ := by rw [hftc]
          _ ≤ c₀ * ∫ t in u..v, ‖w t‖ := mul_le_mul_of_nonneg_left
              (intervalIntegral.norm_integral_le_integral_norm huv.le) hc₀.le
          _ = ∫ t in u..v, c₀ * ‖w t‖ := (intervalIntegral.integral_const_mul c₀ _).symm
          _ ≤ ∫ t in u..v, L (w t) := intervalIntegral.integral_mono_on huv.le
              ((hint_w.norm).const_mul c₀) (((L.continuous.comp_continuousOn hw_cont).mono
                (Icc_subset_Icc hpu hvq)).intervalIntegrable_of_Icc huv.le)
              fun t ht ↦ (hw_coerc t (Icc_subset_Icc hpu hvq ht)).1
          _ = L (φ v - φ u) := hint_L
      · change 0 < L (φ v - φ u); rw [← hint_L]
        exact intervalIntegral.integral_pos huv
          ((L.continuous.comp_continuousOn hw_cont).mono (Icc_subset_Icc hpu hvq))
          (fun t ht ↦ (hw_coerc t (Icc_subset_Icc hpu hvq (Ioc_subset_Icc_self ht))).2.le)
          ⟨u, left_mem_Icc.mpr huv.le, (hw_coerc u ⟨hpu, huv.le.trans hvq⟩).2⟩
    · rcases le_or_gt v m with hvm | hmv; · exact ih₁ hp_ak (hmq.le.trans hq_sk) u v hpu huv hvm
      rcases le_or_gt m u with hmu | hum; · exact ih₂ (hp_ak.trans hpm.le) hq_sk u v hmu huv hvq
      have h1 := ih₁ hp_ak (hmq.le.trans hq_sk) u m hpu hum le_rfl
      have h2 := ih₂ (hp_ak.trans hpm.le) hq_sk m v le_rfl hmv hvq
      have htri : ‖e (γ_k k v) - e (γ_k k u)‖ ≤
          ‖e (γ_k k v) - e (γ_k k m)‖ + ‖e (γ_k k m) - e (γ_k k u)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (e (γ_k k v) - e (γ_k k m))
          (e (γ_k k m) - e (γ_k k u))
      have hL_eq : L (e (γ_k k v) - e (γ_k k u)) =
          L (e (γ_k k v) - e (γ_k k m)) + L (e (γ_k k m) - e (γ_k k u)) := by
        rw [← map_add, sub_add_sub_cancel]
      exact ⟨by nlinarith [hc₀], by linarith⟩
  let T_k : ℕ → ℝ := fun k ↦ h_k k (s_k k)
  have hT_bounds : ∀ k, c₀ * (r / 2) ≤ T_k k ∧ T_k k ≤ ‖L‖ * (2 * r) := fun k ↦ by
    obtain ⟨has, _, _, hm_cb, hs_sph⟩ := hs_props k
    have h1 := (hh_bounds k (a_k k) (s_k k) le_rfl has le_rfl).1
    have hha : h_k k (a_k k) = 0 := by simp [h_k]
    rw [hha, sub_zero] at h1
    have hs_dist : dist (e (γ_k k (s_k k))) y₀ = r := hs_sph
    have ha_dist : dist (e (γ_k k (a_k k))) y₀ < r / 2 :=
      (ha_b k).trans_le (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
    have hnorm_lb : r / 2 ≤ ‖e (γ_k k (s_k k)) - e (γ_k k (a_k k))‖ := by
      have := dist_triangle (e (γ_k k (s_k k))) (e (γ_k k (a_k k))) y₀
      rw [← dist_eq_norm]; linarith
    have hnorm_ub : ‖e (γ_k k (s_k k)) - e (γ_k k (a_k k))‖ ≤ 2 * r := by
      have := dist_triangle_right (e (γ_k k (s_k k))) (e (γ_k k (a_k k))) y₀
      have hsc := hm_cb (right_mem_Icc.mpr has.le)
      have hac := hm_cb (left_mem_Icc.mpr has.le)
      rw [dist_eq_norm] at this; rw [mem_closedBall] at hsc hac; linarith
    exact ⟨(mul_le_mul_of_nonneg_left hnorm_lb hc₀.le).trans h1,
      (le_trans (le_abs_self _) (L.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_left hnorm_ub (norm_nonneg L))⟩
  let α_k : ℕ → ℝ → ℝ := fun k t ↦ h_k k t / T_k k
  have hα_inv : ∀ k, ∃ τk : ℝ → ℝ, τk 0 = a_k k ∧ τk 1 = s_k k ∧
      StrictMonoOn τk (Icc 0 1) ∧ ContinuousOn τk (Icc 0 1) ∧
      MapsTo τk (Icc 0 1) (Icc (a_k k) (s_k k)) ∧ (∀ s ∈ Icc 0 1, α_k k (τk s) = s) := fun k ↦ by
    have hTk_pos : 0 < T_k k := lt_of_lt_of_le (mul_pos hc₀ (half_pos hr)) (hT_bounds k).1
    have hcont : ContinuousOn (α_k k) (Icc (a_k k) (s_k k)) :=
      (L.continuous.comp_continuousOn (((continuousOn_extChartAt x).comp
        (((hγ_k k).continuousOn).mono (Icc_subset_Icc_right (hs_props k).2.1.le))
        (hs_props k).2.2.1).sub continuousOn_const)).div_const _
    exact exists_strictMono_inv_Icc (hs_props k).1 hcont (fun u hu v hv huv ↦
      div_lt_div_of_pos_right (by linarith [(hh_bounds k u v hu.1 huv hv.2).2]) hTk_pos)
      (by simp [α_k, h_k]) (div_self hTk_pos.ne')
  choose τ_k hτ_0 hτ_1 hτ_mono hτ_cont hτ_maps hα_inv_eq using hα_inv
  let ψ_k : ℕ → ℝ → E := fun k s ↦ e (γ_k k (τ_k k s))
  let C_L : ℝ≥0 := ⟨(2 * ‖L‖ * r) / c₀, by positivity⟩
  have hψ_lip : ∀ k, LipschitzOnWith C_L (ψ_k k) (Icc 0 1) := fun k ↦
    lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ by
      wlog huv : u ≤ v generalizing u v
      · simpa only [dist_comm] using this v hv u hu (le_of_not_ge huv)
      rcases huv.eq_or_lt with rfl | hlt; · simp
      have h1 := (hh_bounds k (τ_k k u) (τ_k k v) (hτ_maps k hu).1 (hτ_mono k hu hv hlt)
        (hτ_maps k hv).2).1
      have hTk_pos : 0 < T_k k := lt_of_lt_of_le (mul_pos hc₀ (half_pos hr)) (hT_bounds k).1
      have hdiff : h_k k (τ_k k v) - h_k k (τ_k k u) = T_k k * (v - u) := by
        have hv1 := hα_inv_eq k v hv; have hu1 := hα_inv_eq k u hu
        dsimp only [α_k] at hv1 hu1; rw [div_eq_iff hTk_pos.ne'] at hv1 hu1; linarith
      have hle := (hdiff ▸ h1).trans
        (mul_le_mul_of_nonneg_right (hT_bounds k).2 (sub_nonneg.mpr huv))
      rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      change ‖ψ_k k v - ψ_k k u‖ ≤ ((2 * ‖L‖ * r) / c₀) * (v - u)
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
  have hψ_L_lb : ∀ k u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      (c₀ * (r / 2)) * (v - u) ≤ L (ψ_k k v - ψ_k k u) := fun k u v hu hv huv ↦ by
    have hTk_pos : 0 < T_k k := lt_of_lt_of_le (mul_pos hc₀ (half_pos hr)) (hT_bounds k).1
    have hv1 := hα_inv_eq k v hv; have hu1 := hα_inv_eq k u hu
    dsimp only [α_k] at hv1 hu1; rw [div_eq_iff hTk_pos.ne'] at hv1 hu1
    have hL_eq : L (ψ_k k v - ψ_k k u) = T_k k * (v - u) := by
      have : L (ψ_k k v - ψ_k k u) = h_k k (τ_k k v) - h_k k (τ_k k u) := by
        simp only [h_k, ψ_k, ← map_sub, sub_sub_sub_cancel_right]
      linarith
    rw [hL_eq]; exact mul_le_mul_of_nonneg_right (hT_bounds k).1 (sub_nonneg.mpr huv)
  obtain ⟨m, hm_strict, u_lim, hu_tend, hu_lip⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le
    (T := Icc (0 : ℝ) 1) (X := E) (l := 𝓝) (fun _ _ _ _ hv hw ↦ (hv.edist hw).liminf_eq.ge)
    (v := fun k (s : Icc (0 : ℝ) 1) ↦ ψ_k k s.val) (K := fun _ ↦ closedBall y₀ r)
    (fun k s ↦ (hs_props k).2.2.2.1 (hτ_maps k s.property))
    (fun _ _ hw ↦ (isCompact_closedBall y₀ r).isSeqCompact hw |>.imp fun _ ⟨_, ψ', hψ', ht⟩ ↦
      ⟨ψ', hψ', ht⟩)
    (fun s t ↦ Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun k ↦ (hψ_lip k s.property t.property)))
    (fun t ↦ by
      have hed : Tendsto (fun s : Icc (0 : ℝ) 1 ↦ edist (t : ℝ) (s : ℝ)) (𝓝 t) (𝓝 0) := by
        simpa only [edist_self] using
          (continuousAt_const (x := t) (y := (t : ℝ))).edist continuousAt_subtypeVal
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hed (Or.inr ENNReal.coe_ne_top))
  let ψ : ℝ → E := fun s ↦ u_lim (Set.projIcc 0 1 zero_le_one s)
  have hψ_tend : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ ψ_k (m n) s) atTop (𝓝 (ψ s)) :=
    fun s hs ↦ by simpa only [ψ, Set.projIcc_of_mem zero_le_one hs] using hu_tend ⟨s, hs⟩
  have hψ_lip_lim : LipschitzOnWith C_L ψ (Icc 0 1) := fun s hs t ht ↦ by
    simpa only [ψ, Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht] using
      hu_lip ⟨s, hs⟩ ⟨t, ht⟩
  have hψ_cb : MapsTo ψ (Icc 0 1) (closedBall y₀ r) := fun s hs ↦
    isClosed_closedBall.mem_of_tendsto (hψ_tend s hs)
      (Filter.Eventually.of_forall fun n ↦ (hs_props (m n)).2.2.2.1 (hτ_maps (m n) hs))
  have hm_tend_y₀ : ∀ f : ℕ → E, (∀ k, dist (f k) y₀ < r / (k + 2)) →
      Tendsto (fun n ↦ f (m n)) atTop (𝓝 y₀) := fun f hf ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
    refine ⟨N, fun n hn ↦ (hf (m n)).trans_le ((div_le_iff₀ (by positivity)).mpr ?_)⟩
    have : (N : ℝ) ≤ m n := Nat.cast_le.mpr (hn.trans (hm_strict.id_le n))
    nlinarith [(div_lt_iff₀ hε).mp hN]
  have hψ_0 : ψ 0 = y₀ := tendsto_nhds_unique (hψ_tend 0 ⟨le_rfl, zero_le_one⟩)
    (hm_tend_y₀ (fun k ↦ ψ_k k 0) fun k ↦ by simpa only [ψ_k, hτ_0, Metric.mem_ball] using ha_b k)
  have hψ_1_sph : ψ 1 ∈ sphere y₀ r := by
    have h1_eq : ∀ n, dist (ψ_k (m n) 1) y₀ = r := fun n ↦ by
      simpa only [ψ_k, hτ_1, Metric.mem_sphere] using (hs_props (m n)).2.2.2.2
    have hdt := (hψ_tend 1 ⟨zero_le_one, le_rfl⟩).dist (tendsto_const_nhds (x := y₀))
    simp_rw [h1_eq] at hdt
    exact tendsto_nhds_unique hdt tendsto_const_nhds
  have hψ_L_lb' : ∀ u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      (c₀ * (r / 2)) * (v - u) ≤ L (ψ v - ψ u) := fun u v hu hv huv ↦
    ge_of_tendsto ((L.continuous.tendsto _).comp ((hψ_tend v hv).sub (hψ_tend u hu)))
      (Filter.Eventually.of_forall fun n ↦ hψ_L_lb (m n) u v hu hv huv)
  have h_deriv_pieces : ∀ k, ∃ F : Finset ℝ,
      ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ (F : Set ℝ) →
        HasDerivAt (ψ_k k) (deriv (ψ_k k) s) s ∧
        B (ψ_k k s) (deriv (ψ_k k) s) (deriv (ψ_k k) s) ≤ 0 ∧
        B (ψ_k k s) (T (ψ_k k s)) (deriv (ψ_k k) s) < 0 := fun k ↦ by
    have has := (hs_props k).1
    obtain ⟨F, hF⟩ := ((hγ_k k).mono le_rfl has (hs_props k).2.1.le).induction_on
      (P := fun p q ↦ a_k k ≤ p → q ≤ s_k k → ∃ F : Finset ℝ,
        ∀ s ∈ Ioo (0 : ℝ) 1, τ_k k s ∈ Ioo p q → s ∉ (F : Set ℝ) →
          HasDerivAt (ψ_k k) (deriv (ψ_k k) s) s ∧
          B (ψ_k k s) (deriv (ψ_k k) s) (deriv (ψ_k k) s) ≤ 0 ∧
          B (ψ_k k s) (T (ψ_k k s)) (deriv (ψ_k k) s) < 0)
      (fun p q hpq hsm hvel hp_ak hq_sk ↦ ⟨∅, fun s hs ht_ioo _ ↦ by
        have hi_src : MapsTo (γ_k k) (Icc p q) e.source :=
          fun r hr ↦ (hs_props k).2.2.1 ⟨hp_ak.trans hr.1, hr.2.trans hq_sk⟩
        let φ : ℝ → E := e ∘ γ_k k; let w_t : E := derivWithin φ (Icc p q) (τ_k k s)
        have hcone :=
          chart_velocity_cone x hpq hsm hvel hi_src (τ_k k s) (Ioo_subset_Icc_self ht_ioo)
        change B (φ (τ_k k s)) w_t w_t ≤ 0 ∧ B (φ (τ_k k s)) (T (φ (τ_k k s))) w_t < 0 at hcone
        have hφ_sm : ContDiffOn ℝ ∞ φ (Icc p q) := ((contMDiffOn_extChartAt (x := x)).comp hsm
          fun r hr ↦ by rw [← extChartAt_source (I := I) x]; exact hi_src hr).contDiffOn
        have hφ_d : HasDerivAt φ w_t (τ_k k s) :=
          (hφ_sm.differentiableOn (by simp) _ (Ioo_subset_Icc_self ht_ioo)
            |>.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
        have hTk_pos : 0 < T_k k := lt_of_lt_of_le (mul_pos hc₀ (half_pos hr)) (hT_bounds k).1
        have hα_d : HasDerivAt (α_k k) (L w_t / T_k k) (τ_k k s) := by
          simpa only [α_k, h_k, φ, Function.comp_apply] using
            (L.hasFDerivAt.comp_hasDerivAt (τ_k k s) (hφ_d.sub_const (φ (a_k k)))).div_const _
        have hwt_ne : w_t ≠ 0 := by rintro h0; simp only [h0, map_zero] at hcone; linarith
        have hLwt_pos : 0 < L w_t := lt_of_lt_of_le (mul_pos hc₀ (norm_pos_iff.mpr hwt_ne))
          (hcoerc (φ (τ_k k s)) ((hs_props k).2.2.2.1 ⟨hp_ak.trans ht_ioo.1.le,
            ht_ioo.2.le.trans hq_sk⟩) y₀ (mem_closedBall_self hr.le) w_t hcone.1 hcone.2.le).1
        have hτ_d := HasDerivAt.of_local_left_inverse
          ((hτ_cont k).continuousAt (Icc_mem_nhds hs.1 hs.2)) hα_d (div_pos hLwt_pos hTk_pos).ne'
          (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' ↦
            hα_inv_eq k s' (Ioo_subset_Icc_self hs'))
        have hψ_d : HasDerivAt (ψ_k k) ((L w_t / T_k k)⁻¹ • w_t) s :=
          HasDerivAt.scomp s hφ_d hτ_d
        refine ⟨hψ_d.deriv ▸ hψ_d, ?_, ?_⟩ <;> rw [hψ_d.deriv]
        · simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hcone.1
        · simp only [map_smul, smul_eq_mul]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr (div_pos hLwt_pos hTk_pos)) hcone.2⟩)
      (fun p m q hpm hmq ih₁ ih₂ hp_ak hq_sk ↦ by
        classical
        obtain ⟨F₁, hF₁⟩ := ih₁ hp_ak (hmq.le.trans hq_sk)
        obtain ⟨F₂, hF₂⟩ := ih₂ (hp_ak.trans hpm.le) hq_sk
        refine ⟨insert (α_k k m) (F₁ ∪ F₂), fun s hs ht_ioo hsF ↦ ?_⟩
        have hne_m : τ_k k s ≠ m := fun heq ↦ hsF <| Finset.mem_coe.mpr
          (Finset.mem_insert.mpr (Or.inl (by rw [← heq, hα_inv_eq k s (Ioo_subset_Icc_self hs)])))
        rcases lt_or_gt_of_ne hne_m with hlt | hgt
        · exact hF₁ s hs ⟨ht_ioo.1, hlt⟩ fun h ↦
            hsF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
        · exact hF₂ s hs ⟨hgt, ht_ioo.2⟩ fun h ↦
            hsF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))))
      le_rfl le_rfl
    exact ⟨F, fun s hs hsF ↦ hF s hs
      ⟨hτ_0 k ▸ hτ_mono k ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hs) hs.1,
       hτ_1 k ▸ hτ_mono k (Ioo_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩ hs.2⟩ hsF⟩
  choose F_k hF_k using h_deriv_pieces
  let γ_lim : ℝ → X := fun s ↦ e.symm (ψ s)
  have hγ_lim_cont : ContinuousOn γ_lim (Icc 0 1) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn).comp hψ_lip_lim.continuousOn
      fun s hs ↦ (hcb_sub (hψ_cb hs)).1
  have hγ_lim_lip : IsLocalLipschitzCurveOn I γ_lim (Icc 0 1) := by
    rw [isLocalLipschitzCurveOn_iff]; refine ⟨hγ_lim_cont, fun s₀ hs₀ ↦ ?_⟩
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (ψ s₀) :=
      (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (hcb_sub (hψ_cb hs₀)).1)
    obtain ⟨K₁, V₁, hV₁, hlip₁⟩ :=
      ((((contMDiffAt_extChartAt' (mem_chart_source H (γ_lim s₀))).comp (ψ s₀)
        h1).contDiffAt).of_le (by simp)).exists_lipschitzOnWith
    refine ⟨_, K₁ * C_L, inter_mem (inter_mem self_mem_nhdsWithin
        ((hψ_lip_lim.continuousOn s₀ hs₀).preimage_mem_nhdsWithin hV₁))
        ((hγ_lim_cont s₀ hs₀).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (γ_lim s₀))),
      fun _ ht ↦ ht.2, fun u hu v hv ↦ (hlip₁ hu.1.2 hv.1.2).trans <|
        (mul_le_mul_of_nonneg_left (hψ_lip_lim hu.1.1 hv.1.1) zero_le).trans_eq
          (by rw [ENNReal.coe_mul, mul_assoc])⟩
  have h_lim_cone : ∀ s₀ ∈ Ioo (0 : ℝ) 1, ∀ v : E, HasDerivAt ψ v s₀ →
      B (ψ s₀) v v ≤ 0 ∧ B (ψ s₀) (T (ψ s₀)) v < 0 := by
    intro s₀ hs₀ v hv
    let z₀ : E := ψ s₀
    have hz₀_cb : z₀ ∈ closedBall y₀ r := hψ_cb (Ioo_subset_Icc_self hs₀)
    have hz₀_tgt : z₀ ∈ e.target := (hcb_sub hz₀_cb).1
    have hv_L_pos : c₀ * (r / 2) ≤ L v := ge_of_tendsto
      ((L.continuous.tendsto v).comp hv.tendsto_slope_zero_right)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hs₀.2)) fun δ hδ ↦ by
        have hlb := hψ_L_lb' s₀ (s₀ + δ) (Ioo_subset_Icc_self hs₀)
          ⟨by linarith [hs₀.1, hδ.1], by linarith [hδ.2]⟩ (by linarith [hδ.1])
        dsimp only [Function.comp_apply]
        rw [add_sub_cancel_left] at hlb; rw [map_smul, smul_eq_mul]
        calc c₀ * (r / 2) = δ⁻¹ * (δ * (c₀ * (r / 2))) := by field_simp [hδ.1.ne']
          _ ≤ δ⁻¹ * L (ψ (s₀ + δ) - ψ s₀) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hδ.1.le))
    have hv_ne : v ≠ 0 := by rintro rfl; rw [map_zero] at hv_L_pos; linarith [mul_pos hc₀ hr]
    have hK_all : ∀ ε > 0, B z₀ v v ≤ ε * (B z₀ (T z₀) v) ^ 2 ∧ B z₀ (T z₀) v ≤ 0 := fun ε hε ↦ by
      let K_ε : Set E := {w | B z₀ w w ≤ ε * (B z₀ (T z₀) w) ^ 2 ∧ B z₀ (T z₀) w ≤ 0}
      obtain ⟨hK_conv, hK_closed⟩ :=
        widened_lorentzCone_convex_closed (h_ortho z₀ hz₀_tgt) (hB_symm z₀ hz₀_tgt) ε
      let η_ε : ℝ := ε * c₀ ^ 2 / 4; have hη_ε : 0 < η_ε := by positivity
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp <|
        nhds_clm2_norm_sub_symm_lt ((g.contDiffOn_chartMetric x).continuousOn.continuousAt
          ((isOpen_extChartAt_target x).mem_nhds hz₀_tgt)) hη_ε
      let δ₀ : ℝ := min (1 - s₀) (ρ / (2 * ((C_L : ℝ) + 1)))
      have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr hs₀.2) (by positivity)
      refine hK_closed.mem_of_tendsto hv.tendsto_slope_zero_right
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₀_pos) fun δ hδ ↦ ?_)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hψ_tend s₀ (Ioo_subset_Icc_self hs₀))
        (ρ / 2) (half_pos hρ)
      have hδ_le_1 : δ ≤ 1 - s₀ := hδ.2.le.trans (min_le_left _ _)
      have hm_sub : ∀ n ≥ N, δ⁻¹ • (ψ_k (m n) (s₀ + δ) - ψ_k (m n) s₀) ∈ K_ε := fun n hn ↦ by
        have hF_ae : ∀ᵐ s ∂volume.restrict (Ioo s₀ (s₀ + δ)), s ∉ (F_k (m n) : Set ℝ) := by
          rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
          exact measure_mono_null (fun _ h ↦ by simp only [not_imp, not_not] at h; exact h.2)
            ((F_k (m n)).finite_toSet.measure_zero _)
        have hae_oo : ∀ᵐ s ∂volume.restrict (Ioo s₀ (s₀ + δ)), deriv (ψ_k (m n)) s ∈ K_ε := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hF_ae] with s hs_ioo hsF
          have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.1.trans hs_ioo.1, hs_ioo.2.trans_le (by linarith)⟩
          let v_n := deriv (ψ_k (m n)) s
          have hdist_s : dist (ψ_k (m n) s) z₀ < ρ := by
            have h1 := (hψ_lip (m n)).dist_le_mul s (Ioo_subset_Icc_self hs01)
              s₀ (Ioo_subset_Icc_self hs₀)
            rw [Real.dist_eq, abs_of_nonneg (sub_pos.mpr hs_ioo.1).le] at h1
            have hs_d2 : s - s₀ < ρ / (2 * ((C_L : ℝ) + 1)) := by
              linarith [hs_ioo.2, hδ.2, min_le_right (1 - s₀) (ρ / (2 * ((C_L : ℝ) + 1)))]
            have h2 : (C_L : ℝ) * (s - s₀) < ρ / 2 := by
              calc (C_L : ℝ) * (s - s₀)
                  ≤ ((C_L : ℝ) + 1) * (s - s₀) := by nlinarith [sub_pos.mpr hs_ioo.1]
                _ < ((C_L : ℝ) + 1) * (ρ / (2 * ((C_L : ℝ) + 1))) :=
                    mul_lt_mul_of_pos_left hs_d2 (by positivity)
                _ = ρ / 2 := by field_simp [show (C_L : ℝ) + 1 ≠ 0 by positivity]
            exact (dist_triangle _ (ψ_k (m n) s₀) z₀).trans_lt
              ((add_lt_add (h1.trans_lt h2) (hN n hn)).trans_eq (add_halves ρ))
          have hB_diff : ‖B z₀ - B (ψ_k (m n) s)‖ < η_ε := hρ_sub hdist_s
          obtain ⟨_, hBw1, hBw2⟩ := hF_k (m n) s hs01 hsF
          have hc2 := (hcoerc (ψ_k (m n) s)
            ((hs_props (m n)).2.2.2.1 (hτ_maps (m n) (Ioo_subset_Icc_self hs01)))
            z₀ hz₀_cb v_n hBw1 hBw2.le).2
          have hBT_nonpos : B z₀ (T z₀) v_n ≤ 0 := by
            linarith [mul_nonneg (half_pos hc₀).le (norm_nonneg v_n)]
          have hBT_sq : (c₀ / 2 * ‖v_n‖) ^ 2 ≤ (B z₀ (T z₀) v_n) ^ 2 := by
            have hnn : 0 ≤ c₀ / 2 * ‖v_n‖ := mul_nonneg (half_pos hc₀).le (norm_nonneg _)
            nlinarith
          have hdiff_val := (B z₀ - B (ψ_k (m n) s)).le_opNorm₂ v_n v_n
          rw [sub_apply, sub_apply, Real.norm_eq_abs, abs_le] at hdiff_val
          have hmul : ‖B z₀ - B (ψ_k (m n) s)‖ * ‖v_n‖ * ‖v_n‖ ≤ η_ε * ‖v_n‖ ^ 2 := by
            nlinarith [hB_diff, sq_nonneg ‖v_n‖]
          refine ⟨le_trans (b := η_ε * ‖v_n‖ ^ 2) (by linarith [hdiff_val.2, hBw1, hmul]) ?_,
            hBT_nonpos⟩
          calc η_ε * ‖v_n‖ ^ 2 = ε * (c₀ / 2 * ‖v_n‖) ^ 2 := by dsimp only [η_ε]; ring
            _ ≤ ε * (B z₀ (T z₀) v_n) ^ 2 := mul_le_mul_of_nonneg_left hBT_sq hε.le
        have h_lip_sub : LipschitzOnWith C_L (ψ_k (m n)) (uIcc s₀ (s₀ + δ)) :=
          (hψ_lip (m n)).mono (by rw [uIcc_of_le (by linarith [hδ.1])]
                                  exact Icc_subset_Icc hs₀.1.le (by linarith))
        have hac : AbsolutelyContinuousOnInterval (ψ_k (m n)) s₀ (s₀ + δ) :=
          h_lip_sub.absolutelyContinuousOnInterval
        have havg := hK_conv.set_average_mem hK_closed (by simp [hδ.1]) (by simp)
          (by rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]) hac.integrableOn_deriv_Ioc
        rw [MeasureTheory.setAverage_eq, Real.volume_real_Ioc_of_le (by linarith [hδ.1]),
          add_sub_cancel_left, ← intervalIntegral.integral_of_le (by linarith [hδ.1]),
          hac.integral_deriv_eq_sub_of_finiteDimensional] at havg
        exact havg
      exact hK_closed.mem_of_tendsto (((hψ_tend (s₀ + δ) ⟨by linarith [hs₀.1, hδ.1],
        by linarith⟩).sub (hψ_tend s₀ (Ioo_subset_Icc_self hs₀))).const_smul _)
        (Filter.eventually_atTop.mpr ⟨N, hm_sub⟩)
    have hB_le : B z₀ v v ≤ 0 := by
      by_contra hlt; push Not at hlt
      let ε₀ : ℝ := B z₀ v v / (2 * ((B z₀ (T z₀) v) ^ 2 + 1))
      have h1 : ε₀ * (B z₀ (T z₀) v) ^ 2 ≤ B z₀ v v / 2 := by
        have hden : 0 < (B z₀ (T z₀) v) ^ 2 + 1 := by positivity
        calc ε₀ * (B z₀ (T z₀) v) ^ 2 ≤ ε₀ * ((B z₀ (T z₀) v) ^ 2 + 1) := by gcongr; linarith
          _ = B z₀ v v / 2 := by dsimp only [ε₀]; field_simp [hden.ne']
      linarith [(hK_all ε₀ (by positivity)).1]
    exact ⟨hB_le, lt_of_le_of_ne (hK_all 1 one_pos).2 fun heq ↦ by
      linarith [h_ortho z₀ hz₀_tgt v hv_ne heq]⟩
  have hγ_lip_causal : IsLipFutureCausalCurveOn τ γ_lim 0 1 := by
    rw [isLipFutureCausalCurveOn_iff]; refine ⟨zero_lt_one, hγ_lim_lip, ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae_diff : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), DifferentiableAt ℝ ψ s := by
      filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          (hψ_lip_lim.ae_differentiableWithinAt_real isClosed_Icc.measurableSet),
        ae_restrict_mem isOpen_Ioo.measurableSet] with s hd hs
      exact hd.differentiableAt (Icc_mem_nhds hs.1 hs.2)
    filter_upwards [hae_diff, ae_restrict_mem isOpen_Ioo.measurableSet] with s hs_d hs_ioo
    have hm_s : ψ s ∈ e.target := (hcb_sub (hψ_cb (Ioo_subset_Icc_self hs_ioo))).1
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I e.symm (ψ s) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hm_s)).mdifferentiableAt (by simp)
    refine ⟨hsymm_md.comp s hs_d.mdifferentiableAt, ?_⟩
    have hcv : curveVelocity I γ_lim s = triv.symm (e.symm (ψ s)) (deriv ψ s) :=
      (hsymm_md.curveVelocity_comp_mfderiv hs_d.hasDerivAt).trans
        (mfderiv_extChartAt_symm_eq_symm x hm_s (deriv ψ s))
    have hT_symm : triv.symm (e.symm (ψ s)) (T (ψ s)) = τ (e.symm (ψ s)) :=
      triv.symm_apply_apply_mk (by simpa only [triv, e, TangentBundle.trivializationAt_baseSet,
        extChartAt_source] using e.map_target hm_s) (τ (e.symm (ψ s)))
    obtain ⟨hB1, hB2⟩ := h_lim_cone s hs_ioo (deriv ψ s) hs_d.hasDerivAt
    rw [isFutureCausalVector_iff]; refine ⟨?_, ?_⟩
    · change g (e.symm (ψ s)) (curveVelocity I γ_lim s) (curveVelocity I γ_lim s) ≤ 0
      rwa [hcv, ← g.chartMetric_apply hm_s]
    · change g (e.symm (ψ s)) (τ (e.symm (ψ s))) (curveVelocity I γ_lim s) < 0
      rwa [hcv, ← hT_symm, ← g.chartMetric_apply hm_s]
  have hlim_1_ne : γ_lim 1 ≠ x := fun h ↦ by
    have h1 := congrArg e h
    change e (e.symm (ψ 1)) = e x at h1
    rw [e.right_inv (hcb_sub (hψ_cb ⟨zero_le_one, le_rfl⟩)).1] at h1
    have hd : dist (ψ 1) y₀ = r := hψ_1_sph; rw [h1, dist_self] at hd; linarith
  have hf_lt : f x < f (γ_lim 1) := hf.lt_of_lipCausalLe_ne ((lipCausalLe_iff τ _ _).mpr
    (Or.inr ⟨γ_lim, 0, 1, hγ_lip_causal, by simp only [γ_lim, hψ_0, hp₀], rfl⟩)) hlim_1_ne.symm
  have h_gs_tend : Tendsto (fun n ↦ γ_k (m n) (s_k (m n))) atTop (𝓝 (γ_lim 1)) := by
    have h_eq : ∀ n, γ_k (m n) (s_k (m n)) = e.symm (ψ_k (m n) 1) := fun n ↦ by
      simp only [ψ_k, hτ_1]; exact (e.left_inv ((hs_props (m n)).2.2.1
        (right_mem_Icc.mpr (hs_props (m n)).1.le))).symm
    simp_rw [h_eq]
    exact ((contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.continuousAt
      ((isOpen_extChartAt_target x).mem_nhds
        (hcb_sub (hψ_cb ⟨zero_le_one, le_rfl⟩)).1)).tendsto.comp (hψ_tend 1 ⟨zero_le_one, le_rfl⟩)
  have h_gb_tend : Tendsto (fun n ↦ γ_k (m n) (b_k (m n))) atTop (𝓝 x) := by
    have h_eq : (fun n ↦ γ_k (m n) (b_k (m n))) = fun n ↦ e.symm (e (γ_k (m n) (b_k (m n)))) :=
      funext fun n ↦ (e.left_inv (hb_src (m n))).symm
    rw [h_eq]
    exact hp₀ ▸ hsymm_cont.tendsto.comp (hm_tend_y₀ (fun k ↦ e (γ_k k (b_k k))) hb_b)
  have hf_le : f (γ_lim 1) ≤ f x := le_of_tendsto_of_tendsto'
    (hf.continuous.continuousAt.tendsto.comp h_gs_tend)
    (hf.continuous.continuousAt.tendsto.comp h_gb_tend) fun n ↦ hf.mono_of_lipCausalLe
      ((causalLe_iff τ _ _).mpr (Or.inr ⟨γ_k (m n), s_k (m n), b_k (m n),
        (hγ_k (m n)).mono (hs_props (m n)).1.le (hs_props (m n)).2.1 le_rfl,
        rfl, rfl⟩)).lipCausalLe
  linarith

end CausalityHierarchy

end PaperLib.LorentzianSpacetime

end
