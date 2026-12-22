/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Chronology

import PaperLib.Geometry.Lorentzian.LimitCurve
import PaperLib.Geometry.Lorentzian.NullWickComparison
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import PaperLib.Geometry.Lorentzian.UnitSpeedCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Half-Inextendible Locally Lipschitz Causal Curves and Non-Imprisonment

This module develops past- and future-inextendible locally Lipschitz causal curves defined on
`[0, ∞)`, their time-orientation reversal duality, complete Riemannian unit-speed
reparametrization, and non-imprisonment in compact subsets under any time function, under standard
Lean axioms.

## Main declarations

* `Manifold.IsPastInextendibleLipCausalFrom`, `Manifold.IsFutureInextendibleLipCausalFrom`:
  past- and future-inextendible locally Lipschitz causal curves starting at a point.
* `Manifold.isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation`: time-orientation reversal
  duality between past- and future-inextendible causal curves.
* `Manifold.exists_unitSpeed_reparam_isFutureInextendibleLipCausalFrom`,
  `Manifold.exists_unitSpeed_reparam_isPastInextendibleLipCausalFrom`: `1`-Lipschitz
  unit-speed reparametrization on `[0, ∞)` with respect to any smooth complete Riemannian metric.
* `Manifold.not_mapsTo_isCompact_of_isFutureInextendibleLipCausalFrom`,
  `Manifold.not_mapsTo_isCompact_of_isPastInextendibleLipCausalFrom`: impossibility of compact
  imprisonment under any time function.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Half-Inextendible Locally Lipschitz Causal Curves -/

section DefsAndBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- A curve `η : ℝ → X` is **past-inextendible locally Lipschitz causal from `q`** if `η 0 = q`,
`η` is locally Lipschitz past-pointing causal on every `[a, b]` (`0 ≤ a < b`), and `η` admits no
limit in `X` as `t → +∞`. -/
def IsPastInextendibleLipCausalFrom (τ_or : TimeOrientation g) (q : X) (η : ℝ → X) : Prop :=
  η 0 = q ∧ (∀ a b : ℝ, 0 ≤ a → a < b → IsLipPastCausalCurveOn τ_or η a b) ∧
    ¬ ∃ p : X, Tendsto η atTop (𝓝 p)

theorem isPastInextendibleLipCausalFrom_def (τ_or : TimeOrientation g) (q : X) (η : ℝ → X) :
    IsPastInextendibleLipCausalFrom τ_or q η ↔
      η 0 = q ∧ (∀ a b : ℝ, 0 ≤ a → a < b → IsLipPastCausalCurveOn τ_or η a b) ∧
        ¬ ∃ p : X, Tendsto η atTop (𝓝 p) := Iff.rfl

@[simp, grind =]
theorem isPastInextendibleLipCausalFrom_iff (τ_or : TimeOrientation g) (q : X) (η : ℝ → X) :
    IsPastInextendibleLipCausalFrom τ_or q η ↔
      η 0 = q ∧ (∀ a b : ℝ, 0 ≤ a → a < b → IsLipPastCausalCurveOn τ_or η a b) ∧
        ¬ ∃ p : X, Tendsto η atTop (𝓝 p) := Iff.rfl

theorem IsPastInextendibleLipCausalFrom.zero_eq {τ_or : TimeOrientation g} {q : X} {η : ℝ → X}
    (h : IsPastInextendibleLipCausalFrom τ_or q η) : η 0 = q := h.1

theorem IsPastInextendibleLipCausalFrom.isLipPastCausalCurveOn {τ_or : TimeOrientation g} {q : X}
    {η : ℝ → X} (h : IsPastInextendibleLipCausalFrom τ_or q η) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : IsLipPastCausalCurveOn τ_or η a b := h.2.1 a b ha hab

theorem IsPastInextendibleLipCausalFrom.not_tendsto {τ_or : TimeOrientation g} {q : X} {η : ℝ → X}
    (h : IsPastInextendibleLipCausalFrom τ_or q η) : ¬ ∃ p : X, Tendsto η atTop (𝓝 p) := h.2.2

theorem IsPastInextendibleLipCausalFrom.continuousOn {τ_or : TimeOrientation g} {q : X}
    {η : ℝ → X} (h : IsPastInextendibleLipCausalFrom τ_or q η) : ContinuousOn η (Ici 0) :=
  fun t ht ↦ ((h.isLipPastCausalCurveOn le_rfl (by linarith [mem_Ici.mp ht] : (0 : ℝ) < t + 1)
    ).continuousOn t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (nhdsWithin_le_of_mem self_mem_nhdsWithin <| mem_nhdsWithin.mpr
        ⟨Iio (t + 1), isOpen_Iio, by simp, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)

theorem IsPastInextendibleLipCausalFrom.shift {τ_or : TimeOrientation g} {q : X} {η : ℝ → X}
    (h : IsPastInextendibleLipCausalFrom τ_or q η) {s : ℝ} (hs : 0 ≤ s) :
    IsPastInextendibleLipCausalFrom τ_or (η s) (fun t ↦ η (s + t)) := by
  refine ⟨by simp, fun a b ha hab ↦ ?_, fun ⟨p, hp⟩ ↦ h.not_tendsto ⟨p, ?_⟩⟩
  · simpa only [add_comm _ s, add_sub_cancel_left] using
      (h.isLipPastCausalCurveOn (add_nonneg ha hs) (by linarith : a + s < b + s)).comp_add_const
        (c := s)
  · exact (hp.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr
      fun x ↦ by dsimp only [Function.comp_apply, id_eq]; ring_nf

theorem IsPastInextendibleLipCausalFrom.lipCausalLe {τ_or : TimeOrientation g} {q : X} {η : ℝ → X}
    (h : IsPastInextendibleLipCausalFrom τ_or q η) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    LipCausalLe τ_or (η s₂) (η s₁) :=
  hs.eq_or_lt.elim (fun heq ↦ heq ▸ .refl τ_or _) fun hlt ↦
    (lipCausalLe_iff τ_or _ _).mpr
      (Or.inr ⟨_, s₁, s₂, (h.isLipPastCausalCurveOn hs₁ hlt).reverse, by simp, by simp⟩)

/-- Every time function is strictly decreasing along any past-inextendible locally Lipschitz causal
curve on `[0, ∞)`. -/
theorem IsTimeFunction.strictAntiOn_of_isPastInextendibleLipCausalFrom {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) {q : X} {η : ℝ → X}
    (hη : IsPastInextendibleLipCausalFrom τ_or q η) : StrictAntiOn (τ ∘ η) (Ici 0) :=
  fun _ hs₁ _ _ hlt ↦ by
    simpa only [Function.comp_apply, add_sub_cancel_left, add_sub_cancel_right] using
      hτ.strictMono_of_isLipFutureCausalCurveOn (hη.isLipPastCausalCurveOn hs₁ hlt).reverse
        (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt

/-- A curve `γ : ℝ → X` is **future-inextendible locally Lipschitz causal from `p`** if `γ 0 = p`,
`γ` is locally Lipschitz future-pointing causal on every `[a, b]` (`0 ≤ a < b`), and `γ` admits no
limit in `X` as `t → +∞`. -/
def IsFutureInextendibleLipCausalFrom (τ_or : TimeOrientation g) (p : X) (γ : ℝ → X) : Prop :=
  γ 0 = p ∧ (∀ a b : ℝ, 0 ≤ a → a < b → IsLipFutureCausalCurveOn τ_or γ a b) ∧
    ¬ ∃ q : X, Tendsto γ atTop (𝓝 q)

theorem isFutureInextendibleLipCausalFrom_def (τ_or : TimeOrientation g) (p : X) (γ : ℝ → X) :
    IsFutureInextendibleLipCausalFrom τ_or p γ ↔
      γ 0 = p ∧ (∀ a b : ℝ, 0 ≤ a → a < b → IsLipFutureCausalCurveOn τ_or γ a b) ∧
        ¬ ∃ q : X, Tendsto γ atTop (𝓝 q) := Iff.rfl

@[simp, grind =]
theorem isFutureInextendibleLipCausalFrom_iff (τ_or : TimeOrientation g) (p : X) (γ : ℝ → X) :
    IsFutureInextendibleLipCausalFrom τ_or p γ ↔
      γ 0 = p ∧ (∀ a b : ℝ, 0 ≤ a → a < b → IsLipFutureCausalCurveOn τ_or γ a b) ∧
        ¬ ∃ q : X, Tendsto γ atTop (𝓝 q) := Iff.rfl

theorem IsFutureInextendibleLipCausalFrom.zero_eq {τ_or : TimeOrientation g} {p : X} {γ : ℝ → X}
    (h : IsFutureInextendibleLipCausalFrom τ_or p γ) : γ 0 = p := h.1

theorem IsFutureInextendibleLipCausalFrom.isLipFutureCausalCurveOn {τ_or : TimeOrientation g}
    {p : X} {γ : ℝ → X} (h : IsFutureInextendibleLipCausalFrom τ_or p γ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : IsLipFutureCausalCurveOn τ_or γ a b := h.2.1 a b ha hab

theorem IsFutureInextendibleLipCausalFrom.not_tendsto {τ_or : TimeOrientation g} {p : X}
    {γ : ℝ → X} (h : IsFutureInextendibleLipCausalFrom τ_or p γ) :
    ¬ ∃ q : X, Tendsto γ atTop (𝓝 q) := h.2.2

theorem IsFutureInextendibleLipCausalFrom.continuousOn {τ_or : TimeOrientation g} {p : X}
    {γ : ℝ → X} (h : IsFutureInextendibleLipCausalFrom τ_or p γ) : ContinuousOn γ (Ici 0) :=
  fun t ht ↦ ((h.isLipFutureCausalCurveOn le_rfl (by linarith [mem_Ici.mp ht] : (0 : ℝ) < t + 1)
    ).continuousOn t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (nhdsWithin_le_of_mem self_mem_nhdsWithin <| mem_nhdsWithin.mpr
        ⟨Iio (t + 1), isOpen_Iio, by simp, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)

theorem IsFutureInextendibleLipCausalFrom.shift {τ_or : TimeOrientation g} {p : X} {γ : ℝ → X}
    (h : IsFutureInextendibleLipCausalFrom τ_or p γ) {s : ℝ} (hs : 0 ≤ s) :
    IsFutureInextendibleLipCausalFrom τ_or (γ s) (fun t ↦ γ (s + t)) := by
  refine ⟨by simp, fun a b ha hab ↦ ?_, fun ⟨q, hq⟩ ↦ h.not_tendsto ⟨q, ?_⟩⟩
  · simpa only [add_comm _ s, add_sub_cancel_left] using
      (h.isLipFutureCausalCurveOn (add_nonneg ha hs) (by linarith : a + s < b + s)).comp_add_const
        (c := s)
  · exact (hq.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr
      fun x ↦ by dsimp only [Function.comp_apply, id_eq]; ring_nf

theorem IsFutureInextendibleLipCausalFrom.lipCausalLe {τ_or : TimeOrientation g} {p : X}
    {γ : ℝ → X} (h : IsFutureInextendibleLipCausalFrom τ_or p γ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs : s₁ ≤ s₂) : LipCausalLe τ_or (γ s₁) (γ s₂) :=
  hs.eq_or_lt.elim (fun heq ↦ heq ▸ .refl τ_or _) fun hlt ↦
    (lipCausalLe_iff τ_or _ _).mpr
      (Or.inr ⟨γ, s₁, s₂, h.isLipFutureCausalCurveOn hs₁ hlt, rfl, rfl⟩)

/-- Every time function is strictly increasing along any future-inextendible locally Lipschitz
causal curve on `[0, ∞)`. -/
theorem IsTimeFunction.strictMonoOn_of_isFutureInextendibleLipCausalFrom {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) {p : X} {γ : ℝ → X}
    (hγ : IsFutureInextendibleLipCausalFrom τ_or p γ) : StrictMonoOn (τ ∘ γ) (Ici 0) :=
  fun _ hs₁ _ _ hlt ↦ hτ.strictMono_of_isLipFutureCausalCurveOn
    (hγ.isLipFutureCausalCurveOn hs₁ hlt) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt

/-- Time-orientation reversal identifies past-inextendible locally Lipschitz causal curves with
future-inextendible locally Lipschitz causal curves for `Lorentzian.reverseTimeOrientation τ_or`.
-/
theorem isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation (τ_or : TimeOrientation g)
    (q : X) (η : ℝ → X) :
    IsPastInextendibleLipCausalFrom τ_or q η ↔
      IsFutureInextendibleLipCausalFrom (Lorentzian.reverseTimeOrientation τ_or) q η := by
  simp only [isPastInextendibleLipCausalFrom_iff, isFutureInextendibleLipCausalFrom_iff,
    isLipPastCausalCurveOn_iff_reverseTimeOrientation]

end DefsAndBasic

/-! ### 2. Unit-Speed Reparametrization and Non-Imprisonment -/

section UnitSpeedAndNoImprisonment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

omit [FiniteDimensional ℝ E] in
private theorem isLocalLipschitzCurveOn_toWithMetric
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {s : Set ℝ} (hγ : IsLocalLipschitzCurveOn I γ s) :
    IsLocalLipschitzCurveOn I (WithMetric.toWithMetric g_R ∘ γ) s := by
  rw [isLocalLipschitzCurveOn_iff] at hγ ⊢
  refine ⟨WithMetric.continuous_toWithMetric.comp_continuousOn hγ.1, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨u, C, hu, hm, hlip⟩ := hγ.2 t₀ ht₀
  refine ⟨u, C, hu, fun t ht ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Function.comp_apply, extChartAt_source, WithMetric.mem_chartAt_source_iff]
    exact extChartAt_source I (γ t₀) ▸ hm ht
  · simp only [Function.comp_apply, WithMetric.extChartAt_apply]; exact hlip hx hy

private theorem norm_curveVelocity_le_of_lipschitzOnWith [T2Space X] [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ_w : ℝ → WithMetric g_R} {a b t : ℝ} {K : ℝ≥0}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith K γ_w (Icc a b))
    (ht : t ∈ Ioo a b) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t) :
    ‖curveVelocity I γ_w t‖ ≤ K := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
  · have hconst : γ_w =ᶠ[𝓝 t] fun _ ↦ γ_w t := Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2)
      fun s hs ↦ by
        have hd := hlip ⟨ht.1.le, ht.2.le⟩ hs
        rw [NNReal.coe_eq_zero.mp hK0.symm, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero,
          edist_eq_zero] at hd
        exact hd.symm
    rw [hconst.curveVelocity_eq, curveVelocity_const, norm_zero]; linarith [K.coe_nonneg]
  · have hr' : 1 < r / K := (one_lt_div hKpos).mpr hr
    have hrpos : 0 < r := hKpos.trans hr
    have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t) hr'
      (F := TangentSpace I (γ_w t))
    have hcomp : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
      (hmd.continuousAt.tendsto.comp ((continuous_const_add t).tendsto' 0 t
        (add_zero t))).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Icc a b := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
      exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    have hchart := hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
    let L : E →L[ℝ] TangentSpace I (γ_w t) :=
      (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
    have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖)
        (𝓝[>] 0) (𝓝 ‖L (curveVelocity I γ_w t)‖) := by
      have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
          (𝓝[>] (0 : ℝ)) (𝓝 (curveVelocity I γ_w t)) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
        simp only [mem_compl_iff, mem_singleton_iff]; linarith
      have hL := (L.continuous.continuousAt.tendsto.comp htr).norm
      simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using hL
    have hslope' : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖)
        (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) := hslope
    refine le_of_tendsto hslope' ?_
    filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
    have hbound := hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
    have hdist : edist (γ_w t) (γ_w (t + h)) ≤ (K : ℝ≥0∞) * ENNReal.ofReal h :=
      (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans_eq <| by
        rw [edist_dist, Real.dist_eq, show t - (t + h) = -h by ring, abs_neg, abs_of_pos hpos]
    have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
    have hmul : ENNReal.ofReal (r / ↑K) *
          ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
            edist (γ_w t) (γ_w (t + h)) ≤
        ENNReal.ofReal (r / ↑K) * 1 * ((K : ℝ≥0∞) * ENNReal.ofReal h) := by gcongr
    have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
        ENNReal.ofReal (r * h) :=
      (hbound.trans hmul).trans_eq <| by
        rw [mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ hKpos.ne']
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])

private theorem aestronglyMeasurable_norm_curveVelocity_Icc [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) :
    AEStronglyMeasurable (fun t ↦ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖)
      (volume.restrict (Icc a b)) := by
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hγw := isLocalLipschitzCurveOn_toWithMetric g_R hγ
  rw [isLocalLipschitzCurveOn_iff] at hγw
  rcases le_or_gt b a with hba | hab
  · rw [Measure.restrict_eq_zero.mpr (by simp [Real.volume_Icc, hba])]
    exact aestronglyMeasurable_zero_measure _
  have hopen : ∀ t₀ ∈ Icc a b, ∃ r > 0,
      Icc a b ∩ Metric.ball t₀ r ⊆ (γ_w ⁻¹' (extChartAt I (γ_w t₀)).source) := fun t₀ ht₀ ↦
    let ⟨u, _, hu, hm, _⟩ := hγw.2 t₀ ht₀
    let ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp hu
    ⟨r, hr, fun _ ht ↦ hm (hs (inter_comm _ _ ▸ ht))⟩
  choose r hr hsub using hopen
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun t₀ ht₀ ↦ Icc a b ∩ Metric.ball t₀ (r t₀ ht₀))
    (fun t₀ ht₀ ↦ inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ (hr t₀ ht₀)))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hcov : Ioo a b = ⋃ p : F, Ioo a b ∩ Metric.ball p.val.val (r p.val.val p.val.property) := by
    ext t; exact ⟨fun ht ↦ let ⟨p, hpF, htp⟩ := mem_iUnion₂.mp (hF (Ioo_subset_Icc_self ht))
      mem_iUnion.mpr ⟨⟨p, hpF⟩, ht, htp.2⟩, fun ht ↦ (mem_iUnion.mp ht).choose_spec.1⟩
  rw [hcov, aestronglyMeasurable_iUnion_iff]
  rintro ⟨⟨t₀, ht₀⟩, _⟩
  set U : Set ℝ := Ioo a b ∩ Metric.ball t₀ (r t₀ ht₀)
  have hU_open : IsOpen U := isOpen_Ioo.inter isOpen_ball
  set φ : ℝ → E := extChartAt I (γ_w t₀) ∘ γ_w
  set Fnorm : E × E → ℝ := fun p ↦ ‖mfderiv 𝓘(ℝ, E) I (extChartAt I (γ_w t₀)).symm p.1 p.2‖
  have hcont_chart : ContinuousOn φ U :=
    (continuousOn_extChartAt (γ_w t₀)).comp (hγw.1.mono fun _ ht ↦ Ioo_subset_Icc_self ht.1)
      fun t ht ↦ hsub t₀ ht₀ ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  let S_c : Set E := {p : E | ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I (γ_w t₀)).symm p}
  have hcont_norm : ContinuousOn Fnorm ((extChartAt I (γ_w t₀)).target ×ˢ univ) :=
    (ContMDiffOn.continuousOn_norm_mfderiv_apply (fun z (hz : z ∈ S_c) ↦ hz.contMDiffWithinAt)
      le_rfl (TauCeti.isOpen_setOfPred_contMDiffAt (by simp))).mono
        (prod_mono (fun p hp ↦ (contMDiffWithinAt_extChartAt_symm_target (n := 1) (γ_w t₀)
          hp).contMDiffAt (extChartAt_target_mem_nhds' hp)) Subset.rfl)
  borelize E
  have hpair_ae : AEStronglyMeasurable (fun t ↦ (φ t, deriv φ t)) (volume.restrict U) :=
    (hcont_chart.aestronglyMeasurable hU_open.measurableSet).prodMk
      (stronglyMeasurable_deriv φ).aestronglyMeasurable
  have hV : IsOpen ((extChartAt I (γ_w t₀)).target ×ˢ (univ : Set E)) :=
    (isOpen_extChartAt_target (γ_w t₀)).prod isOpen_univ
  have hF_v : AEStronglyMeasurable Fnorm ((Measure.map (fun t ↦ (φ t, deriv φ t))
      (volume.restrict U)).restrict ((extChartAt I (γ_w t₀)).target ×ˢ (univ : Set E))) :=
    hcont_norm.aestronglyMeasurable_of_isSeparable hV.measurableSet
      (TopologicalSpace.IsSeparable.of_separableSpace _)
  rw [Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hpair_ae.aemeasurable hV.measurableSet).mpr
    ((ae_restrict_mem hU_open.measurableSet).mono fun t ht ↦
      ⟨(extChartAt I (γ_w t₀)).map_source (hsub t₀ ht₀ ⟨Ioo_subset_Icc_self ht.1, ht.2⟩),
        mem_univ _⟩))] at hF_v
  refine (hF_v.comp_aemeasurable hpair_ae.aemeasurable).congr ?_
  filter_upwards [ae_mono (Measure.restrict_mono (fun _ (ht : _ ∈ U) ↦ Ioo_subset_Icc_self ht.1)
      le_rfl) (isLocalLipschitzCurveOn_toWithMetric g_R hγ).ae_mdifferentiableAt_Icc,
    ae_restrict_mem hU_open.measurableSet] with t hmd ht
  have hsrc : γ_w t ∈ (extChartAt I (γ_w t₀)).source :=
    hsub t₀ ht₀ ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  have hψ_at := (contMDiffWithinAt_extChartAt_symm_target (n := 1) (γ_w t₀)
    ((extChartAt I (γ_w t₀)).map_source hsrc)).contMDiffAt
    (extChartAt_target_mem_nhds' ((extChartAt I (γ_w t₀)).map_source hsrc))
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) φ t :=
    (mdifferentiableAt_extChartAt (I := I) (extChartAt_source I (γ_w t₀) ▸ hsrc)).comp t hmd
  have hev : (extChartAt I (γ_w t₀)).symm ∘ φ =ᶠ[𝓝 t] γ_w := Filter.eventually_of_mem
    (hmd.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) _).mem_nhds hsrc))
    fun _ hs ↦ (extChartAt I (γ_w t₀)).left_inv hs
  have hvel : mfderiv 𝓘(ℝ, E) I (extChartAt I (γ_w t₀)).symm (φ t) (deriv φ t) =
      curveVelocity I γ_w t := by
    rw [← hev.curveVelocity_eq]
    exact ((hψ_at.mdifferentiableAt one_ne_zero).curveVelocity_comp_mfderiv
      hφ_md.differentiableAt.hasDerivAt).symm
  dsimp only [Fnorm]; rw [← hvel]
  exact (by rintro _ _ rfl _ _ rfl; rfl :
    ∀ {p q : WithMetric g_R} (_ : p = q) {u : TangentSpace I p} {w : TangentSpace I q},
      HEq u w → ‖u‖ = ‖w‖) ((extChartAt I (γ_w t₀)).left_inv hsrc) HEq.rfl

private theorem intervalIntegrable_norm_curveVelocity [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖)
      volume a b := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨K, hlip⟩ := hγ.lipschitzOnWith_withMetric g_R
  have hγw := isLocalLipschitzCurveOn_toWithMetric g_R hγ
  have hmeas := (aestronglyMeasurable_norm_curveVelocity_Icc g_R hγ).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ‖‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖‖ ≤ (K : ℝ) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      hγw.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t hmd ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_curveVelocity_le_of_lipschitzOnWith g_R hlip ht hmd
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (IntegrableOn.of_bound measure_Ioc_lt_top hmeas K hbound)

/-- Every future-inextendible locally Lipschitz causal curve starting at `p` admits a
future-inextendible locally Lipschitz causal reparametrization `β` starting at `p` that is
`1`-Lipschitz on `[0, ∞)` into `WithMetric g_R`, has `1 ≤ ‖curveVelocity ...‖` a.e. on every
`[0, T]` (`T > 0`), and has the same forward image `β '' Ici 0 = γ '' Ici 0`. -/
theorem exists_unitSpeed_reparam_isFutureInextendibleLipCausalFrom [T2Space X]
    [PreconnectedSpace X] [I.Boundaryless] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {p : X} {γ : ℝ → X} (hγ : IsFutureInextendibleLipCausalFrom τ_or p γ) :
    ∃ β : ℝ → X,
      IsFutureInextendibleLipCausalFrom τ_or p β ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0)) ∧
      (∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β) t‖) ∧
      (∀ s ≥ 0, ∃ t ≥ 0, β t = γ s) ∧ (∀ t ≥ 0, ∃ s ≥ 0, γ s = β t) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  set v : ℝ → ℝ := fun r ↦ ‖curveVelocity I γ_w r‖
  have hv_nn : ∀ r : ℝ, 0 ≤ v r := fun _ ↦ norm_nonneg _
  have hloc : ∀ {B : ℝ}, 0 < B → IsLocalLipschitzCurveOn I γ (Icc 0 B) :=
    fun hB ↦ (hγ.isLipFutureCausalCurveOn le_rfl hB).isLocalLipschitzCurveOn
  have hint : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → IntervalIntegrable v volume x y := fun {x y} hx hxy ↦
    let B : ℝ := max y 1
    have hB : 0 < B := lt_max_of_lt_right one_pos
    (intervalIntegrable_norm_curveVelocity g_R (hloc hB) hB.le).mono_set
      (uIcc_subset_uIcc (uIcc_of_le hB.le ▸ ⟨hx, hxy.trans (le_max_left _ _)⟩)
        (uIcc_of_le hB.le ▸ ⟨hx.trans hxy, le_max_left _ _⟩))
  set ℓ : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, v r
  have hℓ0 : ℓ 0 = 0 := intervalIntegral.integral_same
  have hℓ_sub : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ℓ y - ℓ x = ∫ r in x..y, v r := fun hx hxy ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hx) (hint hx hxy)
    dsimp only [ℓ]; linarith
  have hv_pos : ∀ {B : ℝ}, 0 < B → ∀ᵐ r ∂(volume.restrict (Icc 0 B)), 0 < v r := fun hB ↦ by
    filter_upwards [((isLipFutureCausalCurveOn_iff _ _ _ _).mp
      (hγ.isLipFutureCausalCurveOn le_rfl hB)).2.2] with r ⟨hmd, hfc⟩
    dsimp only [v]; rw [norm_pos_iff]; intro hzero; apply hfc.ne_zero
    have hm := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := I) r
      (WithMetric.hasMFDerivAt_toWithMetric (g := g_R) (γ r)).mdifferentiableAt hmd
    have hcomp_v : curveVelocity I γ_w r =
        (mfderiv I I (WithMetric.toWithMetric g_R) (γ r)) (curveVelocity I γ r) := by
      rw [curveVelocity_apply, curveVelocity_apply, hm]; rfl
    rw [WithMetric.mfderiv_toWithMetric_apply] at hcomp_v
    change curveVelocity I γ r = 0; rw [← hcomp_v, hzero]; rfl
  have hℓ_strictMono : StrictMonoOn ℓ (Ici 0) := fun x hx y hy hxy ↦ by
    have hB : 0 < max y 1 := lt_max_of_lt_right one_pos
    rw [← sub_pos, hℓ_sub hx hxy.le, intervalIntegral.integral_of_le hxy.le,
      setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hv_nn) (hint hx hxy.le).1,
      pos_iff_ne_zero]
    have hae_pos : ∀ᵐ r ∂(volume.restrict (Ioc x y)), r ∈ Function.support v := by
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hx (le_max_left y 1))) le_rfl) (hv_pos hB)] with r hr
      exact hr.ne'
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_pos
    have hdiff_null : volume (Ioc x y \ Function.support v) = 0 := by
      have hae_sub :
          Ioc x y \ Function.support v ⊆ {r | ¬ (r ∈ Ioc x y → r ∈ Function.support v)} :=
        fun r hr h_imp ↦ hr.2 (h_imp hr.1)
      exact measure_mono_null hae_sub (ae_iff.mp hae_pos)
    intro hsupp0
    have hle1 : volume (Ioc x y) ≤
        volume (Function.support v ∩ Ioc x y) + volume (Ioc x y \ Function.support v) :=
      (measure_mono fun r hr ↦ by by_cases h : r ∈ Function.support v <;> simp [hr, h]).trans
        (measure_union_le _ _)
    rw [hsupp0, hdiff_null, add_zero, Real.volume_Ioc] at hle1
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).not_ge hle1
  have hℓ_lip_Icc : ∀ {B : ℝ}, 0 < B → ∃ C : ℝ≥0, LipschitzOnWith C ℓ (Icc 0 B) := fun {B} hB ↦ by
    obtain ⟨K, hlip_w⟩ := (hloc hB).lipschitzOnWith_withMetric g_R
    have hγw_B := isLocalLipschitzCurveOn_toWithMetric g_R (hloc hB)
    have hlip_pair : ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 B, x ≤ y →
        edist (ℓ x) (ℓ y) ≤ (K : ℝ≥0) * edist x y := fun x hx y hy hxy ↦ by
      have hℓ_nn : 0 ≤ ℓ y - ℓ x :=
        sub_nonneg.mpr (hℓ_strictMono.monotoneOn hx.1 hy.1 hxy)
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)],
        show |ℓ x - ℓ y| = ℓ y - ℓ x by rw [abs_sub_comm, abs_of_nonneg hℓ_nn],
        hℓ_sub hx.1 hxy, intervalIntegral.integral_of_le hxy, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc x y)), v r ≤ (K : ℝ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc hx.1 hy.2)) le_rfl) hγw_B.ae_mdifferentiableAt_Icc,
          ae_restrict_mem measurableSet_Ioo] with r hmd hr
        exact norm_curveVelocity_le_of_lipschitzOnWith g_R hlip_w
          ⟨hx.1.trans_lt hr.1, hr.2.trans_le hy.2⟩ hmd
      exact (setIntegral_mono_ae_restrict (hint hx.1 hxy).1
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae_le).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy, smul_eq_mul, mul_comm])
    exact ⟨K, fun x hx y hy ↦ (le_total x y).elim (hlip_pair x hx y hy) fun hyx ↦ by
      rw [edist_comm (ℓ x) (ℓ y), edist_comm x y]; exact hlip_pair y hy x hx hyx⟩
  have hdist_le_ℓ : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → dist (γ_w x) (γ_w y) ≤ ℓ y - ℓ x :=
    fun {x y} hx hxy ↦ by
      obtain ⟨K, hlip_w⟩ := (hloc (lt_max_of_lt_right (b := y) one_pos)).lipschitzOnWith_withMetric
        g_R
      have hd := dist_le_toReal_pathELength_of_lipschitzOnWith g_R hxy
        (hlip_w.mono (Icc_subset_Icc hx (le_max_left y 1)))
      have hpath : pathELength I γ_w x y = ENNReal.ofReal (ℓ y - ℓ x) := by
        rw [hℓ_sub hx hxy, intervalIntegral.integral_of_le hxy,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint hx hxy).1
            (Eventually.of_forall hv_nn),
          pathELength_eq_lintegral_mfderiv_Icc, ← restrict_Ioc_eq_restrict_Icc]
        refine lintegral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        dsimp only; rw [← ofReal_norm]; simp only [v, curveVelocity_apply]; rfl
      rwa [hpath, ENNReal.toReal_ofReal (sub_nonneg.mpr
        (hℓ_strictMono.monotoneOn hx (hx.trans hxy) hxy))] at hd
  have hℓ_top : Tendsto ℓ atTop atTop := by
    by_contra hnt; rw [tendsto_atTop_atTop] at hnt; push Not at hnt; obtain ⟨B, hB⟩ := hnt
    have hbdd : ∀ t ≥ 0, ℓ t ≤ B := fun t ht ↦
      let ⟨_, hut, huB⟩ := hB t; (hℓ_strictMono.monotoneOn ht (ht.trans hut) hut).trans huB.le
    have hseq_tend : Tendsto (fun n : ℕ ↦ ℓ n) atTop (𝓝 (⨆ n : ℕ, ℓ n)) :=
      tendsto_atTop_ciSup (fun m n hmn ↦ hℓ_strictMono.monotoneOn (Nat.cast_nonneg m)
        (Nat.cast_nonneg n) (by exact_mod_cast hmn)) ⟨B, mem_upperBounds.mpr fun _ ⟨n, hn⟩ ↦
          hn ▸ hbdd n (Nat.cast_nonneg n)⟩
    have hℓ_lim : Tendsto ℓ atTop (𝓝 (⨆ n : ℕ, ℓ n)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (hseq_tend.comp tendsto_nat_floor_atTop)
        ((hseq_tend.comp (tendsto_add_atTop_nat 1)).comp tendsto_nat_floor_atTop)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hℓ_strictMono.monotoneOn (Nat.cast_nonneg _) ht
          (Nat.floor_le ht)⟩)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hℓ_strictMono.monotoneOn ht
          (Nat.cast_nonneg (⌊t⌋₊ + 1)) (by exact_mod_cast (Nat.lt_floor_add_one t).le)⟩)
    have hcauchy : Cauchy (Filter.map γ_w atTop) := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨T₀', hT₀'⟩ :=
        eventually_atTop.mp (Metric.tendsto_nhds.mp hℓ_lim (ε / 2) (half_pos hε))
      let T₀ : ℝ := max T₀' 0
      refine ⟨γ_w '' Ici T₀, image_mem_map (Ici_mem_atTop T₀), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hx0 : 0 ≤ x := (le_max_right T₀' 0).trans hx
      have hy0 : 0 ≤ y := (le_max_right T₀' 0).trans hy
      have hx_e := hT₀' x ((le_max_left T₀' 0).trans hx)
      have hy_e := hT₀' y ((le_max_left T₀' 0).trans hy)
      rw [Real.dist_eq] at hx_e hy_e
      rcases le_total x y with hxy | hyx
      · linarith [hdist_le_ℓ hx0 hxy, abs_lt.mp hx_e, abs_lt.mp hy_e]
      · rw [dist_comm]; linarith [hdist_le_ℓ hy0 hyx, abs_lt.mp hx_e, abs_lt.mp hy_e]
    obtain ⟨z_w, hz_w⟩ := CompleteSpace.complete hcauchy
    exact hγ.not_tendsto ⟨z_w.ofWithMetric,
      WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp (Filter.tendsto_def.mpr
        fun s hs ↦ mem_map.mp (hz_w hs))⟩
  have hℓ_img : ℓ '' Ici 0 = Ici 0 := Subset.antisymm
    (by rintro _ ⟨t, ht, rfl⟩; exact hℓ0 ▸ hℓ_strictMono.monotoneOn self_mem_Ici ht ht)
    fun s hs ↦ by
      obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp hℓ_top s
      have hB : 0 < max T₀ 1 := lt_max_of_lt_right one_pos
      obtain ⟨C, hC⟩ := hℓ_lip_Icc hB
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hB.le hC.continuousOn
        ⟨by rw [hℓ0]; exact hs, hT₀ _ (le_max_left T₀ 1)⟩
      exact ⟨t, ht.1, hts⟩
  let φ : ℝ → ℝ := fun s ↦ if hs : s ∈ Ici (0 : ℝ) then
    Classical.choose (hℓ_img.symm.subset hs) else 0
  have hφ_nn : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ φ s := fun {s} hs ↦ by
    dsimp only [φ]; split_ifs with h
    exacts [(Classical.choose_spec (hℓ_img.symm.subset hs)).1, (h hs).elim]
  have hℓφ : ∀ {s : ℝ}, 0 ≤ s → ℓ (φ s) = s := fun {s} hs ↦ by
    dsimp only [φ]; split_ifs with h
    exacts [(Classical.choose_spec (hℓ_img.symm.subset hs)).2, (h hs).elim]
  have hφℓ : ∀ {t : ℝ}, 0 ≤ t → φ (ℓ t) = t := fun {t} ht ↦
    have hlt_nn : 0 ≤ ℓ t := hℓ0 ▸ hℓ_strictMono.monotoneOn self_mem_Ici ht ht
    hℓ_strictMono.injOn (hφ_nn hlt_nn) ht (hℓφ hlt_nn)
  have hφ0 : φ 0 = 0 := by have h := hφℓ (t := 0) le_rfl; rwa [hℓ0] at h
  have hφ_mono : StrictMonoOn φ (Ici 0) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    by_contra! hle
    have h1 := hℓ_strictMono.monotoneOn (hφ_nn hs₂) (hφ_nn hs₁) hle
    rw [hℓφ hs₁, hℓφ hs₂] at h1; linarith
  have hφ_cont : ContinuousOn φ (Ici 0) := fun s hs ↦ by
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    set t := φ s; have ht : 0 ≤ t := hφ_nn hs
    have hbelow : ∃ δ₁ > 0, ∀ s' ∈ Ici (0 : ℝ), s - δ₁ < s' → t - ε < φ s' := by
      rcases lt_or_ge 0 (t - ε) with ht0 | ht0
      · refine ⟨s - ℓ (t - ε), sub_pos.mpr (hℓφ hs ▸ hℓ_strictMono (mem_Ici.mpr ht0.le)
            (mem_Ici.mpr ht) (sub_lt_self t hε)), fun s' hs' hgt ↦ ?_⟩
        by_contra! hle
        have := hℓ_strictMono.monotoneOn (hφ_nn hs') (mem_Ici.mpr ht0.le) hle
        rw [hℓφ hs'] at this; linarith
      · rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
        · exact ⟨1, one_pos, fun s' hs' _ ↦ by have : t = 0 := hφ0; linarith [hφ_nn hs']⟩
        · exact ⟨s, hs_pos, fun s' hs' _ ↦ by
            have : 0 < φ s' := hφ0 ▸ hφ_mono self_mem_Ici hs' (by linarith); linarith⟩
    have habove : ∃ δ₂ > 0, ∀ s' ∈ Ici (0 : ℝ), s' < s + δ₂ → φ s' < t + ε := by
      refine ⟨ℓ (t + ε) - s, sub_pos.mpr (hℓφ hs ▸ hℓ_strictMono (mem_Ici.mpr ht)
          (mem_Ici.mpr (by linarith)) (by linarith)), fun s' hs' _ ↦ ?_⟩
      by_contra! hle
      have := hℓ_strictMono.monotoneOn (mem_Ici.mpr (by linarith)) (hφ_nn hs') hle
      rw [hℓφ hs'] at this; linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := hbelow; obtain ⟨δ₂, hδ₂, h2⟩ := habove
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' hd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hd ⊢
    exact ⟨by linarith [h1 s' hs' (by linarith [min_le_left δ₁ δ₂])],
      by linarith [h2 s' hs' (by linarith [min_le_right δ₁ δ₂])]⟩
  let β : ℝ → X := γ ∘ φ
  have hβ_pair : ∀ s₁ ∈ Ici (0 : ℝ), ∀ s₂ ∈ Ici (0 : ℝ), s₁ ≤ s₂ →
      edist ((WithMetric.toWithMetric g_R ∘ β) s₁) ((WithMetric.toWithMetric g_R ∘ β) s₂) ≤
        (1 : ℝ≥0) * edist s₁ s₂ := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq,
      show |s₁ - s₂| = s₂ - s₁ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)],
      ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal
      ((hdist_le_ℓ (hφ_nn hs₁) (hφ_mono.monotoneOn hs₁ hs₂ h12)).trans_eq
        (by rw [hℓφ hs₁, hℓφ hs₂]))
  have hβ_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) :=
    fun s₁ hs₁ s₂ hs₂ ↦ (le_total s₁ s₂).elim (hβ_pair s₁ hs₁ s₂ hs₂) fun h21 ↦ by
      rw [edist_comm ((WithMetric.toWithMetric g_R ∘ β) s₁), edist_comm s₁ s₂]
      exact hβ_pair s₂ hs₂ s₁ hs₁ h21
  have hβ_unit_and_fc : ∀ T > 0, IsLipFutureCausalCurveOn τ_or β 0 T ∧
      ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β) s‖ := fun T hT ↦ by
    let B : ℝ := φ T
    have hB_pos : 0 < B := hφ0 ▸ hφ_mono self_mem_Ici hT.le hT
    have hβ_loc : IsLocalLipschitzCurveOn I β (Icc 0 T) :=
      IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R (hβ_lip.mono Icc_subset_Ici_self)
    have hβw_loc := isLocalLipschitzCurveOn_toWithMetric g_R hβ_loc
    have hae_deriv_ℓ : ∀ᵐ t ∂(volume.restrict (Icc 0 B)), HasDerivAt ℓ (v t) t := by
      have hftc := IntervalIntegrable.ae_hasDerivAt_integral (hint le_rfl hB_pos.le)
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hftc] with t ht htmem
      exact ht (uIcc_of_le hB_pos.le ▸ htmem) 0 (uIcc_of_le hB_pos.le ▸ left_mem_Icc.mpr hB_pos.le)
    let Z₀ : Set ℝ := {t ∈ Icc 0 B | ¬ (MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
      IsFutureCausalVector τ_or (γ t) (curveVelocity I γ t) ∧ HasDerivAt ℓ (v t) t ∧ 0 < v t)}
    have hZ₀_null : volume Z₀ = 0 := by
      have hae_good : ∀ᵐ t ∂(volume.restrict (Icc 0 B)),
          MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
          IsFutureCausalVector τ_or (γ t) (curveVelocity I γ t) ∧
            HasDerivAt ℓ (v t) t ∧ 0 < v t := by
        filter_upwards [((isLipFutureCausalCurveOn_iff _ _ _ _).mp
          (hγ.isLipFutureCausalCurveOn le_rfl hB_pos)).2.2, hae_deriv_ℓ, hv_pos hB_pos]
          with t ⟨h1, h2⟩ h3 h4
        exact ⟨h1, h2, h3, h4⟩
      rw [ae_restrict_iff' measurableSet_Icc] at hae_good
      have hZ₀_sub : Z₀ ⊆ {t | ¬ (t ∈ Icc 0 B → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
          IsFutureCausalVector τ_or (γ t) (curveVelocity I γ t) ∧
            HasDerivAt ℓ (v t) t ∧ 0 < v t)} := fun t ht h_imp ↦ ht.2 (h_imp ht.1)
      exact measure_mono_null hZ₀_sub (ae_iff.mp hae_good)
    obtain ⟨C_lip, hC_lip⟩ := hℓ_lip_Icc hB_pos
    have hℓ_Z₀_null : volume (ℓ '' Z₀) = 0 :=
      (hC_lip.mono fun _ (ht : _ ∈ Z₀) ↦ ht.1).addHaar_image_eq_zero volume volume le_rfl hZ₀_null
    have hae_s : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
        (MDifferentiableAt 𝓘(ℝ, ℝ) I β s ∧ IsFutureCausalVector τ_or (β s) (curveVelocity I β s)) ∧
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β) s‖ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          hβ_loc.ae_mdifferentiableAt_Icc,
        ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          hβw_loc.ae_mdifferentiableAt_Icc,
        ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hℓ_Z₀_null)]
        with s hmd_β _ hs_oo hs_notZ
      have hs_nn : 0 ≤ s := hs_oo.1.le
      have hφs_mem : φ s ∈ Icc 0 B := ⟨hφ_nn hs_nn, hφ_mono.monotoneOn hs_nn hT.le hs_oo.2.le⟩
      have hnotZ : φ s ∉ Z₀ := fun hmem ↦ hs_notZ ⟨φ s, hmem, hℓφ hs_nn⟩
      have hgood : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) ∧
          IsFutureCausalVector τ_or (γ (φ s)) (curveVelocity I γ (φ s)) ∧
          HasDerivAt ℓ (v (φ s)) (φ s) ∧ 0 < v (φ s) := by
        by_contra hbad; exact hnotZ ⟨hφs_mem, hbad⟩
      obtain ⟨hmd_γ, hfc_γ, hℓ_deriv, hv_s_pos⟩ := hgood
      have hφ_deriv : HasDerivAt φ (v (φ s))⁻¹ s := hℓ_deriv.of_local_left_inverse
        (hφ_cont.continuousAt (Ici_mem_nhds hs_oo.1)) hv_s_pos.ne'
        (Filter.eventually_of_mem (Ici_mem_nhds hs_oo.1) fun _ hy ↦ hℓφ hy)
      have hvel_eq : curveVelocity I β s = (v (φ s))⁻¹ • curveVelocity I γ (φ s) :=
        curveVelocity_comp hφ_deriv hmd_γ
      have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ β) s =
          (v (φ s))⁻¹ • curveVelocity I γ_w (φ s) :=
        curveVelocity_comp (γ := γ_w) hφ_deriv
          ((WithMetric.hasMFDerivAt_toWithMetric (g := g_R) (γ (φ s))).mdifferentiableAt.comp
            (φ s) hmd_γ)
      refine ⟨⟨hmd_β, hvel_eq ▸ hfc_γ.smul (inv_pos.mpr hv_s_pos)⟩, ?_⟩
      rw [hvel_w, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv_s_pos).le,
        inv_mul_cancel₀ hv_s_pos.ne']
    exact ⟨(isLipFutureCausalCurveOn_iff _ _ _ _).mpr ⟨hT, hβ_loc, hae_s.mono fun _ h ↦ h.1⟩,
      hae_s.mono fun _ h ↦ h.2⟩
  refine ⟨β, ⟨by simp [β, hφ0, hγ.zero_eq], fun a b ha hab ↦
      (hβ_unit_and_fc b (ha.trans_lt hab)).1.mono ha hab le_rfl, fun ⟨q, hq⟩ ↦ hγ.not_tendsto
        ⟨q, (hq.comp hℓ_top).congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ by
          simp only [Function.comp_apply, β, hφℓ ht]⟩)⟩⟩,
    hβ_lip, fun T hT ↦ (hβ_unit_and_fc T hT).2,
    fun s hs ↦ ⟨ℓ s, hℓ0 ▸ hℓ_strictMono.monotoneOn self_mem_Ici hs hs, by simp [β, hφℓ hs]⟩,
    fun t ht ↦ ⟨φ t, hφ_nn ht, rfl⟩⟩

/-- Every past-inextendible locally Lipschitz causal curve starting at `q` admits a
past-inextendible locally Lipschitz causal reparametrization `β` starting at `q` that is
`1`-Lipschitz on `[0, ∞)` into `WithMetric g_R`, has `1 ≤ ‖curveVelocity ...‖` a.e. on every
`[0, T]` (`T > 0`), and has the same forward image `β '' Ici 0 = η '' Ici 0`. -/
theorem exists_unitSpeed_reparam_isPastInextendibleLipCausalFrom [T2Space X]
    [PreconnectedSpace X] [I.Boundaryless] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {q : X} {η : ℝ → X} (hη : IsPastInextendibleLipCausalFrom τ_or q η) :
    ∃ β : ℝ → X,
      IsPastInextendibleLipCausalFrom τ_or q β ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0)) ∧
      (∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β) t‖) ∧
      (∀ s ≥ 0, ∃ t ≥ 0, β t = η s) ∧ (∀ t ≥ 0, ∃ s ≥ 0, η s = β t) := by
  obtain ⟨β, hβ, hlip, hspeed, himg1, himg2⟩ :=
    exists_unitSpeed_reparam_isFutureInextendibleLipCausalFrom
      (Lorentzian.reverseTimeOrientation τ_or)
      g_R hcomp ((isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation τ_or q η).mp hη)
  exact ⟨β, (isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation τ_or q β).mpr hβ,
    hlip, hspeed, himg1, himg2⟩

/-- Under any time function on a smooth Lorentzian spacetime, no future-inextendible locally
Lipschitz causal curve maps `[0, ∞)` into a compact set `K`. -/
theorem not_mapsTo_isCompact_of_isFutureInextendibleLipCausalFrom [T2Space X]
    [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {K : Set X} (hK : IsCompact K) {p : X} {γ : ℝ → X}
    (hγ : IsFutureInextendibleLipCausalFrom τ_or p γ) : ¬ MapsTo γ (Ici 0) K := by
  intro hmaps
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨β, hβ, hβ_lip, hβ_speed, -, himg2⟩ :=
    exists_unitSpeed_reparam_isFutureInextendibleLipCausalFrom τ_or g_R hcomp hγ
  have hβ_maps : MapsTo β (Ici 0) K := fun t ht ↦
    let ⟨s, hs, hst⟩ := himg2 t ht; hst ▸ hmaps hs
  let β_seq : ℕ → ℝ → X := fun k t ↦ β (k + t)
  have hseq_maps : ∀ k, MapsTo (β_seq k) (Icc 0 1) K :=
    fun k _ ht ↦ hβ_maps (add_nonneg (Nat.cast_nonneg k) ht.1)
  have hseq_lip : ∀ k, LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Icc 0 1) :=
    fun k _ hs _ ht ↦ by
      simpa only [Function.comp_apply, β_seq, edist_dist, Real.dist_eq, add_sub_add_left_eq_sub]
        using hβ_lip (add_nonneg (Nat.cast_nonneg k) hs.1) (add_nonneg (Nat.cast_nonneg k) ht.1)
  have hseq_fc : ∀ k, IsLipFutureCausalCurveOn τ_or (β_seq k) 0 1 :=
    fun k ↦ (hβ.shift (Nat.cast_nonneg k)).isLipFutureCausalCurveOn le_rfl one_pos
  have hseq_speed : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc 0 1)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖ := fun k ↦ by
    have hmp := measurePreserving_add_left volume (k : ℝ)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Icc).mp
      (hβ_speed (k + 1) (by positivity)))] with t ht ht_mem
    have hk_mem : (k : ℝ) + t ∈ Icc 0 ((k : ℝ) + 1) :=
      ⟨add_nonneg (Nat.cast_nonneg k) ht_mem.1, add_le_add_right ht_mem.2 (k : ℝ)⟩
    by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ β) ((k : ℝ) + t)
    · have heq := curveVelocity_comp ((hasDerivAt_id t).const_add (k : ℝ)) hmd
      change curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t =
        (1 : ℝ) • curveVelocity I (WithMetric.toWithMetric g_R ∘ β) ((k : ℝ) + t) at heq
      rw [heq, one_smul]; exact ht hk_mem
    · have hzero := ht hk_mem
      rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd] at hzero
      change 1 ≤ ‖(0 : TangentSpace I _)‖ at hzero; rw [norm_zero] at hzero; linarith
  obtain ⟨β_lim, φ, hφ_mono, -, hlim_lip, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith_withMetric g_R hK hseq_maps hseq_lip
  have hlim_fc : IsLipFutureCausalCurveOn τ_or β_lim 0 1 :=
    isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc hg τ_or g_R one_pos
      (fun k ↦ hseq_fc (φ k))
      (IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hlim_lip) one_pos
      (fun k ↦ hseq_speed (φ k)) hunif
  have hlt : τ (β_lim 0) < τ (β_lim 1) := hτ.strictMono_of_isLipFutureCausalCurveOn hlim_fc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) one_pos
  let u : ℕ → ℝ := fun m ↦ τ (β m)
  have hu_mono : Monotone u := fun m n hmn ↦
    (IsTimeFunction.strictMonoOn_of_isFutureInextendibleLipCausalFrom hτ hβ).monotoneOn
      (Nat.cast_nonneg m) (Nat.cast_nonneg n) (by exact_mod_cast hmn)
  obtain ⟨M_up, hM_up⟩ := (hK.image hτ.continuous).bddAbove
  have hu_tend : Tendsto u atTop (𝓝 (⨆ m : ℕ, u m)) := tendsto_atTop_ciSup hu_mono
    ⟨M_up, mem_upperBounds.mpr fun _ ⟨m, hm⟩ ↦
      hm ▸ hM_up (mem_image_of_mem τ (hβ_maps (Nat.cast_nonneg m)))⟩
  have h0_tend : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 (τ (β_lim 0))) :=
    (hτ.continuous.continuousAt.tendsto.comp ((WithMetric.continuous_ofWithMetric.continuousAt
      ).tendsto.comp (hunif.tendsto_at (left_mem_Icc.mpr zero_le_one)))).congr
      fun k ↦ by simp [u, β_seq]
  have h1_tend : Tendsto (fun k ↦ u (φ k + 1)) atTop (𝓝 (τ (β_lim 1))) :=
    (hτ.continuous.continuousAt.tendsto.comp ((WithMetric.continuous_ofWithMetric.continuousAt
      ).tendsto.comp (hunif.tendsto_at (right_mem_Icc.mpr zero_le_one)))).congr
      fun k ↦ by simp [u, β_seq]
  have heq0 := tendsto_nhds_unique h0_tend (hu_tend.comp hφ_mono.tendsto_atTop)
  have heq1 := tendsto_nhds_unique h1_tend
    (hu_tend.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
  linarith

/-- Under any time function on a smooth Lorentzian spacetime, no past-inextendible locally
Lipschitz causal curve maps `[0, ∞)` into a compact set `K`. -/
theorem not_mapsTo_isCompact_of_isPastInextendibleLipCausalFrom [T2Space X]
    [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {K : Set X} (hK : IsCompact K) {q : X} {η : ℝ → X}
    (hη : IsPastInextendibleLipCausalFrom τ_or q η) : ¬ MapsTo η (Ici 0) K :=
  not_mapsTo_isCompact_of_isFutureInextendibleLipCausalFrom hg
    (isTimeFunction_reverseTimeOrientation_neg hτ) hK
    ((isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation τ_or q η).mp hη)

end UnitSpeedAndNoImprisonment

end Manifold

end
