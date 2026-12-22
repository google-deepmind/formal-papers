/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.HalfInextendibleCurve
public import PaperLib.Geometry.Lorentzian.NullDistance

import PaperLib.Geometry.Lorentzian.LimitCurve
import PaperLib.Geometry.Lorentzian.NullDistanceTopology
import PaperLib.Geometry.Lorentzian.PiecewiseCausalCone
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import PaperLib.Geometry.Lorentzian.TimelikeFlow
import PaperLib.Geometry.Lorentzian.UnitSpeedCurve
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Global Causality Encoding for Sormani--Vega Null Distance

Global level-set criterion under which a locally anti-Lipschitz time function `τ : X → ℝ` and its
Sormani--Vega null distance `nullDist τ_or τ` globally encode the Lipschitz causal relation
(`Manifold.EncodesCausality`), proved under standard Lean axioms.

## Main declarations

* `Manifold.EncodesCausality`: global causality encoding `LipCausalLe τ_or p q ↔
  nullDist τ_or τ p q = τ q - τ p`, with unfolding/equivalence API (`encodesCausality_def`,
  `encodesCausality_iff`, `encodesCausality_iff_nullDistRel`).
* `Manifold.encodesCausality_of_forall_pastInextendible_meets_levelSet`: master level-set
  criterion showing that a locally anti-Lipschitz time function encodes causality whenever every
  level set `τ ⁻¹' {a}` (`a ∈ range τ`) intersects every past-inextendible locally Lipschitz causal
  curve starting in `{q | a ≤ τ q}`.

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

/-! ### 1. Global Causality Encoding -/

section DefsAndBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- A real-valued function `τ : X → ℝ` **encodes causality** on `(X, g, τ_or)` if for all
`p, q : X`, `LipCausalLe τ_or p q` holds if and only if `nullDist τ_or τ p q = τ q - τ p`. -/
def EncodesCausality (τ_or : TimeOrientation g) (τ : X → ℝ) : Prop :=
  ∀ p q : X, LipCausalLe τ_or p q ↔ nullDist τ_or τ p q = τ q - τ p

theorem encodesCausality_def (τ_or : TimeOrientation g) (τ : X → ℝ) :
    EncodesCausality τ_or τ ↔
      ∀ p q : X, LipCausalLe τ_or p q ↔ nullDist τ_or τ p q = τ q - τ p := Iff.rfl

@[simp, grind =]
theorem encodesCausality_iff (τ_or : TimeOrientation g) (τ : X → ℝ) :
    EncodesCausality τ_or τ ↔
      ∀ p q : X, LipCausalLe τ_or p q ↔ nullDist τ_or τ p q = τ q - τ p := Iff.rfl

/-- On a preconnected finite-dimensional boundaryless manifold, a time function `τ` encodes
causality if and only if `LipCausalLe τ_or` agrees with `nullDistRel τ_or τ`. -/
theorem encodesCausality_iff_nullDistRel [FiniteDimensional ℝ E] [I.Boundaryless]
    [PreconnectedSpace X] {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) :
    EncodesCausality τ_or τ ↔ ∀ p q : X, LipCausalLe τ_or p q ↔ nullDistRel τ_or τ p q := by
  simp only [encodesCausality_iff, nullDistRel_iff_of_preconnected τ_or hτ]

end DefsAndBasic

/-! ### 2. Level-Set Criterion for Global Causality Encoding -/

section CausalityEncodingCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

omit [FiniteDimensional ℝ E] in
private theorem lipschitzOnWith_one_union {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y} {s₁ s₂ : Set ℝ} {b : ℝ} (hb₁ : b ∈ s₁) (hb₂ : b ∈ s₂)
    (hs₁ : ∀ x ∈ s₁, x ≤ b) (hs₂ : ∀ y ∈ s₂, b ≤ y)
    (h₁ : LipschitzOnWith 1 f s₁) (h₂ : LipschitzOnWith 1 f s₂) :
    LipschitzOnWith 1 f (s₁ ∪ s₂) := by
  have hcross : ∀ {u v : ℝ}, u ∈ s₁ → v ∈ s₂ → edist (f u) (f v) ≤ 1 * edist u v :=
    fun {u v} hu hv ↦ by
      have htri := (edist_triangle (f u) (f b) (f v)).trans (add_le_add (h₁ hu hb₁) (h₂ hb₂ hv))
      simp only [ENNReal.coe_one, one_mul, edist_dist] at htri ⊢
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg] at htri
      refine htri.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hs₁ u hu)), abs_of_nonpos (sub_nonpos.mpr (hs₂ v hv)),
        abs_of_nonpos (sub_nonpos.mpr ((hs₁ u hu).trans (hs₂ v hv)))]
      ring
  rintro x (hx | hx) y (hy | hy)
  · exact h₁ hx hy
  · exact hcross hx hy
  · rw [edist_comm (f x) (f y), edist_comm x y]; exact hcross hy hx
  · exact h₂ hx hy

private theorem norm_curveVelocity_le_one_of_lipschitzOnWith [T2Space X] [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ_w : ℝ → WithMetric g_R} {a b t : ℝ}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 γ_w (Icc a b))
    (ht : t ∈ Ioo a b) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t) :
    ‖curveVelocity I γ_w t‖ ≤ 1 := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t) hr
    (F := TangentSpace I (γ_w t))
  have hcomp : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
    (hmd.continuousAt.tendsto.comp ((continuous_const_add t).tendsto' 0 t (add_zero t))).mono_left
      nhdsWithin_le_nhds
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
    exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
  have hchart := hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
  let L : E →L[ℝ] TangentSpace I (γ_w t) :=
    (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
  have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
      extChartAt I (γ_w t) (γ_w t))‖) (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) := by
    have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
        (𝓝[>] 0) (𝓝 (curveVelocity I γ_w t)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by
          simp only [mem_compl_iff, mem_singleton_iff]; linarith)
    have htr_L := (L.continuous.continuousAt.tendsto.comp htr).norm
    change Tendsto
      (fun h : ℝ ↦ ‖L (slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))‖)
      (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) at htr_L
    simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using
      htr_L
  refine le_of_tendsto hslope ?_
  filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
  have hbound := hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
  have hdist : edist (γ_w t) (γ_w (t + h)) ≤ ENNReal.ofReal h :=
    (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans_eq <| by
      rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, show t - (t + h) = -h by ring,
        abs_neg, abs_of_pos hpos]
  have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
  have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
      ENNReal.ofReal (r * h) := calc
    ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ
        ≤ ENNReal.ofReal r * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
            edist (γ_w t) (γ_w (t + h)) := hbound
    _ ≤ ENNReal.ofReal r * 1 * ENNReal.ofReal h := by gcongr
    _ = ENNReal.ofReal (r * h) := by rw [mul_one, ENNReal.ofReal_mul hrpos.le]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp [hpos.ne'])

private theorem ae_one_le_norm_curveVelocity_of_pathELength [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc a b))
    (hlen : pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b = ENNReal.ofReal (b - a)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hloc := IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hlip
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hnorm_mf : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ = ‖curveVelocity I γ_w t‖ :=
    fun _ ↦ by simp only [curveVelocity_apply]; rfl
  have hf_le : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ ≤ (1 : ℝ≥0∞) := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        hloc.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t hmd ht
    have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t :=
      (WithMetric.hasMFDerivAt_toWithMetric (g := g_R) (γ t)).mdifferentiableAt.comp t hmd
    rw [← ofReal_norm, hnorm_mf]
    exact ENNReal.ofReal_le_one.mpr (norm_curveVelocity_le_one_of_lipschitzOnWith g_R hlip ht hmd_w)
  have hint_eq : ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ = ENNReal.ofReal (b - a) := by
    rwa [← pathELength_eq_lintegral_mfderiv_Ioo]
  have hint_one : ∫⁻ _ in Ioo a b, (1 : ℝ≥0∞) = ENNReal.ofReal (b - a) := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, one_mul]
  have hae_eq := ae_eq_of_ae_le_of_lintegral_le hf_le
    (by rw [hint_eq]; exact ENNReal.ofReal_ne_top) aemeasurable_const (by rw [hint_eq, hint_one])
  filter_upwards [hae_eq] with t ht
  rw [← ofReal_norm, hnorm_mf] at ht
  have h1 := ht.ge
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h1

private theorem ae_one_le_norm_curveVelocity_congr
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ₁ γ₂ : ℝ → WithMetric g_R} {a b : ℝ} (heq : EqOn γ₁ γ₂ (Icc a b))
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ ‖curveVelocity I γ₂ t‖) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ ‖curveVelocity I γ₁ t‖ := by
  have hnorm : ∀ {x y : WithMetric g_R} (_ : x = y) {u : TangentSpace I x} {w : TangentSpace I y},
      HEq u w → ‖u‖ = ‖w‖ := by rintro _ _ rfl _ _ rfl; rfl
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at h ⊢
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hoo
  have hev : γ₁ =ᶠ[𝓝 t] γ₂ := eventuallyEq_of_mem (Icc_mem_nhds hoo.1 hoo.2) heq
  rwa [hnorm (heq (Ioo_subset_Icc_self hoo)) (heq_of_eq hev.curveVelocity_eq)]

private theorem ae_one_le_norm_curveVelocity_shift_of_pathELength [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {c L : ℝ}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L))
    (hlen : pathELength I (WithMetric.toWithMetric g_R ∘ γ) 0 L = ENNReal.ofReal L) :
    ∀ᵐ t ∂(volume.restrict (Icc c (c + L))),
      1 ≤ ‖curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t‖ := by
  have h := ae_one_le_norm_curveVelocity_of_pathELength g_R hlip
    (by simpa only [sub_zero] using hlen)
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - c) volume volume :=
    measurePreserving_sub_right volume c
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hmp.quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).mp h)] with t ht hmem
  have hsub_mem : t - c ∈ Icc 0 L := ⟨sub_nonneg.mpr hmem.1.le, by linarith [hmem.2]⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) (t - c)
  · have heq := curveVelocity_comp hderiv hmd
    change curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t =
      (1 : ℝ) • curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (t - c) at heq
    rw [heq, one_smul]; exact ht hsub_mem
  · have hzero := ht hsub_mem
    rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd] at hzero
    change 1 ≤ ‖(0 : TangentSpace I _)‖ at hzero; rw [norm_zero] at hzero; linarith

omit [FiniteDimensional ℝ E] in
private theorem inCoordinates_self_apply {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (x₀ : X) (u v : E) : g.inCoordinates x₀ x₀ u v = g x₀ u v := by
  let e := trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
  have hx₀_base : x₀ ∈ e.baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
  have hsymm : ∀ w : E, e.symmL ℝ x₀ w = w := fun w ↦ by
    have h2 := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hx₀_base
      (w : TangentSpace I x₀)
    rwa [continuousLinearMapAt_trivializationAt_self x₀ w] at h2
  rw [g.inCoordinates_apply x₀ hx₀_base u v, ← Trivialization.symmL_apply (R := ℝ) e hx₀_base,
    ← Trivialization.symmL_apply (R := ℝ) e hx₀_base, hsymm u, hsymm v]

omit [FiniteDimensional ℝ E] in
private theorem continuousLinearMapAt_reverse_self
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g) (x₀ : X) :
    (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀).continuousLinearMapAt ℝ x₀
      (reverseTimeOrientation τ_or x₀) = (reverseTimeOrientation τ_or x₀ : E) :=
  continuousLinearMapAt_trivializationAt_self x₀ (reverseTimeOrientation τ_or x₀)

omit [FiniteDimensional ℝ E] in
private theorem null_excess_nonneg_and_mono
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) {δ : ℝ → X} {a b s₁ s₂ : ℝ}
    (hδ : IsLipPiecewiseCausalCurveOn τ_or δ a b) (has : a ≤ s₁) (hs : s₁ < s₂) (hsb : s₂ ≤ b) :
    0 ≤ nullLength τ δ s₁ s₂ + (τ (δ s₂) - τ (δ s₁)) ∧
      nullLength τ δ s₁ s₂ + (τ (δ s₂) - τ (δ s₁)) ≤
        nullLength τ δ a b + (τ (δ b) - τ (δ a)) := by
  have h12 := hδ.mono has hs hsb
  have hnn12 : 0 ≤ nullLength τ δ s₁ s₂ + (τ (δ s₂) - τ (δ s₁)) := by
    have ha := abs_sub_le_nullLength hτ h12
    linarith [neg_le_abs (τ (δ s₂) - τ (δ s₁))]
  refine ⟨hnn12, ?_⟩
  have hne : nullELength τ δ a b ≠ ⊤ := nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ hδ
  have hne1 : nullELength τ δ a s₂ ≠ ⊤ :=
    hsb.eq_or_lt.elim (fun h ↦ h ▸ hne) fun h ↦
      nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ (hδ.mono le_rfl (has.trans_lt hs) hsb)
  have hnn_a1 : 0 ≤ nullLength τ δ a s₁ + (τ (δ s₁) - τ (δ a)) :=
    has.eq_or_lt.elim (fun h ↦ by subst h; simp) fun ha1 ↦ by
      have ha := abs_sub_le_nullLength hτ (hδ.mono le_rfl ha1 (hs.le.trans hsb))
      linarith [neg_le_abs (τ (δ s₁) - τ (δ a))]
  have hnn_2b : 0 ≤ nullLength τ δ s₂ b + (τ (δ b) - τ (δ s₂)) :=
    hsb.eq_or_lt.elim (fun h ↦ by subst h; simp) fun h2b ↦ by
      have ha := abs_sub_le_nullLength hτ (hδ.mono (has.trans hs.le) h2b le_rfl)
      linarith [neg_le_abs (τ (δ b) - τ (δ s₂))]
  have hsplit1 : nullLength τ δ a s₁ + nullLength τ δ s₁ s₂ = nullLength τ δ a s₂ :=
    nullLength_add_of_mem_Icc τ δ has hs.le hne1
  have hsplit2 : nullLength τ δ a s₂ + nullLength τ δ s₂ b = nullLength τ δ a b :=
    nullLength_add_of_mem_Icc τ δ (has.trans hs.le) hsb hne
  linarith

private theorem exists_subseq_of_frequently {P : ℕ → Prop} (h : ∃ᶠ k in atTop, P k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  have hstep : ∀ n : ℕ, ∃ k > n, P k := fun n ↦ by
    obtain ⟨k, hk_ge, hk⟩ := Filter.frequently_atTop.mp h (n + 1)
    exact ⟨k, hk_ge, hk⟩
  choose next_k hnext_gt hnext_P using hstep
  let φ : ℕ → ℕ := Nat.rec (next_k 0) (fun _ prev ↦ next_k prev)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_P 0
  | succ k => exact hnext_P (φ k)

private theorem chart_cone_limit_bound [T2Space X] [PreconnectedSpace X] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ_seq : ℕ → ℝ → X} {γ_lim : ℝ → X} {φ : ℕ → ℕ} {ε_seq : ℕ → ℝ}
    (hφ : StrictMono φ) (hε_tend : Tendsto ε_seq atTop (𝓝 0))
    (h_pc : ∀ k (T : ℝ), 0 < T → IsLipPiecewiseCausalCurveOn τ_or (γ_seq k) 0 T)
    (h_speed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ_seq k) t‖)
    (h_exc : ∀ k (T : ℝ), 0 < T →
      nullLength τ (γ_seq k) 0 T + (τ (γ_seq k T) - τ (γ_seq k 0)) ≤ ε_seq k)
    (h_unif : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ γ_seq (φ k))
        (WithMetric.toWithMetric g_R ∘ γ_lim) atTop (Icc 0 T))
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    ∃ (r c₁ : ℝ), 0 < r ∧ 0 < c₁ ∧
      ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ < s₂ →
        (∀ t ∈ Icc s₁ s₂,
          dist (WithMetric.toWithMetric g_R (γ_lim t)) (WithMetric.toWithMetric g_R x₀) < r / 2) →
        let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
        let T_neg : E := reverseTimeOrientation τ_or x₀
        let a₀ : ℝ := -g₀ T_neg T_neg
        let Δ : E := extChartAt I x₀ (γ_lim s₂) - extChartAt I x₀ (γ_lim s₁)
        let P : E := Δ - ((-g₀ T_neg Δ) / a₀) • T_neg
        c₁ * (s₂ - s₁) ≤ -g₀ T_neg Δ ∧
        Real.sqrt (g₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg Δ) / a₀) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨U₁, c₁_f, hU₁_nhds, hU₁_src, hc₁_f, hcone_f⟩ :=
    exists_nhds_chart_cone_bounds hg τ_or g_R x₀ one_pos
  obtain ⟨U₂, c₁_p, hU₂_nhds, _, hc₁_p, hcone_p⟩ :=
    exists_nhds_chart_cone_bounds hg (reverseTimeOrientation τ_or) g_R x₀ hε
  obtain ⟨V, C_lip, hV_nhds, _, hC_lip, hlip_chart⟩ :=
    exists_nhds_extChartAt_lip_withMetric g_R x₀
  obtain ⟨U₃, hU₃_nhds, C, hC_ge, hanti⟩ :=
    ((isLocallyAntiLipschitzTimeFunction_iff τ_or g_R τ).mp
      (hτ.of_riemannianMetric h g_R)).2 x₀
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  let U : Set X := U₁ ∩ U₂ ∩ V ∩ U₃
  have hU_nhds : U ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (inter_mem hU₁_nhds hU₂_nhds) hV_nhds) hU₃_nhds
  have hU_w : WithMetric.ofWithMetric ⁻¹' U ∈ 𝓝 (WithMetric.toWithMetric g_R x₀) :=
    WithMetric.continuous_ofWithMetric.continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_w
  refine ⟨r, min c₁_f c₁_p, hr, lt_min hc₁_f hc₁_p, fun {s₁ s₂} hs₁ hs₁₂ hball ↦ ?_⟩
  let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
  let T_pos : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
    ).continuousLinearMapAt ℝ x₀ (τ_or x₀)
  let T_neg : E := reverseTimeOrientation τ_or x₀
  let a₀ : ℝ := -g₀ T_neg T_neg
  let Δ : E := extChartAt I x₀ (γ_lim s₂) - extChartAt I x₀ (γ_lim s₁)
  let P : E := Δ - ((-g₀ T_neg Δ) / a₀) • T_neg
  let c₁ : ℝ := min c₁_f c₁_p
  have hc₁_pos : 0 < c₁ := lt_min hc₁_f hc₁_p
  let M_W : ℝ := C_lip * C / 2
  let M_time : ℝ := (‖g₀ T_pos‖ + 1) * M_W / c₁
  have hMW_nn : 0 ≤ M_W := by positivity
  have hMt_nn : 0 ≤ M_time := by positivity
  have hs₂_pos : 0 < s₂ := hs₁.trans_lt hs₁₂
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (h_unif s₂ hs₂_pos) (r / 2) (half_pos hr))
  have hk_maps : ∀ k ≥ K, MapsTo (γ_seq (φ k)) (Icc s₁ s₂) U := fun k hk t ht ↦ by
    have hk_d : dist (WithMetric.toWithMetric g_R (γ_seq (φ k) t))
        (WithMetric.toWithMetric g_R (γ_lim t)) < r / 2 := by
      rw [dist_comm]; exact hK k hk t ⟨hs₁.trans ht.1, ht.2⟩
    exact hr_ball (Metric.mem_ball.mpr
      ((dist_triangle _ (WithMetric.toWithMetric g_R (γ_lim t)) _).trans_lt
        (by linarith [hball t ht])))
  have h_decomp : ∀ k : ℕ, ∃ (Δ_R Δ_W : E) (L_W : ℝ), K ≤ k →
      extChartAt I x₀ (γ_seq (φ k) s₂) - extChartAt I x₀ (γ_seq (φ k) s₁) = Δ_R + Δ_W ∧
      0 ≤ L_W ∧ L_W ≤ M_time * ε_seq (φ k) ∧ ‖Δ_W‖ ≤ M_W * ε_seq (φ k) ∧
      c₁ * ((s₂ - s₁) - L_W) ≤ -g₀ T_neg Δ_R ∧
      Real.sqrt (g₀ (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg)
        (Δ_R - ((-g₀ T_neg Δ_R) / a₀) • T_neg)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg Δ_R) / a₀) := fun k ↦ by
    by_cases hk : K ≤ k
    · have hpc_k := (h_pc (φ k) s₂ hs₂_pos).mono hs₁ hs₁₂ le_rfl
      have hsp_k := ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hs₁) le_rfl)
        (h_speed (φ k) s₂ hs₂_pos)
      obtain ⟨Δ_R, Δ_W, L_W, heq, hL_nn, hL_le, hW_le, h_time, _, h_cone⟩ :=
        piecewise_cone_decomposition hg hτ.isTimeFunction g_R hc₁_pos hC hC_lip (U := U)
          (fun _ hy ↦ hU₁_src hy.1.1.1)
          (fun y hy v hv ↦ (mul_le_mul_of_nonneg_right (min_le_left c₁_f c₁_p)
            (Real.sqrt_nonneg _)).trans (hcone_f y hy.1.1.1 v hv).1)
          (fun y hy v hv ↦
            let hd := hcone_p y hy.1.1.2 v hv
            ⟨(mul_le_mul_of_nonneg_right (min_le_right c₁_f c₁_p) (Real.sqrt_nonneg _)).trans
              hd.1, hd.2⟩)
          (fun y₁ hy₁ y₂ hy₂ ↦ hlip_chart y₁ hy₁.1.2 y₂ hy₂.1.2)
          (fun y₁ hy₁ y₂ hy₂ hpq ↦ hanti y₁ hy₁.2 y₂ hy₂.2 hpq)
          hpc_k (hk_maps k hk) hsp_k
      obtain ⟨-, hexc_mono⟩ := null_excess_nonneg_and_mono hτ.isTimeFunction
        (h_pc (φ k) s₂ hs₂_pos) hs₁ hs₁₂ le_rfl
      have hexc_le : nullLength τ (γ_seq (φ k)) s₁ s₂ +
          (τ (γ_seq (φ k) s₂) - τ (γ_seq (φ k) s₁)) ≤ ε_seq (φ k) :=
        hexc_mono.trans (h_exc (φ k) s₂ hs₂_pos)
      rw [continuousLinearMapAt_reverse_self τ_or x₀] at h_time h_cone
      exact ⟨Δ_R, Δ_W, L_W, fun _ ↦ ⟨heq, hL_nn,
        hL_le.trans (mul_le_mul_of_nonneg_left hexc_le hMt_nn),
        hW_le.trans (mul_le_mul_of_nonneg_left hexc_le hMW_nn), h_time, h_cone⟩⟩
    · exact ⟨0, 0, 0, fun h' ↦ (hk h').elim⟩
  choose Δ_R Δ_W L_W hspec using h_decomp
  have hε_sub : Tendsto (fun k ↦ ε_seq (φ k)) atTop (𝓝 0) := hε_tend.comp hφ.tendsto_atTop
  have hLW_tend : Tendsto L_W atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [mul_zero] using hε_sub.const_mul M_time)
    (eventually_atTop.mpr ⟨K, fun k hk ↦ (hspec k hk).2.1⟩)
    (eventually_atTop.mpr ⟨K, fun k hk ↦ (hspec k hk).2.2.1⟩)
  have hDW_tend : Tendsto Δ_W atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hε_sub.const_mul M_W)
      (Eventually.of_forall fun k ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨K, fun k hk ↦ (hspec k hk).2.2.2.1⟩)
  have hpt_tend : ∀ t ∈ Icc s₁ s₂,
      Tendsto (fun k ↦ extChartAt I x₀ (γ_seq (φ k) t)) atTop (𝓝 (extChartAt I x₀ (γ_lim t))) :=
    fun t ht ↦ ((continuousOn_extChartAt x₀).continuousAt
      ((isOpen_extChartAt_source (I := I) x₀).mem_nhds
        (by simpa using hU₁_src (hr_ball (Metric.mem_ball.mpr
          ((hball t ht).trans (half_lt_self hr)))).1.1.1))).tendsto.comp
      ((WithMetric.continuous_ofWithMetric.tendsto _).comp
        ((h_unif s₂ hs₂_pos).tendsto_at ⟨hs₁.trans ht.1, ht.2⟩))
  have hΔ_eq : Δ_R =ᶠ[atTop]
      fun k ↦ (extChartAt I x₀ (γ_seq (φ k) s₂) - extChartAt I x₀ (γ_seq (φ k) s₁)) - Δ_W k :=
    eventually_atTop.mpr ⟨K, fun k hk ↦ by dsimp only; rw [(hspec k hk).1, add_sub_cancel_right]⟩
  have hDR_tend : Tendsto Δ_R atTop (𝓝 Δ) := by
    simpa only [sub_zero] using
      (((hpt_tend s₂ (right_mem_Icc.mpr hs₁₂.le)).sub
        (hpt_tend s₁ (left_mem_Icc.mpr hs₁₂.le))).sub hDW_tend).congr' hΔ_eq.symm
  have h_res_time : c₁ * (s₂ - s₁) ≤ -g₀ T_neg Δ :=
    le_of_tendsto_of_tendsto
      (by simpa only [sub_zero] using (tendsto_const_nhds.sub hLW_tend).const_mul c₁)
      ((g₀ T_neg).continuous.neg.continuousAt.tendsto.comp hDR_tend)
      (eventually_atTop.mpr ⟨K, fun k hk ↦ (hspec k hk).2.2.2.2.1⟩)
  let P_map : E → E := fun w ↦ w - ((-g₀ T_neg w) / a₀) • T_neg
  have hP_cont : Continuous P_map := continuous_id.sub
    ((((g₀ T_neg).continuous.neg.div_const a₀)).smul continuous_const)
  have h_res_cone : Real.sqrt (g₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * ((-g₀ T_neg Δ) / a₀) :=
    le_of_tendsto_of_tendsto
      ((g₀.continuous₂.comp (hP_cont.prodMk hP_cont)).sqrt.continuousAt.tendsto.comp hDR_tend)
      ((((g₀ T_neg).continuous.neg.div_const a₀).const_mul
        ((1 + ε) * Real.sqrt a₀)).continuousAt.tendsto.comp hDR_tend)
      (eventually_atTop.mpr ⟨K, fun k hk ↦ (hspec k hk).2.2.2.2.2⟩)
  exact ⟨h_res_time, h_res_cone⟩

private theorem isPastInextendible_of_cone_limit [T2Space X] [PreconnectedSpace X] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ_seq : ℕ → ℝ → X} {γ_lim : ℝ → X} {φ : ℕ → ℕ} {ε_seq : ℕ → ℝ} {q : X}
    (h0 : γ_lim 0 = q)
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ_lim) (Ici 0))
    (hφ : StrictMono φ) (hε_tend : Tendsto ε_seq atTop (𝓝 0))
    (h_pc : ∀ k (T : ℝ), 0 < T → IsLipPiecewiseCausalCurveOn τ_or (γ_seq k) 0 T)
    (h_speed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ_seq k) t‖)
    (h_exc : ∀ k (T : ℝ), 0 < T →
      nullLength τ (γ_seq k) 0 T + (τ (γ_seq k T) - τ (γ_seq k 0)) ≤ ε_seq k)
    (h_unif : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ γ_seq (φ k))
        (WithMetric.toWithMetric g_R ∘ γ_lim) atTop (Icc 0 T)) :
    IsPastInextendibleLipCausalFrom τ_or q γ_lim := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  rw [isPastInextendibleLipCausalFrom_iff]
  refine ⟨h0, fun a b ha hab ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · rw [isLipPastCausalCurveOn_iff_reverseTimeOrientation, isLipFutureCausalCurveOn_iff]
    have hloc : IsLocalLipschitzCurveOn I γ_lim (Icc a b) :=
      IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R
        (hlip.mono fun _ ht ↦ ha.trans ht.1)
    refine ⟨hab, hloc, ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      hloc.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t₀ hmd ht₀
    let x₀ : X := γ_lim t₀
    let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
    let T_neg : E := reverseTimeOrientation τ_or x₀
    let a₀ : ℝ := -g₀ T_neg T_neg
    have ha₀_g : -g x₀ T_neg T_neg = a₀ :=
      congrArg Neg.neg (inCoordinates_self_apply x₀ T_neg T_neg).symm
    have ha₀ : 0 < a₀ := by
      rw [← ha₀_g]; exact neg_pos.mpr ((reverseTimeOrientation τ_or).timelike x₀)
    let v₀ : E := curveVelocity I γ_lim t₀
    have hchart := hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
    have hslope : Tendsto
        (fun s : ℝ ↦ s⁻¹ • (extChartAt I x₀ (γ_lim (t₀ + s)) - extChartAt I x₀ (γ_lim t₀)))
        (𝓝[>] (0 : ℝ)) (𝓝 v₀) := by
      have htr := (hasDerivAt_iff_tendsto_slope.mp hchart).comp <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_const_add t₀).tendsto' 0 t₀ (add_zero t₀) |>.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ by
            have hr0 : 0 < r := hr
            simp only [mem_compl_iff, mem_singleton_iff]; linarith)
      simpa only [x₀, v₀, Function.comp_def, slope_def_module, add_sub_cancel_left] using htr
    let L_T : E →L[ℝ] ℝ := -(g₀ T_neg)
    let P_map : E → E := fun w ↦ w - (L_T w / a₀) • T_neg
    have hP_cont : Continuous P_map := continuous_id.sub
      (((L_T.continuous.div_const a₀)).smul continuous_const)
    have h_eps : ∀ ε > 0, ∃ c₁ > 0, c₁ ≤ L_T v₀ ∧
        Real.sqrt (g₀ (P_map v₀) (P_map v₀)) ≤ (1 + ε) * Real.sqrt a₀ * (L_T v₀ / a₀) :=
      fun ε hε ↦ by
        obtain ⟨r, c₁, hr, hc₁, hbd⟩ := chart_cone_limit_bound hg hτ g_R hφ hε_tend
          h_pc h_speed h_exc h_unif x₀ hε
        have hmem_bd : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 (r / 2) :=
          Ioo_mem_nhdsGT (half_pos hr)
        have hev_ineq : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
            c₁ ≤ L_T (s⁻¹ • (extChartAt I x₀ (γ_lim (t₀ + s)) - extChartAt I x₀ (γ_lim t₀))) ∧
            Real.sqrt (g₀
              (P_map (s⁻¹ • (extChartAt I x₀ (γ_lim (t₀ + s)) - extChartAt I x₀ (γ_lim t₀))))
              (P_map (s⁻¹ • (extChartAt I x₀ (γ_lim (t₀ + s)) - extChartAt I x₀ (γ_lim t₀))))) ≤
              (1 + ε) * Real.sqrt a₀ *
                (L_T (s⁻¹ • (extChartAt I x₀ (γ_lim (t₀ + s)) - extChartAt I x₀ (γ_lim t₀))) /
                  a₀) := by
          filter_upwards [hmem_bd] with s hs
          have hball : ∀ t ∈ Icc t₀ (t₀ + s),
              dist (WithMetric.toWithMetric g_R (γ_lim t)) (WithMetric.toWithMetric g_R x₀) <
                r / 2 := fun t ht ↦ by
            have hlip_d := hlip (ha.trans ht₀.1.le) (ha.trans (ht₀.1.le.trans ht.1))
            rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist, ENNReal.coe_one,
              one_mul, Real.dist_eq, show t₀ - t = -(t - t₀) by ring, abs_neg,
              abs_of_nonneg (sub_nonneg.mpr ht.1),
              ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ht.1), dist_comm] at hlip_d
            exact hlip_d.trans_lt (by linarith [ht.2, hs.2])
          have h12 := hbd (ha.trans ht₀.1.le) (lt_add_of_pos_right t₀ hs.1) hball
          rw [add_sub_cancel_left] at h12
          set Δ : E := extChartAt I x₀ (γ_lim (t₀ + s)) - extChartAt I x₀ (γ_lim t₀)
          have hP_smul : P_map (s⁻¹ • Δ) = s⁻¹ • P_map Δ := by
            simp only [P_map, map_smul, smul_eq_mul, div_eq_mul_inv, smul_sub, smul_smul]
            congr 1; ring_nf
          have hL_smul : L_T (s⁻¹ • Δ) = s⁻¹ * L_T Δ := by rw [map_smul, smul_eq_mul]
          refine ⟨?_, ?_⟩
          · rw [hL_smul]
            have hmul := mul_le_mul_of_nonneg_left h12.1 (inv_pos.mpr hs.1).le
            rw [← mul_assoc, mul_comm s⁻¹ c₁, mul_assoc, inv_mul_cancel₀ hs.1.ne', mul_one] at hmul
            exact hmul
          · rw [hP_smul, hL_smul]
            have hbil : g₀ (s⁻¹ • P_map Δ) (s⁻¹ • P_map Δ) =
                (s⁻¹) ^ 2 * g₀ (P_map Δ) (P_map Δ) := by
              simp only [map_smul, smul_apply, smul_eq_mul]; ring
            have hsqrt_sm : Real.sqrt (g₀ (s⁻¹ • P_map Δ) (s⁻¹ • P_map Δ)) =
                s⁻¹ * Real.sqrt (g₀ (P_map Δ) (P_map Δ)) := by
              rw [hbil, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hs.1).le]
            rw [hsqrt_sm]
            calc s⁻¹ * Real.sqrt (g₀ (P_map Δ) (P_map Δ))
                ≤ s⁻¹ * ((1 + ε) * Real.sqrt a₀ * (L_T Δ / a₀)) :=
                  mul_le_mul_of_nonneg_left h12.2 (inv_pos.mpr hs.1).le
              _ = (1 + ε) * Real.sqrt a₀ * (s⁻¹ * L_T Δ / a₀) := by ring
        refine ⟨c₁, hc₁, ge_of_tendsto (L_T.continuous.continuousAt.tendsto.comp hslope)
          (hev_ineq.mono fun _ h ↦ h.1), le_of_tendsto_of_tendsto
            ((g₀.continuous₂.comp (hP_cont.prodMk hP_cont)).sqrt.continuousAt.tendsto.comp hslope)
            ((((L_T.continuous.div_const a₀).const_mul ((1 + ε) * Real.sqrt a₀)).continuousAt
              ).tendsto.comp hslope)
            (hev_ineq.mono fun _ h ↦ h.2)⟩
    obtain ⟨c₁, hc₁, h_time, -⟩ := h_eps 1 one_pos
    have hv_time₀ : g₀ T_neg v₀ < 0 := by change c₁ ≤ -g₀ T_neg v₀ at h_time; linarith
    have hv_time : g x₀ T_neg v₀ < 0 := by rwa [← inCoordinates_self_apply x₀ T_neg v₀]
    have hg0_ne : g₀ T_neg T_neg ≠ 0 := by dsimp only [a₀] at ha₀; linarith
    have hP₀_perp : g₀ T_neg (P_map v₀) = 0 := by
      simp only [P_map, L_T, map_sub, map_smul, neg_apply, smul_eq_mul, a₀]
      field_simp [hg0_ne]; ring
    have hP₀_le : Real.sqrt (g₀ (P_map v₀) (P_map v₀)) ≤ Real.sqrt a₀ * (L_T v₀ / a₀) := by
      refine le_of_forall_pos_le_add fun δ' hδ' ↦ ?_
      have hL_pos : 0 < L_T v₀ := by change 0 < -(g₀ T_neg v₀); linarith
      have hα_pos : 0 < L_T v₀ / a₀ := div_pos hL_pos ha₀
      have hmul_pos : 0 < Real.sqrt a₀ * (L_T v₀ / a₀) :=
        mul_pos (Real.sqrt_pos.mpr ha₀) hα_pos
      obtain ⟨_, _, _, hP_eps⟩ := h_eps (δ' / (Real.sqrt a₀ * (L_T v₀ / a₀)))
        (div_pos hδ' hmul_pos)
      exact hP_eps.trans_eq (by field_simp [hmul_pos.ne', hα_pos.ne', hL_pos.ne'])
    have hP₀_sq : g₀ (P_map v₀) (P_map v₀) ≤ a₀ * (L_T v₀ / a₀) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hP₀_le 2
      have hP₀_nn : 0 ≤ g₀ (P_map v₀) (P_map v₀) := by
        rw [inCoordinates_self_apply]
        exact hg.nonneg_of_ortho_timelike ((reverseTimeOrientation τ_or).timelike x₀)
          ((inCoordinates_self_apply x₀ T_neg (P_map v₀)).symm.trans hP₀_perp)
      rwa [Real.sq_sqrt hP₀_nn, mul_pow, Real.sq_sqrt ha₀.le] at hsq
    have hv_null₀ : g₀ v₀ v₀ ≤ 0 := by
      let α₀ : ℝ := L_T v₀ / a₀
      have hcomm : g₀ T_neg (P_map v₀) = g₀ (P_map v₀) T_neg := by
        rw [inCoordinates_self_apply, inCoordinates_self_apply]
        exact g.apply_comm x₀ T_neg (P_map v₀)
      have hsplit : g₀ v₀ v₀ = -a₀ * α₀ ^ 2 + g₀ (P_map v₀) (P_map v₀) := by
        conv_lhs => rw [show v₀ = α₀ • T_neg + P_map v₀ by simp [P_map, α₀]]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP₀_perp, ← hcomm, a₀]
        ring
      linarith
    have hv_null : g x₀ v₀ v₀ ≤ 0 := by rwa [← inCoordinates_self_apply x₀ v₀ v₀]
    exact ⟨hmd, (isFutureCausalVector_iff (reverseTimeOrientation τ_or) x₀ v₀).mpr
      ⟨hv_null, hv_time⟩⟩
  · obtain ⟨r, c₁, hr, hc₁, hbd⟩ := chart_cone_limit_bound hg hτ g_R hφ hε_tend
      h_pc h_speed h_exc h_unif p one_pos
    have hp_w : Tendsto (fun t ↦ WithMetric.toWithMetric g_R (γ_lim t)) atTop
        (𝓝 (WithMetric.toWithMetric g_R p)) :=
      (WithMetric.continuous_toWithMetric.tendsto p).comp hp
    obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp (hp_w (Metric.ball_mem_nhds _ (half_pos hr)))
    let T₀ : ℝ := max T₀' 0
    have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
    have hball : ∀ t ≥ T₀,
        dist (WithMetric.toWithMetric g_R (γ_lim t)) (WithMetric.toWithMetric g_R p) < r / 2 :=
      fun t ht ↦ Metric.mem_ball.mp (hT₀' t ((le_max_left T₀' 0).trans ht))
    let T_neg : E := reverseTimeOrientation τ_or p
    let L_T : E →L[ℝ] ℝ := -(g.inCoordinates p p T_neg)
    let u : ℝ → ℝ := fun t ↦ L_T (extChartAt I p (γ_lim t))
    have hN_bound : ∀ N : ℕ, 1 ≤ N → c₁ * (N : ℝ) ≤ u (T₀ + N) - u T₀ := fun N hN ↦ by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have h12 := hbd hT₀_nn (lt_add_of_pos_right T₀ hN_pos) fun t ht ↦ hball t ht.1
      rw [add_sub_cancel_left] at h12
      exact h12.1.trans_eq (by simp only [u, L_T, map_sub, neg_apply]; ring)
    have hu_tend : Tendsto (fun N : ℕ ↦ u (T₀ + N)) atTop (𝓝 (L_T (extChartAt I p p))) :=
      (L_T.continuous.continuousAt.tendsto.comp ((continuousAt_extChartAt p).tendsto.comp hp)).comp
        (tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop)
    have hle : (fun N : ℕ ↦ u T₀ + c₁ * (N : ℝ)) ≤ᶠ[atTop] (fun N : ℕ ↦ u (T₀ + N)) :=
      eventually_atTop.mpr ⟨1, fun N hN ↦ by linarith [hN_bound N hN]⟩
    have htop : Tendsto (fun N : ℕ ↦ u T₀ + c₁ * (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hc₁)
    exact not_tendsto_atTop_of_tendsto_nhds hu_tend (tendsto_atTop_mono' atTop hle htop)

/-- **Master level-set criterion for global causality encoding**: let `(X, g, τ_or)` be a
preconnected Hausdorff second-countable smooth boundaryless Lorentzian spacetime, and let
`τ : X → ℝ` be a locally anti-Lipschitz time function with respect to a smooth Riemannian
metric `h`. If for every `a ∈ range τ` and every `q : X` with `a ≤ τ q`, every past-inextendible
locally Lipschitz causal curve starting at `q` meets the level set `τ ⁻¹' {a}`, then `τ` globally
encodes causality (`EncodesCausality τ_or τ`). -/
theorem encodesCausality_of_forall_pastInextendible_meets_levelSet [T2Space X]
    [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hmeet : ∀ a ∈ range τ, ∀ q : X, a ≤ τ q → ∀ η : ℝ → X,
      IsPastInextendibleLipCausalFrom τ_or q η → ∃ s ≥ 0, τ (η s) = a) :
    EncodesCausality τ_or τ := by
  rw [encodesCausality_iff]; intro p q
  refine ⟨fun hpq ↦ nullDist_eq_sub_of_lipCausalLe hτ.isTimeFunction hpq, fun hdist ↦ ?_⟩
  have hτ_le : τ p ≤ τ q := by
    have hnn : 0 ≤ nullDist τ_or τ p q := by rw [nullDist_def]; exact ENNReal.toReal_nonneg
    linarith
  rcases eq_or_lt_of_le hτ_le with heq_τ | hpq_lt
  · have h0 : nullDist τ_or τ p q = 0 := by linarith
    have hpq_eq := (nullDist_eq_zero_iff_of_isLocallyAntiLipschitz hτ p q).mp h0
    subst hpq_eq; exact .refl τ_or p
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hqp_ne : q ≠ p := fun hqp ↦ hpq_lt.ne (congrArg τ hqp.symm)
  let ε_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k : ℕ, 0 < ε_seq k := fun k ↦ by dsimp only [ε_seq]; positivity
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) := by
    simpa only [ε_seq, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hed_lt : ∀ k : ℕ, nullEDist τ_or τ q p < ENNReal.ofReal (τ q - τ p + ε_seq k) := fun k ↦ by
    have hne_top : nullEDist τ_or τ q p ≠ ⊤ := nullEDist_ne_top τ_or τ hτ.isTimeFunction q p
    have h_eq : (nullEDist τ_or τ q p).toReal = τ q - τ p := by
      rw [← nullDist_def, nullDist_comm, hdist]
    rw [← ENNReal.ofReal_toReal hne_top, h_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith [hε_pos k]) |>.mpr (by linarith [hε_pos k])
  have happrox : ∀ k : ℕ, ∃ (β : ℝ → X) (L : ℝ),
      0 < L ∧ β 0 = q ∧ β L = p ∧ IsLipPiecewiseCausalCurveOn τ_or β 0 L ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Icc 0 L) ∧
      pathELength I (WithMetric.toWithMetric g_R ∘ β) 0 L = ENNReal.ofReal L ∧
      nullLength τ β 0 L ≤ τ q - τ p + ε_seq k := fun k ↦ by
    have hlt := hed_lt k
    rw [nullEDist_eq_iInf_of_ne τ_or τ hqp_ne] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨α, a, b, hα, ha, hb, hlen_lt⟩ := hlt
    obtain ⟨β, L, φ, hL_pos, hφ_mono, hφ0, hφL, hβ_eq, hβ0, hβL, hβ_pc, hβ_lip, hβ_path⟩ :=
      exists_unitSpeed_reparam_isLipPiecewiseCausalCurveOn τ_or g_R hα
    have hmaps : MapsTo φ (Icc 0 L) (Icc a b) := fun t ht ↦
      ⟨hφ0 ▸ hφ_mono (left_mem_Icc.mpr hL_pos.le) ht ht.1,
       hφL ▸ hφ_mono ht (right_mem_Icc.mpr hL_pos.le) ht.2⟩
    have hnull_le : nullELength τ β 0 L ≤ nullELength τ α a b := by
      rw [nullELength_congr hβ_eq, nullELength_def, nullELength_def]
      exact eVariationOn.comp_le_of_monotoneOn (τ ∘ α) φ hφ_mono hmaps
    have hreal_le : nullLength τ β 0 L ≤ τ q - τ p + ε_seq k := by
      rw [nullLength_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hnull_le.trans hlen_lt.le)).trans
        (by rw [ENNReal.toReal_ofReal (by linarith [hε_pos k])])
    refine ⟨β, L, hL_pos, hβ0.trans ha, hβL.trans hb, hβ_pc, hβ_lip, ?_, hreal_le⟩
    simpa only [sub_zero] using hβ_path 0 L le_rfl hL_pos.le le_rfl
  choose β L hL_pos hβ0 hβL hβ_pc hβ_lip hβ_path hβ_null using happrox
  let tail : ℝ → X := fun t ↦ timelikeFlow τ_or g_R t p
  let γ_seq : ℕ → ℝ → X := fun k t ↦ if t ≤ L k then β k t else tail (t - L k)
  have hγ_eq1 : ∀ k, EqOn (γ_seq k) (β k) (Icc 0 (L k)) := fun k t ht ↦ by
    simp only [γ_seq, ht.2, ↓reduceIte]
  have hγ_eq2 : ∀ k (T : ℝ), L k < T →
      EqOn (γ_seq k) (fun t ↦ tail (t - L k)) (Icc (L k) T) := fun k T _ t ht ↦
    ht.1.eq_or_lt.elim
      (fun h ↦ by
        dsimp only [γ_seq]
        rw [← h, ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim, sub_self, hβL k]
        exact (timelikeFlow_zero τ_or g_R p).symm)
      (fun h ↦ by simp only [γ_seq, h.not_ge, ↓reduceIte])
  have hγ0 : ∀ k, γ_seq k 0 = q := fun k ↦ by simp only [γ_seq, (hL_pos k).le, ↓reduceIte, hβ0 k]
  have hγ_lip : ∀ k, LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ_seq k) (Ici 0) :=
    fun k ↦ by
      have h1 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ_seq k) (Icc 0 (L k)) :=
        fun s hs t ht ↦ by
          simpa only [Function.comp_apply, hγ_eq1 k hs, hγ_eq1 k ht] using hβ_lip k hs ht
      have h2 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ_seq k) (Ici (L k)) :=
        fun s hs t ht ↦ by
          have hs' : EqOn (γ_seq k) (fun r ↦ tail (r - L k)) (Ici (L k)) := fun r hr ↦
            hr.eq_or_lt.elim (fun heq ↦ by
              dsimp only [γ_seq]
              rw [← heq, ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim, sub_self, hβL k]
              exact (timelikeFlow_zero τ_or g_R p).symm) fun hlt ↦ by
              simp only [γ_seq, hlt.not_ge, ↓reduceIte]
          have hl := lipschitzOnWith_timelikeFlow_Ici τ_or g_R hcomp p
            (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
          simpa only [Function.comp_apply, hs' hs, hs' ht, edist_dist, Real.dist_eq,
            sub_sub_sub_cancel_right] using hl
      have hunion : Icc 0 (L k) ∪ Ici (L k) = Ici 0 := by
        ext t; simp only [mem_union, mem_Icc, mem_Ici]
        exact ⟨fun h ↦ h.elim (·.1) (fun ht ↦ (hL_pos k).le.trans ht),
          fun ht ↦ (le_or_gt t (L k)).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ h.le)⟩
      rw [← hunion]
      exact lipschitzOnWith_one_union (right_mem_Icc.mpr (hL_pos k).le) self_mem_Ici
        (fun _ h ↦ h.2) (fun _ h ↦ h) h1 h2
  have htail_past : ∀ a b : ℝ, a < b → IsLipPastCausalCurveOn τ_or tail a b := fun a b hab ↦ by
    have hft := Manifold.IsFutureTimelikeCurve.isFutureTimelikeCurveOn
      (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp p) (neg_lt_neg hab)
    simpa only [tail, Function.comp_def, zero_sub, neg_neg] using
      hft.isLipFutureCausalCurveOn.comp_sub_left 0
  have hγ_tail_past : ∀ k (T : ℝ), L k < T →
      IsLipPastCausalCurveOn τ_or (γ_seq k) (L k) T := fun k T hT ↦ by
    have h1 := (htail_past 0 (T - L k) (sub_pos.mpr hT)).comp_add_const (c := -L k)
    rw [show (0 : ℝ) - -L k = L k by ring, show T - L k - -L k = T by ring] at h1
    exact h1.congr fun t ht ↦ by simpa only [sub_eq_add_neg] using hγ_eq2 k T hT ht
  have hγ_pc : ∀ k (T : ℝ), 0 < T → IsLipPiecewiseCausalCurveOn τ_or (γ_seq k) 0 T :=
    fun k T hT ↦ by
      rcases le_or_gt T (L k) with hTL | hLT
      · exact ((hβ_pc k).congr (hγ_eq1 k)).mono le_rfl hT hTL
      · exact ((hβ_pc k).congr (hγ_eq1 k)).trans (.of_past (hγ_tail_past k T hLT))
  have hγ_speed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ_seq k) t‖ := fun k T _ ↦ by
    have hsp1 : ∀ᵐ t ∂(volume.restrict (Icc 0 (L k))),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ_seq k) t‖ :=
      ae_one_le_norm_curveVelocity_congr g_R
        (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (hγ_eq1 k ht))
        (ae_one_le_norm_curveVelocity_of_pathELength g_R (hβ_lip k)
          (by simpa only [sub_zero] using hβ_path k))
    rcases le_or_gt T (L k) with hTL | hLT
    · exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hTL) le_rfl) hsp1
    · have hsp2 : ∀ᵐ t ∂(volume.restrict (Icc (L k) T)),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ_seq k) t‖ :=
        ae_one_le_norm_curveVelocity_congr g_R
          (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (hγ_eq2 k T hLT ht))
          (ae_one_le_norm_curveVelocity_shift_of_pathELength g_R (c := L k)
            ((lipschitzOnWith_timelikeFlow_Ici τ_or g_R hcomp p).mono Icc_subset_Ici_self)
            (by simpa only [sub_zero] using pathELength_timelikeFlow τ_or g_R hcomp p 0 (T - L k))
            |> fun h' ↦ by rwa [add_sub_cancel] at h')
      rw [← Icc_union_Icc_eq_Icc (hL_pos k).le hLT.le, ae_restrict_union_iff]
      exact ⟨hsp1, hsp2⟩
  have hγ_exc : ∀ k (T : ℝ), 0 < T →
      nullLength τ (γ_seq k) 0 T + (τ (γ_seq k T) - τ (γ_seq k 0)) ≤ ε_seq k := fun k T hT ↦ by
    rcases le_or_gt T (L k) with hTL | hLT
    · have hexc0 := (null_excess_nonneg_and_mono hτ.isTimeFunction (hβ_pc k) le_rfl hT hTL).2
      rw [hβ0 k, hβL k] at hexc0
      have hcongr : nullLength τ (γ_seq k) 0 T = nullLength τ (β k) 0 T :=
        nullLength_congr ((hγ_eq1 k).mono (Icc_subset_Icc_right hTL))
      rw [hcongr, hγ_eq1 k ⟨hT.le, hTL⟩, hγ_eq1 k ⟨le_rfl, (hL_pos k).le⟩, hβ0 k]
      linarith [hβ_null k]
    · have hne : nullELength τ (γ_seq k) 0 T ≠ ⊤ :=
        nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ.isTimeFunction (hγ_pc k T hT)
      have hadd := nullLength_add_of_mem_Icc τ (γ_seq k) (hL_pos k).le hLT.le hne
      have hcongr1 : nullLength τ (γ_seq k) 0 (L k) = nullLength τ (β k) 0 (L k) :=
        nullLength_congr (hγ_eq1 k)
      have htail_len : nullLength τ (γ_seq k) (L k) T = τ p - τ (γ_seq k T) := by
        have hlt_tau : τ (γ_seq k T) ≤ τ (γ_seq k (L k)) := by
          simpa only [Function.comp_apply, add_sub_cancel_right, add_sub_cancel_left] using
            (hτ.isTimeFunction.strictMono_of_isLipFutureCausalCurveOn
              (hγ_tail_past k T hLT).reverse).monotoneOn
                (left_mem_Icc.mpr hLT.le) (right_mem_Icc.mpr hLT.le) hLT.le
        rw [hγ_eq1 k ⟨(hL_pos k).le, le_rfl⟩, hβL k] at hlt_tau
        rw [nullLength_def, nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn
          hτ.isTimeFunction (hγ_tail_past k T hLT), hγ_eq1 k ⟨(hL_pos k).le, le_rfl⟩, hβL k,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt_tau),
          ENNReal.toReal_ofReal (sub_nonneg.mpr hlt_tau)]
      rw [hγ0 k]
      linarith [hβ_null k]
  obtain ⟨γ_lim, φ, hφ_mono, hγ_lim_0, hγ_lim_lip, h_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Ici_of_lipschitzOnWith_withMetric g_R hcomp q hγ0 hγ_lip
  have hγ_lim_past : IsPastInextendibleLipCausalFrom τ_or q γ_lim :=
    isPastInextendible_of_cone_limit hg hτ g_R hγ_lim_0 hγ_lim_lip hφ_mono hε_tend
      hγ_pc hγ_speed hγ_exc h_unif
  obtain ⟨s_star, hs_star_nn, hs_star_eq⟩ := hmeet (τ p) (mem_range_self p) q hpq_lt.le γ_lim
    hγ_lim_past
  have hs_star_pos : 0 < s_star := hs_star_nn.eq_or_lt.elim (fun h0 ↦
    (hpq_lt.ne (by rw [← hs_star_eq, ← h0, hγ_lim_0])).elim) id
  have hof_eq : ∀ s₀ > 0, γ_lim s₀ = p → LipCausalLe τ_or p q := fun s₀ hs₀ hγs ↦ by
    have hrev := (hγ_lim_past.isLipPastCausalCurveOn le_rfl hs₀).reverse
    refine (lipCausalLe_iff τ_or p q).mpr (Or.inr ⟨fun t ↦ γ_lim (0 + s₀ - t), 0, s₀, hrev, ?_, ?_⟩)
    · simpa only [zero_add, sub_zero] using hγs
    · simpa only [zero_add, sub_self] using hγ_lim_0
  by_cases hfreq : ∃ᶠ k in atTop, L (φ k) ≤ s_star
  · obtain ⟨ψ, hψ_mono, hψ_le⟩ := exists_subseq_of_frequently hfreq
    have hL_Icc : ∀ k, L (φ (ψ k)) ∈ Icc 0 s_star := fun k ↦ ⟨(hL_pos _).le, hψ_le k⟩
    obtain ⟨L_star, hL_star_mem, θ, hθ_mono, hL_tend⟩ := isCompact_Icc.isSeqCompact hL_Icc
    let ρ : ℕ → ℕ := fun k ↦ ψ (θ k)
    have hρ_mono : StrictMono ρ := hψ_mono.comp hθ_mono
    have hunif_s : TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ γ_seq (φ (ρ k)))
        (WithMetric.toWithMetric g_R ∘ γ_lim) atTop (Icc 0 s_star) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (h_unif s_star hs_star_pos) ε hε)
      exact eventually_atTop.mpr ⟨K, fun k hk t ht ↦ hK (ρ k) (hk.trans (hρ_mono.id_le k)) t ht⟩
    have heval : Tendsto (fun k ↦ WithMetric.toWithMetric g_R (γ_seq (φ (ρ k)) (L (φ (ρ k)))))
        atTop (𝓝 (WithMetric.toWithMetric g_R (γ_lim L_star))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_s (ε / 2) (half_pos hε))
      have hcont_t : Tendsto (fun k ↦ WithMetric.toWithMetric g_R (γ_lim (L (φ (ρ k)))))
          atTop (𝓝 (WithMetric.toWithMetric g_R (γ_lim L_star))) :=
        ((hγ_lim_lip.continuousOn.mono Icc_subset_Ici_self).continuousWithinAt
          hL_star_mem).tendsto.comp <|
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL_tend
              (Eventually.of_forall fun k ↦ hL_Icc (θ k))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcont_t (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 := hN₁ k (le_trans (le_max_left N₁ N₂) hk) (L (φ (ρ k))) (hL_Icc (θ k))
      have h2 := hN₂ k (le_trans (le_max_right N₁ N₂) hk)
      dsimp only [Function.comp_apply] at h1; rw [dist_comm] at h1
      exact (dist_triangle _ (WithMetric.toWithMetric g_R (γ_lim (L (φ (ρ k))))) _).trans_lt
        (by linarith)
    have hconst : ∀ k, γ_seq (φ (ρ k)) (L (φ (ρ k))) = p := fun k ↦ by
      rw [hγ_eq1 (φ (ρ k)) ⟨(hL_pos _).le, le_rfl⟩, hβL (φ (ρ k))]
    have hγ_L : γ_lim L_star = p := WithMetric.toWithMetric_injective g_R <|
      tendsto_nhds_unique heval (by simpa only [hconst] using tendsto_const_nhds)
    have hL_star_pos : 0 < L_star := hL_star_mem.1.eq_or_lt.elim
      (fun h0 ↦ (hqp_ne (by rw [← hγ_L, ← h0, hγ_lim_0])).elim) id
    exact hof_eq L_star hL_star_pos hγ_L
  · have hev : ∀ᶠ k in atTop, s_star < L (φ k) := by
      simpa only [Filter.not_frequently, not_le] using hfreq
    have hbd : ∀ᶠ k in atTop,
        nullDist τ_or τ (γ_seq (φ k) s_star) p ≤
          τ q - τ p + ε_seq (φ k) - |τ (γ_seq (φ k) s_star) - τ q| := by
      filter_upwards [hev] with k hk
      have heq_s : γ_seq (φ k) s_star = β (φ k) s_star :=
        hγ_eq1 (φ k) ⟨hs_star_pos.le, hk.le⟩
      have htail_dist : nullDist τ_or τ (β (φ k) s_star) p ≤
          nullLength τ (β (φ k)) s_star (L (φ k)) :=
        nullDist_le_nullLength ((hβ_pc (φ k)).mono hs_star_pos.le hk le_rfl) rfl (hβL (φ k))
          (nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ.isTimeFunction
            ((hβ_pc (φ k)).mono hs_star_pos.le hk le_rfl))
      have hadd := nullLength_add_of_mem_Icc τ (β (φ k)) hs_star_pos.le hk.le
        (nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ.isTimeFunction (hβ_pc (φ k)))
      have habs : |τ (β (φ k) s_star) - τ q| ≤ nullLength τ (β (φ k)) 0 s_star := by
        simpa only [hβ0 (φ k)] using abs_sub_le_nullLength hτ.isTimeFunction
          ((hβ_pc (φ k)).mono le_rfl hs_star_pos hk.le)
      rw [heq_s]
      linarith [hβ_null (φ k)]
    have hlim_pt : Tendsto (fun k ↦ γ_seq (φ k) s_star) atTop (𝓝 (γ_lim s_star)) :=
      (WithMetric.continuous_ofWithMetric.tendsto _).comp
        ((h_unif s_star hs_star_pos).tendsto_at ⟨hs_star_pos.le, le_rfl⟩)
    have hlim_dist : Tendsto (fun k ↦ nullDist τ_or τ (γ_lim s_star) (γ_seq (φ k) s_star))
        atTop (𝓝 0) :=
      tendsto_nullDist_of_tendsto hτ.isTimeFunction hlim_pt
    have hlim_rhs : Tendsto (fun k ↦ τ q - τ p + ε_seq (φ k) - |τ (γ_seq (φ k) s_star) - τ q|)
        atTop (𝓝 0) := by
      have h0 : τ q - τ p + 0 - |τ (γ_lim s_star) - τ q| = 0 := by
        rw [hs_star_eq, abs_of_nonpos (sub_nonpos.mpr hpq_lt.le)]
        ring
      rw [← h0]
      exact (tendsto_const_nhds.add (hε_tend.comp hφ_mono.tendsto_atTop)).sub
        (((hτ.isTimeFunction.continuous.continuousAt.tendsto.comp hlim_pt).sub
          tendsto_const_nhds).abs)
    have hbd_tri : ∀ᶠ k in atTop, nullDist τ_or τ (γ_lim s_star) p ≤
        nullDist τ_or τ (γ_lim s_star) (γ_seq (φ k) s_star) +
          (τ q - τ p + ε_seq (φ k) - |τ (γ_seq (φ k) s_star) - τ q|) := by
      filter_upwards [hbd] with k hk
      exact (nullDist_triangle τ_or τ hτ.isTimeFunction (γ_lim s_star) (γ_seq (φ k) s_star) p
        ).trans (add_le_add le_rfl hk)
    have hdist_le : nullDist τ_or τ (γ_lim s_star) p ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa only [add_zero] using hlim_dist.add hlim_rhs) hbd_tri
    have hdist_nn : 0 ≤ nullDist τ_or τ (γ_lim s_star) p := by
      rw [nullDist_def]; exact ENNReal.toReal_nonneg
    have hγ_s : γ_lim s_star = p :=
      (nullDist_eq_zero_iff_of_isLocallyAntiLipschitz hτ (γ_lim s_star) p).mp
        (le_antisymm hdist_le hdist_nn)
    exact hof_eq s_star hs_star_pos hγ_s

end CausalityEncodingCriterion

end Manifold

end
