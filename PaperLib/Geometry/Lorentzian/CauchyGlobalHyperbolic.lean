/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.FutureTimelikeExtension
public import PaperLib.Geometry.Lorentzian.LimitCurve
public import PaperLib.Geometry.Lorentzian.TimeFunction
public import PaperLib.Geometry.Lorentzian.UnitSpeedCurve

import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Global Hyperbolicity from a Cauchy Time Function

A smooth Lorentzian spacetime `(X, g, τ_or)` admitting a Cauchy time function `τ : X → ℝ` is
Lipschitz globally hyperbolic (`TauCeti.Manifold.IsLipGloballyHyperbolic`).

## Main declarations

* `TauCeti.Manifold.isLipGloballyHyperbolic_of_isCauchyTimeFunction`

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

section CauchyGlobalHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Negating the time-orientation vector field preserves timelikeness. -/
private def negTimeOrientation {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) : TimeOrientation g where
  timeField := -τ_or.timeField
  timelike x := by
    simp only [ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, neg_apply, neg_neg]
    exact τ_or.timelike x

omit [FiniteDimensional ℝ E] in
private theorem isLipPastCausalCurveOn_of_negTimeOrientation
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {δ : ℝ → X} {a b : ℝ} (h : IsLipFutureCausalCurveOn (negTimeOrientation τ_or) δ a b) :
    IsLipPastCausalCurveOn τ_or δ a b := by
  rw [isLipFutureCausalCurveOn_iff] at h
  rw [isLipPastCausalCurveOn_iff]
  refine ⟨h.1, h.2.1, h.2.2.mono fun t ⟨hmd, hfc⟩ ↦ ⟨hmd, ?_⟩⟩
  rw [isFutureCausalVector_iff] at hfc ⊢
  simpa only [negTimeOrientation, ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, neg_apply,
    neg_neg] using hfc

/-- Gluing two `1`-Lipschitz maps on `s₁` and `s₂` meeting at `b` yields a `1`-Lipschitz map on
`s₁ ∪ s₂`. -/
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
  have hchart : HasDerivAt (extChartAt I (γ_w t) ∘ γ_w) (curveVelocity I γ_w t) t :=
    hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
  let L : E →L[ℝ] TangentSpace I (γ_w t) :=
    (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
  have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
      extChartAt I (γ_w t) (γ_w t))‖) (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) := by
    have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
        (𝓝[>] 0) (𝓝 (curveVelocity I γ_w t)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
    have hL := (L.continuous.continuousAt.tendsto.comp htr).norm
    have hL' : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖) (𝓝[>] 0) (𝓝 ‖L (curveVelocity I γ_w t)‖) := by
      simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using hL
    exact hL'
  refine le_of_tendsto hslope ?_
  filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
  have hbound : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
      ENNReal.ofReal r * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
        edist (γ_w t) (γ_w (t + h)) :=
    hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
  have hdist : edist (γ_w t) (γ_w (t + h)) ≤ ENNReal.ofReal h := by
    refine (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, show t - (t + h) = -h by ring,
      abs_neg, abs_of_pos hpos]
  have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
  have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
      ENNReal.ofReal (r * h) := by
    calc ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ
        ≤ ENNReal.ofReal r * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
            edist (γ_w t) (γ_w (t + h)) := hbound
      _ ≤ ENNReal.ofReal r * 1 * ENNReal.ofReal h := by gcongr
      _ = ENNReal.ofReal (r * h) := by rw [mul_one, ENNReal.ofReal_mul hrpos.le]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc h⁻¹ * ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖
      ≤ h⁻¹ * (r * h) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    _ = r := by field_simp [hpos.ne']

private theorem ae_one_le_norm_curveVelocity_of_pathELength [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc a b))
    (hlen : Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b = ENNReal.ofReal (b - a)) :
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
        hloc.ae_mdifferentiableAt_Icc,
      ae_restrict_mem measurableSet_Ioo] with t hmd ht
    have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ t) (g := g_R)).mdifferentiableAt.comp t hmd
    rw [← ofReal_norm, hnorm_mf]
    exact ENNReal.ofReal_le_one.mpr (norm_curveVelocity_le_one_of_lipschitzOnWith g_R hlip ht hmd_w)
  have hint_eq : ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ = ENNReal.ofReal (b - a) := by
    rwa [← Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  have hint_one : ∫⁻ _ in Ioo a b, (1 : ℝ≥0∞) = ENNReal.ofReal (b - a) := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, one_mul]
  have hae_eq := ae_eq_of_ae_le_of_lintegral_le hf_le
    (by rw [hint_eq]; exact ENNReal.ofReal_ne_top) aemeasurable_const
    (by rw [hint_eq, hint_one])
  filter_upwards [hae_eq] with t ht
  rw [← ofReal_norm, hnorm_mf] at ht
  have h1 := ht.ge
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h1

private theorem ae_one_le_norm_curveVelocity_shift_of_pathELength [T2Space X]
    [PreconnectedSpace X] [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {c L : ℝ}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L))
    (hlen : Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) 0 L = ENNReal.ofReal L) :
    ∀ᵐ t ∂(volume.restrict (Ioo c (c + L))),
      1 ≤ ‖curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t‖ := by
  have h := ae_one_le_norm_curveVelocity_of_pathELength g_R hlip
    (by simpa only [sub_zero] using hlen)
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - c) volume volume :=
    measurePreserving_sub_right volume c
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hmp.quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).mp h)] with t ht hmem
  have hsub_mem : t - c ∈ Icc 0 L := ⟨sub_nonneg.mpr hmem.1.le, by linarith [hmem.2]⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) (t - c)
  · have heq := curveVelocity_comp hderiv hmd
    change curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t =
      (1 : ℝ) • curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (t - c) at heq
    rw [heq, one_smul]
    exact ht hsub_mem
  · have hzero := ht hsub_mem
    rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd] at hzero
    change 1 ≤ ‖(0 : TangentSpace I _)‖ at hzero
    rw [norm_zero] at hzero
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

private theorem isSeqCompact_lipCausalSegment_of_isCauchyTimeFunction
    [I.Boundaryless] [T2Space X] [PreconnectedSpace X]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsCauchyTimeFunction τ_or τ)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (p q : X) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    IsSeqCompact (WithMetric.toWithMetric g_R '' lipCausalSegment τ_or p q) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  dsimp only; intro u hu
  let z : ℕ → X := fun k ↦ WithMetric.ofWithMetric (u k)
  have hz : ∀ k, z k ∈ lipCausalSegment τ_or p q := fun k ↦ by
    obtain ⟨y, hy, hyu⟩ := hu k
    change WithMetric.ofWithMetric (u k) ∈ lipCausalSegment τ_or p q; rwa [← hyu]
  have hpq : LipCausalLe τ_or p q :=
    let hz0 := (mem_lipCausalSegment_iff _ _ _ _).mp (hz 0); hz0.1.trans hz0.2
  by_cases hfp : ∃ᶠ k in atTop, z k = p
  · obtain ⟨φ, hφ_mono, hφ_eq⟩ := exists_subseq_of_frequently hfp
    refine ⟨WithMetric.toWithMetric g_R p,
      mem_image_of_mem _ ((mem_lipCausalSegment_iff _ _ _ _).mpr ⟨.refl τ_or p, hpq⟩),
      φ, hφ_mono, tendsto_const_nhds.congr fun k ↦ ?_⟩
    exact WithMetric.ofWithMetric_injective (g := g_R) (hφ_eq k).symm
  by_cases hfq : ∃ᶠ k in atTop, z k = q
  · obtain ⟨φ, hφ_mono, hφ_eq⟩ := exists_subseq_of_frequently hfq
    refine ⟨WithMetric.toWithMetric g_R q,
      mem_image_of_mem _ ((mem_lipCausalSegment_iff _ _ _ _).mpr ⟨hpq, .refl τ_or q⟩),
      φ, hφ_mono, tendsto_const_nhds.congr fun k ↦ ?_⟩
    exact WithMetric.ofWithMetric_injective (g := g_R) (hφ_eq k).symm
  rw [Filter.not_frequently] at hfp hfq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfp.and hfq)
  let z' : ℕ → X := fun k ↦ z (k + N)
  have hz' : ∀ k, z' k ∈ lipCausalSegment τ_or p q ∧ z' k ≠ p ∧ z' k ≠ q := fun k ↦
    ⟨hz (k + N), hN (k + N) (Nat.le_add_left N k)⟩
  obtain ⟨γ_ext, hγ_ext0, -, -, hγ_ext_fc, hγ_ext_lip, hγ_ext_len, -⟩ :=
    exists_unitSpeed_futureTimelike_curve_of_complete τ_or g_R hcomp q
  obtain ⟨δ_opp, hδ0, -, -, hδ_fc, -, -, hδ_not⟩ :=
    exists_unitSpeed_futureTimelike_curve_of_complete (negTimeOrientation τ_or) g_R hcomp p
  let γ_past : ℝ → X := fun t ↦ δ_opp (-t)
  have hγ_past0 : γ_past 0 = p := by simp [γ_past, hδ0]
  have hγ_past_fc : ∀ a b : ℝ, a < b → IsLipFutureCausalCurveOn τ_or γ_past a b := fun a b hab ↦ by
    have h1 := isLipPastCausalCurveOn_of_negTimeOrientation (hδ_fc (-b) (-a) (neg_lt_neg hab))
    simpa only [sub_neg_eq_add, zero_add, zero_sub] using h1.comp_sub_left 0
  have hγ_past_not : ¬ ∃ w : X, Tendsto γ_past atBot (𝓝 w) := by
    rintro ⟨w, hw⟩
    exact hδ_not ⟨w, by simpa only [γ_past, Function.comp_def, neg_neg] using
      (hw.comp tendsto_neg_atTop_atBot)⟩
  have hpiece : ∀ k : ℕ, ∃ (γ₁ γ₂ : ℝ → X) (L₁ L₂ : ℝ),
      0 < L₁ ∧ 0 < L₂ ∧ γ₁ 0 = p ∧ γ₁ L₁ = z' k ∧ γ₂ 0 = z' k ∧ γ₂ L₂ = q ∧
      IsLipFutureCausalCurveOn τ_or γ₁ 0 L₁ ∧ IsLipFutureCausalCurveOn τ_or γ₂ 0 L₂ ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₁) (Icc 0 L₁) ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₂) (Icc 0 L₂) ∧
      Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ₁) 0 L₁ = ENNReal.ofReal L₁ ∧
      Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ₂) 0 L₂ = ENNReal.ofReal L₂ :=
    fun k ↦ by
      obtain ⟨hz_seg, hzp, hzq⟩ := hz' k
      rw [mem_lipCausalSegment_iff] at hz_seg
      rcases (lipCausalLe_iff τ_or p (z' k)).mp hz_seg.1 with hEq | ⟨c₁, a₁, b₁, hc₁, ha₁, hb₁⟩
      · exact (hzp hEq.symm).elim
      rcases (lipCausalLe_iff τ_or (z' k) q).mp hz_seg.2 with hEq | ⟨c₂, a₂, b₂, hc₂, ha₂, hb₂⟩
      · exact (hzq hEq).elim
      obtain ⟨γ₁, L₁, -, hL₁, -, -, -, -, hγ₁0, hγ₁L, hγ₁_fc, hγ₁_lip, hγ₁_len⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn τ_or g_R hc₁
      obtain ⟨γ₂, L₂, -, hL₂, -, -, -, -, hγ₂0, hγ₂L, hγ₂_fc, hγ₂_lip, hγ₂_len⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn τ_or g_R hc₂
      refine ⟨γ₁, γ₂, L₁, L₂, hL₁, hL₂, hγ₁0.trans ha₁, hγ₁L.trans hb₁,
        hγ₂0.trans ha₂, hγ₂L.trans hb₂, hγ₁_fc, hγ₂_fc, hγ₁_lip, hγ₂_lip, ?_, ?_⟩
      · simpa only [sub_zero] using hγ₁_len 0 L₁ le_rfl hL₁.le le_rfl
      · simpa only [sub_zero] using hγ₂_len 0 L₂ le_rfl hL₂.le le_rfl
  choose γ₁ γ₂ L₁ L₂ hL₁ hL₂ hγ₁0 hγ₁L hγ₂0 hγ₂L hγ₁_fc hγ₂_fc hγ₁_lip hγ₂_lip
    hγ₁_len hγ₂_len using hpiece
  let L_sum : ℕ → ℝ := fun k ↦ L₁ k + L₂ k
  let β_seq : ℕ → ℝ → X := fun k t ↦
    if t ≤ L₁ k then γ₁ k t
    else if t ≤ L_sum k then γ₂ k (t - L₁ k)
    else γ_ext (t - L_sum k)
  have hβ0 : ∀ k, β_seq k 0 = p := fun k ↦ by simp only [β_seq, (hL₁ k).le, ↓reduceIte, hγ₁0 k]
  have hβ_mid : ∀ k, β_seq k (L₁ k) = z' k := fun k ↦ by
    simp only [β_seq, le_rfl, ↓reduceIte, hγ₁L k]
  have hβ_end : ∀ k, β_seq k (L_sum k) = q := fun k ↦ by
    have hnot : ¬ L_sum k ≤ L₁ k := by dsimp only [L_sum]; linarith [hL₂ k]
    simp only [β_seq, hnot, ↓reduceIte, le_rfl, show L_sum k - L₁ k = L₂ k by ring, hγ₂L k]
  have hβ_eq1 : ∀ k, EqOn (β_seq k) (γ₁ k) (Icc 0 (L₁ k)) := fun k t ht ↦ by
    simp only [β_seq, ht.2, ↓reduceIte]
  have hβ_eq2 : ∀ k, EqOn (β_seq k) (fun t ↦ γ₂ k (t - L₁ k)) (Icc (L₁ k) (L_sum k)) :=
    fun k t ht ↦ ht.1.eq_or_lt.elim
      (fun h ↦ by dsimp only; rw [← h, hβ_mid k, sub_self, hγ₂0 k])
      (fun h ↦ by simp only [β_seq, h.not_ge, ↓reduceIte, ht.2])
  have hβ_eq3 : ∀ k, EqOn (β_seq k) (fun t ↦ γ_ext (t - L_sum k)) (Ici (L_sum k)) :=
    fun k t ht ↦ ht.eq_or_lt.elim
      (fun h ↦ by dsimp only; rw [← h, hβ_end k, sub_self, hγ_ext0])
      (fun h ↦ by
        have hnot : ¬ t ≤ L₁ k := by dsimp only [L_sum] at h; linarith [hL₂ k]
        simp only [β_seq, hnot, ↓reduceIte, h.not_ge])
  have hβ_lip : ∀ k, LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Ici 0) := fun k ↦ by
    have hL12 : L₁ k ≤ L_sum k := by dsimp only [L_sum]; linarith [hL₂ k]
    have h1 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Icc 0 (L₁ k)) :=
      fun s hs t ht ↦ by
        simpa only [Function.comp_apply, hβ_eq1 k hs, hβ_eq1 k ht] using hγ₁_lip k hs ht
    have h2 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Icc (L₁ k) (L_sum k)) :=
      fun s hs t ht ↦ by
        have h' := hγ₂_lip k ⟨sub_nonneg.mpr hs.1, by dsimp only [L_sum] at hs; linarith [hs.2]⟩
          ⟨sub_nonneg.mpr ht.1, by dsimp only [L_sum] at ht; linarith [ht.2]⟩
        simpa only [Function.comp_apply, hβ_eq2 k hs, hβ_eq2 k ht, edist_dist, Real.dist_eq,
          sub_sub_sub_cancel_right] using h'
    have h3 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Ici (L_sum k)) :=
      fun s hs t ht ↦ by
        have h' := hγ_ext_lip (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
        simpa only [Function.comp_apply, hβ_eq3 k hs, hβ_eq3 k ht, edist_dist, Real.dist_eq,
          sub_sub_sub_cancel_right] using h'
    have h12 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq k) (Icc 0 (L_sum k)) := by
      rw [← Icc_union_Icc_eq_Icc (hL₁ k).le hL12]
      exact lipschitzOnWith_one_union (right_mem_Icc.mpr (hL₁ k).le) (left_mem_Icc.mpr hL12)
        (fun _ h ↦ h.2) (fun _ h ↦ h.1) h1 h2
    have hunion : Icc 0 (L_sum k) ∪ Ici (L_sum k) = Ici 0 := by
      ext t; simp only [mem_union, mem_Icc, mem_Ici]
      exact ⟨fun h ↦ h.elim (·.1) (fun ht ↦ ((hL₁ k).le.trans hL12).trans ht),
        fun ht ↦ (le_or_gt t (L_sum k)).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ h.le)⟩
    rw [← hunion]
    exact lipschitzOnWith_one_union (right_mem_Icc.mpr ((hL₁ k).le.trans hL12)) self_mem_Ici
      (fun _ h ↦ h.2) (fun _ h ↦ h) h12 h3
  have hβ_fc1 : ∀ k, IsLipFutureCausalCurveOn τ_or (β_seq k) 0 (L₁ k) := fun k ↦
    (hγ₁_fc k).congr (hβ_eq1 k)
  have hβ_fc2 : ∀ k, IsLipFutureCausalCurveOn τ_or (β_seq k) (L₁ k) (L_sum k) := fun k ↦ by
    have h2 : IsLipFutureCausalCurveOn τ_or (fun t ↦ γ₂ k (t - L₁ k)) (L₁ k) (L_sum k) := by
      simpa only [← sub_eq_add_neg, sub_neg_eq_add, zero_add,
        show L₂ k + L₁ k = L_sum k by dsimp only [L_sum]; ring] using
        (hγ₂_fc k).comp_add_const (c := -L₁ k)
    exact h2.congr (hβ_eq2 k)
  have hβ_fc3 : ∀ k (T : ℝ), L_sum k < T →
      IsLipFutureCausalCurveOn τ_or (β_seq k) (L_sum k) T := fun k T hT ↦ by
    have h3 : IsLipFutureCausalCurveOn τ_or (fun t ↦ γ_ext (t - L_sum k)) (L_sum k) T := by
      simpa only [← sub_eq_add_neg, sub_neg_eq_add, zero_add, sub_add_cancel] using
        (hγ_ext_fc 0 (T - L_sum k) (sub_pos.mpr hT)).comp_add_const (c := -L_sum k)
    exact h3.congr (fun t ht ↦ hβ_eq3 k ht.1)
  have hβ_fc : ∀ k (T : ℝ), 0 < T → IsLipFutureCausalCurveOn τ_or (β_seq k) 0 T := fun k T hT ↦ by
    rcases le_or_gt T (L₁ k) with h1 | h1
    · exact (hβ_fc1 k).mono le_rfl hT h1
    rcases le_or_gt T (L_sum k) with h2 | h2
    · exact (hβ_fc1 k).trans ((hβ_fc2 k).mono le_rfl h1 h2)
    · exact ((hβ_fc1 k).trans (hβ_fc2 k)).trans (hβ_fc3 k T h2)
  have hspeed1 : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc 0 (L₁ k))),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖ := fun k ↦
    ae_one_le_norm_curveVelocity_congr g_R
      (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (hβ_eq1 k ht))
      (ae_one_le_norm_curveVelocity_of_pathELength g_R (hγ₁_lip k)
        (by simpa only [sub_zero] using hγ₁_len k))
  have hspeed2 : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc (L₁ k) (L_sum k))),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖ := fun k ↦ by
    refine ae_one_le_norm_curveVelocity_congr g_R
      (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (hβ_eq2 k ht)) ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    simpa only [show L₁ k + L₂ k = L_sum k from rfl] using
      ae_one_le_norm_curveVelocity_shift_of_pathELength g_R (c := L₁ k) (hγ₂_lip k) (hγ₂_len k)
  have hspeed3 : ∀ k (T : ℝ), L_sum k < T →
      ∀ᵐ t ∂(volume.restrict (Icc (L_sum k) T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖ := fun k T hT ↦ by
    refine ae_one_le_norm_curveVelocity_congr g_R
      (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (hβ_eq3 k ht.1)) ?_
    have hlen3 : Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ_ext) 0 (T - L_sum k) =
        ENNReal.ofReal (T - L_sum k) := by
      simpa only [sub_zero] using hγ_ext_len 0 (T - L_sum k) le_rfl (sub_nonneg.mpr hT.le)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    simpa only [add_sub_cancel] using ae_one_le_norm_curveVelocity_shift_of_pathELength g_R
      (c := L_sum k) (hγ_ext_lip.mono Icc_subset_Ici_self) hlen3
  have hβ_speed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖ := fun k T _ ↦ by
    rcases le_or_gt T (L₁ k) with h1 | h1
    · exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_right h1) le_rfl) (hspeed1 k)
    rcases le_or_gt T (L_sum k) with h2 | h2
    · rw [← Icc_union_Icc_eq_Icc (hL₁ k).le h1.le, ae_restrict_union_iff]
      exact ⟨hspeed1 k,
        ae_mono (Measure.restrict_mono (Icc_subset_Icc_right h2) le_rfl) (hspeed2 k)⟩
    · have hL12 : L₁ k ≤ L_sum k := by dsimp only [L_sum]; linarith [hL₂ k]
      rw [← Icc_union_Icc_eq_Icc ((hL₁ k).le.trans hL12) h2.le,
        ← Icc_union_Icc_eq_Icc (hL₁ k).le hL12, ae_restrict_union_iff, ae_restrict_union_iff]
      exact ⟨⟨hspeed1 k, hspeed2 k⟩, hspeed3 k T h2⟩
  obtain ⟨β, φ, hφ_mono, hβ0, hβ_lip, hβ_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Ici_of_lipschitzOnWith_withMetric g_R hcomp p
      (β_seq := β_seq) hβ0 hβ_lip
  have hβ_loclip : ∀ T > 0, IsLocalLipschitzCurveOn I β (Icc 0 T) := fun T _ ↦
    IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R (hβ_lip.mono Icc_subset_Ici_self)
  obtain ⟨hβ_lim_fc, hβ_not⟩ := isLipFutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn
    hg τ_or g_R (fun k T hT ↦ hβ_fc (φ k) T hT) hβ_loclip one_pos
    (fun k T hT ↦ hβ_speed (φ k) T hT) hβ_unif
  let β_full : ℝ → X := fun t ↦ if 0 ≤ t then β t else γ_past t
  have hfull_eq_pos : ∀ {b : ℝ}, 0 < b → EqOn β_full β (Icc 0 b) := fun {b} _ t ht ↦ by
    simp only [β_full, ht.1, ↓reduceIte]
  have hfull_eq_neg : ∀ {a : ℝ}, a < 0 → EqOn β_full γ_past (Icc a 0) := fun {a} _ t ht ↦
    ht.2.eq_or_lt.elim
      (fun h ↦ by dsimp only [β_full]; rw [h, ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim,
        hβ0, hγ_past0])
      (fun h ↦ by simp only [β_full, h.not_ge, ↓reduceIte])
  have hfull_inext : IsInextendibleLipFutureCausalCurve τ_or β_full := by
    rw [isInextendibleLipFutureCausalCurve_iff]
    refine ⟨fun a b hab ↦ ?_, fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · rcases le_or_gt b 0 with hb0 | hb0
      · have ha0 : a < 0 := hab.trans_le hb0
        exact ((hγ_past_fc a 0 ha0).congr (hfull_eq_neg ha0)).mono le_rfl hab hb0
      rcases le_or_gt 0 a with ha0 | ha0
      · exact ((hβ_lim_fc 0 b le_rfl hb0).congr (hfull_eq_pos hb0)).mono ha0 hab le_rfl
      · exact ((hγ_past_fc a 0 ha0).congr (hfull_eq_neg ha0)).trans
          ((hβ_lim_fc 0 b le_rfl hb0).congr (hfull_eq_pos hb0))
    · have hev : (β : ℝ → X) =ᶠ[atTop] β_full :=
        eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ by simp only [β_full, ht, ↓reduceIte]⟩
      exact hβ_not ⟨w, hw.congr' hev.symm⟩
    · have hev : γ_past =ᶠ[atBot] β_full :=
        eventually_atBot.mpr ⟨(-1 : ℝ), fun t ht ↦ by
          simp only [β_full, show ¬ (0 : ℝ) ≤ t by linarith, ↓reduceIte]⟩
      exact hγ_past_not ⟨w, hw.congr' hev.symm⟩
  have hβ_tend_top : Tendsto (τ ∘ β) atTop atTop :=
    ((isCauchyTimeFunction_iff_tendsto hτ.isTimeFunction).mp hτ β_full hfull_inext).1.congr'
      (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ by
        simp only [Function.comp_apply, β_full, ht, ↓reduceIte]⟩)
  have hL_bdd : ∃ M : ℝ, ∀ k : ℕ, L_sum (φ k) ≤ M := by
    by_contra hnb; push Not at hnb
    have hstep : ∀ (N_m m : ℕ), ∃ n > N_m, (m : ℝ) ≤ L_sum (φ n) := fun N_m m ↦ by
      let M_up : ℝ := (Finset.range (N_m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun i ↦ L_sum (φ i))
      obtain ⟨n, hn⟩ := hnb (max M_up m)
      have hgt : N_m < n := by
        by_contra! hle
        linarith [le_max_left M_up (m : ℝ), Finset.le_sup' (fun i ↦ L_sum (φ i))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]
      exact ⟨n, hgt, (le_max_right M_up (m : ℝ)).trans hn.le⟩
    choose next_n hnext_gt hnext_le using hstep
    let θ : ℕ → ℕ := Nat.rec (next_n 0 0) (fun k prev ↦ next_n prev (k + 1))
    have hθ_mono : StrictMono θ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (θ k) (k + 1)
    have hθ_ge : ∀ k : ℕ, (k : ℝ) ≤ L_sum (φ (θ k)) := fun k ↦ by
      cases k with
      | zero => exact hnext_le 0 0
      | succ k => simpa only [Nat.cast_add, Nat.cast_one] using hnext_le (θ k) (k + 1)
    have hle_τ : ∀ T > 0, τ (β T) ≤ τ q := fun T hT ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt T
      have h_ev : ∀ k ≥ K, τ (β_seq (φ (θ k)) T) ≤ τ q := fun k hk ↦ by
        have hTL : T ≤ L_sum (φ (θ k)) :=
          hK.le.trans ((by exact_mod_cast hk : (K : ℝ) ≤ k).trans (hθ_ge k))
        have hle_pq : LipCausalLe τ_or (β_seq (φ (θ k)) T) q := by
          rcases hTL.eq_or_lt with heq | hlt
          · rw [heq, hβ_end]; exact .refl τ_or q
          · exact (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨β_seq (φ (θ k)), T, L_sum (φ (θ k)),
              (hβ_fc (φ (θ k)) (L_sum (φ (θ k)))
                (by dsimp only [L_sum]; linarith [hL₁ (φ (θ k)), hL₂ (φ (θ k))])).mono
                hT.le hlt le_rfl,
              rfl, hβ_end _⟩)
        exact hτ.isTimeFunction.mono_of_lipCausalLe hle_pq
      have htend : Tendsto (fun k ↦ τ (β_seq (φ (θ k)) T)) atTop (𝓝 (τ (β T))) :=
        hτ.isTimeFunction.continuous.continuousAt.tendsto.comp <|
          (WithMetric.continuous_ofWithMetric.tendsto _).comp <|
            ((hβ_unif T hT).tendsto_at ⟨hT.le, le_rfl⟩).comp hθ_mono.tendsto_atTop
      exact le_of_tendsto htend (eventually_atTop.mpr ⟨K, h_ev⟩)
    obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp hβ_tend_top (τ q + 1)
    have h1 := hle_τ (max T₀ 1) (by positivity)
    have h2 := hT₀ (max T₀ 1) (le_max_left T₀ 1)
    dsimp only [Function.comp_apply] at h2
    linarith
  obtain ⟨M, hM⟩ := hL_bdd
  have hs_Icc : ∀ k, L₁ (φ k) ∈ Icc 0 M := fun k ↦
    ⟨(hL₁ (φ k)).le,
      (by dsimp only [L_sum]; linarith [hL₂ (φ k)] : L₁ (φ k) ≤ L_sum (φ k)).trans (hM k)⟩
  obtain ⟨s_star, hs_mem, ψ₁, hψ₁_mono, hs_tend⟩ := isCompact_Icc.isSeqCompact hs_Icc
  have hL_Icc : ∀ k, L_sum (φ (ψ₁ k)) ∈ Icc 0 M := fun k ↦
    ⟨by dsimp only [L_sum]; linarith [hL₁ (φ (ψ₁ k)), hL₂ (φ (ψ₁ k))], hM (ψ₁ k)⟩
  obtain ⟨L_star, hL_mem, ψ₂, hψ₂_mono, hL_tend⟩ := isCompact_Icc.isSeqCompact hL_Icc
  let ψ : ℕ → ℕ := fun k ↦ φ (ψ₁ (ψ₂ k))
  have hψ_mono : StrictMono ψ := hφ_mono.comp (hψ₁_mono.comp hψ₂_mono)
  have hs_tend' : Tendsto (fun k ↦ L₁ (ψ k)) atTop (𝓝 s_star) :=
    hs_tend.comp hψ₂_mono.tendsto_atTop
  have hL_le : s_star ≤ L_star := le_of_tendsto_of_tendsto hs_tend' hL_tend
    (Eventually.of_forall fun k ↦ by dsimp only [Function.comp_def, ψ, L_sum]; linarith [hL₂ (ψ k)])
  have hunif_M : TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ k))
      (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 (M + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hβ_unif (M + 1) (by linarith [hs_mem.1, hs_mem.2])) ε hε)
    exact eventually_atTop.mpr ⟨K, fun k hk t ht ↦ hK (ψ₁ (ψ₂ k))
      (hk.trans ((hψ₁_mono.comp hψ₂_mono).id_le k)) t ht⟩
  have heval_tend : ∀ {t : ℕ → ℝ} {t₀ : ℝ}, (∀ k, t k ∈ Icc 0 (M + 1)) →
      t₀ ∈ Icc 0 (M + 1) → Tendsto t atTop (𝓝 t₀) →
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (ψ k) (t k))) atTop
        (𝓝 (WithMetric.toWithMetric g_R (β t₀))) := by
    intro t t₀ ht_mem ht₀ ht_tend
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif_M (ε / 2) (half_pos hε))
    have hcont_t : Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β (t k))) atTop
        (𝓝 (WithMetric.toWithMetric g_R (β t₀))) :=
      (hβ_lip.continuousOn.mono Icc_subset_Ici_self).continuousWithinAt ht₀ |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
          (Eventually.of_forall ht_mem))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcont_t (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left N₁ N₂) hk) (t k) (ht_mem k)
    have h2 := hN₂ k (le_trans (le_max_right N₁ N₂) hk)
    dsimp only [Function.comp_apply] at h1; rw [dist_comm] at h1
    exact (dist_triangle _ (WithMetric.toWithMetric g_R (β (t k))) _).trans_lt (by linarith)
  have hL_eq : β L_star = q := WithMetric.toWithMetric_injective g_R <| tendsto_nhds_unique
    (heval_tend (fun k ↦ ⟨(by dsimp only [L_sum]; linarith [hL₁ (ψ k), hL₂ (ψ k)]),
        (hM (ψ₁ (ψ₂ k))).trans (by linarith)⟩)
      ⟨hL_mem.1, hL_mem.2.trans (by linarith)⟩ hL_tend)
    (by simpa only [Function.comp_def, ψ, hβ_end] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ WithMetric.toWithMetric g_R q) atTop _))
  have hmem_seg : β s_star ∈ lipCausalSegment τ_or p q := by
    refine (mem_lipCausalSegment_iff _ _ _ _).mpr ⟨?_, ?_⟩
    · rcases hs_mem.1.eq_or_lt with h0 | h0
      · rw [← h0, hβ0]; exact .refl τ_or p
      · exact (lipCausalLe_iff _ _ _).mpr
          (Or.inr ⟨β, 0, s_star, hβ_lim_fc 0 s_star le_rfl h0, hβ0, rfl⟩)
    · rcases hL_le.eq_or_lt with hEq | hlt
      · rw [hEq, hL_eq]; exact .refl τ_or q
      · exact (lipCausalLe_iff _ _ _).mpr
          (Or.inr ⟨β, s_star, L_star, hβ_lim_fc s_star L_star hs_mem.1 hlt, rfl, hL_eq⟩)
  refine ⟨WithMetric.toWithMetric g_R (β s_star), mem_image_of_mem _ hmem_seg,
    fun k ↦ ψ k + N, StrictMono.add_const hψ_mono N, ?_⟩
  have hs_tend_u := heval_tend (fun k ↦ ⟨(hL₁ (ψ k)).le,
      (by dsimp only [L_sum]; linarith [hL₂ (ψ k)] : L₁ (ψ k) ≤ L_sum (ψ k)).trans
        ((hM (ψ₁ (ψ₂ k))).trans (by linarith))⟩)
    ⟨hs_mem.1, hs_mem.2.trans (by linarith)⟩ hs_tend'
  refine hs_tend_u.congr fun k ↦ ?_
  rw [hβ_mid (ψ k)]; dsimp only [z', z]; rfl

/-- Every smooth Lorentzian spacetime admitting a Cauchy time function is Lipschitz globally
hyperbolic. -/
theorem isLipGloballyHyperbolic_of_isCauchyTimeFunction
    [I.Boundaryless] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsCauchyTimeFunction τ_or τ) :
    IsLipGloballyHyperbolic n g τ_or := by
  rw [isLipGloballyHyperbolic_iff]
  refine ⟨hg, isLipCausalSpacetime_of_isTimeFunction hτ.isTimeFunction, fun p q ↦ ?_⟩
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hcomp_w : IsCompact (WithMetric.toWithMetric g_R '' lipCausalSegment τ_or p q) :=
    (isSeqCompact_lipCausalSegment_of_isCauchyTimeFunction hg hτ g_R hcomp p q).isCompact
  have himg := hcomp_w.image (WithMetric.continuous_ofWithMetric (g := g_R))
  simpa only [image_image, WithMetric.ofWithMetric_toWithMetric, image_id'] using himg

end CauchyGlobalHyperbolic

end TauCeti.Manifold

end
