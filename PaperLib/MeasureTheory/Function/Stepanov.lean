/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Function.LocLp
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.CompactOpen

/-!
# Bebutov Shift Flow and Stepanov Spaces on Locally $L^p$ Functions

This module develops translation operators, the Bebutov shift dynamical system
`MeasureTheory.LocLp.shiftFlow : Flow T (LocLp E p T)`, the Stepanov unit-interval seminorm
`MeasureTheory.LocLp.seminormUnit`, the normed space `MeasureTheory.StepanovBounded E p T`
of Stepanov $S^p$-bounded functions, the equivalence between local $L^p(\mathbb{T}_\ell)$
convergence and unit-interval $L^p([t, t+1])$ convergence, and the continuous embedding of
`C(T, E)` into `LocLp E p T`.

## Main definitions

* `MeasureTheory.LocLp.translate` and `MeasureTheory.LocLp.shiftFlow`: continuous right-translation
  flow $(h, f) \mapsto f^h$ with $f^h(t) = f(t + h)$ on `LocLp E p T`.
* `MeasureTheory.LocLp.seminormUnit`: the $L^p([t, t+1])$ seminorm
  $\left(\int_t^{t+1} \|f(s)\|^p\,ds\right)^{1/p}$.
* `MeasureTheory.StepanovBounded E p T`: the normed additive subgroup of `LocLp E p T` consisting
  of functions with finite Stepanov norm $\|f\|_{S^p} = \sup_{t \in T} \|f\|_{L^p([t, t+1])}$.
* `ContinuousMap.toLocLp`: continuous injective embedding of `C(T, E)` (with the compact-open
  topology) into `LocLp E p T`.

## References

* David Cheban, *The Integration of Stepanov Remotely Almost Periodic Functions*,
  arXiv:2603.07503 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace MeasureTheory

namespace TimeAxis

/-- Canonical unit step $1_T \in T$ characterized by $\mathrm{toReal}(1_T) = 1$. -/
noncomputable def one (T : Type*) [TimeAxis T] : T :=
  Classical.choose (surj_nonneg (T := T) 1 zero_le_one)

section ShiftMeasure

variable {T : Type*} [TimeAxis T]

@[simp]
lemma toReal_one : toReal (one T) = 1 :=
  Classical.choose_spec (surj_nonneg (T := T) 1 zero_le_one)

lemma zero_le_one' : (0 : T) ≤ one T :=
  toReal_le_toReal.mp (by rw [toReal_zero, toReal_one]; exact zero_le_one)

/-- Shifting a restricted box measure by $+h$ is dominated by the restricted measure on the
enlarged box $\mathbb{T}_{\ell + |\mathrm{toReal}(h)|}$. -/
lemma map_restrict_box_add_le (ℓ : ℝ) (h : T) :
    ((measure T).restrict (box T ℓ)).map (· + h) ≤
      (measure T).restrict (box T (ℓ + |toReal h|)) := by
  have hmeas_add : Measurable (fun t : T ↦ t + h) :=
    (continuous_id.add continuous_const).measurable
  refine Measure.le_intro fun s hs _ ↦ ?_
  rw [Measure.map_apply hmeas_add hs,
    Measure.restrict_apply (hmeas_add hs), Measure.restrict_apply hs,
    measure_apply ((hmeas_add hs).inter (measurableSet_box ℓ)),
    measure_apply (hs.inter (measurableSet_box (ℓ + |toReal h|)))]
  have himg : toReal '' (((· + h) ⁻¹' s) ∩ box T ℓ) ⊆
      (· + toReal h) ⁻¹' (toReal '' (s ∩ box T (ℓ + |toReal h|))) := by
    rintro _ ⟨t, ⟨hth, htℓ⟩, rfl⟩
    refine ⟨t + h, ⟨hth, ?_⟩, toReal_add t h⟩
    rw [mem_box, toReal_add]
    exact (abs_add_le _ _).trans (add_le_add htℓ le_rfl)
  calc volume (toReal '' (((· + h) ⁻¹' s) ∩ box T ℓ))
      ≤ volume ((· + toReal h) ⁻¹' (toReal '' (s ∩ box T (ℓ + |toReal h|)))) :=
        measure_mono himg
    _ = volume (toReal '' (s ∩ box T (ℓ + |toReal h|))) := by
        have hms : MeasurableSet (toReal '' (s ∩ box T (ℓ + |toReal h|))) :=
          measurableEmbedding_toReal.measurableSet_image.mpr
            (hs.inter (measurableSet_box (ℓ + |toReal h|)))
        rw [← Measure.map_apply (measurable_add_const (toReal h)) hms,
          map_add_right_eq_self volume (toReal h)]

/-- Right translation $t \mapsto t + h$ is quasi-measure-preserving with respect to
`TimeAxis.measure T`. -/
lemma quasiMeasurePreserving_add_right (h : T) :
    QuasiMeasurePreserving (fun t : T ↦ t + h) (measure T) (measure T) := by
  have hmeas_add : Measurable (fun t : T ↦ t + h) :=
    (continuous_id.add continuous_const).measurable
  refine ⟨hmeas_add.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply hmeas_add hs, ← inter_univ ((· + h) ⁻¹' s), ← iUnion_box_nat, inter_iUnion]
  refine measure_iUnion_null fun n ↦ ?_
  have hle := map_restrict_box_add_le (n + 1 : ℝ) h s
  rw [Measure.map_apply hmeas_add hs, Measure.restrict_apply (hmeas_add hs),
    Measure.restrict_apply hs] at hle
  refine le_antisymm ?_ bot_le
  calc measure T (((· + h) ⁻¹' s) ∩ box T (n + 1 : ℝ))
      ≤ measure T (s ∩ box T ((n + 1 : ℝ) + |toReal h|)) := hle
    _ ≤ measure T s := measure_mono inter_subset_left
    _ = 0 := h0

/-- Pushing forward `(measure T).restrict s` along `toReal` yields `volume.restrict (toReal '' s)`.
-/
lemma map_toReal_restrict {s : Set T} (hs : MeasurableSet s) :
    Measure.map toReal ((measure T).restrict s) = volume.restrict (toReal '' s) := by
  ext A hA
  rw [Measure.map_apply measurableEmbedding_toReal.measurable hA,
    Measure.restrict_apply (measurableEmbedding_toReal.measurable hA),
    Measure.restrict_apply hA,
    measure_apply ((measurableEmbedding_toReal.measurable hA).inter hs)]
  congr 1
  ext r
  simp only [mem_image, mem_inter_iff, mem_preimage]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨htA, hts⟩, rfl⟩
    exact ⟨htA, t, hts, rfl⟩
  · rintro ⟨hrA, t, hts, rfl⟩
    exact ⟨t, ⟨hrA, hts⟩, rfl⟩

end ShiftMeasure

end TimeAxis

/-! ### Translation and Bebutov shift flow on `LocLp E p T` -/

namespace LocLp

section Shift

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

omit [Fact (1 ≤ p)] in
lemma aestronglyMeasurable_comp_add (f : LocLp E p T) (h : T) :
    AEStronglyMeasurable (fun t : T ↦ (f.val : T → E) (t + h)) (TimeAxis.measure T) :=
  f.val.aestronglyMeasurable.comp_quasiMeasurePreserving
    (TimeAxis.quasiMeasurePreserving_add_right h)

omit [Fact (1 ≤ p)] in
private lemma aestronglyMeasurable_map_restrict_add (f : LocLp E p T) (s : Set T) (h : T) :
    AEStronglyMeasurable (f.val : T → E)
      (((TimeAxis.measure T).restrict s).map (· + h)) :=
  f.val.aestronglyMeasurable.mono_ac
    ((Measure.map_mono Measure.restrict_le_self
      (continuous_id.add continuous_const).measurable).absolutelyContinuous.trans
      (TimeAxis.quasiMeasurePreserving_add_right h).absolutelyContinuous)

/-- Right translation $f^h(t) = f(t + h)$ on `LocLp E p T`. -/
noncomputable def translate (h : T) (f : LocLp E p T) : LocLp E p T :=
  ⟨AEEqFun.mk (fun t : T ↦ (f.val : T → E) (t + h)) (aestronglyMeasurable_comp_add f h), by
    change AEEqFun.mk (fun t : T ↦ (f.val : T → E) (t + h))
      (aestronglyMeasurable_comp_add f h) ∈ (LocLp E p T).carrier
    rw [mem_ofPred_eq]
    intro ℓ hℓ
    have hmeas_add : Measurable (fun t : T ↦ t + h) :=
      (continuous_id.add continuous_const).measurable
    have hae : (AEEqFun.mk (fun t : T ↦ (f.val : T → E) (t + h))
        (aestronglyMeasurable_comp_add f h) : T → E) =ᵐ[
          (TimeAxis.measure T).restrict (TimeAxis.box T ℓ)]
        ((f.val : T → E) ∘ (· + h)) :=
      ae_restrict_of_ae (AEEqFun.coeFn_mk _ _)
    rw [eLpNorm_congr_ae hae,
      ← eLpNorm_map_measure (aestronglyMeasurable_map_restrict_add f (TimeAxis.box T ℓ) h)
        hmeas_add.aemeasurable]
    exact lt_of_le_of_lt (eLpNorm_mono_measure _ (TimeAxis.map_restrict_box_add_le ℓ h))
      (f.property (ℓ + |TimeAxis.toReal h|) (by positivity))⟩

omit [Fact (1 ≤ p)] in
lemma coeFn_translate (h : T) (f : LocLp E p T) :
    ((translate h f).val : T → E) =ᵐ[TimeAxis.measure T] fun t ↦ (f.val : T → E) (t + h) :=
  AEEqFun.coeFn_mk _ _

private lemma seminorm_eq_eLpNorm_toReal (ℓ : ℝ) (hℓ : 0 < ℓ) (f : LocLp E p T) :
    seminorm ℓ hℓ f =
      (eLpNorm (f.val : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ))).toReal := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  calc seminorm ℓ hℓ f = ‖restrictBox ℓ hℓ f‖ := rfl
    _ = (eLpNorm (restrictBox ℓ hℓ f : T → E) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ))).toReal := Lp.norm_def _
    _ = (eLpNorm (f.val : T → E) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ))).toReal := by
        rw [eLpNorm_congr_ae (coeFn_restrictBox ℓ hℓ f)]

/-- Seminorm bound $\|f^h\|_{\ell, p} \le \|f\|_{\ell + |h|, p}$ for right translation. -/
theorem seminorm_translate_le (ℓ : ℝ) (hℓ : 0 < ℓ) (h : T) (f : LocLp E p T) :
    seminorm ℓ hℓ (translate h f) ≤
      seminorm (ℓ + |TimeAxis.toReal h|) (by positivity) f := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  have hℓ' : 0 < ℓ + |TimeAxis.toReal h| := by positivity
  have hf₂ : eLpNorm f.val (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T (ℓ + |TimeAxis.toReal h|))) < ∞ :=
    f.property (ℓ + |TimeAxis.toReal h|) hℓ'
  have hmeas_add : Measurable (fun t : T ↦ t + h) :=
    (continuous_id.add continuous_const).measurable
  rw [seminorm_eq_eLpNorm_toReal, seminorm_eq_eLpNorm_toReal]
  have hae : ((translate h f).val : T → E) =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T ℓ)]
      ((f.val : T → E) ∘ (· + h)) :=
    ae_restrict_of_ae (coeFn_translate h f)
  rw [eLpNorm_congr_ae hae,
    ← eLpNorm_map_measure (aestronglyMeasurable_map_restrict_add f (TimeAxis.box T ℓ) h)
      hmeas_add.aemeasurable]
  exact ENNReal.toReal_mono hf₂.ne
    (eLpNorm_mono_measure _ (TimeAxis.map_restrict_box_add_le ℓ h))

omit [Fact (1 ≤ p)] in
@[simp]
lemma translate_zero (f : LocLp E p T) : translate 0 f = f := by
  ext1
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_translate 0 f] with t ht
  simpa using ht

omit [Fact (1 ≤ p)] in
lemma translate_add (h₁ h₂ : T) (f : LocLp E p T) :
    translate (h₁ + h₂) f = translate h₁ (translate h₂ f) := by
  ext1
  refine AEEqFun.ext ?_
  have hcomp : ∀ᵐ t ∂(TimeAxis.measure T),
      ((translate h₂ f).val : T → E) (t + h₁) = (f.val : T → E) ((t + h₁) + h₂) :=
    (TimeAxis.quasiMeasurePreserving_add_right h₁).ae (coeFn_translate h₂ f)
  filter_upwards [coeFn_translate (h₁ + h₂) f, hcomp,
    coeFn_translate h₁ (translate h₂ f)] with t ht1 ht2 ht3
  rw [ht1, ht3, ht2, add_assoc]

omit [Fact (1 ≤ p)] in
lemma translate_comm (h₁ h₂ : T) (f : LocLp E p T) :
    translate h₁ (translate h₂ f) = translate h₂ (translate h₁ f) := by
  rw [← translate_add, ← translate_add, add_comm]

omit [Fact (1 ≤ p)] in
@[simp]
lemma translate_map_zero (h : T) : translate h (0 : LocLp E p T) = 0 := by
  ext1
  refine AEEqFun.ext ?_
  have h0 : ∀ᵐ t ∂(TimeAxis.measure T), ((0 : LocLp E p T).val : T → E) (t + h) = 0 :=
    (TimeAxis.quasiMeasurePreserving_add_right h).ae AEEqFun.coeFn_zero
  exact Filter.EventuallyEq.trans (coeFn_translate h 0)
    (Filter.EventuallyEq.trans h0 (AEEqFun.coeFn_zero (β := E)).symm)

omit [Fact (1 ≤ p)] in
lemma translate_map_add (h : T) (f g : LocLp E p T) :
    translate h (f + g) = translate h f + translate h g := by
  ext1
  refine AEEqFun.ext ?_
  have hadd : ∀ᵐ t ∂(TimeAxis.measure T),
      ((f + g).val : T → E) (t + h) = (f.val : T → E) (t + h) + (g.val : T → E) (t + h) :=
    (TimeAxis.quasiMeasurePreserving_add_right h).ae (AEEqFun.coeFn_add f.val g.val)
  filter_upwards [coeFn_translate h (f + g), hadd, coeFn_translate h f, coeFn_translate h g,
    AEEqFun.coeFn_add (translate h f).val (translate h g).val] with t ht1 ht2 ht3 ht4 ht5
  rw [ht1, ht2]
  change (f.val : T → E) (t + h) + (g.val : T → E) (t + h) =
    ((translate h f).val + (translate h g).val : T →ₘ[TimeAxis.measure T] E) t
  rw [ht5, Pi.add_apply, ht3, ht4]

omit [Fact (1 ≤ p)] in
lemma translate_map_neg (h : T) (f : LocLp E p T) :
    translate h (-f) = -translate h f := by
  ext1
  refine AEEqFun.ext ?_
  have hneg : ∀ᵐ t ∂(TimeAxis.measure T),
      ((-f).val : T → E) (t + h) = -(f.val : T → E) (t + h) :=
    (TimeAxis.quasiMeasurePreserving_add_right h).ae (AEEqFun.coeFn_neg f.val)
  filter_upwards [coeFn_translate h (-f), hneg, coeFn_translate h f,
    AEEqFun.coeFn_neg (translate h f).val] with t ht1 ht2 ht3 ht4
  rw [ht1, ht2]
  change -(f.val : T → E) (t + h) =
    (-(translate h f).val : T →ₘ[TimeAxis.measure T] E) t
  rw [ht4, Pi.neg_apply, ht3]

omit [Fact (1 ≤ p)] in
lemma translate_map_sub (h : T) (f g : LocLp E p T) :
    translate h (f - g) = translate h f - translate h g := by
  rw [sub_eq_add_neg, translate_map_add, translate_map_neg, ← sub_eq_add_neg]

/-- Translation covariance of `LocLp.intervalIntegral`:
$\int_a^b f^h(s)\,ds = \int_{a+h}^{b+h} f(s)\,ds$. -/
theorem intervalIntegral_translate [NormedSpace ℝ E] (h : T) (f : LocLp E p T) (a b : T) :
    intervalIntegral (translate h f) a b = intervalIntegral f (a + h) (b + h) := by
  have hle : ∀ u v : T, u ≤ v →
      intervalIntegral (translate h f) u v = intervalIntegral f (u + h) (v + h) := by
    intro u v huv
    have huvh : u + h ≤ v + h := add_le_add_left huv h
    rw [intervalIntegral_of_le (translate h f) huv, intervalIntegral_of_le f huvh]
    have hae : ((translate h f).val : T → E) =ᵐ[(TimeAxis.measure T).restrict (Icc u v)]
        fun t : T ↦ (f.val : T → E) (t + h) :=
      ae_restrict_of_ae (coeFn_translate h f)
    rw [integral_congr_ae hae, ← TimeAxis.map_restrict_Icc_add huv h,
      integral_map (measurable_add_const h).aemeasurable]
    rw [TimeAxis.map_restrict_Icc_add huv h]
    exact (integrableOn_Icc f huvh).aestronglyMeasurable
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · have hbah : b + h ≤ a + h := add_le_add_left hba h
    rw [← neg_neg (intervalIntegral (translate h f) a b),
      ← intervalIntegral_symm (translate h f) a b,
      ← neg_neg (intervalIntegral f (a + h) (b + h)),
      ← intervalIntegral_symm f (a + h) (b + h), hle b a hba]

omit [Fact (1 ≤ p)] in
private lemma eLpNorm_le_of_ae_norm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) {c : ℝ} (hc : 0 ≤ c)
    {q : ℝ} (hq : 0 < q) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal c * (μ univ) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  refine (eLpNorm_mono_ae (g := fun _ : α ↦ c) hf (h.mono fun x hx ↦ ?_)).trans (le_of_eq ?_)
  · simpa [Real.norm_eq_abs, abs_of_nonneg hc] using hx
  · rw [eLpNorm_const' c hq0 hqtop, ENNReal.toReal_ofReal hq.le,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]

private theorem exists_continuous_approx_on_box [NormedSpace ℝ E]
    (f₀ : LocLp E p T) {L : ℝ} (hL : 0 < L) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ → E, Continuous ψ ∧ HasCompactSupport ψ ∧
      eLpNorm ((f₀.val : T → E) - ψ ∘ TimeAxis.toReal) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T L)) ≤ ENNReal.ofReal η := by
  classical
  have hgT_asm : AEStronglyMeasurable ((TimeAxis.box T L).indicator (f₀.val : T → E))
      (TimeAxis.measure T) :=
    f₀.val.aestronglyMeasurable.indicator (TimeAxis.measurableSet_box L)
  let gT₀ : T → E := (TimeAxis.box T L).indicator
    (hgT_asm.mk ((TimeAxis.box T L).indicator (f₀.val : T → E)))
  have hgT_ae : ((TimeAxis.box T L).indicator (f₀.val : T → E)) =ᵐ[TimeAxis.measure T] gT₀ := by
    filter_upwards [hgT_asm.ae_eq_mk] with t ht
    by_cases h : t ∈ TimeAxis.box T L
    · simp only [gT₀, indicator_of_mem h] at ht ⊢
      exact ht
    · simp [gT₀, h]
  have hgT₀_sm : StronglyMeasurable gT₀ :=
    hgT_asm.stronglyMeasurable_mk.indicator (TimeAxis.measurableSet_box L)
  let gℝ : ℝ → E := Function.extend TimeAxis.toReal gT₀ (fun _ ↦ 0)
  have hg_comp : gℝ ∘ TimeAxis.toReal = gT₀ :=
    funext fun t ↦ TimeAxis.toReal_injective.extend_apply gT₀ (fun _ ↦ 0) t
  have hg_meas : AEStronglyMeasurable gℝ volume :=
    (TimeAxis.measurableEmbedding_toReal.stronglyMeasurable_extend
      hgT₀_sm stronglyMeasurable_zero).aestronglyMeasurable
  have hbox_closed : IsClosed (TimeAxis.toReal '' TimeAxis.box T L) :=
    (TimeAxis.isCompact_box L).image TimeAxis.isClosedEmbedding_toReal.continuous |>.isClosed
  have hg_ind_ae : gℝ =ᵐ[volume] (TimeAxis.toReal '' TimeAxis.box T L).indicator gℝ := by
    refine Eventually.of_forall fun r ↦ ?_
    by_cases hr : r ∈ TimeAxis.toReal '' TimeAxis.box T L
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      by_cases hex : ∃ t : T, TimeAxis.toReal t = r
      · obtain ⟨t, rfl⟩ := hex
        have ht : t ∉ TimeAxis.box T L := fun ht ↦ hr ⟨t, ht, rfl⟩
        dsimp [gℝ]
        rw [TimeAxis.toReal_injective.extend_apply]
        exact indicator_of_notMem ht _
      · exact Function.extend_apply' gT₀ (fun _ ↦ 0) r hex
  have hmap_le : Measure.map TimeAxis.toReal ((TimeAxis.measure T).restrict (TimeAxis.box T L)) ≤
      volume :=
    (TimeAxis.map_toReal_restrict (TimeAxis.measurableSet_box L)).trans_le Measure.restrict_le_self
  have hg_lt : eLpNorm gℝ (ENNReal.ofReal p) volume < ∞ := by
    rw [eLpNorm_congr_ae hg_ind_ae,
      eLpNorm_indicator_eq_eLpNorm_restrict hbox_closed.measurableSet.nullMeasurableSet,
      ← TimeAxis.map_toReal_restrict (TimeAxis.measurableSet_box L),
      eLpNorm_map_measure (hg_meas.mono_measure hmap_le)
        TimeAxis.measurableEmbedding_toReal.measurable.aemeasurable, hg_comp]
    have hae_gT : gT₀ =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T L)] (f₀.val : T → E) := by
      have h1 : gT₀ =ᵐ[(TimeAxis.measure T).restrict (TimeAxis.box T L)]
          ((TimeAxis.box T L).indicator (f₀.val : T → E)) :=
        ae_restrict_of_ae hgT_ae.symm
      refine h1.trans ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (TimeAxis.measurableSet_box L)]
      exact Eventually.of_forall fun t ht ↦ indicator_of_mem ht _
    rw [eLpNorm_congr_ae hae_gT]
    exact f₀.property L hL
  have hg_mem : MemLp gℝ (ENNReal.ofReal p) volume :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (p_pos (p := p)))).mpr hg_lt
  obtain ⟨ψ, hψ_supp, hψ_le, hψ_cont, _⟩ :=
    hg_mem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hη).ne'
  refine ⟨ψ, hψ_cont, hψ_supp, ?_⟩
  have hae_sub : ((f₀.val : T → E) - ψ ∘ TimeAxis.toReal) =ᵐ[
      (TimeAxis.measure T).restrict (TimeAxis.box T L)]
      ((gℝ - ψ) ∘ TimeAxis.toReal) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (TimeAxis.measurableSet_box L)]
    filter_upwards [hgT_ae] with t ht_ae ht
    simp only [Pi.sub_apply, Function.comp_apply]
    have hgt : gℝ (TimeAxis.toReal t) = (f₀.val : T → E) t := by
      rw [← Function.comp_apply (f := gℝ), hg_comp, ← ht_ae]
      exact indicator_of_mem ht _
    rw [hgt]
  rw [eLpNorm_congr_ae hae_sub,
    ← eLpNorm_map_measure ((hg_meas.sub hψ_cont.aestronglyMeasurable).mono_measure hmap_le)
      TimeAxis.measurableEmbedding_toReal.measurable.aemeasurable,
    TimeAxis.map_toReal_restrict (TimeAxis.measurableSet_box L)]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hψ_le

private theorem continuous_translate_const [NormedSpace ℝ E] (f₀ : LocLp E p T) :
    Continuous (fun h : T ↦ translate h f₀) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  have : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  have hp_pos : 0 < p := p_pos (p := p)
  rw [continuous_iff_continuousAt]
  intro h₀
  rw [ContinuousAt, tendsto_iff_forall_seminorm_tendsto]
  intro ℓ hℓ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L : ℝ := ℓ + |TimeAxis.toReal h₀| + 2
  have hL : 0 < L := by positivity
  set μℓ := (TimeAxis.measure T).restrict (TimeAxis.box T ℓ)
  have hμℓ_lt : μℓ univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact TimeAxis.measure_box_lt_top ℓ
  set C : ℝ := ((μℓ univ) ^ (1 / p)).toReal + 1
  have hC : 0 < C := by positivity
  set η : ℝ := ε / (4 * C)
  have hη : 0 < η := by positivity
  obtain ⟨ψ, hψ_cont, hψ_supp, hψ_approx⟩ := exists_continuous_approx_on_box f₀ hL hη
  have hψ_uc : UniformContinuous ψ := hψ_supp.uniformContinuous_of_continuous hψ_cont
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuous_iff.mp hψ_uc η hη
  set δ : ℝ := min δ₁ 1
  have hδ : 0 < δ := lt_min hδ₁ zero_lt_one
  have hnhds : ∀ᶠ h : T in 𝓝 h₀, |TimeAxis.toReal h - TimeAxis.toReal h₀| < δ := by
    have hcont := TimeAxis.isClosedEmbedding_toReal.continuous.tendsto h₀
    filter_upwards [Metric.tendsto_nhds.mp hcont δ hδ] with h hh
    rwa [Real.dist_eq] at hh
  filter_upwards [hnhds] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg ℓ hℓ _)]
  have hh1 : |TimeAxis.toReal h - TimeAxis.toReal h₀| < 1 := hh.trans_le (min_le_right _ _)
  have hhδ₁ : |TimeAxis.toReal h - TimeAxis.toReal h₀| < δ₁ := hh.trans_le (min_le_left _ _)
  have hbox_h : ℓ + |TimeAxis.toReal h| ≤ L := by
    have htri : |TimeAxis.toReal h| ≤
        |TimeAxis.toReal h₀| + |TimeAxis.toReal h - TimeAxis.toReal h₀| := by
      have hdecomp : TimeAxis.toReal h =
          TimeAxis.toReal h₀ + (TimeAxis.toReal h - TimeAxis.toReal h₀) := by ring
      conv_lhs => rw [hdecomp]
      exact abs_add_le (TimeAxis.toReal h₀) (TimeAxis.toReal h - TimeAxis.toReal h₀)
    linarith
  have hbox_h₀ : ℓ + |TimeAxis.toReal h₀| ≤ L := by linarith
  let φ : T → E := ψ ∘ TimeAxis.toReal
  have hφ_cont : Continuous φ := hψ_cont.comp TimeAxis.isClosedEmbedding_toReal.continuous
  have hterm1 : eLpNorm (fun t : T ↦ (f₀.val : T → E) (t + h) - φ (t + h))
      (ENNReal.ofReal p) μℓ ≤ ENNReal.ofReal η := by
    have hmeas_add : Measurable (fun t : T ↦ t + h) :=
      (continuous_id.add continuous_const).measurable
    have hasm : AEStronglyMeasurable ((f₀.val : T → E) - φ)
        (((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)).map (· + h)) :=
      (f₀.val.aestronglyMeasurable.sub hφ_cont.aestronglyMeasurable).mono_ac
        ((Measure.map_mono Measure.restrict_le_self hmeas_add).absolutelyContinuous.trans
          (TimeAxis.quasiMeasurePreserving_add_right h).absolutelyContinuous)
    change eLpNorm (((f₀.val : T → E) - φ) ∘ (· + h)) (ENNReal.ofReal p) μℓ ≤ ENNReal.ofReal η
    rw [← eLpNorm_map_measure hasm hmeas_add.aemeasurable]
    exact (eLpNorm_mono_measure _ ((TimeAxis.map_restrict_box_add_le ℓ h).trans
      (Measure.restrict_mono (TimeAxis.box_mono hbox_h) le_rfl))).trans hψ_approx
  have hterm3 : eLpNorm (fun t : T ↦ φ (t + h₀) - (f₀.val : T → E) (t + h₀))
      (ENNReal.ofReal p) μℓ ≤ ENNReal.ofReal η := by
    have hmeas_add : Measurable (fun t : T ↦ t + h₀) :=
      (continuous_id.add continuous_const).measurable
    have hasm : AEStronglyMeasurable (φ - (f₀.val : T → E))
        (((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)).map (· + h₀)) :=
      (hφ_cont.aestronglyMeasurable.sub f₀.val.aestronglyMeasurable).mono_ac
        ((Measure.map_mono Measure.restrict_le_self hmeas_add).absolutelyContinuous.trans
          (TimeAxis.quasiMeasurePreserving_add_right h₀).absolutelyContinuous)
    change eLpNorm ((φ - (f₀.val : T → E)) ∘ (· + h₀)) (ENNReal.ofReal p) μℓ ≤ ENNReal.ofReal η
    rw [← eLpNorm_map_measure hasm hmeas_add.aemeasurable]
    have hneg_eq : eLpNorm (φ - (f₀.val : T → E)) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T L)) =
        eLpNorm ((f₀.val : T → E) - φ) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T L)) := by
      rw [← neg_sub (f₀.val : T → E) φ, eLpNorm_neg]
    exact (eLpNorm_mono_measure _ ((TimeAxis.map_restrict_box_add_le ℓ h₀).trans
      (Measure.restrict_mono (TimeAxis.box_mono hbox_h₀) le_rfl))).trans
      (hneg_eq.trans_le hψ_approx)
  have hterm2 : eLpNorm (fun t : T ↦ φ (t + h) - φ (t + h₀)) (ENNReal.ofReal p) μℓ ≤
      ENNReal.ofReal η * (μℓ univ) ^ (1 / p) := by
    have hpt : ∀ t : T, ‖φ (t + h) - φ (t + h₀)‖ ≤ η := by
      intro t
      dsimp only [φ, Function.comp_apply]
      have hd : dist (TimeAxis.toReal (t + h)) (TimeAxis.toReal (t + h₀)) < δ₁ := by
        rw [Real.dist_eq, TimeAxis.toReal_add, TimeAxis.toReal_add]
        have : TimeAxis.toReal t + TimeAxis.toReal h -
            (TimeAxis.toReal t + TimeAxis.toReal h₀) =
            TimeAxis.toReal h - TimeAxis.toReal h₀ := by ring
        rw [this]
        exact hhδ₁
      rw [← dist_eq_norm]
      exact (hδ₁_spec hd).le
    have hasm2' : AEStronglyMeasurable (fun t : T ↦ φ (t + h) - φ (t + h₀)) μℓ :=
      ((hφ_cont.comp (continuous_id.add continuous_const)).sub
        (hφ_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    exact eLpNorm_le_of_ae_norm_le hasm2' hη.le hp_pos (Eventually.of_forall hpt)
  have hae_diff : ((translate h f₀ - translate h₀ f₀).val : T → E) =ᵐ[μℓ]
      fun t : T ↦ ((f₀.val : T → E) (t + h) - φ (t + h)) +
        ((φ (t + h) - φ (t + h₀)) + (φ (t + h₀) - (f₀.val : T → E) (t + h₀))) := by
    filter_upwards
      [ae_restrict_of_ae (AEEqFun.coeFn_sub (translate h f₀).val (translate h₀ f₀).val),
      ae_restrict_of_ae (coeFn_translate h f₀),
      ae_restrict_of_ae (coeFn_translate h₀ f₀)] with t ht1 ht2 ht3
    have ht2' : ((translate h f₀).val : T → E) t = (f₀.val : T → E) (t + h) := ht2
    have ht3' : ((translate h₀ f₀).val : T → E) t = (f₀.val : T → E) (t + h₀) := ht3
    change ((translate h f₀).val - (translate h₀ f₀).val : T →ₘ[TimeAxis.measure T] E) t = _
    rw [ht1, Pi.sub_apply, ht2', ht3']
    abel
  have h123 : eLpNorm ((translate h f₀ - translate h₀ f₀).val : T → E) (ENNReal.ofReal p) μℓ ≤
      ENNReal.ofReal η + (ENNReal.ofReal η * (μℓ univ) ^ (1 / p) + ENNReal.ofReal η) := by
    rw [eLpNorm_congr_ae hae_diff]
    exact (eLpNorm_add_le one_le_ofReal_p).trans
      (add_le_add hterm1 ((eLpNorm_add_le one_le_ofReal_p).trans
        (add_le_add hterm2 hterm3)))
  rw [seminorm_eq_eLpNorm_toReal]
  have hne_rhs : ENNReal.ofReal η +
      (ENNReal.ofReal η * (μℓ univ) ^ (1 / p) + ENNReal.ofReal η) ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.add_ne_top.mpr ⟨?_, ENNReal.ofReal_ne_top⟩⟩
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμℓ_lt.ne)
  refine (ENNReal.toReal_mono hne_rhs h123).trans_lt ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμℓ_lt.ne), ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμℓ_lt.ne)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le]
  have hC1 : 1 ≤ C := by linarith [ENNReal.toReal_nonneg (a := (μℓ univ) ^ (1 / p))]
  have hC2 : ((μℓ univ) ^ (1 / p)).toReal ≤ C := by linarith
  have hstep : η + (η * ((μℓ univ) ^ (1 / p)).toReal + η) ≤ 3 * (η * C) := by
    nlinarith
  have h3ηC : 3 * (η * C) = 3 * ε / 4 := by
    dsimp only [η]
    field_simp
  linarith

/-- Joint continuity of the shift action `(h, f) ↦ translate h f` on `T × LocLp E p T`. -/
theorem continuous_translate [NormedSpace ℝ E] :
    Continuous (fun q : T × LocLp E p T ↦ translate q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨h₀, f₀⟩
  have hconst_cont : Continuous (fun h : T ↦ translate h f₀) := continuous_translate_const f₀
  rw [ContinuousAt, tendsto_iff_forall_seminorm_tendsto]
  intro ℓ hℓ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L : ℝ := ℓ + |TimeAxis.toReal h₀| + 2
  have hL : 0 < L := by positivity
  have hh_mem : {h : T | |TimeAxis.toReal h - TimeAxis.toReal h₀| ≤ 1} ∈ 𝓝 h₀ := by
    have hlim := Metric.tendsto_nhds.mp
      (TimeAxis.isClosedEmbedding_toReal.continuous.tendsto h₀) 1 zero_lt_one
    filter_upwards [hlim] with h hh
    rw [Real.dist_eq] at hh
    exact hh.le
  have hshift_mem : {h : T | seminorm ℓ hℓ (translate h f₀ - translate h₀ f₀) < ε / 2} ∈ 𝓝 h₀ := by
    have hlim := Metric.tendsto_nhds.mp
      ((tendsto_iff_forall_seminorm_tendsto.mp (hconst_cont.tendsto h₀)) ℓ hℓ)
      (ε / 2) (half_pos hε)
    filter_upwards [hlim] with h hh
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (seminorm_nonneg ℓ hℓ (translate h f₀ - translate h₀ f₀))] at hh
  have hf_mem : {f : LocLp E p T | seminorm L hL (f - f₀) < ε / 2} ∈ 𝓝 f₀ := by
    have hid : Tendsto (fun f : LocLp E p T ↦ f) (𝓝 f₀) (𝓝 f₀) := tendsto_id
    have hlim := Metric.tendsto_nhds.mp
      ((tendsto_iff_forall_seminorm_tendsto.mp hid) L hL)
      (ε / 2) (half_pos hε)
    filter_upwards [hlim] with f hf
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg L hL (f - f₀))] at hf
  have hprod_mem : {q : T × LocLp E p T |
      (|TimeAxis.toReal q.1 - TimeAxis.toReal h₀| ≤ 1 ∧
        seminorm ℓ hℓ (translate q.1 f₀ - translate h₀ f₀) < ε / 2) ∧
      seminorm L hL (q.2 - f₀) < ε / 2} ∈ 𝓝 (h₀, f₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Filter.inter_mem hh_mem hshift_mem) hf_mem
  filter_upwards [hprod_mem] with q ⟨⟨hq1, hq3⟩, hq2⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg ℓ hℓ _)]
  have hℓq : 0 < ℓ + |TimeAxis.toReal q.1| := by positivity
  have hbox_q : ℓ + |TimeAxis.toReal q.1| ≤ L := by
    have htri : |TimeAxis.toReal q.1| ≤
        |TimeAxis.toReal h₀| + |TimeAxis.toReal q.1 - TimeAxis.toReal h₀| := by
      have hdecomp : TimeAxis.toReal q.1 =
          TimeAxis.toReal h₀ + (TimeAxis.toReal q.1 - TimeAxis.toReal h₀) := by ring
      conv_lhs => rw [hdecomp]
      exact abs_add_le (TimeAxis.toReal h₀) (TimeAxis.toReal q.1 - TimeAxis.toReal h₀)
    have hL_def : L = ℓ + |TimeAxis.toReal h₀| + 2 := rfl
    linarith only [htri, hq1, hL_def]
  have hsplit : translate q.1 q.2 - translate h₀ f₀ =
      translate q.1 (q.2 - f₀) + (translate q.1 f₀ - translate h₀ f₀) := by
    rw [translate_map_sub]
    abel
  calc seminorm ℓ hℓ (translate q.1 q.2 - translate h₀ f₀)
      ≤ seminorm ℓ hℓ (translate q.1 (q.2 - f₀)) +
        seminorm ℓ hℓ (translate q.1 f₀ - translate h₀ f₀) := by
          rw [hsplit]
          exact seminorm_add_le ℓ hℓ _ _
    _ ≤ seminorm (ℓ + |TimeAxis.toReal q.1|) hℓq (q.2 - f₀) +
        seminorm ℓ hℓ (translate q.1 f₀ - translate h₀ f₀) :=
          add_le_add (seminorm_translate_le ℓ hℓ q.1 (q.2 - f₀)) le_rfl
    _ ≤ seminorm L hL (q.2 - f₀) +
        seminorm ℓ hℓ (translate q.1 f₀ - translate h₀ f₀) :=
          add_le_add (seminorm_mono hℓq hL hbox_q (q.2 - f₀)) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hq2 hq3
    _ = ε := add_halves ε

/-- The Bebutov shift dynamical system $(L^p_{\mathrm{loc}}(T, E), T, \sigma)$ acting by
$\sigma(\tau, f) = f^\tau$. -/
noncomputable def shiftFlow [NormedSpace ℝ E] : Flow T (LocLp E p T) where
  toFun := translate
  cont' := continuous_translate
  map_add' h₁ h₂ f := translate_add h₁ h₂ f
  map_zero' := translate_zero

@[simp]
lemma shiftFlow_apply [NormedSpace ℝ E] (h : T) (f : LocLp E p T) :
    shiftFlow h f = translate h f :=
  rfl

end Shift

/-! ### Stepanov unit-interval seminorm and $S^p$-bounded spaces -/

section StepanovSeminorm

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

/-- The Stepanov unit-interval $L^p$ seminorm
$\left(\int_t^{t+1} \|f(s)\|^p\,ds\right)^{1/p}$ for $f \in L^p_{\mathrm{loc}}(T, E)$
and $t \in T$. -/
noncomputable def seminormUnit (f : LocLp E p T) (t : T) : ℝ :=
  (eLpNorm (f.val : T → E) (ENNReal.ofReal p)
    ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T)))).toReal

omit [Fact (1 ≤ p)] in
/-- Definitional equality for `LocLp.seminormUnit`. -/
lemma seminormUnit_def (f : LocLp E p T) (t : T) :
    seminormUnit f t =
      (eLpNorm (f.val : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T)))).toReal := rfl

/-- Pointwise bound on `[t, t + 1]` implies the corresponding bound on `LocLp.seminormUnit`. -/
theorem seminormUnit_le_of_forall_norm_le (f : LocLp E p T) (t : T) {g : T → E}
    (hg : AEStronglyMeasurable g ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))))
    (hae : (f.val : T → E) =ᵐ[(TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))] g)
    {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ s ∈ Icc t (t + TimeAxis.one T), ‖g s‖ ≤ C) :
    seminormUnit f t ≤ C := by
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [seminormUnit_def, eLpNorm_congr_ae hae]
  have h1 := eLpNorm_mono_ae (p := ENNReal.ofReal p) (g := fun _ : T ↦ C) hg
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hC]
      exact hpt s hs))
  have hle_t : t ≤ t + TimeAxis.one T :=
    TimeAxis.toReal_le_toReal.mp (by rw [TimeAxis.toReal_add, TimeAxis.toReal_one]; linarith)
  have hmeas_one : ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))) univ = 1 := by
    rw [Measure.restrict_apply_univ, TimeAxis.measure_Icc hle_t,
      TimeAxis.toReal_add, TimeAxis.toReal_one, add_sub_cancel_left, ENNReal.ofReal_one]
  have h2 : eLpNorm g (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))) ≤ ENNReal.ofReal C := by
    refine h1.trans (le_of_eq ?_)
    rw [eLpNorm_const' C hp0 hptop, hmeas_one, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq (ENNReal.toReal_ofReal hC)

omit [Fact (1 ≤ p)] in
lemma seminormUnit_nonneg (f : LocLp E p T) (t : T) :
    0 ≤ seminormUnit f t :=
  ENNReal.toReal_nonneg

omit [Fact (1 ≤ p)] in
@[simp]
lemma seminormUnit_zero (t : T) :
    seminormUnit (0 : LocLp E p T) t = 0 := by
  simp [seminormUnit, eLpNorm_congr_ae (ae_restrict_of_ae AEEqFun.coeFn_zero)]

omit [Fact (1 ≤ p)] in
lemma seminormUnit_neg (f : LocLp E p T) (t : T) :
    seminormUnit (-f) t = seminormUnit f t := by
  simp [seminormUnit, eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_neg f.val))]

lemma seminormUnit_le_seminorm (f : LocLp E p T) (t : T) :
    seminormUnit f t ≤ seminorm (|TimeAxis.toReal t| + 1) (by positivity) f := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  have hℓ : 0 < |TimeAxis.toReal t| + 1 := by positivity
  have hsub : Icc t (t + TimeAxis.one T) ⊆ TimeAxis.box T (|TimeAxis.toReal t| + 1) := by
    intro s ⟨hs1, hs2⟩
    rw [TimeAxis.mem_box, abs_le]
    have h1 := TimeAxis.toReal_le_toReal.mpr hs1
    have h2 := TimeAxis.toReal_le_toReal.mpr hs2
    rw [TimeAxis.toReal_add, TimeAxis.toReal_one] at h2
    have hlow : -(|TimeAxis.toReal t| + 1) ≤ TimeAxis.toReal s := by
      have := neg_abs_le (TimeAxis.toReal t)
      linarith
    have hhigh : TimeAxis.toReal s ≤ |TimeAxis.toReal t| + 1 := by
      have := le_abs_self (TimeAxis.toReal t)
      linarith
    exact ⟨hlow, hhigh⟩
  have hfℓ : eLpNorm f.val (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (TimeAxis.box T (|TimeAxis.toReal t| + 1))) < ∞ :=
    f.property _ hℓ
  dsimp only [seminormUnit]
  rw [seminorm_eq_eLpNorm_toReal]
  exact ENNReal.toReal_mono hfℓ.ne (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))

lemma seminormUnit_eLpNorm_ne_top (f : LocLp E p T) (t : T) :
    eLpNorm (f.val : T → E) (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))) ≠ ∞ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  have hℓ : 0 < |TimeAxis.toReal t| + 1 := by positivity
  have hsub : Icc t (t + TimeAxis.one T) ⊆ TimeAxis.box T (|TimeAxis.toReal t| + 1) := by
    intro s ⟨hs1, hs2⟩
    rw [TimeAxis.mem_box, abs_le]
    have h1 := TimeAxis.toReal_le_toReal.mpr hs1
    have h2 := TimeAxis.toReal_le_toReal.mpr hs2
    rw [TimeAxis.toReal_add, TimeAxis.toReal_one] at h2
    have := neg_abs_le (TimeAxis.toReal t)
    have := le_abs_self (TimeAxis.toReal t)
    constructor <;> linarith
  exact (lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
    (f.property _ hℓ)).ne

lemma seminormUnit_add_le (f g : LocLp E p T) (t : T) :
    seminormUnit (f + g) t ≤ seminormUnit f t + seminormUnit g t := by
  have hcoe : ((f + g).val : T → E) =ᵐ[TimeAxis.measure T] (f.val : T → E) + (g.val : T → E) :=
    AEEqFun.coeFn_add f.val g.val
  dsimp only [seminormUnit]
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hcoe)]
  have htri : eLpNorm ((f.val : T → E) + (g.val : T → E)) (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))) ≤
      eLpNorm (f.val : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))) +
      eLpNorm (g.val : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))) :=
    eLpNorm_add_le one_le_ofReal_p
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨seminormUnit_eLpNorm_ne_top f t, seminormUnit_eLpNorm_ne_top g t⟩)
    htri).trans_eq
    (ENNReal.toReal_add (seminormUnit_eLpNorm_ne_top f t) (seminormUnit_eLpNorm_ne_top g t))

lemma seminormUnit_sub_le (f g : LocLp E p T) (t : T) :
    seminormUnit (f - g) t ≤ seminormUnit f t + seminormUnit g t := by
  rw [sub_eq_add_neg]
  exact (seminormUnit_add_le f (-g) t).trans_eq (by rw [seminormUnit_neg])

omit [Fact (1 ≤ p)] in
/-- Translation shifts the basepoint of the Stepanov unit-interval seminorm:
$\|f^h\|_{L^p([t, t+1])} = \|f\|_{L^p([t+h, t+h+1])}$. -/
theorem seminormUnit_translate (f : LocLp E p T) (h t : T) :
    seminormUnit (translate h f) t = seminormUnit f (t + h) := by
  have hmeas_add : Measurable (fun s : T ↦ s + h) :=
    (continuous_id.add continuous_const).measurable
  have hle : t ≤ t + TimeAxis.one T := le_add_of_nonneg_right TimeAxis.zero_le_one'
  dsimp only [seminormUnit]
  congr 1
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (coeFn_translate h f))]
  have hmap : eLpNorm (fun s : T ↦ (f.val : T → E) (s + h)) (ENNReal.ofReal p)
      ((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))) =
      eLpNorm (f.val : T → E) (ENNReal.ofReal p)
        (((TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))).map (· + h)) := by
    symm
    exact eLpNorm_map_measure
      (aestronglyMeasurable_map_restrict_add f (Icc t (t + TimeAxis.one T)) h)
      hmeas_add.aemeasurable
  rw [hmap, TimeAxis.map_restrict_Icc_add hle h, add_right_comm t (TimeAxis.one T) h]

private lemma exists_fin_Icc_cover_box (ℓ : ℝ) :
    ∃ (n : ℕ) (pts : Fin n → T),
      TimeAxis.box T ℓ ⊆ ⋃ i : Fin n, Icc (pts i) (pts i + TimeAxis.one T) := by
  classical
  set N : ℕ := ⌈ℓ⌉₊ + 1
  have hℓN : ℓ ≤ (N : ℝ) := (Nat.le_ceil ℓ).trans (by exact_mod_cast Nat.le_succ _)
  rcases TimeAxis.twoSided_or_nonneg (T := T) with h2 | hpos
  · refine ⟨2 * N + 1, fun i ↦ Classical.choose (h2 ((i.val : ℝ) - (N : ℝ))), fun t ht ↦ ?_⟩
    rw [TimeAxis.mem_box, abs_le] at ht
    set k : ℤ := ⌊TimeAxis.toReal t⌋
    have hk_le : (k : ℝ) ≤ TimeAxis.toReal t := Int.floor_le _
    have hlt_k1 : TimeAxis.toReal t < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hk_low : -(N : ℤ) ≤ k := by
      have : (-(N : ℤ) : ℝ) < (k : ℝ) + 1 := by
        push_cast
        linarith
      exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
    have hk_high : k ≤ (N : ℤ) := by
      have : (k : ℝ) ≤ (N : ℝ) := hk_le.trans (ht.2.trans hℓN)
      exact_mod_cast this
    set m : ℕ := (k + (N : ℤ)).toNat
    have hm_cast : (m : ℤ) = k + (N : ℤ) := Int.toNat_of_nonneg (by omega)
    have hm_lt : m < 2 * N + 1 := by omega
    refine mem_iUnion.mpr ⟨⟨m, hm_lt⟩, ?_⟩
    have hm_real : ((m : ℝ) - (N : ℝ)) = (k : ℝ) := by
      have : (m : ℝ) = (k : ℝ) + (N : ℝ) := by exact_mod_cast hm_cast
      linarith
    have htk : TimeAxis.toReal
        (Classical.choose (h2 (((⟨m, hm_lt⟩ : Fin (2 * N + 1)).val : ℝ) - (N : ℝ)))) = (k : ℝ) := by
      rw [Classical.choose_spec (h2 _)]
      exact hm_real
    refine ⟨TimeAxis.toReal_le_toReal.mp (by rw [htk]; exact hk_le),
      TimeAxis.toReal_le_toReal.mp ?_⟩
    rw [TimeAxis.toReal_add, htk, TimeAxis.toReal_one]
    exact hlt_k1.le
  · refine ⟨N + 1,
      fun i ↦ Classical.choose (TimeAxis.surj_nonneg (T := T) (i.val : ℝ) (Nat.cast_nonneg i.val)),
      fun t ht ↦ ?_⟩
    rw [TimeAxis.mem_box, abs_le] at ht
    set k : ℕ := ⌊TimeAxis.toReal t⌋₊
    have hk_le : (k : ℝ) ≤ TimeAxis.toReal t := Nat.floor_le (hpos t)
    have hlt_k1 : TimeAxis.toReal t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt : k < N + 1 := by
      have : (k : ℝ) < (N : ℝ) + 1 := by linarith
      exact_mod_cast this
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
    have htk : TimeAxis.toReal
        (Classical.choose (TimeAxis.surj_nonneg (T := T) (((⟨k, hk_lt⟩ : Fin (N + 1)).val : ℝ))
          (Nat.cast_nonneg _))) = (k : ℝ) :=
      Classical.choose_spec (TimeAxis.surj_nonneg (T := T) (k : ℝ) (Nat.cast_nonneg k))
    refine ⟨TimeAxis.toReal_le_toReal.mp (by rw [htk]; exact hk_le),
      TimeAxis.toReal_le_toReal.mp ?_⟩
    rw [TimeAxis.toReal_add, htk, TimeAxis.toReal_one]
    exact hlt_k1.le

private lemma eLpNorm_add_measure_le_of_one_le (μ₁ μ₂ : Measure T) (g : T → E) :
    eLpNorm g (ENNReal.ofReal p) (μ₁ + μ₂) ≤
      eLpNorm g (ENNReal.ofReal p) μ₁ + eLpNorm g (ENNReal.ofReal p) μ₂ := by
  have hp_pos : 0 < p := p_pos (p := p)
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases hadd : AEStronglyMeasurable g (μ₁ + μ₂)
  · have hg₁ : AEStronglyMeasurable g μ₁ := hadd.mono_measure (Measure.le_add_right le_rfl)
    have hg₂ : AEStronglyMeasurable g μ₂ := hadd.mono_measure (Measure.le_add_left le_rfl)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hadd,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg₁,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg₂,
      ENNReal.toReal_ofReal hp_pos.le, lintegral_add_measure]
    exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp_pos).mpr Fact.out)
  · by_cases hg₁ : AEStronglyMeasurable g μ₁
    · have : ¬ AEStronglyMeasurable g μ₂ := fun hg₂ ↦ hadd (hg₁.add_measure hg₂)
      simp [eLpNorm_of_not_aestronglyMeasurable, hadd, this]
    · simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hg₁]

private lemma eLpNorm_restrict_iUnion_fin_le :
    ∀ (n : ℕ) (B : Fin n → Set T) (g : T → E),
    eLpNorm g (ENNReal.ofReal p) ((TimeAxis.measure T).restrict (⋃ i : Fin n, B i)) ≤
      ∑ i : Fin n, eLpNorm g (ENNReal.ofReal p) ((TimeAxis.measure T).restrict (B i))
  | 0, _, _ => by simp
  | n + 1, B, g => by
    have hunion : (⋃ i : Fin (n + 1), B i) = B 0 ∪ ⋃ i : Fin n, B i.succ := by
      ext x
      simp [Fin.exists_fin_succ]
    rw [hunion, Fin.sum_univ_succ]
    refine (eLpNorm_mono_measure g (Measure.restrict_union_le _ _)).trans ?_
    exact (eLpNorm_add_measure_le_of_one_le _ _ g).trans
      (add_le_add le_rfl (eLpNorm_restrict_iUnion_fin_le n (fun i ↦ B i.succ) g))

private lemma tendsto_sum_fin_zero {ι : Type*} {l : Filter ι} :
    ∀ (n : ℕ) (f : Fin n → ι → ℝ),
      (∀ k : Fin n, Tendsto (f k) l (𝓝 0)) →
      Tendsto (fun i ↦ ∑ k : Fin n, f k i) l (𝓝 0)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact tendsto_const_nhds
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    simpa using (hf 0).add (tendsto_sum_fin_zero n (fun k ↦ f k.succ) (fun k ↦ hf k.succ))

/-- Equivalence between local $L^p(\mathbb{T}_\ell)$ convergence to $0$ (for all $\ell > 0$) and
unit-interval $L^p([t, t+1])$ convergence to $0$ (for all $t \in T$), corresponding to
Cheban's Lemma 2.31 (`lS1`). -/
theorem tendsto_seminorm_iff_forall_tendsto_seminormUnit {ι : Type*} {l : Filter ι}
    {u : ι → LocLp E p T} :
    (∀ (ℓ : ℝ) (hℓ : 0 < ℓ), Tendsto (fun i ↦ seminorm ℓ hℓ (u i)) l (𝓝 0)) ↔
      ∀ t : T, Tendsto (fun i ↦ seminormUnit (u i) t) l (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_p⟩
  refine ⟨fun hloc t ↦ ?_, fun hunit ℓ hℓ ↦ ?_⟩
  · exact squeeze_zero (fun i ↦ seminormUnit_nonneg (u i) t)
      (fun i ↦ seminormUnit_le_seminorm (u i) t)
      (hloc (|TimeAxis.toReal t| + 1) (by positivity))
  · obtain ⟨n, pts, hcov⟩ := exists_fin_Icc_cover_box (T := T) ℓ
    have hsum_lim : Tendsto (fun i ↦ ∑ k : Fin n, seminormUnit (u i) (pts k)) l (𝓝 0) :=
      tendsto_sum_fin_zero n (fun k i ↦ seminormUnit (u i) (pts k)) (fun k ↦ hunit (pts k))
    refine squeeze_zero (fun i ↦ seminorm_nonneg ℓ hℓ (u i)) (fun i ↦ ?_) hsum_lim
    dsimp only [seminormUnit]
    rw [seminorm_eq_eLpNorm_toReal]
    have hle_enn : eLpNorm ((u i).val : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) ≤
        ∑ k : Fin n, eLpNorm ((u i).val : T → E) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (Icc (pts k) (pts k + TimeAxis.one T))) :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hcov le_rfl)).trans
        (eLpNorm_restrict_iUnion_fin_le n _ _)
    have hfin : ∀ k ∈ (Finset.univ : Finset (Fin n)), eLpNorm ((u i).val : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (Icc (pts k) (pts k + TimeAxis.one T))) ≠ ∞ :=
      fun k _ ↦ seminormUnit_eLpNorm_ne_top (u i) (pts k)
    exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hle_enn).trans_eq
      (ENNReal.toReal_sum hfin)

/-- A function $f \in L^p_{\mathrm{loc}}(T, E)$ is *Stepanov $S^p$-bounded* if
$\sup_{t \in T} \left(\int_t^{t+1} \|f(s)\|^p\,ds\right)^{1/p} < \infty$. -/
def IsStepanovBounded (f : LocLp E p T) : Prop :=
  BddAbove (range (seminormUnit f))

noncomputable instance instSMulReal [NormedSpace ℝ E] : SMul ℝ (LocLp E p T) where
  smul c f := ⟨c • f.val, by
    change c • f.val ∈ (LocLp E p T).carrier
    rw [mem_ofPred_eq]
    intro ℓ hℓ
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_smul c f.val))]
    have hsmul : ((c • (f.val : T → E))) = fun t ↦ c • (f.val : T → E) t := rfl
    rw [eLpNorm_const_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (f.property ℓ hℓ)⟩

omit [Fact (1 ≤ p)] in
lemma coeFn_smul [NormedSpace ℝ E] (c : ℝ) (f : LocLp E p T) :
    ((c • f).val : T → E) =ᵐ[TimeAxis.measure T] fun t ↦ c • (f.val : T → E) t :=
  AEEqFun.coeFn_smul c f.val

end StepanovSeminorm

end LocLp

/-! ### Stepanov bounded space `StepanovBounded E p T` -/

section StepanovBounded

variable (E : Type*) [NormedAddCommGroup E] (p : ℝ) [Fact (1 ≤ p)] (T : Type*) [TimeAxis T]

/-- The additive subgroup $S^p_b(T, E) \subseteq L^p_{\mathrm{loc}}(T, E)$ of Stepanov
$S^p$-bounded functions. -/
def StepanovBounded : AddSubgroup (LocLp E p T) where
  carrier := {f | LocLp.IsStepanovBounded f}
  zero_mem' := ⟨0, by rintro _ ⟨t, rfl⟩; simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨Cf, hCf⟩ := hf
    obtain ⟨Cg, hCg⟩ := hg
    refine ⟨Cf + Cg, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (LocLp.seminormUnit_add_le f g t).trans
      (add_le_add (hCf (mem_range_self t)) (hCg (mem_range_self t)))
  neg_mem' {f} hf := by
    obtain ⟨Cf, hCf⟩ := hf
    refine ⟨Cf, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [LocLp.seminormUnit_neg]
    exact hCf (mem_range_self t)

end StepanovBounded

namespace StepanovBounded

section StepanovBoundedOps

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

/-- The Stepanov $S^p$ norm $\|f\|_{S^p} = \sup_{t \in T} \|f\|_{L^p([t, t+1])}$. -/
noncomputable def stepanovNorm (f : StepanovBounded E p T) : ℝ :=
  sSup (range (LocLp.seminormUnit f.val))

lemma seminormUnit_le_stepanovNorm (f : StepanovBounded E p T) (t : T) :
    LocLp.seminormUnit f.val t ≤ stepanovNorm f :=
  le_csSup f.property (mem_range_self t)

lemma stepanovNorm_nonneg (f : StepanovBounded E p T) :
    0 ≤ stepanovNorm f :=
  (LocLp.seminormUnit_nonneg f.val 0).trans (seminormUnit_le_stepanovNorm f 0)

lemma stepanovNorm_eq_zero_iff (f : StepanovBounded E p T) :
    stepanovNorm f = 0 ↔ f = 0 := by
  have hT : Nonempty T := ⟨0⟩
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hunit0 : ∀ t : T, LocLp.seminormUnit f.val t = 0 := fun t ↦
      le_antisymm ((seminormUnit_le_stepanovNorm f t).trans_eq h0)
        (LocLp.seminormUnit_nonneg f.val t)
    have hsem0 : ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), LocLp.seminorm ℓ hℓ f.val = 0 := by
      intro ℓ hℓ
      obtain ⟨n, pts, hcov⟩ := LocLp.exists_fin_Icc_cover_box (T := T) ℓ
      have hle : LocLp.seminorm ℓ hℓ f.val ≤ ∑ k : Fin n, LocLp.seminormUnit f.val (pts k) := by
        have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨LocLp.one_le_ofReal_p⟩
        dsimp only [LocLp.seminormUnit]
        rw [LocLp.seminorm_eq_eLpNorm_toReal]
        have hle_enn := (eLpNorm_mono_measure (f.val.val : T → E)
          (Measure.restrict_mono hcov le_rfl)).trans
          (LocLp.eLpNorm_restrict_iUnion_fin_le (p := p) n _ _)
        have hfin : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            eLpNorm (f.val.val : T → E) (ENNReal.ofReal p)
              ((TimeAxis.measure T).restrict (Icc (pts k) (pts k + TimeAxis.one T))) ≠ ∞ :=
          fun k _ ↦ LocLp.seminormUnit_eLpNorm_ne_top f.val (pts k)
        exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hle_enn).trans_eq
          (ENNReal.toReal_sum hfin)
      refine le_antisymm ?_ (LocLp.seminorm_nonneg ℓ hℓ f.val)
      simpa [hunit0] using hle
    ext1
    exact LocLp.eq_of_frechetDist_eq_zero (le_antisymm
      (ciSup_le fun n ↦ by simp [hsem0 (n + 1 : ℝ) (by positivity)])
      (LocLp.frechetDist_nonneg f.val 0))
  · subst h0
    have hfn : LocLp.seminormUnit (0 : LocLp E p T) = fun _ : T ↦ 0 :=
      funext LocLp.seminormUnit_zero
    rw [stepanovNorm, ZeroMemClass.coe_zero, hfn, @range_const _ _ hT, csSup_singleton]

lemma stepanovNorm_add_le (f g : StepanovBounded E p T) :
    stepanovNorm (f + g) ≤ stepanovNorm f + stepanovNorm g := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact (LocLp.seminormUnit_add_le f.val g.val t).trans
    (add_le_add (seminormUnit_le_stepanovNorm f t) (seminormUnit_le_stepanovNorm g t))

lemma stepanovNorm_neg (f : StepanovBounded E p T) :
    stepanovNorm (-f) = stepanovNorm f := by
  have hfn : LocLp.seminormUnit (-f.val) = LocLp.seminormUnit f.val :=
    funext (LocLp.seminormUnit_neg f.val)
  simp only [stepanovNorm, AddSubgroup.coe_neg, hfn]

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (StepanovBounded E p T) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := stepanovNorm
      map_zero' := (stepanovNorm_eq_zero_iff 0).mpr rfl
      add_le' := stepanovNorm_add_le
      neg' := stepanovNorm_neg
      eq_zero_of_map_eq_zero' := fun _ h ↦ (stepanovNorm_eq_zero_iff _).mp h }

end StepanovBoundedOps

end StepanovBounded

end MeasureTheory

/-! ### Continuous embedding of `C(T, E)` into `LocLp E p T` -/

namespace ContinuousMap

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

section LocLpEmbedding

variable {E : Type*} [NormedAddCommGroup E] {T : Type*} [TimeAxis T]

lemma aestronglyMeasurable_continuousMap (φ : C(T, E)) :
    AEStronglyMeasurable (φ : T → E) (TimeAxis.measure T) := by
  have : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  exact φ.continuous.aestronglyMeasurable

/-- Canonical embedding of a continuous function $\varphi \in C(T, E)$ into
`MeasureTheory.LocLp E p T`. -/
noncomputable def toLocLp (p : ℝ) [Fact (1 ≤ p)] (φ : C(T, E)) : LocLp E p T :=
  ⟨AEEqFun.mk φ (aestronglyMeasurable_continuousMap φ), by
    change AEEqFun.mk φ (aestronglyMeasurable_continuousMap φ) ∈ (LocLp E p T).carrier
    rw [mem_ofPred_eq]
    intro ℓ hℓ
    have hp_pos : 0 < p := LocLp.p_pos (p := p)
    rw [eLpNorm_congr_ae
      (ae_restrict_of_ae (AEEqFun.coeFn_mk φ (aestronglyMeasurable_continuousMap φ)))]
    have hcomp : IsCompact (TimeAxis.box T ℓ) := TimeAxis.isCompact_box ℓ
    have hnonempty : (TimeAxis.box T ℓ).Nonempty := ⟨0, by simp [TimeAxis.toReal_zero, hℓ.le]⟩
    obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMaxOn hnonempty φ.continuous.norm.continuousOn
    have hle : eLpNorm (φ : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) ≤
        ENNReal.ofReal ‖φ t₀‖ *
          (((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) univ) ^ (1 / p) := by
      have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
      have h1 := eLpNorm_mono_ae
        (f := (φ : T → E)) (g := fun _ : T ↦ ‖φ t₀‖)
        (μ := (TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) (p := ENNReal.ofReal p)
        (aestronglyMeasurable_continuousMap φ).restrict
        ((ae_restrict_iff' (TimeAxis.measurableSet_box ℓ)).mpr
          (Eventually.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact ht₀ ht))
      refine h1.trans (le_of_eq ?_)
      rw [eLpNorm_const' ‖φ t₀‖ hp0 hptop, ENNReal.toReal_ofReal hp_pos.le,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (TimeAxis.measure_box_lt_top ℓ).ne⟩

lemma coeFn_toLocLp (p : ℝ) [Fact (1 ≤ p)] (φ : C(T, E)) :
    ((toLocLp p φ).val : T → E) =ᵐ[TimeAxis.measure T] φ :=
  AEEqFun.coeFn_mk φ (aestronglyMeasurable_continuousMap φ)

lemma toLocLp_injective (p : ℝ) [Fact (1 ≤ p)] :
    Function.Injective (toLocLp (E := E) (T := T) p) := by
  intro φ ψ h
  have hae : (φ : T → E) =ᵐ[TimeAxis.measure T] (ψ : T → E) :=
    (coeFn_toLocLp p φ).symm.trans ((congrArg Subtype.val h) ▸ coeFn_toLocLp p ψ)
  ext t
  by_contra hne
  have hpos : 0 < dist (φ t) (ψ t) := dist_pos.mpr hne
  have hopen : IsOpen {s : T | dist (φ s) (ψ s) > 0} :=
    isOpen_lt continuous_const (φ.continuous.dist ψ.continuous)
  have ht_mem : t ∈ {s : T | dist (φ s) (ψ s) > 0} := hpos
  have hcompl : {s : T | dist (φ s) (ψ s) > 0}ᶜ ∈ ae (TimeAxis.measure T) := by
    filter_upwards [hae] with s hs
    simp [hs]
  have hmeas_zero : TimeAxis.measure T {s : T | dist (φ s) (ψ s) > 0} = 0 :=
    le_antisymm ((measure_mono (subset_compl_iff_disjoint_right.mpr
      disjoint_compl_right)).trans_eq hcompl) bot_le
  obtain ⟨U, hU_open, hU_eq⟩ :=
    TimeAxis.isClosedEmbedding_toReal.isInducing.isOpen_iff.mp hopen
  have htU : TimeAxis.toReal t ∈ U := by
    change t ∈ TimeAxis.toReal ⁻¹' U
    rw [hU_eq]
    exact ht_mem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (TimeAxis.toReal t) htU
  have hex_b : ∃ b : T, TimeAxis.toReal b = TimeAxis.toReal t + δ / 2 := by
    rcases TimeAxis.twoSided_or_nonneg (T := T) with h2 | hpos_ax
    · exact h2 (TimeAxis.toReal t + δ / 2)
    · exact TimeAxis.surj_nonneg (T := T) (TimeAxis.toReal t + δ / 2)
        (by linarith [hpos_ax t])
  obtain ⟨b, hb⟩ := hex_b
  have htb : t ≤ b := TimeAxis.toReal_le_toReal.mp (by linarith)
  have hsub : Icc t b ⊆ {s : T | dist (φ s) (ψ s) > 0} := by
    intro s hs
    rw [← hU_eq, mem_preimage]
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hs1 : TimeAxis.toReal t ≤ TimeAxis.toReal s := TimeAxis.toReal_le_toReal.mpr hs.1
    have hs2 : TimeAxis.toReal s ≤ TimeAxis.toReal b := TimeAxis.toReal_le_toReal.mpr hs.2
    constructor <;> linarith
  have hpos_meas : (0 : ℝ≥0∞) < TimeAxis.measure T (Icc t b) := by
    rw [TimeAxis.measure_Icc htb, hb]
    have : (0 : ℝ) < TimeAxis.toReal t + δ / 2 - TimeAxis.toReal t := by linarith
    exact ENNReal.ofReal_pos.mpr this
  exact hpos_meas.ne' (le_antisymm ((measure_mono hsub).trans_eq hmeas_zero) bot_le)

lemma toLocLp_zero (p : ℝ) [Fact (1 ≤ p)] :
    toLocLp (E := E) (T := T) p 0 = 0 := by
  ext1
  exact AEEqFun.mk_eq_mk.mpr (Eventually.of_forall fun _ ↦ rfl)

lemma toLocLp_add (p : ℝ) [Fact (1 ≤ p)] (φ ψ : C(T, E)) :
    toLocLp p (φ + ψ) = toLocLp p φ + toLocLp p ψ := by
  ext1
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_toLocLp p (φ + ψ), AEEqFun.coeFn_add (toLocLp p φ).val (toLocLp p ψ).val,
    coeFn_toLocLp p φ, coeFn_toLocLp p ψ] with t h1 h2 h3 h4
  rw [h1]
  change (φ + ψ) t = ((toLocLp p φ).val + (toLocLp p ψ).val : T →ₘ[TimeAxis.measure T] E) t
  rw [h2, Pi.add_apply, h3, h4]
  rfl

lemma toLocLp_neg (p : ℝ) [Fact (1 ≤ p)] (φ : C(T, E)) :
    toLocLp p (-φ) = -toLocLp p φ := by
  ext1
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_toLocLp p (-φ), AEEqFun.coeFn_neg (toLocLp p φ).val,
    coeFn_toLocLp p φ] with t h1 h2 h3
  rw [h1]
  change (-φ) t = (-(toLocLp p φ).val : T →ₘ[TimeAxis.measure T] E) t
  rw [h2, Pi.neg_apply, h3]
  rfl

lemma toLocLp_sub (p : ℝ) [Fact (1 ≤ p)] (φ ψ : C(T, E)) :
    toLocLp p (φ - ψ) = toLocLp p φ - toLocLp p ψ := by
  rw [sub_eq_add_neg, toLocLp_add, toLocLp_neg, sub_eq_add_neg]

lemma toLocLp_smul [NormedSpace ℝ E] (p : ℝ) [Fact (1 ≤ p)] (c : ℝ) (φ : C(T, E)) :
    toLocLp p (c • φ) = c • toLocLp p φ := by
  ext1
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_toLocLp p (c • φ), LocLp.coeFn_smul c (toLocLp p φ),
    coeFn_toLocLp p φ] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

lemma translate_toLocLp (p : ℝ) [Fact (1 ≤ p)] (h : T) (φ : C(T, E)) :
    LocLp.translate h (toLocLp p φ) =
      toLocLp p (φ.comp ⟨(· + h), continuous_id.add continuous_const⟩) := by
  ext1
  refine AEEqFun.ext ?_
  have hqmp := TimeAxis.quasiMeasurePreserving_add_right (T := T) h
  have hcomp : ∀ᵐ t ∂(TimeAxis.measure T), ((toLocLp p φ).val : T → E) (t + h) = φ (t + h) :=
    hqmp.ae (coeFn_toLocLp p φ)
  filter_upwards [LocLp.coeFn_translate h (toLocLp p φ), hcomp,
    coeFn_toLocLp p (φ.comp ⟨(· + h), continuous_id.add continuous_const⟩)] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- `ContinuousMap.toLocLp p` is continuous from the compact-open topology on `C(T, E)` into
the Fréchet topology on `LocLp E p T`. -/
theorem continuous_toLocLp (p : ℝ) [Fact (1 ≤ p)] :
    Continuous (toLocLp (E := E) (T := T) p) := by
  rw [continuous_iff_continuousAt]
  intro φ
  rw [ContinuousAt, LocLp.tendsto_iff_forall_seminorm_tendsto]
  intro ℓ hℓ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp_pos : 0 < p := LocLp.p_pos (p := p)
  set C : ℝ := ((TimeAxis.measure T (TimeAxis.box T ℓ)).toReal) ^ (1 / p) + 1
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := ε / (2 * C)
  have hδ_pos : 0 < δ := by positivity
  let V : T → Set T := fun t ↦ (φ ⁻¹' Metric.ball (φ t) (δ / 2)) ∩ TimeAxis.box T ℓ
  let K : T → Set T := fun t ↦ closure (V t)
  have hK_comp : ∀ t : T, IsCompact (K t) := fun t ↦
    (TimeAxis.isCompact_box ℓ).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right (TimeAxis.isCompact_box ℓ).isClosed)
  have hK_maps : ∀ t : T, MapsTo φ (K t) (Metric.ball (φ t) δ) := by
    intro t x hx
    have hcl : MapsTo φ (K t) (Metric.closedBall (φ t) (δ / 2)) :=
      (mapsTo_iff_image_subset.mpr ((image_closure_subset_closure_image φ.continuous).trans
        (closure_minimal (image_subset_iff.mpr fun y hy ↦
          Metric.ball_subset_closedBall hy.1) Metric.isClosed_closedBall)))
    exact Metric.closedBall_subset_ball (by linarith) (hcl hx)
  have hcov : TimeAxis.box T ℓ ⊆ ⋃ t ∈ TimeAxis.box T ℓ, φ ⁻¹' Metric.ball (φ t) (δ / 2) := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, _, hs_fin, hs_cov⟩ :=
    (TimeAxis.isCompact_box ℓ).elim_finite_subcover_image
      (fun t _ ↦ Metric.isOpen_ball.preimage φ.continuous) hcov
  have hev : ∀ᶠ ψ : C(T, E) in 𝓝 φ, ∀ t ∈ s, MapsTo (ψ : T → E) (K t) (Metric.ball (φ t) δ) := by
    rw [hs_fin.eventually_all]
    intro t _
    exact ContinuousMap.eventually_mapsTo (hK_comp t) Metric.isOpen_ball (hK_maps t)
  filter_upwards [hev] with ψ hψ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (LocLp.seminorm_nonneg ℓ hℓ _)]
  have hpt : ∀ x ∈ TimeAxis.box T ℓ, ‖(ψ : T → E) x - (φ : T → E) x‖ ≤ 2 * δ := by
    intro x hx
    obtain ⟨t, hts, hxt⟩ := mem_iUnion₂.mp (hs_cov hx)
    have hxK : x ∈ K t := subset_closure ⟨hxt, hx⟩
    have h1 : dist (ψ x) (φ t) < δ := hψ t hts hxK
    have h2 : dist (φ x) (φ t) < δ / 2 := hxt
    rw [← dist_eq_norm]
    exact (dist_triangle_right (ψ x) (φ x) (φ t)).trans (by linarith)
  have hae : ∀ᵐ x ∂((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)),
      ‖((toLocLp p ψ - toLocLp p φ).val : T → E) x‖ ≤ 2 * δ := by
    rw [ae_restrict_iff' (TimeAxis.measurableSet_box ℓ)]
    filter_upwards [coeFn_toLocLp p ψ, coeFn_toLocLp p φ,
      AEEqFun.coeFn_sub (toLocLp p ψ).val (toLocLp p φ).val] with x h1 h2 h3
    intro hx
    change ‖((toLocLp p ψ).val - (toLocLp p φ).val : T →ₘ[TimeAxis.measure T] E) x‖ ≤ 2 * δ
    rw [h3, Pi.sub_apply, h1, h2]
    exact hpt x hx
  have hsem_le : LocLp.seminorm ℓ hℓ (toLocLp p ψ - toLocLp p φ) ≤
      2 * δ * ((TimeAxis.measure T (TimeAxis.box T ℓ)).toReal) ^ (1 / p) := by
    rw [LocLp.seminorm_eq_eLpNorm_toReal]
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have h1 := eLpNorm_mono_ae
      (f := ((toLocLp p ψ - toLocLp p φ).val : T → E))
      (g := fun _ : T ↦ 2 * δ)
      (μ := (TimeAxis.measure T).restrict (TimeAxis.box T ℓ))
      (p := ENNReal.ofReal p)
      (toLocLp p ψ - toLocLp p φ).val.aestronglyMeasurable.restrict
      (hae.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hx)
    have h1' : eLpNorm ((toLocLp p ψ - toLocLp p φ).val : T → E) (ENNReal.ofReal p)
        ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) ≤
        ENNReal.ofReal (2 * δ) *
          (((TimeAxis.measure T).restrict (TimeAxis.box T ℓ)) univ) ^ (1 / p) := by
      refine h1.trans (le_of_eq ?_)
      rw [eLpNorm_const' (2 * δ) hp0 hptop, ENNReal.toReal_ofReal hp_pos.le,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [Measure.restrict_apply_univ] at h1'
    have hfin : ENNReal.ofReal (2 * δ) *
        (TimeAxis.measure T (TimeAxis.box T ℓ)) ^ (1 / p) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (TimeAxis.measure_box_lt_top ℓ).ne).ne
    have h2 := ENNReal.toReal_mono hfin h1'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.toReal_rpow] at h2
  refine hsem_le.trans_lt ?_
  have hpow_lt : ((TimeAxis.measure T (TimeAxis.box T ℓ)).toReal) ^ (1 / p) < C := by
    simp [C]
  calc 2 * δ * ((TimeAxis.measure T (TimeAxis.box T ℓ)).toReal) ^ (1 / p)
      < 2 * δ * C := mul_lt_mul_of_pos_left hpow_lt (by positivity)
    _ = ε := by
        dsimp [δ]
        field_simp [hC_pos.ne']

end LocLpEmbedding

end ContinuousMap



