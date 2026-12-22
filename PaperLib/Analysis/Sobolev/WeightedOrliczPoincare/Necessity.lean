module

public import PaperLib.Analysis.Sobolev.WeightedOrliczPoincare.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.MeasureTheory.Covering.ApproximateContinuity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Necessity Theory for One-Dimensional Weighted Orlicz–Poincaré Inequalities

This module formalizes the necessity direction of the one-dimensional weighted Orlicz–Poincaré
inequality on bounded closed intervals `[a, b] ⊂ ℝ` equipped with Borel measures `μ`, `ν` and a
measurable weight `w : ℝ → ℝ≥0∞`:

1. **$p = 1$ essential-supremum necessity** (`MeasureTheory.poincareConstOneEss_le_of_poincare`):
   approximating a step at Lebesgue-approximately continuous points `x ∈ (a, b)` of `w` (via
   `Besicovitch.ae_isApproxContinuousAt`) by globally Lipschitz test functions yields
   `poincareConstOneEss Φ μ ν w a b ≤ C` without any local integrability assumption on `w`.
2. **Continuous-weight and atomless bridge**
   (`MeasureTheory.poincareConstOne_eq_poincareConstOneEss_of_continuousOn` and
   `MeasureTheory.poincareConstOne_le_of_poincare_of_continuousOn`): when `ν` has no atoms on
   `[a, b]` and `w` is continuous and nonvanishing on `(a, b)`, one-sided lower semicontinuity
   of the kernel Luxemburg norm equates `poincareConstOne` and `poincareConstOneEss`. When `μ`
   is also atomless on `[a, b]` and `Φ` is finite-valued, the kernel Luxemburg norm itself is
   continuous on `(a, b)` (`MeasureTheory.continuousOn_eLuxemburgNorm_oneDimPoincareKernel`).
3. **Two-sided $p > 1$ necessity** (`MeasureTheory.poincareTildeLeftConst_le_of_poincare`,
   `MeasureTheory.poincareTildeRightConst_le_of_poincare`,
   `MeasureTheory.poincareTildeConst_le_of_poincare`, and
   `MeasureTheory.poincareTildeConst_lt_top_of_one_lt`): truncated test functions on `(a, x)`
   together with Tonelli's theorem and reflection symmetry establish
   `poincareTildeConst Φ μ ν w p a b ≤ 2 * C` for `1 < p`.

## Main declarations

* `MeasureTheory.poincareConstOneEss_le_of_poincare`
* `MeasureTheory.iSup_Ioo_le_essSup_of_lowerSemicontinuousOn`,
  `MeasureTheory.iSup_Ioo_le_essSup_of_continuousOn`,
  `MeasureTheory.continuousOn_eLuxemburgNorm_oneDimPoincareKernel`,
  `MeasureTheory.poincareConstOne_eq_poincareConstOneEss_of_continuousOn`,
  `MeasureTheory.poincareConstOne_le_of_poincare_of_continuousOn`
* `MeasureTheory.poincareTildeLeftConst_le_of_poincare`,
  `MeasureTheory.poincareTildeRightConst_le_of_poincare`,
  `MeasureTheory.poincareTildeConst_le_of_poincare`,
  `MeasureTheory.poincareTildeConst_lt_top_of_one_lt`

## References

* Lucas Yong, *Weighted Orlicz-Poincaré inequalities in product spaces*, arXiv:2409.19102 (2025)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Helpers

private lemma ae_measure_singleton_zero_of_ne_top (m : Measure ℝ) {a b : ℝ}
    (hm : m (Icc a b) ≠ ⊤) :
    ∀ᵐ x ∂(volume.restrict (Ioo a b)), m {x} = 0 := by
  let As : Icc a b → Set ℝ := fun x ↦ {(x : ℝ)}
  have hcount : Set.Countable {x : Icc a b | 0 < m (As x)} := by
    refine Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top m
      (fun _ ↦ measurableSet_singleton _) (fun _ _ hxy ↦
        disjoint_singleton.2 (Subtype.coe_ne_coe.mpr hxy)) ?_
    have hunion : (⋃ x : Icc a b, As x) = Icc a b := by
      ext z
      simp only [mem_iUnion, mem_singleton_iff, As]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
    rw [hunion]; exact hm
  let bad : Set ℝ := Subtype.val '' {x : Icc a b | 0 < m (As x)}
  have hbad_res : (volume.restrict (Ioo a b)) bad = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans
      ((hcount.image _).measure_zero volume).le) zero_le
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    measure_eq_zero_iff_ae_notMem.1 hbad_res] with x hx hxbad
  by_contra hne
  exact hxbad ⟨⟨x, Ioo_subset_Icc_self hx⟩, pos_iff_ne_zero.2 hne, rfl⟩

private lemma oneDimPoincareKernel_ae_eq_of_singleton_zero {ν : Measure ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤) (hνx : ν {x} = 0) :
    ∀ y ∈ Icc a b, y ≠ x →
      (Ioi x).indicator (fun _ ↦ (1 : ℝ)) y - (ν.real (Icc a b))⁻¹ * ν.real (Icc x b) =
        (ν.real (Icc a b))⁻¹ * oneDimPoincareKernel ν a b x y := by
  have hco_cc : ν (Ico a x) = ν (Icc a x) := by
    rw [← Ico_union_right hx.1.le, measure_union (Set.disjoint_left.2 fun z (h1 : z ∈ Ico a x)
      (h2 : z ∈ ({x} : Set ℝ)) ↦ h1.2.ne (mem_singleton_iff.1 h2))
      (measurableSet_singleton x), hνx, add_zero]
  have hsum : ν (Icc a b) = ν (Icc a x) + ν (Icc x b) := by
    rw [← Ico_union_Icc_eq_Icc hx.1.le hx.2.le,
      measure_union (Set.disjoint_left.2 fun z (h1 : z ∈ Ico a x) (h2 : z ∈ Icc x b) ↦
        h1.2.not_ge h2.1) measurableSet_Icc, hco_cc]
  have hsum_real : ν.real (Icc a b) = ν.real (Icc a x) + ν.real (Icc x b) := by
    simp only [measureReal_def, hsum, ENNReal.toReal_add
      (ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_right hx.2.le)))
      (ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_left hx.1.le)))]
  have hν_pos_real : ν.real (Icc a b) ≠ 0 := (ENNReal.toReal_pos hν0.ne' hν).ne'
  intro y hy hyx
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · rw [indicator_of_notMem (fun h ↦ hlt.not_gt (mem_Ioi.1 h)), zero_sub,
      oneDimPoincareKernel_of_lt hy.1 hlt]
    ring
  · rw [indicator_of_mem (mem_Ioi.2 hgt), oneDimPoincareKernel_of_gt hgt hy.2]
    field_simp [hν_pos_real]
    linarith [hsum_real]

private lemma integrable_indicator_bound {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hS_fin : volume S ≠ ⊤) (hg_meas : Measurable g) (M : ℝ)
    (hg_bd : ∀ t ∈ S, ‖g t‖ ≤ M) :
    Integrable (S.indicator g) volume := by
  refine ⟨(hg_meas.indicator hS).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ t, ‖S.indicator g t‖ₑ ≤ S.indicator (fun _ ↦ ENNReal.ofReal M) t := fun t ↦ by
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht, indicator_of_mem ht, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hg_bd t ht)
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, eNorm_zero]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_indicator hS, setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_fin.lt_top

private lemma integral_indicator_eq_volume_real {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ t, S.indicator (fun _ ↦ (1 : ℝ)) t = volume.real S := by
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

private lemma lipschitzWith_const_mul_intervalIntegral {g : ℝ → ℝ}
    (hg_int : Integrable g volume) {c : ℝ} (hc : 0 ≤ c) {M : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ t, ‖g t‖ ≤ M) (a : ℝ) :
    LipschitzWith (c * M).toNNReal (fun y ↦ c * ∫ t in a..y, g t) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc,
    intervalIntegral.integral_interval_sub_left hg_int.intervalIntegrable
      hg_int.intervalIntegrable]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := u) (f := g)
    (C := M) fun t _ ↦ hg_bd t
  rw [Real.norm_eq_abs, ← Real.dist_eq] at hle
  calc c * |(∫ t in v..u, g t)|
      ≤ c * (M * dist u v) := mul_le_mul_of_nonneg_left hle hc
    _ = ((c * M).toNNReal : ℝ) * dist u v := by
      rw [Real.coe_toNNReal _ (mul_nonneg hc hM), mul_assoc]

private lemma ae_ne_restrict {m : Measure ℝ} {s : Set ℝ} {x : ℝ} (hx : m {x} = 0) :
    ∀ᵐ z ∂(m.restrict s), z ≠ x := by
  rw [ae_iff]
  have h0 : (m.restrict s) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left hx
  simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using h0

end Helpers

section PoincareOneNecessity

private lemma eLuxemburgNorm_kernel_le_of_approxContinuousAt
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {μ ν : Measure ℝ} {w' : ℝ → ℝ≥0∞} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (_hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw'_meas : Measurable w') (happ : IsApproxContinuousAt (volume.restrict (Ioo a b)) w' x)
    (hw'_top : w' x ≠ ⊤) (hμx : μ {x} = 0) (hνx : ν {x} = 0) {C : ℝ≥0∞}
    (hpoinc : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) 1 ((volume.restrict (Ioo a b)).withDensity w'))
    {δ : ℝ≥0} (hδ : 0 < δ) :
    eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b)) ≤
      ν (Icc a b) * C * (w' x + (δ : ℝ≥0∞)) := by
  let volab : Measure ℝ := volume.restrict (Ioo a b)
  let V : Set ℝ≥0∞ := Iio (w' x + (δ : ℝ≥0∞))
  have hV_open : IsOpen V := isOpen_Iio
  have hwx_mem : w' x ∈ V := ENNReal.lt_add_right hw'_top (ENNReal.coe_ne_zero.2 hδ.ne')
  have hd_tend := (isApproxContinuousAt_iff_tendsto.1 happ) V (hV_open.mem_nhds hwx_mem)
  have hev_ratio : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volab ({z | w' z ∉ V} ∩ Metric.closedBall x r) /
        volab (Metric.closedBall x r) ≤ (1 / 2 : ℝ≥0∞) :=
    ENNReal.tendsto_nhds_zero.1 hd_tend (1 / 2) (by norm_num)
  rw [eventually_nhdsWithin_iff] at hev_ratio
  obtain ⟨r₁, hr₁, hr₁_lt⟩ := Metric.eventually_nhds_iff.1 hev_ratio
  have hmargin : 0 < min (x - a) (b - x) / 2 :=
    div_pos (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)) (by norm_num)
  set rmin : ℝ := min r₁ (min (x - a) (b - x) / 2)
  have hrmin : 0 < rmin := lt_min hr₁ hmargin
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hrmin
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + (N : ℝ) + 1)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr_lt : ∀ k, r k < rmin := fun k ↦ by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hB_sub : ∀ k, Metric.closedBall x (r k) ⊆ Ioo a b := fun k z hz ↦ by
    rw [Metric.mem_closedBall, dist_comm, Real.dist_eq, abs_le] at hz
    have hlt_m : r k < min (x - a) (b - x) / 2 := (hr_lt k).trans_le (min_le_right _ _)
    exact ⟨by linarith [min_le_left (x - a) (b - x), sub_pos.2 hx.1],
      by linarith [min_le_right (x - a) (b - x), sub_pos.2 hx.2]⟩
  let S : ℕ → Set ℝ := fun k ↦ {z | w' z ∈ V} ∩ Metric.closedBall x (r k)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (hw'_meas hV_open.measurableSet).inter measurableSet_closedBall
  have hS_sub : ∀ k, S k ⊆ Ioo a b := fun k ↦ inter_subset_right.trans (hB_sub k)
  have hS_fin : ∀ k, volume (S k) ≠ ⊤ := fun k ↦
    ((measure_mono inter_subset_right).trans_lt (by
      rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)).ne
  have hS_pos : ∀ k, 0 < volume (S k) := fun k ↦ by
    have hratio := hr₁_lt (by
      simpa [Real.dist_eq, abs_of_pos (hr_pos k)] using (hr_lt k).trans_le (min_le_left _ _))
      (mem_Ioi.2 (hr_pos k))
    have hbad_meas : MeasurableSet {z | w' z ∉ V} := (hw'_meas hV_open.measurableSet).compl
    have hB_eq : volab (Metric.closedBall x (r k)) = volume (Metric.closedBall x (r k)) := by
      rw [Measure.restrict_apply measurableSet_closedBall,
        inter_eq_self_of_subset_left (hB_sub k)]
    have hbad_eq : volab ({z | w' z ∉ V} ∩ Metric.closedBall x (r k)) =
        volume ({z | w' z ∉ V} ∩ Metric.closedBall x (r k)) := by
      rw [Measure.restrict_apply (hbad_meas.inter measurableSet_closedBall),
        inter_eq_self_of_subset_left (inter_subset_right.trans (hB_sub k))]
    have hB_pos : 0 < volume (Metric.closedBall x (r k)) := by
      rw [Real.volume_closedBall]; exact ENNReal.ofReal_pos.2 (mul_pos two_pos (hr_pos k))
    have hB_fin : volume (Metric.closedBall x (r k)) ≠ ⊤ := by
      rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
    have hbad_lt : volume ({z | w' z ∉ V} ∩ Metric.closedBall x (r k)) <
        volume (Metric.closedBall x (r k)) := by
      have h1 := hratio.trans_lt (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
      rwa [hbad_eq, hB_eq, ENNReal.div_lt_iff (Or.inl hB_pos.ne') (Or.inl hB_fin), one_mul] at h1
    have hsplit : volume (S k) + volume ({z | w' z ∉ V} ∩ Metric.closedBall x (r k)) =
        volume (Metric.closedBall x (r k)) := by
      have hdisj : Disjoint (S k) ({z | w' z ∉ V} ∩ Metric.closedBall x (r k)) :=
        Set.disjoint_left.2 fun _ hz1 hz2 ↦ hz2.1 hz1.1
      have hunion : S k ∪ ({z | w' z ∉ V} ∩ Metric.closedBall x (r k)) =
          Metric.closedBall x (r k) := by
        ext z; simp only [S, mem_union, mem_inter_iff, mem_ofPred_eq]; tauto
      nth_rw 2 [← hunion]
      exact (measure_union hdisj (hbad_meas.inter measurableSet_closedBall)).symm
    by_contra! h0
    rw [nonpos_iff_eq_zero.1 h0, zero_add] at hsplit; exact hbad_lt.ne hsplit
  let f : ℕ → ℝ → ℝ := fun k y ↦
    (volume.real (S k))⁻¹ * ∫ t in a..y, (S k).indicator (fun _ ↦ (1 : ℝ)) t
  have hg_int : ∀ k, Integrable ((S k).indicator (fun _ ↦ (1 : ℝ))) volume := fun k ↦
    integrable_indicator_bound (hS_meas k) (hS_fin k) measurable_const 1 fun _ _ ↦ by simp
  have hf_lip : ∀ k, LipschitzWith (volume.real (S k))⁻¹.toNNReal (f k) := fun k ↦ by
    have h0 : LipschitzWith ((volume.real (S k))⁻¹ * 1).toNNReal (f k) :=
      lipschitzWith_const_mul_intervalIntegral (hg_int k) (inv_nonneg.2 ENNReal.toReal_nonneg)
        zero_le_one (fun t ↦ by by_cases ht : t ∈ S k <;> simp [ht]) a
    rwa [mul_one] at h0
  have hf_le_one : ∀ k y, 0 ≤ f k y ∧ f k y ≤ 1 := fun k y ↦ by
    have hpos_real : 0 < volume.real (S k) := ENNReal.toReal_pos (hS_pos k).ne' (hS_fin k)
    rcases le_or_gt y a with hy | hy
    · have hint0 : ∫ t in a..y, (S k).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
        rw [intervalIntegral.integral_symm, neg_eq_zero]
        refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hy] at ht
        exact indicator_of_notMem (fun htS ↦ ht.2.not_gt (hS_sub k htS).1) _
      simp [f, hint0]
    · have hint_nn : 0 ≤ ∫ t in a..y, (S k).indicator (fun _ ↦ (1 : ℝ)) t :=
        intervalIntegral.integral_nonneg hy.le fun t _ ↦
          indicator_nonneg (fun _ _ ↦ zero_le_one) t
      have hint_le : ∫ t in a..y, (S k).indicator (fun _ ↦ (1 : ℝ)) t ≤ volume.real (S k) := by
        rw [intervalIntegral.integral_of_le hy.le]
        exact (setIntegral_le_integral (hg_int k) (.of_forall fun t ↦
          indicator_nonneg (fun _ _ ↦ zero_le_one) t)).trans_eq
          (integral_indicator_eq_volume_real (hS_meas k))
      refine ⟨mul_nonneg (inv_nonneg.2 hpos_real.le) hint_nn, ?_⟩
      dsimp only [f]; rw [← div_eq_inv_mul, div_le_one hpos_real]; exact hint_le
  have hf_eLp : ∀ k,
      eLpNorm (deriv (f k)) 1 (volab.withDensity w') ≤ w' x + (δ : ℝ≥0∞) := fun k ↦ by
    have hpos_real : 0 < volume.real (S k) := ENNReal.toReal_pos (hS_pos k).ne' (hS_fin k)
    have hderiv_wd : deriv (f k) =ᵐ[volab.withDensity w']
        fun t ↦ (volume.real (S k))⁻¹ * (S k).indicator (fun _ ↦ (1 : ℝ)) t :=
      (withDensity_absolutelyContinuous volab w').ae_eq (ae_restrict_of_ae (by
        filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hg_int k).locallyIntegrable]
          with t ht
        rw [show f k = fun y ↦ (volume.real (S k))⁻¹ *
          ∫ s in a..y, (S k).indicator (fun _ ↦ (1 : ℝ)) s from rfl,
          deriv_const_mul_field, (ht a).deriv]))
    rw [eLpNorm_congr_ae hderiv_wd, eLpNorm_one_eq_lintegral_eNorm
      ((measurable_const.indicator (hS_meas k)).const_mul _).aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hw'_meas.aemeasurable
        ((measurable_const.indicator (hS_meas k)).const_mul _).eNorm.aemeasurable]
    have hfn : ∀ t, (w' * fun s ↦ ‖(volume.real (S k))⁻¹ *
          (S k).indicator (fun _ ↦ (1 : ℝ)) s‖ₑ) t =
        (S k).indicator (fun t ↦ w' t * ENNReal.ofReal (volume.real (S k))⁻¹) t := fun t ↦ by
      change w' t * ‖(volume.real (S k))⁻¹ * (S k).indicator (fun _ ↦ (1 : ℝ)) t‖ₑ = _
      by_cases ht : t ∈ S k
      · simp [ht, Real.eNorm_eq_ofReal (inv_nonneg.2 hpos_real.le)]
      · simp [ht]
    rw [lintegral_congr hfn, lintegral_indicator (hS_meas k),
      Measure.restrict_restrict (hS_meas k), inter_eq_self_of_subset_left (hS_sub k)]
    refine (setLIntegral_mono' (hS_meas k) fun t ht ↦ ?_).trans (by
      rw [setLIntegral_const, mul_assoc,
        ENNReal.inv_mul_cancel (hS_pos k).ne' (hS_fin k), mul_one])
    rw [ENNReal.ofReal_inv_of_pos hpos_real, measureReal_def, ENNReal.ofReal_toReal (hS_fin k)]
    exact mul_le_mul_of_nonneg_right ht.1.le zero_le
  have hf_poinc : ∀ k,
      eLuxemburgNorm Φ (fun y ↦ f k y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f k z ∂ν)
        (μ.restrict (Icc a b)) ≤ C * (w' x + (δ : ℝ≥0∞)) := fun k ↦
    (hpoinc _ (f k) (hf_lip k)).trans (mul_le_mul_of_nonneg_left (hf_eLp k) zero_le)
  have hf_tend : ∀ y, y ≠ x →
      Tendsto (fun k ↦ f k y) atTop (𝓝 ((Ioi x).indicator (fun _ ↦ (1 : ℝ)) y)) := by
    intro y hy
    have hr_tend : Tendsto r atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat N)).congr fun k ↦ by simp [r, add_assoc, add_comm]
    rcases lt_or_gt_of_ne hy with hyx | hxy
    · rw [indicator_of_notMem (fun h ↦ hyx.not_gt (mem_Ioi.1 h))]
      refine tendsto_const_nhds.congr' (Eventually.mono
        (hr_tend.eventually (gt_mem_nhds (sub_pos.2 hyx))) fun k hk ↦ ?_)
      have hy_lt : y < x - r k := by linarith
      have hint0 : ∫ t in a..y, (S k).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
          intervalIntegral.integral_zero
        refine indicator_of_notMem (fun htS ↦ ?_) _
        have htB : t ∈ Metric.closedBall x (r k) := htS.2
        rw [Metric.mem_closedBall, dist_comm, Real.dist_eq, abs_le] at htB
        rcases Set.mem_uIcc.1 ht with ⟨_, hty⟩ | ⟨_, hta⟩
        · linarith [hy_lt, htB.1]
        · linarith [(hS_sub k htS).1, hta]
      symm; simp [f, hint0]
    · rw [indicator_of_mem (mem_Ioi.2 hxy)]
      refine tendsto_const_nhds.congr' (Eventually.mono
        (hr_tend.eventually (gt_mem_nhds (sub_pos.2 hxy))) fun k hk ↦ ?_)
      have hy_gt : x + r k < y := by linarith
      have hS_Ioc : S k ⊆ Ioc a y := fun t htS ↦ by
        have htB := htS.2
        rw [Metric.mem_closedBall, dist_comm, Real.dist_eq, abs_le] at htB
        exact ⟨(hS_sub k htS).1, by linarith [htB.2, hy_gt]⟩
      have hint_eq : ∫ t in a..y, (S k).indicator (fun _ ↦ (1 : ℝ)) t = volume.real (S k) := by
        rw [intervalIntegral.integral_of_le (hx.1.trans hxy).le,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun t ht ↦ indicator_of_notMem (fun htS ↦ ht (hS_Ioc htS)) _)]
        exact integral_indicator_eq_volume_real (hS_meas k)
      have hpos : volume.real (S k) ≠ 0 := (ENNReal.toReal_pos (hS_pos k).ne' (hS_fin k)).ne'
      symm; dsimp only [f]; rw [hint_eq, inv_mul_cancel₀ hpos]
  let ν₀ : Measure ℝ := ν.restrict (Icc a b)
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨by simpa [ν₀] using hν.lt_top⟩
  have hint_tend : Tendsto (fun k ↦ ∫ z in Icc a b, f k z ∂ν) atTop
      (𝓝 (∫ z in Icc a b, (Ioi x).indicator (fun _ ↦ (1 : ℝ)) z ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hf_lip k).continuous.aestronglyMeasurable) integrableOn_const
      (fun k ↦ Eventually.of_forall fun z ↦ by
        have h := hf_le_one k z; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩)
      ((ae_ne_restrict hνx).mono fun z hz ↦ hf_tend z hz)
  have hint_lim :
      ∫ z in Icc a b, (Ioi x).indicator (fun _ ↦ (1 : ℝ)) z ∂ν = ν.real (Icc x b) := by
    have hae_eq : (Ioi x).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[ν₀]
        (Icc x b).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_restrict hνx] with z hz hzx
      rcases lt_or_gt_of_ne hzx with hlt | hgt
      · simp [hlt.not_gt, hlt.not_ge]
      · simp [hgt, hgt.le, hz.2]
    rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Icc, setIntegral_const,
      smul_eq_mul, mul_one]
    simp [ν₀, measureReal_def, Measure.restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc_left hx.1.le)]
  let μ₀ : Measure ℝ := μ.restrict (Icc a b)
  have hF_tend : ∀ᵐ y ∂μ₀,
      Tendsto (fun k ↦ f k y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f k z ∂ν) atTop
        (𝓝 ((ν.real (Icc a b))⁻¹ * oneDimPoincareKernel ν a b x y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_restrict hμx] with y hy hyx
    rw [← oneDimPoincareKernel_ae_eq_of_singleton_zero hx hν0 hν hνx y hy hyx]
    exact (hf_tend y hyx).sub (tendsto_const_nhds.mul (hint_lim ▸ hint_tend))
  have hFatou := eLuxemburgNorm_le_liminf_of_tendsto_ae hΦ
    (fun k ↦ ((hf_lip k).continuous.sub continuous_const).aestronglyMeasurable) hF_tend
  have hliminf_le :
      liminf (fun k ↦ eLuxemburgNorm Φ
        (fun y ↦ f k y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f k z ∂ν) μ₀) atTop ≤
        C * (w' x + (δ : ℝ≥0∞)) :=
    Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨k, hk⟩ := hb.exists; exact hk.trans (hf_poinc k)
  have hscale :
      eLuxemburgNorm Φ (fun y ↦ (ν.real (Icc a b))⁻¹ * oneDimPoincareKernel ν a b x y) μ₀ =
        (ν (Icc a b))⁻¹ * eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ := by
    change eLuxemburgNorm Φ ((ν.real (Icc a b))⁻¹ • oneDimPoincareKernel ν a b x) μ₀ = _
    rw [eLuxemburgNorm_const_smul hΦ]; congr 1
    have hpos_real : 0 < ν.real (Icc a b) := ENNReal.toReal_pos hν0.ne' hν
    rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hpos_real.le), ENNReal.ofReal_inv_of_pos hpos_real,
      measureReal_def, ENNReal.ofReal_toReal hν]
  have hcomb : (ν (Icc a b))⁻¹ * eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ ≤
      C * (w' x + (δ : ℝ≥0∞)) := hscale ▸ hFatou.trans hliminf_le
  rw [ENNReal.inv_mul_le_iff hν0.ne' hν] at hcomb
  simpa only [mul_assoc] using hcomb

/-- **Essential-supremum $p = 1$ Orlicz–Poincaré necessity**: if `f ↦ f - ⨍_[a,b] f dν` maps
every globally Lipschitz function into `L^Φ(μ|[a,b])` with constant `C` against
`‖f'‖_{L^1((a,b), w dx)}`, then `poincareConstOneEss Φ μ ν w a b ≤ C`. No local integrability
assumption on `w` is needed; approximate continuity via `Besicovitch.ae_isApproxContinuousAt`
supplies the test family around `volume`-a.e. point of `(a, b)`. -/
theorem poincareConstOneEss_le_of_poincare {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (_hab : a < b) (hμ : μ (Icc a b) ≠ ⊤)
    (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b))) {C : ℝ≥0∞}
    (hpoinc : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) 1 ((volume.restrict (Ioo a b)).withDensity w)) :
    poincareConstOneEss Φ μ ν w a b ≤ C := by
  rcases eq_or_ne C ⊤ with rfl | hC
  · exact le_top
  let volab : Measure ℝ := volume.restrict (Ioo a b)
  let w' : ℝ → ℝ≥0∞ := hw_meas.mk w
  have hw'_meas : Measurable w' := hw_meas.measurable_mk
  have hw_ae : w =ᵐ[volab] w' := hw_meas.ae_eq_mk
  have hwd_eq : volab.withDensity w = volab.withDensity w' := withDensity_congr_ae hw_ae
  have hpoinc' : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) 1 (volab.withDensity w') := by
    intro K f hf; simpa only [← hwd_eq] using hpoinc K f hf
  have happ_ae : ∀ᵐ x ∂volab, IsApproxContinuousAt volab w' x :=
    Besicovitch.ae_isApproxContinuousAt volab hw'_meas.aemeasurable
  have hae : ∀ᵐ x ∂volab,
      eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b)) / w x ≤
        ν (Icc a b) * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_ae, happ_ae,
      ae_measure_singleton_zero_of_ne_top μ hμ,
      ae_measure_singleton_zero_of_ne_top ν hν] with x hx hwx happ hμx hνx
    rcases eq_or_ne (w x) ⊤ with hw_top | hw_ne_top
    · simp [hw_top]
    have hw'_top : w' x ≠ ⊤ := hwx ▸ hw_ne_top
    have hle_delta : ∀ δ : ℝ≥0, 0 < δ →
        eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b)) ≤
          ν (Icc a b) * C * (w' x + (δ : ℝ≥0∞)) := fun δ hδ ↦
      eLuxemburgNorm_kernel_le_of_approxContinuousAt hΦ hx hμ hν0 hν hw'_meas happ hw'_top
        hμx hνx hpoinc' hδ
    have hle_mul :
        eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b)) ≤
          ν (Icc a b) * C * w x := by
      rw [hwx]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set M : ℝ≥0∞ := ν (Icc a b) * C
      have hM_ne_top : M ≠ ⊤ := ENNReal.mul_ne_top hν hC
      rcases eq_or_ne M 0 with hM0 | hM0
      · exact (hle_delta 1 one_pos).trans (by simp [hM0])
      · set δ : ℝ≥0 := ε / M.toNNReal
        have hM_pos : 0 < M.toNNReal := ENNReal.toNNReal_pos hM0 hM_ne_top
        have hMδ : M * (δ : ℝ≥0∞) = (ε : ℝ≥0∞) := by
          rw [← ENNReal.coe_toNNReal hM_ne_top, ← ENNReal.coe_mul, mul_div_cancel₀ _ hM_pos.ne']
        calc eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b))
            ≤ M * (w' x + (δ : ℝ≥0∞)) := hle_delta δ (div_pos hε hM_pos)
          _ = M * w' x + (ε : ℝ≥0∞) := by rw [mul_add, hMδ]
    rcases eq_or_ne (w x) 0 with hw0 | hw0
    · rw [hw0, mul_zero, nonpos_iff_eq_zero] at hle_mul
      simp [hle_mul, hw0]
    · exact ENNReal.div_le_of_le_mul' (by simpa only [mul_comm (w x)] using hle_mul)
  rw [poincareConstOneEss_def, ENNReal.inv_mul_le_iff hν0.ne' hν]
  exact essSup_le_of_ae_le (ν (Icc a b) * C) hae

end PoincareOneNecessity

section ContinuousBridge

/-- On an open interval `(a, b)`, a lower semicontinuous function `F : ℝ → ℝ≥0∞` has its
pointwise supremum bounded above by its Lebesgue essential supremum. -/
theorem iSup_Ioo_le_essSup_of_lowerSemicontinuousOn {a b : ℝ} {F : ℝ → ℝ≥0∞}
    (hF : LowerSemicontinuousOn F (Ioo a b)) :
    ⨆ x ∈ Ioo a b, F x ≤ essSup F (volume.restrict (Ioo a b)) := by
  refine iSup₂_le fun x₀ hx₀ ↦ le_of_forall_lt fun c hc ↦ ?_
  have hmem : ∀ᶠ x in 𝓝[Ioo a b] x₀, c < F x := hF x₀ hx₀ c hc
  rw [isOpen_Ioo.nhdsWithin_eq hx₀] at hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hmem.and (isOpen_Ioo.mem_nhds hx₀))
  have hsub : Metric.ball x₀ δ ⊆ Ioo a b := fun x hx ↦ (hball (Metric.mem_ball.1 hx)).2
  have hpos : 0 < (volume.restrict (Ioo a b)) (Metric.ball x₀ δ) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hsub,
      Real.volume_ball]
    exact ENNReal.ofReal_pos.2 (by positivity)
  by_contra! hlt
  have hae_le : ∀ᵐ x ∂(volume.restrict (Ioo a b)), F x ≤ c :=
    (ae_le_essSup (f := F)).mono fun x hx ↦ hx.trans hlt
  have hnull : (volume.restrict (Ioo a b)) (Metric.ball x₀ δ) = 0 :=
    measure_mono_null (fun x hx ↦ not_le.2 (hball (Metric.mem_ball.1 hx)).1) (ae_iff.1 hae_le)
  exact hpos.ne' hnull

/-- On an open interval `(a, b)`, a continuous function `F : ℝ → ℝ≥0∞` has its pointwise
supremum bounded above by its Lebesgue essential supremum. -/
theorem iSup_Ioo_le_essSup_of_continuousOn {a b : ℝ} {F : ℝ → ℝ≥0∞}
    (hF : ContinuousOn F (Ioo a b)) :
    ⨆ x ∈ Ioo a b, F x ≤ essSup F (volume.restrict (Ioo a b)) :=
  iSup_Ioo_le_essSup_of_lowerSemicontinuousOn hF.lowerSemicontinuousOn

private lemma tendsto_measure_Icc_symm {ν : Measure ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) [NullSingletonClass (ν.restrict (Icc a b))] (hν : ν (Icc a b) ≠ ⊤) :
    Tendsto (fun x ↦ ν (Icc (min x x₀) (max x x₀))) (𝓝 x₀) (𝓝 0) := by
  let ν₀ : Measure ℝ := ν.restrict (Icc a b)
  have : IsFiniteMeasure ν₀ := ⟨by simpa [ν₀] using hν.lt_top⟩
  have htend0 : Tendsto (fun δ ↦ ν₀ (Icc (x₀ - δ) (x₀ + δ))) (𝓝 0) (𝓝 0) :=
    tendsto_measure_Icc ν₀ x₀
  have hcomp : Tendsto (fun x ↦ ν₀ (Icc (x₀ - |x - x₀|) (x₀ + |x - x₀|))) (𝓝 x₀) (𝓝 0) :=
    htend0.comp (by
      have hcont : Continuous fun x : ℝ ↦ |x - x₀| := by fun_prop
      simpa using (hcont.continuousAt (x := x₀)).tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
  have hsub1 : Icc (min x x₀) (max x x₀) ⊆ Icc a b :=
    Icc_subset_Icc (le_min hx.1.le hx₀.1.le) (max_le hx.2.le hx₀.2.le)
  have hsub2 : Icc (min x x₀) (max x x₀) ⊆ Icc (x₀ - |x - x₀|) (x₀ + |x - x₀|) := fun z hz ↦ by
    exact ⟨(le_min (by linarith [neg_le_abs (x - x₀)])
        (by linarith [abs_nonneg (x - x₀)])).trans hz.1,
      hz.2.trans (max_le (by linarith [le_abs_self (x - x₀)])
        (by linarith [abs_nonneg (x - x₀)]))⟩
  rw [← inter_eq_self_of_subset_left hsub1, ← Measure.restrict_apply measurableSet_Icc]
  exact measure_mono hsub2

private lemma eLuxemburgNorm_const_one_lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {μ : Measure ℝ} {s : Set ℝ} (hμ : μ s ≠ ⊤) :
    eLuxemburgNorm Φ (fun _ : ℝ ↦ (1 : ℝ)) (μ.restrict s) < ⊤ := by
  obtain ⟨x₁, hx₁_pos, hx₁_top⟩ := hΦ.exists_lt_top
  let μ₀ := μ.restrict s
  have hμ₀_top : μ₀ univ ≠ ⊤ := by simpa [μ₀] using hμ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, μ₀ univ * Φ (x₁ / ((m : ℝ≥0) + 1)) ≤ 1 := by
    rcases eq_or_ne (μ₀ univ) 0 with h0 | hne0
    · exact ⟨0, by simp [h0]⟩
    · rcases eq_or_ne (Φ x₁) 0 with hΦ0 | hΦne0
      · exact ⟨0, by simp [hΦ0]⟩
      · set P : ℝ≥0 := (μ₀ univ).toNNReal * (Φ x₁).toNNReal
        obtain ⟨m, hm_ge⟩ := exists_nat_ge (P : ℝ)
        refine ⟨m, ?_⟩
        have hθ : (1 / ((m : ℝ≥0) + 1) : ℝ≥0) ≤ 1 := div_le_one_of_le₀ (by norm_num) zero_le
        have hle1 : Φ (x₁ / ((m : ℝ≥0) + 1)) ≤ ((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * Φ x₁ := by
          rw [div_eq_inv_mul]; simpa only [one_div] using hΦ.map_mul_le hθ x₁
        have hle2 : μ₀ univ * (((1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * Φ x₁) ≤ 1 := by
          rw [← ENNReal.coe_toNNReal hμ₀_top, ← ENNReal.coe_toNNReal hx₁_top.ne,
            mul_left_comm, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_one_iff,
            one_div_mul_eq_div, div_le_one (by positivity)]
          change (P : ℝ) ≤ (m : ℝ) + 1; linarith
        exact (mul_le_mul_of_nonneg_left hle1 zero_le).trans hle2
  have hc_pos : (0 : ℝ≥0) < ((m : ℝ≥0) + 1) / x₁ := div_pos (by positivity) hx₁_pos
  refine ((eLuxemburgNorm_le_coe_iff hΦ aestronglyMeasurable_const hc_pos).2 ?_).trans_lt
    ENNReal.coe_lt_top
  have harg : (1 : ℝ≥0) / (((m : ℝ≥0) + 1) / x₁) = x₁ / ((m : ℝ≥0) + 1) := by
    simp [div_eq_mul_inv, mul_comm]
  simpa only [lintegral_const, nnNorm_one, harg, mul_comm (Φ _)] using hm

private lemma measureReal_Icc_sub_le {ν : Measure ℝ} {s t u : Set ℝ} (hsub : s ⊆ u ∪ t)
    (hmono : t ⊆ s) (hs : ν s ≠ ⊤) (ht : ν t ≠ ⊤) (hu : ν u ≠ ⊤) :
    |ν.real s - ν.real t| ≤ ν.real u := by
  have hge : ν.real t ≤ ν.real s := ENNReal.toReal_mono hs (measure_mono hmono)
  have hle : ν.real s ≤ ν.real u + ν.real t := by
    have hm := (measure_mono (μ := ν) hsub).trans (measure_union_le u t)
    simpa only [measureReal_def, ← ENNReal.toReal_add hu ht] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu, ht⟩) hm
  rw [abs_of_nonneg (sub_nonneg.2 hge)]
  linarith

private lemma kernel_sub_norm_bound {ν : Measure ℝ} {a b x₁ x₂ y : ℝ}
    (hx₁ : x₁ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (hxle : x₁ ≤ x₂) (hy : y ∈ Icc a b)
    (hν : ν (Icc a b) ≠ ⊤) :
    ‖oneDimPoincareKernel ν a b x₂ y - oneDimPoincareKernel ν a b x₁ y‖ ≤
      if y ∈ Icc x₁ x₂ then 4 * ν.real (Icc a b) else ν.real (Icc x₁ x₂) := by
  have hbd_all : ∀ x ∈ Ioo a b, ‖oneDimPoincareKernel ν a b x y‖ ≤ 2 * ν.real (Icc a b) :=
    fun x hx ↦ by
      have h1 : ν (Icc a x) ≤ ν (Icc a b) := measure_mono (Icc_subset_Icc_right hx.2.le)
      have h2 : ν (Icc x b) ≤ ν (Icc a b) := measure_mono (Icc_subset_Icc_left hx.1.le)
      have he := enorm_oneDimPoincareKernel_le (y := y) (Ioo_subset_Icc_self hx) hν
      have hle : ‖oneDimPoincareKernel ν a b x y‖ₑ ≤ ENNReal.ofReal (2 * ν.real (Icc a b)) := by
        refine he.trans ?_
        rw [two_mul, measureReal_def,
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hν]
        exact add_le_add h1 h2
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hfin12 : ν (Icc x₁ x₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc hx₁.1.le hx₂.2.le))
  split_ifs with hyIcc
  · calc ‖oneDimPoincareKernel ν a b x₂ y - oneDimPoincareKernel ν a b x₁ y‖
        ≤ ‖oneDimPoincareKernel ν a b x₂ y‖ + ‖oneDimPoincareKernel ν a b x₁ y‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ν.real (Icc a b) + 2 * ν.real (Icc a b) :=
          add_le_add (hbd_all x₂ hx₂) (hbd_all x₁ hx₁)
      _ = 4 * ν.real (Icc a b) := by ring
  · rw [mem_Icc, not_and_or, not_le, not_le] at hyIcc
    rcases hyIcc with hy1 | hy2
    · rw [oneDimPoincareKernel_of_lt hy.1 (hy1.trans_le hxle),
        oneDimPoincareKernel_of_lt hy.1 hy1, Real.norm_eq_abs, neg_sub_neg]
      exact measureReal_Icc_sub_le (fun z hz ↦ by
        rcases le_or_gt z x₂ with hzx₂ | hx₂z
        · exact Or.inl ⟨hz.1, hzx₂⟩
        · exact Or.inr ⟨hx₂z.le, hz.2⟩) (Icc_subset_Icc_left hxle)
        (ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_left hx₁.1.le)))
        (ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_left hx₂.1.le))) hfin12
    · rw [oneDimPoincareKernel_of_gt hy2 hy.2,
        oneDimPoincareKernel_of_gt (hxle.trans_lt hy2) hy.2, Real.norm_eq_abs]
      exact measureReal_Icc_sub_le (fun z hz ↦ by
        rcases le_or_gt z x₁ with hzx₁ | hx₁z
        · exact Or.inr ⟨hz.1, hzx₁⟩
        · exact Or.inl ⟨hx₁z.le, hz.2⟩) (Icc_subset_Icc_right hxle)
        (ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_right hx₂.2.le)))
        (ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_right hx₁.2.le))) hfin12

/-- When both `μ` and `ν` are atomless and finite on `[a, b]` and the Young function `Φ` is
finite-valued everywhere, the kernel Luxemburg norm
`x ↦ eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b))` is continuous on
`(a, b)`. -/
theorem continuousOn_eLuxemburgNorm_oneDimPoincareKernel {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hΦ_fin : ∀ t : ℝ≥0, Φ t < ⊤) {μ ν : Measure ℝ} {a b : ℝ}
    [NullSingletonClass (μ.restrict (Icc a b))]
    [NullSingletonClass (ν.restrict (Icc a b))]
    (hμ : μ (Icc a b) ≠ ⊤) (hν : ν (Icc a b) ≠ ⊤) :
    ContinuousOn
      (fun x ↦ eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b)))
      (Ioo a b) := by
  let μ₀ : Measure ℝ := μ.restrict (Icc a b)
  let F : ℝ → ℝ≥0∞ := fun x ↦ eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀
  intro x₀ hx₀
  rw [ContinuousWithinAt, isOpen_Ioo.nhdsWithin_eq hx₀]
  have h1_lt : eLuxemburgNorm Φ (fun _ : ℝ ↦ (1 : ℝ)) μ₀ < ⊤ :=
    eLuxemburgNorm_const_one_lt_top hΦ hμ
  have hFx₀_lt : F x₀ < ⊤ := by
    let M : ℝ≥0 := (2 * ν.real (Icc a b)).toNNReal
    have hle : ∀ᵐ y ∂μ₀, ‖oneDimPoincareKernel ν a b x₀ y‖₊ ≤ M :=
      (ae_restrict_mem measurableSet_Icc).mono fun y _ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        have hle' : ‖oneDimPoincareKernel ν a b x₀ y‖ₑ ≤ ENNReal.ofReal (2 * ν.real (Icc a b)) :=
          (enorm_oneDimPoincareKernel_le (Ioo_subset_Icc_self hx₀) hν).trans (by
            rw [two_mul, measureReal_def,
              ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hν]
            exact add_le_add (measure_mono (Icc_subset_Icc_right hx₀.2.le))
              (measure_mono (Icc_subset_Icc_left hx₀.1.le)))
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
    have hconst := eLuxemburgNorm_const_smul hΦ (M : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) μ₀
    rw [show (M : ℝ) • (fun _ : ℝ ↦ (1 : ℝ)) = fun _ : ℝ ↦ (M : ℝ) from
      funext fun _ ↦ mul_one _] at hconst
    exact (eLuxemburgNorm_mono_ae hΦ.monotone (hle.mono fun _ h ↦ h.trans_eq (by simp))).trans_lt
      (hconst ▸ ENNReal.mul_lt_top (by simp) h1_lt)
  have htend_diff : Tendsto
      (fun x ↦ eLuxemburgNorm Φ (fun y ↦ oneDimPoincareKernel ν a b x y -
        oneDimPoincareKernel ν a b x₀ y) μ₀) (𝓝 x₀) (𝓝 0) := by
    have hν_symm := tendsto_measure_Icc_symm (ν := ν) hx₀ hν
    have hμ_symm := tendsto_measure_Icc_symm (ν := μ) hx₀ hμ
    have htend_ind : Tendsto (fun x ↦ eLuxemburgNorm Φ
        ((Icc (min x x₀) (max x x₀)).indicator (fun _ ↦ (1 : ℝ))) μ₀) (𝓝 x₀) (𝓝 0) := by
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
      rcases eq_or_ne ε ⊤ with rfl | hε_top
      · exact Eventually.of_forall fun _ ↦ le_top
      set e : ℝ≥0 := ε.toNNReal
      have he_pos : 0 < e := ENNReal.toNNReal_pos hε.ne' hε_top
      have hΦ_top : Φ (1 / e) < ⊤ := hΦ_fin (1 / e)
      have hev_μ : ∀ᶠ x in 𝓝 x₀, μ (Icc (min x x₀) (max x x₀)) * Φ (1 / e) ≤ 1 := by
        rcases eq_or_ne (Φ (1 / e)) 0 with h0 | hne0
        · exact Eventually.of_forall fun _ ↦ by rw [h0, mul_zero]; exact zero_le_one
        · filter_upwards [ENNReal.tendsto_nhds_zero.1 hμ_symm (Φ (1 / e))⁻¹
            (ENNReal.inv_pos.2 hΦ_top.ne)] with x hx
          exact (mul_le_mul_of_nonneg_right hx zero_le).trans
            (ENNReal.inv_mul_cancel hne0 hΦ_top.ne).le
      filter_upwards [hev_μ, isOpen_Ioo.mem_nhds hx₀] with x hxm hx
      have hsub : Icc (min x x₀) (max x x₀) ⊆ Icc a b :=
        Icc_subset_Icc (le_min hx.1.le hx₀.1.le) (max_le hx.2.le hx₀.2.le)
      have hle_e : eLuxemburgNorm Φ ((Icc (min x x₀) (max x x₀)).indicator (fun _ ↦ (1 : ℝ))) μ₀ ≤
          (e : ℝ≥0∞) := by
        rw [eLuxemburgNorm_le_coe_iff hΦ (aestronglyMeasurable_const.indicator measurableSet_Icc)
          he_pos]
        have hfn : ∀ y, Φ (‖(Icc (min x x₀) (max x x₀)).indicator (fun _ ↦ (1 : ℝ)) y‖₊ / e) =
            (Icc (min x x₀) (max x x₀)).indicator (fun _ ↦ Φ (1 / e)) y := fun y ↦ by
          by_cases hy : y ∈ Icc (min x x₀) (max x x₀) <;> simp [hy, hΦ.map_zero]
        simp_rw [hfn, lintegral_indicator measurableSet_Icc, setLIntegral_const]
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub, mul_comm]
        exact hxm
      exact hle_e.trans_eq (ENNReal.coe_toNNReal hε_top)
    have htend_rhs : Tendsto (fun x ↦ ν (Icc (min x x₀) (max x x₀)) *
        eLuxemburgNorm Φ (fun _ : ℝ ↦ (1 : ℝ)) μ₀ +
        ENNReal.ofReal (4 * ν.real (Icc a b)) * eLuxemburgNorm Φ
          ((Icc (min x x₀) (max x x₀)).indicator (fun _ ↦ (1 : ℝ))) μ₀) (𝓝 x₀) (𝓝 0) := by
      simpa only [zero_mul, mul_zero, add_zero] using
        (ENNReal.Tendsto.mul_const hν_symm (Or.inr h1_lt.ne)).add
          (ENNReal.Tendsto.const_mul htend_ind
            (Or.inr (ENNReal.ofReal_ne_top (r := 4 * ν.real (Icc a b)))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
    set S := Icc (min x x₀) (max x x₀)
    have hae_le : ∀ᵐ y ∂μ₀,
        ‖oneDimPoincareKernel ν a b x y - oneDimPoincareKernel ν a b x₀ y‖₊ ≤
          ‖ν.real S + S.indicator (fun _ ↦ 4 * ν.real (Icc a b)) y‖₊ :=
      (ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
        refine le_trans ?_ (le_abs_self _)
        rcases le_total x x₀ with hxx₀ | hx₀x
        · have hbd := kernel_sub_norm_bound hx hx₀ hxx₀ hy hν
          have hS : S = Icc x x₀ := by simp [S, min_eq_left hxx₀, max_eq_right hxx₀]
          rw [← norm_neg, neg_sub, Real.norm_eq_abs] at hbd
          split_ifs at hbd with hyI
          · rw [indicator_of_mem (hS ▸ hyI)]; linarith [measureReal_nonneg (μ := ν) (s := S)]
          · rw [indicator_of_notMem (hS ▸ hyI), add_zero]; rwa [hS]
        · have hbd := kernel_sub_norm_bound hx₀ hx hx₀x hy hν
          have hS : S = Icc x₀ x := by simp [S, min_eq_right hx₀x, max_eq_left hx₀x]
          rw [Real.norm_eq_abs] at hbd
          split_ifs at hbd with hyI
          · rw [indicator_of_mem (hS ▸ hyI)]; linarith [measureReal_nonneg (μ := ν) (s := S)]
          · rw [indicator_of_notMem (hS ▸ hyI), add_zero]; rwa [hS]
    have h1 : eLuxemburgNorm Φ (fun _ : ℝ ↦ ν.real S) μ₀ =
        ν S * eLuxemburgNorm Φ (fun _ : ℝ ↦ (1 : ℝ)) μ₀ := by
      have hS_fin : ν S ≠ ⊤ := ne_top_of_le_ne_top hν
        (measure_mono (Icc_subset_Icc (le_min hx.1.le hx₀.1.le) (max_le hx.2.le hx₀.2.le)))
      rw [show (fun _ : ℝ ↦ ν.real S) = ν.real S • fun _ : ℝ ↦ (1 : ℝ) from
          funext fun _ ↦ (mul_one _).symm,
        eLuxemburgNorm_const_smul hΦ, measureReal_def,
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS_fin]
    have h2 : eLuxemburgNorm Φ (S.indicator (fun _ ↦ 4 * ν.real (Icc a b))) μ₀ =
        ENNReal.ofReal (4 * ν.real (Icc a b)) *
          eLuxemburgNorm Φ (S.indicator (fun _ ↦ (1 : ℝ))) μ₀ := by
      have hfn : S.indicator (fun _ ↦ 4 * ν.real (Icc a b)) =
          (4 * ν.real (Icc a b)) • S.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : y ∈ S <;> simp [hy]
      rw [hfn, eLuxemburgNorm_const_smul hΦ, Real.eNorm_eq_ofReal (by positivity)]
    exact (eLuxemburgNorm_mono_ae hΦ.monotone hae_le).trans
      ((eLuxemburgNorm_add_le hΦ (aestronglyMeasurable_const (b := ν.real S))
        (aestronglyMeasurable_const.indicator measurableSet_Icc)).trans_eq (by rw [h1, h2]))
  have hdiff_le : ∀ x, F x ≤ F x₀ + eLuxemburgNorm Φ
      (fun y ↦ oneDimPoincareKernel ν a b x y - oneDimPoincareKernel ν a b x₀ y) μ₀ := fun x ↦ by
    have hle := eLuxemburgNorm_add_le hΦ (aestronglyMeasurable_oneDimPoincareKernel ν a b x₀ μ₀)
      ((aestronglyMeasurable_oneDimPoincareKernel ν a b x μ₀).sub
        (aestronglyMeasurable_oneDimPoincareKernel ν a b x₀ μ₀))
    rwa [show oneDimPoincareKernel ν a b x₀ +
        (oneDimPoincareKernel ν a b x - oneDimPoincareKernel ν a b x₀) =
        oneDimPoincareKernel ν a b x from by ext y; simp] at hle
  have hdiff_ge : ∀ x, F x₀ - eLuxemburgNorm Φ
      (fun y ↦ oneDimPoincareKernel ν a b x y - oneDimPoincareKernel ν a b x₀ y) μ₀ ≤ F x :=
    fun x ↦ by
      rw [tsub_le_iff_right]
      have hle := eLuxemburgNorm_add_le hΦ (aestronglyMeasurable_oneDimPoincareKernel ν a b x μ₀)
        ((aestronglyMeasurable_oneDimPoincareKernel ν a b x₀ μ₀).sub
          (aestronglyMeasurable_oneDimPoincareKernel ν a b x μ₀))
      have hneg : eLuxemburgNorm Φ
          (oneDimPoincareKernel ν a b x₀ - oneDimPoincareKernel ν a b x) μ₀ =
          eLuxemburgNorm Φ
            (fun y ↦ oneDimPoincareKernel ν a b x y - oneDimPoincareKernel ν a b x₀ y) μ₀ := by
        rw [← eLuxemburgNorm_neg]; congr 1; ext y; simp [neg_sub]
      rwa [show oneDimPoincareKernel ν a b x +
          (oneDimPoincareKernel ν a b x₀ - oneDimPoincareKernel ν a b x) =
          oneDimPoincareKernel ν a b x₀ from by ext y; simp, hneg] at hle
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hdiff_ge hdiff_le
  · simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds htend_diff (Or.inl hFx₀_lt.ne)
  · simpa only [add_zero] using tendsto_const_nhds.add htend_diff

private lemma tendsto_measureReal_Icc_left_right {ν : Measure ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) [NullSingletonClass (ν.restrict (Icc a b))] (hν : ν (Icc a b) ≠ ⊤) :
    Tendsto (fun x ↦ ν.real (Icc a x)) (𝓝 x₀) (𝓝 (ν.real (Icc a x₀))) ∧
      Tendsto (fun x ↦ ν.real (Icc x b)) (𝓝 x₀) (𝓝 (ν.real (Icc x₀ b))) := by
  have hsymm : Tendsto (fun x ↦ ν.real (Icc (min x x₀) (max x x₀))) (𝓝 x₀) (𝓝 0) := by
    simp only [measureReal_def, ← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_measure_Icc_symm hx₀ hν)
  have hfinL : ∀ x ∈ Ioo a b, ν (Icc a x) ≠ ⊤ := fun x hx ↦
    ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_right hx.2.le))
  have hfinR : ∀ x ∈ Ioo a b, ν (Icc x b) ≠ ⊤ := fun x hx ↦
    ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_left hx.1.le))
  have hfinS : ∀ x ∈ Ioo a b, ν (Icc (min x x₀) (max x x₀)) ≠ ⊤ := fun x hx ↦
    ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc (le_min hx.1.le hx₀.1.le)
      (max_le hx.2.le hx₀.2.le)))
  refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hx₀, hsymm.eventually (gt_mem_nhds hε)] with x hx hlt
    rw [Real.dist_eq]
    rcases le_total x x₀ with hle | hle
    · rw [abs_sub_comm]
      exact (measureReal_Icc_sub_le (ν := ν) (fun z hz ↦ by
        rcases le_or_gt z x with h | h
        · exact Or.inr ⟨hz.1, h⟩
        · exact Or.inl ⟨min_le_of_left_le h.le, hz.2.trans (le_max_right _ _)⟩)
        (Icc_subset_Icc_right hle) (hfinL x₀ hx₀) (hfinL x hx) (hfinS x hx)).trans_lt hlt
    · exact (measureReal_Icc_sub_le (ν := ν) (fun z hz ↦ by
        rcases le_or_gt z x₀ with h | h
        · exact Or.inr ⟨hz.1, h⟩
        · exact Or.inl ⟨min_le_of_right_le h.le, hz.2.trans (le_max_left _ _)⟩)
        (Icc_subset_Icc_right hle) (hfinL x hx) (hfinL x₀ hx₀) (hfinS x hx)).trans_lt hlt
  · filter_upwards [isOpen_Ioo.mem_nhds hx₀, hsymm.eventually (gt_mem_nhds hε)] with x hx hlt
    rw [Real.dist_eq]
    rcases le_total x x₀ with hle | hle
    · exact (measureReal_Icc_sub_le (ν := ν) (fun z hz ↦ by
        rcases le_or_gt z x₀ with h | h
        · exact Or.inl ⟨(min_le_left _ _).trans hz.1, h.trans (le_max_right _ _)⟩
        · exact Or.inr ⟨h.le, hz.2⟩)
        (Icc_subset_Icc_left hle) (hfinR x hx) (hfinR x₀ hx₀) (hfinS x hx)).trans_lt hlt
    · rw [abs_sub_comm]
      exact (measureReal_Icc_sub_le (ν := ν) (fun z hz ↦ by
        rcases le_or_gt z x with h | h
        · exact Or.inl ⟨(min_le_right _ _).trans hz.1, h.trans (le_max_left _ _)⟩
        · exact Or.inr ⟨h.le, hz.2⟩)
        (Icc_subset_Icc_left hle) (hfinR x₀ hx₀) (hfinR x hx) (hfinS x hx)).trans_lt hlt

private lemma one_sided_lsc_kernel_norm {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {μ ν : Measure ℝ} {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    [NullSingletonClass (ν.restrict (Icc a b))] (hν : ν (Icc a b) ≠ ⊤) {t : ℝ≥0∞}
    (ht : t < eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x₀) (μ.restrict (Icc a b))) :
    (∃ δ > 0, Ioo (x₀ - δ) x₀ ⊆ Ioo a b ∧ ∀ x ∈ Ioo (x₀ - δ) x₀,
        t < eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b))) ∨
      (∃ δ > 0, Ioo x₀ (x₀ + δ) ⊆ Ioo a b ∧ ∀ x ∈ Ioo x₀ (x₀ + δ),
        t < eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b))) := by
  let μ₀ : Measure ℝ := μ.restrict (Icc a b)
  let F : ℝ → ℝ≥0∞ := fun x ↦ eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀
  obtain ⟨htL, htR⟩ := tendsto_measureReal_Icc_left_right hx₀ hν
  have hcontra_seq : ∀ {x : ℕ → ℝ}, (∀ n, x n ∈ Ioo a b) → (∀ n, F (x n) ≤ t) →
      Tendsto x atTop (𝓝 x₀) →
      (∀ y, ‖oneDimPoincareKernel ν a b x₀ y‖ₑ ≤
        liminf (fun n ↦ ‖oneDimPoincareKernel ν a b (x n) y‖ₑ) atTop) → False :=
    fun {x} _ hxF _ hpt ↦ by
      have hmono := eLuxemburgNormENN_mono_ae hΦ (μ := μ₀) (Eventually.of_forall hpt)
      have hfat := eLuxemburgNormENN_liminf_le hΦ (μ := μ₀)
        (g := fun n y ↦ ‖oneDimPoincareKernel ν a b (x n) y‖ₑ)
        (fun n ↦ (measurable_oneDimPoincareKernel ν a b (x n)).eNorm.aemeasurable (μ := μ₀))
      simp only [eLuxemburgNormENN_enorm_eq] at hmono hfat
      have hlim_le : liminf (fun n ↦ F (x n)) atTop ≤ t :=
        Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨n, hn⟩ := hb.exists; exact hn.trans (hxF n)
      exact ht.not_ge ((hmono.trans hfat).trans hlim_le)
  have hK_x₀_bd : ‖oneDimPoincareKernel ν a b x₀ x₀‖ₑ ≤
      max (ENNReal.ofReal (ν.real (Icc a x₀))) (ENNReal.ofReal (ν.real (Icc x₀ b))) := by
    rw [oneDimPoincareKernel_apply, indicator_of_mem (left_mem_Icc.2 hx₀.2.le),
      indicator_of_mem (right_mem_Icc.2 hx₀.1.le), Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_max]
    refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
    · linarith [measureReal_nonneg (μ := ν) (s := Icc a x₀),
        le_max_right (ν.real (Icc a x₀)) (ν.real (Icc x₀ b))]
    · linarith [measureReal_nonneg (μ := ν) (s := Icc x₀ b),
        le_max_left (ν.real (Icc a x₀)) (ν.real (Icc x₀ b))]
  rcases le_total (ν.real (Icc x₀ b)) (ν.real (Icc a x₀)) with hside | hside
  · refine Or.inl ?_
    by_contra! hnot
    have hex : ∀ n : ℕ, ∃ x ∈ Ioo (x₀ - min (x₀ - a) (1 / ((n : ℝ) + 1))) x₀, F x ≤ t :=
      fun n ↦ hnot (min (x₀ - a) (1 / ((n : ℝ) + 1))) (lt_min (sub_pos.2 hx₀.1) (by positivity))
        fun z hz ↦ ⟨by linarith [hz.1, min_le_left (x₀ - a) (1 / ((n : ℝ) + 1))],
          hz.2.trans hx₀.2⟩
    choose x hxI hxF using hex
    have hx_mem : ∀ n, x n ∈ Ioo a b := fun n ↦
      ⟨by linarith [(hxI n).1, min_le_left (x₀ - a) (1 / ((n : ℝ) + 1))], (hxI n).2.trans hx₀.2⟩
    have hx_tend : Tendsto x atTop (𝓝 x₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        tendsto_const_nhds
        (fun n ↦ by linarith [(hxI n).1, min_le_right (x₀ - a) (1 / ((n : ℝ) + 1))])
        fun n ↦ (hxI n).2.le
    refine hcontra_seq hx_mem hxF hx_tend fun y ↦ ?_
    by_cases hy : y ∈ Icc a b
    · rcases lt_trichotomy y x₀ with hyx | rfl | hxy
      · have hev : ∀ᶠ n in atTop, oneDimPoincareKernel ν a b (x n) y = -ν.real (Icc (x n) b) :=
          (hx_tend.eventually (lt_mem_nhds hyx)).mono fun _ hn ↦
            oneDimPoincareKernel_of_lt hy.1 hn
        rw [oneDimPoincareKernel_of_lt hy.1 hyx,
          ((htR.comp hx_tend).neg.congr' (hev.mono fun _ hn ↦ hn.symm)).eNorm.liminf_eq]
      · have htend_K := (htL.comp hx_tend).congr fun n ↦
          (oneDimPoincareKernel_of_gt (hxI n).2 hx₀.2.le).symm
        rw [htend_K.eNorm.liminf_eq, Real.eNorm_eq_ofReal measureReal_nonneg]
        exact hK_x₀_bd.trans (max_le le_rfl (ENNReal.ofReal_le_ofReal hside))
      · have htend_K := (htL.comp hx_tend).congr fun n ↦
          (oneDimPoincareKernel_of_gt ((hxI n).2.trans hxy) hy.2).symm
        rw [oneDimPoincareKernel_of_gt hxy hy.2, htend_K.eNorm.liminf_eq]
    · rw [oneDimPoincareKernel_of_notMem (Ioo_subset_Icc_self hx₀) hy, eNorm_zero]; exact zero_le
  · refine Or.inr ?_
    by_contra! hnot
    have hex : ∀ n : ℕ, ∃ x ∈ Ioo x₀ (x₀ + min (b - x₀) (1 / ((n : ℝ) + 1))), F x ≤ t :=
      fun n ↦ hnot (min (b - x₀) (1 / ((n : ℝ) + 1))) (lt_min (sub_pos.2 hx₀.2) (by positivity))
        fun z hz ↦ ⟨hx₀.1.trans hz.1,
          by linarith [hz.2, min_le_left (b - x₀) (1 / ((n : ℝ) + 1))]⟩
    choose x hxI hxF using hex
    have hx_mem : ∀ n, x n ∈ Ioo a b := fun n ↦
      ⟨hx₀.1.trans (hxI n).1, by linarith [(hxI n).2, min_le_left (b - x₀) (1 / ((n : ℝ) + 1))]⟩
    have hx_tend : Tendsto x atTop (𝓝 x₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ (hxI n).1.le)
        fun n ↦ by linarith [(hxI n).2, min_le_right (b - x₀) (1 / ((n : ℝ) + 1))]
    refine hcontra_seq hx_mem hxF hx_tend fun y ↦ ?_
    by_cases hy : y ∈ Icc a b
    · rcases lt_trichotomy y x₀ with hyx | rfl | hxy
      · have htend_K := (htR.comp hx_tend).neg.congr fun n ↦
          (oneDimPoincareKernel_of_lt hy.1 (hyx.trans (hxI n).1)).symm
        rw [oneDimPoincareKernel_of_lt hy.1 hyx, htend_K.eNorm.liminf_eq]
      · have htend_K := (htR.comp hx_tend).neg.congr fun n ↦
          (oneDimPoincareKernel_of_lt hx₀.1.le (hxI n).1).symm
        rw [htend_K.eNorm.liminf_eq, eNorm_neg, Real.eNorm_eq_ofReal measureReal_nonneg]
        exact hK_x₀_bd.trans (max_le (ENNReal.ofReal_le_ofReal hside) le_rfl)
      · have hev : ∀ᶠ n in atTop, oneDimPoincareKernel ν a b (x n) y = ν.real (Icc a (x n)) :=
          (hx_tend.eventually (gt_mem_nhds hxy)).mono fun _ hn ↦
            oneDimPoincareKernel_of_gt hn hy.2
        rw [oneDimPoincareKernel_of_gt hxy hy.2,
          ((htL.comp hx_tend).congr' (hev.mono fun _ hn ↦ hn.symm)).eNorm.liminf_eq]
    · rw [oneDimPoincareKernel_of_notMem (Ioo_subset_Icc_self hx₀) hy, eNorm_zero]; exact zero_le

/-- **Continuous-weight $p = 1$ bridge**: if `ν` is atomless and finite on `[a, b]` and `w` is
continuous and nonvanishing on `(a, b)`, then `poincareConstOne` coincides with
`poincareConstOneEss` (even without atomlessness of `μ` or finiteness of `Φ`). -/
theorem poincareConstOne_eq_poincareConstOneEss_of_continuousOn {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ}
    [NullSingletonClass (ν.restrict (Icc a b))] (hν : ν (Icc a b) ≠ ⊤)
    (hw_cont : ContinuousOn w (Ioo a b)) (hw_ne : ∀ x ∈ Ioo a b, w x ≠ 0) :
    poincareConstOne Φ μ ν w a b = poincareConstOneEss Φ μ ν w a b := by
  refine le_antisymm ?_ (poincareConstOneEss_le_poincareConstOne Φ μ ν w a b)
  rw [poincareConstOne_def, poincareConstOneEss_def]
  refine mul_le_mul_of_nonneg_left (iSup₂_le fun x₀ hx₀ ↦ ?_) zero_le
  let μ₀ : Measure ℝ := μ.restrict (Icc a b)
  let F : ℝ → ℝ≥0∞ := fun x ↦ eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀
  rcases eq_or_ne (w x₀) ⊤ with hwtop | hwt
  · simp [hwtop]
  refine le_of_forall_lt fun c hc ↦ ?_
  have hcw : c * w x₀ < F x₀ :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (hw_ne x₀ hx₀)) (Or.inl hwt)).1 hc
  obtain ⟨t, hct, htF⟩ := exists_between hcw
  obtain ⟨u, hwu, hcu_le, hu_top⟩ : ∃ u : ℝ≥0∞, w x₀ < u ∧ c * u ≤ t ∧ u < ⊤ := by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact ⟨w x₀ + 1, ENNReal.lt_add_right hwt one_ne_zero, by simp,
        ENNReal.add_lt_top.2 ⟨hwt.lt_top, ENNReal.one_lt_top⟩⟩
    · have hc_top : c ≠ ⊤ := fun hctop ↦ by
        rw [hctop, ENNReal.top_mul (hw_ne x₀ hx₀)] at hct
        exact (hct.trans htF).not_ge le_top
      have hwu' : w x₀ < t / c := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inr hwt) (Or.inr (hw_ne x₀ hx₀))]
        simpa [mul_comm] using hct
      exact ⟨t / c, hwu', ENNReal.mul_div_le, ENNReal.div_lt_top (htF.trans_le le_top).ne hc0⟩
  have hw_nhds : ∀ᶠ x in 𝓝 x₀, w x < u :=
    (hw_cont.continuousAt (isOpen_Ioo.mem_nhds hx₀)).tendsto (Iio_mem_nhds hwu)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hw_nhds
  have hcontra : ∀ (J : Set ℝ), MeasurableSet J → J ⊆ Ioo a b → J ⊆ Metric.ball x₀ δ₂ →
      0 < volume J → (∀ x ∈ J, t < F x) →
      c < essSup (fun x ↦ F x / w x) (volume.restrict (Ioo a b)) := by
    intro J hJm hJI hJB hJpos hJF
    by_contra! hlt
    have hae_le : ∀ᵐ x ∂(volume.restrict (Ioo a b)), F x / w x ≤ c :=
      (ae_le_essSup (f := fun x ↦ F x / w x)).mono fun x hx ↦ hx.trans hlt
    have hnull : (volume.restrict (Ioo a b)) J = 0 := by
      refine measure_mono_null (fun x hxJ ↦ ?_) (ae_iff.1 hae_le)
      have hwx_lt : w x < u := hball (Metric.mem_ball.1 (hJB hxJ))
      have hmul_lt : c * w x < F x := ((mul_le_mul_of_nonneg_left hwx_lt.le zero_le).trans
        hcu_le).trans_lt (hJF x hxJ)
      exact not_le.2 ((ENNReal.lt_div_iff_mul_lt (Or.inl (hw_ne x (hJI hxJ)))
        (Or.inl (hwx_lt.trans hu_top).ne)).2 hmul_lt)
    rw [Measure.restrict_apply hJm, inter_eq_self_of_subset_left hJI] at hnull
    exact hJpos.ne' hnull
  rcases one_sided_lsc_kernel_norm hΦ hx₀ hν htF with
    ⟨δ₁, hδ₁, hI₁, hF₁⟩ | ⟨δ₁, hδ₁, hI₁, hF₁⟩
  · have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    exact hcontra (Ioo (x₀ - min δ₁ δ₂) x₀) measurableSet_Ioo
      ((Ioo_subset_Ioo_left (by linarith [min_le_left δ₁ δ₂])).trans hI₁)
      (fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hx.2)]
        linarith [hx.1, min_le_right δ₁ δ₂])
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith))
      fun x hx ↦ hF₁ x ⟨by linarith [hx.1, min_le_left δ₁ δ₂], hx.2⟩
  · have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    exact hcontra (Ioo x₀ (x₀ + min δ₁ δ₂)) measurableSet_Ioo
      ((Ioo_subset_Ioo_right (by linarith [min_le_left δ₁ δ₂])).trans hI₁)
      (fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
        linarith [hx.2, min_le_right δ₁ δ₂])
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith))
      fun x hx ↦ hF₁ x ⟨hx.1, by linarith [hx.2, min_le_left δ₁ δ₂]⟩

/-- **$p = 1$ pointwise-supremum necessity for continuous weights**: combining
`poincareConstOneEss_le_of_poincare` with
`poincareConstOne_eq_poincareConstOneEss_of_continuousOn` yields
`poincareConstOne Φ μ ν w a b ≤ C`. -/
theorem poincareConstOne_le_of_poincare_of_continuousOn {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b)
    (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    [NullSingletonClass (ν.restrict (Icc a b))]
    (hw_cont : ContinuousOn w (Ioo a b)) (hw_ne : ∀ x ∈ Ioo a b, w x ≠ 0) {C : ℝ≥0∞}
    (hpoinc : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) 1 ((volume.restrict (Ioo a b)).withDensity w)) :
    poincareConstOne Φ μ ν w a b ≤ C := by
  rw [poincareConstOne_eq_poincareConstOneEss_of_continuousOn hΦ hν hw_cont hw_ne]
  exact poincareConstOneEss_le_of_poincare hΦ hab hμ hν0 hν
    (hw_cont.aemeasurable measurableSet_Ioo) hpoinc

end ContinuousBridge

section PoincareGtOneNecessity

private lemma rpow_p_mul_le_mul_test {p : ℝ} (hp : 1 < p) (n : ℕ) (m v : ℝ≥0∞) :
    let r : ℝ := 1 / (p - 1)
    min (n : ℝ≥0∞) (m ^ r * v ^ (-r)) ^ p * v ≤
      min (n : ℝ≥0∞) (m ^ r * v ^ (-r)) * m := by
  intro r
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hr_pos : 0 < r := one_div_pos.2 hp1
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rcases eq_or_ne v ⊤ with rfl | hvtop
  · rw [ENNReal.top_rpow_of_neg (neg_lt_zero.2 hr_pos), mul_zero, min_zero,
      ENNReal.zero_rpow_of_pos hp0, zero_mul, zero_mul]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ENNReal.zero_rpow_of_pos hr_pos, zero_mul, min_zero,
      ENNReal.zero_rpow_of_pos hp0, zero_mul, zero_mul]
  rcases eq_or_ne m ⊤ with rfl | hmtop
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [ENNReal.zero_rpow_of_pos hp0]
    · have hvr_pos : 0 < v ^ (-r) := ENNReal.rpow_pos (pos_iff_ne_zero.2 hv0) hvtop
      rw [ENNReal.top_rpow_of_pos hr_pos, ENNReal.top_mul hvr_pos.ne', min_eq_left le_top,
        ENNReal.mul_top (Nat.cast_ne_zero.2 hn0)]
      exact le_top
  set u := min (n : ℝ≥0∞) (m ^ r * v ^ (-r))
  have hup : u ^ p = u * u ^ (p - 1) := by
    conv_lhs =>
      rw [show p = 1 + (p - 1) by ring, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le,
        ENNReal.rpow_one]
  have hpow : u ^ (p - 1) ≤ m * v⁻¹ := by
    calc u ^ (p - 1)
        ≤ (m ^ r * v ^ (-r)) ^ (p - 1) := ENNReal.rpow_le_rpow (min_le_right _ _) hp1.le
      _ = m ^ (r * (p - 1)) * v ^ (-r * (p - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      _ = m * v⁻¹ := by
          have hr1 : r * (p - 1) = 1 := by simp [r, hp1.ne']
          rw [hr1, show -r * (p - 1) = -1 by linarith, ENNReal.rpow_one, ENNReal.rpow_neg_one]
  calc u ^ p * v
      = u * u ^ (p - 1) * v := by rw [hup]
    _ ≤ u * (m * v⁻¹) * v := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow zero_le) zero_le
    _ = u * m * (v⁻¹ * v) := by ring
    _ = u * m := by rw [ENNReal.inv_mul_cancel hv0 hvtop, mul_one]

private lemma iSup_min_rpow_mul {p : ℝ} (hp : 1 < p) (m v : ℝ≥0∞) :
    let r : ℝ := 1 / (p - 1)
    ⨆ n : ℕ, min (n : ℝ≥0∞) (m ^ r * v ^ (-r)) * m =
      m ^ (p / (p - 1)) * v ^ (1 - p / (p - 1)) := by
  intro r
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hr_pos : 0 < r := one_div_pos.2 hp1
  have hq : p / (p - 1) = r + 1 := by simp only [r]; field_simp [hp1.ne']; ring
  have h1q : 1 - p / (p - 1) = -r := by simp only [r]; field_simp [hp1.ne']; ring
  rw [h1q, hq]
  have htop_nat : (⨆ n : ℕ, (n : ℝ≥0∞)) = ⊤ := ENNReal.eq_top_of_forall_nnreal_le fun k ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge k
    exact (ENNReal.coe_le_coe.2 hN).trans (by exact_mod_cast le_iSup (fun n : ℕ ↦ (n : ℝ≥0∞)) N)
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [ENNReal.zero_rpow_of_pos (add_pos hr_pos zero_lt_one)]
  rcases eq_or_ne v ⊤ with rfl | hvtop
  · simp [ENNReal.top_rpow_of_neg (neg_lt_zero.2 hr_pos)]
  rcases eq_or_ne v 0 with rfl | hv0
  · have hm_pos : ∀ s : ℝ, 0 < s → 0 < m ^ s := fun s hs ↦ by
      rcases eq_or_ne m ⊤ with rfl | hmtop
      · simp [ENNReal.top_rpow_of_pos hs]
      · exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hm0) hmtop
    rw [ENNReal.zero_rpow_of_neg (neg_lt_zero.2 hr_pos), ENNReal.mul_top (hm_pos r hr_pos).ne',
      ENNReal.mul_top (hm_pos (r + 1) (add_pos hr_pos zero_lt_one)).ne']
    simp_rw [min_top_right]
    rw [← ENNReal.iSup_mul, htop_nat, ENNReal.top_mul hm0]
  rcases eq_or_ne m ⊤ with rfl | hmtop
  · have hvr_pos : 0 < v ^ (-r) := ENNReal.rpow_pos (pos_iff_ne_zero.2 hv0) hvtop
    rw [ENNReal.top_rpow_of_pos hr_pos, ENNReal.top_mul hvr_pos.ne',
      ENNReal.top_rpow_of_pos (add_pos hr_pos zero_lt_one), ENNReal.top_mul hvr_pos.ne']
    simp_rw [min_top_right]
    rw [← ENNReal.iSup_mul, htop_nat, ENNReal.top_mul ENNReal.top_ne_zero]
  set A := m ^ r * v ^ (-r)
  have hA_top : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr_pos.le hmtop) (by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (pos_iff_ne_zero.2 hv0) hvtop).ne')
  have hAm_eq : A * m = m ^ (r + 1) * v ^ (-r) := by
    rw [ENNReal.rpow_add _ _ hm0 hmtop, ENNReal.rpow_one]; ring
  rw [← hAm_eq]
  refine le_antisymm (iSup_le fun n ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge A.toNNReal
  have hAN : A ≤ (N : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hA_top, ← ENNReal.coe_natCast, ENNReal.coe_le_coe]; exact hN
  exact (by rw [min_eq_right hAN] : A * m = min (N : ℝ≥0∞) A * m).le.trans
    (le_iSup (fun n : ℕ ↦ min (n : ℝ≥0∞) A * m) N)

private lemma rpow_inv_iSup_of_pos {f : ℕ → ℝ≥0∞} {q : ℝ} (hq : 0 < q) :
    (⨆ n, f n) ^ (1 / q) = ⨆ n, f n ^ (1 / q) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.rpow_le_rpow (le_iSup _ n) (by positivity))
  set L := ⨆ n, f n ^ (1 / q)
  have hsup : ⨆ n, f n ≤ L ^ q := iSup_le fun n ↦ by
    simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow (le_iSup (fun n ↦ f n ^ (1 / q)) n) hq.le
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow hsup (by positivity : 0 ≤ 1 / q)

/-- **Left Muckenhoupt–Hardy necessity for `p > 1`**: the one-dimensional weighted
Orlicz–Poincaré inequality on `[a, b]` with constant `C` bounds
`poincareTildeLeftConst Φ μ ν w p a b ≤ C`. -/
theorem poincareTildeLeftConst_le_of_poincare {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {p : ℝ} (hp : 1 < p) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (_hab : a < b)
    (_hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b))) {C : ℝ≥0∞}
    (hpoinc : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w)) :
    poincareTildeLeftConst Φ μ ν w p a b ≤ C := by
  rcases eq_or_ne C ⊤ with rfl | hC
  · exact le_top
  let volab : Measure ℝ := volume.restrict (Ioo a b)
  let w' : ℝ → ℝ≥0∞ := hw_meas.mk w
  have hw'_meas : Measurable w' := hw_meas.measurable_mk
  have hw_ae : w =ᵐ[volab] w' := hw_meas.ae_eq_mk
  have hwd_eq : volab.withDensity w = volab.withDensity w' := withDensity_congr_ae hw_ae
  have hpoinc' : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) (ENNReal.ofReal p) (volab.withDensity w') := fun K f hf ↦ by
    simpa only [← hwd_eq] using hpoinc K f hf
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  let r : ℝ := 1 / (p - 1)
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hq_inv : 1 / p + 1 / q = 1 := by simp only [q]; field_simp [hp0.ne', hp1.ne']; ring
  have hν_cc_meas : Measurable (fun t : ℝ ↦ ν (Icc a t)) :=
    Monotone.measurable fun _ _ hxy ↦ measure_mono (Icc_subset_Icc_right hxy)
  let u : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ min (n : ℝ≥0∞) (ν (Icc a t) ^ r * w' t ^ (-r))
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦
    measurable_const.min ((hν_cc_meas.pow_const r).mul (hw'_meas.pow_const (-r)))
  have hu_le_n : ∀ n t, u n t ≤ (n : ℝ≥0∞) := fun n t ↦ min_le_left _ _
  have hu_mono : ∀ t, Monotone (fun n ↦ u n t) := fun t _ _ hmn ↦
    min_le_min (Nat.cast_le.2 hmn) le_rfl
  rw [poincareTildeLeftConst_def, ENNReal.inv_mul_le_iff hν0.ne' hν]
  refine iSup₂_le fun x hx ↦ ?_
  rcases eq_or_ne (μ (Icc x b)) 0 with hμx0 | hμx0
  · simp [hμx0, youngInvENN_top hΦ.lt_top]
  have hvol_ax_fin : volume (Ioo a x) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hw_ae_ax : w =ᵐ[volume.restrict (Ioo a x)] w' :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2.le) le_rfl) hw_ae
  have hν_sing_ax : ∀ᵐ t ∂(volume.restrict (Ioo a x)), ν {t} = 0 :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2.le) le_rfl)
      (ae_measure_singleton_zero_of_ne_top ν hν)
  let ν₀ : Measure ℝ := ν.restrict (Icc a b)
  have : IsFiniteMeasure ν₀ := ⟨by simpa [ν₀] using hν.lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a x)) := ⟨by simp⟩
  let In : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ t in Ioo a x, u n t * ν (Icc a t)
  have hstep_n : ∀ n : ℕ,
      (youngInvENN Φ (μ (Icc x b))⁻¹)⁻¹ * In n ^ (1 / q) ≤ ν (Icc a b) * C := fun n ↦ by
    let g : ℝ → ℝ := (Ioo a x).indicator (fun t ↦ (u n t).toReal)
    let f : ℝ → ℝ := fun y ↦ ∫ t in a..y, g t
    have hu_toReal : ∀ t, ‖(u n t).toReal‖ ≤ (n : ℝ) := fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      simpa only [ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (hu_le_n n t)
    have hg_bd : ∀ t, ‖g t‖ ≤ (n : ℝ) := fun t ↦ by
      by_cases ht : t ∈ Ioo a x
      · simpa [g, ht] using hu_toReal t
      · simp [g, ht, Nat.cast_nonneg]
    have hg_int : Integrable g volume :=
      integrable_indicator_bound measurableSet_Ioo hvol_ax_fin
        (ENNReal.measurable_toReal.comp (hu_meas n)) (n : ℝ) fun t _ ↦ hu_toReal t
    have hf_lip : LipschitzWith (n : ℝ≥0) f := by
      simpa only [one_mul, Real.toNNReal_natCast] using
        lipschitzWith_const_mul_intervalIntegral hg_int zero_le_one (Nat.cast_nonneg n) hg_bd a
    have hIn_lt_top : In n < ⊤ := by
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul' (hu_le_n n t)
        (measure_mono (Icc_subset_Icc_right (ht.2.le.trans hx.2.le)))).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hν.lt_top)
        hvol_ax_fin.lt_top
    have heLp_le : eLpNorm (deriv f) (ENNReal.ofReal p) (volab.withDensity w') ≤
        In n ^ (1 / p) := by
      have hderiv_wd : deriv f =ᵐ[volab.withDensity w'] g :=
        (withDensity_absolutelyContinuous volab w').ae_eq (ae_restrict_of_ae
          ((LocallyIntegrable.ae_hasDerivAt_integral hg_int.locallyIntegrable).mono
            fun t ht ↦ (ht a).deriv))
      have hg_meas : Measurable g :=
        (ENNReal.measurable_toReal.comp (hu_meas n)).indicator measurableSet_Ioo
      rw [eLpNorm_congr_ae hderiv_wd, eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := g)
          (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le,
        lintegral_withDensity_eq_lintegral_mul₀ hw'_meas.aemeasurable
          (hg_meas.eNorm.pow_const p).aemeasurable]
      have hfn : ∀ t, (w' * fun s ↦ ‖g s‖ₑ ^ p) t =
          (Ioo a x).indicator (fun t ↦ u n t ^ p * w' t) t := fun t ↦ by
        change w' t * ‖g t‖ₑ ^ p = _
        by_cases ht : t ∈ Ioo a x
        · have hun_top : u n t ≠ ⊤ := ((hu_le_n n t).trans_lt (ENNReal.natCast_lt_top n)).ne
          simp only [g, indicator_of_mem ht, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hun_top, mul_comm (w' t)]
        · simp [g, ht, ENNReal.zero_rpow_of_pos hp0]
      rw [lintegral_congr hfn, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hx.2.le)]
      exact ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioo fun t _ ↦
        rpow_p_mul_le_mul_test hp n (ν (Icc a t)) (w' t)) (by positivity)
    set M : ℝ := ∫ t in Ioo a x, (u n t).toReal
    have hf_const : ∀ y ∈ Icc x b, f y = M := fun y hy ↦ by
      rw [show f y = ∫ t in a..y, g t from rfl,
        intervalIntegral.integral_of_le (hx.1.le.trans hy.1),
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hy.1))]
    have hu_intOn : IntegrableOn (fun t ↦ (u n t).toReal) (Ioo a x) volume :=
      (integrable_indicator_iff measurableSet_Ioo).1 hg_int
    have hM_sub : ∀ z ∈ Icc a b,
        M - f z = ∫ t in Ioo a x, (Ioi z).indicator (fun t ↦ (u n t).toReal) t := fun z hz ↦ by
      have hset : Ioc a z ∩ Ioo a x = Ioo a x ∩ Iic z := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioc, mem_Iic]; tauto
      have hf_z : f z = ∫ t in Ioo a x ∩ Iic z, (u n t).toReal := by
        rw [show f z = ∫ t in a..z, g t from rfl, intervalIntegral.integral_of_le hz.1,
          setIntegral_indicator measurableSet_Ioo, hset]
      have hunion : Ioo a x = (Ioo a x ∩ Iic z) ∪ (Ioo a x ∩ Ioi z) := by
        ext t; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
        have := le_or_gt t z; tauto
      have hadd : M = (∫ t in Ioo a x ∩ Iic z, (u n t).toReal) +
          ∫ t in Ioo a x ∩ Ioi z, (u n t).toReal := by
        rw [show M = ∫ t in (Ioo a x ∩ Iic z) ∪ (Ioo a x ∩ Ioi z), (u n t).toReal from by
          rw [← hunion]]
        exact setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2.not_ge h1.2)
          (measurableSet_Ioo.inter measurableSet_Ioi)
          (hu_intOn.mono_set inter_subset_left) (hu_intOn.mono_set inter_subset_left)
      rw [hadd, hf_z, add_sub_cancel_left, setIntegral_indicator measurableSet_Ioi]
    have hsub_nn : ∀ z ∈ Icc a b, 0 ≤ M - f z := fun z hz ↦ by
      rw [hM_sub z hz]
      exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    have hf_int_ν : Integrable f ν₀ := by
      refine (integrable_const M).mono' hf_lip.continuous.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      have hf_nn : 0 ≤ f z := intervalIntegral.integral_nonneg hz.1 fun t _ ↦
        indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) t
      rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]; linarith [hsub_nn z hz]
    have hsub_int_ν : Integrable (fun z ↦ M - f z) ν₀ := (integrable_const M).sub hf_int_ν
    have hK_nn : 0 ≤ ∫ z in Icc a b, (M - f z) ∂ν := setIntegral_nonneg measurableSet_Icc hsub_nn
    have hK_eq : ENNReal.ofReal (∫ z in Icc a b, (M - f z) ∂ν) = In n := by
      change ENNReal.ofReal (∫ z, (M - f z) ∂ν₀) = _
      rw [ofReal_integral_eq_lintegral_ofReal hsub_int_ν
        ((ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ hsub_nn z hz)]
      have hinner : ∀ᵐ z ∂ν₀,
          ENNReal.ofReal (M - f z) = ∫⁻ t in Ioo a x, (Ioi z).indicator (fun t ↦ u n t) t := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        rw [hM_sub z hz,
          ofReal_integral_eq_lintegral_ofReal (hu_intOn.indicator measurableSet_Ioi)
            (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Ioi z
        · simp [ht, ENNReal.ofReal_toReal ((hu_le_n n t).trans_lt (ENNReal.natCast_lt_top n)).ne]
        · simp [ht]
      have hprod_meas : Measurable
          (Function.uncurry fun z t ↦ (Ioi z).indicator (fun t ↦ u n t) t) := by
        rw [show (Function.uncurry fun z t ↦ (Ioi z).indicator (fun t ↦ u n t) t) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ u n p.2) from by
          ext ⟨z, t⟩; by_cases h : z < t <;> simp [h]]
        exact ((hu_meas n).comp measurable_snd).indicator
          (isOpen_lt continuous_fst continuous_snd).measurableSet
      rw [lintegral_congr_ae hinner, lintegral_lintegral_swap hprod_meas.aemeasurable]
      simp_rw [fun t ↦ show (∫⁻ z, (Ioi z).indicator (fun s ↦ u n s) t ∂ν₀) =
          u n t * ν (Iio t ∩ Icc a b) from by
        rw [show (fun z ↦ (Ioi z).indicator (fun s ↦ u n s) t) =
            (Iio t).indicator (fun _ ↦ u n t) from by ext z; by_cases h : z < t <;> simp [h],
          lintegral_indicator measurableSet_Iio, setLIntegral_const,
          Measure.restrict_apply measurableSet_Iio]]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hν_sing_ax] with t ht hνt
      have hIio : Iio t ∩ Icc a b = Ico a t := by
        ext z; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨hzt, haz, _⟩ ↦ ⟨haz, hzt⟩,
          fun ⟨haz, hzt⟩ ↦ ⟨hzt, haz, (hzt.trans (ht.2.trans hx.2)).le⟩⟩
      have hd : Disjoint (Ico a t) {t} :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.ne (mem_singleton_iff.1 h2)
      rw [hIio, ← Ico_union_right ht.1.le, measure_union hd (measurableSet_singleton t), hνt,
        add_zero]
    have hK_split : ∫ z in Icc a b, (M - f z) ∂ν =
        ν.real (Icc a b) * M - ∫ z in Icc a b, f z ∂ν := by
      simpa [ν₀, smul_eq_mul, measureReal_def] using integral_sub (integrable_const M) hf_int_ν
    have hν_pos_real : ν.real (Icc a b) ≠ 0 := (ENNReal.toReal_pos hν0.ne' hν).ne'
    have hdiff_eq : ∀ y ∈ Icc x b,
        f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν =
          (ν.real (Icc a b))⁻¹ * (In n).toReal := fun y hy ↦ by
      have hK_val : ∫ z in Icc a b, (M - f z) ∂ν = (In n).toReal := by
        rw [← hK_eq, ENNReal.toReal_ofReal hK_nn]
      rw [hf_const y hy]; field_simp [hν_pos_real]; linarith [hK_val, hK_split]
    have hnorm_le : eLuxemburgNorm Φ
        ((Icc x b).indicator (fun _ ↦ (ν.real (Icc a b))⁻¹ * (In n).toReal))
        (μ.restrict (Icc a b)) ≤
        eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
          (μ.restrict (Icc a b)) :=
      eLuxemburgNorm_mono_ae hΦ.isYoungFunction.monotone (Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Icc x b
        · rw [indicator_of_mem hy, hdiff_eq y hy]
        · rw [indicator_of_notMem hy, nnNorm_zero]; exact zero_le)
    have hnorm_lhs : eLuxemburgNorm Φ
        ((Icc x b).indicator (fun _ ↦ (ν.real (Icc a b))⁻¹ * (In n).toReal))
        (μ.restrict (Icc a b)) =
        (ν (Icc a b))⁻¹ * In n * (youngInvENN Φ (μ (Icc x b))⁻¹)⁻¹ := by
      have hfn : (Icc x b).indicator (fun _ ↦ (ν.real (Icc a b))⁻¹ * (In n).toReal) =
          ((ν.real (Icc a b))⁻¹ * (In n).toReal) • (Icc x b).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : y ∈ Icc x b <;> simp [hy]
      have hμ_sub : (μ.restrict (Icc a b)) (Icc x b) = μ (Icc x b) := by
        rw [Measure.restrict_apply measurableSet_Icc,
          inter_eq_self_of_subset_left (Icc_subset_Icc_left hx.1.le)]
      rw [hfn, eLuxemburgNorm_const_smul hΦ.isYoungFunction,
        eLuxemburgNorm_indicator_const_one hΦ measurableSet_Icc, hμ_sub]
      congr 1
      rw [measureReal_def, Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hν0.ne' hν),
        ENNReal.ofReal_toReal hν, ENNReal.ofReal_toReal hIn_lt_top.ne]
    have hcomb' : (youngInvENN Φ (μ (Icc x b))⁻¹)⁻¹ * In n ≤
        (ν (Icc a b) * C) * In n ^ (1 / p) := by
      have hle := hnorm_le.trans
        ((hpoinc' _ f hf_lip).trans (mul_le_mul_of_nonneg_left heLp_le zero_le))
      rw [hnorm_lhs] at hle
      rw [mul_assoc (ν (Icc a b)), ← ENNReal.inv_mul_le_iff hν0.ne' hν]
      simpa only [mul_comm (In n), mul_assoc] using hle
    rcases eq_or_ne (In n) 0 with hIn0 | hIn0
    · rw [hIn0, one_div, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0), mul_zero]; exact zero_le
    · have hsplit : In n = In n ^ (1 / q) * In n ^ (1 / p) := by
        rw [← ENNReal.rpow_add _ _ hIn0 hIn_lt_top.ne, add_comm (1 / q), hq_inv, ENNReal.rpow_one]
      nth_rw 1 [hsplit] at hcomb'
      rw [← mul_assoc] at hcomb'
      exact (ENNReal.mul_le_mul_iff_left
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hIn0) hIn_lt_top.ne).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hIn_lt_top.ne)).1 hcomb'
  have hsup_le : (youngInvENN Φ (μ (Icc x b))⁻¹)⁻¹ * (⨆ n, In n ^ (1 / q)) ≤
      ν (Icc a b) * C := by
    rw [ENNReal.mul_iSup]; exact iSup_le hstep_n
  have hIn_sup : ⨆ n, In n = ∫⁻ t in Ioo a x, ν (Icc a t) ^ q * w t ^ (1 - q) := by
    have hmeas_n : ∀ n, Measurable (fun t ↦ u n t * ν (Icc a t)) := fun n ↦
      (hu_meas n).mul hν_cc_meas
    have hmono_n : Monotone (fun n t ↦ u n t * ν (Icc a t)) := fun _ _ hmn t ↦
      mul_le_mul_of_nonneg_right (hu_mono t hmn) zero_le
    dsimp only [In]
    rw [← lintegral_iSup hmeas_n hmono_n,
      show (fun t ↦ ⨆ n, u n t * ν (Icc a t)) = fun t ↦ ν (Icc a t) ^ q * w' t ^ (1 - q) from
        funext fun t ↦ iSup_min_rpow_mul hp (ν (Icc a t)) (w' t)]
    exact lintegral_congr_ae (hw_ae_ax.symm.mono fun t ht ↦ by simp [ht])
  rwa [← rpow_inv_iSup_of_pos hq0, hIn_sup] at hsup_le

/-- **Right Muckenhoupt–Hardy necessity for `p > 1`**: obtained directly from
`poincareTildeLeftConst_le_of_poincare` via reflection `t ↦ a + b - t` and
`poincareTildeRightConst_reflect`. -/
theorem poincareTildeRightConst_le_of_poincare {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {p : ℝ} (hp : 1 < p) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b)
    (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b))) {C : ℝ≥0∞}
    (hpoinc : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w)) :
    poincareTildeRightConst Φ μ ν w p a b ≤ C := by
  let σ : ℝ → ℝ := fun t ↦ a + b - t
  have hm : Measurable σ := measurable_const.sub measurable_id
  have hσ_invol : ∀ t, σ (σ t) = t := fun t ↦ sub_sub_cancel (a + b) t
  have hσ_pre_Icc : σ ⁻¹' Icc a b = Icc a b := by
    ext t; simp only [mem_preimage, mem_Icc, σ]
    constructor <;> intro h <;> constructor <;> linarith
  have hσ_pre_Ioo : σ ⁻¹' Ioo a b = Ioo a b := by
    ext t; simp only [mem_preimage, mem_Ioo, σ]
    constructor <;> intro h <;> constructor <;> linarith
  have hvol_map : (volume.restrict (Ioo a b)).map σ = volume.restrict (Ioo a b) := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
    nth_rw 1 [← hσ_pre_Ioo]; rw [← preimage_inter]
    exact (volume.measurePreserving_sub_left (a + b)).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet
  have hw_ref_meas : AEMeasurable (fun t ↦ w (σ t)) (volume.restrict (Ioo a b)) :=
    hw_meas.comp_quasiMeasurePreserving (MeasurePreserving.mk hm hvol_map).quasiMeasurePreserving
  have hpoinc_ref : ∀ (K : ℝ≥0) (g : ℝ → ℝ), LipschitzWith K g →
      eLuxemburgNorm Φ
          (fun y ↦ g y - ((ν.map σ).real (Icc a b))⁻¹ * ∫ z in Icc a b, g z ∂(ν.map σ))
          ((μ.map σ).restrict (Icc a b)) ≤
        C * eLpNorm (deriv g) (ENNReal.ofReal p)
          ((volume.restrict (Ioo a b)).withDensity (fun t ↦ w (σ t))) := by
    intro K g hg
    let f : ℝ → ℝ := fun y ↦ g (σ y)
    have hσ_lip : LipschitzWith 1 σ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [σ, Real.dist_eq, NNReal.coe_one, one_mul]
      rw [show a + b - x - (a + b - y) = -(x - y) by ring, abs_neg]
    have hf_lip : LipschitzWith K f := by
      change LipschitzWith K (g ∘ σ); simpa only [mul_one] using hg.comp hσ_lip
    have hν_real_eq : (ν.map σ).real (Icc a b) = ν.real (Icc a b) := by
      rw [measureReal_def, Measure.map_apply hm measurableSet_Icc, hσ_pre_Icc, measureReal_def]
    have hint_eq : ∫ z in Icc a b, g z ∂(ν.map σ) = ∫ z in Icc a b, f z ∂ν := by
      rw [setIntegral_map measurableSet_Icc hg.continuous.aestronglyMeasurable hm.aemeasurable,
        hσ_pre_Icc]
    have hμ_res : (μ.map σ).restrict (Icc a b) = (μ.restrict (Icc a b)).map σ := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.map_apply hm (hs.inter measurableSet_Icc),
        Measure.map_apply hm hs, Measure.restrict_apply (hm hs), preimage_inter, hσ_pre_Icc]
    set c : ℝ := (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν
    have hlhs_eq : eLuxemburgNorm Φ (fun y ↦ g y - c) ((μ.map σ).restrict (Icc a b)) =
        eLuxemburgNorm Φ (fun y ↦ f y - c) (μ.restrict (Icc a b)) := by
      rw [hμ_res, eLuxemburgNorm_def, eLuxemburgNorm_def]
      have hlint : ∀ k : ℝ≥0, ∫⁻ y, Φ (‖g y - c‖₊ / k) ∂((μ.restrict (Icc a b)).map σ) =
          ∫⁻ z, Φ (‖f z - c‖₊ / k) ∂(μ.restrict (Icc a b)) := fun k ↦
        lintegral_map' (hΦ.isYoungFunction.measurable.comp
          ((hg.continuous.sub continuous_const).measurable.nnNorm.div_const k)).aemeasurable
          hm.aemeasurable
      simp_rw [hlint]
    have hσ_hasDeriv : ∀ t, HasDerivAt σ (-1) t := fun t ↦ by
      rw [hasDerivAt_iff_tendsto]
      have h1 : (fun x' ↦ ‖x' - t‖⁻¹ * ‖σ x' - σ t - (x' - t) • (-1)‖) = fun _ ↦ 0 :=
        funext fun x' ↦ by
          rw [show σ x' - σ t - (x' - t) • (-1) = 0 by simp [σ], norm_zero, mul_zero]
      rw [h1]
      exact tendsto_const_nhds
    have hderiv_eq : ∀ t, ‖deriv f t‖ₑ = ‖deriv g (σ t)‖ₑ := fun t ↦ by
      by_cases hd : DifferentiableAt ℝ g (σ t)
      · rw [show f = g ∘ σ from rfl, (hd.hasDerivAt.comp t (hσ_hasDeriv t)).deriv,
          mul_neg_one, eNorm_neg]
      · have hnot : ¬ DifferentiableAt ℝ f t := fun hfd ↦ by
          have hfd' : DifferentiableAt ℝ f (σ (σ t)) := by simpa [hσ_invol] using hfd
          have heq : f ∘ σ = g := funext fun u ↦ by simp [f, hσ_invol]
          exact hd (heq ▸ hfd'.comp (σ t) (hσ_hasDeriv (σ t)).differentiableAt)
        rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hd]
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hrhs_eq :
        eLpNorm (deriv g) (ENNReal.ofReal p)
          ((volume.restrict (Ioo a b)).withDensity (fun t ↦ w (σ t))) =
        eLpNorm (deriv f) (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top (aestronglyMeasurable_deriv g _),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top (aestronglyMeasurable_deriv f _),
        ENNReal.toReal_ofReal hp0.le,
        lintegral_withDensity_eq_lintegral_mul₀ hw_ref_meas
          ((measurable_deriv g).eNorm.pow_const p).aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀ hw_meas
          ((measurable_deriv f).eNorm.pow_const p).aemeasurable]
      congr 1
      calc ∫⁻ y, ((fun t ↦ w (σ t)) * fun t ↦ ‖deriv g t‖ₑ ^ p) y ∂(volume.restrict (Ioo a b))
          = ∫⁻ y, w (σ y) * ‖deriv g y‖ₑ ^ p ∂((volume.restrict (Ioo a b)).map σ) := by
            rw [hvol_map]; rfl
        _ = ∫⁻ t, w (σ (σ t)) * ‖deriv g (σ t)‖ₑ ^ p ∂(volume.restrict (Ioo a b)) := by
            refine lintegral_map' ?_ hm.aemeasurable
            rw [hvol_map]
            exact hw_ref_meas.mul ((measurable_deriv g).eNorm.pow_const p).aemeasurable
        _ = ∫⁻ t, (w * fun s ↦ ‖deriv f s‖ₑ ^ p) t ∂(volume.restrict (Ioo a b)) :=
            lintegral_congr fun t ↦ by
              change w (σ (σ t)) * ‖deriv g (σ t)‖ₑ ^ p = w t * ‖deriv f t‖ₑ ^ p
              rw [hσ_invol, hderiv_eq]
    rw [hν_real_eq, hint_eq]
    change eLuxemburgNorm Φ (fun y ↦ g y - c) ((μ.map σ).restrict (Icc a b)) ≤ _
    rw [hlhs_eq, hrhs_eq]
    exact hpoinc K f hf_lip
  rw [poincareTildeRightConst_reflect]
  exact poincareTildeLeftConst_le_of_poincare hΦ hp hab
    (by rw [Measure.map_apply hm measurableSet_Icc, hσ_pre_Icc]; exact hμ)
    (by rw [Measure.map_apply hm measurableSet_Icc, hσ_pre_Icc]; exact hν0)
    (by rw [Measure.map_apply hm measurableSet_Icc, hσ_pre_Icc]; exact hν)
    hw_ref_meas hpoinc_ref

/-- **Two-sided $p > 1$ weighted Orlicz–Poincaré necessity** (Korobenko–Milshstein–Yong): if the
`(Φ, p)`-Poincaré inequality holds on `[a, b]` for all globally Lipschitz functions with constant
`C`, then `poincareTildeConst Φ μ ν w p a b ≤ 2 * C`. -/
theorem poincareTildeConst_le_of_poincare {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {p : ℝ} (hp : 1 < p) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b)
    (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b))) {C : ℝ≥0∞}
    (hpoinc : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w)) :
    poincareTildeConst Φ μ ν w p a b ≤ 2 * C := by
  rw [poincareTildeConst_of_one_lt hp, two_mul]
  exact add_le_add
    (poincareTildeLeftConst_le_of_poincare hΦ hp hab hμ hν0 hν hw_meas hpoinc)
    (poincareTildeRightConst_le_of_poincare hΦ hp hab hμ hν0 hν hw_meas hpoinc)

/-- **Finiteness of $\widetilde{K}_{p, \Phi}$ for `1 < p`**: if the weighted Orlicz–Poincaré
inequality holds with finite constant `C ≠ ⊤`, then `poincareTildeConst Φ μ ν w p a b < ⊤`. -/
theorem poincareTildeConst_lt_top_of_one_lt {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {p : ℝ} (hp : 1 < p) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b)
    (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b))) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hpoinc : ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
      eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
        C * eLpNorm (deriv f) (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w)) :
    poincareTildeConst Φ μ ν w p a b < ⊤ :=
  (poincareTildeConst_le_of_poincare hΦ hp hab hμ hν0 hν hw_meas hpoinc).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hC.lt_top)

end PoincareGtOneNecessity

end MeasureTheory
