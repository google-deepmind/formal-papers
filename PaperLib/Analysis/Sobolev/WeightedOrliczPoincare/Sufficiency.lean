module

public import PaperLib.Analysis.Sobolev.WeightedOrliczPoincare.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Sufficiency for One-Dimensional Weighted Orlicz–Poincaré Inequalities

This module establishes the sufficiency direction of the one-dimensional weighted Orlicz–Poincaré
inequality on bounded closed intervals `[a, b] ⊂ ℝ` for Borel measures `μ`, `ν`, weight density
`w : ℝ → ℝ≥0∞`, Young profile `Φ : ℝ≥0 → ℝ≥0∞`, and exponent `1 ≤ p`:

1. **Kernel integral representation**:
   `MeasureTheory.sub_setAverage_eq_integral_oneDimPoincareKernel` expresses
   `f y - (ν [a, b])⁻¹ ∫_{[a, b]} f dν` as the integral against
   `oneDimPoincareKernel ν a b · y` of `f'` via Fubini's theorem.
2. **$p = 1$ weighted Orlicz–Poincaré sufficiency**: `MeasureTheory.poincare_one_of_constOneEss`
   and `MeasureTheory.poincare_one` deduce the sharp `L^Φ(μ|[a,b])` bound from the constant-one
   generalized Minkowski integral inequality.
3. **AC-free Tonelli $V^{-1/2}$ lemma**: `MeasureTheory.lintegral_measure_Icc_rpow_neg_half_le`
   and `MeasureTheory.lintegral_measure_Ioo_rpow_neg_half_le` prove the fundamental `V^{-1/2}`
   integrability bound for arbitrary finite Borel measures (and atomless `Ioo` variants) without
   absolute continuity hypotheses.
4. **$p > 1$ and unified weighted Orlicz–Poincaré sufficiency**:
   `MeasureTheory.poincare_of_one_lt`, `MeasureTheory.poincare_of_one_le`,
   `MeasureTheory.poincare_of_one_le_lipschitzOn`, and
   `MeasureTheory.convexOn_powerYoung_rpow_inv` prove the two-sided Muckenhoupt–Hardy estimate
   when `Φ` is invertible, submultiplicative, and `t ↦ Φ(t^{1/p})` is convex on `[0, ∞)`.

## Main declarations

* `MeasureTheory.sub_setAverage_eq_integral_oneDimPoincareKernel`.
* `MeasureTheory.poincare_one_of_constOneEss`, `MeasureTheory.poincare_one`.
* `MeasureTheory.lintegral_measure_Icc_rpow_neg_half_le`,
  `MeasureTheory.lintegral_measure_Ioo_rpow_neg_half_le`.
* `MeasureTheory.poincare_of_one_lt`, `MeasureTheory.poincare_of_one_le`,
  `MeasureTheory.poincare_of_one_le_lipschitzOn`,
  `MeasureTheory.convexOn_powerYoung_rpow_inv`.

## References

* Lucas Yong, *Weighted Orlicz-Poincaré inequalities in product spaces*, arXiv:2409.19102 (2025)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section KernelRepresentation

private lemma integrableOn_of_ftc {a b : ℝ} (hab : a < b) {ν : Measure ℝ}
    (hν : ν (Icc a b) ≠ ⊤) {f f' : ℝ → ℝ} (hf_int : IntervalIntegrable f' volume a b)
    (hf_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t) :
    IntegrableOn f (Icc a b) ν := by
  let μν : Measure ℝ := ν.restrict (Icc a b)
  have _ : IsFiniteMeasure μν := ⟨by simpa [μν, Measure.restrict_apply_univ] using hν.lt_top⟩
  let g : ℝ → ℝ := fun z ↦ f a + ∫ t in a..z, f' t
  have hcont_g : ContinuousOn g (Icc a b) := continuousOn_const.add <| by
    rw [← uIcc_of_le hab.le]
    exact (hf_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g
  have hg_int : Integrable g μν :=
    Integrable.of_bound (hcont_g.aestronglyMeasurable measurableSet_Icc) C <|
      (ae_restrict_mem measurableSet_Icc).mono hC
  refine hg_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  simp only [g]; linarith [hf_ftc z hz]

private lemma measurable_kernelSign (a b y : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      (Icc p.2 b).indicator (fun _ ↦ (1 : ℝ)) y * (Icc a p.2).indicator (fun _ ↦ 1) p.1 -
        (Icc a p.2).indicator (fun _ ↦ 1) y * (Icc p.2 b).indicator (fun _ ↦ 1) p.1) := by
  have hInd : ∀ {f g h : ℝ × ℝ → ℝ}, Measurable f → Measurable g → Measurable h →
      Measurable (fun p : ℝ × ℝ ↦ (Icc (f p) (g p)).indicator (fun _ ↦ (1 : ℝ)) (h p)) :=
    fun {f g h} hf hg hh ↦ by
      have heq : (fun p : ℝ × ℝ ↦ (Icc (f p) (g p)).indicator (fun _ ↦ (1 : ℝ)) (h p)) =
          {p : ℝ × ℝ | f p ≤ h p ∧ h p ≤ g p}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext p; by_cases hp : f p ≤ h p ∧ h p ≤ g p <;> simp [hp]
      rw [heq]
      exact measurable_const.indicator ((measurableSet_le hf hh).inter (measurableSet_le hh hg))
  exact ((hInd measurable_snd measurable_const measurable_const).mul
      (hInd measurable_const measurable_snd measurable_fst)).sub
    ((hInd measurable_const measurable_snd measurable_const).mul
      (hInd measurable_snd measurable_const measurable_fst))

/-- **Kernel integral representation**: if `f` satisfies the fundamental theorem of calculus on
`[a, b]` with derivative `f'`, then for every `y ∈ [a, b]`,
`f y - (ν [a, b])⁻¹ ∫_{[a, b]} f dν =`
`(ν [a, b])⁻¹ ∫_{(a, b)} oneDimPoincareKernel ν a b x y * f' x dx`. -/
theorem sub_setAverage_eq_integral_oneDimPoincareKernel {a b : ℝ} (hab : a < b)
    {ν : Measure ℝ} (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤) {f f' : ℝ → ℝ}
    (hf_int : IntervalIntegrable f' volume a b)
    (hf_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t) {y : ℝ} (hy : y ∈ Icc a b) :
    f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν =
      (ν.real (Icc a b))⁻¹ * ∫ x in Ioo a b, oneDimPoincareKernel ν a b x y * f' x := by
  have hν_pos : 0 < ν.real (Icc a b) := ENNReal.toReal_pos hν0.ne' hν
  let μν : Measure ℝ := ν.restrict (Icc a b)
  let vol₀ : Measure ℝ := volume.restrict (Ioo a b)
  have _ : IsFiniteMeasure μν := ⟨by simpa [μν, Measure.restrict_apply_univ] using hν.lt_top⟩
  have hLHS : f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν =
      (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, (f y - f z) ∂ν := by
    have hconst : ∫ _ in Icc a b, f y ∂ν = ν.real (Icc a b) * f y := by simp [smul_eq_mul]
    rw [integral_sub (integrable_const (f y)) (integrableOn_of_ftc hab hν hf_int hf_ftc),
      hconst, mul_sub, ← mul_assoc, inv_mul_cancel₀ hν_pos.ne', one_mul]
  rw [hLHS]; congr 1
  let sgn : ℝ → ℝ → ℝ := fun z x ↦
    (Icc x b).indicator (fun _ ↦ 1) y * (Icc a x).indicator (fun _ ↦ 1) z -
      (Icc a x).indicator (fun _ ↦ 1) y * (Icc x b).indicator (fun _ ↦ 1) z
  let H : ℝ → ℝ → ℝ := fun z x ↦ sgn z x * f' x
  have hf'_int : Integrable f' vol₀ :=
    (intervalIntegrable_iff.1 hf_int).mono_set (by
      rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self)
  have hH_int : Integrable (Function.uncurry H) (μν.prod vol₀) := by
    have hm_H : AEStronglyMeasurable (Function.uncurry H) (μν.prod vol₀) :=
      (measurable_kernelSign a b y).aestronglyMeasurable.mul hf'_int.aestronglyMeasurable.comp_snd
    refine (hf'_int.norm.comp_snd μν).mono' hm_H (Eventually.of_forall fun p ↦ ?_)
    have hbd : ‖sgn p.1 p.2‖ ≤ 1 := by
      dsimp only [sgn]
      by_cases h1 : y ∈ Icc p.2 b <;> by_cases h2 : p.1 ∈ Icc a p.2 <;>
        by_cases h3 : y ∈ Icc a p.2 <;> by_cases h4 : p.1 ∈ Icc p.2 b <;>
        simp [h1, h2, h3, h4]
    simpa [Function.uncurry, H, norm_mul] using
      mul_le_mul_of_nonneg_right hbd (norm_nonneg (f' p.2))
  have hz_eval : ∀ x ∈ Ioo a b,
      ∫ z in Icc a b, H z x ∂ν = oneDimPoincareKernel ν a b x y * f' x := fun x hx ↦ by
    have h_int : ∀ {s : Set ℝ}, MeasurableSet s →
        Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μν := fun hs ↦
      (integrable_const (1 : ℝ)).indicator hs
    have hi : ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ Icc a b →
        ∫ z in Icc a b, s.indicator (fun _ ↦ (1 : ℝ)) z ∂ν = ν.real s := fun hsm hs ↦ by
      rw [setIntegral_indicator hsm, setIntegral_const, smul_eq_mul, mul_one,
        inter_eq_right.2 hs]
    rw [integral_mul_const (f' x)]; congr 1; dsimp only [sgn]
    rw [integral_sub ((h_int measurableSet_Icc).const_mul _)
        ((h_int measurableSet_Icc).const_mul _),
      integral_const_mul, integral_const_mul, hi measurableSet_Icc (Icc_subset_Icc_right hx.2.le),
      hi measurableSet_Icc (Icc_subset_Icc_left hx.1.le), oneDimPoincareKernel_apply]
    by_cases hy1 : y ∈ Icc x b <;> by_cases hy2 : y ∈ Icc a x <;> simp [hy1, hy2]
  have hx_eval : ∀ z ∈ Icc a b, ∫ x in Ioo a b, H z x = f y - f z := fun z hz ↦ by
    have hzy_int : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
        ∫ x in Ioo u v, f' x = f v - f u := fun {u v} hu hv huv ↦ by
      have hsub_u : uIcc a u ⊆ uIcc a b :=
        uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hab.le).symm ▸ hu)
      have hsub_v : uIcc a v ⊆ uIcc a b :=
        uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hab.le).symm ▸ hv)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv,
        ← intervalIntegral.integral_interval_sub_left (hf_int.mono_set hsub_v)
          (hf_int.mono_set hsub_u),
        ← hf_ftc v hv, ← hf_ftc u hu]
      ring
    have hneq_z : ∀ᵐ x ∂vol₀, x ≠ z := by rw [ae_iff]; simp [measure_singleton]
    have hneq_y : ∀ᵐ x ∂vol₀, x ≠ y := by rw [ae_iff]; simp [measure_singleton]
    rcases le_total z y with hzy | hyz
    · have hae : (fun x ↦ H z x) =ᵐ[vol₀] (Ioo z y).indicator f' := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hneq_z, hneq_y] with x _ hxz hxy
        by_cases hmem : x ∈ Ioo z y
        · have h' : y ∈ Icc x b ∧ z ∈ Icc a x ∧ y ∉ Icc a x ∧ z ∉ Icc x b :=
            ⟨⟨hmem.2.le, hy.2⟩, ⟨hz.1, hmem.1.le⟩,
              fun h ↦ hmem.2.not_ge h.2, fun h ↦ hmem.1.not_ge h.1⟩
          simp [H, sgn, hmem, h']
        · rw [indicator_of_notMem hmem]
          rcases lt_or_gt_of_ne hxz with hxz_lt | hzx_lt
          · have h' : z ∉ Icc a x ∧ y ∉ Icc a x :=
              ⟨fun h ↦ hxz_lt.not_ge h.2, fun h ↦ (hxz_lt.trans_le hzy).not_ge h.2⟩
            simp [H, sgn, h']
          · have hyx_lt : y < x := lt_of_le_of_ne (not_lt.1 fun h ↦ hmem ⟨hzx_lt, h⟩) hxy.symm
            have h' : y ∉ Icc x b ∧ z ∉ Icc x b :=
              ⟨fun h ↦ hyx_lt.not_ge h.1, fun h ↦ (hzy.trans_lt hyx_lt).not_ge h.1⟩
            simp [H, sgn, h']
      rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.2 (Ioo_subset_Ioo hz.1 hy.2)]
      exact hzy_int hz hy hzy
    · have hae : (fun x ↦ H z x) =ᵐ[vol₀] fun x ↦ -((Ioo y z).indicator f' x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hneq_z, hneq_y] with x _ hxz hxy
        by_cases hmem : x ∈ Ioo y z
        · have h' : y ∉ Icc x b ∧ z ∉ Icc a x ∧ y ∈ Icc a x ∧ z ∈ Icc x b :=
            ⟨fun h ↦ hmem.1.not_ge h.1, fun h ↦ hmem.2.not_ge h.2,
              ⟨hy.1, hmem.1.le⟩, ⟨hmem.2.le, hz.2⟩⟩
          simp [H, sgn, hmem, h']
        · rw [indicator_of_notMem hmem, neg_zero]
          rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
          · have h' : y ∉ Icc a x ∧ z ∉ Icc a x :=
              ⟨fun h ↦ hxy_lt.not_ge h.2, fun h ↦ (hxy_lt.trans_le hyz).not_ge h.2⟩
            simp [H, sgn, h']
          · have hzx_lt : z < x := lt_of_le_of_ne (not_lt.1 fun h ↦ hmem ⟨hyx_lt, h⟩) hxz.symm
            have h' : z ∉ Icc x b ∧ y ∉ Icc x b :=
              ⟨fun h ↦ hzx_lt.not_ge h.1, fun h ↦ (hyz.trans_lt hzx_lt).not_ge h.1⟩
            simp [H, sgn, h']
      rw [integral_congr_ae hae, integral_neg, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.2 (Ioo_subset_Ioo hy.1 hz.2), hzy_int hy hz hyz, neg_sub]
  calc ∫ z in Icc a b, (f y - f z) ∂ν
      = ∫ z in Icc a b, (∫ x in Ioo a b, H z x) ∂ν :=
        setIntegral_congr_fun measurableSet_Icc fun z hz ↦ (hx_eval z hz).symm
    _ = ∫ x in Ioo a b, ∫ z in Icc a b, H z x ∂ν := by
        simpa only [μν, vol₀] using integral_integral_swap hH_int
    _ = ∫ x in Ioo a b, oneDimPoincareKernel ν a b x y * f' x :=
        setIntegral_congr_fun measurableSet_Ioo hz_eval

end KernelRepresentation

section PoincareOne

/-- **$p = 1$ weighted Orlicz–Poincaré sufficiency (essential-supremum form)**:
on `[a, b]` with `0 < ν [a, b] < ∞`, `μ [a, b] < ∞`, `w < ∞` Lebesgue-a.e. on `(a, b)`, and
`poincareConstOneEss Φ μ ν w a b < ∞`, every `f` satisfying the fundamental theorem of calculus
with derivative `f'` obeys
`‖f - (ν [a, b])⁻¹ ∫_{[a, b]} f dν‖_{L^Φ(μ|[a, b])} ≤ K_{1, Φ}^{ess} * ∫_{(a, b)} |f'| w dx`.
-/
theorem poincare_one_of_constOneEss {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b) (hμ : μ (Icc a b) ≠ ⊤)
    (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_fin : ∀ᵐ x ∂volume.restrict (Ioo a b), w x ≠ ⊤)
    (hK : poincareConstOneEss Φ μ ν w a b ≠ ⊤) {f f' : ℝ → ℝ}
    (hf_int : IntervalIntegrable f' volume a b)
    (hf_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t) :
    eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
      poincareConstOneEss Φ μ ν w a b * ∫⁻ x in Ioo a b, ‖f' x‖ₑ * w x := by
  let μ₀ : Measure ℝ := μ.restrict (Icc a b)
  let vol₀ : Measure ℝ := volume.restrict (Ioo a b)
  have _ : IsFiniteMeasure μ₀ := ⟨by simpa [μ₀, Measure.restrict_apply_univ] using hμ.lt_top⟩
  have _ : IsFiniteMeasure vol₀ := ⟨by simp [vol₀]⟩
  let c : ℝ := (ν.real (Icc a b))⁻¹
  let F : ℝ × ℝ → ℝ := fun p ↦ c * oneDimPoincareKernel ν a b p.2 p.1 * f' p.2
  have hae_rep : (fun y ↦ f y - c * ∫ z in Icc a b, f z ∂ν) =ᵐ[μ₀]
      fun y ↦ ∫ x, F (y, x) ∂vol₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [sub_setAverage_eq_integral_oneDimPoincareKernel hab hν0 hν hf_int hf_ftc hy,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp only [c, F, mul_assoc]
  have hf'_int : Integrable f' vol₀ :=
    (intervalIntegrable_iff.1 hf_int).mono_set (by
      rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self)
  have hF_meas : AEStronglyMeasurable F (μ₀.prod vol₀) :=
    (measurable_const.mul
      (measurable_oneDimPoincareKernel_uncurry ν a b)).aestronglyMeasurable.mul
      hf'_int.aestronglyMeasurable.comp_snd
  have hc_enorm : ‖c‖ₑ = (ν (Icc a b))⁻¹ := by
    have hν_pos : 0 < ν.real (Icc a b) := ENNReal.toReal_pos hν0.ne' hν
    dsimp only [c]
    rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hν_pos.le), ENNReal.ofReal_inv_of_pos hν_pos,
      measureReal_def, ENNReal.ofReal_toReal hν]
  have hMink : eLuxemburgNorm Φ (fun y ↦ f y - c * ∫ z in Icc a b, f z ∂ν) μ₀ ≤
      ∫⁻ x, eLuxemburgNorm Φ (fun y ↦ F (y, x)) μ₀ ∂vol₀ := by
    rw [eLuxemburgNorm_congr_ae hae_rep]; exact eLuxemburgNorm_integral_le hΦ hF_meas
  let S : ℝ≥0∞ := essSup (fun x ↦
    eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ / w x) vol₀
  have hS_top : S ≠ ⊤ := fun htop ↦ by
    apply hK; rw [poincareConstOneEss_def]
    change (ν (Icc a b))⁻¹ * S = ⊤
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hν)]
  have hae_le : ∀ᵐ x ∂vol₀, eLuxemburgNorm Φ (fun y ↦ F (y, x)) μ₀ ≤
      poincareConstOneEss Φ μ ν w a b * (‖f' x‖ₑ * w x) := by
    filter_upwards [hw_fin, ae_le_essSup (μ := vol₀) (f := fun x ↦
      eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ / w x)] with x hwx hx_le
    have hscale : eLuxemburgNorm Φ (fun y ↦ F (y, x)) μ₀ =
        (ν (Icc a b))⁻¹ * eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ * ‖f' x‖ₑ := by
      have hsmul : (fun y ↦ F (y, x)) = (c * f' x) • oneDimPoincareKernel ν a b x := by
        ext y; simp [F, smul_eq_mul]; ring
      rw [hsmul, eLuxemburgNorm_const_smul hΦ, eNorm_mul, hc_enorm]; ring
    rw [hscale]
    rcases eq_or_ne (w x) 0 with hw0 | hw0
    · have hnorm0 : eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ = 0 := by
        by_contra hne
        rw [hw0, ENNReal.div_zero hne, top_le_iff] at hx_le
        exact hS_top hx_le
      simp [hnorm0]
    · have hle_S : eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ ≤ S * w x :=
        (ENNReal.div_le_iff_le_mul (Or.inl hw0) (Or.inl hwx)).1 hx_le
      calc (ν (Icc a b))⁻¹ * eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) μ₀ * ‖f' x‖ₑ
          ≤ (ν (Icc a b))⁻¹ * (S * w x) * ‖f' x‖ₑ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_S zero_le) zero_le
        _ = poincareConstOneEss Φ μ ν w a b * (‖f' x‖ₑ * w x) := by
            rw [poincareConstOneEss_def]; ring
  exact hMink.trans ((lintegral_mono_ae hae_le).trans_eq
    (lintegral_const_mul' (poincareConstOneEss Φ μ ν w a b) _ hK))

/-- **$p = 1$ weighted Orlicz–Poincaré sufficiency**: pointwise-supremum `poincareConstOne`
variant expressed with the weighted Lebesgue seminorm
`eLpNorm f' 1 ((volume.restrict (Ioo a b)).withDensity w)`. -/
theorem poincare_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b) (hμ : μ (Icc a b) ≠ ⊤)
    (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ x ∂volume.restrict (Ioo a b), w x ≠ ⊤)
    (hK : poincareConstOne Φ μ ν w a b ≠ ⊤) {f f' : ℝ → ℝ}
    (hf_int : IntervalIntegrable f' volume a b)
    (hf_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t) :
    eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
      poincareConstOne Φ μ ν w a b *
        eLpNorm f' 1 ((volume.restrict (Ioo a b)).withDensity w) := by
  have hKess : poincareConstOneEss Φ μ ν w a b ≠ ⊤ :=
    ne_top_of_le_ne_top hK (poincareConstOneEss_le_poincareConstOne Φ μ ν w a b)
  have hf'_aem : AEStronglyMeasurable f' (volume.restrict (Ioo a b)) :=
    ((intervalIntegrable_iff.1 hf_int).mono_set (by
      rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self)).aestronglyMeasurable
  have heq : eLpNorm f' 1 ((volume.restrict (Ioo a b)).withDensity w) =
      ∫⁻ x in Ioo a b, ‖f' x‖ₑ * w x := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hf'_aem.mono_ac (withDensity_absolutelyContinuous _ _)),
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas hf'_aem.eNorm]
    exact lintegral_congr fun x ↦ mul_comm (w x) ‖f' x‖ₑ
  rw [heq]
  exact (poincare_one_of_constOneEss hΦ hab hμ hν0 hν hw_fin hKess hf_int hf_ftc).trans
    (mul_le_mul_of_nonneg_right (poincareConstOneEss_le_poincareConstOne Φ μ ν w a b) zero_le)

end PoincareOne

section TonelliInverseSqrt

private lemma measure_le_of_subset_Icc {ρ : Measure ℝ} {t b : ℝ} {P : Set ℝ} {M : ℝ≥0∞}
    (hP_sub : P ⊆ Icc t b) (hP_le : ∀ x ∈ P, ρ (Icc x b) ≤ M) :
    ρ P ≤ M := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : BddBelow P := ⟨t, fun x hx ↦ (hP_sub hx).1⟩
  let c : ℝ := sInf P
  by_cases hcP : c ∈ P
  · exact (measure_mono
      (show P ⊆ Icc c b from fun x hx ↦ ⟨csInf_le hbdd hx, (hP_sub hx).2⟩)).trans (hP_le c hcP)
  · rcases hne with ⟨x₀, hx₀⟩
    have hcb : 0 < b - c := sub_pos.2 <|
      (lt_of_le_of_ne (csInf_le hbdd hx₀) fun h ↦
        hcP (show sInf P ∈ P from h ▸ hx₀)).trans_le (hP_sub hx₀).2
    let v : ℕ → ℝ := fun n ↦ c + (b - c) / ((n : ℝ) + 2)
    have hIcc_mono : Monotone (fun n ↦ Icc (v n) b) := fun m n hmn ↦
      Icc_subset_Icc_left (by dsimp only [v]; gcongr)
    have hsub_union : P ⊆ ⋃ n : ℕ, Icc (v n) b := fun x hx ↦ by
      have hcx : c < x := lt_of_le_of_ne (csInf_le hbdd hx) fun h ↦ hcP (h ▸ hx)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hcx) hcb)
      have h1 : (b - c) / ((n : ℝ) + 2) < (1 / ((n : ℝ) + 1)) * (b - c) := by
        rw [one_div_mul_eq_div]; gcongr; linarith
      have h2 := (lt_div_iff₀ hcb).1 hn
      exact mem_iUnion.2 ⟨n, (by dsimp only [v]; linarith), (hP_sub hx).2⟩
    calc ρ P ≤ ρ (⋃ n : ℕ, Icc (v n) b) := measure_mono hsub_union
      _ = ⨆ n : ℕ, ρ (Icc (v n) b) := hIcc_mono.measure_iUnion
      _ ≤ M := iSup_le fun n ↦ by
          obtain ⟨u, huP, huv⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩
            (lt_add_of_pos_right c (div_pos hcb (by positivity : (0 : ℝ) < (n : ℝ) + 2)))
          exact (measure_mono (Icc_subset_Icc_left huv.le)).trans (hP_le u huP)

private lemma ae_measure_Icc_pos (μ : Measure ℝ) {a b : ℝ} :
    ∀ᵐ y ∂(μ.restrict (Icc a b)), 0 < μ (Icc y b) := by
  have hnull : μ {y ∈ Icc a b | μ (Icc y b) = 0} = 0 := nonpos_iff_eq_zero.1 <|
    measure_le_of_subset_Icc (fun _ hy ↦ hy.1) (fun _ hy ↦ hy.2.le)
  have hnot : ∀ᵐ y ∂μ, ¬ (y ∈ Icc a b ∧ μ (Icc y b) = 0) := by
    rw [ae_iff]; simpa only [not_not] using hnull
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnot] with y hy hny
  exact pos_iff_ne_zero.2 fun h0 ↦ hny ⟨hy, h0⟩

/-- **AC-free Tonelli $V^{-1/2}$ lemma on `[t, b]`**: for an arbitrary Borel measure
`ρ : Measure ℝ` with `ρ [a, b] < ∞` and any `t ∈ [a, b]`,
`∫_{[t, b]} ρ([x, b])^{-1/2} dρ(x) ≤ 2 ρ([t, b])^{1/2}` without assuming absolute continuity. -/
theorem lintegral_measure_Icc_rpow_neg_half_le (ρ : Measure ℝ) {a b t : ℝ}
    (hρ : ρ (Icc a b) ≠ ⊤) (ht : t ∈ Icc a b) :
    ∫⁻ x in Icc t b, ρ (Icc x b) ^ (-1 / 2 : ℝ) ∂ρ ≤ 2 * ρ (Icc t b) ^ (1 / 2 : ℝ) := by
  let M : ℝ≥0∞ := ρ (Icc t b)
  have hM_top : M ≠ ⊤ := ne_top_of_le_ne_top hρ (measure_mono (Icc_subset_Icc_left ht.1))
  rcases eq_or_ne M 0 with hM0 | hM0
  · simp [Measure.restrict_eq_zero.2 hM0]
  let ρₜ : Measure ℝ := ρ.restrict (Icc t b)
  have _ : IsFiniteMeasure ρₜ := ⟨by simpa [ρₜ, Measure.restrict_apply_univ] using hM_top.lt_top⟩
  have hρ_meas : Measurable (fun x : ℝ ↦ ρ (Icc x b)) :=
    Antitone.measurable fun _ _ hxy ↦ measure_mono (Icc_subset_Icc_left hxy)
  have hae_pos : ∀ᵐ x ∂ρₜ, 0 < ρ (Icc x b) := ae_measure_Icc_pos ρ
  let G : ℝ → ℝ → ℝ≥0∞ := fun x s ↦
    if 0 < ρ (Icc x b) ∧ ρ (Icc x b) ≤ ENNReal.ofReal s
    then ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) else 0
  have h_layer : ∀ᵐ x ∂ρₜ, ρ (Icc x b) ^ (-1 / 2 : ℝ) =
      (1 / 2 : ℝ≥0∞) * ∫⁻ s in Ioi (0 : ℝ), G x s := by
    filter_upwards [hae_pos] with x hx_pos
    have hτ := TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi
      (s := (-3 / 2 : ℝ)) (by norm_num) (c := (1 : ℝ)) zero_lt_one (ρ (Icc x b))
    rw [show ENNReal.ofReal ((1 : ℝ) ^ (-(-3 / 2 + 1 : ℝ)) / (-(-3 / 2 + 1 : ℝ))) = 2 by
      norm_num] at hτ
    have hInd : ∫⁻ s in Ioi (0 : ℝ), G x s =
        ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ρ (Icc x b) ≤ ENNReal.ofReal (1 * s)}.indicator
          (fun s ↦ ENNReal.ofReal (s ^ (-3 / 2 : ℝ))) s :=
      setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [G, hx_pos, indicator_apply]
    rw [hInd, hτ, show (-3 / 2 + 1 : ℝ) = -1 / 2 by norm_num, ← mul_assoc, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet
        {p : ℝ × ℝ | 0 < ρ (Icc p.1 b) ∧ ρ (Icc p.1 b) ≤ ENNReal.ofReal p.2} :=
      (measurableSet_lt measurable_const (hρ_meas.comp measurable_fst)).inter
        (measurableSet_le (hρ_meas.comp measurable_fst)
          (ENNReal.measurable_ofReal.comp measurable_snd))
    exact Measurable.ite hset
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (-3 / 2 : ℝ))) measurable_const
  have h_inner_s : ∀ s : ℝ, 0 < s →
      ∫⁻ x in Icc t b, G x s ∂ρ ≤ min (ENNReal.ofReal s) M * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) :=
    fun s _ ↦ by
      let A : Set ℝ := {x ∈ Icc t b | 0 < ρ (Icc x b) ∧ ρ (Icc x b) ≤ ENNReal.ofReal s}
      have hA_meas : MeasurableSet A := measurableSet_Icc.inter
        ((measurableSet_lt measurable_const hρ_meas).inter
          (measurableSet_le hρ_meas measurable_const))
      have hG_eq : ∀ x ∈ Icc t b,
          G x s = A.indicator (fun _ ↦ ENNReal.ofReal (s ^ (-3 / 2 : ℝ))) x := fun x hxI ↦ by
        by_cases hxA : x ∈ A
        · simp [G, hxA, hxA.2]
        · have hnot : ¬ (0 < ρ (Icc x b) ∧ ρ (Icc x b) ≤ ENNReal.ofReal s) := fun h ↦ hxA ⟨hxI, h⟩
          simp [G, hxA, hnot]
      rw [setLIntegral_congr_fun measurableSet_Icc hG_eq, lintegral_indicator hA_meas,
        setLIntegral_const, Measure.restrict_apply hA_meas,
        inter_eq_left.2 (fun x (hx : x ∈ A) ↦ hx.1), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (le_min (measure_le_of_subset_Icc (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2.2))
          (measure_mono fun _ hx ↦ hx.1)) zero_le
  have h_outer :
      ∫⁻ s in Ioi (0 : ℝ), min (ENNReal.ofReal s) M * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) ≤
        4 * M ^ (1 / 2 : ℝ) := by
    let c : ℝ := M.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hM0 hM_top
    have hM_eq : M = ENNReal.ofReal c := (ENNReal.ofReal_toReal hM_top).symm
    have hsplit : Ioi (0 : ℝ) = Ioo 0 c ∪ Ici c := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hs ↦ lt_or_ge s c |>.imp (⟨hs, ·⟩) id, fun h ↦ h.elim And.left (hc_pos.trans_le)⟩
    have hdisj : Disjoint (Ioo 0 c) (Ici c) :=
      disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2
    rw [hsplit, Measure.restrict_union hdisj measurableSet_Ici, lintegral_add_measure,
      ← setLIntegral_congr Ioi_ae_eq_Ici]
    have h1 : ∫⁻ s in Ioo (0 : ℝ) c,
        min (ENNReal.ofReal s) M * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) ≤ 2 * M ^ (1 / 2 : ℝ) := by
      refine (setLIntegral_mono' (g := fun s ↦ ENNReal.ofReal (s ^ (-1 / 2 : ℝ)))
        measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_
      · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul hs.1.le, ← Real.rpow_one_add' hs.1.le (by norm_num)]
        norm_num
      · rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) hc_pos.le,
          show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, div_eq_mul_inv,
          show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, mul_comm, ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal 2 = 2 by norm_num, hM_eq, ENNReal.ofReal_rpow_of_pos hc_pos]
    have h2 : ∫⁻ s in Ioi c,
        min (ENNReal.ofReal s) M * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) ≤ 2 * M ^ (1 / 2 : ℝ) := by
      refine (setLIntegral_mono' (g := fun s ↦ M * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)))
        measurableSet_Ioi fun _ _ ↦
        mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le).trans_eq ?_
      rw [lintegral_const_mul' _ _ hM_top,
        TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) hc_pos,
        show (-3 / 2 + 1 : ℝ) = -1 / 2 by norm_num, div_eq_mul_inv,
        show (-1 / 2 : ℝ)⁻¹ = -2 by norm_num, neg_mul, mul_neg, neg_neg, mul_comm _ 2,
        ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num,
        ← ENNReal.ofReal_rpow_of_pos hc_pos, ← hM_eq, mul_left_comm]
      nth_rw 1 [← ENNReal.rpow_one M]
      rw [← ENNReal.rpow_add _ _ hM0 hM_top]
      norm_num
    calc _ ≤ 2 * M ^ (1 / 2 : ℝ) + 2 * M ^ (1 / 2 : ℝ) := add_le_add h1 h2
      _ = 4 * M ^ (1 / 2 : ℝ) := by ring
  calc ∫⁻ x in Icc t b, ρ (Icc x b) ^ (-1 / 2 : ℝ) ∂ρ
      = (1 / 2 : ℝ≥0∞) * ∫⁻ x in Icc t b, (∫⁻ s in Ioi (0 : ℝ), G x s) ∂ρ := by
        rw [lintegral_congr_ae h_layer, lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by norm_num)]
    _ = (1 / 2 : ℝ≥0∞) * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Icc t b, G x s ∂ρ := by
        rw [lintegral_lintegral_swap (μ := ρₜ) (ν := volume.restrict (Ioi 0))
          hG_meas.aemeasurable]
    _ ≤ (1 / 2 : ℝ≥0∞) * ∫⁻ s in Ioi (0 : ℝ),
          min (ENNReal.ofReal s) M * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono h_inner_s)) zero_le
    _ ≤ (1 / 2 : ℝ≥0∞) * (4 * M ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_outer zero_le
    _ = 2 * M ^ (1 / 2 : ℝ) := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc, ← mul_assoc, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- **Atomless `Ioo` variant of the AC-free Tonelli $V^{-1/2}$ lemma**: for any Borel measure `σ`
without singletons of positive measure (`[NullSingletonClass σ]`) and `σ (a, y) < ∞`,
`∫_{(a, y)} 1_{σ(a, t) > 0} σ(a, t)^{-1/2} dσ(t) ≤ 2 σ(a, y)^{1/2}`. -/
theorem lintegral_measure_Ioo_rpow_neg_half_le (σ : Measure ℝ) [NullSingletonClass σ] {a y : ℝ}
    (hσ : σ (Ioo a y) ≠ ⊤) :
    ∫⁻ t in Ioo a y, (if σ (Ioo a t) = 0 then 0 else σ (Ioo a t) ^ (-1 / 2 : ℝ)) ∂σ ≤
      2 * σ (Ioo a y) ^ (1 / 2 : ℝ) := by
  rcases le_or_gt y a with hya | hay
  · simp [Ioo_eq_empty_of_le hya]
  let ref : ℝ → ℝ := fun x ↦ a + y - x
  have hm : Measurable ref := measurable_const.sub measurable_id
  let ρ : Measure ℝ := σ.map ref
  have hσ_Icc : ∀ u v : ℝ, σ (Icc u v) = σ (Ioo u v) := fun u v ↦ by
    have hdiff : Icc u v ⊆ Ioo u v ∪ ({u} ∪ {v}) := fun x ⟨h1, h2⟩ ↦
      h1.eq_or_lt.elim (fun h ↦ Or.inr (Or.inl h.symm)) fun h1' ↦
        h2.eq_or_lt.elim (fun h ↦ Or.inr (Or.inr h)) fun h2' ↦ Or.inl ⟨h1', h2'⟩
    refine le_antisymm ((measure_mono hdiff).trans ((measure_union_le _ _).trans_eq ?_))
      (measure_mono Ioo_subset_Icc_self)
    have h0 : σ ({u} ∪ {v}) = 0 :=
      nonpos_iff_eq_zero.1 ((measure_union_le _ _).trans_eq (by simp [measure_singleton]))
    rw [h0, add_zero]
  have hpre_Icc : ∀ s : ℝ, ref ⁻¹' Icc s y = Icc a (a + y - s) := fun s ↦ by
    ext x; simp only [mem_preimage, mem_Icc, ref]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hρ_ay : ρ (Icc a y) = σ (Ioo a y) := by
    rw [Measure.map_apply hm measurableSet_Icc, hpre_Icc, show a + y - a = y by ring, hσ_Icc]
  have hIcc_bound := lintegral_measure_Icc_rpow_neg_half_le ρ (hρ_ay ▸ hσ) ⟨le_rfl, hay.le⟩
  rw [hρ_ay] at hIcc_bound
  have hmap_eq : ∫⁻ s in Icc a y, ρ (Icc s y) ^ (-1 / 2 : ℝ) ∂ρ =
      ∫⁻ t in Icc a y, ρ (Icc (ref t) y) ^ (-1 / 2 : ℝ) ∂σ := by
    have hmeas_int : Measurable (fun s : ℝ ↦ ρ (Icc s y) ^ (-1 / 2 : ℝ)) :=
      (Antitone.measurable fun _ _ h ↦ measure_mono (Icc_subset_Icc_left h)).pow_const _
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      lintegral_map (hmeas_int.indicator measurableSet_Icc) hm]
    refine lintegral_congr fun t ↦ ?_
    have ht_mem : ref t ∈ Icc a y ↔ t ∈ Icc a y := by
      simp only [mem_Icc, ref]; constructor <;> intro h <;> constructor <;> linarith
    by_cases ht : t ∈ Icc a y
    · rw [indicator_of_mem (ht_mem.2 ht), indicator_of_mem ht]
    · rw [indicator_of_notMem (mt ht_mem.1 ht), indicator_of_notMem ht]
  have hpt : ∀ t ∈ Ioo a y,
      (if σ (Ioo a t) = 0 then 0 else σ (Ioo a t) ^ (-1 / 2 : ℝ)) ≤
        ρ (Icc (ref t) y) ^ (-1 / 2 : ℝ) := fun t _ ↦ by
    have hval : ρ (Icc (ref t) y) = σ (Ioo a t) := by
      rw [Measure.map_apply hm measurableSet_Icc, hpre_Icc, show a + y - ref t = t by simp [ref],
        hσ_Icc]
    rw [hval]; split_ifs <;> simp
  calc ∫⁻ t in Ioo a y, (if σ (Ioo a t) = 0 then 0 else σ (Ioo a t) ^ (-1 / 2 : ℝ)) ∂σ
      ≤ ∫⁻ t in Ioo a y, ρ (Icc (ref t) y) ^ (-1 / 2 : ℝ) ∂σ :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ ≤ ∫⁻ t in Icc a y, ρ (Icc (ref t) y) ^ (-1 / 2 : ℝ) ∂σ :=
        lintegral_mono_set Ioo_subset_Icc_self
    _ = ∫⁻ s in Icc a y, ρ (Icc s y) ^ (-1 / 2 : ℝ) ∂ρ := hmap_eq.symm
    _ ≤ 2 * σ (Ioo a y) ^ (1 / 2 : ℝ) := hIcc_bound

end TonelliInverseSqrt

section PoincarePGtOne

private lemma isYoungFunction_comp_rpow_inv {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {p : ℝ} (hp0 : 0 < p)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p)))).toReal)) :
    IsYoungFunction (fun u : ℝ≥0 ↦ Φ (Real.toNNReal ((u : ℝ) ^ (1 / p)))) := by
  let Γ : ℝ≥0 → ℝ≥0∞ := fun u ↦ Φ (Real.toNNReal ((u : ℝ) ^ (1 / p)))
  have hpinv : 0 < 1 / p := one_div_pos.2 hp0
  have hΓ_fin : ∀ u : ℝ≥0, Γ u < ⊤ := fun u ↦ hΦ.lt_top _
  have h0 : Γ 0 = 0 := by
    dsimp only [Γ]
    rw [NNReal.coe_zero, Real.zero_rpow hpinv.ne', Real.toNNReal_zero,
      hΦ.isYoungFunction.map_zero]
  have hconv' : ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      Γ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * Γ a + (t₂ : ℝ≥0∞) * Γ b := fun a b t₁ t₂ ht ↦ by
    have hR :=
      hconv.2 a.coe_nonneg b.coe_nonneg t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
    rw [← show ((t₁ * a + t₂ * b : ℝ≥0) : ℝ) = (t₁ : ℝ) • (a : ℝ) + (t₂ : ℝ) • (b : ℝ) by
      simp [smul_eq_mul]] at hR
    simp only [smul_eq_mul] at hR
    have hle := ENNReal.ofReal_le_ofReal hR
    rwa [ENNReal.ofReal_toReal (hΓ_fin _).ne,
      ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg t₂.coe_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal (hΓ_fin a).ne, ENNReal.ofReal_toReal (hΓ_fin b).ne] at hle
  have hcont : Continuous Γ := hΦ.continuous.comp <| continuous_real_toNNReal.comp <|
    NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr hpinv.le
  exact isYoungFunction_iff.2 ⟨h0, hconv', fun _ ↦ hcont.continuousWithinAt,
    ⟨1, zero_lt_one, by simpa [Γ] using hΦ.lt_top 1⟩,
    ⟨1, by simpa [Γ] using hΦ.pos_of_pos zero_lt_one⟩⟩

private lemma extendYoung_comp_rpow_inv (Φ : ℝ≥0 → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (x : ℝ≥0∞) :
    extendYoung (fun u : ℝ≥0 ↦ Φ (Real.toNNReal ((u : ℝ) ^ (1 / p)))) x =
      extendYoung Φ (x ^ (1 / p)) := by
  have hpinv : 0 < 1 / p := one_div_pos.2 hp0
  cases x with
  | top => rw [extendYoung_top, ENNReal.top_rpow_of_pos hpinv, extendYoung_top]
  | coe r =>
    have hr_eq : ((r : ℝ≥0∞) ^ (1 / p)) = ((Real.toNNReal ((r : ℝ) ^ (1 / p)) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg r.coe_nonneg hpinv.le,
        ENNReal.ofReal]
    rw [extendYoung_coe, hr_eq, extendYoung_coe]

private lemma eLpNorm_withDensity_eq {p : ℝ} (hp0 : 0 < p) {μ : Measure ℝ}
    {w : ℝ → ℝ≥0∞} {u : ℝ → ℝ} (hu : AEStronglyMeasurable u μ) (hw : AEMeasurable w μ) :
    eLpNorm u (ENNReal.ofReal p) (μ.withDensity w) =
      (∫⁻ t, ‖u t‖ₑ ^ p * w t ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp0)
        ENNReal.ofReal_ne_top (hu.mono_ac (withDensity_absolutelyContinuous _ _)),
      ENNReal.toReal_ofReal hp0.le,
      lintegral_withDensity_eq_lintegral_mul₀ hw (hu.eNorm.pow_const p)]
  congr 1; exact lintegral_congr fun t ↦ mul_comm (w t) (‖u t‖ₑ ^ p)

private lemma Ioo_seq_mem {a y : ℝ} (hay : a < y) (n : ℕ) :
    y - (y - a) / ((n : ℝ) + 2) ∈ Ioo a y :=
  have hya : 0 < y - a := sub_pos.2 hay
  ⟨by have := div_lt_self hya (by linarith : (1 : ℝ) < (n : ℝ) + 2); linarith,
   by have : 0 < (y - a) / ((n : ℝ) + 2) := div_pos hya (by positivity); linarith⟩

private lemma setLIntegral_Ioo_eq_iSup {φ : ℝ → ℝ≥0∞} {a y : ℝ} (hay : a < y)
    (hφ : AEMeasurable φ (volume.restrict (Ioo a y))) :
    ∫⁻ t in Ioo a y, φ t = ⨆ n : ℕ, ∫⁻ t in Ioo a (y - (y - a) / ((n : ℝ) + 2)), φ t := by
  let xSeq : ℕ → ℝ := fun n ↦ y - (y - a) / ((n : ℝ) + 2)
  have hya : 0 < y - a := sub_pos.2 hay
  have hx_mem : ∀ n : ℕ, xSeq n ∈ Ioo a y := Ioo_seq_mem hay
  have hIoo_mono : Monotone (fun n ↦ Ioo a (xSeq n)) := fun m n hmn ↦
    Ioo_subset_Ioo_right (by dsimp only [xSeq]; gcongr)
  have h_union : Ioo a y = ⋃ n : ℕ, Ioo a (xSeq n) := by
    ext t; simp only [mem_Ioo, mem_iUnion]
    refine ⟨fun ⟨hat, hty⟩ ↦ ?_, fun ⟨n, hat, htx⟩ ↦ ⟨hat, htx.trans (hx_mem n).2⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hty) hya)
    have h1 : (y - a) / ((n : ℝ) + 2) < (1 / ((n : ℝ) + 1)) * (y - a) := by
      rw [one_div_mul_eq_div]; gcongr; linarith
    have h2 := (lt_div_iff₀ hya).1 hn
    exact ⟨n, hat, by dsimp only [xSeq]; linarith⟩
  have h_ind_eq : ∀ t, (Ioo a y).indicator φ t = ⨆ n : ℕ, (Ioo a (xSeq n)).indicator φ t :=
    fun t ↦ by
      by_cases ht : t ∈ Ioo a y
      · rw [indicator_of_mem ht]
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 (h_union ▸ ht)
        refine le_antisymm (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])) (iSup_le fun n ↦ ?_)
        by_cases htn : t ∈ Ioo a (xSeq n) <;> simp [htn]
      · rw [indicator_of_notMem ht]
        exact le_antisymm zero_le (iSup_le fun n ↦ by
          simp [show t ∉ Ioo a (xSeq n) from fun h ↦ ht (Ioo_subset_Ioo_right (hx_mem n).2.le h)])
  have hmono_ind : ∀ t, Monotone (fun n ↦ (Ioo a (xSeq n)).indicator φ t) := fun t m n hmn ↦ by
    dsimp only; by_cases htm : t ∈ Ioo a (xSeq m)
    · rw [indicator_of_mem htm, indicator_of_mem (hIoo_mono hmn htm)]
    · rw [indicator_of_notMem htm]; exact zero_le
  calc ∫⁻ t in Ioo a y, φ t
      = ∫⁻ t in Ioo a y, ⨆ n : ℕ, (Ioo a (xSeq n)).indicator φ t := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [← h_ind_eq, indicator_of_mem ht]
    _ = ⨆ n : ℕ, ∫⁻ t in Ioo a y, (Ioo a (xSeq n)).indicator φ t :=
        lintegral_iSup' (fun _ ↦ hφ.indicator measurableSet_Ioo) (Eventually.of_forall hmono_ind)
    _ = ⨆ n : ℕ, ∫⁻ t in Ioo a (xSeq n), φ t := by
        congr 1; ext n
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Ioo_right (hx_mem n).2.le)]

private lemma lintegral_left_hardy_const_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b : ℝ} (hp : 1 < p)
    (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hKL : poincareLeftConst Φ μ ν w p a b ≠ ⊤) {y : ℝ} (hy : y ∈ Icc a b)
    (hy_pos : 0 < μ (Icc y b)) :
    let q := p / (p - 1)
    let φ := fun t : ℝ ↦ ν (Icc a t) ^ q * w t ^ (1 - q)
    (∫⁻ t in Ioo a y, φ t) ^ (1 / q) ≤
      poincareLeftConst Φ μ ν w p a b * ν (Icc a b) *
        (youngInvENN Φ ((μ (Icc y b)) ^ (1 / 2 : ℝ))⁻¹) ^ 2 ∧
      ∫⁻ t in Ioo a y, φ t < ⊤ := by
  intro q φ
  have hq_pos : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)
  have hν_meas : Measurable (fun t : ℝ ↦ ν (Icc a t)) :=
    Monotone.measurable fun _ _ h ↦ measure_mono (Icc_subset_Icc_right h)
  have hφ_meas : AEMeasurable φ (volume.restrict (Ioo a b)) :=
    (hν_meas.aemeasurable.pow_const q).mul (hw_meas.pow_const (1 - q))
  have h_pt : ∀ x ∈ Ioo a b, 0 < μ (Icc x b) →
      (∫⁻ t in Ioo a x, φ t) ^ (1 / q) ≤
        poincareLeftConst Φ μ ν w p a b * ν (Icc a b) *
          (youngInvENN Φ ((μ (Icc x b)) ^ (1 / 2 : ℝ))⁻¹) ^ 2 := fun x hx hx_pos ↦ by
    let ψx := youngInvENN Φ ((μ (Icc x b)) ^ (1 / 2 : ℝ))⁻¹
    have hx_top : μ (Icc x b) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ (measure_mono (Icc_subset_Icc_left hx.1.le))
    have hψ_pos : 0 < ψx := hΦ.youngInvENN_pos <|
      ENNReal.inv_pos.2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx_top)
    have hψ_top : ψx < ⊤ :=
      hΦ.youngInvENN_lt_top (ENNReal.inv_lt_top.2 (ENNReal.rpow_pos hx_pos hx_top))
    have hKL_x : ψx⁻¹ ^ 2 * (∫⁻ t in Ioo a x, φ t) ^ (1 / q) ≤
        poincareLeftConst Φ μ ν w p a b * ν (Icc a b) := by
      have hsup : (ν (Icc a b))⁻¹ * (ψx⁻¹ ^ 2 * (∫⁻ t in Ioo a x, φ t) ^ (1 / q)) ≤
          poincareLeftConst Φ μ ν w p a b := by
        rw [poincareLeftConst_def]
        exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le x hx le_rfl) zero_le
      have hmul := mul_le_mul_of_nonneg_right hsup (zero_le (a := ν (Icc a b)))
      rwa [mul_comm _ (ν (Icc a b)), ← mul_assoc, ENNReal.mul_inv_cancel hν0.ne' hν,
        one_mul] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hKL_x zero_le (a := ψx ^ 2)
    have hcancel : ψx ^ 2 * ψx⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel hψ_pos.ne' hψ_top.ne, one_pow]
    rwa [← mul_assoc, hcancel, one_mul, mul_comm (ψx ^ 2)] at hmul2
  let ψy := youngInvENN Φ ((μ (Icc y b)) ^ (1 / 2 : ℝ))⁻¹
  have hy_top : μ (Icc y b) ≠ ⊤ :=
    ne_top_of_le_ne_top hμ (measure_mono (Icc_subset_Icc_left hy.1))
  have hψy_top : ψy < ⊤ :=
    hΦ.youngInvENN_lt_top (ENNReal.inv_lt_top.2 (ENNReal.rpow_pos hy_pos hy_top))
  let C : ℝ≥0∞ := poincareLeftConst Φ μ ν w p a b * ν (Icc a b) * ψy ^ 2
  have hC_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hKL hν) (ENNReal.pow_ne_top hψy_top.ne)
  have hmain : (∫⁻ t in Ioo a y, φ t) ^ (1 / q) ≤ C := by
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · rw [Ioo_self, setLIntegral_empty, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq_pos)]
      exact zero_le
    · let xSeq : ℕ → ℝ := fun n ↦ y - (y - a) / ((n : ℝ) + 2)
      have hx_mem : ∀ n : ℕ, xSeq n ∈ Ioo a y := Ioo_seq_mem hay
      have h_each : ∀ n : ℕ, ∫⁻ t in Ioo a (xSeq n), φ t ≤ C ^ q := fun n ↦ by
        have hxn_pos : 0 < μ (Icc (xSeq n) b) :=
          lt_of_lt_of_le hy_pos (measure_mono (Icc_subset_Icc_left (hx_mem n).2.le))
        have hψ_le : youngInvENN Φ ((μ (Icc (xSeq n) b)) ^ (1 / 2 : ℝ))⁻¹ ≤ ψy :=
          monotone_youngInvENN Φ <| ENNReal.inv_le_inv.2 <| ENNReal.rpow_le_rpow
            (measure_mono (Icc_subset_Icc_left (hx_mem n).2.le)) (by norm_num)
        have hle_n := (h_pt (xSeq n) (Ioo_subset_Ioo_right hy.2 (hx_mem n)) hxn_pos).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left hψ_le 2) zero_le)
        calc ∫⁻ t in Ioo a (xSeq n), φ t
            = ((∫⁻ t in Ioo a (xSeq n), φ t) ^ (1 / q)) ^ q := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
          _ ≤ C ^ q := ENNReal.rpow_le_rpow hle_n hq_pos.le
      have h_le_Cq : ∫⁻ t in Ioo a y, φ t ≤ C ^ q :=
        (setLIntegral_Ioo_eq_iSup hay
          (hφ_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hy.2) le_rfl))) ▸
          iSup_le h_each
      calc (∫⁻ t in Ioo a y, φ t) ^ (1 / q)
          ≤ (C ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow h_le_Cq (one_div_pos.2 hq_pos).le
        _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  refine ⟨hmain, ?_⟩
  have hlt_pow : (∫⁻ t in Ioo a y, φ t) ^ (1 / q) < ⊤ := hmain.trans_lt hC_top.lt_top
  by_contra! htop
  rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hq_pos)] at hlt_pow
  exact lt_irrefl ⊤ hlt_pow

private lemma w_ne_zero_of_mul_rpow_lt_top {ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a t : ℝ}
    (hp : 1 < p) (hφt : ν (Icc a t) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1)) < ⊤)
    (hnu0 : ν (Icc a t) ≠ 0) : w t ≠ 0 := fun hwz ↦ by
  have hq_pos : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)
  have hq_gt1 : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.2 hp)]; linarith
  have hnu_pos : 0 < ν (Icc a t) ^ (p / (p - 1)) := by
    by_contra hle
    exact (ENNReal.rpow_eq_zero_iff.1 (nonpos_iff_eq_zero.1 (not_lt.1 hle))).elim
      (fun hn ↦ hnu0 hn.1) fun hn ↦ hq_pos.not_gt hn.2
  exact hφt.ne (by
    rw [hwz, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hnu_pos.ne'])

private lemma ae_nu_eq_zero_of_H_eq_zero {ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b y : ℝ}
    (hp : 1 < p) (hy : y ∈ Icc a b)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ t ∂volume.restrict (Ioo a b), w t ≠ ⊤) :
    let q := p / (p - 1)
    let φ := fun t : ℝ ↦ ν (Icc a t) ^ q * w t ^ (1 - q)
    ∀ᵐ t ∂volume.restrict (Ioo a y), (∫⁻ s in Ioo a t, φ s) = 0 → ν (Icc a t) = 0 := by
  intro q φ
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq_pos : 0 < q := div_pos (zero_lt_one.trans hp) hp1
  have hq_gt_one : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hν_meas : Measurable (fun t : ℝ ↦ ν (Icc a t)) :=
    Monotone.measurable fun _ _ h ↦ measure_mono (Icc_subset_Icc_right h)
  have hφ_meas : AEMeasurable φ (volume.restrict (Ioo a b)) :=
    (hν_meas.aemeasurable.pow_const q).mul (hw_meas.pow_const (1 - q))
  let S : Set ℝ := {t ∈ Ioo a y | ∫⁻ s in Ioo a t, φ s = 0}
  by_cases hS : S.Nonempty
  · have hbdd : BddAbove S := ⟨y, fun _ ht ↦ ht.1.2.le⟩
    set t₀ : ℝ := sSup S
    rcases hS with ⟨u₀, hu₀⟩
    have ha_lt_t₀ : a < t₀ := hu₀.1.1.trans_le (le_csSup hbdd hu₀)
    have hres_t₀ : volume.restrict (Ioo a t₀) ≤ volume.restrict (Ioo a b) :=
      Measure.restrict_mono (s := Ioo a t₀) (s' := Ioo a b)
        (Ioo_subset_Ioo_right ((csSup_le ⟨u₀, hu₀⟩ fun _ ht ↦ ht.1.2.le).trans hy.2)) le_rfl
    have hH0 : ∫⁻ s in Ioo a t₀, φ s = 0 := by
      let tSeq : ℕ → ℝ := fun n ↦ t₀ - (t₀ - a) / ((n : ℝ) + 2)
      have h_each : ∀ n : ℕ, ∫⁻ s in Ioo a (tSeq n), φ s = 0 := fun n ↦ by
        have hpos : 0 < (t₀ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.2 ha_lt_t₀) (by positivity)
        obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup ⟨u₀, hu₀⟩
          (show tSeq n < t₀ from by dsimp only [tSeq]; linarith)
        exact nonpos_iff_eq_zero.1 <|
          (lintegral_mono_set (Ioo_subset_Ioo_right htu.le)).trans huS.2.le
      rw [setLIntegral_Ioo_eq_iSup ha_lt_t₀ (hφ_meas.mono_measure hres_t₀)]
      exact le_antisymm (iSup_le fun n ↦ (h_each n).le) zero_le
    have hnu_ae0 : ∀ᵐ t ∂volume.restrict (Ioo a t₀), ν (Icc a t) = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' (hφ_meas.mono_measure hres_t₀)).1 hH0,
        ae_mono hres_t₀ hw_fin] with t ht0 hwt
      have hw_pow_pos : 0 < w t ^ (1 - q) := by
        rcases eq_or_ne (w t) 0 with hw0 | hw0
        · rw [hw0, ENNReal.zero_rpow_of_neg (by linarith)]; exact ENNReal.zero_lt_top
        · exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hw0) hwt
      have hq0 : ν (Icc a t) ^ q = 0 := by
        by_contra hne; exact (mul_ne_zero hne hw_pow_pos.ne') ht0
      exact (ENNReal.rpow_eq_zero_iff.1 hq0).elim And.left fun h ↦ absurd hq_pos h.2.not_gt
    have hneq_t₀ : ∀ᵐ t ∂volume.restrict (Ioo a y), t ≠ t₀ := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hneq_t₀,
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hnu_ae0)]
      with t ht hne hsub htH
    exact hsub ⟨ht.1, lt_of_le_of_ne (le_csSup hbdd ⟨ht, htH⟩) hne⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht htH
    exact absurd ⟨t, ht, htH⟩ hS

private lemma leftHardyOp_eq_zero_of_H_eq_zero {ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b y : ℝ}
    (hp : 1 < p) (hy : y ∈ Icc a b)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ t ∂volume.restrict (Ioo a b), w t ≠ ⊤)
    (hH0 : ∫⁻ t in Ioo a y, ν (Icc a t) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1)) = 0)
    (f' : ℝ → ℝ) :
    (ν (Icc a b))⁻¹ * ∫⁻ t in Ioo a y, ν (Icc a t) * ‖f' t‖ₑ = 0 := by
  have hae_integrand : ∀ᵐ t ∂volume.restrict (Ioo a y), ν (Icc a t) * ‖f' t‖ₑ = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_nu_eq_zero_of_H_eq_zero (ν := ν) hp hy hw_meas hw_fin] with t ht ht_imp
    have hHt : ∫⁻ s in Ioo a t, ν (Icc a s) ^ (p / (p - 1)) * w s ^ (1 - p / (p - 1)) = 0 :=
      nonpos_iff_eq_zero.1 <| (lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le)).trans hH0.le
    rw [ht_imp hHt, zero_mul]
  rw [lintegral_congr_ae hae_integrand, lintegral_zero, mul_zero]

private def leftHardyOp (ν : Measure ℝ) (a b : ℝ) (f' : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ * ∫⁻ t in Ioo a y, ν (Icc a t) * ‖f' t‖ₑ

private def rightHardyOp (ν : Measure ℝ) (a b : ℝ) (f' : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ * ∫⁻ t in Ioo y b, ν (Icc t b) * ‖f' t‖ₑ

private lemma measurable_leftHardyOp (ν : Measure ℝ) (a b : ℝ) (f' : ℝ → ℝ) :
    Measurable (leftHardyOp ν a b f') :=
  (Monotone.measurable fun _ _ hxy ↦ lintegral_mono_set (Ioo_subset_Ioo_right hxy)).const_mul _

private lemma measurable_rightHardyOp (ν : Measure ℝ) (a b : ℝ) (f' : ℝ → ℝ) :
    Measurable (rightHardyOp ν a b f') :=
  (Antitone.measurable fun _ _ hxy ↦ lintegral_mono_set (Ioo_subset_Ioo_left hxy)).const_mul _

private lemma eLuxemburgNormENN_leftHardy_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b : ℝ}
    (hp : 1 < p)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p)))).toReal))
    (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ x ∂volume.restrict (Ioo a b), w x ≠ ⊤)
    (hKL : poincareLeftConst Φ μ ν w p a b ≠ ⊤) {f' : ℝ → ℝ}
    (hf'_aem : AEStronglyMeasurable f' (volume.restrict (Ioo a b))) :
    eLuxemburgNormENN Φ (leftHardyOp ν a b f') (μ.restrict (Icc a b)) ≤
      poincareC0 Φ * poincareLeftConst Φ μ ν w p a b *
        eLpNorm f' (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w) := by
  let μ₀ : Measure ℝ := μ.restrict (Icc a b)
  let vol₀ : Measure ℝ := volume.restrict (Ioo a b)
  let KL : ℝ≥0∞ := poincareLeftConst Φ μ ν w p a b
  let E : ℝ≥0∞ := eLpNorm f' (ENNReal.ofReal p) (vol₀.withDensity w)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp0 hp1
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.2 ⟨hp, by
    dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  let φ : ℝ → ℝ≥0∞ := fun t ↦ ν (Icc a t) ^ q * w t ^ (1 - q)
  have hν_meas : Measurable (fun t : ℝ ↦ ν (Icc a t)) :=
    Monotone.measurable fun _ _ h ↦ measure_mono (Icc_subset_Icc_right h)
  have hφ_meas : AEMeasurable φ vol₀ :=
    (hν_meas.aemeasurable.pow_const q).mul (hw_meas.pow_const (1 - q))
  have _ : IsFiniteMeasure μ₀ := ⟨by simpa [μ₀, Measure.restrict_apply_univ] using hμ.lt_top⟩
  have hμ_pos_ae : ∀ᵐ y ∂μ₀, 0 < μ (Icc y b) := ae_measure_Icc_pos μ
  rcases eq_or_ne KL 0 with hKL0 | hKL0
  · have hT0 : leftHardyOp ν a b f' =ᵐ[μ₀] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hμ_pos_ae] with y hy hy_pos
      have hH_bd := lintegral_left_hardy_const_le hΦ hp hμ hν0 hν hw_meas hKL hy hy_pos
      have hH0 : ∫⁻ t in Ioo a y, φ t = 0 := by
        have hle0 : (∫⁻ t in Ioo a y, φ t) ^ (1 / q) ≤ 0 := by
          convert hH_bd.1 using 1; simp [KL, hKL0]
        by_contra hne
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hne) hH_bd.2.ne).not_ge hle0
      exact leftHardyOp_eq_zero_of_H_eq_zero hp hy hw_meas hw_fin hH0 f'
    rw [eLuxemburgNormENN_congr_ae hT0, eLuxemburgNormENN_zero hΦ.isYoungFunction.map_zero]
    exact zero_le
  have hE_eq : E = (∫⁻ t in Ioo a b, ‖f' t‖ₑ ^ p * w t) ^ (1 / p) :=
    eLpNorm_withDensity_eq hp0 hf'_aem hw_meas
  rcases eq_or_ne E 0 with hE0 | hE0
  · have hEp0 : ∫⁻ t in Ioo a b, ‖f' t‖ₑ ^ p * w t = 0 := by
      have hle0 : (∫⁻ t in Ioo a b, ‖f' t‖ₑ ^ p * w t) ^ (1 / p) = 0 := hE_eq ▸ hE0
      exact (ENNReal.rpow_eq_zero_iff.1 hle0).elim And.left
        fun h ↦ absurd (one_div_pos.2 hp0) h.2.not_gt
    have hae_fw0 : ∀ᵐ t ∂vol₀, ‖f' t‖ₑ ^ p * w t = 0 :=
      (lintegral_eq_zero_iff' ((hf'_aem.eNorm.pow_const p).mul hw_meas)).1 hEp0
    have hT0 : leftHardyOp ν a b f' =ᵐ[μ₀] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hμ_pos_ae] with y hy hy_pos
      have hH_top := (lintegral_left_hardy_const_le hΦ hp hμ hν0 hν hw_meas hKL hy hy_pos).2
      have hres : volume.restrict (Ioo a y) ≤ vol₀ :=
        Measure.restrict_mono (Ioo_subset_Ioo_right hy.2) le_rfl
      have hae_zero : ∀ᵐ t ∂volume.restrict (Ioo a y), ν (Icc a t) * ‖f' t‖ₑ = 0 := by
        filter_upwards [ae_lt_top' (hφ_meas.mono_measure hres) hH_top.ne,
          ae_mono hres hae_fw0] with t hφt hfw
        rcases eq_or_ne (ν (Icc a t)) 0 with hnu0 | hnu0
        · simp [hnu0]
        · have hw0 : w t ≠ 0 := w_ne_zero_of_mul_rpow_lt_top hp hφt hnu0
          have hfp0 : ‖f' t‖ₑ ^ p = 0 := (mul_eq_zero.1 hfw).resolve_right hw0
          exact (ENNReal.rpow_eq_zero_iff.1 hfp0).elim (fun h ↦ by simp [h])
            fun h ↦ absurd hp0 h.2.not_gt
      simp [leftHardyOp, lintegral_congr_ae hae_zero]
    rw [eLuxemburgNormENN_congr_ae hT0, eLuxemburgNormENN_zero hΦ.isYoungFunction.map_zero]
    exact zero_le
  rcases eq_or_ne E ⊤ with hEtop | hEtop
  · change eLuxemburgNormENN Φ (leftHardyOp ν a b f') μ₀ ≤ poincareC0 Φ * KL * E
    rw [hEtop, ENNReal.mul_top (ENNReal.mul_pos (poincareC0_pos hΦ).ne' hKL0).ne']
    exact le_top
  have hC0_pos : 0 < poincareC0 Φ := poincareC0_pos hΦ
  have hC0_top : poincareC0 Φ < ⊤ := poincareC0_lt_top hΦ
  let c : ℝ≥0∞ := poincareC0 Φ * KL * E
  have hc_pos : 0 < c := ENNReal.mul_pos (ENNReal.mul_pos hC0_pos.ne' hKL0).ne' hE0
  have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC0_top.ne hKL) hEtop
  change eLuxemburgNormENN Φ (leftHardyOp ν a b f') μ₀ ≤ c
  rw [← ENNReal.coe_toNNReal hc_top,
    eLuxemburgNormENN_le_coe_iff hΦ.isYoungFunction
      (measurable_leftHardyOp ν a b f').aemeasurable (ENNReal.toNNReal_pos hc_pos.ne' hc_top),
    ENNReal.coe_toNNReal hc_top]
  have hEp_pos : 0 < E ^ p := ENNReal.rpow_pos (pos_iff_ne_zero.2 hE0) hEtop
  have hEp_top : E ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hEtop
  have hEp_val : E ^ p = ∫⁻ t in Ioo a b, ‖f' t‖ₑ ^ p * w t := by
    rw [hE_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  let dens : ℝ → ℝ≥0∞ := fun t ↦ ‖f' t‖ₑ ^ p * w t / E ^ p
  have hdens_meas : AEMeasurable dens vol₀ :=
    ((hf'_aem.eNorm.pow_const p).mul hw_meas).div_const _
  let P : Measure ℝ := vol₀.withDensity dens
  have hP_univ : P univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [dens, div_eq_mul_inv, mul_comm _ (E ^ p)⁻¹]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hEp_pos.ne'), mul_comm (E ^ p)⁻¹,
      ← hEp_val, ENNReal.mul_inv_cancel hEp_pos.ne' hEp_top]
  have _ : IsProbabilityMeasure P := ⟨hP_univ⟩
  let Γ : ℝ≥0 → ℝ≥0∞ := fun u ↦ Φ (Real.toNNReal ((u : ℝ) ^ (1 / p)))
  have hΓ : IsYoungFunction Γ := isYoungFunction_comp_rpow_inv hΦ hp0 hconv
  let ψ : ℝ → ℝ≥0∞ := fun x ↦ youngInvENN Φ ((μ (Icc x b)) ^ (1 / 2 : ℝ))⁻¹
  have hψ_meas : Measurable ψ := (monotone_youngInvENN Φ).measurable.comp
    (((Antitone.measurable fun _ _ h ↦ measure_mono (Icc_subset_Icc_left h)).pow_const _).inv)
  let H : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t in Ioo a x, φ t
  have hH_mono : Monotone H := fun _ _ hxy ↦ lintegral_mono_set (Ioo_subset_Ioo_right hxy)
  have hH_meas : Measurable H := hH_mono.measurable
  have hy_bound : ∀ᵐ y ∂μ₀, extendYoung Φ (leftHardyOp ν a b f' y / c) ≤
      ∫⁻ t in Ioo a y, (1 / 2 : ℝ≥0∞) * μ (Icc y b) ^ (-1 / 2 : ℝ) *
        μ (Icc t b) ^ (-1 / 2 : ℝ) ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hμ_pos_ae] with y hy hy_pos
    have hHy_bd := lintegral_left_hardy_const_le hΦ hp hμ hν0 hν hw_meas hKL hy hy_pos
    have hHy_top : H y < ⊤ := hHy_bd.2
    have hres_y : volume.restrict (Ioo a y) ≤ vol₀ :=
      Measure.restrict_mono (s := Ioo a y) (s' := Ioo a b) (Ioo_subset_Ioo_right hy.2) le_rfl
    have hφ_fin : ∀ᵐ t ∂volume.restrict (Ioo a y), φ t < ⊤ :=
      ae_lt_top' (hφ_meas.mono_measure hres_y) hHy_top.ne
    let g : ℝ → ℝ≥0∞ := fun t ↦
      if H t = 0 then 0 else ‖f' t‖ₑ * w t ^ (1 / p) * H t ^ (1 / (2 * q))
    let h : ℝ → ℝ≥0∞ := fun t ↦ if H t = 0 then 0 else φ t ^ (1 / q) * H t ^ (-1 / (2 * q))
    have hg_meas : AEMeasurable g (volume.restrict (Ioo a y)) :=
      ((((((hf'_aem.mono_measure hres_y).eNorm).mul
        ((hw_meas.mono_measure hres_y).pow_const (1 / p))).mul
        (hH_meas.aemeasurable.pow_const (1 / (2 * q)))).indicator
        (hH_meas (measurableSet_singleton 0)).compl)).congr <| Eventually.of_forall fun t ↦ by
          by_cases h0 : H t = 0 <;> simp [g, h0]
    have hh_meas : AEMeasurable h (volume.restrict (Ioo a y)) :=
      ((((hφ_meas.mono_measure hres_y).pow_const (1 / q)).mul
        (hH_meas.aemeasurable.pow_const (-1 / (2 * q)))).indicator
        (hH_meas (measurableSet_singleton 0)).compl).congr <| Eventually.of_forall fun t ↦ by
          by_cases h0 : H t = 0 <;> simp [h, h0]
    have hae_prod : ∀ᵐ t ∂volume.restrict (Ioo a y), ν (Icc a t) * ‖f' t‖ₑ = g t * h t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ_fin, ae_mono hres_y hw_fin,
        ae_nu_eq_zero_of_H_eq_zero (ν := ν) hp hy hw_meas hw_fin] with t ht hφt hwt hnu_imp
      by_cases hHt0 : H t = 0
      · simp [g, h, hHt0, hnu_imp hHt0]
      · have hH_cancel : H t ^ (1 / (2 * q)) * H t ^ (-1 / (2 * q)) = 1 := by
          rw [← ENNReal.rpow_add _ _ hHt0 (hH_mono ht.2.le |>.trans_lt hHy_top).ne,
            show 1 / (2 * q) + -1 / (2 * q) = 0 by ring, ENNReal.rpow_zero]
        rcases eq_or_ne (ν (Icc a t)) 0 with hnu0 | hnu0
        · have hφ0 : φ t = 0 := by
            dsimp only [φ]; rw [hnu0, ENNReal.zero_rpow_of_pos hq_pos, zero_mul]
          have hh0 : h t = 0 := by
            dsimp only [h]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hHt0, hφ0,
              ENNReal.zero_rpow_of_pos (one_div_pos.2 hq_pos), zero_mul]
          rw [hnu0, zero_mul, hh0, mul_zero]
        · have hwt0 : w t ≠ 0 := w_ne_zero_of_mul_rpow_lt_top hp hφt hnu0
          have hw_cancel : w t ^ (1 / p) * w t ^ ((1 - q) / q) = 1 := by
            have hexp : 1 / p + (1 - q) / q = 0 := by
              have hcon := hpq.inv_add_inv_eq_one
              field_simp [hp0.ne', hq_pos.ne'] at hcon ⊢; linarith
            rw [← ENNReal.rpow_add _ _ hwt0 hwt, hexp, ENNReal.rpow_zero]
          have hφ_pow : φ t ^ (1 / q) = ν (Icc a t) * w t ^ ((1 - q) / q) := by
            dsimp only [φ]
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq_pos).le, ← ENNReal.rpow_mul,
              mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul, mul_one_div]
          dsimp only [g, h]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hHt0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hHt0, hφ_pow]
          calc ν (Icc a t) * ‖f' t‖ₑ
              = ‖f' t‖ₑ * ν (Icc a t) * (w t ^ (1 / p) * w t ^ ((1 - q) / q)) *
                  (H t ^ (1 / (2 * q)) * H t ^ (-1 / (2 * q))) := by
                rw [hw_cancel, hH_cancel]; ring
            _ = _ := by ring
    have hHolder : ∫⁻ t in Ioo a y, ν (Icc a t) * ‖f' t‖ₑ ≤
        (∫⁻ t in Ioo a y, g t ^ p) ^ (1 / p) * (∫⁻ t in Ioo a y, h t ^ q) ^ (1 / q) := by
      rw [lintegral_congr_ae hae_prod]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo a y)) hpq hg_meas hh_meas
    let σy : Measure ℝ := (volume.restrict (Ioo a y)).withDensity φ
    have hσy_ay : σy (Ioo a y) = H y := by
      rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_self]
    have h_tonelli_y : (∫⁻ t in Ioo a y, h t ^ q) ^ (1 / q) ≤
        2 ^ (1 / q) * (H y ^ (1 / q)) ^ (1 / 2 : ℝ) := by
      let f_ind : ℝ → ℝ≥0∞ := fun t ↦
        if σy (Ioo a t) = 0 then 0 else σy (Ioo a t) ^ (-1 / 2 : ℝ)
      have hh_eq : ∀ t ∈ Ioo a y, h t ^ q = f_ind t * φ t := fun t ht ↦ by
        have hσt : σy (Ioo a t) = H t := by
          rw [withDensity_apply _ measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.2 (Ioo_subset_Ioo_right ht.2.le)]
        dsimp only [f_ind, h]; rw [hσt]
        by_cases hHt0 : H t = 0
        · simp [hHt0, ENNReal.zero_rpow_of_pos hq_pos]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hHt0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hHt0,
            ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul, mul_comm (φ t),
            show (-1 / (2 * q)) * q = -1 / 2 by field_simp [hq_pos.ne']]
      have h_int_h : ∫⁻ t in Ioo a y, h t ^ q ≤ 2 * H y ^ (1 / 2 : ℝ) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo hh_eq]
        have hσ_meas : Measurable (fun t : ℝ ↦ σy (Ioo a t)) :=
          Monotone.measurable fun _ _ h ↦ measure_mono (Ioo_subset_Ioo_right h)
        have hm_fn : Measurable f_ind :=
          Measurable.ite (hσ_meas (measurableSet_singleton 0)) measurable_const
            (hσ_meas.pow_const _)
        have h_step := setLIntegral_withDensity_eq_lintegral_mul₀ (hφ_meas.mono_measure hres_y)
          hm_fn.aemeasurable (s := Ioo a y) measurableSet_Ioo
        rw [Measure.restrict_restrict measurableSet_Ioo, inter_self] at h_step
        have h_wd : ∫⁻ t in Ioo a y, f_ind t * φ t = ∫⁻ t in Ioo a y, f_ind t ∂σy := by
          rw [show (∫⁻ t in Ioo a y, f_ind t ∂σy) = ∫⁻ t in Ioo a y, φ t * f_ind t from h_step]
          exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
        rw [h_wd, ← hσy_ay]
        exact lintegral_measure_Ioo_rpow_neg_half_le σy (hσy_ay.symm ▸ hHy_top.ne)
      calc (∫⁻ t in Ioo a y, h t ^ q) ^ (1 / q)
          ≤ (2 * H y ^ (1 / 2 : ℝ)) ^ (1 / q) :=
            ENNReal.rpow_le_rpow h_int_h (one_div_pos.2 hq_pos).le
        _ = 2 ^ (1 / q) * (H y ^ (1 / q)) ^ (1 / 2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq_pos).le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (1 / 2 : ℝ) (1 / q)]
    let A : ℝ≥0∞ := KL * ν (Icc a b)
    have hA_top : A ≠ ⊤ := ENNReal.mul_ne_top hKL hν
    have hHy_pow : (H y ^ (1 / q)) ^ (1 / 2 : ℝ) ≤ A ^ (1 / 2 : ℝ) * ψ y := by
      refine (ENNReal.rpow_le_rpow hHy_bd.1 (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hg_bound : ∀ t ∈ Ioo a y,
        g t ^ p ≤ A ^ (p / 2 : ℝ) * (‖f' t‖ₑ ^ p * w t * ψ t ^ p) := fun t ht ↦ by
      have ht_ab : t ∈ Ioo a b := Ioo_subset_Ioo_right hy.2 ht
      have ht_pos : 0 < μ (Icc t b) :=
        lt_of_lt_of_le hy_pos (measure_mono (Icc_subset_Icc_left ht.2.le))
      have hHt_bd := (lintegral_left_hardy_const_le hΦ hp hμ hν0 hν hw_meas hKL
        ⟨ht_ab.1.le, ht_ab.2.le⟩ ht_pos).1
      dsimp only [g]
      by_cases hHt0 : H t = 0
      · simp [hHt0, ENNReal.zero_rpow_of_pos hp0]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hHt0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          show 1 / (2 * q) * p = 1 / q * (p / 2) by ring, ENNReal.rpow_mul]
        have hpow_le : (H t ^ (1 / q)) ^ (p / 2) ≤ A ^ (p / 2) * ψ t ^ p := by
          refine (ENNReal.rpow_le_rpow hHt_bd (by positivity)).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (p / 2) = p by ring]
        calc ‖f' t‖ₑ ^ p * w t * (H t ^ (1 / q)) ^ (p / 2)
            ≤ ‖f' t‖ₑ ^ p * w t * (A ^ (p / 2) * ψ t ^ p) :=
              mul_le_mul_of_nonneg_left hpow_le zero_le
          _ = A ^ (p / 2) * (‖f' t‖ₑ ^ p * w t * ψ t ^ p) := by ring
    have hg_int_bound : (∫⁻ t in Ioo a y, g t ^ p) ^ (1 / p) ≤
        A ^ (1 / 2 : ℝ) * E * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p) := by
      have hP_int : ∫⁻ t in Ioo a y, ‖f' t‖ₑ ^ p * w t * ψ t ^ p =
          E ^ p * ∫⁻ t in Ioo a y, ψ t ^ p ∂P := by
        rw [setLIntegral_withDensity_eq_lintegral_mul₀ hdens_meas
            (hψ_meas.pow_const p).aemeasurable measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Ioo_right hy.2), ← lintegral_const_mul' _ _ hEp_top]
        refine lintegral_congr fun t ↦ ?_
        have h1 : E ^ p * (E ^ p)⁻¹ = 1 := ENNReal.mul_inv_cancel hEp_pos.ne' hEp_top
        simp only [Pi.mul_apply, dens, div_eq_mul_inv]
        rw [← mul_one (‖f' t‖ₑ ^ p * w t * ψ t ^ p), ← h1]; ring
      calc (∫⁻ t in Ioo a y, g t ^ p) ^ (1 / p)
          ≤ (∫⁻ t in Ioo a y, A ^ (p / 2 : ℝ) * (‖f' t‖ₑ ^ p * w t * ψ t ^ p)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioo hg_bound)
              (one_div_pos.2 hp0).le
        _ = (A ^ (p / 2 : ℝ) * (E ^ p * ∫⁻ t in Ioo a y, ψ t ^ p ∂P)) ^ (1 / p) := by
            rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_top), hP_int]
        _ = A ^ (1 / 2 : ℝ) * E * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp0).le,
              ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp0).le, ← ENNReal.rpow_mul,
              show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
              ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc]
    have hT1_bound : leftHardyOp ν a b f' y / c ≤
        (∫⁻ t in Ioo a y, (youngInvENN Φ (1 / 2) * ψ y * ψ t) ^ p ∂P) ^ (1 / p) := by
      have hA_half : A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) = A := by
        rw [← ENNReal.rpow_add _ _ (ENNReal.mul_pos hKL0 hν0.ne').ne' hA_top,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      have hc_inv : c⁻¹ = (2 : ℝ≥0∞)⁻¹ * youngInvENN Φ (1 / 2) * KL⁻¹ * E⁻¹ := by
        dsimp only [c]
        rw [ENNReal.mul_inv (Or.inl (ENNReal.mul_pos hC0_pos.ne' hKL0).ne')
            (Or.inl (ENNReal.mul_ne_top hC0_top.ne hKL)),
          ENNReal.mul_inv (Or.inl hC0_pos.ne') (Or.inl hC0_top.ne), poincareC0_def,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_inv]
      have h2_le : (2 : ℝ≥0∞) ^ (1 / q) * (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
        have hrp := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          ((one_div_le hq_pos zero_lt_one).2 (by linarith))
        exact (mul_le_mul_of_nonneg_right hrp zero_le).trans_eq
          (by rw [ENNReal.rpow_one, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
      have hT1_le_mul : leftHardyOp ν a b f' y ≤
          KL * E * 2 ^ (1 / q) * ψ y * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p) := by
        calc leftHardyOp ν a b f' y
            ≤ (ν (Icc a b))⁻¹ * ((A ^ (1 / 2 : ℝ) * E * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p)) *
                (2 ^ (1 / q) * (A ^ (1 / 2 : ℝ) * ψ y))) :=
              mul_le_mul_of_nonneg_left
                (hHolder.trans (mul_le_mul' hg_int_bound (h_tonelli_y.trans
                  (mul_le_mul_of_nonneg_left hHy_pow zero_le)))) zero_le
          _ = ((ν (Icc a b))⁻¹ * (A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ))) * E * 2 ^ (1 / q) * ψ y *
                (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p) := by ring
          _ = KL * E * 2 ^ (1 / q) * ψ y * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p) := by
              rw [hA_half]; dsimp only [A]
              rw [mul_comm KL _, ← mul_assoc, ENNReal.inv_mul_cancel hν0.ne' hν, one_mul]
      have h_pull : youngInvENN Φ (1 / 2) * ψ y * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p) =
          (∫⁻ t in Ioo a y, (youngInvENN Φ (1 / 2) * ψ y * ψ t) ^ p ∂P) ^ (1 / p) := by
        have hconst_top : (youngInvENN Φ (1 / 2) * ψ y) ^ p ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hp0.le <| ENNReal.mul_ne_top
            (hΦ.youngInvENN_lt_top (ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num))).ne
            (hΦ.youngInvENN_lt_top <| ENNReal.inv_lt_top.2 <| ENNReal.rpow_pos hy_pos
              (ne_top_of_le_ne_top hμ (measure_mono (Icc_subset_Icc_left hy.1)))).ne
        have hfn : ∀ t, (youngInvENN Φ (1 / 2) * ψ y * ψ t) ^ p =
            (youngInvENN Φ (1 / 2) * ψ y) ^ p * ψ t ^ p := fun t ↦
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        simp_rw [hfn, lintegral_const_mul' _ _ hconst_top,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp0).le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      calc leftHardyOp ν a b f' y / c
          ≤ (KL * E * 2 ^ (1 / q) * ψ y * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p)) *
              ((2 : ℝ≥0∞)⁻¹ * youngInvENN Φ (1 / 2) * KL⁻¹ * E⁻¹) := by
            rw [div_eq_mul_inv, hc_inv]; exact mul_le_mul_of_nonneg_right hT1_le_mul zero_le
        _ = (KL * KL⁻¹) * (E * E⁻¹) * (2 ^ (1 / q) * (2 : ℝ≥0∞)⁻¹) *
              (youngInvENN Φ (1 / 2) * ψ y * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p)) := by ring
        _ ≤ 1 * 1 * 1 *
              (youngInvENN Φ (1 / 2) * ψ y * (∫⁻ t in Ioo a y, ψ t ^ p ∂P) ^ (1 / p)) := by
            rw [ENNReal.mul_inv_cancel hKL0 hKL, ENNReal.mul_inv_cancel hE0 hEtop]; gcongr
        _ = (∫⁻ t in Ioo a y, (youngInvENN Φ (1 / 2) * ψ y * ψ t) ^ p ∂P) ^ (1 / p) := by
            simp only [one_mul, h_pull]
    let Qy : ℝ → ℝ≥0∞ := (Ioo a y).indicator fun t ↦ (youngInvENN Φ (1 / 2) * ψ y * ψ t) ^ p
    have hQy_meas : AEMeasurable Qy P :=
      (((hψ_meas.const_mul _).pow_const p).indicator measurableSet_Ioo).aemeasurable
    have hJensen :
        extendYoung Φ (leftHardyOp ν a b f' y / c) ≤ ∫⁻ t, extendYoung Γ (Qy t) ∂P := by
      have hQy_eq :
          ∫⁻ t in Ioo a y, (youngInvENN Φ (1 / 2) * ψ y * ψ t) ^ p ∂P = ∫⁻ t, Qy t ∂P :=
        (lintegral_indicator measurableSet_Ioo _).symm
      calc extendYoung Φ (leftHardyOp ν a b f' y / c)
          ≤ extendYoung Φ ((∫⁻ t, Qy t ∂P) ^ (1 / p)) :=
            hΦ.isYoungFunction.monotone_extendYoung
              (hT1_bound.trans_eq (congrArg (· ^ (1 / p)) hQy_eq))
        _ = extendYoung Γ (∫⁻ t, Qy t ∂P) := (extendYoung_comp_rpow_inv Φ hp0 _).symm
        _ ≤ ∫⁻ t, extendYoung Γ (Qy t) ∂P := hΓ.extendYoung_lintegral_le hQy_meas
    refine hJensen.trans ?_
    rw [← lintegral_indicator measurableSet_Ioo]
    have hmul_ext := hsub.extendYoung_mul_le hΦ.isYoungFunction.map_zero
      fun _ hr ↦ hΦ.pos_of_pos hr
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ Ioo a y
    · rw [indicator_of_mem ht]; dsimp only [Qy]
      rw [indicator_of_mem ht, extendYoung_comp_rpow_inv Φ hp0,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      calc extendYoung Φ (youngInvENN Φ (1 / 2) * ψ y * ψ t)
          ≤ extendYoung Φ (youngInvENN Φ (1 / 2) * ψ y) * extendYoung Φ (ψ t) := hmul_ext _ _
        _ ≤ (extendYoung Φ (youngInvENN Φ (1 / 2)) * extendYoung Φ (ψ y)) *
              extendYoung Φ (ψ t) := mul_le_mul_of_nonneg_right (hmul_ext _ _) zero_le
        _ = (1 / 2 : ℝ≥0∞) * μ (Icc y b) ^ (-1 / 2 : ℝ) * μ (Icc t b) ^ (-1 / 2 : ℝ) := by
            simp only [ψ, hΦ.extendYoung_youngInvENN]
            simp_rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, ENNReal.rpow_neg]
    · rw [indicator_of_notMem ht]; dsimp only [Qy]
      rw [indicator_of_notMem ht, extendYoung_zero hΓ.map_zero]
  let Fswap : ℝ → ℝ → ℝ≥0∞ := fun y t ↦
    if t ∈ Ioo a y then (1 / 2 : ℝ≥0∞) * μ (Icc y b) ^ (-1 / 2 : ℝ) * μ (Icc t b) ^ (-1 / 2 : ℝ)
    else 0
  have hFswap_meas : Measurable (Function.uncurry Fswap) := by
    have hm : ∀ (g : ℝ × ℝ → ℝ), Measurable g → Measurable (fun p : ℝ × ℝ ↦ μ (Icc (g p) b)) :=
      fun _ hg ↦ (Antitone.measurable fun _ _ h ↦ measure_mono (Icc_subset_Icc_left h)).comp hg
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
      ((((hm _ measurable_fst).pow_const _).const_mul _).mul
        ((hm _ measurable_snd).pow_const _)) measurable_const
  have h_inner_y : ∀ y, ∫⁻ t in Ioo a y, (1 / 2 : ℝ≥0∞) * μ (Icc y b) ^ (-1 / 2 : ℝ) *
      μ (Icc t b) ^ (-1 / 2 : ℝ) ∂P = ∫⁻ t, Fswap y t ∂P := fun y ↦ by
    rw [← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun t ↦ by dsimp only [Fswap]; by_cases ht : t ∈ Ioo a y <;> simp [ht]
  have h_outer_t : ∀ᵐ t ∂P, ∫⁻ y, Fswap y t ∂μ₀ ≤ 1 := by
    filter_upwards [(withDensity_absolutelyContinuous vol₀ dens).ae_le
      (ae_restrict_mem measurableSet_Ioo)] with t ht
    rcases eq_or_ne (μ (Icc t b)) 0 with hμt0 | hμt0
    · have hae_not : ∀ᵐ y ∂μ₀, y ∉ Icc t b := by
        rw [ae_iff]; simp only [not_not, ofPred_mem_eq]
        exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hμt0.le)
      have hzero : ∀ᵐ y ∂μ₀, Fswap y t = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hae_not] with y hy hy_not
        dsimp only [Fswap]; rw [ite_eq_right_iff.mpr fun hmem ↦ absurd ⟨hmem.2.le, hy.2⟩ hy_not]
      rw [lintegral_congr_ae hzero, lintegral_zero]; exact zero_le
    · have hμt_pos : 0 < μ (Icc t b) := pos_iff_ne_zero.2 hμt0
      have hμt_top : μ (Icc t b) ≠ ⊤ :=
        ne_top_of_le_ne_top hμ (measure_mono (Icc_subset_Icc_left ht.1.le))
      have hconst_top : (1 / 2 : ℝ≥0∞) * μ (Icc t b) ^ (-1 / 2 : ℝ) ≠ ⊤ := by
        refine ENNReal.mul_ne_top (by norm_num) ?_
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos hμt_pos hμt_top).ne'
      have h_le_Icc : ∫⁻ y, Fswap y t ∂μ₀ ≤
          ∫⁻ y in Icc t b, (1 / 2 : ℝ≥0∞) * μ (Icc t b) ^ (-1 / 2 : ℝ) *
            μ (Icc y b) ^ (-1 / 2 : ℝ) ∂μ := by
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ Icc a b
        · rw [indicator_of_mem hy]; dsimp only [Fswap]
          by_cases hty : t ∈ Ioo a y
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hty h,
              indicator_of_mem (show y ∈ Icc t b from ⟨hty.2.le, hy.2⟩)]
            ring_nf; exact le_rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hty]; exact zero_le
        · rw [indicator_of_notMem hy]; exact zero_le
      calc ∫⁻ y, Fswap y t ∂μ₀
          ≤ ((1 / 2 : ℝ≥0∞) * μ (Icc t b) ^ (-1 / 2 : ℝ)) *
              ∫⁻ y in Icc t b, μ (Icc y b) ^ (-1 / 2 : ℝ) ∂μ :=
            h_le_Icc.trans_eq (lintegral_const_mul' _ _ hconst_top)
        _ ≤ ((1 / 2 : ℝ≥0∞) * μ (Icc t b) ^ (-1 / 2 : ℝ)) * (2 * μ (Icc t b) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (lintegral_measure_Icc_rpow_neg_half_le μ hμ ⟨ht.1.le, ht.2.le⟩) zero_le
        _ = ((1 / 2 : ℝ≥0∞) * 2) *
              (μ (Icc t b) ^ (-1 / 2 : ℝ) * μ (Icc t b) ^ (1 / 2 : ℝ)) := by ring
        _ = 1 := by
            rw [← ENNReal.rpow_add _ _ hμt_pos.ne' hμt_top,
              show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, ENNReal.rpow_zero, mul_one,
              one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  calc ∫⁻ y, extendYoung Φ (leftHardyOp ν a b f' y / c) ∂μ₀
      ≤ ∫⁻ y, (∫⁻ t, Fswap y t ∂P) ∂μ₀ :=
        (lintegral_mono_ae hy_bound).trans_eq (lintegral_congr h_inner_y)
    _ = ∫⁻ t, (∫⁻ y, Fswap y t ∂μ₀) ∂P := lintegral_lintegral_swap hFswap_meas.aemeasurable
    _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae h_outer_t
    _ = 1 := by simp [hP_univ]

private lemma eLuxemburgNormENN_rightHardy_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b : ℝ}
    (hp : 1 < p)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p)))).toReal))
    (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ x ∂volume.restrict (Ioo a b), w x ≠ ⊤)
    (hKR : poincareRightConst Φ μ ν w p a b ≠ ⊤) {f' : ℝ → ℝ}
    (hf'_aem : AEStronglyMeasurable f' (volume.restrict (Ioo a b))) :
    eLuxemburgNormENN Φ (rightHardyOp ν a b f') (μ.restrict (Icc a b)) ≤
      poincareC0 Φ * poincareRightConst Φ μ ν w p a b *
        eLpNorm f' (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w) := by
  let σ : ℝ → ℝ := fun t ↦ a + b - t
  have hσ_meas : Measurable σ := measurable_const.sub measurable_id
  let e : ℝ ≃ᵐ ℝ := ⟨⟨σ, σ, fun t ↦ sub_sub_cancel (a + b) t, fun t ↦ sub_sub_cancel (a + b) t⟩,
    hσ_meas, hσ_meas⟩
  have hσ_Ioo : σ ⁻¹' Ioo a b = Ioo a b := by
    ext t; simp only [mem_preimage, mem_Ioo, σ]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hσ_Icc : σ ⁻¹' Icc a b = Icc a b := by
    ext t; simp only [mem_preimage, mem_Icc, σ]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have he_vol : MeasurePreserving σ volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left (a + b)
  let vol₀ : Measure ℝ := volume.restrict (Ioo a b)
  have he_vol₀ : MeasurePreserving σ vol₀ vol₀ := ⟨hσ_meas, by
    ext s hs
    rw [Measure.map_apply hσ_meas hs, Measure.restrict_apply (hσ_meas hs), ← hσ_Ioo,
      ← preimage_inter, ← Measure.map_apply hσ_meas (hs.inter measurableSet_Ioo),
      he_vol.map_eq, ← Measure.restrict_apply hs]⟩
  let μ' : Measure ℝ := μ.map σ
  let ν' : Measure ℝ := ν.map σ
  let w' : ℝ → ℝ≥0∞ := fun t ↦ w (σ t)
  let g' : ℝ → ℝ := fun t ↦ f' (σ t)
  have hμ' : μ' (Icc a b) ≠ ⊤ := by rwa [Measure.map_apply hσ_meas measurableSet_Icc, hσ_Icc]
  have hν'0 : 0 < ν' (Icc a b) := by rwa [Measure.map_apply hσ_meas measurableSet_Icc, hσ_Icc]
  have hν' : ν' (Icc a b) ≠ ⊤ := by rwa [Measure.map_apply hσ_meas measurableSet_Icc, hσ_Icc]
  have hw'_meas : AEMeasurable w' vol₀ :=
    hw_meas.comp_quasiMeasurePreserving he_vol₀.quasiMeasurePreserving
  have hw'_fin : ∀ᵐ x ∂vol₀, w' x ≠ ⊤ := e.measurableEmbedding.ae_map_iff.1 <| by
    change ∀ᵐ x ∂Measure.map σ vol₀, w x ≠ ⊤; rwa [he_vol₀.map_eq]
  have hKL' : poincareLeftConst Φ μ' ν' w' p a b ≠ ⊤ := by
    rwa [← poincareRightConst_reflect Φ μ ν w p a b]
  have hg'_aem : AEStronglyMeasurable g' vol₀ :=
    hf'_aem.comp_quasiMeasurePreserving he_vol₀.quasiMeasurePreserving
  have h_left := eLuxemburgNormENN_leftHardy_le hΦ hsub hp hconv hμ' hν'0 hν' hw'_meas hw'_fin
    hKL' hg'_aem
  have hLHS : eLuxemburgNormENN Φ (leftHardyOp ν' a b g') (μ'.restrict (Icc a b)) =
      eLuxemburgNormENN Φ (rightHardyOp ν a b f') (μ.restrict (Icc a b)) := by
    have hμ_res : μ'.restrict (Icc a b) = (μ.restrict (Icc a b)).map σ := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.map_apply hσ_meas (hs.inter measurableSet_Icc),
        Measure.map_apply hσ_meas hs, Measure.restrict_apply (hσ_meas hs), preimage_inter, hσ_Icc]
    have hpt : ∀ y : ℝ, leftHardyOp ν' a b g' (σ y) = rightHardyOp ν a b f' y := fun y ↦ by
      dsimp only [leftHardyOp, rightHardyOp]
      rw [Measure.map_apply hσ_meas measurableSet_Icc, hσ_Icc]
      congr 1
      let G : ℝ → ℝ≥0∞ := (Ioo y b).indicator (fun t ↦ ν (Icc t b) * ‖f' t‖ₑ)
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      have heq_G : ∀ s : ℝ,
          (Ioo a (σ y)).indicator (fun s ↦ ν' (Icc a s) * ‖g' s‖ₑ) s = G (σ s) := fun s ↦ by
        have hs_mem : s ∈ Ioo a (σ y) ↔ σ s ∈ Ioo y b := by
          simp only [mem_Ioo, σ]
          exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
            fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
        have hpre_s : σ ⁻¹' Icc a s = Icc (σ s) b := by
          ext u; simp only [mem_preimage, mem_Icc, σ]
          exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
            fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
        by_cases hs : s ∈ Ioo a (σ y)
        · dsimp only [G, ν', g']
          rw [indicator_of_mem hs, indicator_of_mem (hs_mem.1 hs),
            Measure.map_apply hσ_meas measurableSet_Icc, hpre_s]
        · dsimp only [G]; rw [indicator_of_notMem hs, indicator_of_notMem (mt hs_mem.2 hs)]
      simp_rw [heq_G]; exact (he_vol.lintegral_map_equiv G e).symm
    rw [hμ_res, eLuxemburgNormENN_def, eLuxemburgNormENN_def]
    congr 1; ext c; congr 1; ext hc
    have hm_z : Measurable (fun z ↦ extendYoung Φ (leftHardyOp ν' a b g' z / (c : ℝ≥0∞))) :=
      hΦ.isYoungFunction.measurable_extendYoung.comp
        ((measurable_leftHardyOp ν' a b g').div_const _)
    have hint_eq :
        ∫⁻ z, extendYoung Φ (leftHardyOp ν' a b g' z / (c : ℝ≥0∞))
          ∂((μ.restrict (Icc a b)).map σ) =
        ∫⁻ y, extendYoung Φ (rightHardyOp ν a b f' y / (c : ℝ≥0∞))
          ∂(μ.restrict (Icc a b)) := by
      rw [lintegral_map hm_z hσ_meas]
      exact lintegral_congr fun y ↦ by rw [hpt y]
    rw [hint_eq]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hRHS_E : eLpNorm g' (ENNReal.ofReal p) (vol₀.withDensity w') =
      eLpNorm f' (ENNReal.ofReal p) (vol₀.withDensity w) := by
    rw [eLpNorm_withDensity_eq hp0 hg'_aem hw'_meas, eLpNorm_withDensity_eq hp0 hf'_aem hw_meas]
    congr 1; exact (he_vol₀.lintegral_map_equiv (fun t ↦ ‖f' t‖ₑ ^ p * w t) e).symm
  rwa [hLHS, ← poincareRightConst_reflect Φ μ ν w p a b, hRHS_E] at h_left

/-- **$p > 1$ weighted Orlicz–Poincaré sufficiency**: for an invertible submultiplicative Young
function `Φ` such that `t ↦ Φ(t^{1/p})` is convex on `[0, ∞)` and finite `poincareConst`,
`‖f - (ν [a, b])⁻¹ ∫_{[a, b]} f dν‖_{L^Φ(μ|[a, b])} ≤ C₀(Φ) K_{p, Φ} ‖f'‖_{L^p(w dx)}`. -/
theorem poincare_of_one_lt {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b : ℝ}
    (hp : 1 < p)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p)))).toReal))
    (hab : a < b) (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ x ∂volume.restrict (Ioo a b), w x ≠ ⊤)
    (hK : poincareConst Φ μ ν w p a b ≠ ⊤) {f f' : ℝ → ℝ}
    (hf_int : IntervalIntegrable f' volume a b)
    (hf_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t) :
    eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
      poincareC0 Φ * poincareConst Φ μ ν w p a b *
        eLpNorm f' (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w) := by
  rw [poincareConst_of_one_lt hp] at hK ⊢
  have hKL : poincareLeftConst Φ μ ν w p a b ≠ ⊤ := fun h ↦ hK (by simp [h])
  have hKR : poincareRightConst Φ μ ν w p a b ≠ ⊤ := fun h ↦ hK (by simp [h])
  have hf'_aem : AEStronglyMeasurable f' (volume.restrict (Ioo a b)) :=
    ((intervalIntegrable_iff.1 hf_int).mono_set (by
      rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self)).aestronglyMeasurable
  have hc_enorm : ‖(ν.real (Icc a b))⁻¹‖ₑ = (ν (Icc a b))⁻¹ := by
    have hν_pos : 0 < ν.real (Icc a b) := ENNReal.toReal_pos hν0.ne' hν
    rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hν_pos.le), ENNReal.ofReal_inv_of_pos hν_pos,
      measureReal_def, ENNReal.ofReal_toReal hν]
  have hae_pt : ∀ᵐ y ∂(μ.restrict (Icc a b)),
      ‖f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν‖ₑ ≤
        leftHardyOp ν a b f' y + rightHardyOp ν a b f' y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [sub_setAverage_eq_integral_oneDimPoincareKernel hab hν0 hν hf_int hf_ftc hy,
      eNorm_mul, hc_enorm]
    have hneq_y : ∀ᵐ x ∂volume.restrict (Ioo a b), x ≠ y := by
      rw [ae_iff]; simp [measure_singleton]
    have hae_ker : ∀ᵐ x ∂volume.restrict (Ioo a b),
        ‖oneDimPoincareKernel ν a b x y * f' x‖ₑ ≤
          (Ioo a y).indicator (fun t ↦ ν (Icc a t) * ‖f' t‖ₑ) x +
            (Ioo y b).indicator (fun t ↦ ν (Icc t b) * ‖f' t‖ₑ) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hneq_y] with x hx hxy
      rw [eNorm_mul]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [indicator_of_mem (show x ∈ Ioo a y from ⟨hx.1, hlt⟩),
          indicator_of_notMem fun (h : x ∈ Ioo y b) ↦ hlt.not_ge h.1.le, add_zero,
          oneDimPoincareKernel_of_gt hlt hy.2, measureReal_def,
          Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top hν
            (measure_mono (Icc_subset_Icc_right hx.2.le)))]
      · rw [indicator_of_notMem fun (h : x ∈ Ioo a y) ↦ hgt.not_ge h.2.le,
          indicator_of_mem (show x ∈ Ioo y b from ⟨hgt, hx.2⟩), zero_add,
          oneDimPoincareKernel_of_lt hy.1 hgt, eNorm_neg, measureReal_def,
          Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top hν
            (measure_mono (Icc_subset_Icc_left hx.1.le)))]
    have hm_left : AEMeasurable (fun t ↦ (Ioo a y).indicator (fun t ↦ ν (Icc a t) * ‖f' t‖ₑ) t)
        (volume.restrict (Ioo a b)) :=
      ((Monotone.measurable fun _ _ h ↦ measure_mono (Icc_subset_Icc_right h)).aemeasurable.mul
        hf'_aem.eNorm).indicator measurableSet_Ioo
    have h_int_bound : ∫⁻ x in Ioo a b, ‖oneDimPoincareKernel ν a b x y * f' x‖ₑ ≤
        (∫⁻ t in Ioo a y, ν (Icc a t) * ‖f' t‖ₑ) + (∫⁻ t in Ioo y b, ν (Icc t b) * ‖f' t‖ₑ) := by
      refine (lintegral_mono_ae hae_ker).trans ?_
      rw [lintegral_add_left' hm_left, lintegral_indicator measurableSet_Ioo,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo_right hy.2), inter_eq_left.2 (Ioo_subset_Ioo_left hy.1)]
    calc (ν (Icc a b))⁻¹ * ‖∫ x in Ioo a b, oneDimPoincareKernel ν a b x y * f' x‖ₑ
        ≤ (ν (Icc a b))⁻¹ * ∫⁻ x in Ioo a b, ‖oneDimPoincareKernel ν a b x y * f' x‖ₑ :=
          mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
      _ ≤ (ν (Icc a b))⁻¹ * ((∫⁻ t in Ioo a y, ν (Icc a t) * ‖f' t‖ₑ) +
            ∫⁻ t in Ioo y b, ν (Icc t b) * ‖f' t‖ₑ) :=
          mul_le_mul_of_nonneg_left h_int_bound zero_le
      _ = leftHardyOp ν a b f' y + rightHardyOp ν a b f' y := by
          dsimp only [leftHardyOp, rightHardyOp]; rw [mul_add]
  have hL := eLuxemburgNormENN_leftHardy_le hΦ hsub hp hconv hμ hν0 hν hw_meas hw_fin hKL hf'_aem
  have hR := eLuxemburgNormENN_rightHardy_le hΦ hsub hp hconv hμ hν0 hν hw_meas hw_fin hKR hf'_aem
  rw [← eLuxemburgNormENN_enorm_eq]
  calc eLuxemburgNormENN Φ
        (fun y ↦ ‖f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν‖ₑ)
        (μ.restrict (Icc a b))
      ≤ eLuxemburgNormENN Φ (leftHardyOp ν a b f' + rightHardyOp ν a b f')
          (μ.restrict (Icc a b)) := eLuxemburgNormENN_mono_ae hΦ.isYoungFunction hae_pt
    _ ≤ eLuxemburgNormENN Φ (leftHardyOp ν a b f') (μ.restrict (Icc a b)) +
          eLuxemburgNormENN Φ (rightHardyOp ν a b f') (μ.restrict (Icc a b)) :=
        eLuxemburgNormENN_add_le hΦ.isYoungFunction
          (measurable_leftHardyOp ν a b f').aemeasurable
          (measurable_rightHardyOp ν a b f').aemeasurable
    _ ≤ poincareC0 Φ * (poincareLeftConst Φ μ ν w p a b + poincareRightConst Φ μ ν w p a b) *
          eLpNorm f' (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w) :=
        (add_le_add hL hR).trans_eq (by ring)

/-- **Unified `1 ≤ p` weighted Orlicz–Poincaré sufficiency**: combines the sharp `p = 1` and
Muckenhoupt–Hardy `p > 1` inequalities under a single statement. -/
theorem poincare_of_one_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b : ℝ}
    (hp : 1 ≤ p)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p)))).toReal))
    (hab : a < b) (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ x ∂volume.restrict (Ioo a b), w x ≠ ⊤)
    (hK : poincareConst Φ μ ν w p a b ≠ ⊤) {f f' : ℝ → ℝ}
    (hf_int : IntervalIntegrable f' volume a b)
    (hf_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t) :
    eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
      (if p = 1 then 1 else poincareC0 Φ) * poincareConst Φ μ ν w p a b *
        eLpNorm f' (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [↓reduceIte, one_mul, poincareConst_one, ENNReal.ofReal_one]
    rw [poincareConst_one] at hK
    exact poincare_one hΦ.isYoungFunction hab hμ hν0 hν hw_meas hw_fin hK hf_int hf_ftc
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1.ne']
    exact poincare_of_one_lt hΦ hsub hp1 hconv hab hμ hν0 hν hw_meas hw_fin hK hf_int hf_ftc

/-- **Lipschitz weighted Orlicz–Poincaré sufficiency**: applies `poincare_of_one_le` directly
to any function `f` that is Lipschitz on `[a, b]` with derivative `deriv f`. -/
theorem poincare_of_one_le_lipschitzOn {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞} {p a b : ℝ}
    (hp : 1 ≤ p)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p)))).toReal))
    (hab : a < b) (hμ : μ (Icc a b) ≠ ⊤) (hν0 : 0 < ν (Icc a b)) (hν : ν (Icc a b) ≠ ⊤)
    (hw_meas : AEMeasurable w (volume.restrict (Ioo a b)))
    (hw_fin : ∀ᵐ x ∂volume.restrict (Ioo a b), w x ≠ ⊤)
    (hK : poincareConst Φ μ ν w p a b ≠ ⊤) {Klip : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith Klip f (Icc a b)) :
    eLuxemburgNorm Φ (fun y ↦ f y - (ν.real (Icc a b))⁻¹ * ∫ z in Icc a b, f z ∂ν)
        (μ.restrict (Icc a b)) ≤
      (if p = 1 then 1 else poincareC0 Φ) * poincareConst Φ μ ν w p a b *
        eLpNorm (deriv f) (ENNReal.ofReal p) ((volume.restrict (Ioo a b)).withDensity w) := by
  have hf_ac : AbsolutelyContinuousOnInterval f a b :=
    (uIcc_of_le hab.le ▸ hf).absolutelyContinuousOnInterval
  have hf_int : IntervalIntegrable (deriv f) volume a b :=
    hf_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hf_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, deriv f t := fun x hx ↦ by
    have hsub_x : uIcc a x ⊆ uIcc a b :=
      uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hab.le).symm ▸ hx)
    exact (hf_ac.mono hsub_x).integral_deriv_eq_sub_of_finiteDimensional.symm
  exact poincare_of_one_le hΦ hsub hp hconv hab hμ hν0 hν hw_meas hw_fin hK hf_int hf_ftc

/-- **Convexity bridge for power Young functions**: whenever `1 ≤ p` and `p ≤ q`, the composition
`t ↦ (powerYoung q (Real.toNNReal (t ^ (1 / p)))).toReal` equals `t ↦ t ^ (q / p)` on `[0, ∞)` and
is therefore convex on `[0, ∞)`. -/
theorem convexOn_powerYoung_rpow_inv {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ConvexOn ℝ (Ici (0 : ℝ))
      (fun t : ℝ ↦ (powerYoung q (Real.toNNReal (t ^ (1 / p)))).toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (convexOn_rpow ((one_le_div hp0).2 hpq)).congr fun t ht ↦ ?_
  have hrp0 : 0 ≤ t ^ (1 / p) := Real.rpow_nonneg ht _
  rw [powerYoung_apply, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hrp0,
    ENNReal.ofReal_rpow_of_nonneg hrp0 (zero_le_one.trans hp |>.trans hpq),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hrp0 _), ← Real.rpow_mul ht, one_div_mul_eq_div]

end PoincarePGtOne

end MeasureTheory
