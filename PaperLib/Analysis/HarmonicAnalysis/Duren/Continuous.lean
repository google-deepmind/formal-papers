/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Continuous Duren-Type Lemmas and Jordan Inequalities

This module develops Jordan's inequality in $\pi t$ form, the norm identity
$\|e^{2\pi i t} - 1\| = 2|\sin(\pi t)|$ for `Real.fourierChar`, and general continuous Duren-type
theorems relating weighted inner integrals $\int_{r(x) \le X} r(x)^b f(x)\,d\mu$ to unweighted
outer tail integrals $\int_{r(x) > X} f(x)\,d\mu$ via Tonelli's theorem.

## Main declarations

- `PaperLib.Real.two_mul_abs_le_abs_sin_pi_mul`, `PaperLib.Real.abs_sin_pi_mul_le_pi_mul_abs`,
  `PaperLib.Real.norm_fourierChar_sub_one`: Jordan's two-sided inequality on $|t| \le 1/2$ and the
  norm of `Real.fourierChar t - 1`.
- `PaperLib.MeasureTheory.lintegral_duren_forward`,
  `PaperLib.MeasureTheory.lintegral_duren_converse`,
  `PaperLib.MeasureTheory.lintegral_duren_converse_zero`: abstract Tonelli Duren inequalities on an
  arbitrary `SFinite` measure space with a nonnegative measurable radial weight `r`.
- `PaperLib.MeasureTheory.continuous_duren_radial_forward`,
  `PaperLib.MeasureTheory.integrable_of_weighted_closedBall_bound`,
  `PaperLib.MeasureTheory.continuous_duren_radial_converse`,
  `PaperLib.MeasureTheory.continuous_duren_radial_iff`: radial continuous Duren lemma on any normed
  space with an `SFinite` measure.
- `PaperLib.MeasureTheory.continuous_duren_Ici_forward`,
  `PaperLib.MeasureTheory.integrableOn_Ioi_of_weighted_Icc_bound`,
  `PaperLib.MeasureTheory.continuous_duren_Ici_converse`,
  `PaperLib.MeasureTheory.continuous_duren_Ici_iff`: one-dimensional continuous Duren lemma on
  $[0, \infty)$.
- `PaperLib.MeasureTheory.durenRegion`, `PaperLib.MeasureTheory.durenWeight`,
  `PaperLib.MeasureTheory.durenBound`,
  `PaperLib.MeasureTheory.continuous_duren_mult_step_forward`,
  `PaperLib.MeasureTheory.continuous_duren_mult_forward`,
  `PaperLib.MeasureTheory.continuous_duren_mult_step`,
  `PaperLib.MeasureTheory.continuous_duren_mult_iff`,
  `PaperLib.MeasureTheory.continuous_duren_mult_iff_of_slab`,
  `PaperLib.MeasureTheory.continuous_duren_mult_converse_counterexample`,
  `PaperLib.MeasureTheory.continuous_duren_mult_euclidean_forward`,
  `PaperLib.MeasureTheory.continuous_duren_mult_euclidean_iff`: multidimensional multiplicative
  continuous Duren lemmas on $\mathbb{R}^d$ and `EuclideanSpace ℝ (Fin d)` together with the
  threshold sharpness counterexample.

## References

* George Tephnadze, *On The maximal operators of Vilenkin-Fejér means*, arXiv:1410.6416 (2014)
  (source licensed under CC-PDDC).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PaperLib

/-! ### Jordan's inequality and Fourier character difference norm -/

namespace Real

/-- Jordan's lower bound in $\pi t$ form: for $|t| \le 1/2$, $2|t| \le |\sin(\pi t)|$. -/
theorem two_mul_abs_le_abs_sin_pi_mul {t : ℝ} (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith
  have h := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos hpi] at h
  have heq : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [hpi.ne']
  linarith

/-- Jordan's upper bound in $\pi t$ form: for all $t \in \mathbb{R}$,
$|\sin(\pi t)| \le \pi |t|$. -/
theorem abs_sin_pi_mul_le_pi_mul_abs (t : ℝ) :
    |Real.sin (Real.pi * t)| ≤ Real.pi * |t| := by
  simpa [abs_mul, abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi * t)

/-- Norm identity for the difference of the additive Fourier character `Real.fourierChar` from $1$:
$\|e^{2\pi i t} - 1\| = 2|\sin(\pi t)|$. -/
theorem norm_fourierChar_sub_one (t : ℝ) :
    ‖(Real.fourierChar t : ℂ) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  rw [Real.fourierChar_apply]
  have h1 : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) - 1 =
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
        (Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
          Complex.exp ((-(Real.pi * t) : ℝ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have hz : ((Real.pi * t : ℝ) : ℂ) * Complex.I +
          ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [hz, Complex.exp_zero]
  have h2 : Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
      Complex.exp ((-(Real.pi * t) : ℝ) * Complex.I) =
      2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

end Real

/-! ### Abstract Tonelli Duren Engine -/

namespace MeasureTheory

private lemma lintegral_Ioi_rpow_neg {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ∫⁻ t in Ioi u, ENNReal.ofReal (b * t ^ (-b - 1)) = ENNReal.ofReal (u ^ (-b)) := by
  have hlt : -b - 1 < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ b * t ^ (-b - 1)) (Ioi u) volume :=
    (integrableOn_Ioi_rpow_of_lt hlt hu).const_mul b
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi u)] fun t : ℝ ↦ b * t ^ (-b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hb.le (Real.rpow_nonneg (hu.trans ht).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_Ioi_rpow_of_lt hlt hu]
  congr 1
  rw [show -b - 1 + 1 = -b by ring]
  field_simp [hb.ne']

private lemma lintegral_Ioo_rpow_pos {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) :
    ∫⁻ t in Ioo 0 u, ENNReal.ofReal (b * t ^ (b - 1)) = ENNReal.ofReal (u ^ b) := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp [Real.zero_rpow hb.ne']
  have hlt : -1 < b - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ b * t ^ (b - 1)) (Ioc 0 u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu'.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' hlt).const_mul b)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 u)] fun t : ℝ ↦ b * t ^ (b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hb.le (Real.rpow_nonneg ht.1.le _)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hu'.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hlt)]
  congr 1
  rw [show b - 1 + 1 = b by ring, Real.zero_rpow hb.ne', sub_zero]
  field_simp [hb.ne']

section AbstractTonelli

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma integrableOn_and_integral_le_of_lintegral_le {f : α → ℝ} {s : Set α}
    (hf0 : 0 ≤ᵐ[μ.restrict s] f) (hmeas : AEStronglyMeasurable f (μ.restrict s))
    {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) :
    IntegrableOn f s μ ∧ ∫ x in s, f x ∂μ ≤ B := by
  have hfin : HasFiniteIntegral f (μ.restrict s) := by
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ x in s, ‖f x‖ₑ ∂μ = ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf0] with x hx
      rw [Real.eNorm_eq_ofReal hx]
    rw [hcongr]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hint : IntegrableOn f s μ := ⟨hmeas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_integral_eq_lintegral_ofReal hint hf0]
  exact hle

private lemma integrableOn_rpow_mul_of_integrable {r : α → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) {f : α → ℝ} (hf : Integrable f μ) {b X : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x ↦ r x ^ b * f x) {x | r x ≤ X} μ := by
  refine Integrable.mono' (hf.norm.integrableOn.const_mul (X ^ b)) ?_ ?_
  · exact ((hr.pow_const b).aestronglyMeasurable.mul hf.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem (measurableSet_le hr measurable_const)] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hr0 x) b)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hr0 x) hx hb.le) (norm_nonneg (f x))

private lemma lintegral_duren_converse_tonelli [SFinite μ] {r : α → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {b X : ℝ} (hb : 0 < b) :
    ∫⁻ x in {x | r x ≤ X}, ENNReal.ofReal (r x ^ b) * g x ∂μ ≤
      ∫⁻ t in Ioo 0 X, ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ := by
  have hstep1 : ∫⁻ x in {x | r x ≤ X}, ENNReal.ofReal (r x ^ b) * g x ∂μ =
      ∫⁻ x in {x | r x ≤ X}, (∫⁻ t in Ioo 0 X,
        (Ioo 0 (r x)).indicator (fun t ↦ ENNReal.ofReal (b * t ^ (b - 1)) * g x) t) ∂μ := by
    refine setLIntegral_congr_fun (measurableSet_le hr measurable_const) fun x hx ↦ ?_
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hx),
      lintegral_mul_const _ (by fun_prop), lintegral_Ioo_rpow_pos hb (hr0 x)]
  rw [hstep1]
  have hmeas_ind : AEMeasurable
      (Function.uncurry fun x t ↦
        (Ioo 0 (r x)).indicator (fun t ↦ ENNReal.ofReal (b * t ^ (b - 1)) * g x) t)
      ((μ.restrict {x | r x ≤ X}).prod (volume.restrict (Ioo 0 X))) := by
    have hset : MeasurableSet {p : α × ℝ | 0 < p.2 ∧ p.2 < r p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hr.comp measurable_fst))
    have hfun : AEMeasurable
        (fun p : α × ℝ ↦ ENNReal.ofReal (b * p.2 ^ (b - 1)) * g p.1)
        ((μ.restrict {x | r x ≤ X}).prod (volume.restrict (Ioo 0 X))) :=
      (measurable_const.mul (measurable_snd.pow_const _)).ennreal_ofReal.aemeasurable.mul
        hg.restrict.comp_fst
    refine (hfun.indicator hset).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : 0 < p.2 ∧ p.2 < r p.1 <;> simp [Function.uncurry, Set.indicator, hp]
  rw [lintegral_lintegral_swap hmeas_ind]
  refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have hrew : ∫⁻ x in {x | r x ≤ X},
      (Ioo 0 (r x)).indicator (fun t ↦ ENNReal.ofReal (b * t ^ (b - 1)) * g x) t ∂μ =
      ENNReal.ofReal (b * t ^ (b - 1)) *
        ∫⁻ x in {x | t < r x} ∩ {x | r x ≤ X}, g x ∂μ := by
    rw [← Measure.restrict_restrict (measurableSet_lt measurable_const hr),
      ← lintegral_const_mul'' _ hg.restrict.restrict,
      ← lintegral_indicator (measurableSet_lt measurable_const hr)]
    refine setLIntegral_congr_fun (measurableSet_le hr measurable_const) fun x _ ↦ ?_
    by_cases hxt : t < r x <;> simp [Set.indicator, ht.1, hxt]
  rw [hrew]
  exact mul_le_mul_right (lintegral_mono_set inter_subset_left) _

/-- Abstract forward continuous Duren inequality via Tonelli's theorem on an `SFinite` measure
space with a nonnegative measurable radial weight `r`. -/
theorem lintegral_duren_forward [SFinite μ] {r : α → ℝ} (hr : Measurable r)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {a b C X₀ X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX : 0 < X) (hX₀ : X₀ ≤ X)
    (hbound : ∀ t ≥ X₀,
      ∫⁻ x in {x | r x ≤ t}, ENNReal.ofReal (r x ^ b) * g x ∂μ ≤ ENNReal.ofReal (C * t ^ a)) :
    ∫⁻ x in {x | X < r x}, g x ∂μ ≤
      ENNReal.ofReal ((b / (b - a)) * C * X ^ (a - b)) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hstep1 : ∫⁻ x in {x | X < r x}, g x ∂μ =
      ∫⁻ x in {x | X < r x}, (∫⁻ t in Ioi X,
        (Ioi (r x)).indicator
          (fun t ↦ ENNReal.ofReal (b * t ^ (-b - 1)) *
            (ENNReal.ofReal (r x ^ b) * g x)) t) ∂μ := by
    refine setLIntegral_congr_fun (measurableSet_lt measurable_const hr) fun x hx ↦ ?_
    have hrx : 0 < r x := hX.trans hx
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi hx.le), lintegral_mul_const _ (by fun_prop),
      lintegral_Ioi_rpow_neg hb hrx, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hrx.le _), ← Real.rpow_add hrx,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [hstep1]
  have hmeas_ind : AEMeasurable
      (Function.uncurry fun x t ↦
        (Ioi (r x)).indicator
          (fun t ↦ ENNReal.ofReal (b * t ^ (-b - 1)) *
            (ENNReal.ofReal (r x ^ b) * g x)) t)
      ((μ.restrict {x | X < r x}).prod (volume.restrict (Ioi X))) := by
    have hset : MeasurableSet {p : α × ℝ | r p.1 < p.2} :=
      measurableSet_lt (hr.comp measurable_fst) measurable_snd
    have hfun : AEMeasurable
        (fun p : α × ℝ ↦ ENNReal.ofReal (b * p.2 ^ (-b - 1)) *
          (ENNReal.ofReal (r p.1 ^ b) * g p.1))
        ((μ.restrict {x | X < r x}).prod (volume.restrict (Ioi X))) :=
      (measurable_const.mul (measurable_snd.pow_const _)).ennreal_ofReal.aemeasurable.mul
        ((((hr.comp measurable_fst).pow_const _).ennreal_ofReal.aemeasurable).mul
          hg.restrict.comp_fst)
    refine (hfun.indicator hset).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : r p.1 < p.2 <;> simp [Function.uncurry, Set.indicator, hp]
  rw [lintegral_lintegral_swap hmeas_ind]
  have hstep2 :
      ∫⁻ t in Ioi X, ∫⁻ x in {x | X < r x},
        (Ioi (r x)).indicator
          (fun t ↦ ENNReal.ofReal (b * t ^ (-b - 1)) * (ENNReal.ofReal (r x ^ b) * g x)) t ∂μ ≤
      ∫⁻ t in Ioi X, ENNReal.ofReal (b * C * t ^ (a - b - 1)) := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have ht_pos : 0 < t := hX.trans ht
    have hrew : ∫⁻ x in {x | X < r x},
        (Ioi (r x)).indicator
          (fun t ↦ ENNReal.ofReal (b * t ^ (-b - 1)) * (ENNReal.ofReal (r x ^ b) * g x)) t ∂μ =
        ENNReal.ofReal (b * t ^ (-b - 1)) *
          ∫⁻ x in {x | r x < t} ∩ {x | X < r x}, ENNReal.ofReal (r x ^ b) * g x ∂μ := by
      have hprod_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (r x ^ b) * g x)
          ((μ.restrict {x | X < r x}).restrict {x | r x < t}) :=
        ((hr.pow_const b).ennreal_ofReal.aemeasurable.mul hg).restrict.restrict
      rw [← Measure.restrict_restrict (measurableSet_lt hr measurable_const),
        ← lintegral_const_mul'' _ hprod_meas,
        ← lintegral_indicator (measurableSet_lt hr measurable_const)]
      refine setLIntegral_congr_fun (measurableSet_lt measurable_const hr) fun x _ ↦ ?_
      by_cases hxt : r x < t <;> simp [Set.indicator, hxt]
    rw [hrew]
    have hsub : {x | r x < t} ∩ {x | X < r x} ⊆ {x | r x ≤ t} :=
      fun _ hx ↦ Set.mem_ofPred_eq.mpr (le_of_lt hx.1)
    calc ENNReal.ofReal (b * t ^ (-b - 1)) *
          ∫⁻ x in {x | r x < t} ∩ {x | X < r x}, ENNReal.ofReal (r x ^ b) * g x ∂μ
        ≤ ENNReal.ofReal (b * t ^ (-b - 1)) *
            ∫⁻ x in {x | r x ≤ t}, ENNReal.ofReal (r x ^ b) * g x ∂μ :=
          mul_le_mul_right (lintegral_mono_set hsub) _
      _ ≤ ENNReal.ofReal (b * t ^ (-b - 1)) * ENNReal.ofReal (C * t ^ a) :=
          mul_le_mul_right (hbound t (hX₀.trans ht.le)) _
      _ = ENNReal.ofReal (b * C * t ^ (a - b - 1)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hb.le (Real.rpow_nonneg ht_pos.le _))]
          congr 1
          have hexp : t ^ (-b - 1) * t ^ a = t ^ (a - b - 1) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          calc b * t ^ (-b - 1) * (C * t ^ a) = b * C * (t ^ (-b - 1) * t ^ a) := by ring
            _ = b * C * t ^ (a - b - 1) := by rw [hexp]
  refine hstep2.trans_eq ?_
  have hrew2 : ∀ t ∈ Ioi X,
      ENNReal.ofReal (b * C * t ^ (a - b - 1)) =
        ENNReal.ofReal (b / (b - a) * C) *
          ENNReal.ofReal ((b - a) * t ^ (-(b - a) - 1)) := by
    intro t _
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -(b - a) - 1 = a - b - 1 by ring]
    field_simp [hba.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hrew2,
    lintegral_const_mul _ (by fun_prop), lintegral_Ioi_rpow_neg hba hX,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -(b - a) = a - b by ring]

/-- Abstract converse continuous Duren inequality via Tonelli's theorem with positive cutoff
$X_0 > 0$ on an `SFinite` measure space. -/
theorem lintegral_duren_converse [SFinite μ] {r : α → ℝ} (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {a b C X₀ X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX₀ : 0 < X₀) (hX : 0 < X)
    (hbound : ∀ t ≥ X₀,
      ∫⁻ x in {x | t < r x}, g x ∂μ ≤ ENNReal.ofReal (C * t ^ (a - b))) :
    ∫⁻ x in {x | r x ≤ X}, ENNReal.ofReal (r x ^ b) * g x ∂μ ≤
      ENNReal.ofReal (X₀ ^ b) * (∫⁻ x, g x ∂μ) +
        ENNReal.ofReal ((b / a) * C * X ^ a) := by
  have hb : 0 < b := ha.trans hab
  calc ∫⁻ x in {x | r x ≤ X}, ENNReal.ofReal (r x ^ b) * g x ∂μ
      ≤ ∫⁻ t in Ioo 0 X, ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ :=
        lintegral_duren_converse_tonelli hr hr0 hg hb
    _ ≤ ∫⁻ t in Ioo 0 X₀ ∪ Ico X₀ X,
          ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ := by
        refine lintegral_mono_set fun t ht ↦ ?_
        by_cases h : t < X₀
        · exact Or.inl ⟨ht.1, h⟩
        · exact Or.inr ⟨not_lt.mp h, ht.2⟩
    _ ≤ (∫⁻ t in Ioo 0 X₀,
          ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ) +
        (∫⁻ t in Ico X₀ X,
          ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (X₀ ^ b) * (∫⁻ x, g x ∂μ) +
          ENNReal.ofReal ((b / a) * C * X ^ a) := by
        refine add_le_add ?_ ?_
        · calc ∫⁻ t in Ioo 0 X₀,
                ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ
              ≤ ∫⁻ t in Ioo 0 X₀, ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x, g x ∂μ :=
                setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun _ _ ↦
                  mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
            _ = ENNReal.ofReal (X₀ ^ b) * ∫⁻ x, g x ∂μ := by
                rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioo_rpow_pos hb hX₀.le]
        · calc ∫⁻ t in Ico X₀ X,
                ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ
              ≤ ∫⁻ t in Ico X₀ X,
                  ENNReal.ofReal (b / a * C) * ENNReal.ofReal (a * t ^ (a - 1)) := by
                refine setLIntegral_mono_ae' measurableSet_Ico
                  (Filter.Eventually.of_forall fun t ht ↦ ?_)
                have ht_pos : 0 < t := hX₀.trans_le ht.1
                calc ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ
                    ≤ ENNReal.ofReal (b * t ^ (b - 1)) * ENNReal.ofReal (C * t ^ (a - b)) :=
                      mul_le_mul_right (hbound t ht.1) _
                  _ = ENNReal.ofReal (b / a * C) * ENNReal.ofReal (a * t ^ (a - 1)) := by
                      rw [← ENNReal.ofReal_mul (mul_nonneg hb.le (Real.rpow_nonneg ht_pos.le _)),
                        ← ENNReal.ofReal_mul (by positivity)]
                      congr 1
                      have hexp : t ^ (b - 1) * t ^ (a - b) = t ^ (a - 1) := by
                        rw [← Real.rpow_add ht_pos]; congr 1; ring
                      have hcalc : b * t ^ (b - 1) * (C * t ^ (a - b)) =
                          b * C * (t ^ (b - 1) * t ^ (a - b)) := by ring
                      rw [hcalc, hexp]
                      field_simp [ha.ne']
            _ ≤ ∫⁻ t in Ioo 0 X,
                  ENNReal.ofReal (b / a * C) * ENNReal.ofReal (a * t ^ (a - 1)) :=
                lintegral_mono_set fun t ht ↦ ⟨hX₀.trans_le ht.1, ht.2⟩
            _ = ENNReal.ofReal ((b / a) * C * X ^ a) := by
                rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow_pos ha hX.le,
                  ← ENNReal.ofReal_mul (by positivity)]

/-- Abstract converse continuous Duren inequality without cutoff ($X_0 = 0$), yielding the sharp
constant $b / a$ without any global integrability term. -/
theorem lintegral_duren_converse_zero [SFinite μ] {r : α → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {a b C X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX : 0 < X)
    (hbound : ∀ t > 0,
      ∫⁻ x in {x | t < r x}, g x ∂μ ≤ ENNReal.ofReal (C * t ^ (a - b))) :
    ∫⁻ x in {x | r x ≤ X}, ENNReal.ofReal (r x ^ b) * g x ∂μ ≤
      ENNReal.ofReal ((b / a) * C * X ^ a) := by
  have hb : 0 < b := ha.trans hab
  calc ∫⁻ x in {x | r x ≤ X}, ENNReal.ofReal (r x ^ b) * g x ∂μ
      ≤ ∫⁻ t in Ioo 0 X, ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ :=
        lintegral_duren_converse_tonelli hr hr0 hg hb
    _ ≤ ∫⁻ t in Ioo 0 X, ENNReal.ofReal (b / a * C) * ENNReal.ofReal (a * t ^ (a - 1)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun t ht ↦ ?_)
        calc ENNReal.ofReal (b * t ^ (b - 1)) * ∫⁻ x in {x | t < r x}, g x ∂μ
            ≤ ENNReal.ofReal (b * t ^ (b - 1)) * ENNReal.ofReal (C * t ^ (a - b)) :=
              mul_le_mul_right (hbound t ht.1) _
          _ = ENNReal.ofReal (b / a * C) * ENNReal.ofReal (a * t ^ (a - 1)) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hb.le (Real.rpow_nonneg ht.1.le _)),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hexp : t ^ (b - 1) * t ^ (a - b) = t ^ (a - 1) := by
                rw [← Real.rpow_add ht.1]; congr 1; ring
              have hcalc : b * t ^ (b - 1) * (C * t ^ (a - b)) =
                  b * C * (t ^ (b - 1) * t ^ (a - b)) := by ring
              rw [hcalc, hexp]
              field_simp [ha.ne']
    _ = ENNReal.ofReal ((b / a) * C * X ^ a) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow_pos ha hX.le,
          ← ENNReal.ofReal_mul (by positivity)]

end AbstractTonelli

/-! ### Radial Continuous Duren Lemma on Normed Spaces -/

section RadialNormed

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [SFinite μ]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma set_norm_le_eq (t : ℝ) : {x : E | ‖x‖ ≤ t} = Metric.closedBall 0 t := by
  ext x; simp [Metric.mem_closedBall, dist_zero_right]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma set_lt_norm_eq (t : ℝ) : {x : E | t < ‖x‖} = (Metric.closedBall 0 t)ᶜ := by
  ext x; simp [Metric.mem_closedBall, dist_zero_right]

/-- Forward radial continuous Duren lemma on a normed space with an `SFinite` measure: weighted
closed-ball bounds for $t \ge X_0 > 0$ yield integrability outside closed balls and the sharp
tail estimate with constant $b / (b - a)$. -/
theorem continuous_duren_radial_forward {f : E → ℝ} {a b C X₀ X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX₀ : 0 < X₀) (hX : X₀ ≤ X)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f μ)
    (hbound : ∀ t ≥ X₀,
      IntegrableOn (fun x ↦ ‖x‖ ^ b * f x) (Metric.closedBall 0 t) μ ∧
        ∫ x in Metric.closedBall 0 t, ‖x‖ ^ b * f x ∂μ ≤ C * t ^ a) :
    IntegrableOn f (Metric.closedBall 0 X)ᶜ μ ∧
      ∫ x in (Metric.closedBall 0 X)ᶜ, f x ∂μ ≤ (b / (b - a)) * C * X ^ (a - b) := by
  have hXpos : 0 < X := hX₀.trans_le hX
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := ha.trans hab
  have hlint : ∫⁻ x in {x : E | X < ‖x‖}, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal ((b / (b - a)) * C * X ^ (a - b)) := by
    refine lintegral_duren_forward continuous_norm.measurable
      hf_meas.aemeasurable.ennreal_ofReal ha hab hC hXpos hX fun t ht ↦ ?_
    rw [set_norm_le_eq t]
    have hcongr : ∫⁻ x in Metric.closedBall 0 t,
        ENNReal.ofReal (‖x‖ ^ b) * ENNReal.ofReal (f x) ∂μ =
        ∫⁻ x in Metric.closedBall 0 t, ENNReal.ofReal (‖x‖ ^ b * f x) ∂μ :=
      setLIntegral_congr_fun measurableSet_closedBall fun x _ ↦
        (ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) b)).symm
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hbound t ht).1
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) b) (hf0 x))]
    exact ENNReal.ofReal_le_ofReal (hbound t ht).2
  rw [set_lt_norm_eq X] at hlint
  exact integrableOn_and_integral_le_of_lintegral_le (Filter.Eventually.of_forall hf0)
    hf_meas.restrict (by positivity) hlint

/-- Global integrability deduced from integrability on one closed ball `Metric.closedBall 0 R₀`
($R_0 > 0$) together with weighted closed-ball bounds for all $t \ge X_0 > 0$. -/
theorem integrable_of_weighted_closedBall_bound {f : E → ℝ} {a b C R₀ X₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hR₀ : 0 < R₀) (hX₀ : 0 < X₀)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f μ)
    (hball : IntegrableOn f (Metric.closedBall 0 R₀) μ)
    (hbound : ∀ t ≥ X₀,
      IntegrableOn (fun x ↦ ‖x‖ ^ b * f x) (Metric.closedBall 0 t) μ ∧
        ∫ x in Metric.closedBall 0 t, ‖x‖ ^ b * f x ∂μ ≤ C * t ^ a) :
    Integrable f μ := by
  have hb : 0 < b := ha.trans hab
  set X := max X₀ R₀
  have hX_X₀ : X₀ ≤ X := le_max_left _ _
  have hX_R₀ : R₀ ≤ X := le_max_right _ _
  have hout : IntegrableOn f (Metric.closedBall 0 X)ᶜ μ :=
    (continuous_duren_radial_forward ha hab hC hX₀ hX_X₀ hf0 hf_meas hbound).1
  have hann : IntegrableOn f (Metric.closedBall 0 X \ Metric.closedBall 0 R₀) μ := by
    refine Integrable.mono'
      (((hbound X hX_X₀).1.mono_set sdiff_subset).const_mul (R₀ ^ (-b)))
      hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
      with x hx
    have hlt : R₀ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    rw [Real.norm_of_nonneg (hf0 x)]
    have hpow : 1 ≤ R₀ ^ (-b) * ‖x‖ ^ b := by
      calc (1 : ℝ) = R₀ ^ (-b) * R₀ ^ b := by
            rw [← Real.rpow_add hR₀, neg_add_cancel, Real.rpow_zero]
        _ ≤ R₀ ^ (-b) * ‖x‖ ^ b :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀.le hlt.le hb.le)
              (Real.rpow_nonneg hR₀.le _)
    calc f x = 1 * f x := (one_mul _).symm
      _ ≤ (R₀ ^ (-b) * ‖x‖ ^ b) * f x := mul_le_mul_of_nonneg_right hpow (hf0 x)
      _ = R₀ ^ (-b) * (‖x‖ ^ b * f x) := mul_assoc _ _ _
  have hin : IntegrableOn f (Metric.closedBall 0 X) μ := by
    rw [(union_sdiff_cancel (Metric.closedBall_subset_closedBall hX_R₀)).symm]
    exact hball.union hann
  rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall (0 : E) X)]
  exact hin.union hout

/-- Converse radial continuous Duren lemma on a normed space with an `SFinite` measure. -/
theorem continuous_duren_radial_converse {f : E → ℝ} {a b C X₀ X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX₀ : 0 < X₀) (hX : 0 < X)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ)
    (hbound : ∀ t ≥ X₀, ∫ x in (Metric.closedBall 0 t)ᶜ, f x ∂μ ≤ C * t ^ (a - b)) :
    ∫ x in Metric.closedBall 0 X, ‖x‖ ^ b * f x ∂μ ≤
      X₀ ^ b * (∫ x, f x ∂μ) + (b / a) * C * X ^ a := by
  have hb : 0 < b := ha.trans hab
  have hlint := lintegral_duren_converse (μ := μ) continuous_norm.measurable norm_nonneg
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal ha hab hC hX₀ hX fun t ht ↦ by
      rw [set_lt_norm_eq t, ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
        (Filter.Eventually.of_forall hf0)]
      exact ENNReal.ofReal_le_ofReal (hbound t ht)
  rw [set_norm_le_eq X] at hlint
  have hcongr : ∫⁻ x in Metric.closedBall 0 X,
      ENNReal.ofReal (‖x‖ ^ b) * ENNReal.ofReal (f x) ∂μ =
      ∫⁻ x in Metric.closedBall 0 X, ENNReal.ofReal (‖x‖ ^ b * f x) ∂μ :=
    setLIntegral_congr_fun measurableSet_closedBall fun x _ ↦
      (ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) b)).symm
  rw [hcongr] at hlint
  have hint_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hf0),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hX₀.le b),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hX₀.le b) hint_nn) (by positivity)]
    at hlint
  have hint_w : IntegrableOn (fun x ↦ ‖x‖ ^ b * f x) (Metric.closedBall 0 X) μ := by
    rw [← set_norm_le_eq X]
    exact integrableOn_rpow_mul_of_integrable continuous_norm.measurable norm_nonneg hf hb
  rw [← ofReal_integral_eq_lintegral_ofReal hint_w
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) b) (hf0 x)),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (Real.rpow_nonneg hX₀.le b) hint_nn)
      (by positivity))] at hlint
  exact hlint

/-- Equivalence form of the radial continuous Duren lemma for a nonnegative integrable function
$f \in L^1(E, \mu)$ and $0 < a < b$. -/
theorem continuous_duren_radial_iff {f : E → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) :
    (∃ C ≥ 0, ∃ X₀ > 0, ∀ X ≥ X₀,
        ∫ x in Metric.closedBall 0 X, ‖x‖ ^ b * f x ∂μ ≤ C * X ^ a) ↔
      (∃ C' ≥ 0, ∃ X₀' > 0, ∀ X ≥ X₀',
        ∫ x in (Metric.closedBall 0 X)ᶜ, f x ∂μ ≤ C' * X ^ (a - b)) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨C, hC, X₀, hX₀, hbound⟩
    refine ⟨(b / (b - a)) * C, by positivity, X₀, hX₀, fun X hX ↦ ?_⟩
    refine (continuous_duren_radial_forward ha hab hC hX₀ hX hf0 hf.aestronglyMeasurable
      fun t ht ↦ ⟨?_, hbound t ht⟩).2
    rw [← set_norm_le_eq t]
    exact integrableOn_rpow_mul_of_integrable continuous_norm.measurable norm_nonneg hf hb
  · rintro ⟨C', hC', X₀', hX₀', hbound⟩
    have hint_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
    refine ⟨X₀' ^ b * (∫ x, f x ∂μ) + (b / a) * C', by positivity, 1, zero_lt_one,
      fun X hX ↦ ?_⟩
    have h1 := continuous_duren_radial_converse ha hab hC' hX₀' (zero_lt_one.trans_le hX) hf0 hf
      hbound
    have hterm : X₀' ^ b * (∫ x, f x ∂μ) ≤ X₀' ^ b * (∫ x, f x ∂μ) * X ^ a :=
      le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hX₀'.le b) hint_nn)
        (Real.one_le_rpow hX ha.le)
    linarith

end RadialNormed

/-! ### One-Dimensional Continuous Duren Lemma on `[0, ∞)` -/

section OneDimIci

private lemma closedBall_inter_Ici (t : ℝ) : Metric.closedBall (0 : ℝ) t ∩ Ici 0 = Icc 0 t := by
  ext x
  simp only [mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, mem_Ici,
    mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, abs_of_nonneg h2 ▸ h1⟩, fun ⟨h1, h2⟩ ↦ ⟨by rwa [abs_of_nonneg h1], h1⟩⟩

private lemma compl_closedBall_inter_Ici {t : ℝ} (ht : 0 ≤ t) :
    (Metric.closedBall (0 : ℝ) t)ᶜ ∩ Ici 0 = Ioi t := by
  ext x
  simp only [mem_inter_iff, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
    Real.norm_eq_abs, not_le, mem_Ici, mem_Ioi]
  exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [abs_of_nonneg h2] at h1,
    fun h1 ↦ ⟨by rwa [abs_of_nonneg (ht.trans h1.le)], ht.trans h1.le⟩⟩

/-- Forward one-dimensional continuous Duren lemma on $[0, \infty)$: a weighted inner bound on
$[0, X]$ for $X \ge X_0 > 0$ implies outer integrability on $(X, \infty)$ and the sharp tail
estimate with constant $b / (b - a)$. -/
theorem continuous_duren_Ici_forward {f : ℝ → ℝ} {a b C X₀ X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX₀ : 0 < X₀) (hX : X₀ ≤ X)
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ≥ X₀,
      IntegrableOn (fun x ↦ x ^ b * f x) (Icc 0 t) volume ∧
        ∫ x in Icc 0 t, x ^ b * f x ≤ C * t ^ a) :
    IntegrableOn f (Ioi X) volume ∧ ∫ x in Ioi X, f x ≤ (b / (b - a)) * C * X ^ (a - b) := by
  have hXpos : 0 < X := hX₀.trans_le hX
  let g : ℝ → ℝ := (Ici 0).indicator f
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : 0 ≤ x <;> simp [g, hx, hf0]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ici 0)) := by
    refine hf_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact (Set.indicator_of_mem hx f).symm
  have hrad := continuous_duren_radial_forward (μ := volume.restrict (Ici 0))
    ha hab hC hX₀ hX hg0 hg_meas fun t ht ↦ ?_
  · have hrest : (volume.restrict (Ici (0 : ℝ))).restrict (Metric.closedBall 0 X)ᶜ =
        volume.restrict (Ioi X) := by
      rw [Measure.restrict_restrict measurableSet_closedBall.compl,
        compl_closedBall_inter_Ici hXpos.le]
    have hcongr : EqOn g f (Ioi X) := fun x hx ↦
      Set.indicator_of_mem (mem_Ici.mpr (hXpos.trans hx).le) f
    have hint : IntegrableOn g (Ioi X) volume := by
      change Integrable g (volume.restrict (Ioi X))
      rw [← hrest]; exact hrad.1
    have hle : ∫ x in Ioi X, g x ≤ (b / (b - a)) * C * X ^ (a - b) := by
      simpa only [hrest] using hrad.2
    exact ⟨hint.congr_fun hcongr measurableSet_Ioi,
      by rwa [setIntegral_congr_fun measurableSet_Ioi hcongr] at hle⟩
  · have hrest : (volume.restrict (Ici (0 : ℝ))).restrict (Metric.closedBall 0 t) =
        volume.restrict (Icc 0 t) := by
      rw [Measure.restrict_restrict measurableSet_closedBall, closedBall_inter_Ici]
    have hcongr : EqOn (fun x ↦ x ^ b * f x) (fun x ↦ ‖x‖ ^ b * g x) (Icc 0 t) := fun x hx ↦ by
      simp [g, Set.indicator_of_mem (mem_Ici.mpr hx.1), Real.norm_of_nonneg hx.1]
    refine ⟨?_, ?_⟩
    · change Integrable (fun x ↦ ‖x‖ ^ b * g x)
        ((volume.restrict (Ici 0)).restrict (Metric.closedBall 0 t))
      rw [hrest]
      exact (hbound t ht).1.congr_fun hcongr measurableSet_Icc
    · simp only [hrest, ← setIntegral_congr_fun measurableSet_Icc hcongr]
      exact (hbound t ht).2

/-- Unconditional tail integrability on $(X, \infty)$ deduced from weighted inner integral bounds
on $[0, t]$ for all $t \ge X_0$. -/
theorem integrableOn_Ioi_of_weighted_Icc_bound {f : ℝ → ℝ} {a b C X₀ X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX₀ : 0 < X₀) (hX : X₀ ≤ X)
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ≥ X₀,
      IntegrableOn (fun x ↦ x ^ b * f x) (Icc 0 t) volume ∧
        ∫ x in Icc 0 t, x ^ b * f x ≤ C * t ^ a) :
    IntegrableOn f (Ioi X) volume :=
  (continuous_duren_Ici_forward ha hab hC hX₀ hX hf0 hf_meas hbound).1

/-- Converse one-dimensional continuous Duren lemma on $[0, \infty)$: an $L^1([0, \infty))$
function with tail decay $C X^{a - b}$ for $X \ge X_0 > 0$ satisfies the explicit weighted inner
bound $\int_0^X x^b f(x)\,dx \le X_0^b \int_0^\infty f + (b / a) C X^a$ for every $X > 0$. -/
theorem continuous_duren_Ici_converse {f : ℝ → ℝ} {a b C X₀ X : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hX₀ : 0 < X₀) (hX : 0 < X)
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hf : IntegrableOn f (Ici 0) volume)
    (hbound : ∀ t ≥ X₀, ∫ x in Ioi t, f x ≤ C * t ^ (a - b)) :
    ∫ x in Icc 0 X, x ^ b * f x ≤
      X₀ ^ b * (∫ x in Ici 0, f x) + (b / a) * C * X ^ a := by
  let g : ℝ → ℝ := (Ici 0).indicator f
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : 0 ≤ x <;> simp [g, hx, hf0]
  have hg_int : Integrable g (volume.restrict (Ici 0)) :=
    hf.congr_fun (fun x hx ↦ (Set.indicator_of_mem hx f).symm) measurableSet_Ici
  have hrad := continuous_duren_radial_converse (μ := volume.restrict (Ici 0))
    ha hab hC hX₀ hX hg0 hg_int fun t ht ↦ by
      rw [Measure.restrict_restrict measurableSet_closedBall.compl,
        compl_closedBall_inter_Ici (hX₀.trans_le ht).le,
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
          Set.indicator_of_mem (mem_Ici.mpr ((hX₀.trans_le ht).trans hx).le) f]
      exact hbound t ht
  rw [Measure.restrict_restrict measurableSet_closedBall, closedBall_inter_Ici] at hrad
  have hcongr1 : EqOn (fun x ↦ ‖x‖ ^ b * g x) (fun x ↦ x ^ b * f x) (Icc 0 X) := fun x hx ↦ by
    simp [g, Set.indicator_of_mem (mem_Ici.mpr hx.1), Real.norm_of_nonneg hx.1]
  have hcongr2 : EqOn g f (Ici 0) := fun x hx ↦ Set.indicator_of_mem hx f
  rwa [setIntegral_congr_fun measurableSet_Icc hcongr1,
    setIntegral_congr_fun measurableSet_Ici hcongr2] at hrad

/-- Equivalence form of the one-dimensional continuous Duren lemma for a nonnegative function
$f \in L^1([0, \infty))$ and $0 < a < b$. -/
theorem continuous_duren_Ici_iff {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hf : IntegrableOn f (Ici 0) volume) :
    (∃ C ≥ 0, ∃ X₀ > 0, ∀ X ≥ X₀, ∫ x in Icc 0 X, x ^ b * f x ≤ C * X ^ a) ↔
      (∃ C' ≥ 0, ∃ X₀' > 0, ∀ X ≥ X₀', ∫ x in Ioi X, f x ≤ C' * X ^ (a - b)) := by
  let g : ℝ → ℝ := (Ici 0).indicator f
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : 0 ≤ x <;> simp [g, hx, hf0]
  have hg_int : Integrable g (volume.restrict (Ici 0)) :=
    hf.congr_fun (fun x hx ↦ (Set.indicator_of_mem hx f).symm) measurableSet_Ici
  have hrad := continuous_duren_radial_iff (μ := volume.restrict (Ici 0)) ha hab hg0 hg_int
  have hlhs : ∀ X > 0,
      ∫ x in Metric.closedBall (0 : ℝ) X, ‖x‖ ^ b * g x ∂(volume.restrict (Ici 0)) =
        ∫ x in Icc 0 X, x ^ b * f x := fun X _ ↦ by
    rw [Measure.restrict_restrict measurableSet_closedBall, closedBall_inter_Ici]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      simp [g, Set.indicator_of_mem (mem_Ici.mpr hx.1), Real.norm_of_nonneg hx.1]
  have hrhs : ∀ X > 0,
      ∫ x in (Metric.closedBall (0 : ℝ) X)ᶜ, g x ∂(volume.restrict (Ici 0)) =
        ∫ x in Ioi X, f x := fun X hX ↦ by
    rw [Measure.restrict_restrict measurableSet_closedBall.compl, compl_closedBall_inter_Ici hX.le]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      Set.indicator_of_mem (hX.trans hx).le f
  refine ⟨fun ⟨C, hC, X₀, hX₀, h⟩ ↦ ?_, fun ⟨C', hC', X₀', hX₀', h⟩ ↦ ?_⟩
  · obtain ⟨C', hC', X₀', hX₀', h'⟩ := hrad.mp ⟨C, hC, X₀, hX₀, fun X hX ↦
      (hlhs X (hX₀.trans_le hX)).symm ▸ h X hX⟩
    exact ⟨C', hC', X₀', hX₀', fun X hX ↦ hrhs X (hX₀'.trans_le hX) ▸ h' X hX⟩
  · obtain ⟨C, hC, X₀, hX₀, h'⟩ := hrad.mpr ⟨C', hC', X₀', hX₀', fun X hX ↦
      (hrhs X (hX₀'.trans_le hX)).symm ▸ h X hX⟩
    exact ⟨C, hC, X₀, hX₀, fun X hX ↦ hlhs X (hX₀.trans_le hX) ▸ h' X hX⟩

end OneDimIci

/-! ### Multidimensional Multiplicative Continuous Duren Lemma -/

section Multidimensional

/-- Orthant-split coordinate region indexed by `ε : Fin d → Bool`: coordinate `j` is outer
(`X j < |x j|`) when `ε j = true` and inner (`|x j| ≤ X j`) when `ε j = false`. -/
def durenRegion {d : ℕ} (ε : Fin d → Bool) (X : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ j, if ε j then X j < |x j| else |x j| ≤ X j}

/-- Coordinate weight associated with an orthant-split signature `ε : Fin d → Bool`: includes the
factor `|x j| ^ b j` on every inner coordinate (`ε j = false`) and `1` on outer coordinates. -/
noncomputable def durenWeight {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (x : Fin d → ℝ) : ℝ :=
  ∏ j, if ε j then 1 else |x j| ^ b j

/-- Target monomial bound `∏ j, X j ^ (if ε j then a j - b j else a j)` for the multiplicative
Duren estimate with signature `ε`. -/
noncomputable def durenBound {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (X : Fin d → ℝ) : ℝ :=
  ∏ j, X j ^ (if ε j then a j - b j else a j)

@[simp]
theorem mem_durenRegion {d : ℕ} {ε : Fin d → Bool} {X x : Fin d → ℝ} :
    x ∈ durenRegion ε X ↔ ∀ j, if ε j then X j < |x j| else |x j| ≤ X j :=
  Iff.rfl

theorem measurableSet_durenRegion {d : ℕ} (ε : Fin d → Bool) (X : Fin d → ℝ) :
    MeasurableSet (durenRegion ε X) := by
  have h : durenRegion ε X =
      ⋂ j : Fin d, {x : Fin d → ℝ | if ε j then X j < |x j| else |x j| ≤ X j} := by
    ext x; simp [durenRegion]
  rw [h]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hj : Measurable fun x : Fin d → ℝ ↦ |x j| :=
    continuous_abs.measurable.comp (measurable_pi_apply j)
  cases ε j
  · simpa using measurableSet_le hj measurable_const
  · simpa using measurableSet_lt measurable_const hj

theorem durenWeight_nonneg {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (x : Fin d → ℝ) :
    0 ≤ durenWeight b ε x := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  cases ε j
  · exact Real.rpow_nonneg (abs_nonneg _) _
  · exact zero_le_one

theorem measurable_durenWeight {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) :
    Measurable (durenWeight b ε) := by
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  cases ε j
  · exact (continuous_abs.measurable.comp
      (measurable_pi_apply j : Measurable fun x : Fin d → ℝ ↦ x j)).pow_const (b j)
  · exact measurable_const

theorem durenWeight_def {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (x : Fin d → ℝ) :
    durenWeight b ε x = ∏ j, if ε j then 1 else |x j| ^ b j := by
  unfold durenWeight; rfl

theorem durenBound_def {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (X : Fin d → ℝ) :
    durenBound a b ε X = ∏ j, X j ^ (if ε j then a j - b j else a j) := by
  unfold durenBound; rfl

theorem durenBound_nonneg {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) {X : Fin d → ℝ}
    (hX : ∀ j, 0 ≤ X j) : 0 ≤ durenBound a b ε X :=
  Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hX j) _

private lemma durenRegion_update {d : ℕ} (ε : Fin d → Bool) (k : Fin d) (v : Bool)
    (X : Fin d → ℝ) :
    durenRegion (Function.update ε k v) X =
      {x : Fin d → ℝ | if v then X k < |x k| else |x k| ≤ X k} ∩
        {x : Fin d → ℝ | ∀ j ≠ k, if ε j then X j < |x j| else |x j| ≤ X j} := by
  ext x
  simp only [mem_durenRegion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨by simpa using h k, fun j hjk ↦ by simpa [Function.update_of_ne hjk] using h j⟩
  · rintro ⟨hk, hother⟩ j
    by_cases hjk : j = k
    · subst hjk; simpa using hk
    · simpa [Function.update_of_ne hjk] using hother j hjk

private lemma durenWeight_update_false {d : ℕ} (b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (x : Fin d → ℝ) :
    durenWeight b (Function.update ε k false) x =
      |x k| ^ b k * durenWeight b (Function.update ε k true) x := by
  simp only [durenWeight]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma durenBound_update {d : ℕ} (a b : Fin d → ℝ) (ε : Fin d → Bool) (k : Fin d)
    (v : Bool) (X : Fin d → ℝ) (t : ℝ) :
    durenBound a b (Function.update ε k v) (Function.update X k t) =
      t ^ (if v then a k - b k else a k) *
        ∏ j ∈ Finset.univ.erase k, X j ^ (if ε j then a j - b j else a j) := by
  rw [durenBound, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma measurableSet_otherRegion {d : ℕ} (ε : Fin d → Bool) (k : Fin d) (X : Fin d → ℝ) :
    MeasurableSet {x : Fin d → ℝ | ∀ j ≠ k, if ε j then X j < |x j| else |x j| ≤ X j} := by
  have h : {x : Fin d → ℝ | ∀ j ≠ k, if ε j then X j < |x j| else |x j| ≤ X j} =
      ⋂ j ∈ Finset.univ.erase k,
        {x : Fin d → ℝ | if ε j then X j < |x j| else |x j| ≤ X j} := by
    ext x; simp
  rw [h]
  refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
  have hj : Measurable fun x : Fin d → ℝ ↦ |x j| :=
    continuous_abs.measurable.comp (measurable_pi_apply j)
  cases ε j
  · simpa using measurableSet_le hj measurable_const
  · simpa using measurableSet_lt measurable_const hj

private lemma update_decide_false {d : ℕ} {S : Finset (Fin d)} {k : Fin d} (hk : k ∉ S) :
    Function.update (fun j ↦ decide (j ∈ S)) k false = fun j ↦ decide (j ∈ S) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp [hk]
  · simp [Function.update_of_ne hjk]

private lemma update_decide_true {d : ℕ} {S : Finset (Fin d)} {k : Fin d} :
    Function.update (fun j ↦ decide (j ∈ S)) k true = fun j ↦ decide (j ∈ insert k S) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma filter_decide_eq {d : ℕ} (ε : Fin d → Bool) :
    (fun j ↦ decide (j ∈ Finset.univ.filter (fun j ↦ ε j = true))) = ε := by
  ext j; simp

/-- Unconditional single-coordinate forward step for the multidimensional multiplicative continuous
Duren lemma at any threshold $X_0 > 0$: flipping coordinate `k` from inner (`false`) to outer
(`true`) yields both outer integrability and the sharp factor $b_k / (b_k - a_k)$ without needing
global integrability of `f`. -/
theorem continuous_duren_mult_step_forward {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a b : Fin d → ℝ} {C X₀ : ℝ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hC : 0 ≤ C) (hX₀ : 0 < X₀)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hbound : ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b (Function.update ε k false) x * f x)
          (durenRegion (Function.update ε k false) X) volume ∧
        ∫ x in durenRegion (Function.update ε k false) X,
          durenWeight b (Function.update ε k false) x * f x ≤
            C * durenBound a b (Function.update ε k false) X) :
    ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b (Function.update ε k true) x * f x)
          (durenRegion (Function.update ε k true) X) volume ∧
        ∫ x in durenRegion (Function.update ε k true) X,
          durenWeight b (Function.update ε k true) x * f x ≤
            (b k / (b k - a k)) * C * durenBound a b (Function.update ε k true) X := by
  intro X hX
  have hb : 0 < b k := (ha k).trans (hab k)
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  have hXpos : ∀ j, 0 < X j := fun j ↦ hX₀.trans_le (hX j)
  set S_other : Set (Fin d → ℝ) :=
    {x | ∀ j ≠ k, if ε j then X j < |x j| else |x j| ≤ X j}
  have hS_meas : MeasurableSet S_other := measurableSet_otherRegion ε k X
  set P_other : ℝ := ∏ j ∈ Finset.univ.erase k, X j ^ (if ε j then a j - b j else a j)
  have hP_nn : 0 ≤ P_other :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hXpos j).le _
  set g : (Fin d → ℝ) → ℝ≥0∞ :=
    S_other.indicator (fun x ↦ ENNReal.ofReal (durenWeight b (Function.update ε k true) x * f x))
  have hg_meas : AEMeasurable g volume :=
    (((measurable_durenWeight b _).aemeasurable.mul hf_meas.aemeasurable).ennreal_ofReal).indicator
      hS_meas
  have hrk : Measurable fun x : Fin d → ℝ ↦ |x k| :=
    continuous_abs.measurable.comp (measurable_pi_apply k)
  have hlint : ∫⁻ x in {x : Fin d → ℝ | X k < |x k|}, g x ≤
      ENNReal.ofReal ((b k / (b k - a k)) * (C * P_other) * X k ^ (a k - b k)) := by
    refine lintegral_duren_forward (r := fun x : Fin d → ℝ ↦ |x k|) hrk
      hg_meas (ha k) (hab k) (mul_nonneg hC hP_nn) (hXpos k) (hX k) fun t ht ↦ ?_
    set Xt : Fin d → ℝ := Function.update X k t
    have hXt : ∀ j, X₀ ≤ Xt j := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa [Xt] using ht
      · simpa [Xt, Function.update_of_ne hjk] using hX j
    have hreg : durenRegion (Function.update ε k false) Xt =
        S_other ∩ {x : Fin d → ℝ | |x k| ≤ t} := by
      rw [durenRegion_update, inter_comm]
      simp only [Bool.false_eq_true, ↓reduceIte, Xt, Function.update_self]
      congr 1; ext x; simp only [S_other, mem_ofPred_eq]
      exact forall₂_congr fun j hjk ↦ by simp [Function.update_of_ne hjk]
    have hlhs : ∫⁻ x in {x : Fin d → ℝ | |x k| ≤ t}, ENNReal.ofReal (|x k| ^ b k) * g x =
        ∫⁻ x in durenRegion (Function.update ε k false) Xt,
          ENNReal.ofReal (durenWeight b (Function.update ε k false) x * f x) := by
      rw [hreg, ← Measure.restrict_restrict hS_meas, ← lintegral_indicator hS_meas]
      refine setLIntegral_congr_fun (measurableSet_le hrk measurable_const) fun x _ ↦ ?_
      by_cases hx : x ∈ S_other
      · simp only [g, Set.indicator_of_mem hx, durenWeight_update_false, mul_assoc]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      · simp [g, Set.indicator_of_notMem hx]
    rw [hlhs, ← ofReal_integral_eq_lintegral_ofReal (hbound Xt hXt).1
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (durenWeight_nonneg _ _ x) (hf0 x))]
    refine ENNReal.ofReal_le_ofReal ((hbound Xt hXt).2.trans_eq ?_)
    rw [durenBound_update]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have hlhs_out : ∫⁻ x in {x : Fin d → ℝ | X k < |x k|}, g x =
      ∫⁻ x in durenRegion (Function.update ε k true) X,
        ENNReal.ofReal (durenWeight b (Function.update ε k true) x * f x) := by
    have hreg_out : durenRegion (Function.update ε k true) X =
        S_other ∩ {x : Fin d → ℝ | X k < |x k|} := by
      rw [durenRegion_update, inter_comm]; simp [S_other]
    rw [hreg_out, ← Measure.restrict_restrict hS_meas, ← lintegral_indicator hS_meas]
  rw [hlhs_out] at hlint
  have hrhs_eq : (b k / (b k - a k)) * (C * P_other) * X k ^ (a k - b k) =
      (b k / (b k - a k)) * C * durenBound a b (Function.update ε k true) X := by
    have h1 := durenBound_update a b ε k true X (X k)
    rw [Function.update_eq_self] at h1
    rw [h1]; simp only [↓reduceIte]; ring
  rw [hrhs_eq] at hlint
  exact integrableOn_and_integral_le_of_lintegral_le
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (durenWeight_nonneg _ _ x) (hf0 x))
    (((measurable_durenWeight b _).aestronglyMeasurable.mul hf_meas).restrict)
    (mul_nonneg (mul_nonneg (by positivity) hC) (durenBound_nonneg _ _ _ fun j ↦ (hXpos j).le))
    hlint

/-- Unconditional multidimensional multiplicative forward transfer: from the all-inner estimate
(`fun _ ↦ false`) for `∀ j, X₀ ≤ X j` ($X_0 > 0$) to every signature `ε : Fin d → Bool`, yielding
integrability and the explicit product constant `∏ j, if ε j then b j / (b j - a j) else 1`. -/
theorem continuous_duren_mult_forward {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a b : Fin d → ℝ} {C X₀ : ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hC : 0 ≤ C) (hX₀ : 0 < X₀)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hbound : ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b (fun _ ↦ false) x * f x)
          (durenRegion (fun _ ↦ false) X) volume ∧
        ∫ x in durenRegion (fun _ ↦ false) X,
          durenWeight b (fun _ ↦ false) x * f x ≤
            C * durenBound a b (fun _ ↦ false) X)
    (ε : Fin d → Bool) :
    ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b ε x * f x) (durenRegion ε X) volume ∧
        ∫ x in durenRegion ε X, durenWeight b ε x * f x ≤
          (∏ j, if ε j then b j / (b j - a j) else 1) * C * durenBound a b ε X := by
  have haux : ∀ S : Finset (Fin d), ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b (fun j ↦ decide (j ∈ S)) x * f x)
          (durenRegion (fun j ↦ decide (j ∈ S)) X) volume ∧
        ∫ x in durenRegion (fun j ↦ decide (j ∈ S)) X,
          durenWeight b (fun j ↦ decide (j ∈ S)) x * f x ≤
            (∏ j ∈ S, b j / (b j - a j)) * C * durenBound a b (fun j ↦ decide (j ∈ S)) X := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hbound
    | @insert k S hk ih =>
      have hC_ih : 0 ≤ (∏ j ∈ S, b j / (b j - a j)) * C :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦
          div_nonneg ((ha j).trans (hab j)).le (sub_pos.mpr (hab j)).le) hC
      have hstep := continuous_duren_mult_step_forward (ε := fun j ↦ decide (j ∈ S)) k ha hab
        hC_ih hX₀ hf0 hf_meas (by simpa only [update_decide_false hk] using ih)
      intro X hX
      have h := hstep X hX
      rw [update_decide_true] at h
      rw [Finset.prod_insert hk]
      simpa only [mul_assoc] using h
  have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j ↦ ε j = true), b j / (b j - a j)) =
      ∏ j, if ε j then b j / (b j - a j) else 1 := by
    rw [Finset.prod_filter]
  simpa only [filter_decide_eq ε, hprod_eq] using haux (Finset.univ.filter (fun j ↦ ε j = true))

private lemma continuous_duren_mult_step_converse_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a b : Fin d → ℝ} {C : ℝ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hC : 0 ≤ C)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hbound : ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b (Function.update ε k true) x * f x)
          (durenRegion (Function.update ε k true) X) volume ∧
        ∫ x in durenRegion (Function.update ε k true) X,
          durenWeight b (Function.update ε k true) x * f x ≤
            C * durenBound a b (Function.update ε k true) X) :
    ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b (Function.update ε k false) x * f x)
          (durenRegion (Function.update ε k false) X) volume ∧
        ∫ x in durenRegion (Function.update ε k false) X,
          durenWeight b (Function.update ε k false) x * f x ≤
            (b k / a k) * C * durenBound a b (Function.update ε k false) X := by
  intro X hX
  set S_other : Set (Fin d → ℝ) :=
    {x | ∀ j ≠ k, if ε j then X j < |x j| else |x j| ≤ X j}
  have hS_meas : MeasurableSet S_other := measurableSet_otherRegion ε k X
  set P_other : ℝ := ∏ j ∈ Finset.univ.erase k, X j ^ (if ε j then a j - b j else a j)
  have hP_nn : 0 ≤ P_other :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hX j).le _
  set g : (Fin d → ℝ) → ℝ≥0∞ :=
    S_other.indicator (fun x ↦ ENNReal.ofReal (durenWeight b (Function.update ε k true) x * f x))
  have hg_meas : AEMeasurable g volume :=
    (((measurable_durenWeight b _).aemeasurable.mul hf_meas.aemeasurable).ennreal_ofReal).indicator
      hS_meas
  have hrk : Measurable fun x : Fin d → ℝ ↦ |x k| :=
    continuous_abs.measurable.comp (measurable_pi_apply k)
  have hlint : ∫⁻ x in {x : Fin d → ℝ | |x k| ≤ X k}, ENNReal.ofReal (|x k| ^ b k) * g x ≤
      ENNReal.ofReal ((b k / a k) * (C * P_other) * X k ^ a k) := by
    refine lintegral_duren_converse_zero (r := fun x : Fin d → ℝ ↦ |x k|) hrk
      (fun x ↦ abs_nonneg _) hg_meas (ha k) (hab k) (mul_nonneg hC hP_nn) (hX k) fun t ht ↦ ?_
    set Xt : Fin d → ℝ := Function.update X k t
    have hXt : ∀ j, 0 < Xt j := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa [Xt] using ht
      · simpa [Xt, Function.update_of_ne hjk] using hX j
    have hreg : durenRegion (Function.update ε k true) Xt =
        S_other ∩ {x : Fin d → ℝ | t < |x k|} := by
      rw [durenRegion_update, inter_comm]
      simp only [↓reduceIte, Xt, Function.update_self]
      congr 1; ext x; simp only [S_other, mem_ofPred_eq]
      exact forall₂_congr fun j hjk ↦ by simp [Function.update_of_ne hjk]
    have hlhs : ∫⁻ x in {x : Fin d → ℝ | t < |x k|}, g x =
        ∫⁻ x in durenRegion (Function.update ε k true) Xt,
          ENNReal.ofReal (durenWeight b (Function.update ε k true) x * f x) := by
      rw [hreg, ← Measure.restrict_restrict hS_meas, ← lintegral_indicator hS_meas]
    rw [hlhs, ← ofReal_integral_eq_lintegral_ofReal (hbound Xt hXt).1
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (durenWeight_nonneg _ _ x) (hf0 x))]
    refine ENNReal.ofReal_le_ofReal ((hbound Xt hXt).2.trans_eq ?_)
    rw [durenBound_update]
    simp only [↓reduceIte]
    ring
  have hlhs_in : ∫⁻ x in {x : Fin d → ℝ | |x k| ≤ X k}, ENNReal.ofReal (|x k| ^ b k) * g x =
      ∫⁻ x in durenRegion (Function.update ε k false) X,
        ENNReal.ofReal (durenWeight b (Function.update ε k false) x * f x) := by
    have hreg_in : durenRegion (Function.update ε k false) X =
        S_other ∩ {x : Fin d → ℝ | |x k| ≤ X k} := by
      rw [durenRegion_update, inter_comm]; simp [S_other]
    rw [hreg_in, ← Measure.restrict_restrict hS_meas, ← lintegral_indicator hS_meas]
    refine setLIntegral_congr_fun (measurableSet_le hrk measurable_const) fun x _ ↦ ?_
    by_cases hx : x ∈ S_other
    · simp only [g, Set.indicator_of_mem hx, durenWeight_update_false, mul_assoc]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    · simp [g, Set.indicator_of_notMem hx]
  rw [hlhs_in] at hlint
  have hrhs_eq : (b k / a k) * (C * P_other) * X k ^ a k =
      (b k / a k) * C * durenBound a b (Function.update ε k false) X := by
    have h1 := durenBound_update a b ε k false X (X k)
    rw [Function.update_eq_self] at h1
    rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  rw [hrhs_eq] at hlint
  exact integrableOn_and_integral_le_of_lintegral_le
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (durenWeight_nonneg _ _ x) (hf0 x))
    (((measurable_durenWeight b _).aestronglyMeasurable.mul hf_meas).restrict)
    (mul_nonneg (mul_nonneg (div_nonneg ((ha k).trans (hab k)).le (ha k).le) hC)
      (durenBound_nonneg _ _ _ fun j ↦ (hX j).le))
    hlint

/-- Two-way single-coordinate equivalence step for the multidimensional multiplicative continuous
Duren lemma over all positive cutoffs $X \in (0, \infty)^d$. -/
theorem continuous_duren_mult_step {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a b : Fin d → ℝ} {ε : Fin d → Bool} (k : Fin d)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume) :
    (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b (Function.update ε k false) x * f x)
          (durenRegion (Function.update ε k false) X) volume ∧
        ∫ x in durenRegion (Function.update ε k false) X,
          durenWeight b (Function.update ε k false) x * f x ≤
            C * durenBound a b (Function.update ε k false) X) ↔
    (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b (Function.update ε k true) x * f x)
          (durenRegion (Function.update ε k true) X) volume ∧
        ∫ x in durenRegion (Function.update ε k true) X,
          durenWeight b (Function.update ε k true) x * f x ≤
            C' * durenBound a b (Function.update ε k true) X) := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    have hb : 0 < b k := (ha k).trans (hab k)
    have hba : 0 < b k - a k := sub_pos.mpr (hab k)
    refine ⟨(b k / (b k - a k)) * C, by positivity, fun X hX ↦ ?_⟩
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨k, Finset.mem_univ k⟩
    set m : ℝ := Finset.univ.inf' hne X
    have hm : 0 < m := by
      rcases Finset.exists_mem_eq_inf' hne X with ⟨j, _, hj⟩
      change 0 < Finset.univ.inf' hne X
      rw [hj]; exact hX j
    have hXm : ∀ j, m ≤ X j := fun j ↦ Finset.inf'_le X (Finset.mem_univ j)
    exact continuous_duren_mult_step_forward k ha hab hC hm hf0 hf_meas
      (fun Y hY ↦ hbound Y fun j ↦ hm.trans_le (hY j)) X hXm
  · rintro ⟨C', hC', hbound⟩
    exact ⟨(b k / a k) * C',
      mul_nonneg (div_nonneg ((ha k).trans (hab k)).le (ha k).le) hC',
      continuous_duren_mult_step_converse_zero k ha hab hC' hf0 hf_meas hbound⟩

/-- Full $2^d$ equivalence of all orthant-split multiplicative continuous Duren estimates on
$\mathbb{R}^d$ over all positive cutoffs $X \in (0, \infty)^d$. -/
theorem continuous_duren_mult_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b ε₁ x * f x) (durenRegion ε₁ X) volume ∧
        ∫ x in durenRegion ε₁ X, durenWeight b ε₁ x * f x ≤ C * durenBound a b ε₁ X) ↔
    (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b ε₂ x * f x) (durenRegion ε₂ X) volume ∧
        ∫ x in durenRegion ε₂ X, durenWeight b ε₂ x * f x ≤ C' * durenBound a b ε₂ X) := by
  have hto_false : ∀ ε : Fin d → Bool,
      (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
        IntegrableOn (fun x ↦ durenWeight b (fun _ ↦ false) x * f x)
            (durenRegion (fun _ ↦ false) X) volume ∧
          ∫ x in durenRegion (fun _ ↦ false) X, durenWeight b (fun _ ↦ false) x * f x ≤
            C * durenBound a b (fun _ ↦ false) X) ↔
      (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
        IntegrableOn (fun x ↦ durenWeight b ε x * f x) (durenRegion ε X) volume ∧
          ∫ x in durenRegion ε X, durenWeight b ε x * f x ≤ C' * durenBound a b ε X) := by
    intro ε
    have haux : ∀ S : Finset (Fin d),
        (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
          IntegrableOn (fun x ↦ durenWeight b (fun _ ↦ false) x * f x)
              (durenRegion (fun _ ↦ false) X) volume ∧
            ∫ x in durenRegion (fun _ ↦ false) X, durenWeight b (fun _ ↦ false) x * f x ≤
              C * durenBound a b (fun _ ↦ false) X) ↔
        (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
          IntegrableOn (fun x ↦ durenWeight b (fun j ↦ decide (j ∈ S)) x * f x)
              (durenRegion (fun j ↦ decide (j ∈ S)) X) volume ∧
            ∫ x in durenRegion (fun j ↦ decide (j ∈ S)) X,
              durenWeight b (fun j ↦ decide (j ∈ S)) x * f x ≤
                C' * durenBound a b (fun j ↦ decide (j ∈ S)) X) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hk ih =>
        have hstep := continuous_duren_mult_step (f := f) (a := a) (b := b)
          (ε := fun j ↦ decide (j ∈ S)) k ha hab hf0 hf_meas
        rw [update_decide_false hk, update_decide_true] at hstep
        exact ih.trans hstep
    simpa only [filter_decide_eq ε] using haux (Finset.univ.filter (fun j ↦ ε j = true))
  exact (hto_false ε₁).symm.trans (hto_false ε₂)

/-- Full $2^d$ equivalence at threshold $X_0 > 0$ under the coordinate-slab support hypothesis
`∀ x, f x ≠ 0 → ∀ j, X₀ < |x j|`. -/
theorem continuous_duren_mult_iff_of_slab {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a b : Fin d → ℝ} {X₀ : ℝ} (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hX₀ : 0 < X₀)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hslab : ∀ x, f x ≠ 0 → ∀ j, X₀ < |x j|)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b ε₁ x * f x) (durenRegion ε₁ X) volume ∧
        ∫ x in durenRegion ε₁ X, durenWeight b ε₁ x * f x ≤ C * durenBound a b ε₁ X) ↔
    (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b ε₂ x * f x) (durenRegion ε₂ X) volume ∧
        ∫ x in durenRegion ε₂ X, durenWeight b ε₂ x * f x ≤ C' * durenBound a b ε₂ X) := by
  have hext : ∀ ε : Fin d → Bool,
      (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
        IntegrableOn (fun x ↦ durenWeight b ε x * f x) (durenRegion ε X) volume ∧
          ∫ x in durenRegion ε X, durenWeight b ε x * f x ≤ C * durenBound a b ε X) ↔
      (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
        IntegrableOn (fun x ↦ durenWeight b ε x * f x) (durenRegion ε X) volume ∧
          ∫ x in durenRegion ε X, durenWeight b ε x * f x ≤ C * durenBound a b ε X) := by
    intro ε
    constructor
    · rintro ⟨C, hC, hbound⟩
      refine ⟨C, hC, fun X hX ↦ ?_⟩
      by_cases hex : ∃ j, ε j = false ∧ X j ≤ X₀
      · rcases hex with ⟨j₀, hj₀, hle⟩
        have hzero : ∀ x ∈ durenRegion ε X, durenWeight b ε x * f x = 0 := fun x hx ↦ by
          by_cases hfx : f x = 0
          · simp [hfx]
          · have h1 : |x j₀| ≤ X j₀ := by simpa [hj₀] using hx j₀
            exact absurd (hslab x hfx j₀) (not_lt.mpr (h1.trans hle))
        exact ⟨(integrableOn_zero).congr_fun (fun x hx ↦ (hzero x hx).symm)
            (measurableSet_durenRegion ε X), by
          rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
          exact mul_nonneg hC (durenBound_nonneg _ _ _ fun j ↦ (hX j).le)⟩
      · push Not at hex
        set Y : Fin d → ℝ := fun j ↦ max X₀ (X j)
        have hY : ∀ j, X₀ ≤ Y j := fun j ↦ le_max_left _ _
        have hsub : durenRegion ε Y ⊆ durenRegion ε X := fun x hx j ↦ by
          cases hεj : ε j
          · simpa [hεj, Y, max_eq_right (hex j hεj).le] using hx j
          · have := hx j; simp only [hεj, ↓reduceIte] at this ⊢
            exact (le_max_right X₀ (X j)).trans_lt this
        have hzero_diff : ∀ x ∈ durenRegion ε X \ durenRegion ε Y,
            durenWeight b ε x * f x = 0 := fun x ⟨hxX, hxY⟩ ↦ by
          by_cases hfx : f x = 0
          · simp [hfx]
          · exfalso; apply hxY; intro j
            cases hεj : ε j
            · simpa [hεj, Y, max_eq_right (hex j hεj).le] using hxX j
            · simp only [↓reduceIte, Y, max_lt_iff]
              exact ⟨hslab x hfx j, by simpa [hεj] using hxX j⟩
        have hdecomp := (union_sdiff_cancel hsub).symm
        have hint_diff : IntegrableOn (fun x ↦ durenWeight b ε x * f x)
            (durenRegion ε X \ durenRegion ε Y) volume :=
          (integrableOn_zero).congr_fun (fun x hx ↦ (hzero_diff x hx).symm)
            ((measurableSet_durenRegion ε X).diff (measurableSet_durenRegion ε Y))
        refine ⟨hdecomp ▸ (hbound Y hY).1.union hint_diff, ?_⟩
        rw [hdecomp, setIntegral_union disjoint_sdiff_self_right
          ((measurableSet_durenRegion ε X).diff (measurableSet_durenRegion ε Y))
          (hbound Y hY).1 hint_diff,
          setIntegral_eq_zero_of_forall_eq_zero hzero_diff, add_zero]
        refine (hbound Y hY).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
        rw [durenBound, durenBound]
        apply Finset.prod_le_prod₀
        · exact fun j _ ↦ Real.rpow_nonneg (hX₀.trans_le (hY j)).le _
        · intro j _
          cases hεj : ε j
          · simp [Y, max_eq_right (hex j hεj).le]
          · exact Real.rpow_le_rpow_of_nonpos (hX j) (le_max_right X₀ (X j))
              (sub_nonpos.mpr (hab j).le)
    · rintro ⟨C, hC, hbound⟩
      exact ⟨C, hC, fun X hX ↦ hbound X fun j ↦ hX₀.trans_le (hX j)⟩
  exact (hext ε₁).trans
    ((continuous_duren_mult_iff ha hab hf0 hf_meas ε₁ ε₂).trans (hext ε₂).symm)

/-- Sharpness counterexample for the multidimensional multiplicative continuous Duren lemma at any
positive threshold $X_0 > 0$: there exists a nonnegative integrable function
$f \in L^1(\mathbb{R}^2)$ satisfying the all-outer `(true, true)` estimate for all
$X_1, X_2 \ge X_0$ with $C = 0$, while failing the mixed `(false, true)` estimate for
$a = (1, 1)$ and $b = (2, 4)$. -/
theorem continuous_duren_mult_converse_counterexample {X₀ : ℝ} (hX₀ : 0 < X₀) :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧
      (∀ X : Fin 2 → ℝ, (∀ j, X₀ ≤ X j) →
        ∫ x in durenRegion ![true, true] X,
          durenWeight ![2, 4] ![true, true] x * f x ≤
            0 * durenBound ![1, 1] ![2, 4] ![true, true] X) ∧
      ¬ (∃ C' ≥ 0, ∃ X₀' > 0, ∀ X : Fin 2 → ℝ, (∀ j, X₀' ≤ X j) →
        ∫ x in durenRegion ![false, true] X,
          durenWeight ![2, 4] ![false, true] x * f x ≤
            C' * durenBound ![1, 1] ![2, 4] ![false, true] X) := by
  let g₀ : ℝ → ℝ := (Icc 0 X₀).indicator (fun _ ↦ (1 : ℝ))
  let g₁ : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (-2 : ℝ))
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ g₀ (x 0) * g₁ (x 1)
  have hg₀_nn : ∀ t, 0 ≤ g₀ t := fun t ↦ by by_cases h : t ∈ Icc 0 X₀ <;> simp [g₀, h]
  have hg₁_nn : ∀ t, 0 ≤ g₁ t := fun t ↦ by
    by_cases h : t ∈ Ioi (1 : ℝ)
    · simp only [g₁, Set.indicator_of_mem h]; exact Real.rpow_nonneg (zero_lt_one.trans h).le _
    · simp [g₁, h]
  have hg₀_int : Integrable g₀ volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hg₁_int : Integrable g₁ volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).integrable_indicator
      measurableSet_Ioi
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have hf_int : Integrable f volume :=
    (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr
      (hg₀_int.mul_prod hg₁_int)
  refine ⟨f, fun x ↦ mul_nonneg (hg₀_nn _) (hg₁_nn _), hf_int, ?_, ?_⟩
  · intro X hX
    have hzero : ∀ x ∈ durenRegion ![true, true] X,
        durenWeight ![2, 4] ![true, true] x * f x = 0 := fun x hx ↦ by
      have hx0 : X 0 < |x 0| := by simpa using hx 0
      have hnot : x 0 ∉ Icc 0 X₀ := fun hmem ↦ by
        have : |x 0| ≤ X₀ := by rw [abs_of_nonneg hmem.1]; exact hmem.2
        linarith [hX 0]
      simp [f, g₀, Set.indicator_of_notMem hnot]
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, zero_mul]
  · rintro ⟨C', hC', X₀', hX₀', hbound⟩
    set X_0 : ℝ := max X₀ (max X₀' 1)
    have hX_0_ge_X₀ : X₀ ≤ X_0 := le_max_left _ _
    have hX_0_ge_X₀' : X₀' ≤ X_0 := (le_max_left _ _).trans (le_max_right _ _)
    have hX_0_ge_1 : 1 ≤ X_0 := (le_max_right _ _).trans (le_max_right _ _)
    have hX₀_cubed : 0 < X₀ ^ 3 / 3 := by positivity
    set X_1 : ℝ := max X_0 (3 * C' * X_0 / X₀ ^ 3 + 1)
    have hX_1_ge_X₀' : X₀' ≤ X_1 := hX_0_ge_X₀'.trans (le_max_left _ _)
    have hX_1_ge_1 : 1 ≤ X_1 := hX_0_ge_1.trans (le_max_left _ _)
    have hX_1_pos : 0 < X_1 := zero_lt_one.trans_le hX_1_ge_1
    set X : Fin 2 → ℝ := ![X_0, X_1]
    have hle := hbound X fun j ↦ by fin_cases j <;> simpa [X] using ‹_›
    have hreg_eq : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹'
        ({t : ℝ | |t| ≤ X_0} ×ˢ {t : ℝ | X_1 < |t|}) = durenRegion ![false, true] X := by
      ext x
      simp only [mem_preimage, mem_prod, mem_ofPred_eq, mem_durenRegion,
        MeasurableEquiv.finTwoArrow_apply]
      constructor
      · rintro ⟨h0, h1⟩ j; fin_cases j <;> simpa [X]
      · intro h; exact ⟨by simpa [X] using h 0, by simpa [X] using h 1⟩
    have hrew_int : ∫ x in durenRegion ![false, true] X,
        durenWeight ![2, 4] ![false, true] x * f x =
        (∫ u in {t : ℝ | |t| ≤ X_0}, |u| ^ (2 : ℝ) * g₀ u) *
          (∫ v in {t : ℝ | X_1 < |t|}, g₁ v) := by
      have hfactor : ∀ x : Fin 2 → ℝ,
          durenWeight ![2, 4] ![false, true] x * f x =
            (|(MeasurableEquiv.finTwoArrow x).1| ^ (2 : ℝ) *
              g₀ (MeasurableEquiv.finTwoArrow x).1) *
              g₁ (MeasurableEquiv.finTwoArrow x).2 := fun x ↦ by
        simp [durenWeight, Fin.prod_univ_two, f]; ring
      simp_rw [hfactor]
      rw [← hreg_eq, hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
        (fun p : ℝ × ℝ ↦ (|p.1| ^ (2 : ℝ) * g₀ p.1) * g₁ p.2),
        Measure.volume_eq_prod]
      exact setIntegral_prod_mul (f := fun u : ℝ ↦ |u| ^ (2 : ℝ) * g₀ u) (g := g₁) _ _
    have hint0 : ∫ u in {t : ℝ | |t| ≤ X_0}, |u| ^ (2 : ℝ) * g₀ u = X₀ ^ 3 / 3 := by
      have hsub : Icc 0 X₀ ⊆ {t : ℝ | |t| ≤ X_0} := fun u hu ↦ by
        rw [mem_ofPred_eq, abs_of_nonneg hu.1]; exact hu.2.trans hX_0_ge_X₀
      have h1 : ∀ u, |u| ^ (2 : ℝ) * g₀ u = (Icc 0 X₀).indicator (fun u ↦ |u| ^ (2 : ℝ)) u :=
        fun u ↦ by by_cases hu : u ∈ Icc 0 X₀ <;> simp [g₀, hu]
      simp_rw [h1]
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub,
        setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by rw [abs_of_nonneg hu.1],
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX₀.le,
        integral_rpow (Or.inl (by norm_num))]
      norm_num
    have hint1 : ∫ v in {t : ℝ | X_1 < |t|}, g₁ v = X_1 ^ (-1 : ℝ) := by
      have hinter : {t : ℝ | X_1 < |t|} ∩ Ioi (1 : ℝ) = Ioi X_1 := by
        ext v; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [abs_of_pos (zero_lt_one.trans h2)] at h1,
          fun h1 ↦ ⟨by rwa [abs_of_pos (hX_1_pos.trans h1)], hX_1_ge_1.trans_lt h1⟩⟩
      rw [setIntegral_indicator measurableSet_Ioi, hinter,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hX_1_pos]
      norm_num
    have hbound_val : durenBound ![1, 1] ![2, 4] ![false, true] X = X_0 * X_1 ^ (-3 : ℝ) := by
      simp [durenBound, Fin.prod_univ_two, X]; norm_num
    rw [hrew_int, hint0, hint1, hbound_val] at hle
    have hmul : (X₀ ^ 3 / 3) * X_1 ^ (2 : ℝ) ≤ C' * X_0 := by
      have h1 := mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hX_1_pos 3).le
      have hL : X_1 ^ (-1 : ℝ) * X_1 ^ (3 : ℝ) = X_1 ^ (2 : ℝ) := by
        rw [← Real.rpow_add hX_1_pos]; norm_num
      have hR : X_1 ^ (-3 : ℝ) * X_1 ^ (3 : ℝ) = 1 := by
        rw [← Real.rpow_add hX_1_pos]; norm_num
      calc (X₀ ^ 3 / 3) * X_1 ^ (2 : ℝ)
          = (X₀ ^ 3 / 3) * X_1 ^ (-1 : ℝ) * X_1 ^ (3 : ℝ) := by rw [mul_assoc, hL]
        _ ≤ C' * (X_0 * X_1 ^ (-3 : ℝ)) * X_1 ^ (3 : ℝ) := h1
        _ = C' * X_0 := by rw [mul_assoc C', mul_assoc X_0, hR, mul_one]
    have hsq : X_1 ≤ X_1 ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
      exact le_mul_of_one_le_right hX_1_pos.le hX_1_ge_1
    have hgt : 3 * C' * X_0 / X₀ ^ 3 < X_1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hcontr : C' * X_0 < (X₀ ^ 3 / 3) * X_1 := by
      have := mul_lt_mul_of_pos_left hgt hX₀_cubed
      have heq : X₀ ^ 3 / 3 * (3 * C' * X_0 / X₀ ^ 3) = C' * X_0 := by field_simp [hX₀.ne']
      linarith
    linarith [mul_le_mul_of_nonneg_left hsq hX₀_cubed.le]

/-! ### `EuclideanSpace ℝ (Fin d)` Specializations -/

private lemma euclidean_duren_push {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : Fin d → ℝ) (η : Fin d → Bool) (X : Fin d → ℝ) :
    (IntegrableOn (fun x ↦ durenWeight b η (WithLp.ofLp x) * f x)
        ((WithLp.ofLp) ⁻¹' durenRegion η X) volume ↔
      IntegrableOn (fun y ↦ durenWeight b η y * f (WithLp.toLp 2 y))
        (durenRegion η X) volume) ∧
    ∫ x in (WithLp.ofLp) ⁻¹' durenRegion η X,
      durenWeight b η (WithLp.ofLp x) * f x =
      ∫ y in durenRegion η X, durenWeight b η y * f (WithLp.toLp 2 y) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let g : (Fin d → ℝ) → ℝ := fun y ↦ durenWeight b η y * f (WithLp.toLp 2 y)
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h1 : IntegrableOn (g ∘ e) (e ⁻¹' durenRegion η X) volume ↔
      IntegrableOn g (durenRegion η X) volume :=
    hmp.integrableOn_comp_preimage e.measurableEmbedding
  have h2 : ∫ x in e ⁻¹' durenRegion η X, g (e x) = ∫ y in durenRegion η X, g y :=
    hmp.setIntegral_preimage_emb e.measurableEmbedding g (durenRegion η X)
  exact ⟨h1, h2⟩

/-- Unconditional multidimensional multiplicative forward transfer on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_duren_mult_euclidean_forward {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : Fin d → ℝ} {C X₀ : ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (hC : 0 ≤ C) (hX₀ : 0 < X₀)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hbound : ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b (fun _ ↦ false) (WithLp.ofLp x) * f x)
          ((WithLp.ofLp) ⁻¹' durenRegion (fun _ ↦ false) X) volume ∧
        ∫ x in (WithLp.ofLp) ⁻¹' durenRegion (fun _ ↦ false) X,
          durenWeight b (fun _ ↦ false) (WithLp.ofLp x) * f x ≤
            C * durenBound a b (fun _ ↦ false) X)
    (ε : Fin d → Bool) :
    ∀ X : Fin d → ℝ, (∀ j, X₀ ≤ X j) →
      IntegrableOn (fun x ↦ durenWeight b ε (WithLp.ofLp x) * f x)
          ((WithLp.ofLp) ⁻¹' durenRegion ε X) volume ∧
        ∫ x in (WithLp.ofLp) ⁻¹' durenRegion ε X,
          durenWeight b ε (WithLp.ofLp x) * f x ≤
            (∏ j, if ε j then b j / (b j - a j) else 1) * C * durenBound a b ε X := by
  have hg_meas : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ f (WithLp.toLp 2 y)) volume :=
    hf_meas.comp_measurePreserving
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hstep := continuous_duren_mult_forward ha hab hC hX₀ (fun _ ↦ hf0 _) hg_meas
    (fun X hX ↦ by
      have hp := euclidean_duren_push f b (fun _ ↦ false) X
      exact ⟨hp.1.mp (hbound X hX).1, hp.2 ▸ (hbound X hX).2⟩) ε
  intro X hX
  have hp := euclidean_duren_push f b ε X
  exact ⟨hp.1.mpr (hstep X hX).1, hp.2.symm ▸ (hstep X hX).2⟩

/-- Full $2^d$ equivalence of all orthant-split multiplicative continuous Duren estimates on
`EuclideanSpace ℝ (Fin d)` over all positive cutoffs $X \in (0, \infty)^d$. -/
theorem continuous_duren_mult_euclidean_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j)
    (hf0 : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (ε₁ ε₂ : Fin d → Bool) :
    (∃ C ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b ε₁ (WithLp.ofLp x) * f x)
          ((WithLp.ofLp) ⁻¹' durenRegion ε₁ X) volume ∧
        ∫ x in (WithLp.ofLp) ⁻¹' durenRegion ε₁ X,
          durenWeight b ε₁ (WithLp.ofLp x) * f x ≤ C * durenBound a b ε₁ X) ↔
    (∃ C' ≥ 0, ∀ X : Fin d → ℝ, (∀ j, 0 < X j) →
      IntegrableOn (fun x ↦ durenWeight b ε₂ (WithLp.ofLp x) * f x)
          ((WithLp.ofLp) ⁻¹' durenRegion ε₂ X) volume ∧
        ∫ x in (WithLp.ofLp) ⁻¹' durenRegion ε₂ X,
          durenWeight b ε₂ (WithLp.ofLp x) * f x ≤ C' * durenBound a b ε₂ X) := by
  have hg_meas : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ f (WithLp.toLp 2 y)) volume :=
    hf_meas.comp_measurePreserving
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hiff := continuous_duren_mult_iff (f := fun y ↦ f (WithLp.toLp 2 y)) ha hab
    (fun _ ↦ hf0 _) hg_meas ε₁ ε₂
  refine ⟨fun ⟨C, hC, h⟩ ↦ ?_, fun ⟨C', hC', h⟩ ↦ ?_⟩
  · obtain ⟨C', hC', h'⟩ := hiff.mp ⟨C, hC, fun X hX ↦ by
      have hp := euclidean_duren_push f b ε₁ X
      exact ⟨hp.1.mp (h X hX).1, hp.2 ▸ (h X hX).2⟩⟩
    exact ⟨C', hC', fun X hX ↦ by
      have hp := euclidean_duren_push f b ε₂ X
      exact ⟨hp.1.mpr (h' X hX).1, hp.2.symm ▸ (h' X hX).2⟩⟩
  · obtain ⟨C, hC, h'⟩ := hiff.mpr ⟨C', hC', fun X hX ↦ by
      have hp := euclidean_duren_push f b ε₂ X
      exact ⟨hp.1.mp (h X hX).1, hp.2 ▸ (h X hX).2⟩⟩
    exact ⟨C, hC, fun X hX ↦ by
      have hp := euclidean_duren_push f b ε₁ X
      exact ⟨hp.1.mpr (h' X hX).1, hp.2.symm ▸ (h' X hX).2⟩⟩

end Multidimensional

end MeasureTheory

end PaperLib
