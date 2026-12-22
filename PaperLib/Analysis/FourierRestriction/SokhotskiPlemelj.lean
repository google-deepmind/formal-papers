module

public import PaperLib.Analysis.Fourier.TruncatedHilbert
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Sokhotski--Plemelj Estimate and Principal Value on Bounded Intervals

Quantitative 1D Sokhotski--Plemelj estimates for $a : \mathbb{R} \to \mathbb{C}$ satisfying
$\|a(\lambda + t) - a(\lambda)\| \le \omega(|t|)$ with $\omega(t)/t \in L^1(0, \rho)$ (Mandel
2019, Proposition 7), together with scale- and frequency-uniform bounds for 1D oscillatory Cauchy
principal values $\mathrm{p.v.}\int b(u)e^{i\lambda u}/u\,du$.

## Main declarations

* `CauchyPVModulus`: `integrableOn_sub_div_of_modulus`, `intervalIntegrable_sub_div_of_modulus`,
  `integrableOn_of_modulus`, `intervalIntegrable_div_sub_I_mul_of_modulus`,
  `hasCauchyPV_div_sub_of_modulus`, `cauchyPV_div_sub_of_modulus_eq`,
  `norm_cauchyPV_div_sub_of_modulus_le`.
* `QuantitativeBounds`, `SymmetricResolvent`, `LimitingAbsorption`:
  `integral_inv_sub_I_mul_symm`, `norm_integral_div_sub_I_mul_sub_cauchyPV_le`,
  `norm_integral_div_sub_I_mul_le`, `tendsto_integral_div_sub_I_mul`, `half_inv_sub_add_inv_add`,
  `intervalIntegrable_symmetric_resolvent_of_modulus`, `integral_symmetric_resolvent_eq_half_add`,
  `norm_integral_symmetric_resolvent_sub_cauchyPV_le`, `norm_integral_symmetric_resolvent_le`,
  `tendsto_integral_symmetric_resolvent`.
* `HolderCorollaries`: `hasCauchyPV_div_sub_of_holder`, `norm_integral_div_sub_I_mul_le_of_holder`,
  `norm_integral_div_sub_I_mul_sub_cauchyPV_le_of_holder`,
  `norm_integral_div_sub_I_mul_sub_cauchyPV_le_of_holder_of_le`,
  `norm_integral_symmetric_resolvent_sub_cauchyPV_le_of_holder`.
* `OscillatoryPV`: `HasCauchyPV.const_mul`, `indicator_Icc_cutoffScale_eq`,
  `hasCauchyPV_cutoffScale_exp_div`, `norm_cauchyPV_cutoffScale_exp_div_le`,
  `hasCauchyPV_indicator_cutoffScale_exp_div`, `norm_cauchyPV_indicator_cutoffScale_exp_div_le`,
  `integrable_sub_mul_cutoffScale_div`, `hasCauchyPV_oscillatory_div_of_contDiff`,
  `cauchyPV_oscillatory_div_of_contDiff_eq`, `norm_cauchyPV_oscillatory_div_of_contDiff_le`.
* `Witnesses`: `integral_const_one_div_sub_I_mul_eq`, `hasCauchyPV_const_one_div_sub_zero`,
  `tendsto_integral_const_one_div_sub_I_mul`, `not_integrableOn_inv_Ioo`,
  `not_integrableOn_modulus_of_heaviside`, `not_exists_hasCauchyPV_heaviside_div`.
-/

@[expose] public section

open Filter Set Topology
open scoped Real

namespace MeasureTheory

section Helpers

private lemma Icc_sub_add_eq_image (lam ρ : ℝ) :
    Icc (lam - ρ) (lam + ρ) = (fun t : ℝ ↦ lam + t) '' Icc (-ρ) ρ := by
  ext τ; simp only [mem_Icc, mem_image]
  exact ⟨fun h ↦ ⟨τ - lam, ⟨by linarith, by linarith⟩, by ring⟩,
    fun ⟨t, ht, hτ⟩ ↦ by subst hτ; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

private lemma integrableOn_Icc_add_left_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (lam ρ : ℝ) :
    IntegrableOn f (Icc (lam - ρ) (lam + ρ)) volume ↔
      IntegrableOn (fun t : ℝ ↦ f (lam + t)) (Icc (-ρ) ρ) volume := by
  have h := (measurePreserving_add_left volume lam).integrableOn_image
    (measurableEmbedding_addLeft lam) (f := f) (s := Icc (-ρ) ρ)
  rwa [← Icc_sub_add_eq_image] at h

private lemma aestronglyMeasurable_comp_add_left {E : Type*} [NormedAddCommGroup E]
    {a : ℝ → E} {lam ρ : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ)))) :
    AEStronglyMeasurable (fun t : ℝ ↦ a (lam + t)) (volume.restrict (Icc (-ρ) ρ)) := by
  have h := (measurePreserving_add_left volume lam).restrict_image_emb
    (measurableEmbedding_addLeft lam) (Icc (-ρ) ρ)
  rw [← Icc_sub_add_eq_image] at h; exact ha.comp_quasiMeasurePreserving h.quasiMeasurePreserving

private lemma omega_nonneg_on_Ioo {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ}
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    {t : ℝ} (ht : t ∈ Ioo 0 ρ) : 0 ≤ ω t := by
  have h := ha_mod t ⟨by linarith [ht.1, ht.2], ht.2.le⟩
  rw [abs_of_pos ht.1] at h; exact (norm_nonneg _).trans h

private lemma integrableOn_comp_abs_of_Ioo {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IntegrableOn f (Ioo 0 ρ) volume) :
    IntegrableOn (fun t : ℝ ↦ f |t|) (Icc (-ρ) ρ) volume := by
  have hpos : IntegrableOn (fun t : ℝ ↦ f |t|) (Ioo 0 ρ) volume :=
    hf.congr_fun (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioo
  have hcomp : IntervalIntegrable (fun t : ℝ ↦ f (-t)) volume 0 (-ρ) :=
    (IntervalIntegrable.iff_comp_neg).2
      (by simpa using (intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.le).2 hf)
  have hneg : IntegrableOn (fun t : ℝ ↦ f |t|) (Ioo (-ρ) 0) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1
      hcomp.symm).congr_fun (fun t ht ↦ by rw [abs_of_neg ht.2]) measurableSet_Ioo
  have hset : Ioo (-ρ) ρ = Ioo (-ρ) 0 ∪ ({0} : Set ℝ) ∪ Ioo 0 ρ := by
    ext t; simp only [mem_union, mem_Ioo, mem_singleton_iff]
    exact ⟨fun ht ↦ (lt_trichotomy t 0).elim (fun h ↦ Or.inl (Or.inl ⟨ht.1, h⟩))
        (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) fun h ↦ Or.inr ⟨h, ht.2⟩),
      by rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith⟩
  rw [integrableOn_Icc_iff_integrableOn_Ioo, hset]
  exact (hneg.union (integrableOn_singleton (hx := by simp))).union hpos

private lemma intervalIntegrable_comp_abs_of_Ioo {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IntegrableOn f (Ioo 0 ρ) volume) :
    IntervalIntegrable (fun t : ℝ ↦ f |t|) volume (-ρ) ρ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
    (integrableOn_comp_abs_of_Ioo hρ hf)

private lemma intervalIntegral_comp_abs_of_Ioo {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IntegrableOn f (Ioo 0 ρ) volume) :
    ∫ t in (-ρ)..ρ, f |t| = 2 * ∫ t in (0 : ℝ)..ρ, f t := by
  have hint := intervalIntegrable_comp_abs_of_Ioo hρ hf
  have hpos := hint.mono_set (by
    rw [uIcc_of_le hρ.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)
  have hneg := hint.mono_set (by
    rw [uIcc_of_le (by linarith : -ρ ≤ 0), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl hρ.le)
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ρ) (fun t : ℝ ↦ f |t|)
  rw [neg_zero] at hcomp
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg hpos, ← hcomp,
    show (∫ t in (0 : ℝ)..ρ, f |-t|) = ∫ t in (0 : ℝ)..ρ, f |t| from
      intervalIntegral.integral_congr fun _ _ ↦ by rw [abs_neg],
    show (∫ t in (0 : ℝ)..ρ, f |t|) = ∫ t in (0 : ℝ)..ρ, f t by
      rw [intervalIntegral.integral_of_le hρ.le, intervalIntegral.integral_of_le hρ.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [abs_of_pos ht.1],
    two_mul]

private lemma norm_sub_I_mul_eq (t ε s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖(t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I‖ = Real.sqrt (t ^ 2 + ε ^ 2) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [Complex.norm_def, Complex.normSq_apply,
    show ((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I).re = t by simp,
    show ((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I).im = -(s * ε) by simp,
    neg_mul_neg, ← sq, ← sq, mul_pow, hs2, one_mul]

private lemma sub_I_mul_ne_zero (t : ℝ) {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I ≠ 0 := fun h ↦ by
  have hn := congrArg norm h; rw [norm_sub_I_mul_eq t ε s hs, norm_zero] at hn
  linarith [Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + ε ^ 2)]

private lemma inv_sub_I_mul_eq (t : ℝ) {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹ =
      ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) +
        Complex.I * (s : ℂ) * ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hden' : (t : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : t ^ 2 + ε ^ 2 ≠ 0)
  apply inv_eq_of_mul_eq_one_right; push_cast; field_simp [hden']
  linear_combination ((ε : ℂ) ^ 2) * hs2 - ((s : ℂ) ^ 2 * (ε : ℂ) ^ 2) * Complex.I_sq

private lemma measurableSet_gt_abs_sub (x η : ℝ) : MeasurableSet {y : ℝ | η < |x - y|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma intervalIntegrable_norm_shift {F : ℝ → ℂ} {lam ρ : ℝ}
    (hF : IntervalIntegrable F volume (lam - ρ) (lam + ρ)) :
    IntervalIntegrable (fun t : ℝ ↦ ‖F (lam + t)‖) volume (-ρ) ρ := by
  have h := hF.comp_add_left lam
  rw [show lam - ρ - lam = -ρ by ring, show lam + ρ - lam = ρ by ring] at h
  exact h.norm.congr fun t _ ↦ by rw [add_comm]

private lemma integrableOn_mul_bounded_Ioo {w g : ℝ → ℝ} {ρ : ℝ}
    (hg : IntegrableOn g (Ioo 0 ρ) volume) (hw : ContinuousOn w (Icc 0 ρ)) :
    IntegrableOn (fun t : ℝ ↦ w t * g t) (Ioo 0 ρ) volume :=
  (hg.mul_continuousOn_of_subset hw measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self).congr_fun
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo

private lemma intervalIntegral_norm_bound_symm {F : ℝ → ℂ} {w ω : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hF : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖) volume (-ρ) ρ)
    (hw_int : IntegrableOn (fun t : ℝ ↦ w t * (ω t / t)) (Ioo 0 ρ) volume)
    (hw_even : ∀ t : ℝ, w |t| = w t)
    (hpt : ∀ t ∈ Icc (-ρ) ρ, t ≠ 0 → ‖F t‖ ≤ w t * (ω |t| / |t|)) :
    ‖∫ t in (-ρ)..ρ, F t‖ ≤ ∫ t in (0 : ℝ)..ρ, (2 * w t) * (ω t / t) := by
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ w t * (ω |t| / |t|)) volume (-ρ) ρ :=
    (intervalIntegrable_comp_abs_of_Ioo hρ hw_int).congr fun t _ ↦ by rw [hw_even]
  have hmono : ∫ t in (-ρ)..ρ, ‖F t‖ ≤ ∫ t in (-ρ)..ρ, w t * (ω |t| / |t|) := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith) hF hint_rhs ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht0 ht
    exact hpt t ht (by simpa using ht0)
  calc ‖∫ t in (-ρ)..ρ, F t‖
      ≤ ∫ t in (-ρ)..ρ, w t * (ω |t| / |t|) :=
        (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans hmono
    _ = ∫ t in (-ρ)..ρ, w |t| * (ω |t| / |t|) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [hw_even]
    _ = 2 * ∫ t in (0 : ℝ)..ρ, w t * (ω t / t) := intervalIntegral_comp_abs_of_Ioo hρ hw_int
    _ = ∫ t in (0 : ℝ)..ρ, (2 * w t) * (ω t / t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring

end Helpers

/-! ### Integrability and Cauchy Principal Value Existence -/

section CauchyPVModulus

/-- Under `‖a (lam + t) - a lam‖ ≤ ω |t|` with `ω t / t` integrable on `(0, ρ)`, the subtracted
quotient `τ ↦ (a τ - a lam) / (τ - lam)` is integrable on `Icc (lam - ρ) (lam + ρ)`. -/
theorem integrableOn_sub_div_of_modulus {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    IntegrableOn (fun τ : ℝ ↦ (a τ - a lam) / ((τ : ℂ) - lam))
      (Icc (lam - ρ) (lam + ρ)) volume := by
  rw [integrableOn_Icc_add_left_iff,
    show (fun t : ℝ ↦ (a (lam + t) - a lam) / (((lam + t : ℝ) : ℂ) - lam)) =
      fun t : ℝ ↦ (a (lam + t) - a lam) * ((t : ℂ))⁻¹ by ext t; simp [div_eq_mul_inv]]
  refine (integrableOn_comp_abs_of_Ioo hρ hω_int).mono'
    (((aestronglyMeasurable_comp_add_left ha_meas).sub aestronglyMeasurable_const).mul
      Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · exact div_le_div_of_nonneg_right (ha_mod t ht) (abs_nonneg t)

/-- Interval integrability of `τ ↦ (a τ - a lam) / (τ - lam)` on `(lam - ρ)..(lam + ρ)`. -/
theorem intervalIntegrable_sub_div_of_modulus {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    IntervalIntegrable (fun τ : ℝ ↦ (a τ - a lam) / ((τ : ℂ) - lam))
      volume (lam - ρ) (lam + ρ) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
    (integrableOn_sub_div_of_modulus hρ ha_meas ha_mod hω_int)

/-- Under `‖a (lam + t) - a lam‖ ≤ ω |t|` with `ω t / t` integrable on `(0, ρ)`, `a` is
integrable on `Icc (lam - ρ) (lam + ρ)`. -/
theorem integrableOn_of_modulus {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    IntegrableOn a (Icc (lam - ρ) (lam + ρ)) volume := by
  rw [integrableOn_Icc_add_left_iff]
  refine ((integrableOn_const (C := ‖a lam‖) (hs := measure_Icc_lt_top.ne)).add
    ((integrableOn_comp_abs_of_Ioo hρ hω_int).const_mul ρ)).mono'
    (aestronglyMeasurable_comp_add_left ha_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hpos : 0 < |t| := abs_pos.mpr ht0
    calc ‖a (lam + t)‖ = ‖(a (lam + t) - a lam) + a lam‖ := by ring_nf
      _ ≤ ω |t| + ‖a lam‖ := (norm_add_le _ _).trans (add_le_add (ha_mod t ht) le_rfl)
      _ = ‖a lam‖ + |t| * (ω |t| / |t|) := by field_simp [hpos.ne']; ring
      _ ≤ ‖a lam‖ + ρ * (ω |t| / |t|) := add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (abs_le.mpr ht) (div_nonneg ((norm_nonneg _).trans (ha_mod t ht)) hpos.le))

/-- Interval integrability of `τ ↦ a τ / (τ - lam - s * ε * I)` on `(lam - ρ)..(lam + ρ)`. -/
theorem intervalIntegrable_div_sub_I_mul_of_modulus {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ ε s : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hs : s = 1 ∨ s = -1)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    IntervalIntegrable (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I))
      volume (lam - ρ) (lam + ρ) := by
  have ha_int := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
    (integrableOn_of_modulus hρ ha_meas ha_mod hω_int)
  have hk_cont : Continuous fun τ : ℝ ↦ (((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I))⁻¹ :=
    (by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I).inv₀
      fun τ ↦ by simpa [Complex.ofReal_sub] using sub_I_mul_ne_zero (τ - lam) hε hs
  exact (ha_int.mul_continuousOn hk_cont.continuousOn).congr fun τ _ ↦ (div_eq_mul_inv _ _).symm

/-- Existence and exact integral representation of the symmetric Cauchy principal value of
`(Icc (lam - ρ) (lam + ρ)).indicator (fun τ ↦ a τ / (τ - lam))` at `lam`. -/
theorem hasCauchyPV_div_sub_of_modulus {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    HasCauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam
      (∫ τ in (lam - ρ)..(lam + ρ), (a τ - a lam) / ((τ : ℂ) - lam)) := by
  set I : Set ℝ := Icc (lam - ρ) (lam + ρ)
  set g : ℝ → ℂ := fun τ ↦ (a τ - a lam) / ((τ : ℂ) - lam)
  have hg_int : IntegrableOn g I volume := integrableOn_sub_div_of_modulus hρ ha_meas ha_mod hω_int
  have hlim : Tendsto (cauchyPVTrunc (I.indicator g) lam) (𝓝[>] 0)
      (𝓝 (∫ τ in (lam - ρ)..(lam + ρ), g τ)) := by
    have h := HasCauchyPV.of_integrable (hg_int.integrable_indicator measurableSet_Icc) lam
    rwa [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)] at h
  rw [hasCauchyPV_def]; refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with η hη
  set A : Set ℝ := {τ : ℝ | η < |lam - τ| ∧ |lam - τ| ≤ ρ}
  have hA_meas : MeasurableSet A := (measurableSet_gt_abs_sub lam η).inter
    ((isClosed_le (continuous_abs.comp (continuous_const.sub continuous_id)) continuous_const)
      |>.measurableSet)
  have hI_iff (τ : ℝ) : τ ∈ I ↔ |lam - τ| ≤ ρ := by
    simp only [I, mem_Icc, abs_sub_le_iff]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hA_sub : A ⊆ I := fun τ hτ ↦ (hI_iff τ).mpr hτ.2
  have hA_eq : {y : ℝ | η < |lam - y|} ∩ I = A := by ext τ; simp [A, hI_iff]
  have htrunc_ind (h : ℝ → ℂ) : cauchyPVTrunc (I.indicator h) lam η = ∫ τ in A, h τ := by
    rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Icc,
      show {y : ℝ | η < |lam - y|} ∩ Icc (lam - ρ) (lam + ρ) = A from hA_eq]
  have hinv_int : IntegrableOn (fun τ : ℝ ↦ a lam / ((τ : ℂ) - lam)) A volume := by
    have hfinA : IsFiniteMeasure (volume.restrict A) :=
      ⟨by simpa using lt_of_le_of_lt (measure_mono hA_sub) measure_Icc_lt_top⟩
    refine Integrable.of_bound ((measurable_const.mul
      (Complex.continuous_ofReal.measurable.sub measurable_const).inv).aestronglyMeasurable.congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) (‖a lam‖ / η) ?_
    filter_upwards [ae_restrict_mem hA_meas] with τ hτ
    rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hη.1 hτ.1.le
  have hinv_zero : ∫ τ in A, a lam / ((τ : ℂ) - lam) = 0 := by
    have hof : ∫ τ in A, (((1 : ℝ) / (lam - τ) : ℝ) : ℂ) =
        ((∫ τ in A, (1 : ℝ) / (lam - τ) : ℝ) : ℂ) := integral_ofReal
    rw [show (fun τ : ℝ ↦ a lam / ((τ : ℂ) - lam)) =
        fun τ : ℝ ↦ (-a lam) * (((1 : ℝ) / (lam - τ) : ℝ) : ℂ) by
      ext τ; push_cast; rw [show (lam : ℂ) - τ = -((τ : ℂ) - lam) by ring, div_neg]; ring,
      integral_const_mul, hof, integral_inv_sub_annulus lam η ρ, Complex.ofReal_zero, mul_zero]
  rw [htrunc_ind, htrunc_ind, show (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam)) =
      fun τ ↦ g τ + a lam / ((τ : ℂ) - lam) by ext τ; dsimp only [g]; ring,
    integral_add (hg_int.mono_set hA_sub) hinv_int, hinv_zero, add_zero]

/-- Exact formula for `cauchyPV` of `(Icc (lam - ρ) (lam + ρ)).indicator (fun τ ↦ a τ / (τ - lam))`
at `lam`. -/
theorem cauchyPV_div_sub_of_modulus_eq {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam =
      ∫ τ in (lam - ρ)..(lam + ρ), (a τ - a lam) / ((τ : ℂ) - lam) :=
  (hasCauchyPV_div_sub_of_modulus hρ ha_meas ha_mod hω_int).cauchyPV_eq

/-- Uniform modulus bound on the symmetric Cauchy principal value:
`‖cauchyPV (...) lam‖ ≤ 2 * ∫ t in (0 : ℝ)..ρ, ω t / t`. -/
theorem norm_cauchyPV_div_sub_of_modulus_le {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    ‖cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam‖ ≤
      2 * ∫ t in (0 : ℝ)..ρ, ω t / t := by
  rw [cauchyPV_div_sub_of_modulus_eq hρ ha_meas ha_mod hω_int, sub_eq_add_neg,
    ← intervalIntegral.integral_comp_add_left _ lam (a := -ρ) (b := ρ),
    show (∫ t in (-ρ)..ρ, (a (lam + t) - a lam) / (((lam + t : ℝ) : ℂ) - lam)) =
      ∫ t in (-ρ)..ρ, (a (lam + t) - a lam) / (t : ℂ) from
      intervalIntegral.integral_congr fun _ _ ↦ by simp]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ ‖(a (lam + t) - a lam) / (t : ℂ)‖)
      volume (-ρ) ρ :=
    (intervalIntegrable_norm_shift
      (intervalIntegrable_sub_div_of_modulus hρ ha_meas ha_mod hω_int)).congr fun _ _ ↦ by simp
  simpa [intervalIntegral.integral_const_mul] using intervalIntegral_norm_bound_symm hρ hint_lhs
    (w := fun _ ↦ 1) (by simpa using hω_int) (fun _ ↦ rfl) fun t ht _ ↦ by
      rw [one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (ha_mod t ht) (abs_nonneg t)

end CauchyPVModulus

/-! ### Quantitative Sokhotski--Plemelj Estimate and Uniform Bound -/

section QuantitativeBounds

/-- Exact evaluation of the symmetric regularized Cauchy kernel integral:
$\int_{\lambda - \rho}^{\lambda + \rho} \frac{d\tau}{\tau - \lambda - s \varepsilon i} =
2 i s \arctan(\rho / \varepsilon)$ for $\varepsilon > 0$ and $s = \pm 1$. -/
theorem integral_inv_sub_I_mul_symm (lam ρ : ℝ) {ε s : ℝ} (hε : 0 < ε) (hs : s = 1 ∨ s = -1) :
    ∫ τ in (lam - ρ)..(lam + ρ),
      (1 : ℂ) / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I) =
      Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ) := by
  have hcont_re : Continuous fun t : ℝ ↦ ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun _ ↦ by positivity)
  have hcont_im : Continuous fun t : ℝ ↦
      Complex.I * (s : ℂ) * ((ε / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (by fun_prop) fun _ ↦ by positivity))
  rw [sub_eq_add_neg, ← intervalIntegral.integral_comp_add_left _ lam (a := -ρ) (b := ρ),
    show (∫ t in (-ρ)..ρ, (1 : ℂ) / (((lam + t : ℝ) : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) =
      ∫ t in (-ρ)..ρ, ((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹ from
      intervalIntegral.integral_congr fun _ _ ↦ by simp [one_div],
    intervalIntegral.integral_congr fun t _ ↦ inv_sub_I_mul_eq t hε hs,
    intervalIntegral.integral_add (hcont_re.intervalIntegrable (-ρ) ρ)
      (hcont_im.intervalIntegrable (-ρ) ρ), intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_zero_of_odd (.of_forall fun t ↦ by simp [neg_div]) ρ,
    Complex.ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  have hmul : ∫ t in (-ρ)..ρ, ε / (t ^ 2 + ε ^ 2) = ε * ∫ t in (-ρ)..ρ, (ε ^ 2 + t ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [div_eq_mul_inv, add_comm]
  rw [hmul, integral_inv_sq_add_sq hε.ne', neg_div, Real.arctan_neg,
    mul_inv_cancel_left₀ hε.ne']
  congr 1; exact_mod_cast (by ring :
    Real.arctan (ρ / ε) - -Real.arctan (ρ / ε) = 2 * Real.arctan (ρ / ε))

private lemma split_signed_resolvent {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ ε s : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hs : s = 1 ∨ s = -1)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    IntervalIntegrable
      (fun τ : ℝ ↦ (a τ - a lam) * ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹)
      volume (lam - ρ) (lam + ρ) ∧
    (∫ τ in (lam - ρ)..(lam + ρ),
        a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) =
      (∫ τ in (lam - ρ)..(lam + ρ),
        (a τ - a lam) * ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹) +
      a lam * (Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ)) := by
  set kε : ℝ → ℂ := fun τ ↦ ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹
  have hkε_cont : Continuous kε :=
    (by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I).inv₀
      fun τ ↦ by simpa [Complex.ofReal_sub] using sub_I_mul_ne_zero (τ - lam) hε hs
  have ha_sub_int : IntervalIntegrable (fun τ : ℝ ↦ (a τ - a lam) * kε τ)
      volume (lam - ρ) (lam + ρ) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (integrableOn_of_modulus hρ ha_meas ha_mod hω_int)).sub
        intervalIntegrable_const).mul_continuousOn hkε_cont.continuousOn
  refine ⟨ha_sub_int, ?_⟩
  rw [show (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) =
      fun τ ↦ (a τ - a lam) * kε τ + a lam * kε τ by
      ext τ; dsimp only [kε]; rw [div_eq_mul_inv]; ring,
    intervalIntegral.integral_add ha_sub_int (hkε_cont.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul,
    show ∫ τ in (lam - ρ)..(lam + ρ), kε τ =
      Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ) by
      simpa [kε, one_div] using integral_inv_sub_I_mul_symm lam ρ hε hs]

/-- Quantitative Sokhotski--Plemelj error bound (Mandel 2019, Proposition 7):
for $\varepsilon > 0$ and $s \in \{1, -1\}$,
$$\left\|\int_{\lambda-\rho}^{\lambda+\rho} \frac{a(\tau)}{\tau - \lambda - s\varepsilon i}\,d\tau
  - \mathrm{cauchyPV}(\dots) - s\pi i\, a(\lambda)\right\|
  \le \int_0^\rho \frac{2\varepsilon}{\sqrt{t^2+\varepsilon^2}}\frac{\omega(t)}{t}\,dt
  + (\pi - 2\arctan(\rho/\varepsilon))\|a(\lambda)\|.$$ -/
theorem norm_integral_div_sub_I_mul_sub_cauchyPV_le {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {lam ρ ε s : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hs : s = 1 ∨ s = -1)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    ‖(∫ τ in (lam - ρ)..(lam + ρ),
        a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) -
      cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam -
      (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam‖ ≤
      (∫ t in (0 : ℝ)..ρ, (2 * ε / Real.sqrt (t ^ 2 + ε ^ 2)) * (ω t / t)) +
        (Real.pi - 2 * Real.arctan (ρ / ε)) * ‖a lam‖ := by
  rw [cauchyPV_div_sub_of_modulus_eq hρ ha_meas ha_mod hω_int]
  obtain ⟨ha_sub_int, hsplit⟩ := split_signed_resolvent hρ hε hs ha_meas ha_mod hω_int
  have hg_int := intervalIntegrable_sub_div_of_modulus hρ ha_meas ha_mod hω_int
  have hpt (t : ℝ) :
      (a (lam + t) - a lam) * (((lam + t : ℝ) : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹ -
        (a (lam + t) - a lam) / (((lam + t : ℝ) : ℂ) - lam) =
      (a (lam + t) - a lam) * (((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹ - (t : ℂ)⁻¹) := by
    push_cast; rw [show (lam : ℂ) + t - lam = t by ring, div_eq_mul_inv, mul_sub]
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hbdry : ‖a lam * (Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ) -
      (s : ℂ) * (Real.pi : ℂ) * Complex.I)‖ = (Real.pi - 2 * Real.arctan (ρ / ε)) * ‖a lam‖ := by
    rw [norm_mul, show Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ) -
        (s : ℂ) * (Real.pi : ℂ) * Complex.I =
        (Complex.I * (s : ℂ)) * (((2 * Real.arctan (ρ / ε) - Real.pi : ℝ) : ℂ)) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hs1,
      one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [Real.arctan_lt_pi_div_two (ρ / ε)]), neg_sub, mul_comm]
  have hmain_norm := intervalIntegral_norm_bound_symm hρ
    ((intervalIntegrable_norm_shift (ha_sub_int.sub hg_int)).congr fun t _ ↦ congrArg norm (hpt t))
    (w := fun t : ℝ ↦ ε / Real.sqrt (t ^ 2 + ε ^ 2))
    (integrableOn_mul_bounded_Ioo hω_int
      ((continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
        fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn))
    (fun t ↦ by rw [sq_abs]) fun t ht ht0 ↦ by
      have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hker : ((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹ - (t : ℂ)⁻¹ =
          ((s : ℂ) * (ε : ℂ) * Complex.I) /
            (((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) * (t : ℂ)) := by
        field_simp [hne, sub_I_mul_ne_zero t hε hs]; ring
      rw [norm_mul, hker, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, hs1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
        Complex.norm_I, mul_one, norm_sub_I_mul_eq t ε s hs, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (ha_mod t ht) (by positivity)).trans_eq (by ring)
  rw [show (∫ τ in (lam - ρ)..(lam + ρ), a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) -
      (∫ τ in (lam - ρ)..(lam + ρ), (a τ - a lam) / ((τ : ℂ) - lam)) -
      (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam =
      ((∫ τ in (lam - ρ)..(lam + ρ),
        (a τ - a lam) * ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹) -
        (∫ τ in (lam - ρ)..(lam + ρ), (a τ - a lam) / ((τ : ℂ) - lam))) +
      a lam * (Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ) -
        (s : ℂ) * (Real.pi : ℂ) * Complex.I) by rw [hsplit]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [← intervalIntegral.integral_sub ha_sub_int hg_int, sub_eq_add_neg,
    ← intervalIntegral.integral_comp_add_left _ lam (a := -ρ) (b := ρ),
    intervalIntegral.integral_congr fun t _ ↦ hpt t, hbdry]
  exact add_le_add (hmain_norm.trans_eq (intervalIntegral.integral_congr fun _ _ ↦ by ring)) le_rfl

/-- Uniform-in-$\varepsilon$ bound for the regularized Cauchy integral (Mandel 2019, Proposition 7):
$$\left\|\int_{\lambda-\rho}^{\lambda+\rho} \frac{a(\tau)}{\tau - \lambda - s\varepsilon i}\,d\tau
  \right\| \le 2\pi \left(\int_0^\rho \frac{\omega(t)}{t}\,dt + \|a(\lambda)\|\right).$$ -/
theorem norm_integral_div_sub_I_mul_le {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {lam ρ ε s : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hs : s = 1 ∨ s = -1)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    ‖∫ τ in (lam - ρ)..(lam + ρ),
        a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * ((∫ t in (0 : ℝ)..ρ, ω t / t) + ‖a lam‖) := by
  obtain ⟨ha_sub_int, hsplit⟩ := split_signed_resolvent hρ hε hs ha_meas ha_mod hω_int
  have h1 : ‖∫ τ in (lam - ρ)..(lam + ρ),
        (a τ - a lam) * ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹‖ ≤
      2 * ∫ t in (0 : ℝ)..ρ, ω t / t := by
    rw [sub_eq_add_neg, ← intervalIntegral.integral_comp_add_left _ lam (a := -ρ) (b := ρ),
      show (∫ t in (-ρ)..ρ,
          (a (lam + t) - a lam) * (((lam + t : ℝ) : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹) =
        ∫ t in (-ρ)..ρ, (a (lam + t) - a lam) * ((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹ from
        intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring_nf]
    have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ ‖(a (lam + t) - a lam) *
        ((t : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹‖) volume (-ρ) ρ :=
      (intervalIntegrable_norm_shift ha_sub_int).congr fun t _ ↦ by congr 1; push_cast; ring_nf
    simpa [intervalIntegral.integral_const_mul] using intervalIntegral_norm_bound_symm hρ hint_lhs
      (w := fun _ ↦ 1) (by simpa using hω_int) (fun _ ↦ rfl) fun t ht ht0 ↦ by
        rw [one_mul, norm_mul, norm_inv, norm_sub_I_mul_eq t ε s hs]
        have hinv : (Real.sqrt (t ^ 2 + ε ^ 2))⁻¹ ≤ |t|⁻¹ := inv_anti₀ (abs_pos.mpr ht0)
          (by rw [← Real.sqrt_sq_eq_abs t]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
        exact (mul_le_mul (ha_mod t ht) hinv (by positivity)
          ((norm_nonneg _).trans (ha_mod t ht))).trans_eq (div_eq_mul_inv _ _).symm
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 : ‖a lam * (Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ))‖ ≤
      Real.pi * ‖a lam‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hs1, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two (Real.arctan_nonneg.mpr (by positivity))), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.arctan_lt_pi_div_two (ρ / ε)])
      (norm_nonneg _)
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..ρ, ω t / t := by
    rw [intervalIntegral.integral_of_le hρ.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      div_nonneg (omega_nonneg_on_Ioo ha_mod ht) ht.1.le
  rw [hsplit]
  have h1' : 2 * ∫ t in (0 : ℝ)..ρ, ω t / t ≤ 2 * Real.pi * ∫ t in (0 : ℝ)..ρ, ω t / t :=
    mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) hint_nonneg
  have h2' : Real.pi * ‖a lam‖ ≤ 2 * Real.pi * ‖a lam‖ :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (norm_nonneg _)
  linarith [norm_add_le
    (∫ τ in (lam - ρ)..(lam + ρ),
      (a τ - a lam) * ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)⁻¹)
    (a lam * (Complex.I * (s : ℂ) * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ)))]

end QuantitativeBounds

/-! ### Symmetric Real-Kernel Average Bounds -/

section SymmetricResolvent

/-- Algebraic identity for the symmetric resolvent average:
$\frac{1}{2}\left(\frac{1}{x - i\varepsilon} + \frac{1}{x + i\varepsilon}\right) =
\frac{x}{x^2 + \varepsilon^2}$. -/
theorem half_inv_sub_add_inv_add (x : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (1 / 2 : ℂ) * (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹ + ((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) =
      ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  have hden' : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hε)).ne'
  have h1 : (x : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := fun h ↦ by simpa [hε] using congrArg Complex.im h
  have h2 : (x : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := fun h ↦ by simpa [hε] using congrArg Complex.im h
  push_cast; field_simp [h1, h2, hden']
  linear_combination (2 * (x : ℂ) * (ε : ℂ) ^ 2) * Complex.I_sq

/-- Interval integrability of the symmetric real-kernel integrand for `ε ≠ 0`. -/
theorem intervalIntegrable_symmetric_resolvent_of_modulus {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {lam ρ ε : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    IntervalIntegrable (fun τ : ℝ ↦
        a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ))
      volume (lam - ρ) (lam + ρ) := by
  have ha_int := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
    (integrableOn_of_modulus hρ ha_meas ha_mod hω_int)
  have hk_cont : Continuous fun τ : ℝ ↦ (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div (by fun_prop)
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne')
  exact ha_int.mul_continuousOn hk_cont.continuousOn

/-- Integral identity linking the symmetric real-kernel integral to the half-sum of the signed
regularized Cauchy integrals. -/
theorem integral_symmetric_resolvent_eq_half_add {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {lam ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    (∫ τ in (lam - ρ)..(lam + ρ),
        a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) =
      (1 / 2 : ℂ) *
        ((∫ τ in (lam - ρ)..(lam + ρ), a τ / ((τ : ℂ) - lam - (ε : ℂ) * Complex.I)) +
         (∫ τ in (lam - ρ)..(lam + ρ), a τ / ((τ : ℂ) - lam + (ε : ℂ) * Complex.I))) := by
  have hp : IntervalIntegrable (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam - (ε : ℂ) * Complex.I))
      volume (lam - ρ) (lam + ρ) :=
    (intervalIntegrable_div_sub_I_mul_of_modulus hρ hε (Or.inl rfl)
      ha_meas ha_mod hω_int).congr fun _ _ ↦ by simp
  have hm : IntervalIntegrable (fun τ : ℝ ↦ a τ / ((τ : ℂ) - lam + (ε : ℂ) * Complex.I))
      volume (lam - ρ) (lam + ρ) :=
    (intervalIntegrable_div_sub_I_mul_of_modulus hρ hε (Or.inr rfl)
      ha_meas ha_mod hω_int).congr fun _ _ ↦ by simp [sub_eq_add_neg]
  rw [← intervalIntegral.integral_add hp hm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← half_inv_sub_add_inv_add (τ - lam) hε.ne']; push_cast; simp only [div_eq_mul_inv]; ring

private lemma integral_symmetric_resolvent_eq_centered {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {lam ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    IntervalIntegrable (fun τ : ℝ ↦
        (a τ - a lam) * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ))
      volume (lam - ρ) (lam + ρ) ∧
    (∫ τ in (lam - ρ)..(lam + ρ),
        a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) =
      ∫ τ in (lam - ρ)..(lam + ρ),
        (a τ - a lam) * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  set kr : ℝ → ℂ := fun τ ↦ (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)
  have hkr_cont : Continuous kr :=
    Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div (by fun_prop)
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε.ne')).ne')
  have ha_sub_int : IntervalIntegrable (fun τ : ℝ ↦ (a τ - a lam) * kr τ)
      volume (lam - ρ) (lam + ρ) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (integrableOn_of_modulus hρ ha_meas ha_mod hω_int)).sub
        intervalIntegrable_const).mul_continuousOn hkr_cont.continuousOn
  refine ⟨ha_sub_int, ?_⟩
  have hconst_zero : ∫ τ in (lam - ρ)..(lam + ρ), a lam * kr τ = 0 := by
    rw [intervalIntegral.integral_const_mul, sub_eq_add_neg,
      ← intervalIntegral.integral_comp_add_left kr lam (a := -ρ) (b := ρ),
      show (∫ t in (-ρ)..ρ, kr (lam + t)) = ∫ t in (-ρ)..ρ, ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) from
        intervalIntegral.integral_congr fun t _ ↦ by dsimp only [kr]; simp,
      intervalIntegral.integral_ofReal,
      intervalIntegral.integral_eq_zero_of_odd (.of_forall fun t ↦ by simp [neg_div]) ρ,
      Complex.ofReal_zero, mul_zero]
  rw [show (fun τ : ℝ ↦ a τ * kr τ) = fun τ ↦ (a τ - a lam) * kr τ + a lam * kr τ by ext; ring,
    intervalIntegral.integral_add ha_sub_int (hkr_cont.intervalIntegrable _ _ |>.const_mul _),
    hconst_zero, add_zero]

/-- Quantitative symmetric real-kernel average error bound:
$$\left\|\int_{\lambda-\rho}^{\lambda+\rho}
  a(\tau)\frac{\tau-\lambda}{(\tau-\lambda)^2+\varepsilon^2}\,d\tau
  - \mathrm{cauchyPV}(\dots)\right\|
  \le \int_0^\rho \frac{2\varepsilon^2}{t^2+\varepsilon^2}\frac{\omega(t)}{t}\,dt.$$ -/
theorem norm_integral_symmetric_resolvent_sub_cauchyPV_le {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {lam ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    ‖(∫ τ in (lam - ρ)..(lam + ρ),
        a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) -
      cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam‖ ≤
      ∫ t in (0 : ℝ)..ρ, (2 * ε ^ 2 / (t ^ 2 + ε ^ 2)) * (ω t / t) := by
  rw [cauchyPV_div_sub_of_modulus_eq hρ ha_meas ha_mod hω_int]
  obtain ⟨ha_sub_int, hsplit⟩ :=
    integral_symmetric_resolvent_eq_centered hρ hε ha_meas ha_mod hω_int
  have hg_int := intervalIntegrable_sub_div_of_modulus hρ ha_meas ha_mod hω_int
  have hpt (t : ℝ) :
      (a (lam + t) - a lam) * (((lam + t - lam) / ((lam + t - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ) -
        (a (lam + t) - a lam) / (((lam + t : ℝ) : ℂ) - lam) =
      (a (lam + t) - a lam) * (((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) - (t : ℂ)⁻¹) := by
    rw [show lam + t - lam = t by ring, show ((lam + t : ℝ) : ℂ) - lam = t by push_cast; ring,
      div_eq_mul_inv (a (lam + t) - a lam), mul_sub]
  rw [hsplit, ← intervalIntegral.integral_sub ha_sub_int hg_int, sub_eq_add_neg,
    ← intervalIntegral.integral_comp_add_left _ lam (a := -ρ) (b := ρ),
    intervalIntegral.integral_congr fun t _ ↦ hpt t]
  refine (intervalIntegral_norm_bound_symm hρ
    ((intervalIntegrable_norm_shift (ha_sub_int.sub hg_int)).congr fun t _ ↦ congrArg norm (hpt t))
    (w := fun t : ℝ ↦ ε ^ 2 / (t ^ 2 + ε ^ 2))
    (integrableOn_mul_bounded_Ioo hω_int
      ((continuous_const.div (by fun_prop) fun _ ↦ (by positivity)).continuousOn))
    (fun t ↦ by rw [sq_abs]) fun t ht ht0 ↦ ?_).trans_eq
    (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hden' : (t : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : t ^ 2 + ε ^ 2 ≠ 0)
  rw [norm_mul, show (((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) - (t : ℂ)⁻¹) =
      ((-ε ^ 2 / ((t ^ 2 + ε ^ 2) * t) : ℝ) : ℂ) by push_cast; field_simp [hne, hden']; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg ε), abs_mul,
    abs_of_pos (by positivity : 0 < t ^ 2 + ε ^ 2)]
  exact (mul_le_mul_of_nonneg_right (ha_mod t ht) (by positivity)).trans_eq
    (by field_simp [(by positivity : t ^ 2 + ε ^ 2 ≠ 0), (abs_pos.mpr ht0).ne'])

/-- Uniform-in-$\varepsilon$ bound for the symmetric real-kernel average integral:
`‖∫ a(τ) (τ - lam)/((τ - lam)^2 + ε^2) dτ‖ ≤ 2 * ∫ t in (0 : ℝ)..ρ, ω t / t`. -/
theorem norm_integral_symmetric_resolvent_le {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {lam ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    ‖∫ τ in (lam - ρ)..(lam + ρ),
        a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)‖ ≤
      2 * ∫ t in (0 : ℝ)..ρ, ω t / t := by
  obtain ⟨ha_sub_int, hsplit⟩ :=
    integral_symmetric_resolvent_eq_centered hρ hε ha_meas ha_mod hω_int
  rw [hsplit, sub_eq_add_neg, ← intervalIntegral.integral_comp_add_left _ lam (a := -ρ) (b := ρ),
    show (∫ t in (-ρ)..ρ,
        (a (lam + t) - a lam) * (((lam + t - lam) / ((lam + t - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) =
      ∫ t in (-ρ)..ρ, (a (lam + t) - a lam) * ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ) from
      intervalIntegral.integral_congr fun t _ ↦ by simp]
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ‖(a (lam + t) - a lam) * ((t / (t ^ 2 + ε ^ 2) : ℝ) : ℂ)‖) volume (-ρ) ρ :=
    (intervalIntegrable_norm_shift ha_sub_int).congr fun t _ ↦ by simp
  simpa [intervalIntegral.integral_const_mul] using intervalIntegral_norm_bound_symm hρ hint_lhs
    (w := fun _ ↦ 1) (by simpa using hω_int) (fun _ ↦ rfl) fun t ht ht0 ↦ by
      rw [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < t ^ 2 + ε ^ 2)]
      have hker : |t| / (t ^ 2 + ε ^ 2) ≤ 1 / |t| := by
        rw [div_le_div_iff₀ (by positivity) (abs_pos.mpr ht0), one_mul, ← sq_abs]
        linarith [sq_nonneg ε]
      exact (mul_le_mul (ha_mod t ht) hker (by positivity)
        ((norm_nonneg _).trans (ha_mod t ht))).trans_eq (by ring)

end SymmetricResolvent

/-! ### Limiting Absorption Convergence as ε → 0⁺ -/

section LimitingAbsorption

private lemma tendsto_integral_weighted_modulus_zero {a : ℝ → ℂ} {ω : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume)
    (hw_cont : ∀ ⦃ε : ℝ⦄, 0 < ε → ContinuousOn (w ε) (Icc 0 ρ))
    (hw_nonneg : ∀ ⦃ε t : ℝ⦄, 0 < ε → t ∈ Ioo 0 ρ → 0 ≤ w ε t)
    (hw_le : ∀ ⦃ε t : ℝ⦄, 0 < ε → t ∈ Ioo 0 ρ → w ε t ≤ 2)
    (hw_lim : ∀ ⦃t : ℝ⦄, t ∈ Ioo 0 ρ → Tendsto (fun ε : ℝ ↦ w ε t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ρ, w ε t * (ω t / t)) (𝓝[>] 0) (𝓝 0) := by
  rw [show (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ρ, w ε t * (ω t / t)) =
      fun ε : ℝ ↦ ∫ t in Ioo 0 ρ, w ε t * (ω t / t) from funext fun _ ↦ by
        rw [intervalIntegral.integral_of_le hρ.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]]
  simpa using tendsto_integral_filter_of_dominated_convergence (G := ℝ) (ι := ℝ) (l := 𝓝[>] (0 : ℝ))
    (μ := volume.restrict (Ioo 0 ρ)) (F := fun ε t ↦ w ε t * (ω t / t)) (f := fun _ ↦ (0 : ℝ))
    (fun t : ℝ ↦ 2 * (ω t / t))
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (integrableOn_mul_bounded_Ioo hω_int (hw_cont hε)).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hω_nn : 0 ≤ ω t / t := div_nonneg (omega_nonneg_on_Ioo ha_mod ht) ht.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg hε ht) hω_nn)]
        exact mul_le_mul_of_nonneg_right (hw_le hε ht) hω_nn)
    (hω_int.const_mul 2)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa using (hw_lim ht).mul_const (ω t / t))

/-- Limiting absorption convergence for the signed Sokhotski--Plemelj integral as
$\varepsilon \to 0^+$:
$$\int_{\lambda-\rho}^{\lambda+\rho} \frac{a(\tau)}{\tau - \lambda - s\varepsilon i}\,d\tau
  \xrightarrow{\varepsilon \to 0^+} \mathrm{cauchyPV}(\dots) + s\pi i\,a(\lambda).$$ -/
theorem tendsto_integral_div_sub_I_mul {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s = 1 ∨ s = -1)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    Tendsto
      (fun ε : ℝ ↦ ∫ τ in (lam - ρ)..(lam + ρ),
        a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam +
        (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto
      (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ρ, (2 * ε / Real.sqrt (t ^ 2 + ε ^ 2)) * (ω t / t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_integral_weighted_modulus_zero
      (w := fun ε t : ℝ ↦ 2 * ε / Real.sqrt (t ^ 2 + ε ^ 2)) hρ ha_mod hω_int
      (fun ε hε ↦ (continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
        fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn)
      (fun ε t hε _ ↦ by positivity) (fun ε t hε _ ↦ ?_) (fun t ht ↦ ?_)
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith [show ε ≤ Real.sqrt (t ^ 2 + ε ^ 2) by
        simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (by linarith [sq_nonneg t] :
          ε ^ 2 ≤ t ^ 2 + ε ^ 2)]
    · have hne : Real.sqrt (t ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
        rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq ht.1.le]; exact ht.1.ne'
      have hcont : ContinuousAt (fun ε : ℝ ↦ 2 * ε / Real.sqrt (t ^ 2 + ε ^ 2)) 0 := by
        fun_prop (disch := exact hne)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have harctan : Tendsto (fun ε : ℝ ↦ Real.arctan (ρ / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Tendsto.const_mul_atTop hρ tendsto_inv_nhdsGT_zero)
  have h2 : Tendsto (fun ε : ℝ ↦ (Real.pi - 2 * Real.arctan (ρ / ε)) * ‖a lam‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hsub := ((tendsto_const_nhds (x := Real.pi)).sub (harctan.const_mul 2)).mul_const ‖a lam‖
    rwa [show (Real.pi - 2 * (Real.pi / 2)) * ‖a lam‖ = 0 by ring] at hsub
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using h1.add h2)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [sub_add_eq_sub_sub]
  exact norm_integral_div_sub_I_mul_sub_cauchyPV_le hρ hε hs ha_meas ha_mod hω_int

/-- Limiting absorption convergence for the symmetric real-kernel average integral as
$\varepsilon \to 0^+$. -/
theorem tendsto_integral_symmetric_resolvent {a : ℝ → ℂ} {ω : ℝ → ℝ} {lam ρ : ℝ}
    (hρ : 0 < ρ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_mod : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ ω |t|)
    (hω_int : IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 ρ) volume) :
    Tendsto
      (fun ε : ℝ ↦ ∫ τ in (lam - ρ)..(lam + ρ),
        a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ρ, (2 * ε ^ 2 / (t ^ 2 + ε ^ 2)) * (ω t / t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_integral_weighted_modulus_zero
      (w := fun ε t : ℝ ↦ 2 * ε ^ 2 / (t ^ 2 + ε ^ 2)) hρ ha_mod hω_int
      (fun ε hε ↦ (continuous_const.div (by fun_prop) fun _ ↦ (by positivity)).continuousOn)
      (fun ε t hε _ ↦ by positivity)
      (fun ε t hε _ ↦ by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t])
      (fun t ht ↦ ?_)
    have hne : t ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by linarith [sq_pos_of_pos ht.1]
    have hcont : ContinuousAt (fun ε : ℝ ↦ 2 * ε ^ 2 / (t ^ 2 + ε ^ 2)) 0 := by
      fun_prop (disch := exact hne)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact norm_integral_symmetric_resolvent_sub_cauchyPV_le hρ hε ha_meas ha_mod hω_int

end LimitingAbsorption

/-! ### Hölder Modulus Corollaries -/

section HolderCorollaries

private lemma integrableOn_holder_div {C b ρ : ℝ} (hρ : 0 < ρ) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ (C * t ^ b) / t) (Ioo 0 ρ) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.le]
  refine ((intervalIntegral.intervalIntegrable_rpow' (r := b - 1)
    (by linarith)).const_mul C).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht0 ht
  rw [uIoc_of_le hρ.le] at ht
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1.le (Ne.symm (by simpa using ht0))
  change C * t ^ (b - 1) = (C * t ^ b) / t
  rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring

private lemma integral_holder_div {C b ρ : ℝ} (hρ : 0 < ρ) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..ρ, (C * t ^ b) / t = (C / b) * ρ ^ b := by
  have heq : ∫ t in (0 : ℝ)..ρ, (C * t ^ b) / t = ∫ t in (0 : ℝ)..ρ, C * t ^ (b - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht hmem
    rw [uIoc_of_le hρ.le] at hmem
    have ht_pos : 0 < t := lt_of_le_of_ne hmem.1.le (Ne.symm (by simpa using ht))
    rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring
  rw [heq, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < b - 1)), Real.zero_rpow (by linarith),
    sub_zero, show b - 1 + 1 = b by ring]; ring

/-- Existence of the symmetric Cauchy principal value for a Hölder-continuous function (`b > 0`). -/
theorem hasCauchyPV_div_sub_of_holder {a : ℝ → ℂ} {lam ρ C b : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_holder : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ C * |t| ^ b) :
    HasCauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam
      (∫ τ in (lam - ρ)..(lam + ρ), (a τ - a lam) / ((τ : ℂ) - lam)) :=
  hasCauchyPV_div_sub_of_modulus hρ ha_meas ha_holder (integrableOn_holder_div hρ hb)

/-- Uniform-in-$\varepsilon$ bound for a Hölder-continuous function with exponent `b > 0`. -/
theorem norm_integral_div_sub_I_mul_le_of_holder {a : ℝ → ℂ} {lam ρ ε s C b : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hs : s = 1 ∨ s = -1) (hb : 0 < b)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_holder : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ C * |t| ^ b) :
    ‖∫ τ in (lam - ρ)..(lam + ρ), a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * ((C / b) * ρ ^ b + ‖a lam‖) := by
  have h := norm_integral_div_sub_I_mul_le hρ hε hs ha_meas ha_holder
    (integrableOn_holder_div hρ hb)
  rwa [integral_holder_div hρ hb] at h

private lemma integral_rpow_div_weight_le {w : ℝ → ℝ} {b m R : ℝ}
    (hR : 0 ≤ R) (hb0 : 0 < b) (hbm : b < m)
    (hw_cont : Continuous w) (hw_pos : ∀ u : ℝ, 0 < w u)
    (hw_ge_one : ∀ u : ℝ, 0 ≤ u → 1 ≤ w u)
    (hw_ge_rpow : ∀ u : ℝ, 1 ≤ u → u ^ m ≤ w u) :
    ∫ u in (0 : ℝ)..R, u ^ (b - 1) / w u ≤ m / (b * (m - b)) := by
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (b - 1) / w u) volume 0 R :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
      (by linarith : (-1 : ℝ) < b - 1)).mul_continuousOn
      (hw_cont.inv₀ fun u ↦ (hw_pos u).ne').continuousOn).congr
      fun _ _ ↦ (div_eq_mul_inv _ _).symm
  have hpart0 : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      IntervalIntegrable (fun u : ℝ ↦ u ^ (b - 1) / w u) volume 0 c →
      ∫ u in (0 : ℝ)..c, u ^ (b - 1) / w u ≤ 1 / b := fun hc0 hc1 hci ↦ by
    have h1 := intervalIntegral.integral_mono_on hc0 hci
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun u hu ↦
      div_le_self (Real.rpow_nonneg hu.1 _) (hw_ge_one u hu.1)
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < b - 1)), Real.zero_rpow (by linarith),
      sub_zero, show b - 1 + 1 = b by ring] at h1
    exact h1.trans (div_le_div_of_nonneg_right (Real.rpow_le_one hc0 hc1 hb0.le) hb0.le)
  rw [show m / (b * (m - b)) = 1 / b + 1 / (m - b) by
    field_simp [hb0.ne', (sub_pos.mpr hbm).ne']; ring]
  rcases le_or_gt R 1 with hle1 | hgt1
  · linarith [hpart0 hR hle1 hint_u, div_nonneg zero_le_one (sub_pos.mpr hbm).le]
  · have hint01 := hint_u.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hR]; exact Icc_subset_Icc le_rfl hgt1.le)
    have hint1r := hint_u.mono_set (by
      rw [uIcc_of_le hgt1.le, uIcc_of_le hR]; exact Icc_subset_Icc zero_le_one le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1r]
    have hpart2 : ∫ u in (1 : ℝ)..R, u ^ (b - 1) / w u ≤ 1 / (m - b) := by
      have h1 : ∫ u in (1 : ℝ)..R, u ^ (b - 1) / w u ≤ ∫ u in (1 : ℝ)..R, u ^ (b - 1 - m) := by
        refine intervalIntegral.integral_mono_on hgt1.le hint1r
          (intervalIntegral.intervalIntegrable_rpow
            (Or.inr (notMem_uIcc_of_lt zero_lt_one (zero_lt_one.trans hgt1)))) fun u hu ↦ ?_
        have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
        exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _)
          (Real.rpow_pos_of_pos hu_pos _) (hw_ge_rpow u hu.1)).trans_eq
          (Real.rpow_sub hu_pos (b - 1) m).symm
      refine h1.trans ?_
      rw [integral_rpow (Or.inr ⟨by linarith,
          notMem_uIcc_of_lt zero_lt_one (zero_lt_one.trans hgt1)⟩), Real.one_rpow,
        show b - 1 - m + 1 = -(m - b) by ring,
        show (R ^ (-(m - b)) - 1) / (-(m - b)) = (1 - R ^ (-(m - b))) / (m - b) by
          field_simp [(sub_pos.mpr hbm).ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hR (-(m - b))])
        (sub_pos.mpr hbm).le
    exact add_le_add (hpart0 zero_le_one le_rfl hint01) hpart2

private lemma integral_holder_rescaled {w : ℝ → ℝ} {C b ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∫ t in (0 : ℝ)..ρ, w (t / ε) * (C * t ^ b / t) =
      (C * ε ^ b) * ∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) * w u := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ w (t / ε) * (C * t ^ b / t)) hε.ne' (a := 0) (b := ρ / ε)
  simp only [mul_zero, mul_div_cancel₀ _ hε.ne', smul_eq_mul] at hcomp
  rw [show ∫ t in (0 : ℝ)..ρ, w (t / ε) * (C * t ^ b / t) =
      ε * ∫ u in (0 : ℝ)..(ρ / ε), w ((ε * u) / ε) * (C * (ε * u) ^ b / (ε * u)) by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul],
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu hmem
  rw [uIoc_of_le (div_nonneg hρ.le hε.le)] at hmem
  have hu_pos : 0 < u := lt_of_le_of_ne hmem.1.le (Ne.symm (by simpa using hu))
  rw [mul_div_cancel_left₀ u hε.ne', Real.mul_rpow hε.le hu_pos.le,
    Real.rpow_sub hu_pos, Real.rpow_one]
  field_simp [hε.ne', hu_pos.ne']

/-- Quantitative Sokhotski--Plemelj error bound for a Hölder-continuous function (`0 < b < 1`). -/
theorem norm_integral_div_sub_I_mul_sub_cauchyPV_le_of_holder {a : ℝ → ℂ}
    {lam ρ ε s C b : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hs : s = 1 ∨ s = -1)
    (hC : 0 ≤ C) (hb0 : 0 < b) (hb1 : b < 1)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_holder : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ C * |t| ^ b) :
    ‖(∫ τ in (lam - ρ)..(lam + ρ), a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) -
      cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam -
      (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam‖ ≤
      (2 * C / (b * (1 - b))) * ε ^ b + (2 * ε / ρ) * ‖a lam‖ := by
  have hbase := norm_integral_div_sub_I_mul_sub_cauchyPV_le hρ hε hs ha_meas ha_holder
    (integrableOn_holder_div hρ hb0)
  have harctan_bd : Real.pi - 2 * Real.arctan (ρ / ε) ≤ 2 * ε / ρ := by
    have hinv := Real.arctan_inv_of_pos (div_pos hρ hε); rw [inv_div] at hinv
    linarith [Real.arctan_le_self (div_nonneg hε.le hρ.le), show 2 * (ε / ρ) = 2 * ε / ρ by ring]
  have hcongr : ∫ t in (0 : ℝ)..ρ, (2 * ε / Real.sqrt (t ^ 2 + ε ^ 2)) * (C * t ^ b / t) =
      ∫ t in (0 : ℝ)..ρ, (2 / Real.sqrt ((t / ε) ^ 2 + 1)) * (C * t ^ b / t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show t ^ 2 + ε ^ 2 = ε ^ 2 * ((t / ε) ^ 2 + 1) by field_simp [hε.ne'],
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]; field_simp [hε.ne']
  have hu_le :
      ∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) / Real.sqrt (u ^ 2 + 1) ≤ 1 / (b * (1 - b)) := by
    simpa using integral_rpow_div_weight_le (div_nonneg hρ.le hε.le) hb0 hb1
      (Real.continuous_sqrt.comp (by fun_prop)) (fun _ ↦ Real.sqrt_pos.mpr (by positivity))
      (fun u _ ↦ by simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg u] : 1 ≤ u ^ 2 + 1))
      (fun u hu ↦ by
        rw [Real.rpow_one]
        simpa [Real.sqrt_sq (zero_le_one.trans hu)] using
          Real.sqrt_le_sqrt (by linarith : u ^ 2 ≤ u ^ 2 + 1))
  have hmain : ∫ t in (0 : ℝ)..ρ, (2 * ε / Real.sqrt (t ^ 2 + ε ^ 2)) * (C * t ^ b / t) ≤
      (2 * C / (b * (1 - b))) * ε ^ b := by
    rw [hcongr, integral_holder_rescaled (w := fun u : ℝ ↦ 2 / Real.sqrt (u ^ 2 + 1)) hρ hε,
      show (∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) * (2 / Real.sqrt (u ^ 2 + 1))) =
        2 * ∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) / Real.sqrt (u ^ 2 + 1) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_left hu_le (mul_nonneg (mul_nonneg zero_le_two hC)
      (Real.rpow_nonneg hε.le _))).trans_eq' (by ring) |>.trans_eq (by ring)
  exact hbase.trans (add_le_add hmain (mul_le_mul_of_nonneg_right harctan_bd (norm_nonneg _)))

/-- Pure $O(\varepsilon^b)$ Sokhotski--Plemelj error bound for `0 < b < 1` and `ε ≤ ρ`. -/
theorem norm_integral_div_sub_I_mul_sub_cauchyPV_le_of_holder_of_le {a : ℝ → ℂ}
    {lam ρ ε s C b : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) (hs : s = 1 ∨ s = -1)
    (hC : 0 ≤ C) (hb0 : 0 < b) (hb1 : b < 1)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_holder : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ C * |t| ^ b) :
    ‖(∫ τ in (lam - ρ)..(lam + ρ), a τ / ((τ : ℂ) - lam - (s : ℂ) * (ε : ℂ) * Complex.I)) -
      cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam -
      (s : ℂ) * (Real.pi : ℂ) * Complex.I * a lam‖ ≤
      (2 * C / (b * (1 - b)) + 2 * ‖a lam‖ / ρ ^ b) * ε ^ b := by
  have h := norm_integral_div_sub_I_mul_sub_cauchyPV_le_of_holder hρ hε hs hC hb0 hb1
    ha_meas ha_holder
  have hle : ε / ρ ≤ ε ^ b / ρ ^ b := by
    rw [← Real.div_rpow hε.le hρ.le]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hε hρ) ((div_le_one hρ).mpr hερ) hb1.le
  linarith [show (2 * ε / ρ) * ‖a lam‖ ≤ (2 * ‖a lam‖ / ρ ^ b) * ε ^ b from
    (show (2 * ε / ρ) * ‖a lam‖ = 2 * ‖a lam‖ * (ε / ρ) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two (norm_nonneg _))).trans_eq (by ring))]

/-- Quantitative symmetric real-kernel error bound for a Hölder-continuous function
(`0 < b < 2`). -/
theorem norm_integral_symmetric_resolvent_sub_cauchyPV_le_of_holder {a : ℝ → ℂ}
    {lam ρ ε C b : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hC : 0 ≤ C) (hb0 : 0 < b) (hb2 : b < 2)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (lam - ρ) (lam + ρ))))
    (ha_holder : ∀ t ∈ Icc (-ρ) ρ, ‖a (lam + t) - a lam‖ ≤ C * |t| ^ b) :
    ‖(∫ τ in (lam - ρ)..(lam + ρ), a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) -
      cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam‖ ≤
      (4 * C / (b * (2 - b))) * ε ^ b := by
  have hbase := norm_integral_symmetric_resolvent_sub_cauchyPV_le hρ hε ha_meas ha_holder
    (integrableOn_holder_div hρ hb0)
  have hu_le : ∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) / (u ^ 2 + 1) ≤ 2 / (b * (2 - b)) :=
    integral_rpow_div_weight_le (div_nonneg hρ.le hε.le) hb0 hb2
      (by fun_prop) (fun _ ↦ by positivity) (fun u _ ↦ by linarith [sq_nonneg u])
      (fun u _ ↦ by rw [Real.rpow_two]; linarith)
  rw [show (∫ t in (0 : ℝ)..ρ, (2 * ε ^ 2 / (t ^ 2 + ε ^ 2)) * (C * t ^ b / t)) =
      ∫ t in (0 : ℝ)..ρ, (2 / ((t / ε) ^ 2 + 1)) * (C * t ^ b / t) from
      intervalIntegral.integral_congr fun _ _ ↦ by field_simp [hε.ne'],
    integral_holder_rescaled (w := fun u : ℝ ↦ 2 / (u ^ 2 + 1)) hρ hε,
    show (∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) * (2 / (u ^ 2 + 1))) =
      2 * ∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) / (u ^ 2 + 1) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hbase
  calc ‖(∫ τ in (lam - ρ)..(lam + ρ), a τ * (((τ - lam) / ((τ - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) -
        cauchyPV ((Icc (lam - ρ) (lam + ρ)).indicator fun τ ↦ a τ / ((τ : ℂ) - lam)) lam‖
      ≤ (2 * C * ε ^ b) * ∫ u in (0 : ℝ)..(ρ / ε), u ^ (b - 1) / (u ^ 2 + 1) :=
        hbase.trans_eq (by ring)
    _ ≤ (4 * C / (b * (2 - b))) * ε ^ b := (mul_le_mul_of_nonneg_left hu_le
        (mul_nonneg (mul_nonneg zero_le_two hC) (Real.rpow_nonneg hε.le _))).trans_eq (by ring)

end HolderCorollaries

/-! ### One-Dimensional Oscillatory Cauchy Principal Value Uniform Bounds -/

section OscillatoryPV

/-- Complex scalar multiplication of a symmetric Cauchy principal value. -/
theorem HasCauchyPV.const_mul {f : ℝ → ℂ} {x : ℝ} {L : ℂ} (c : ℂ) (h : HasCauchyPV f x L) :
    HasCauchyPV (fun y ↦ c * f y) x (c * L) := by
  rw [hasCauchyPV_def] at h ⊢
  exact (h.const_mul c).congr fun η ↦ by simp [cauchyPVTrunc_def, integral_const_mul]

private lemma le_abs_of_notMem_Icc {ρ u : ℝ} (hu : u ∉ Icc (-ρ) ρ) : ρ ≤ |u| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h | h <;> [linarith [neg_le_abs u]; linarith [le_abs_self u]]

private lemma norm_exp_I_mul_mul (lam u : ℝ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ))‖ = 1 := by
  rw [show Complex.I * (lam : ℂ) * (u : ℂ) = ((lam * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integral_eq_intervalIntegral_of_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → E}
    (hf : ∀ u : ℝ, u ∉ Icc (-ρ) ρ → f u = 0) : ∫ u, f u = ∫ u in (-ρ)..ρ, f u := by
  have hind : f = (Icc (-ρ) ρ).indicator f := by
    ext u; by_cases hu : u ∈ Icc (-ρ) ρ <;> simp [hu, hf]
  conv_lhs => rw [hind]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- Since `cutoffScale η ρ` vanishes for `|t| ≥ ρ`, multiplying by `cutoffScale η ρ` is
invariant under restricting to `Icc (-ρ) ρ`. -/
theorem indicator_Icc_cutoffScale_eq {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η) {ρ : ℝ} (hρ : 0 < ρ)
    (f : ℝ → ℂ) :
    (Icc (-ρ) ρ).indicator (fun t : ℝ ↦ (cutoffScale η ρ t : ℂ) * f t) =
      fun t : ℝ ↦ (cutoffScale η ρ t : ℂ) * f t := by
  ext t; by_cases ht : t ∈ Icc (-ρ) ρ
  · simp [ht]
  · simp [ht, cutoffScale_eq_zero hη hρ (le_abs_of_notMem_Icc ht)]

private lemma integrable_cutoffScale_sin_div {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) :
    Integrable (fun u : ℝ ↦ cutoffScale η ρ u * Real.sin (lam * u) / u) volume := by
  have hh_cont : Continuous (fun u : ℝ ↦ cutoffScale η ρ u * (lam * Real.sinc (lam * u))) :=
    (cutoffScale_continuous hη ρ).mul
      (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
  refine (hh_cont.integrable_of_hasCompactSupport
    (cutoffScale_hasCompactSupport hη hρ).mul_right).congr ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu
  have hu0 : u ≠ 0 := by simpa using hu
  by_cases hlam : lam = 0
  · subst hlam; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hlam hu0)]; field_simp [hlam, hu0]

private noncomputable abbrev cutoffExpDiv (η : ℝ → ℝ) (ρ lam u : ℝ) : ℂ :=
  (cutoffScale η ρ u : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)

private lemma integrableOn_cutoffScale_exp_div {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (lam : ℝ) :
    IntegrableOn (cutoffExpDiv η ρ lam) {u : ℝ | δ < |0 - u|} volume := by
  set S : Set ℝ := {u : ℝ | δ < |0 - u|}
  set A : Set ℝ := Icc (-ρ) ρ ∩ S
  have hS_meas : MeasurableSet S := measurableSet_gt_abs_sub 0 δ
  have hA_meas : MeasurableSet A := measurableSet_Icc.inter hS_meas
  have hfinA : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa using lt_of_le_of_lt (measure_mono inter_subset_left) measure_Icc_lt_top⟩
  have hm : AEStronglyMeasurable (cutoffExpDiv η ρ lam) (volume.restrict A) :=
    (((Complex.continuous_ofReal.comp (cutoffScale_continuous hη ρ)).mul
      (Complex.continuous_exp.comp (by fun_prop))).measurable.div
        Complex.continuous_ofReal.measurable).aestronglyMeasurable
  have hA_int : IntegrableOn (cutoffExpDiv η ρ lam) A volume := by
    refine Integrable.of_bound hm (1 / δ) ?_
    filter_upwards [ae_restrict_mem hA_meas] with u hu
    rw [cutoffExpDiv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoffScale_nonneg hη ρ u), norm_exp_I_mul_mul, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hδu : δ ≤ |u| := by
      have := hu.2; simp only [S, mem_ofPred_eq, zero_sub, abs_neg] at this; exact this.le
    exact div_le_div₀ zero_le_one (cutoffScale_le_one hη ρ u) hδ hδu
  rw [← integrable_indicator_iff hS_meas]; rw [← integrable_indicator_iff hA_meas] at hA_int
  refine hA_int.congr (.of_forall fun u ↦ ?_)
  by_cases huS : u ∈ S
  · by_cases huI : u ∈ Icc (-ρ) ρ
    · simp [A, huI, huS]
    · simp [A, huI, huS, cutoffExpDiv, cutoffScale_eq_zero hη hρ (le_abs_of_notMem_Icc huI)]
  · simp [A, huS]

/-- Existence and real sine-integral formula for the oscillatory Cauchy principal value of
`u ↦ cutoffScale η ρ u * exp (I * lam * u) / u` at `0`. -/
theorem hasCauchyPV_cutoffScale_exp_div {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) :
    HasCauchyPV (fun u : ℝ ↦ (cutoffScale η ρ u : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) 0
      (Complex.I * ((∫ t in (-ρ)..ρ, cutoffScale η ρ t * Real.sin (lam * t) / t : ℝ) : ℂ)) := by
  set g_odd : ℝ → ℝ := fun u ↦ cutoffScale η ρ u * Real.cos (lam * u) / u
  set g_even : ℝ → ℝ := fun u ↦ cutoffScale η ρ u * Real.sin (lam * u) / u
  have hdecomp : cutoffExpDiv η ρ lam = fun u : ℝ ↦ (g_odd u : ℂ) + Complex.I * (g_even u : ℂ) := by
    ext u; dsimp only [cutoffExpDiv, g_odd, g_even]
    rw [show Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) =
        (Real.cos (lam * u) : ℂ) + (Real.sin (lam * u) : ℂ) * Complex.I by
      rw [show Complex.I * (lam : ℂ) * (u : ℂ) = ((lam * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]]
    push_cast; ring
  have hodd_pv : HasCauchyPV (fun u : ℝ ↦ (g_odd u : ℂ)) 0 0 := by
    rw [hasCauchyPV_def]; refine tendsto_const_nhds.congr fun δ ↦ ?_
    have hof : ∫ y in {y : ℝ | δ < |0 - y|}, (g_odd y : ℂ) =
        ((∫ y in {y : ℝ | δ < |0 - y|}, g_odd y : ℝ) : ℂ) := integral_ofReal
    have hzero : ∫ u in {u : ℝ | δ < |0 - u|}, g_odd u = 0 := by
      set S : Set ℝ := {u : ℝ | δ < |0 - u|}
      have hsupp : ∀ u : ℝ, u ∉ Icc (-ρ) ρ → S.indicator g_odd u = 0 := fun u hu ↦ by
        by_cases huS : u ∈ S <;>
          simp [huS, g_odd, cutoffScale_eq_zero hη hρ (le_abs_of_notMem_Icc hu)]
      have hodd_ind : Function.Odd (S.indicator g_odd) := fun u ↦ by
        have hmem : -u ∈ S ↔ u ∈ S := by simp [S]
        by_cases hu : u ∈ S
        · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu]
          simp [g_odd, cutoffScale_neg hη, div_neg]
        · rw [indicator_of_notMem (fun h ↦ hu (hmem.mp h)), indicator_of_notMem hu, neg_zero]
      rw [← integral_indicator (measurableSet_gt_abs_sub 0 δ),
        integral_eq_intervalIntegral_of_support hρ hsupp,
        intervalIntegral.integral_eq_zero_of_odd (.of_forall hodd_ind) ρ]
    rw [cauchyPVTrunc_def, hof, hzero, Complex.ofReal_zero]
  have heven_intC : Integrable (fun u : ℝ ↦ Complex.I * (g_even u : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp (integrable_cutoffScale_sin_div hη hρ lam)).const_mul _
  have heven_val : ∫ u, Complex.I * (g_even u : ℂ) =
      Complex.I * ((∫ t in (-ρ)..ρ, g_even t : ℝ) : ℂ) := by
    have hof : ∫ u, (g_even u : ℂ) = ((∫ u, g_even u : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, hof, integral_eq_intervalIntegral_of_support hρ fun u hu ↦ by
      simp [g_even, cutoffScale_eq_zero hη hρ (le_abs_of_notMem_Icc hu)]]
  have heven_pv : HasCauchyPV (fun u : ℝ ↦ Complex.I * (g_even u : ℂ)) 0
      (Complex.I * ((∫ t in (-ρ)..ρ, g_even t : ℝ) : ℂ)) := by
    simpa [heven_val] using HasCauchyPV.of_integrable heven_intC 0
  have hodd_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun u : ℝ ↦ (g_odd u : ℂ)) {u : ℝ | δ < |0 - u|} volume := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    refine ((integrableOn_cutoffScale_exp_div hη hρ hδ lam).sub
      heven_intC.integrableOn).congr_fun (fun u _ ↦ ?_) (measurableSet_gt_abs_sub 0 δ)
    simp only [Pi.sub_apply, hdecomp]; ring
  change HasCauchyPV (cutoffExpDiv η ρ lam) 0 _; rw [hdecomp]
  simpa using hodd_pv.add heven_pv hodd_int (.of_forall fun _ ↦ heven_intC.integrableOn)

/-- Scale- and frequency-uniform bound on the oscillatory Cauchy principal value of
`u ↦ cutoffScale η ρ u * exp (I * lam * u) / u` at `0`: bounded by `2 * (π + 5)` uniformly in
`lam : ℝ` and `ρ > 0`. -/
theorem norm_cauchyPV_cutoffScale_exp_div_le {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) :
    ‖cauchyPV (fun u : ℝ ↦ (cutoffScale η ρ u : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) 0‖ ≤ 2 * (Real.pi + 5) := by
  rw [(hasCauchyPV_cutoffScale_exp_div hη hρ lam).cauchyPV_eq, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  set g : ℝ → ℝ := fun t ↦ cutoffScale η ρ t * Real.sin (lam * t) / t
  have hg_int : Integrable g volume := integrable_cutoffScale_sin_div hη hρ lam
  have heven : ∫ t in (-ρ)..ρ, g t = 2 * ∫ t in (0 : ℝ)..ρ, g t := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ρ) g
    rw [neg_zero] at hcomp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := -ρ) (b := 0)) (hg_int.intervalIntegrable (a := 0) (b := ρ)),
      ← hcomp, show (∫ t in (0 : ℝ)..ρ, g (-t)) = ∫ t in (0 : ℝ)..ρ, g t from
        intervalIntegral.integral_congr fun t _ ↦ by simp [g, cutoffScale_neg hη, div_neg, neg_div],
      two_mul]
  have hsplit : ∫ t in (0 : ℝ)..ρ, g t = (∫ t in (0 : ℝ)..(ρ / 2), g t) + ∫ t in (ρ / 2)..ρ, g t :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int.intervalIntegrable (a := 0)
      (b := ρ / 2)) (hg_int.intervalIntegrable (a := ρ / 2) (b := ρ))).symm
  have h1 : |∫ t in (0 : ℝ)..(ρ / 2), g t| ≤ Real.pi + 4 := by
    by_cases hlam : lam = 0
    · subst hlam
      simp only [g, zero_mul, Real.sin_zero, mul_zero, zero_div, intervalIntegral.integral_zero,
        abs_zero]; positivity
    · have hcongr : ∫ t in (0 : ℝ)..(ρ / 2), g t =
          ∫ t in (0 : ℝ)..(ρ / 2), lam * Real.sinc (lam * t) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht hmem
        rw [uIoc_of_le (by linarith)] at hmem
        have ht0 : t ≠ 0 := by simpa using ht
        dsimp only [g]; rw [cutoffScale_eq_one hη hρ (by rw [abs_of_pos hmem.1]; exact hmem.2),
          one_mul, Real.sinc_of_ne_zero (mul_ne_zero hlam ht0)]; field_simp [hlam, ht0]
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := ρ / 2)
        Real.sinc hlam
      simp only [mul_zero, smul_eq_mul] at hsub
      have hcongr2 : ∫ u in (0 : ℝ)..(lam * (ρ / 2)), Real.sinc u =
          ∫ u in (0 : ℝ)..(lam * (ρ / 2)), Real.sin u / u := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu _
        exact Real.sinc_of_ne_zero (by simpa using hu)
      rw [hcongr, intervalIntegral.integral_const_mul, hsub, ← mul_assoc,
        mul_inv_cancel₀ hlam, one_mul, hcongr2]
      exact abs_integral_sin_div_le 0 (lam * (ρ / 2))
  have h2 : |∫ t in (ρ / 2)..ρ, g t| ≤ 1 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / ρ)
      (a := ρ / 2) (b := ρ) (f := g) fun t ht ↦ by
        rw [uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (cutoffScale_nonneg hη ρ t),
          abs_of_pos (by linarith [ht.1] : 0 < t)]
        have hnum : cutoffScale η ρ t * |Real.sin (lam * t)| ≤ 1 := by
          simpa using mul_le_mul (cutoffScale_le_one hη ρ t) (Real.abs_sin_le_one _)
            (abs_nonneg _) zero_le_one
        exact (div_le_div₀ zero_le_one hnum (half_pos hρ) ht.1.le).trans_eq (by ring)
    rw [Real.norm_eq_abs, show ρ - ρ / 2 = ρ / 2 by ring, abs_of_pos (half_pos hρ)] at hbd
    exact hbd.trans_eq (by field_simp [hρ.ne'])
  rw [heven, hsplit, abs_mul, abs_of_pos zero_lt_two]
  linarith [abs_add_le (∫ t in (0 : ℝ)..(ρ / 2), g t) (∫ t in (ρ / 2)..ρ, g t)]

private lemma indicator_cutoffScale_exp_div_eq {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) :
    (Icc (-ρ) ρ).indicator (cutoffExpDiv η ρ lam) = cutoffExpDiv η ρ lam := by
  simpa [cutoffExpDiv, mul_div_assoc] using indicator_Icc_cutoffScale_eq hη hρ
    (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) / (t : ℂ))

/-- Indicator form of `hasCauchyPV_cutoffScale_exp_div` on `Icc (-ρ) ρ`. -/
theorem hasCauchyPV_indicator_cutoffScale_exp_div {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) :
    HasCauchyPV ((Icc (-ρ) ρ).indicator fun t : ℝ ↦ (cutoffScale η ρ t : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) / (t : ℂ)) 0
      (Complex.I * ((∫ t in (-ρ)..ρ, cutoffScale η ρ t * Real.sin (lam * t) / t : ℝ) : ℂ)) := by
  change HasCauchyPV ((Icc (-ρ) ρ).indicator (cutoffExpDiv η ρ lam)) 0 _
  rw [indicator_cutoffScale_exp_div_eq hη hρ lam]; exact hasCauchyPV_cutoffScale_exp_div hη hρ lam

/-- Uniform-in-frequency bound for the indicator form of the oscillatory cutoff principal value. -/
theorem norm_cauchyPV_indicator_cutoffScale_exp_div_le {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) :
    ‖cauchyPV ((Icc (-ρ) ρ).indicator fun t : ℝ ↦ (cutoffScale η ρ t : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) / (t : ℂ)) 0‖ ≤ 2 * (Real.pi + 5) := by
  change ‖cauchyPV ((Icc (-ρ) ρ).indicator (cutoffExpDiv η ρ lam)) 0‖ ≤ _
  rw [indicator_cutoffScale_exp_div_eq hη hρ lam]
  exact norm_cauchyPV_cutoffScale_exp_div_le hη hρ lam

/-- For `b : ℝ → ℂ` of class `C¹` supported in `Icc (-ρ) ρ` and any even unit cutoff `η`, the
subtracted quotient `u ↦ (b u - b 0 * cutoffScale η ρ u) / u` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sub_mul_cutoffScale_div {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) {b : ℝ → ℂ} (hb : ContDiff ℝ 1 b)
    (hb_supp : Function.support b ⊆ Icc (-ρ) ρ) :
    Integrable (fun u : ℝ ↦ (b u - b 0 * (cutoffScale η ρ u : ℂ)) / (u : ℂ)) volume := by
  set h : ℝ → ℂ := fun u ↦ b u - b 0 * (cutoffScale η ρ u : ℂ)
  have hh_cd : ContDiff ℝ 1 h := hb.sub (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ((cutoffScale_contDiff hη ρ).of_le (by simp))))
  have hh0 : h 0 = 0 := by
    simp [h, cutoffScale_eq_one hη hρ (by simpa using (half_pos hρ).le : |(0 : ℝ)| ≤ ρ / 2)]
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := -ρ) (b := ρ)).exists_isMaxOn
    ⟨0, ⟨by linarith, hρ.le⟩⟩ (continuous_norm.comp (hh_cd.continuous_deriv le_rfl)).continuousOn
  set M : ℝ := max ‖deriv h x₀‖ 0
  have hlip : ∀ u ∈ Icc (-ρ) ρ, ‖h u‖ ≤ M * |u| := fun u hu ↦ by
    simpa [hh0, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hh_cd.differentiable one_ne_zero x) (fun x hx ↦ (hx₀ hx).trans (le_max_left _ _))
      (convex_Icc (-ρ) ρ) ⟨by linarith, hρ.le⟩ hu
  have hint_on : IntegrableOn (fun u : ℝ ↦ h u / (u : ℂ)) (Icc (-ρ) ρ) volume := by
    refine Integrable.of_bound
      (hh_cd.continuous.measurable.div Complex.continuous_ofReal.measurable).aestronglyMeasurable
      M ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu0 : u = 0
    · subst hu0; simp [M]
    · exact (div_le_iff₀ (abs_pos.mpr hu0)).2 (hlip u hu)
  rw [← integrable_indicator_iff measurableSet_Icc] at hint_on
  refine hint_on.congr (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Icc (-ρ) ρ
  · simp [h, hu]
  · have hb0 : b u = 0 := by by_contra hne; exact hu (hb_supp hne)
    simp [hu, hb0, cutoffScale_eq_zero hη hρ (le_abs_of_notMem_Icc hu)]

/-- Oscillatory Cauchy principal value existence and smooth cutoff decomposition for `b : ℝ → ℂ`
of class `C¹` supported in `Icc (-ρ) ρ`. -/
theorem hasCauchyPV_oscillatory_div_of_contDiff {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) {b : ℝ → ℂ} (hb : ContDiff ℝ 1 b)
    (hb_supp : Function.support b ⊆ Icc (-ρ) ρ) (lam : ℝ) :
    HasCauchyPV (fun u : ℝ ↦ b u * Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) 0
      (b 0 * cauchyPV (fun u : ℝ ↦ (cutoffScale η ρ u : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) 0 +
        ∫ u in (-ρ)..ρ, ((b u - b 0 * (cutoffScale η ρ u : ℂ)) / (u : ℂ)) *
          Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ))) := by
  set r : ℝ → ℂ := fun u ↦ ((b u - b 0 * (cutoffScale η ρ u : ℂ)) / (u : ℂ)) *
    Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ))
  have hk_pv : HasCauchyPV (fun u ↦ b 0 * cutoffExpDiv η ρ lam u) 0
      (b 0 * cauchyPV (cutoffExpDiv η ρ lam) 0) := by
    have h := hasCauchyPV_cutoffScale_exp_div hη hρ lam; rw [h.cauchyPV_eq]; exact h.const_mul (b 0)
  have hq_int := integrable_sub_mul_cutoffScale_div hη hρ hb hb_supp
  have hr_int : Integrable r volume := hq_int.norm.mono' (hq_int.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun u ↦ by simp [r, norm_exp_I_mul_mul])
  have hr_eq : ∫ u, r u = ∫ u in (-ρ)..ρ, r u :=
    integral_eq_intervalIntegral_of_support hρ fun u hu ↦ by
      have hb0 : b u = 0 := by by_contra hne; exact hu (hb_supp hne)
      simp [r, hb0, cutoffScale_eq_zero hη hρ (le_abs_of_notMem_Icc hu)]
  have hr_pv : HasCauchyPV r 0 (∫ u in (-ρ)..ρ, r u) := by
    simpa [hr_eq] using HasCauchyPV.of_integrable hr_int 0
  have hk_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun u : ℝ ↦ b 0 * cutoffExpDiv η ρ lam u) {u : ℝ | δ < |0 - u|} volume := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (integrableOn_cutoffScale_exp_div hη hρ hδ lam).const_mul (b 0)
  rw [show (fun u : ℝ ↦ b u * Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) =
      fun u ↦ b 0 * cutoffExpDiv η ρ lam u + r u by ext u; dsimp only [cutoffExpDiv, r]; ring]
  exact hk_pv.add hr_pv hk_int (.of_forall fun _ ↦ hr_int.integrableOn)

/-- Exact decomposition formula for `cauchyPV` of `u ↦ b u * exp (I * lam * u) / u` at `0`. -/
theorem cauchyPV_oscillatory_div_of_contDiff_eq {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) {b : ℝ → ℂ} (hb : ContDiff ℝ 1 b)
    (hb_supp : Function.support b ⊆ Icc (-ρ) ρ) (lam : ℝ) :
    cauchyPV (fun u : ℝ ↦ b u * Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) 0 =
      b 0 * cauchyPV (fun u : ℝ ↦ (cutoffScale η ρ u : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) 0 +
        ∫ u in (-ρ)..ρ, ((b u - b 0 * (cutoffScale η ρ u : ℂ)) / (u : ℂ)) *
          Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) :=
  (hasCauchyPV_oscillatory_div_of_contDiff hη hρ hb hb_supp lam).cauchyPV_eq

/-- Uniform-in-frequency bound for the oscillatory Cauchy principal value of a `C¹` compactly
supported amplitude `b : ℝ → ℂ`. -/
theorem norm_cauchyPV_oscillatory_div_of_contDiff_le {η : ℝ → ℝ} (hη : IsEvenUnitCutoff η)
    {ρ : ℝ} (hρ : 0 < ρ) {b : ℝ → ℂ} (hb : ContDiff ℝ 1 b)
    (hb_supp : Function.support b ⊆ Icc (-ρ) ρ) (lam : ℝ) :
    ‖cauchyPV (fun u : ℝ ↦ b u *
        Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) / (u : ℂ)) 0‖ ≤
      2 * (Real.pi + 5) * ‖b 0‖ +
        ∫ u in (-ρ)..ρ, ‖(b u - b 0 * (cutoffScale η ρ u : ℂ)) / (u : ℂ)‖ := by
  rw [cauchyPV_oscillatory_div_of_contDiff_eq hη hρ hb hb_supp lam]
  have h1 : ‖b 0 * cauchyPV (cutoffExpDiv η ρ lam) 0‖ ≤ 2 * (Real.pi + 5) * ‖b 0‖ := by
    rw [norm_mul, mul_comm (2 * (Real.pi + 5)) ‖b 0‖]
    exact mul_le_mul_of_nonneg_left (norm_cauchyPV_cutoffScale_exp_div_le hη hρ lam) (norm_nonneg _)
  have h2 : ‖∫ u in (-ρ)..ρ, ((b u - b 0 * (cutoffScale η ρ u : ℂ)) / (u : ℂ)) *
      Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ))‖ ≤
      ∫ u in (-ρ)..ρ, ‖(b u - b 0 * (cutoffScale η ρ u : ℂ)) / (u : ℂ)‖ :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
      (intervalIntegral.integral_congr fun u _ ↦ by rw [norm_mul, norm_exp_I_mul_mul, mul_one])
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end OscillatoryPV

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive evaluation witness: for `a ≡ 1` and `lam = 0`,
$\int_{-\rho}^{\rho} \frac{d\tau}{\tau - \varepsilon i} = 2i\arctan(\rho/\varepsilon)$. -/
theorem integral_const_one_div_sub_I_mul_eq {ρ ε : ℝ} (hε : 0 < ε) :
    ∫ τ in (-ρ)..ρ, (1 : ℂ) / ((τ : ℂ) - (ε : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.arctan (ρ / ε) : ℝ) : ℂ) := by
  simpa using integral_inv_sub_I_mul_symm 0 ρ hε (Or.inl rfl)

/-- Positive principal-value witness: `1` on `[-ρ, ρ]` has `HasCauchyPV` equal to `0` at `0`. -/
theorem hasCauchyPV_const_one_div_sub_zero {ρ : ℝ} (hρ : 0 < ρ) :
    HasCauchyPV ((Icc (-ρ) ρ).indicator fun τ : ℝ ↦ (1 : ℂ) / (τ : ℂ)) 0 0 := by
  simpa using hasCauchyPV_div_sub_of_modulus (a := fun _ : ℝ ↦ (1 : ℂ)) (ω := fun _ : ℝ ↦ (0 : ℝ))
    (lam := 0) hρ aestronglyMeasurable_const (fun _ _ ↦ by simp) (by simp [IntegrableOn])

/-- Positive limiting absorption witness: `∫ τ in (-ρ)..ρ, 1 / (τ - ε * I) → I * π` as `ε → 0⁺`. -/
theorem tendsto_integral_const_one_div_sub_I_mul {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ ↦ ∫ τ in (-ρ)..ρ, (1 : ℂ) / ((τ : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.pi : ℂ))) := by
  have h := tendsto_integral_div_sub_I_mul (a := fun _ : ℝ ↦ (1 : ℂ)) (ω := fun _ : ℝ ↦ (0 : ℝ))
    (lam := 0) (s := 1) hρ (Or.inl rfl) aestronglyMeasurable_const (fun _ _ ↦ by simp)
    (by simp [IntegrableOn])
  have hpv : cauchyPV ((Icc (0 - ρ) (0 + ρ)).indicator fun τ : ℝ ↦
      (1 : ℂ) / ((τ : ℂ) - (0 : ℝ))) 0 = 0 := by
    simpa using (hasCauchyPV_const_one_div_sub_zero hρ).cauchyPV_eq
  rw [hpv] at h; simpa [mul_comm Complex.I (Real.pi : ℂ)] using h

/-- Non-integrability witness: `t ↦ 1 / t` is not integrable on `Ioo 0 ρ` for any `ρ > 0`. -/
theorem not_integrableOn_inv_Ioo {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / t) (Ioo 0 ρ) volume := by
  intro h
  have hinv := (intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.le).2
    (h.congr_fun (fun t _ ↦ one_div t) measurableSet_Ioo)
  rw [intervalIntegrable_inv_iff] at hinv
  exact hinv.elim hρ.ne fun hmem ↦ hmem (by rw [uIcc_of_le hρ.le]; exact ⟨le_rfl, hρ.le⟩)

/-- Negative modulus-sharpness witness: the Heaviside jump function admits no Dini-type modulus
`ω` with `ω t / t` integrable on `(0, 1)`. -/
theorem not_integrableOn_modulus_of_heaviside :
    ¬ ∃ ω : ℝ → ℝ,
      (∀ t ∈ Icc (-1 : ℝ) 1,
        ‖(if (0 : ℝ) ≤ 0 + t then (1 : ℂ) else 0) - (if (0 : ℝ) ≤ 0 then (1 : ℂ) else 0)‖ ≤
          ω |t|) ∧
      IntegrableOn (fun t : ℝ ↦ ω t / t) (Ioo 0 1) volume := by
  rintro ⟨ω, hmod, hint⟩; apply not_integrableOn_inv_Ioo zero_lt_one
  refine hint.mono' (measurable_const.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hm := hmod (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [show ¬ (0 : ℝ) ≤ 0 + -t by linarith [ht.1], ↓reduceIte, le_refl, zero_sub, norm_neg,
    norm_one, abs_neg, abs_of_pos ht.1] at hm
  rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos ht.1)]
  exact div_le_div_of_nonneg_right hm ht.1.le

/-- Negative principal-value witness: the Heaviside jump function on `[-1, 1]` does not admit a
symmetric Cauchy principal value at `0` for `τ ↦ H(τ) / τ`. -/
theorem not_exists_hasCauchyPV_heaviside_div :
    ¬ ∃ L : ℂ, HasCauchyPV
      ((Icc (-1 : ℝ) 1).indicator fun τ : ℝ ↦ (if 0 ≤ τ then (1 : ℂ) else 0) / (τ : ℂ)) 0 L := by
  rintro ⟨L, hL⟩
  set f : ℝ → ℂ :=
    (Icc (-1 : ℝ) 1).indicator fun τ : ℝ ↦ (if 0 ≤ τ then (1 : ℂ) else 0) / (τ : ℂ)
  have heval : ∀ᶠ η in 𝓝[>] (0 : ℝ), (cauchyPVTrunc f 0 η).re = -Real.log η := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    have hset : ∫ y in {y : ℝ | η < |0 - y|}, f y = ∫ y in Ioc η 1, ((y⁻¹ : ℝ) : ℂ) := by
      have hind : {y : ℝ | η < |0 - y|}.indicator f =
          (Ioc η 1).indicator fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ) := by
        ext y; by_cases hy : y ∈ Ioc η 1
        · have h1 : η < |0 - y| := by
            rw [zero_sub, abs_neg, abs_of_pos (hη.1.trans hy.1)]; exact hy.1
          rw [indicator_of_mem h1, indicator_of_mem hy]
          simp [f, show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hη.1, hy.1], hy.2⟩,
            (hη.1.trans hy.1).le, one_div]
        · rw [indicator_of_notMem hy]; by_cases h1 : η < |0 - y|
          · rw [indicator_of_mem h1]; dsimp only [f]
            by_cases h2 : y ∈ Icc (-1 : ℝ) 1
            · rw [indicator_of_mem h2]
              simp [show ¬ (0 ≤ y) from fun hnn ↦ hy (by
                rw [zero_sub, abs_neg, abs_of_nonneg hnn] at h1; exact ⟨h1, h2.2⟩)]
            · rw [indicator_of_notMem h2]
          · rw [indicator_of_notMem h1]
      rw [← integral_indicator (measurableSet_gt_abs_sub 0 η), hind,
        integral_indicator measurableSet_Ioc]
    have hof : ∫ y in Ioc η 1, ((y⁻¹ : ℝ) : ℂ) = ((∫ y in Ioc η 1, y⁻¹ : ℝ) : ℂ) := integral_ofReal
    rw [cauchyPVTrunc_def, hset, hof, Complex.ofReal_re, ← intervalIntegral.integral_of_le hη.2.le,
      integral_inv_of_pos hη.1 zero_lt_one, Real.log_div one_ne_zero hη.1.ne', Real.log_one,
      zero_sub]
  exact not_tendsto_nhds_of_tendsto_atTop ((tendsto_neg_atBot_atTop.comp
    Real.tendsto_log_nhdsGT_zero).congr' (heval.mono fun _ hη ↦ hη.symm)) L.re
    ((Complex.continuous_re.tendsto L).comp hL)

end Witnesses

end MeasureTheory
