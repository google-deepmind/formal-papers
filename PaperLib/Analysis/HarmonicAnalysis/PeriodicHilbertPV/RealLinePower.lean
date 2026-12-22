module

public import PaperLib.Analysis.Fourier.TruncatedHilbert
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import PaperLib.Analysis.SpecialFunctions.RieszMellin
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Real-Line Power and Logarithmic Cauchy Principal Values

This module evaluates real-line symmetric Cauchy principal values for power-law and
logarithmic-type kernels and analyzes the smoothness and parity of the outer tail integrals
over $\{y \in \mathbb{R} : |y| > \pi\}$:
1. the half-line power principal value
   $\mathrm{p.v.} \int_0^\infty t^{\nu - 1}/(t - 1)\,dt = -\pi \cot(\pi \nu)$ for $0 < \nu < 1$;
2. the real-line Hilbert transforms of $|y|^{\nu - 1}$ and $|y|^{\nu - 1}\mathrm{sgn}(y)$ for
   $0 < \nu < 1$;
3. parity, integrability, $C^\infty$ smoothness on $(-\pi, \pi)$, and $(-\pi, \pi)$ restriction
   identities for `PaperLib.MeasureTheory.powerTailIntegralEven` and
   `PaperLib.MeasureTheory.powerTailIntegralOdd`;
4. closed-form principal values on $(-\pi, \pi)$ for $\mathrm{sgn}(y)/(y - u)$, $|y|/(y - u)$,
   and $y/(y - u)$, plus concrete witnesses at $\nu = 1/2, u = 1$.

## Main declarations

* `PaperLib.MeasureTheory.hasCauchyPV_rpow_div_sub_one_Ioi`,
  `PaperLib.MeasureTheory.cauchyPV_rpow_div_sub_one_Ioi`
* `PaperLib.MeasureTheory.hasCauchyPV_abs_rpow_div_sub`,
  `PaperLib.MeasureTheory.cauchyPV_abs_rpow_div_sub`,
  `PaperLib.MeasureTheory.inv_pi_mul_cauchyPV_abs_rpow_div_sub`,
  `PaperLib.MeasureTheory.hasCauchyPV_abs_rpow_sign_div_sub`,
  `PaperLib.MeasureTheory.cauchyPV_abs_rpow_sign_div_sub`,
  `PaperLib.MeasureTheory.inv_pi_mul_cauchyPV_abs_rpow_sign_div_sub`
* `PaperLib.MeasureTheory.powerTailIntegralEven`, `PaperLib.MeasureTheory.powerTailIntegralOdd`,
  `PaperLib.MeasureTheory.powerTailIntegralEven_def`,
  `PaperLib.MeasureTheory.powerTailIntegralOdd_def`,
  `PaperLib.MeasureTheory.powerTailIntegralEven_neg`,
  `PaperLib.MeasureTheory.powerTailIntegralOdd_neg`,
  `PaperLib.MeasureTheory.integrableOn_abs_rpow_div_sub_tail`,
  `PaperLib.MeasureTheory.integrableOn_abs_rpow_sign_div_sub_tail`,
  `PaperLib.MeasureTheory.contDiffOn_powerTailIntegralEven`,
  `PaperLib.MeasureTheory.contDiffOn_powerTailIntegralOdd`,
  `PaperLib.MeasureTheory.hasCauchyPV_abs_rpow_div_sub_Ioo`,
  `PaperLib.MeasureTheory.hasCauchyPV_abs_rpow_sign_div_sub_Ioo`
* `PaperLib.MeasureTheory.hasCauchyPV_sign_div_sub_Ioo`,
  `PaperLib.MeasureTheory.hasCauchyPV_abs_div_sub_Ioo`,
  `PaperLib.MeasureTheory.hasCauchyPV_id_div_sub_Ioo`,
  `PaperLib.MeasureTheory.cauchyPV_abs_rpow_div_sub_half_one`,
  `PaperLib.MeasureTheory.cauchyPV_abs_rpow_sign_div_sub_half_one`

## References

* Spencer Locke, Dmitry E. Pelinovsky, *Peaked Stokes waves as solutions of Babenko's equation*,
  arXiv:2410.20452 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Auxiliary Measurability, Symmetry, and Trigonometric Helpers -/

private lemma measurableSet_gt_abs_sub (x η : ℝ) : MeasurableSet {y : ℝ | η < |x - y|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma measurableSet_tail_abs_gt_pi : MeasurableSet {y : ℝ | Real.pi < |y|} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

private lemma measurable_realSign : Measurable Real.sign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma measurable_abs_rpow (p : ℝ) : Measurable (fun y : ℝ ↦ |y| ^ p) :=
  continuous_abs.measurable.pow_const p

private lemma abs_realSign_le_one (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> norm_num

private lemma realSign_mul_self (y : ℝ) : Real.sign y * y = |y| := by
  rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    [exact (by rw [Real.sign_of_neg hy, abs_of_neg hy]; ring); simp;
      exact (by rw [Real.sign_of_pos hy, abs_of_pos hy]; ring)]

private lemma realSign_mul_of_pos {u : ℝ} (hu : 0 < u) (t : ℝ) :
    Real.sign (u * t) = Real.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht <;>
    [rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hu ht), Real.sign_of_neg ht]; simp;
      rw [Real.sign_of_pos (mul_pos hu ht), Real.sign_of_pos ht]]

private lemma half_angle_cot_tan {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi) :
    Real.cot θ + (Real.sin θ)⁻¹ = Real.cot (θ / 2) ∧
      (Real.sin θ)⁻¹ - Real.cot θ = Real.tan (θ / 2) := by
  set t : ℝ := θ / 2
  have ht0 : 0 < t := half_pos hθ0
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 (by dsimp [t]; linarith)).ne'
  have hcos : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [t]; linarith⟩).ne'
  rw [show θ = 2 * t by dsimp [t]; ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
  exact ⟨by field_simp [hsin, hcos]; ring,
    by field_simp [hsin, hcos]; linarith [Real.sin_sq_add_cos_sq t]⟩

private lemma cauchyPVTrunc_neg_arg (f : ℝ → ℝ) (u η : ℝ) :
    cauchyPVTrunc f u η = cauchyPVTrunc (fun s ↦ f (-s)) (-u) η := by
  rw [cauchyPVTrunc_def, cauchyPVTrunc_def, ← integral_indicator (measurableSet_gt_abs_sub u η),
    ← integral_indicator (measurableSet_gt_abs_sub (-u) η),
    ← integral_neg_eq_self (({y : ℝ | η < |u - y|}).indicator f)]
  congr 1; funext s; simp only [indicator_apply, mem_ofPred_eq,
    show |u - -s| = |-u - s| by rw [show u - -s = -(-u - s) by ring, abs_neg]]

private lemma cauchyPVTrunc_comp_mul_pos (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) (η : ℝ) :
    cauchyPVTrunc f u η = u * cauchyPVTrunc (fun t ↦ f (u * t)) 1 (η / u) := by
  rw [cauchyPVTrunc_def, cauchyPVTrunc_def, ← integral_indicator (measurableSet_gt_abs_sub u η),
    ← integral_indicator (measurableSet_gt_abs_sub 1 (η / u)),
    show ∫ y : ℝ, ({y : ℝ | η < |u - y|}).indicator f y =
        u * ∫ t : ℝ, ({y : ℝ | η < |u - y|}).indicator f (u * t) by
      have hsc := Measure.integral_comp_mul_left (({y : ℝ | η < |u - y|}).indicator f) u
      rw [abs_of_pos (inv_pos.mpr hu), smul_eq_mul] at hsc
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]]
  congr 2; funext t; simp only [indicator_apply, mem_ofPred_eq,
    show (η < |u - u * t|) ↔ (η / u < |1 - t|) by
      rw [show u - u * t = u * (1 - t) by ring, abs_mul, abs_of_pos hu,
        div_lt_iff₀ hu, mul_comm]]

private lemma tendsto_div_const_nhdsGT {u : ℝ} (hu : 0 < u) :
    Tendsto (fun η : ℝ ↦ η / u) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [zero_div] using ((continuous_id.div_const u).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with η hη using div_pos hη hu)

/-! ### Part 1: Positive Half-Line Power PV Integral -/

private lemma halfLine_rpow_excised_integrable_and_eq {ν η : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ν - 1) / (t - 1)) ({t : ℝ | η < |1 - t|} ∩ Ioi 0) ∧
      cauchyPVTrunc ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ (ν - 1) / (t - 1)) 1 η =
        (∫ s in Ioo 0 (1 - η), (s ^ (-ν) - s ^ (ν - 1)) / (1 - s)) +
          ∫ s in Ico (1 - η) ((1 + η)⁻¹), s ^ (-ν) / (1 - s) := by
  set f : ℝ → ℝ := fun t ↦ t ^ (ν - 1) / (t - 1)
  set h : ℝ → ℝ := fun s ↦ s ^ (-ν) / (1 - s)
  set S : Set ℝ := Ioo 0 ((1 + η)⁻¹)
  have hS_split : S = Ioo 0 (1 - η) ∪ Ico (1 - η) ((1 + η)⁻¹) :=
    (Ioo_union_Ico_eq_Ioo (a := 0) (b := 1 - η) (c := (1 + η)⁻¹) (by linarith)
      (by rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_pos_of_pos hη0])).symm
  have hS_disj : Disjoint (Ioo 0 (1 - η)) (Ico (1 - η) ((1 + η)⁻¹)) :=
    disjoint_left.2 fun _ h1 h2 ↦ (not_le_of_gt h1.2) h2.1
  have hpow_int : ∀ {p b : ℝ}, -1 < p → 0 < b → b < 1 →
      IntegrableOn (fun s : ℝ ↦ s ^ p / (1 - s)) (Ioo 0 b) := by
    intro p b hp hb0 hb1
    have hpow := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) hb0).2 hp
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p / (1 - s)) (Ioo 0 b) :=
      (ContinuousOn.rpow_const continuousOn_id fun s (hs : s ∈ Ioo 0 b) ↦ Or.inl hs.1.ne').div
        (continuousOn_const.sub continuousOn_id)
        fun s (hs : s ∈ Ioo 0 b) ↦ sub_ne_zero.mpr (hs.2.trans hb1).ne'
    refine (hpow.const_mul (1 - b)⁻¹).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
      abs_of_pos (sub_pos.mpr (hs.2.trans hb1)), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.mpr hb1) (by linarith [hs.2]))
      (Real.rpow_pos_of_pos hs.1 _).le
  have hf_left_int : IntegrableOn f (Ioo 0 (1 - η)) :=
    (hpow_int (p := ν - 1) (b := 1 - η) (by linarith) (by linarith) (by linarith)).neg.congr_fun
      (fun t _ ↦ by dsimp only [Pi.neg_apply, f]; rw [← div_neg]; congr 1; ring)
      measurableSet_Ioo
  have h_S_int : IntegrableOn h S :=
    hpow_int (p := -ν) (b := (1 + η)⁻¹) (by linarith) (inv_pos.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ (by linarith))
  have hderiv : ∀ s ∈ S, HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(s ^ 2)⁻¹) S s :=
    fun _ hs ↦ (hasDerivAt_inv hs.1.ne').hasDerivWithinAt
  have himg : (fun s : ℝ ↦ s⁻¹) '' S = Ioi (1 + η) := by
    ext t; simp only [S, mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨s, ⟨hs0, hs1⟩, h⟩ ↦ h ▸ (lt_inv_comm₀ (by linarith) hs0).mpr hs1,
      fun ht ↦ ⟨t⁻¹, ⟨inv_pos.mpr (by linarith), inv_strictAnti₀ (by linarith) ht⟩, inv_inv t⟩⟩
  have htrans : ∀ s ∈ S, |-(s ^ 2)⁻¹| • f s⁻¹ = h s := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2.trans (inv_lt_one_of_one_lt₀ (by linarith))
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs0))]
    dsimp only [f, h]
    rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, show -(ν - 1) = 1 + (-ν) by ring,
      Real.rpow_add hs0, Real.rpow_one, show s⁻¹ - 1 = (1 - s) / s by field_simp [hs0.ne']]
    field_simp [hs0.ne', (sub_pos.mpr hs1).ne']
  have hf_right_int : IntegrableOn f (Ioi (1 + η)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hderiv inv_injective.injOn]
    exact h_S_int.congr_fun (fun s hs ↦ (htrans s hs).symm) measurableSet_Ioo
  have hf_right_eq : ∫ t in Ioi (1 + η), f t = ∫ s in S, h s := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      inv_injective.injOn]; exact setIntegral_congr_fun measurableSet_Ioo htrans
  have hsplit : {t : ℝ | η < |1 - t|} ∩ Ioi 0 = Ioo 0 (1 - η) ∪ Ioi (1 + η) := by
    ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_union, mem_Ioo, lt_abs]
    exact ⟨fun ⟨h, h0⟩ ↦ h.elim (fun _ ↦ Or.inl ⟨h0, by linarith⟩) (fun _ ↦ Or.inr (by linarith)),
      fun h ↦ h.elim (fun ⟨h0, _⟩ ↦ ⟨Or.inl (by linarith), h0⟩)
        (fun h1 ↦ ⟨Or.inr (by linarith), by linarith⟩)⟩
  have hdisj : Disjoint (Ioo 0 (1 - η)) (Ioi (1 + η)) :=
    disjoint_left.2 fun _ h1 h2 ↦ by simp only [mem_Ioo, mem_Ioi] at h1 h2; linarith
  refine ⟨by rw [hsplit]; exact hf_left_int.union hf_right_int, ?_⟩
  rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Ioi, hsplit,
    setIntegral_union hdisj measurableSet_Ioi hf_left_int hf_right_int, hf_right_eq, hS_split,
    setIntegral_union hS_disj measurableSet_Ico
      (h_S_int.mono_set (by rw [hS_split]; exact subset_union_left))
      (h_S_int.mono_set (by rw [hS_split]; exact subset_union_right))]
  have hcomb : (∫ t in Ioo 0 (1 - η), f t) + (∫ s in Ioo 0 (1 - η), h s) =
      ∫ s in Ioo 0 (1 - η), (s ^ (-ν) - s ^ (ν - 1)) / (1 - s) := by
    rw [← integral_add hf_left_int (h_S_int.mono_set (by rw [hS_split]; exact subset_union_left))]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [f, h]
      field_simp [(by linarith [hs.2] : 1 - s ≠ 0), (by linarith [hs.2] : s - 1 ≠ 0)]; ring
  linarith

/-- For `0 < ν < 1`, the positive half-line power kernel `(Ioi 0).indicator (fun t ↦ t ^ (ν - 1)
/ (t - 1))` has symmetric Cauchy principal value `-Real.pi * Real.cot (Real.pi * ν)` at `1`. -/
theorem hasCauchyPV_rpow_div_sub_one_Ioi {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    HasCauchyPV ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ (ν - 1) / (t - 1)) 1
      (-Real.pi * Real.cot (Real.pi * ν)) := by
  rw [hasCauchyPV_def]
  set g : ℝ → ℝ := fun s ↦ (s ^ (-ν) - s ^ (ν - 1)) / (1 - s)
  have hg_int : IntegrableOn g (Ioo 0 1) :=
    Real.integrableOn_rpow_sub_rpow_div_one_sub_Ioo (by linarith) (by linarith)
  have hg_val : ∫ s in Ioo (0 : ℝ) 1, g s = -Real.pi * Real.cot (Real.pi * ν) := by
    have hcot := Real.integral_rpow_sub_neg_sub_one_div_one_sub_Ioo
      (c := ν - 1) (by linarith) (by linarith)
    rw [show -(ν - 1) - 1 = -ν by ring, mul_sub_one, Real.cot_eq_cos_div_sin,
      Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq, ← Real.cot_eq_cos_div_sin] at hcot
    rw [show ∫ s in Ioo (0 : ℝ) 1, g s =
        -(∫ s in Ioo (0 : ℝ) 1, (s ^ (ν - 1) - s ^ (-ν)) / (1 - s)) by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp [g]; ring, hcot]; ring
  have hmain_lim : Tendsto (fun η : ℝ ↦ ∫ s in Ioo 0 (1 - η), g s)
      (𝓝[>] 0) (𝓝 (-Real.pi * Real.cot (Real.pi * ν))) := by
    rw [← hg_val]
    have hrew : (fun η : ℝ ↦ ∫ s in Ioo 0 (1 - η), g s) =ᶠ[𝓝[>] 0]
        fun η ↦ ∫ s in Ioo (0 : ℝ) 1, (Ioo 0 (1 - η)).indicator g s := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo le_rfl (by linarith [hη.1]))]
    refine (tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η _
          exact hg_int.1.indicator measurableSet_Ioo)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η _
          exact ae_of_all _ fun s ↦ by by_cases hs : s ∈ Ioo 0 (1 - η) <;> simp [hs])
      hg_int.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with η hη
        rw [indicator_of_mem (show s ∈ Ioo 0 (1 - η) from ⟨hs.1, by linarith [hη.2]⟩)])).congr'
      (hrew.mono fun _ h ↦ h.symm)
  have hrem_lim : Tendsto (fun η : ℝ ↦ ∫ s in Ico (1 - η) ((1 + η)⁻¹), s ^ (-ν) / (1 - s))
      (𝓝[>] 0) (𝓝 0) := by
    have hbd_lim : Tendsto (fun η : ℝ ↦ ((1 / 2 : ℝ) ^ (-ν) * 2) * η) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.const_mul ((1 / 2 : ℝ) ^ (-ν) * 2)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    have hne : 1 + η ≠ 0 := by linarith [hη.1]
    have h1 : 1 - (1 + η)⁻¹ = η / (1 + η) := by field_simp [hne]; ring
    have h2 : η / 2 ≤ η / (1 + η) :=
      div_le_div_of_nonneg_left hη.1.le (by linarith [hη.1]) (by linarith [hη.2])
    have hconst : ∀ s ∈ Ico (1 - η) ((1 + η)⁻¹),
        ‖s ^ (-ν) / (1 - s)‖ ≤ (1 / 2 : ℝ) ^ (-ν) * 2 / η := fun s hs ↦ by
      have hs0 : 0 < s := by linarith [hs.1, hη.2]
      have hs1 : 0 < 1 - s := by
        have : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [hη.1]); linarith [hs.2]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hs1, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      calc s ^ (-ν) / (1 - s)
          ≤ (1 / 2 : ℝ) ^ (-ν) / (η / 2) := div_le_div₀ (by positivity)
            (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs.1, hη.2]) (by linarith))
            (half_pos hη.1) (by linarith [hs.2])
        _ = (1 / 2 : ℝ) ^ (-ν) * 2 / η := by ring
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ico (1 - η) ((1 + η)⁻¹)) measure_Ico_lt_top hconst
    rw [Real.volume_real_Ico_of_le
      (by rw [← one_div, le_div_iff₀ (by linarith [hη.1])]; nlinarith [sq_nonneg η])] at hnorm
    calc ‖∫ s in Ico (1 - η) ((1 + η)⁻¹), s ^ (-ν) / (1 - s)‖
        ≤ (1 / 2 : ℝ) ^ (-ν) * 2 / η * ((1 + η)⁻¹ - (1 - η)) := hnorm
      _ ≤ (1 / 2 : ℝ) ^ (-ν) * 2 / η * η ^ 2 := by
          gcongr
          · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num)) hη.1.le
          · rw [show (1 + η)⁻¹ - (1 - η) = η ^ 2 / (1 + η) by field_simp [hne]; ring]
            exact div_le_self (sq_nonneg η) (by linarith [hη.1])
      _ = ((1 / 2 : ℝ) ^ (-ν) * 2) * η := by field_simp [hη.1.ne']
  have hsum := hmain_lim.add hrem_lim
  rw [add_zero] at hsum; refine hsum.congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    exact (halfLine_rpow_excised_integrable_and_eq hν₀ hν₁ hη.1 hη.2).2.symm)

/-- `cauchyPV` corollary of `MeasureTheory.hasCauchyPV_rpow_div_sub_one_Ioi`. -/
theorem cauchyPV_rpow_div_sub_one_Ioi {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    cauchyPV ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ (ν - 1) / (t - 1)) 1 =
      -Real.pi * Real.cot (Real.pi * ν) :=
  (hasCauchyPV_rpow_div_sub_one_Ioi hν₀ hν₁).cauchyPV_eq

/-! ### Part 2: Real-Line Hilbert Transforms of `|y| ^ (ν - 1)` and `|y| ^ (ν - 1) * sgn(y)` -/

private lemma hasCauchyPV_unit_power_kernel {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (ε : ℝ) :
    HasCauchyPV
      (fun t : ℝ ↦ if t < 0 then ε * ((-t) ^ (ν - 1) / (t - 1)) else
        if 0 < t then t ^ (ν - 1) / (t - 1) else 0) 1
      (-Real.pi * Real.cot (Real.pi * ν) - ε * (Real.pi / Real.sin (Real.pi * ν))) := by
  set f_pos : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t ↦ t ^ (ν - 1) / (t - 1)
  set f_neg : ℝ → ℝ := (Iio (0 : ℝ)).indicator fun t ↦ ε * ((-t) ^ (ν - 1) / (t - 1))
  have hpos_int : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn f_pos {t : ℝ | δ < |1 - t|} := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hint := (halfLine_rpow_excised_integrable_and_eq hν₀ hν₁ hδ.1 hδ.2).1
    rw [← integrable_indicator_iff (measurableSet_gt_abs_sub 1 δ)]
    rw [← integrable_indicator_iff ((measurableSet_gt_abs_sub 1 δ).inter measurableSet_Ioi)]
      at hint
    exact hint.congr (Eventually.of_forall fun t ↦ by
      by_cases ht1 : δ < |1 - t| <;> by_cases ht0 : 0 < t <;> simp [f_pos, ht1, ht0])
  have hneg_eq : f_neg = fun t : ℝ ↦
      (-ε) * ((Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ s ^ (ν - 1) / (1 + s)) (-t)) := by
    funext t; by_cases ht : t < 0
    · simp only [f_neg, indicator_of_mem (show t ∈ Iio (0 : ℝ) from ht),
        indicator_of_mem (show -t ∈ Ioi (0 : ℝ) from neg_pos.mpr ht),
        show (-t) ^ (ν - 1) / (t - 1) = -((-t) ^ (ν - 1) / (1 + -t)) by
          rw [← div_neg]; congr 2; ring]; ring
    · simp only [f_neg, indicator_of_notMem (show t ∉ Iio (0 : ℝ) from ht),
        indicator_of_notMem (show -t ∉ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith),
        mul_zero]
  have hf_neg_int : Integrable f_neg volume := hneg_eq ▸
    ((integrable_indicator_iff measurableSet_Ioi).2
      (Real.integrableOn_rpow_div_one_add_Ioi hν₀ hν₁)).comp_neg.const_mul (-ε)
  have hf_neg_val : ∫ t : ℝ, f_neg t = -(ε * (Real.pi / Real.sin (Real.pi * ν))) := by
    rw [hneg_eq, integral_const_mul, integral_neg_eq_self, integral_indicator measurableSet_Ioi,
      Real.integral_rpow_div_one_add_Ioi hν₀ hν₁]; ring
  have hsum := (hasCauchyPV_rpow_div_sub_one_Ioi hν₀ hν₁).add
    (hf_neg_val ▸ HasCauchyPV.of_integrable hf_neg_int 1) hpos_int
    (Eventually.of_forall fun _ ↦ hf_neg_int.integrableOn)
  refine hsum.congr_of_eventuallyEq fun t _ ↦ ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [f_neg, ht, ht.not_gt]
  · simp [f_neg]
  · simp [f_neg, ht, ht.not_gt]

private lemma hasCauchyPV_abs_rpow_kernel_pos {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hu : 0 < u) {ε : ℝ} {w : ℝ → ℝ}
    (hw : ∀ y : ℝ, y ≠ 0 → w (u * y) = if y < 0 then ε else 1) {L : ℝ}
    (hL : -Real.pi * Real.cot (Real.pi * ν) - ε * (Real.pi / Real.sin (Real.pi * ν)) = L) :
    HasCauchyPV (fun y ↦ |y| ^ (ν - 1) * w y / (y - u)) u (L * |u| ^ (ν - 1)) := by
  have hscale := ((hL ▸ hasCauchyPV_unit_power_kernel hν₀ hν₁ ε).smul (u ^ (ν - 1))).comp
    (tendsto_div_const_nhdsGT hu)
  rw [hasCauchyPV_def, show L * |u| ^ (ν - 1) = u ^ (ν - 1) • L by
    rw [smul_eq_mul, abs_of_pos hu, mul_comm]]
  refine hscale.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η _
  rw [Function.comp_apply, cauchyPVTrunc_comp_mul_pos _ hu η, cauchyPVTrunc_smul]
  have heq : (fun t ↦ |u * t| ^ (ν - 1) * w (u * t) / (u * t - u)) =
      fun t ↦ (u ^ (ν - 1) * u⁻¹) •
        (if t < 0 then ε * ((-t) ^ (ν - 1) / (t - 1)) else
          if 0 < t then t ^ (ν - 1) / (t - 1) else 0) := by
    funext t; rw [smul_eq_mul]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hw t ht.ne, abs_mul, abs_of_pos hu, abs_of_neg ht]
      simp only [ht, ↓reduceIte, Real.mul_rpow hu.le (by linarith : 0 ≤ -t)]; field_simp [hu.ne']
    · simp [Real.zero_rpow (by linarith : ν - 1 ≠ 0)]
    · rw [hw t ht.ne', abs_of_pos (mul_pos hu ht)]
      simp only [not_lt_of_gt ht, ↓reduceIte, ht, Real.mul_rpow hu.le ht.le]; field_simp [hu.ne']
  rw [heq, cauchyPVTrunc_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc u (u ^ (ν - 1) * u⁻¹),
    show u * (u ^ (ν - 1) * u⁻¹) = u ^ (ν - 1) by field_simp [hu.ne']]

/-- For `0 < ν < 1` and every `u : ℝ`, the real-line Hilbert transform of `|y| ^ (ν - 1)` has
symmetric Cauchy principal value `-π * cot (π * ν / 2) * |u| ^ (ν - 1) * sign u` at `u`. -/
theorem hasCauchyPV_abs_rpow_div_sub {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (u : ℝ) :
    HasCauchyPV (fun y ↦ |y| ^ (ν - 1) / (y - u)) u
      (-Real.pi * Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u) := by
  have hpos_lemma : ∀ {v : ℝ}, 0 < v →
      HasCauchyPV (fun y ↦ |y| ^ (ν - 1) / (y - v)) v
        (-Real.pi * Real.cot (Real.pi * ν / 2) * |v| ^ (ν - 1) * Real.sign v) := fun {v} hv ↦ by
    simpa [Real.sign_of_pos hv] using hasCauchyPV_abs_rpow_kernel_pos hν₀ hν₁ hv (ε := 1)
      (w := fun _ ↦ 1) (fun y _ ↦ by split_ifs <;> rfl)
      (L := -Real.pi * Real.cot (Real.pi * ν / 2))
      (by rw [← (half_angle_cot_tan (mul_pos Real.pi_pos hν₀) (by nlinarith [Real.pi_pos])).1]
          ring)
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpos := (hpos_lemma (neg_pos.mpr hu)).neg
    rw [show -(-Real.pi * Real.cot (Real.pi * ν / 2) * |-u| ^ (ν - 1) * Real.sign (-u)) =
        -Real.pi * Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u by
      rw [abs_neg, Real.sign_neg]; ring, hasCauchyPV_def] at hpos
    rw [hasCauchyPV_def]; refine hpos.congr fun η ↦ ?_
    rw [cauchyPVTrunc_neg_arg (fun y ↦ |y| ^ (ν - 1) / (y - u)) u η]
    congr 1; funext s; rw [abs_neg, show -s - u = -(s - -u) by ring, div_neg]
  · rw [Real.sign_zero, mul_zero, hasCauchyPV_def]
    refine tendsto_const_nhds.congr fun η ↦ ?_
    rw [cauchyPVTrunc_def, ← integral_indicator (measurableSet_gt_abs_sub 0 η)]
    have hself := integral_neg_eq_self (μ := volume)
      (({y : ℝ | η < |0 - y|}).indicator fun y ↦ |y| ^ (ν - 1) / (y - 0))
    simp_rw [show ∀ y : ℝ, ({y : ℝ | η < |0 - y|}).indicator
        (fun y ↦ |y| ^ (ν - 1) / (y - 0)) (-y) =
      -({y : ℝ | η < |0 - y|}).indicator (fun y ↦ |y| ^ (ν - 1) / (y - 0)) y from fun y ↦ by
        simp only [indicator_apply, mem_ofPred_eq, zero_sub, abs_neg, sub_zero, div_neg]
        split_ifs <;> simp, integral_neg] at hself; linarith
  · exact hpos_lemma hu

/-- `cauchyPV` corollary of `MeasureTheory.hasCauchyPV_abs_rpow_div_sub`. -/
theorem cauchyPV_abs_rpow_div_sub {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (u : ℝ) :
    cauchyPV (fun y ↦ |y| ^ (ν - 1) / (y - u)) u =
      -Real.pi * Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u :=
  (hasCauchyPV_abs_rpow_div_sub hν₀ hν₁ u).cauchyPV_eq

/-- Normalized `1 / π` form of `MeasureTheory.cauchyPV_abs_rpow_div_sub`. -/
theorem inv_pi_mul_cauchyPV_abs_rpow_div_sub {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (u : ℝ) :
    (1 / Real.pi) * cauchyPV (fun y ↦ |y| ^ (ν - 1) / (y - u)) u =
      -Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u := by
  rw [cauchyPV_abs_rpow_div_sub hν₀ hν₁ u]; field_simp [Real.pi_ne_zero]

/-- For `0 < ν < 1` and `u ≠ 0`, the real-line Hilbert transform of
`|y| ^ (ν - 1) * Real.sign y` has symmetric Cauchy principal value
`π * tan (π * ν / 2) * |u| ^ (ν - 1)` at `u`. -/
theorem hasCauchyPV_abs_rpow_sign_div_sub {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hu : u ≠ 0) :
    HasCauchyPV (fun y ↦ |y| ^ (ν - 1) * Real.sign y / (y - u)) u
      (Real.pi * Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1)) := by
  have hpos_lemma : ∀ {v : ℝ}, 0 < v →
      HasCauchyPV (fun y ↦ |y| ^ (ν - 1) * Real.sign y / (y - v)) v
        (Real.pi * Real.tan (Real.pi * ν / 2) * |v| ^ (ν - 1)) := fun {v} hv ↦ by
    refine hasCauchyPV_abs_rpow_kernel_pos hν₀ hν₁ hv (ε := -1) (w := Real.sign) (fun y hy ↦ ?_)
      (L := Real.pi * Real.tan (Real.pi * ν / 2))
      (by rw [← (half_angle_cot_tan (mul_pos Real.pi_pos hν₀) (by nlinarith [Real.pi_pos])).2]
          ring)
    rw [realSign_mul_of_pos hv y]
    rcases lt_or_gt_of_ne hy with h | h <;> [simp [h, Real.sign_of_neg h];
      simp [not_lt_of_gt h, Real.sign_of_pos h]]
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hpos := hpos_lemma (neg_pos.mpr hlt)
    rw [abs_neg, hasCauchyPV_def] at hpos; rw [hasCauchyPV_def]
    refine hpos.congr fun η ↦ ?_
    rw [cauchyPVTrunc_neg_arg (fun y ↦ |y| ^ (ν - 1) * Real.sign y / (y - u)) u η]
    congr 1; funext s; rw [abs_neg, Real.sign_neg, show -s - u = -(s - -u) by ring, div_neg]; ring
  · exact hpos_lemma hgt

/-- `cauchyPV` corollary of `MeasureTheory.hasCauchyPV_abs_rpow_sign_div_sub`. -/
theorem cauchyPV_abs_rpow_sign_div_sub {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hu : u ≠ 0) :
    cauchyPV (fun y ↦ |y| ^ (ν - 1) * Real.sign y / (y - u)) u =
      Real.pi * Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1) :=
  (hasCauchyPV_abs_rpow_sign_div_sub hν₀ hν₁ hu).cauchyPV_eq

/-- Normalized `1 / π` form of `MeasureTheory.cauchyPV_abs_rpow_sign_div_sub`. -/
theorem inv_pi_mul_cauchyPV_abs_rpow_sign_div_sub {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hu : u ≠ 0) :
    (1 / Real.pi) * cauchyPV (fun y ↦ |y| ^ (ν - 1) * Real.sign y / (y - u)) u =
      Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1) := by
  rw [cauchyPV_abs_rpow_sign_div_sub hν₀ hν₁ hu]; field_simp [Real.pi_ne_zero]

/-! ### Part 3: Smoothness, Parity, and Split Formulas for the Outer Tail Integrals -/

/-- Outer tail integral for the even kernel `|y| ^ (ν - 1)` over `{y : ℝ | π < |y|}`:
$\int_{|y| > \pi} \frac{|y|^{\nu - 1}}{y - u}\,dy$. -/
@[expose] noncomputable def powerTailIntegralEven (ν u : ℝ) : ℝ :=
  ∫ y in {y : ℝ | Real.pi < |y|}, |y| ^ (ν - 1) / (y - u)

/-- Definitional expansion of `PaperLib.MeasureTheory.powerTailIntegralEven`. -/
theorem powerTailIntegralEven_def (ν u : ℝ) :
    powerTailIntegralEven ν u = ∫ y in {y : ℝ | Real.pi < |y|}, |y| ^ (ν - 1) / (y - u) :=
  rfl

/-- Outer tail integral for the odd kernel `|y| ^ (ν - 1) * Real.sign y` over `{y : ℝ | π < |y|}`:
$\int_{|y| > \pi} \frac{|y|^{\nu - 1}\mathrm{sgn}(y)}{y - u}\,dy$. -/
@[expose] noncomputable def powerTailIntegralOdd (ν u : ℝ) : ℝ :=
  ∫ y in {y : ℝ | Real.pi < |y|}, |y| ^ (ν - 1) * Real.sign y / (y - u)

/-- Definitional expansion of `PaperLib.MeasureTheory.powerTailIntegralOdd`. -/
theorem powerTailIntegralOdd_def (ν u : ℝ) :
    powerTailIntegralOdd ν u =
      ∫ y in {y : ℝ | Real.pi < |y|}, |y| ^ (ν - 1) * Real.sign y / (y - u) :=
  rfl

/-- Oddness of `MeasureTheory.powerTailIntegralEven` in `u`. -/
@[simp, grind =]
theorem powerTailIntegralEven_neg (ν u : ℝ) :
    powerTailIntegralEven ν (-u) = -powerTailIntegralEven ν u := by
  rw [powerTailIntegralEven_def, powerTailIntegralEven_def,
    ← integral_indicator measurableSet_tail_abs_gt_pi,
    ← integral_indicator measurableSet_tail_abs_gt_pi, ← integral_neg]
  conv_rhs => rw [← integral_neg_eq_self (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [indicator_apply, mem_ofPred_eq, abs_neg]
  split_ifs <;> [rw [show -y - u = -(y - -u) by ring, div_neg, neg_neg]; rw [neg_zero]]

/-- Evenness of `MeasureTheory.powerTailIntegralOdd` in `u`. -/
@[simp, grind =]
theorem powerTailIntegralOdd_neg (ν u : ℝ) :
    powerTailIntegralOdd ν (-u) = powerTailIntegralOdd ν u := by
  rw [powerTailIntegralOdd_def, powerTailIntegralOdd_def,
    ← integral_indicator measurableSet_tail_abs_gt_pi,
    ← integral_indicator measurableSet_tail_abs_gt_pi,
    ← integral_neg_eq_self
      (({y : ℝ | Real.pi < |y|}).indicator fun y ↦ |y| ^ (ν - 1) * Real.sign y / (y - u))]
  congr 1; funext y
  simp only [indicator_apply, mem_ofPred_eq, abs_neg, Real.sign_neg]
  split_ifs <;> [rw [show -y - u = -(y - -u) by ring, mul_neg, neg_div_neg_eq]; rfl]

private lemma integrableOn_abs_rpow_tail {s : ℝ} (hs : s < -1) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ s) {y : ℝ | Real.pi < |y|} := by
  have hpos : Integrable ((Ioi Real.pi).indicator fun y : ℝ ↦ y ^ s) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_Ioi_rpow_of_lt hs Real.pi_pos)
  refine (hpos.add hpos.comp_neg).integrableOn.congr_fun (fun y (hy : Real.pi < |y|) ↦ ?_)
    measurableSet_tail_abs_gt_pi
  rcases lt_abs.mp hy with h | h
  · rw [Pi.add_apply, indicator_of_mem h,
      indicator_of_notMem (by simp only [mem_Ioi]; linarith [Real.pi_pos]),
      add_zero, abs_of_pos (Real.pi_pos.trans h)]
  · rw [Pi.add_apply, indicator_of_notMem (by simp only [mem_Ioi]; linarith [Real.pi_pos]),
      indicator_of_mem h, zero_add, abs_of_neg (by linarith [Real.pi_pos])]

private lemma integrableOn_tail_weighted {ν : ℝ} (hν₁ : ν < 1) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_bd : ∀ y ∈ {y : ℝ | Real.pi < |y|}, |w y| ≤ |y| ^ (ν - 1))
    {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    IntegrableOn (fun y : ℝ ↦ w y / (y - u)) {y : ℝ | Real.pi < |y|} := by
  have hgap : 0 < Real.pi - |u| := sub_pos.mpr (abs_lt.mpr hu)
  refine ((integrableOn_abs_rpow_tail (s := ν - 2) (by linarith)).const_mul
    (Real.pi / (Real.pi - |u|))).mono'
    (hw_meas.div (measurable_id.sub measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_tail_abs_gt_pi] with y hy
  have hy_pos : 0 < |y| := Real.pi_pos.trans hy
  have hlow : ((Real.pi - |u|) / Real.pi) * |y| ≤ |y - u| :=
    (by rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]; nlinarith [hy.le, abs_nonneg u] :
      (Real.pi - |u|) / Real.pi * |y| ≤ |y| - |u|).trans (abs_sub_abs_le_abs_sub y u)
  rw [Real.norm_eq_abs, abs_div]
  calc |w y| / |y - u|
      ≤ |y| ^ (ν - 1) / (((Real.pi - |u|) / Real.pi) * |y|) :=
        div_le_div₀ (Real.rpow_nonneg (abs_nonneg y) _) (hw_bd y hy) (by positivity) hlow
    _ = (Real.pi / (Real.pi - |u|)) * |y| ^ (ν - 2) := by
        rw [show ν - 1 = (ν - 2) + 1 by ring, Real.rpow_add hy_pos, Real.rpow_one]
        field_simp [Real.pi_ne_zero, hgap.ne', hy_pos.ne']

/-- Integrability of `y ↦ |y| ^ (ν - 1) / (y - u)` on `{y : ℝ | Real.pi < |y|}` for `ν < 1` and
`u ∈ (-π, π)`. -/
theorem integrableOn_abs_rpow_div_sub_tail {ν u : ℝ} (hν₁ : ν < 1)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ (ν - 1) / (y - u)) {y : ℝ | Real.pi < |y|} :=
  integrableOn_tail_weighted hν₁ (w := fun y ↦ |y| ^ (ν - 1)) (measurable_abs_rpow _)
    (fun y _ ↦ (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)).le) hu

private lemma abs_rpow_mul_sign_le (p y : ℝ) : |(|y| ^ p * Real.sign y)| ≤ |y| ^ p := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg y) _) (abs_realSign_le_one y)

/-- Integrability of `y ↦ |y| ^ (ν - 1) * Real.sign y / (y - u)` on `{y : ℝ | Real.pi < |y|}` for
`ν < 1` and `u ∈ (-π, π)`. -/
theorem integrableOn_abs_rpow_sign_div_sub_tail {ν u : ℝ} (hν₁ : ν < 1)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ (ν - 1) * Real.sign y / (y - u)) {y : ℝ | Real.pi < |y|} :=
  integrableOn_tail_weighted hν₁ (w := fun y ↦ |y| ^ (ν - 1) * Real.sign y)
    ((measurable_abs_rpow _).mul measurable_realSign) (fun y _ ↦ abs_rpow_mul_sign_le _ y) hu

private lemma contDiffOn_tailIntegral {ν : ℝ} (hν₁ : ν < 1) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_bd : ∀ y ∈ {y : ℝ | Real.pi < |y|}, |w y| ≤ |y| ^ (ν - 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ∫ y in {y : ℝ | Real.pi < |y|}, w y / (y - u))
      (Ioo (-Real.pi) Real.pi) := by
  set T : Set ℝ := {y : ℝ | Real.pi < |y|}
  set U : Set ℝ := Ioo (-Real.pi) Real.pi
  let G : ℕ → ℝ → ℝ → ℝ := fun k u y ↦ (k.factorial : ℝ) * w y / (y - u) ^ (k + 1)
  let I : ℕ → ℝ → ℝ := fun k u ↦ ∫ y in T, G k u y
  have hbase : IntegrableOn (fun y : ℝ ↦ |y| ^ (ν - 2)) T :=
    integrableOn_abs_rpow_tail (by linarith)
  have hG_meas : ∀ k : ℕ, ∀ x : ℝ, AEStronglyMeasurable (G k x) (volume.restrict T) :=
    fun k x ↦ (Measurable.div (measurable_const.mul hw_meas)
      ((measurable_id.sub measurable_const).pow_const _)).aestronglyMeasurable
  have hG_deriv : ∀ k : ℕ, ∀ u ∈ U, HasDerivAt (I k) (I (k + 1) u) u := by
    intro k u hu
    set r : ℝ := (Real.pi - |u|) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr (abs_lt.mpr hu))
    have hr_bd : ∀ x ∈ Metric.ball u r, ∀ y ∈ T, r ≤ |y - x| ∧ (r / Real.pi) * |y| ≤ |y - x| := by
      intro x hx y hy; simp only [T, mem_ofPred_eq] at hy
      have hxu : |x - u| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
      have h1 : (r / Real.pi) * |y| ≤ |y| - (|u| + r) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
        dsimp [r] at *; nlinarith [hy.le, abs_nonneg u, hr.le]
      have h2 := h1.trans ((sub_le_sub_left (by linarith [abs_sub_abs_le_abs_sub x u]) |y|).trans
        (abs_sub_abs_le_abs_sub y x))
      exact ⟨(by rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith [hy.le, hr.le] :
        r ≤ (r / Real.pi) * |y|).trans h2, h2⟩
    have hbd_fn : ∀ (m : ℕ), ∀ x ∈ Metric.ball u r, ∀ y ∈ T,
        ‖G m x y‖ ≤ ((m.factorial : ℝ) * (Real.pi / r) * (r ^ m)⁻¹) * |y| ^ (ν - 2) := by
      intro m x hx y hy; obtain ⟨h_r, h_y⟩ := hr_bd x hx y hy
      have hy_pos : 0 < |y| := Real.pi_pos.trans hy
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), pow_succ']
      calc (m.factorial : ℝ) * |w y| / (|y - x| * |y - x| ^ m)
          ≤ (m.factorial : ℝ) * |y| ^ (ν - 1) / (((r / Real.pi) * |y|) * r ^ m) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hw_bd y hy) (Nat.cast_nonneg _)) (by positivity)
              (mul_le_mul h_y (pow_le_pow_left₀ hr.le h_r m) (pow_nonneg hr.le m)
                (hr.trans_le h_r).le)
        _ = ((m.factorial : ℝ) * (Real.pi / r) * (r ^ m)⁻¹) * |y| ^ (ν - 2) := by
            rw [show ν - 1 = (ν - 2) + 1 by ring, Real.rpow_add hy_pos, Real.rpow_one]
            field_simp [Real.pi_ne_zero, hr.ne', hy_pos.ne']
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict T)
      (F := G k) (F' := G (k + 1))
      (bound := fun y ↦ (((k + 1).factorial : ℝ) * (Real.pi / r) * (r ^ (k + 1))⁻¹) * |y| ^ (ν - 2))
      (Metric.ball_mem_nhds u hr) (Eventually.of_forall fun x ↦ hG_meas k x)
      ((hbase.const_mul _).mono' (hG_meas k u)
        (by filter_upwards [ae_restrict_mem measurableSet_tail_abs_gt_pi] with y hy
            simpa [Real.norm_eq_abs] using hbd_fn k u (Metric.mem_ball_self hr) y hy))
      (hG_meas (k + 1) u)
      (by filter_upwards [ae_restrict_mem measurableSet_tail_abs_gt_pi] with y hy x hx
          exact hbd_fn (k + 1) x hx y hy)
      (hbase.const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_tail_abs_gt_pi] with y hy x hx
        have hyx_ne : y - x ≠ 0 := fun h0 ↦ by
          obtain ⟨h_r, _⟩ := hr_bd x hx y hy; rw [h0, abs_zero] at h_r; linarith
        have hlin : HasDerivAt (fun t : ℝ ↦ (y - t) ^ (k + 1))
            ((k + 1 : ℕ) * (y - x) ^ k * (-1)) x := by
          simpa using HasDerivAt.fun_pow ((hasDerivAt_id x).const_sub y) (k + 1)
        convert (hlin.inv (pow_ne_zero (k + 1) hyx_ne)).const_mul ((k.factorial : ℝ) * w y) using 1
        · ext t; rfl
        · dsimp only [G]; rw [Nat.factorial_succ]; push_cast; field_simp [hyx_ne]; ring)).2
  have hiter_eq : ∀ m : ℕ, Set.EqOn (iteratedDerivWithin m (I 0) U) (I m) U := by
    intro m; induction m with
    | zero => intro u _; simp [iteratedDerivWithin_zero]
    | succ m ih => intro u hu; rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hu),
        derivWithin_of_isOpen isOpen_Ioo hu]; exact (hG_deriv m u hu).deriv
  refine (contDiffOn_of_differentiableOn_deriv fun m _ ↦ DifferentiableOn.congr
    (fun u hu ↦ (hG_deriv m u hu).differentiableAt.differentiableWithinAt)
    fun _ hu ↦ hiter_eq m hu).congr fun u _ ↦
    setIntegral_congr_fun measurableSet_tail_abs_gt_pi fun y _ ↦ ?_
  simp [G]

/-- `MeasureTheory.powerTailIntegralEven ν` is `C^∞` on `Ioo (-Real.pi) Real.pi` for
`ν < 1`. -/
theorem contDiffOn_powerTailIntegralEven {ν : ℝ} (hν₁ : ν < 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (powerTailIntegralEven ν) (Ioo (-Real.pi) Real.pi) :=
  (contDiffOn_tailIntegral hν₁ (w := fun y ↦ |y| ^ (ν - 1)) (measurable_abs_rpow _)
    fun y _ ↦ (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)).le).congr
    fun u _ ↦ powerTailIntegralEven_def ν u

/-- `MeasureTheory.powerTailIntegralOdd ν` is `C^∞` on `Ioo (-Real.pi) Real.pi` for
`ν < 1`. -/
theorem contDiffOn_powerTailIntegralOdd {ν : ℝ} (hν₁ : ν < 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (powerTailIntegralOdd ν) (Ioo (-Real.pi) Real.pi) :=
  (contDiffOn_tailIntegral hν₁ (w := fun y ↦ |y| ^ (ν - 1) * Real.sign y)
    ((measurable_abs_rpow _).mul measurable_realSign)
    fun y _ ↦ abs_rpow_mul_sign_le _ y).congr fun u _ ↦ powerTailIntegralOdd_def ν u

private lemma hasCauchyPV_Ioo_of_tail {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_bd : ∀ y : ℝ, |w y| ≤ |y| ^ (ν - 1)) {L : ℝ}
    (hpv : HasCauchyPV (fun y ↦ w y / (y - u)) u L) :
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ w y / (y - u)) u
      (L - ∫ y in {y : ℝ | Real.pi < |y|}, w y / (y - u)) := by
  set f : ℝ → ℝ := fun y ↦ w y / (y - u)
  set T : Set ℝ := {y : ℝ | Real.pi < |y|}
  have hf_tail : IntegrableOn f T := integrableOn_tail_weighted hν₁ hw_meas (fun y _ ↦ hw_bd y) hu
  have hT_int : Integrable (T.indicator f) volume :=
    (integrable_indicator_iff measurableSet_tail_abs_gt_pi).2 hf_tail
  have hT_pv : HasCauchyPV (T.indicator f) u (∫ y in T, f y) := by
    have h := HasCauchyPV.of_integrable hT_int u
    rwa [integral_indicator measurableSet_tail_abs_gt_pi] at h
  have hpow_Icc : IntegrableOn (fun y : ℝ ↦ |y| ^ (ν - 1)) (Icc (-Real.pi) Real.pi) := by
    have hpos : Integrable ((Ioo 0 Real.pi).indicator fun y : ℝ ↦ y ^ (ν - 1)) volume :=
      (integrable_indicator_iff measurableSet_Ioo).2
        ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := ν - 1) Real.pi_pos).2 (by linarith))
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine Integrable.congr
      ((hpos.add hpos.comp_neg).integrableOn (s := Ioo (-Real.pi) Real.pi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)))]
      with y hy hne
    rcases lt_or_gt_of_ne (show y ≠ 0 from hne) with hlt | hgt
    · rw [Pi.add_apply, indicator_of_notMem (fun h ↦ by linarith [h.1]),
        indicator_of_mem (show -y ∈ Ioo 0 Real.pi from ⟨by linarith, by linarith [hy.1]⟩),
        zero_add, abs_of_neg hlt]
    · rw [Pi.add_apply, indicator_of_mem (show y ∈ Ioo 0 Real.pi from ⟨hgt, hy.2⟩),
        indicator_of_notMem (fun h ↦ by linarith [h.1]), add_zero, abs_of_pos hgt]
  have hf_exc_int : ∀ᶠ η in 𝓝[>] 0, IntegrableOn f {y : ℝ | η < |u - y|} := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hf_near : IntegrableOn f ({y : ℝ | η < |u - y|} ∩ Icc (-Real.pi) Real.pi) := by
      refine ((hpow_Icc.mono_set inter_subset_right).const_mul η⁻¹).mono'
        (hw_meas.div (measurable_id.sub measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem
        ((measurableSet_gt_abs_sub u η).inter measurableSet_Icc)] with y hy
      have hlow : η < |y - u| := by simpa [abs_sub_comm] using hy.1
      rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm |w y|]
      exact mul_le_mul (inv_anti₀ hη hlow.le) (hw_bd y) (abs_nonneg _) (inv_pos.mpr hη).le
    exact (hf_near.union hf_tail).mono_set fun y hy ↦ by
      by_cases hy_pi : |y| ≤ Real.pi
      · exact Or.inl ⟨hy, abs_le.mp hy_pi⟩
      · exact Or.inr (not_le.mp hy_pi)
  refine (hpv.sub hT_pv hf_exc_int (Eventually.of_forall fun _ ↦ hT_int.integrableOn)).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2
    (((Set.finite_singleton Real.pi).insert (-Real.pi)).measure_zero volume)] with y hy
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
  by_cases hlt : |y| < Real.pi
  · simp [f, abs_lt.mp hlt, show y ∉ T from not_lt.mpr hlt.le]
  · have hgt : Real.pi < |y| := lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ by
      rcases (abs_eq Real.pi_pos.le).mp h.symm with rfl | rfl <;> tauto
    simp [f, show y ∉ Ioo (-Real.pi) Real.pi from fun h ↦ (abs_lt.mpr h).not_ge hgt.le,
      show y ∈ T from hgt]

/-- Split principal-value formula for `|y| ^ (ν - 1) / (y - u)` restricted to `Ioo (-Real.pi)
Real.pi`, for `0 < ν < 1` and `u ∈ (-π, π)`. -/
theorem hasCauchyPV_abs_rpow_div_sub_Ioo {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ |y| ^ (ν - 1) / (y - u)) u
      (-Real.pi * Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u -
        powerTailIntegralEven ν u) := by
  rw [powerTailIntegralEven_def]
  exact hasCauchyPV_Ioo_of_tail hν₀ hν₁ hu (w := fun y ↦ |y| ^ (ν - 1))
    (measurable_abs_rpow _) (fun y ↦ (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)).le)
    (hasCauchyPV_abs_rpow_div_sub hν₀ hν₁ u)

/-- Split principal-value formula for `|y| ^ (ν - 1) * Real.sign y / (y - u)` restricted to
`Ioo (-Real.pi) Real.pi`, for `0 < ν < 1` and nonzero `u ∈ (-π, π)`. -/
theorem hasCauchyPV_abs_rpow_sign_div_sub_Ioo {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    HasCauchyPV
      ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ |y| ^ (ν - 1) * Real.sign y / (y - u)) u
      (Real.pi * Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1) - powerTailIntegralOdd ν u) := by
  rw [powerTailIntegralOdd_def]
  exact hasCauchyPV_Ioo_of_tail hν₀ hν₁ hu (w := fun y ↦ |y| ^ (ν - 1) * Real.sign y)
    ((measurable_abs_rpow _).mul measurable_realSign) (fun y ↦ abs_rpow_mul_sign_le _ y)
    (hasCauchyPV_abs_rpow_sign_div_sub hν₀ hν₁ hu0)

/-! ### Part 4: Explicit Closed-Form PV Integrals on `(-π, π)` for Marginal Cases -/

private lemma integrableOn_one_div_sub_Ioo {a b u : ℝ} (hu : u ∉ Icc a b) :
    IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / (y - u)) (Ioo a b) :=
  (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun y (hy : y ∈ Icc a b) ↦
    sub_ne_zero.mpr fun (h0 : y = u) ↦ hu (h0 ▸ hy)).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

private lemma integral_sub_inv_Ioo {a b u : ℝ} (hab : a ≤ b) (hu : u ∉ Icc a b) :
    ∫ y in Ioo a b, (1 : ℝ) / (y - u) = Real.log (|(b - u) / (a - u)|) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hnot : (0 : ℝ) ∉ Set.uIcc (a - u) (b - u) := by
    rw [uIcc_of_le (by linarith)]; exact fun ⟨h1, h2⟩ ↦ hu ⟨by linarith, by linarith⟩
  simp_rw [show ∫ y in a..b, (1 : ℝ) / (y - u) = ∫ z in (a - u)..(b - u), z⁻¹ by
      simp_rw [one_div, intervalIntegral.integral_comp_sub_right (fun z : ℝ ↦ z⁻¹) u],
    _root_.integral_inv hnot, Real.log_abs]

private lemma integrableOn_indicator_Ioo_div_sub_excised (u : ℝ) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_bd : ∀ y : ℝ, |w y| ≤ 1) :
    ∀ᶠ η in 𝓝[>] 0, IntegrableOn
      (fun y : ℝ ↦ u • (Ioo (-Real.pi) Real.pi).indicator (fun y ↦ w y / (y - u)) y)
      {y : ℝ | η < |u - y|} := by
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hint_sub : IntegrableOn (fun y : ℝ ↦ u * (w y / (y - u)))
      ({y : ℝ | η < |u - y|} ∩ Ioo (-Real.pi) Real.pi) := by
    refine (integrableOn_const (C := |u| * η⁻¹) (lt_of_le_of_lt
      (measure_mono inter_subset_right) measure_Ioo_lt_top).ne).mono'
      (measurable_const.mul (hw_meas.div (measurable_id.sub measurable_const))).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem
      ((measurableSet_gt_abs_sub u η).inter measurableSet_Ioo)] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (one_mul η⁻¹ ▸ mul_le_mul (hw_bd y)
      (inv_anti₀ hη (by simpa [abs_sub_comm] using hy.1 : η < |y - u|).le)
      (inv_nonneg.mpr (abs_nonneg _)) zero_le_one) (abs_nonneg u)
  rw [← integrable_indicator_iff (measurableSet_gt_abs_sub u η)]
  rw [← integrable_indicator_iff ((measurableSet_gt_abs_sub u η).inter measurableSet_Ioo)]
    at hint_sub
  exact hint_sub.congr (Eventually.of_forall fun y ↦ by
    by_cases h1 : η < |u - y| <;> by_cases h2 : y ∈ Ioo (-Real.pi) Real.pi <;> simp [h1, h2])

private lemma neg_mem_Ioo_pi_iff (s : ℝ) :
    (-Real.pi < -s ∧ -s < Real.pi) ↔ (-Real.pi < s ∧ s < Real.pi) :=
  ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma hasCauchyPV_sign_div_sub_Ioo_pos {u : ℝ} (hu_pos : 0 < u) (hu_lt : u < Real.pi) :
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ Real.sign y / (y - u)) u
      (-2 * Real.log |u| + Real.log (Real.pi ^ 2 - u ^ 2)) := by
  rw [hasCauchyPV_def]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hu_pos (sub_pos.mpr hu_lt))] with η hη
  have hη0 : 0 < η := hη.1
  have hη_u : η < u := hη.2.trans_le (min_le_left _ _)
  have hη_pi : η < Real.pi - u := hη.2.trans_le (min_le_right _ _)
  set S : Set ℝ := {y : ℝ | η < |u - y|} ∩ Ioo (-Real.pi) Real.pi
  set S1 : Set ℝ := Ioo (-Real.pi) 0
  set S2 : Set ℝ := Ioo 0 (u - η)
  set S3 : Set ℝ := Ioo (u + η) Real.pi
  have hae : S =ᵐ[volume] (S1 ∪ S2 ∪ S3 : Set ℝ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y ⟨hyS, hnot⟩ ↦ ?_) (measure_singleton (0 : ℝ)),
      by rw [sdiff_eq_empty.mpr ?_, measure_empty]
         rintro y ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
         · exact ⟨by dsimp [mem_ofPred_eq]; rw [abs_of_pos (by linarith)]; linarith,
             h1, h2.trans (hu_pos.trans hu_lt)⟩
         · exact ⟨by dsimp [mem_ofPred_eq]; rw [abs_of_pos (by linarith)]; linarith,
             (neg_lt_zero.mpr Real.pi_pos).trans h1, by linarith⟩
         · exact ⟨by dsimp [mem_ofPred_eq]; rw [abs_of_neg (by linarith)]; linarith,
             by linarith [Real.pi_pos], h2⟩⟩
    by_contra hy0
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ioo, lt_abs] at hyS
    simp only [S1, S2, S3, mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · exact (hnot.1.1 hyS.2.1).not_gt hlt
    · rcases hyS.1 with h | h <;>
        [exact (hnot.1.2 hgt).not_gt (by linarith); exact (hnot.2 (by linarith)).not_gt hyS.2.2]
  have hpos_piece : ∀ a b : ℝ, 0 ≤ a → a ≤ b → u ∉ Icc a b →
      IntegrableOn (fun y : ℝ ↦ Real.sign y / (y - u)) (Ioo a b) ∧
        ∫ y in Ioo a b, Real.sign y / (y - u) = Real.log (|(b - u) / (a - u)|) := by
    intro a b ha0 hab hn
    have hc : ∀ y ∈ Ioo a b, Real.sign y / (y - u) = (1 : ℝ) / (y - u) :=
      fun y hy ↦ by rw [Real.sign_of_pos (ha0.trans_lt hy.1)]
    exact ⟨(integrableOn_one_div_sub_Ioo hn).congr_fun
      (fun y hy ↦ (hc y hy).symm) measurableSet_Ioo,
      by rw [setIntegral_congr_fun measurableSet_Ioo hc, integral_sub_inv_Ioo hab hn]⟩
  have h1_int : IntegrableOn (fun y : ℝ ↦ Real.sign y / (y - u)) S1 :=
    (integrableOn_one_div_sub_Ioo (a := -Real.pi) (b := 0) (u := u)
      (fun h ↦ hu_pos.not_ge h.2)).neg.congr_fun
      (fun y hy ↦ by dsimp only [Pi.neg_apply]; rw [Real.sign_of_neg hy.2]; ring) measurableSet_Ioo
  obtain ⟨h2_int, h2_val⟩ := hpos_piece 0 (u - η) le_rfl (by linarith) (fun h ↦ by linarith [h.2])
  obtain ⟨h3_int, h3_val⟩ := hpos_piece (u + η) Real.pi (by linarith) (by linarith)
    (fun h ↦ by linarith [h.1])
  have h1_val : ∫ y in S1, Real.sign y / (y - u) = Real.log (Real.pi + u) - Real.log u := by
    rw [show ∫ y in S1, Real.sign y / (y - u) = - ∫ y in S1, (1 : ℝ) / (y - u) by
        rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo
          fun y hy ↦ by rw [Real.sign_of_neg hy.2]; ring,
      integral_sub_inv_Ioo (neg_nonpos.mpr Real.pi_pos.le) (fun h ↦ hu_pos.not_ge h.2),
      show (0 - u) / (-Real.pi - u) = u / (Real.pi + u) by
        rw [zero_sub, show -Real.pi - u = -(Real.pi + u) by ring, neg_div_neg_eq],
      abs_of_pos (div_pos hu_pos (by linarith [Real.pi_pos])),
      Real.log_div hu_pos.ne' (by linarith [Real.pi_pos])]; ring
  rw [show (u - η - u) / (0 - u) = η / u by
        rw [show u - η - u = -η by ring, zero_sub, neg_div_neg_eq],
      abs_of_pos (div_pos hη0 hu_pos), Real.log_div hη0.ne' hu_pos.ne'] at h2_val
  rw [show (Real.pi - u) / (u + η - u) = (Real.pi - u) / η by ring,
      abs_of_pos (div_pos (sub_pos.mpr hu_lt) hη0),
      Real.log_div (sub_pos.mpr hu_lt).ne' hη0.ne'] at h3_val
  have hdisj12 : Disjoint S1 S2 := disjoint_left.2 fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  have hdisj123 : Disjoint (S1 ∪ S2) S3 := disjoint_left.2 fun _ h12 h3 ↦
    h12.elim (fun h1 ↦ by linarith [h1.2, h3.1]) (fun h2 ↦ by linarith [h2.2, h3.1])
  rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Ioo, setIntegral_congr_set hae,
    setIntegral_union hdisj123 measurableSet_Ioo (h1_int.union h2_int) h3_int,
    setIntegral_union hdisj12 measurableSet_Ioo h1_int h2_int, h1_val, h2_val, h3_val,
    abs_of_pos hu_pos, show Real.pi ^ 2 - u ^ 2 = (Real.pi + u) * (Real.pi - u) by ring,
    Real.log_mul (by linarith [Real.pi_pos]) (sub_pos.mpr hu_lt).ne']; ring

/-- For nonzero `u ∈ (-π, π)`,
$\mathrm{p.v.} \int_{-\pi}^\pi \frac{\mathrm{sgn}(y)}{y - u}\,dy =
-2\log|u| + \log(\pi^2 - u^2)$. -/
theorem hasCauchyPV_sign_div_sub_Ioo {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ Real.sign y / (y - u)) u
      (-2 * Real.log |u| + Real.log (Real.pi ^ 2 - u ^ 2)) := by
  rcases lt_or_gt_of_ne hu0 with hlt | hgt
  · have hpos := hasCauchyPV_sign_div_sub_Ioo_pos (neg_pos.mpr hlt) (by linarith [hu.1])
    rw [abs_neg, neg_sq, hasCauchyPV_def] at hpos; rw [hasCauchyPV_def]
    refine hpos.congr fun η ↦ ?_
    rw [cauchyPVTrunc_neg_arg _ u η]; congr 1; funext s
    simp only [indicator_apply, mem_Ioo, neg_mem_Ioo_pi_iff, Real.sign_neg]
    split_ifs <;> [rw [show -s - u = -(s - -u) by ring, neg_div_neg_eq]; rfl]
  · exact hasCauchyPV_sign_div_sub_Ioo_pos hgt hu.2

/-- For nonzero `u ∈ (-π, π)`,
$\mathrm{p.v.} \int_{-\pi}^\pi \frac{|y|}{y - u}\,dy =
-2u\log|u| + u\log(\pi^2 - u^2)$. -/
theorem hasCauchyPV_abs_div_sub_Ioo {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ |y| / (y - u)) u
      (-2 * u * Real.log |u| + u * Real.log (Real.pi ^ 2 - u ^ 2)) := by
  have hsgn_int : Integrable ((Ioo (-Real.pi) Real.pi).indicator Real.sign) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).mono'
      measurable_realSign.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
          simpa [Real.norm_eq_abs] using abs_realSign_le_one y)
  have hsgn_zero : ∫ y : ℝ, (Ioo (-Real.pi) Real.pi).indicator Real.sign y = 0 := by
    have hself := integral_neg_eq_self (μ := volume) ((Ioo (-Real.pi) Real.pi).indicator Real.sign)
    simp_rw [show ∀ y : ℝ, (Ioo (-Real.pi) Real.pi).indicator Real.sign (-y) =
        -(Ioo (-Real.pi) Real.pi).indicator Real.sign y from fun y ↦ by
      simp only [indicator_apply, mem_Ioo, neg_mem_Ioo_pi_iff, Real.sign_neg]
      split_ifs <;> [rfl; exact neg_zero.symm], integral_neg] at hself; linarith
  have hpv1 : HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator Real.sign) u 0 :=
    hsgn_zero ▸ HasCauchyPV.of_integrable hsgn_int u
  have hadd := hpv1.add ((hasCauchyPV_sign_div_sub_Ioo hu hu0).smul u)
    (Eventually.of_forall fun _ ↦ hsgn_int.integrableOn)
    (integrableOn_indicator_Ioo_div_sub_excised u measurable_realSign abs_realSign_le_one)
  rw [zero_add, smul_eq_mul, show u * (-2 * Real.log |u| + Real.log (Real.pi ^ 2 - u ^ 2)) =
      -2 * u * Real.log |u| + u * Real.log (Real.pi ^ 2 - u ^ 2) by ring] at hadd
  refine hadd.congr_of_eventuallyEq fun y hy ↦ ?_
  by_cases hy_mem : y ∈ Ioo (-Real.pi) Real.pi
  · simp only [indicator_of_mem hy_mem, smul_eq_mul]
    rw [← realSign_mul_self y]; field_simp [sub_ne_zero.mpr hy]; ring
  · simp [indicator_of_notMem hy_mem]

/-- For `u ∈ (-π, π)`,
$\mathrm{p.v.} \int_{-\pi}^\pi \frac{y}{y - u}\,dy =
2\pi + u \log\!\left(\frac{\pi - u}{\pi + u}\right)$. -/
theorem hasCauchyPV_id_div_sub_Ioo {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ y / (y - u)) u
      (2 * Real.pi + u * Real.log ((Real.pi - u) / (Real.pi + u))) := by
  have hone_int : Integrable ((Ioo (-Real.pi) Real.pi).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const measure_Ioo_lt_top.ne)
  have hpv1 : HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun _ ↦ (1 : ℝ)) u (2 * Real.pi) := by
    have h := HasCauchyPV.of_integrable hone_int u
    rwa [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
      show (Real.pi - -Real.pi) = 2 * Real.pi by ring] at h
  have hinv_pv : HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ (1 : ℝ) / (y - u)) u
      (Real.log ((Real.pi - u) / (Real.pi + u))) := by
    rw [hasCauchyPV_def]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT
      (lt_min (sub_pos.mpr hu.2) (by linarith [hu.1] : (0 : ℝ) < Real.pi + u))] with η hη
    have hη0 : 0 < η := hη.1
    have hη1 : η < Real.pi - u := hη.2.trans_le (min_le_left _ _)
    have hη2 : η < Real.pi + u := hη.2.trans_le (min_le_right _ _)
    have hS_eq : {y : ℝ | η < |u - y|} ∩ Ioo (-Real.pi) Real.pi =
        Ioo (-Real.pi) (u - η) ∪ Ioo (u + η) Real.pi := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union, lt_abs]
      exact ⟨fun ⟨h, hlo, hhi⟩ ↦ h.elim (fun _ ↦ Or.inl ⟨hlo, by linarith⟩)
          (fun _ ↦ Or.inr ⟨by linarith, hhi⟩),
        fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨Or.inl (by linarith), h1, by linarith⟩)
          (fun ⟨_, h2⟩ ↦ ⟨Or.inr (by linarith), by linarith, h2⟩)⟩
    rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Ioo, hS_eq,
      setIntegral_union (disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo (integrableOn_one_div_sub_Ioo (fun h ↦ by linarith [h.2, hη0]))
        (integrableOn_one_div_sub_Ioo (fun h ↦ by linarith [h.1, hη0])),
      integral_sub_inv_Ioo (by linarith) (fun h ↦ by linarith [h.2, hη0]),
      integral_sub_inv_Ioo (by linarith) (fun h ↦ by linarith [h.1, hη0]),
      show (u - η - u) / (-Real.pi - u) = η / (Real.pi + u) by
        rw [show u - η - u = -η by ring, show -Real.pi - u = -(Real.pi + u) by ring,
          neg_div_neg_eq],
      abs_of_pos (div_pos hη0 (by linarith [hu.1])),
      show (Real.pi - u) / (u + η - u) = (Real.pi - u) / η by ring,
      abs_of_pos (div_pos (sub_pos.mpr hu.2) hη0),
      Real.log_div hη0.ne' (by linarith [hu.1]), Real.log_div (sub_pos.mpr hu.2).ne' hη0.ne',
      Real.log_div (sub_pos.mpr hu.2).ne' (by linarith [hu.1])]; ring
  have hadd := hpv1.add (hinv_pv.smul u) (Eventually.of_forall fun _ ↦ hone_int.integrableOn)
    (integrableOn_indicator_Ioo_div_sub_excised u (w := fun _ ↦ 1) measurable_const
      (fun _ ↦ by norm_num))
  rw [smul_eq_mul] at hadd
  refine hadd.congr_of_eventuallyEq fun y hy ↦ ?_
  by_cases hy_mem : y ∈ Ioo (-Real.pi) Real.pi
  · simp only [indicator_of_mem hy_mem, smul_eq_mul]; field_simp [sub_ne_zero.mpr hy]; ring
  · simp [indicator_of_notMem hy_mem]

/-! ### Part 5: Concrete Evaluation Witnesses -/

/-- Concrete evaluation witness for `PaperLib.MeasureTheory.cauchyPV_abs_rpow_div_sub` at
`ν = 1 / 2` and `u = 1`. -/
theorem cauchyPV_abs_rpow_div_sub_half_one :
    (1 / Real.pi) * cauchyPV (fun y ↦ |y| ^ ((1 / 2 : ℝ) - 1) / (y - 1)) 1 = -1 := by
  rw [inv_pi_mul_cauchyPV_abs_rpow_div_sub (by norm_num) (by norm_num) 1,
    show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.cot_eq_cos_div_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), abs_one, Real.one_rpow,
    Real.sign_one]; ring

/-- Concrete evaluation witness for `PaperLib.MeasureTheory.cauchyPV_abs_rpow_sign_div_sub` at
`ν = 1 / 2` and `u = 1`. -/
theorem cauchyPV_abs_rpow_sign_div_sub_half_one :
    (1 / Real.pi) * cauchyPV (fun y ↦ |y| ^ ((1 / 2 : ℝ) - 1) * Real.sign y / (y - 1)) 1 = 1 := by
  rw [inv_pi_mul_cauchyPV_abs_rpow_sign_div_sub (by norm_num) (by norm_num) one_ne_zero,
    show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, abs_one,
    Real.one_rpow, mul_one]

end PaperLib.MeasureTheory
