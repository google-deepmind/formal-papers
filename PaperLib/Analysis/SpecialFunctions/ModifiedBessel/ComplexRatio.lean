module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex Nonvanishing, Pick Ratio Positivity, and Hankel Connection for `Complex.besselK`

This module establishes complex-conjugation symmetry, radial energy identities on `[1, ∞)`, right
half-plane nonvanishing, open first-quadrant Pick positivity of `w * K_ν(w) / K_{ν + 1}(w)`, and
the first-quadrant Hankel connection linking `Complex.besselJ`, `Complex.besselI`,
`Complex.besselK`, and `Complex.hankelH2` for arbitrary real orders `ν : ℝ` (including integers).

## Main declarations

* `Complex.besselK_conj`: conjugation symmetry
  `besselK ν (starRingEnd ℂ z) = starRingEnd ℂ (besselK ν z)`.
* `Complex.besselK_ne_zero`: right-half-plane nonvanishing `besselK ν z ≠ 0` for `0 < z.re` and
  all `ν : ℝ`.
* `Complex.im_mul_besselK_div_besselK_add_one_pos`: Pick positivity
  `0 < (w * besselK ν w / besselK (ν + 1) w).im` for `0 < w.re` and `0 < w.im`.
* `Complex.besselJ_neg_I_mul`: first-quadrant rotation identity
  `J_ν(-i w) = exp (-i π ν / 2) * I_ν(w)` for all `ν : ℝ`, `0 < w.re`, `0 < w.im`.
* `Complex.besselK_eq_neg_pi_div_two_mul_I_mul_hankelH2`: first-quadrant Hankel connection
  `K_ν(w) = -(π i / 2) * exp (-i π ν / 2) * H_ν^{(2)}(-i w)` for all `ν : ℝ`, `0 < w.re`,
  `0 < w.im`.

## References

* Thorsten Prustel, Martin Meier-Schellersheim, *Note on an integral expression for the average
  lifetime of the bound state in 2D*, arXiv:1210.1265 (2012) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### Conjugation, radial energy identity, nonvanishing, and Pick sign -/

/-- Complex conjugation symmetry of `Complex.besselK`:
`besselK ν (conj z) = conj (besselK ν z)` for all `ν : ℝ` and `z : ℂ`. -/
theorem besselK_conj (ν : ℝ) (z : ℂ) :
    besselK ν (starRingEnd ℂ z) = starRingEnd ℂ (besselK ν z) := by
  rw [besselK_def, besselK_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [map_mul, conj_ofReal, ← exp_conj, map_mul, map_neg, conj_ofReal]

private lemma radial_besselK_exp_bound (α : ℝ) {w : ℂ} (hw : 0 < w.re) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖besselK α (w * (r : ℂ))‖ ≤ C * Real.exp (-w.re * r) := by
  set C : ℝ := Real.sqrt (2 * Real.pi / w.re) * Real.exp (α ^ 2 / (2 * w.re)) + 1
  refine ⟨C, by positivity, fun r hr ↦ ?_⟩
  have hxr : 0 < w.re * r := mul_pos hw (by linarith)
  have hre : (w * (r : ℂ)).re = w.re * r := by simp
  have hb : ‖besselK α (w * (r : ℂ))‖ ≤
      Real.sqrt (2 * Real.pi / (w.re * r)) *
        Real.exp (-(w.re * r) + α ^ 2 / (2 * (w.re * r))) := by
    refine (norm_besselK_le α (w * (r : ℂ))).trans ?_
    rw [hre]
    exact Real.besselK_le_sqrt_two_mul_pi_div_mul_exp α hxr
  have hs :
      Real.sqrt (2 * Real.pi / (w.re * r)) ≤ Real.sqrt (2 * Real.pi / w.re) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hw (by nlinarith))
  have hexp :
      Real.exp (-(w.re * r) + α ^ 2 / (2 * (w.re * r))) ≤
        Real.exp (α ^ 2 / (2 * w.re)) * Real.exp (-w.re * r) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : α ^ 2 / (2 * (w.re * r)) ≤ α ^ 2 / (2 * w.re) :=
      div_le_div_of_nonneg_left (sq_nonneg α) (by positivity) (by nlinarith)
    linarith
  have hle :
      Real.sqrt (2 * Real.pi / (w.re * r)) *
          Real.exp (-(w.re * r) + α ^ 2 / (2 * (w.re * r))) ≤
        Real.sqrt (2 * Real.pi / w.re) * Real.exp (α ^ 2 / (2 * w.re)) *
          Real.exp (-w.re * r) := by
    calc Real.sqrt (2 * Real.pi / (w.re * r)) *
            Real.exp (-(w.re * r) + α ^ 2 / (2 * (w.re * r)))
        ≤ Real.sqrt (2 * Real.pi / w.re) *
            (Real.exp (α ^ 2 / (2 * w.re)) * Real.exp (-w.re * r)) :=
          mul_le_mul hs hexp (Real.exp_pos _).le (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * Real.pi / w.re) * Real.exp (α ^ 2 / (2 * w.re)) *
            Real.exp (-w.re * r) := by ring
  refine hb.trans (hle.trans ?_)
  exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le

private lemma eqOn_rightHalfPlane_of_eqOn_Ioi {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {z : ℂ | 0 < z.re} := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have htend :
      Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
        have hre1 := congrArg Complex.re heq
        simp only [ofReal_re, one_re] at hre1
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt 0).isPreconnected (by simp)
    (htend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

private lemma besselK_radial_energy_identity (μ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    let u : ℝ → ℂ := fun r ↦ besselK μ (w * (r : ℂ))
    let E : ℝ → ℝ := fun r ↦ r * ‖deriv u r‖ ^ 2 + (μ ^ 2 / r) * ‖u r‖ ^ 2
    let F0 : ℝ → ℝ := fun r ↦ r * ‖u r‖ ^ 2
    IntegrableOn E (Ioi 1) ∧ IntegrableOn F0 (Ioi 1) ∧
      0 < ∫ r in Ioi (1 : ℝ), F0 r ∧
      -((1 : ℂ) * deriv u 1 * starRingEnd ℂ (u 1)) =
        ((∫ r in Ioi (1 : ℝ), E r : ℝ) : ℂ) +
          w ^ 2 * ((∫ r in Ioi (1 : ℝ), F0 r : ℝ) : ℂ) := by
  intro u E F0
  obtain ⟨C0, hC0, hbd0⟩ := radial_besselK_exp_bound μ hw
  obtain ⟨Cm, hCm, hbdm⟩ := radial_besselK_exp_bound (μ - 1) hw
  obtain ⟨Cp, hCp, hbdp⟩ := radial_besselK_exp_bound (μ + 1) hw
  set C1 : ℝ := ‖w‖ * ((Cm + Cp) / 2)
  have hbd_deriv : ∀ r : ℝ, 1 ≤ r → ‖deriv u r‖ ≤ C1 * Real.exp (-w.re * r) := by
    intro r hr
    have hwr : 0 < (w * (r : ℂ)).re := by simpa [mul_re] using mul_pos hw (by linarith)
    rw [(hasDerivAt_besselK_mul μ hw (by linarith : 0 < r)).deriv,
      deriv_besselK_eq_neg_add_div μ hwr, norm_mul, norm_div, norm_neg, norm_ofNat]
    have hsum :
        ‖besselK (μ - 1) (w * (r : ℂ)) + besselK (μ + 1) (w * (r : ℂ))‖ ≤
          (Cm + Cp) * Real.exp (-w.re * r) := by
      calc ‖besselK (μ - 1) (w * (r : ℂ)) + besselK (μ + 1) (w * (r : ℂ))‖
          ≤ ‖besselK (μ - 1) (w * (r : ℂ))‖ + ‖besselK (μ + 1) (w * (r : ℂ))‖ :=
            norm_add_le _ _
        _ ≤ Cm * Real.exp (-w.re * r) + Cp * Real.exp (-w.re * r) :=
            add_le_add (hbdm r hr) (hbdp r hr)
        _ = (Cm + Cp) * Real.exp (-w.re * r) := by ring
    dsimp [C1]
    calc ‖w‖ *
            (‖besselK (μ - 1) (w * (r : ℂ)) + besselK (μ + 1) (w * (r : ℂ))‖ / 2)
        ≤ ‖w‖ * ((Cm + Cp) * Real.exp (-w.re * r) / 2) := by gcongr
      _ = ‖w‖ * ((Cm + Cp) / 2) * Real.exp (-w.re * r) := by ring
  have hexp_int : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-2 * w.re * r)) (Ioi 1) := by
    have hbase : IntegrableOn (fun r : ℝ ↦ Real.exp (-(w.re * r))) (Ioi 1) := by
      simpa [neg_mul] using exp_neg_integrableOn_Ioi (1 : ℝ) hw
    refine (hbase.const_mul (1 / w.re)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    rw [Real.norm_of_nonneg (by positivity)]
    have hrx : r ≤ Real.exp (w.re * r) / w.re := by
      have h1 := Real.add_one_le_exp (w.re * r)
      rw [le_div_iff₀ hw]
      linarith
    calc r * Real.exp (-2 * w.re * r)
        = r * (Real.exp (-(w.re * r)) * Real.exp (-(w.re * r))) := by
            rw [← Real.exp_add]; congr 2; ring
      _ ≤ (Real.exp (w.re * r) / w.re) *
            (Real.exp (-(w.re * r)) * Real.exp (-(w.re * r))) := by gcongr
      _ = (1 / w.re) * Real.exp (-(w.re * r)) := by
            rw [Real.exp_neg]; field_simp [hw.ne', (Real.exp_pos (w.re * r)).ne']
  have hu_cont : ContinuousOn u (Ioi 0) := fun r hr ↦
    (hasDerivAt_besselK_mul μ hw hr).continuousAt.continuousWithinAt
  have hdu_cont : ContinuousOn (deriv u) (Ioi 0) := by
    have heq : EqOn (deriv u)
        (fun r : ℝ ↦ -(w / 2) * (besselK (μ - 1) (w * (r : ℂ)) +
          besselK (μ + 1) (w * (r : ℂ)))) (Ioi 0) := fun r hr ↦ by
      have hwr : 0 < (w * (r : ℂ)).re := by simpa [mul_re] using mul_pos hw hr
      rw [(hasDerivAt_besselK_mul μ hw hr).deriv, deriv_besselK_eq_neg_add_div μ hwr]
      ring
    refine ContinuousOn.congr ?_ heq
    have hc1 : ContinuousOn (fun r : ℝ ↦ besselK (μ - 1) (w * (r : ℂ))) (Ioi 0) :=
      fun r hr ↦ (hasDerivAt_besselK_mul (μ - 1) hw hr).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun r : ℝ ↦ besselK (μ + 1) (w * (r : ℂ))) (Ioi 0) :=
      fun r hr ↦ (hasDerivAt_besselK_mul (μ + 1) hw hr).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hc1.add hc2)
  have hF0_cont : ContinuousOn F0 (Ioi 0) := continuousOn_id.mul ((hu_cont.norm).pow 2)
  have hE_cont : ContinuousOn E (Ioi 0) :=
    (continuousOn_id.mul ((hdu_cont.norm).pow 2)).add
      ((continuousOn_const.div continuousOn_id fun _ hx ↦
        (mem_Ioi.mp hx).ne').mul ((hu_cont.norm).pow 2))
  have hF0_int : IntegrableOn F0 (Ioi 1) := by
    refine (hexp_int.const_mul (C0 ^ 2)).mono'
      ((hF0_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    rw [Real.norm_of_nonneg (by dsimp [F0]; positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hbd0 r hr.le) 2
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat] at hsq
    change r * ‖u r‖ ^ 2 ≤ C0 ^ 2 * (r * Real.exp (-2 * w.re * r))
    calc r * ‖u r‖ ^ 2 ≤ r * (C0 ^ 2 * Real.exp (2 * (-w.re * r))) := by gcongr
      _ = C0 ^ 2 * (r * Real.exp (-2 * w.re * r)) := by ring_nf
  have hE_int : IntegrableOn E (Ioi 1) := by
    refine (hexp_int.const_mul (C1 ^ 2 + μ ^ 2 * C0 ^ 2)).mono'
      ((hE_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    rw [Real.norm_of_nonneg (by dsimp [E]; positivity)]
    have hsq0 := pow_le_pow_left₀ (norm_nonneg _) (hbd0 r hr.le) 2
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) (hbd_deriv r hr.le) 2
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat] at hsq0 hsq1
    have h1r :
        μ ^ 2 / r * ‖u r‖ ^ 2 ≤ μ ^ 2 * r * (C0 ^ 2 * Real.exp (-2 * w.re * r)) := by
      have hr_inv : 1 / r ≤ r := by rw [div_le_iff₀ (by linarith)]; nlinarith
      change μ ^ 2 / r * ‖u r‖ ^ 2 ≤ μ ^ 2 * r * (C0 ^ 2 * Real.exp (-2 * w.re * r))
      calc μ ^ 2 / r * ‖u r‖ ^ 2
          = μ ^ 2 * (1 / r) * ‖u r‖ ^ 2 := by ring
        _ ≤ μ ^ 2 * r * (C0 ^ 2 * Real.exp (2 * (-w.re * r))) := by gcongr
        _ = μ ^ 2 * r * (C0 ^ 2 * Real.exp (-2 * w.re * r)) := by ring_nf
    change r * ‖deriv u r‖ ^ 2 + μ ^ 2 / r * ‖u r‖ ^ 2 ≤
      (C1 ^ 2 + μ ^ 2 * C0 ^ 2) * (r * Real.exp (-2 * w.re * r))
    calc r * ‖deriv u r‖ ^ 2 + μ ^ 2 / r * ‖u r‖ ^ 2
        ≤ r * (C1 ^ 2 * Real.exp (2 * (-w.re * r))) +
            μ ^ 2 * r * (C0 ^ 2 * Real.exp (-2 * w.re * r)) := by gcongr
      _ = (C1 ^ 2 + μ ^ 2 * C0 ^ 2) * (r * Real.exp (-2 * w.re * r)) := by ring_nf
  have hF0_pos : 0 < ∫ r in Ioi (1 : ℝ), F0 r := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] F0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      dsimp [F0]; exact mul_nonneg (by linarith [mem_Ioi.mp hr]) (sq_nonneg _)
    have hint_nn : 0 ≤ ∫ r in Ioi (1 : ℝ), F0 r := integral_nonneg_of_ae hnn
    refine lt_of_le_of_ne hint_nn fun heq ↦ ?_
    have hae : F0 =ᵐ[volume.restrict (Ioi (1 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hF0_int).mp heq.symm
    have hzero_on : ∀ r : ℝ, 1 < r → u r = 0 := by
      intro r hr
      by_contra hne
      have hr0 : 0 < F0 r :=
        mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hne))
      have hcont_at : ContinuousAt F0 r := hF0_cont.continuousAt (Ioi_mem_nhds (by linarith))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (hcont_at.eventually (Ioi_mem_nhds (half_lt_self hr0)))
      set r1 : ℝ := max 1 (r - δ / 2)
      set r2 : ℝ := r + δ / 2
      have hr1_lt : r1 < r2 := by
        dsimp [r1, r2]
        exact max_lt (by linarith) (by linarith)
      have hsub : Ioo r1 r2 ⊆ Ioi 1 := fun s hs ↦ lt_of_le_of_lt (le_max_left _ _) hs.1
      have hge : ∀ s ∈ Ioo r1 r2, F0 r / 2 ≤ F0 s := fun s hs ↦ by
        refine (hball ?_).le
        rw [Real.dist_eq, abs_lt]
        have hs1 : r - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
        dsimp [r2] at hs
        constructor <;> linarith [hs.2]
      have hvol : 0 < ∫ s in Ioo r1 r2, (F0 r / 2) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_pos.mpr hr1_lt).le]
        exact mul_pos (sub_pos.mpr hr1_lt) (half_pos hr0)
      have hint_sub : IntegrableOn F0 (Ioo r1 r2) := hF0_int.mono_set hsub
      have hpos_sub : 0 < ∫ s in Ioo r1 r2, F0 s :=
        hvol.trans_le
          (setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            hint_sub measurableSet_Ioo hge)
      have hzero_sub : ∫ s in Ioo r1 r2, F0 s = 0 :=
        integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hae)
      linarith
    have hid : EqOn (besselK μ) 0 {z : ℂ | 0 < z.re} := by
      refine eqOn_rightHalfPlane_of_eqOn_Ioi (analyticOnNhd_besselK μ)
        analyticOnNhd_const ?_
      have hre2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hre : Tendsto (fun n : ℕ ↦ w * ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
          (𝓝 (w * (2 : ℂ))) :=
        tendsto_const_nhds.mul ((continuous_ofReal.tendsto 2).comp hre2)
      have hfreq : ∃ᶠ z in 𝓝[≠] (w * (2 : ℂ)), besselK μ z = 0 := by
        refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hre
          (Eventually.of_forall fun n heq ↦ ?_)).frequently (Frequently.of_forall fun n ↦
            hzero_on (2 + 1 / ((n : ℝ) + 1)) (by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith))
        have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
        have h1 := mul_left_cancel₀ hw0 heq
        have hre1 := congrArg Complex.re h1
        simp only [ofReal_re, re_ofNat] at hre1
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hzero_rhp : EqOn (besselK μ) 0 {z : ℂ | 0 < z.re} :=
        (analyticOnNhd_besselK μ).eqOn_of_preconnected_of_frequently_eq
          analyticOnNhd_const (convex_halfSpace_re_gt 0).isPreconnected (by simp [hw]) hfreq
      exact fun x hx ↦ hzero_rhp (by simpa using hx)
    have hK1 := hid (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})
    simp only [Pi.zero_apply, show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, besselK_ofReal,
      ofReal_eq_zero] at hK1
    exact (Real.besselK_pos μ zero_lt_one).ne' hK1
  have hderiv_id : ∀ r ∈ Ici (1 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * deriv u s * starRingEnd ℂ (u s))
        ((E r : ℂ) + w ^ 2 * (F0 r : ℂ)) r := by
    intro r (hr : 1 ≤ r)
    have hr0 : 0 < r := by linarith
    have hwr : 0 < (w * (r : ℂ)).re := by simpa [mul_re] using mul_pos hw hr0
    have h1_hd := hasDerivAt_besselK_mul μ hw hr0
    have h1 : HasDerivAt u (deriv u r) r := h1_hd.deriv ▸ h1_hd
    have hev : deriv u =ᶠ[𝓝 r] fun s : ℝ ↦ w * deriv (besselK μ) (w * (s : ℂ)) := by
      filter_upwards [eventually_gt_nhds hr0] with s hs using
        (hasDerivAt_besselK_mul μ hw hs).deriv
    have hlin : HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w r := by
      simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul w
    have h2 : HasDerivAt (deriv u) (deriv (deriv u) r) r := by
      have hd :=
        ((((analyticAt_besselK μ hwr).deriv.differentiableAt.hasDerivAt).comp r
          hlin).const_mul w).congr_of_eventuallyEq hev
      exact hd.deriv ▸ hd
    have h3 :
        HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (u s)) (starRingEnd ℂ (deriv u r)) r :=
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r h1).congr_deriv rfl
    have hr_id : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := by
      simpa using (hasDerivAt_id (r : ℂ)).comp_ofReal
    refine ((hr_id.mul h2).mul h3).congr_deriv ?_
    have hode := sq_mul_deriv_deriv_besselK_mul_sub μ hw hr0
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
    have hz1 : deriv u r * starRingEnd ℂ (deriv u r) = ((‖deriv u r‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj', ofReal_pow]
    have hz0 : u r * starRingEnd ℂ (u r) = ((‖u r‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj', ofReal_pow]
    dsimp [E, F0]
    push_cast
    apply mul_left_cancel₀ hrC
    have hode_mul : (r : ℂ) * ((r : ℂ) * deriv (deriv u) r + deriv u r) =
        (w ^ 2 * (r : ℂ) ^ 2 + (μ : ℂ) ^ 2) * u r := by linear_combination hode
    calc (r : ℂ) * ((1 * deriv u r + (r : ℂ) * deriv (deriv u) r) * starRingEnd ℂ (u r) +
            (r : ℂ) * deriv u r * starRingEnd ℂ (deriv u r))
        = (r : ℂ) * ((r : ℂ) * deriv (deriv u) r + deriv u r) * starRingEnd ℂ (u r) +
            (r : ℂ) ^ 2 * (deriv u r * starRingEnd ℂ (deriv u r)) := by ring
      _ = (w ^ 2 * (r : ℂ) ^ 2 + (μ : ℂ) ^ 2) * (u r * starRingEnd ℂ (u r)) +
            (r : ℂ) ^ 2 * ((‖deriv u r‖ ^ 2 : ℝ) : ℂ) := by rw [hode_mul, hz1]; ring
      _ = (w ^ 2 * (r : ℂ) ^ 2 + (μ : ℂ) ^ 2) * ((‖u r‖ ^ 2 : ℝ) : ℂ) +
            (r : ℂ) ^ 2 * ((‖deriv u r‖ ^ 2 : ℝ) : ℂ) := by rw [hz0]
      _ = (r : ℂ) * (((r : ℂ) * ((‖deriv u r‖ ^ 2 : ℝ) : ℂ) +
            ((μ : ℂ) ^ 2 / (r : ℂ)) * ((‖u r‖ ^ 2 : ℝ) : ℂ)) +
            w ^ 2 * ((r : ℂ) * ((‖u r‖ ^ 2 : ℝ) : ℂ))) := by field_simp [hrC]; ring
      _ = _ := by simp only [ofReal_pow]
  have hE_int_c : Integrable (fun r : ℝ ↦ (E r : ℂ)) (volume.restrict (Ioi 1)) := hE_int.ofReal
  have hF0_int_c : Integrable (fun r : ℝ ↦ w ^ 2 * (F0 r : ℂ)) (volume.restrict (Ioi 1)) :=
    hF0_int.ofReal.const_mul (w ^ 2)
  have hRHS_int : IntegrableOn (fun r : ℝ ↦ (E r : ℂ) + w ^ 2 * (F0 r : ℂ)) (Ioi 1) :=
    hE_int_c.add hF0_int_c
  have htop :
      Tendsto (fun r : ℝ ↦ (r : ℂ) * deriv u r * starRingEnd ℂ (u r)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp0 :
        Tendsto (fun r : ℝ ↦ (C1 * C0 / w.re) * Real.exp (-w.re * r)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hw))).const_mul (C1 * C0 / w.re))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_conj]
    have hrx : r ≤ Real.exp (w.re * r) / w.re := by
      have h1 := Real.add_one_le_exp (w.re * r)
      rw [le_div_iff₀ hw]
      linarith
    calc r * ‖deriv u r‖ * ‖u r‖
        ≤ r * (C1 * Real.exp (-w.re * r)) * (C0 * Real.exp (-w.re * r)) := by
          gcongr
          · exact hbd_deriv r hr
          · exact hbd0 r hr
      _ ≤ (Real.exp (w.re * r) / w.re) * (C1 * Real.exp (-w.re * r)) *
            (C0 * Real.exp (-w.re * r)) := by gcongr
      _ = (C1 * C0 / w.re) * Real.exp (-w.re * r) := by
          rw [show -w.re * r = -(w.re * r) by ring, Real.exp_neg]
          field_simp [hw.ne', (Real.exp_pos (w.re * r)).ne']
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_id hRHS_int htop
  have hE_ofReal : (∫ r in Ioi (1 : ℝ), (E r : ℂ)) = ((∫ r in Ioi (1 : ℝ), E r : ℝ) : ℂ) :=
    integral_ofReal
  have hF0_ofReal :
      (∫ r in Ioi (1 : ℝ), (F0 r : ℂ)) = ((∫ r in Ioi (1 : ℝ), F0 r : ℝ) : ℂ) :=
    integral_ofReal
  rw [zero_sub, integral_add hE_int_c hF0_int_c, hE_ofReal, integral_const_mul,
    hF0_ofReal] at hftc
  simp only [Complex.ofReal_one] at hftc
  exact ⟨hE_int, hF0_int, hF0_pos, hftc.symm⟩

/-- Right-half-plane nonvanishing of `Complex.besselK`:
for all `ν : ℝ` and `z : ℂ` with `0 < z.re`, `besselK ν z ≠ 0`. -/
theorem besselK_ne_zero (ν : ℝ) {z : ℂ} (hz : 0 < z.re) : besselK ν z ≠ 0 := by
  by_cases him : z.im = 0
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hzr, besselK_ofReal, ofReal_ne_zero]
    exact (Real.besselK_pos ν hz).ne'
  · intro h0
    obtain ⟨_, _, hpos, hid⟩ := besselK_radial_energy_identity ν hz
    have hu1 : besselK ν (z * ((1 : ℝ) : ℂ)) = 0 := by simpa using h0
    dsimp only at hid hpos
    rw [hu1, map_zero, mul_zero, neg_zero] at hid
    have hsq_im : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, mul_im]; ring
    have him_eq := congrArg Complex.im hid
    simp only [zero_im, add_im, ofReal_im, zero_add, mul_im, ofReal_re, mul_zero,
      hsq_im] at him_eq
    have hmul0 : 2 * z.re * z.im ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') him
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · exact hmul0 h
    · exact hpos.ne' h

/-- Pick positivity of the modified Bessel ratio in the open first quadrant:
for every `ν : ℝ` and `w : ℂ` with `0 < w.re` and `0 < w.im`,
`0 < (w * besselK ν w / besselK (ν + 1) w).im`. -/
theorem im_mul_besselK_div_besselK_add_one_pos (ν : ℝ) {w : ℂ} (hw : 0 < w.re)
    (hw_im : 0 < w.im) :
    0 < (w * besselK ν w / besselK (ν + 1) w).im := by
  obtain ⟨_, _, hpos, hid⟩ := besselK_radial_energy_identity (ν + 1) hw
  have hd1 : deriv (fun r : ℝ ↦ besselK (ν + 1) (w * (r : ℂ))) 1 =
      -(ν + 1 : ℂ) * besselK (ν + 1) w - w * besselK ν w := by
    rw [(hasDerivAt_besselK_mul (ν + 1) hw zero_lt_one).deriv, Complex.ofReal_one, mul_one]
    have hdK : deriv (besselK (ν + 1)) w = deriv (besselK (-(ν + 1))) w := by
      congr 1; ext z; exact (besselK_neg_left (ν + 1) z).symm
    rw [hdK, deriv_besselK (-(ν + 1)) hw, besselK_neg_left,
      show -(ν + 1) + 1 = -ν by ring, besselK_neg_left]
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
    push_cast
    field_simp [hw0]
  dsimp only at hid hpos
  rw [hd1, Complex.ofReal_one, mul_one, one_mul] at hid
  have hrew : -((-(ν + 1 : ℂ) * besselK (ν + 1) w - w * besselK ν w) *
      starRingEnd ℂ (besselK (ν + 1) w)) =
      (ν + 1 : ℂ) * ((‖besselK (ν + 1) w‖ ^ 2 : ℝ) : ℂ) +
        w * besselK ν w * starRingEnd ℂ (besselK (ν + 1) w) := by
    have hnorm : besselK (ν + 1) w * starRingEnd ℂ (besselK (ν + 1) w) =
        ((‖besselK (ν + 1) w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj', ofReal_pow]
    linear_combination (ν + 1 : ℂ) * hnorm
  rw [hrew] at hid
  have hrhs_im : ∀ E₀ F₀ : ℝ,
      ((E₀ : ℂ) + w ^ 2 * (F₀ : ℂ)).im = 2 * w.re * w.im * F₀ := by
    intro E₀ F₀
    rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, sq,
      mul_im]
    ring
  have hlhs_im :
      ((ν + 1 : ℂ) * ((‖besselK (ν + 1) w‖ ^ 2 : ℝ) : ℂ) +
        w * besselK ν w * starRingEnd ℂ (besselK (ν + 1) w)).im =
        (w * besselK ν w * starRingEnd ℂ (besselK (ν + 1) w)).im := by
    rw [add_im, show (ν + 1 : ℂ) = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_mul,
      ofReal_im, zero_add]
  have him_eq : (w * besselK ν w * starRingEnd ℂ (besselK (ν + 1) w)).im =
      2 * w.re * w.im * ∫ r in Ioi (1 : ℝ), r * ‖besselK (ν + 1) (w * (r : ℂ))‖ ^ 2 := by
    rw [← hlhs_im, ← hrhs_im]
    exact congrArg Complex.im hid
  have hnum_pos : 0 < (w * besselK ν w * starRingEnd ℂ (besselK (ν + 1) w)).im := by
    rw [him_eq]
    exact mul_pos (mul_pos (mul_pos two_pos hw) hw_im) hpos
  have hne : besselK (ν + 1) w ≠ 0 := besselK_ne_zero (ν + 1) hw
  have hden_pos : 0 < normSq (besselK (ν + 1) w) := normSq_pos.mpr hne
  rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  exact mul_pos hnum_pos (inv_pos.mpr hden_pos)

/-! ### First-quadrant Hankel connection for `Complex.besselJ` and `Complex.besselK` -/

/-- First-quadrant connection between `Complex.besselJ` and `Complex.besselI`:
for all `ν : ℝ` and `w : ℂ` with `0 < w.re` and `0 < w.im`,
`J_ν(-i w) = exp (-i π ν / 2) * I_ν(w)`. -/
theorem besselJ_neg_I_mul (ν : ℝ) {w : ℂ} (hw : 0 < w.re) (hw_im : 0 < w.im) :
    besselJ (ν : ℂ) (-I * w) = exp (-I * Real.pi * (ν : ℂ) / 2) * besselI (ν : ℂ) w := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hw2 : w / 2 ≠ 0 := div_ne_zero hw0 two_ne_zero
  have hu0 : -I * w / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0) two_ne_zero
  have harg : (w / 2).arg ∈ Ioo 0 (Real.pi / 2) := by
    have hre : 0 < (w / 2).re := by simp [hw]
    have him : 0 < (w / 2).im := by simp [hw_im]
    have hn : 0 < ‖w / 2‖ := norm_pos_iff.mpr hw2
    have him_lt : (w / 2).im < ‖w / 2‖ := by
      have hsq : (w / 2).im ^ 2 < ‖w / 2‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        nlinarith [sq_pos_of_pos hre]
      nlinarith [norm_nonneg (w / 2)]
    rw [arg_of_re_nonneg hre.le]
    exact ⟨Real.arcsin_pos.mpr (div_pos him hn),
      Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hn).mpr him_lt)⟩
  have hlog : log (-I * w / 2) = log (w / 2) - I * (Real.pi : ℂ) / 2 := by
    have hexp : exp (log (w / 2) - I * (Real.pi : ℂ) / 2) = -I * w / 2 := by
      rw [sub_eq_add_neg, exp_add, exp_log hw2,
        show -(I * (Real.pi : ℂ) / 2) = -((Real.pi : ℂ) / 2 * I) by ring,
        exp_neg, exp_pi_div_two_mul_I, inv_I]
      ring
    have him_bnd : -Real.pi < (log (w / 2) - I * (Real.pi : ℂ) / 2).im ∧
        (log (w / 2) - I * (Real.pi : ℂ) / 2).im ≤ Real.pi := by
      simp only [sub_im, log_im, div_ofNat_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      constructor <;> linarith [harg.1, harg.2, Real.pi_pos]
    rw [← hexp, log_exp him_bnd.1 him_bnd.2]
  have hcpow : (-I * w / 2) ^ (ν : ℂ) =
      exp (-I * Real.pi * (ν : ℂ) / 2) * (w / 2) ^ (ν : ℂ) := by
    rw [cpow_def_of_ne_zero hu0, cpow_def_of_ne_zero hw2, hlog, sub_mul, exp_sub,
      show I * (Real.pi : ℂ) / 2 * (ν : ℂ) = -(-I * (Real.pi : ℂ) * (ν : ℂ) / 2) by ring,
      exp_neg, div_inv_eq_mul, mul_comm]
  simp only [besselJ_def, besselI_def]
  rw [hcpow, mul_assoc, show -(-I * w / 2) ^ 2 = (w / 2) ^ 2 by ring_nf; rw [I_sq]; ring]

private lemma continuous_besselK_order {w : ℂ} (hw : 0 < w.re) :
    Continuous (fun ν : ℝ ↦ besselK ν w) := by
  rw [continuous_iff_continuousAt]
  intro ν₀
  let F : ℝ → ℝ → ℂ := fun ν t ↦ exp (-w * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)
  let bound : ℝ → ℝ :=
    fun t ↦ Real.exp (-w.re * Real.cosh t) * Real.cosh ((|ν₀| + 1) * t)
  have hcont : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (fun ν ↦ F ν t) ν₀ :=
    .of_forall fun t ↦ (by fun_prop : Continuous fun ν : ℝ ↦ F ν t).continuousAt
  have hint_bd : IntegrableOn bound (Ioi 0) :=
    Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν₀| + 1) hw
  have hdom :
      ∀ᶠ ν in 𝓝 ν₀, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖F ν t‖ ≤ bound t := by
    filter_upwards [Metric.ball_mem_nhds ν₀ zero_lt_one] with ν hν
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp [F, bound]
    rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _),
      show (-w * (Real.cosh t : ℂ)).re = -w.re * Real.cosh t by simp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_pos ht,
      abs_of_nonneg (add_nonneg (abs_nonneg ν₀) zero_le_one)]
    have hdist : |ν - ν₀| < 1 := by simpa [Real.dist_eq] using hν
    have hle_abs : |ν| ≤ |ν₀| + 1 := by
      have := abs_sub_abs_le_abs_sub ν ν₀
      linarith
    exact mul_le_mul_of_nonneg_right hle_abs ht.le
  exact (continuousAt_of_dominated (Eventually.of_forall fun ν ↦
    (by fun_prop : Continuous (F ν)).aestronglyMeasurable) hdom hint_bd hcont).congr
    (Eventually.of_forall fun ν ↦ (besselK_def ν w).symm)

/-- First-quadrant connection between `Complex.besselK` and `Complex.hankelH2`:
for every real `ν : ℝ` (including integers) and every `w : ℂ` with `0 < w.re` and `0 < w.im`,
`K_ν(w) = -(π i / 2) * exp (-i π ν / 2) * H_ν^{(2)}(-i w)`. -/
theorem besselK_eq_neg_pi_div_two_mul_I_mul_hankelH2 (ν : ℝ) {w : ℂ} (hw : 0 < w.re)
    (hw_im : 0 < w.im) :
    besselK ν w = -(Real.pi * I / 2) * exp (-I * Real.pi * (ν : ℂ) / 2) *
      hankelH2 (ν : ℂ) (-I * w) := by
  have hsub : ∀ μ : ℝ, Real.sin (Real.pi * μ) ≠ 0 →
      besselK μ w = -(Real.pi * I / 2) * exp (-I * Real.pi * (μ : ℂ) / 2) *
        hankelH2 (μ : ℂ) (-I * w) := by
    intro μ hsin
    have hu0 : -I * w ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun h0 ↦ by simp [h0] at hw)
    have hsinC : sin ((Real.pi : ℂ) * (μ : ℂ)) ≠ 0 := by
      rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr hsin
    rw [besselK_eq_pi_div_two_mul_sin hsin hw, hankelH2_eq_of_sin_ne_zero hu0 hsinC,
      besselJ_neg_I_mul μ hw hw_im, show -(μ : ℂ) = ((-μ : ℝ) : ℂ) by push_cast; ring,
      besselJ_neg_I_mul (-μ) hw hw_im]
    have harg1 :
        exp (I * (Real.pi : ℂ) * (μ : ℂ)) * exp (-I * (Real.pi : ℂ) * (μ : ℂ) / 2) =
          exp (I * (Real.pi : ℂ) * (μ : ℂ) / 2) := by
      rw [← exp_add]; congr 1; ring
    have harg2 : exp (-I * (Real.pi : ℂ) * (-μ : ℝ) / 2) =
        exp (I * (Real.pi : ℂ) * (μ : ℂ) / 2) := by
      congr 1; push_cast; ring
    have he2 :
        exp (-I * (Real.pi : ℂ) * (μ : ℂ) / 2) * exp (I * (Real.pi : ℂ) * (μ : ℂ) / 2) =
          1 := by
      rw [← exp_add, show -I * (Real.pi : ℂ) * (μ : ℂ) / 2 +
        I * (Real.pi : ℂ) * (μ : ℂ) / 2 = 0 by ring, exp_zero]
    have hrew : (exp (I * (Real.pi : ℂ) * (μ : ℂ)) *
        (exp (-I * (Real.pi : ℂ) * (μ : ℂ) / 2) * besselI (μ : ℂ) w) -
        exp (-I * (Real.pi : ℂ) * ((-μ : ℝ) : ℂ) / 2) * besselI ((-μ : ℝ) : ℂ) w) =
        exp (I * (Real.pi : ℂ) * (μ : ℂ) / 2) *
          (besselI (μ : ℂ) w - besselI (-(μ : ℂ)) w) := by
      calc exp (I * (Real.pi : ℂ) * (μ : ℂ)) *
              (exp (-I * (Real.pi : ℂ) * (μ : ℂ) / 2) * besselI (μ : ℂ) w) -
            exp (-I * (Real.pi : ℂ) * ((-μ : ℝ) : ℂ) / 2) *
              besselI ((-μ : ℝ) : ℂ) w
          = (exp (I * (Real.pi : ℂ) * (μ : ℂ)) *
                exp (-I * (Real.pi : ℂ) * (μ : ℂ) / 2)) *
              besselI (μ : ℂ) w -
            exp (-I * (Real.pi : ℂ) * (-μ : ℝ) / 2) * besselI (-(μ : ℂ)) w := by
            push_cast; ring
        _ = exp (I * (Real.pi : ℂ) * (μ : ℂ) / 2) * besselI (μ : ℂ) w -
            exp (I * (Real.pi : ℂ) * (μ : ℂ) / 2) * besselI (-(μ : ℂ)) w := by
            rw [harg1, harg2]
        _ = exp (I * (Real.pi : ℂ) * (μ : ℂ) / 2) *
              (besselI (μ : ℂ) w - besselI (-(μ : ℂ)) w) := by
            ring
    rw [hrew]
    have hmul_cancel :
        -(Real.pi * I / 2) * exp (-I * Real.pi * (μ : ℂ) / 2) *
          (exp (I * Real.pi * (μ : ℂ) / 2) * (besselI (μ : ℂ) w - besselI (-(μ : ℂ)) w) /
            (I * sin ((Real.pi : ℂ) * (μ : ℂ)))) =
          (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (μ : ℂ))) *
            (besselI ((-μ : ℝ) : ℂ) w - besselI (μ : ℂ) w) := by
      rw [ofReal_neg]
      have hsub_neg : besselI (μ : ℂ) w - besselI (-(μ : ℂ)) w =
          -(besselI (-(μ : ℂ)) w - besselI (μ : ℂ) w) := by ring
      calc -(Real.pi * I / 2) * exp (-I * Real.pi * (μ : ℂ) / 2) *
              (exp (I * Real.pi * (μ : ℂ) / 2) * (besselI (μ : ℂ) w - besselI (-(μ : ℂ)) w) /
                (I * sin ((Real.pi : ℂ) * (μ : ℂ))))
          = -((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (μ : ℂ)))) * (I / I) *
              (exp (-I * Real.pi * (μ : ℂ) / 2) * exp (I * Real.pi * (μ : ℂ) / 2)) *
              (besselI (μ : ℂ) w - besselI (-(μ : ℂ)) w) := by ring
        _ = (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * (μ : ℂ))) *
              (besselI (-(μ : ℂ)) w - besselI (μ : ℂ) w) := by
            rw [div_self I_ne_zero, he2, hsub_neg]; ring
    exact hmul_cancel.symm
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hνk : ν = k := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hk)
    have hu0 : -I * w ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun h0 ↦ by simp [h0] at hw)
    have hcontL : Continuous (fun μ : ℝ ↦ besselK μ w) := continuous_besselK_order hw
    have hcontR : Continuous (fun μ : ℝ ↦
        -(Real.pi * I / 2) * exp (-I * Real.pi * (μ : ℂ) / 2) *
          hankelH2 (μ : ℂ) (-I * w)) := by
      have hH : Continuous (fun μ : ℝ ↦ hankelH2 (μ : ℂ) (-I * w)) :=
        (differentiable_hankelH2_order hu0).continuous.comp continuous_ofReal
      exact (continuous_const.mul (by fun_prop)).mul hH
    have hseq : Tendsto (fun n : ℕ ↦ ν + 1 / ((n : ℝ) + 2)) atTop (𝓝 ν) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := ν)).add h1
    refine tendsto_nhds_unique (hcontL.tendsto ν |>.comp hseq)
      ((hcontR.tendsto ν |>.comp hseq).congr' (Eventually.of_forall fun n ↦ ?_))
    refine (hsub _ fun hs ↦ ?_).symm
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
    have hm_eq : ν + 1 / ((n : ℝ) + 2) = m :=
      mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hm)
    rw [hνk] at hm_eq
    have hdiff : (m - k : ℝ) = 1 / ((n : ℝ) + 2) := by linarith
    have hmk : ((m - k : ℤ) : ℝ) = 1 / ((n : ℝ) + 2) := by push_cast; exact hdiff
    have h0lt : (0 : ℝ) < ((m - k : ℤ) : ℝ) := by rw [hmk]; positivity
    have h1lt : ((m - k : ℤ) : ℝ) < 1 := by
      rw [hmk, div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
    have hz0 : (0 : ℤ) < m - k := by exact_mod_cast h0lt
    have hz1 : m - k < 1 := by exact_mod_cast h1lt
    omega
  · exact hsub ν hsin

end Complex

end
