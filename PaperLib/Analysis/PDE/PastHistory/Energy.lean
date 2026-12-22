module

public import PaperLib.Analysis.PDE.PastHistory.Primitive

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Energy Identities and Boundary Pairing for the Past-History Primitive

This module establishes the integration-by-parts energy identity and boundary-pairing estimates
for `MeasureTheory.pastHistoryPrimitive` on $L^2_g(\mathbb{R}^+; H)$ over an arbitrary complex
Hilbert space $H$:

1. **Boundary decay at the support endpoint**: $g(b)\|\eta(b)\|^2 \to 0$ along
   `MeasureTheory.pastHistoryLimitFilter g` via Cauchy--Schwarz and $g' \le -\kappa_1 g$.
2. **Energy integration-by-parts identity**:
   $(-g'(s))\|\eta(s)\|^2 \in L^1(0, \infty)$ with
   $\mathrm{Re}\langle \zeta, \eta \rangle = \frac{1}{2}\int_0^\infty (-g'(s))\|\eta(s)\|^2\,
   \mathrm{d}s \ge \frac{\kappa_1}{2}\|\eta\|^2$.
3. **Boundary pairing against constant histories**: for every $v \in H$,
   $\langle \mathrm{const}(v), \zeta \rangle = \int_0^\infty (-g'(s))\langle v, \eta(s)\rangle\,
   \mathrm{d}s$ and $\|\langle \mathrm{const}(v), \zeta \rangle\| \le
   \sqrt{g(0)}\Bigl(\int_0^\infty (-g'(s))\|\eta(s)\|^2\,\mathrm{d}s\Bigr)^{1/2}\|v\|$.

## Main declarations

- `MeasureTheory.integrableOn_neg_deriv_mul_norm_sq_pastHistoryPrimitive`,
  `MeasureTheory.re_inner_self_pastHistoryPrimitive`,
  `MeasureTheory.le_re_inner_self_pastHistoryPrimitive`
- `MeasureTheory.inner_pastHistoryConstCLM_pastHistoryPrimitive_right`,
  `MeasureTheory.norm_inner_pastHistoryConstCLM_le_pastHistoryPrimitive`

## References

* Jun Zhou, Jiamin He, *Well-posedness and Stability of Thermoelastic Suspension Bridges with
  Cattaneo Heat Conduction: The Role of Viscoelastic Memory*, arXiv:2606.12786 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

section EnergyAndBoundaryPairing

variable {g g' : ℝ → ℝ} {κ₁ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma tendsto_mul_norm_sq_rawPrimitive_zero (hg : IsExponentialMemoryKernel g g' κ₁)
    (hne : (pastHistoryPosSet g).Nonempty) (ζ : PastHistorySpace g H) :
    Tendsto (fun b ↦ g b * ‖pastHistoryRawPrimitive g ζ b‖ ^ 2)
      (pastHistoryLimitFilter g) (𝓝 0) := by
  let f := pastHistoryRawPrimitive g ζ
  have hdiff_bound : ∀ {s₀ b : ℝ}, s₀ ∈ pastHistoryPosSet g → b ∈ pastHistoryPosSet g → s₀ < b →
      g b * ‖f b‖ ^ 2 ≤
        2 * g b * ‖f s₀‖ ^ 2 + (2 / κ₁) * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 := by
    intro s₀ b hs₀ hb hlt
    have hs₀' := mem_pastHistoryPosSet_iff.mp hs₀
    have hb' := mem_pastHistoryPosSet_iff.mp hb
    have hint_b : IntervalIntegrable ζ volume 0 b :=
      intervalIntegrable_of_pastHistorySpace hg hb'.1 hb'.2 ζ
    have hint_s₀ : IntervalIntegrable ζ volume 0 s₀ :=
      intervalIntegrable_of_pastHistorySpace hg hs₀'.1 hs₀'.2 ζ
    have hf_sub : f b - f s₀ = ∫ τ in s₀..b, ζ τ := by
      dsimp only [f]
      rw [pastHistoryRawPrimitive_eq_of_mem g ζ hb, pastHistoryRawPrimitive_eq_of_mem g ζ hs₀]
      exact intervalIntegral.integral_interval_sub_left hint_b hint_s₀
    have hnorm_sub : ‖f b - f s₀‖ ≤ ∫ τ in Ioc s₀ b, ‖ζ τ‖ := by
      rw [hf_sub, intervalIntegral.integral_of_le hlt.le]
      exact norm_integral_le_integral_norm _
    have hg_pos_Icc : ∀ τ ∈ Icc s₀ b, 0 < g τ := fun τ hτ ↦
      hb'.2.trans_le (hg.antitoneOn (mem_Ici.mpr (hs₀'.1.le.trans hτ.1))
        (mem_Ici.mpr hb'.1.le) hτ.2)
    have hinv_cont : ContinuousOn (fun τ ↦ (g τ)⁻¹) (Icc s₀ b) :=
      (hg.continuousOn.mono fun τ (hτ : τ ∈ Icc s₀ b) ↦ hs₀'.1.le.trans hτ.1).inv₀
        fun τ hτ ↦ (hg_pos_Icc τ hτ).ne'
    have hu_sq : IntegrableOn (fun τ ↦ (Real.sqrt (g τ)⁻¹) ^ 2) (Ioc s₀ b) volume := by
      refine (hinv_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun τ hτ ↦ (Real.sq_sqrt (inv_nonneg.mpr (hg.nonneg τ (hs₀'.1.le.trans hτ.1.le)))).symm)
        measurableSet_Ioc
    have hm_ζ : AEStronglyMeasurable ζ (volume.restrict (Ioc s₀ b)) :=
      (Lp.aestronglyMeasurable ζ).mono_ac
        ((Measure.restrict_mono_set volume
          (Ioc_subset_Ioc_left hs₀'.1.le)).absolutelyContinuous.trans
          (restrict_Ioc_absolutelyContinuous_pastHistoryMeasure hg hb'.1 hb'.2))
    have hv_sq : IntegrableOn (fun τ ↦ (Real.sqrt (g τ) * ‖ζ τ‖) ^ 2) (Ioc s₀ b) volume := by
      have hfull := integrableOn_mul_norm_sq_pastHistorySpace hg.aestronglyMeasurable_Ioi
        hg.ae_nonneg_Ioi ζ
      refine (hfull.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs₀'.1.le))).congr_fun
        (fun τ hτ ↦ by rw [mul_pow, Real.sq_sqrt (hg.nonneg τ (hs₀'.1.le.trans hτ.1.le))])
        measurableSet_Ioc
    have hcs_sq : ‖f b - f s₀‖ ^ 2 ≤
        (∫ τ in Ioc s₀ b, (g τ)⁻¹) * (∫ τ in Ioc s₀ b, g τ * ‖ζ τ‖ ^ 2) := by
      have hcs0 : ‖f b - f s₀‖ ≤
          Real.sqrt (∫ τ in Ioc s₀ b, (g τ)⁻¹) *
            Real.sqrt (∫ τ in Ioc s₀ b, g τ * ‖ζ τ‖ ^ 2) := by
        have hsqrt_m : AEStronglyMeasurable (fun τ ↦ Real.sqrt (g τ))
            (volume.restrict (Ioc s₀ b)) :=
          (Real.continuous_sqrt.comp_continuousOn
            (hg.continuousOn.mono fun τ (hτ : τ ∈ Ioc s₀ b) ↦
              hs₀'.1.le.trans hτ.1.le)).aestronglyMeasurable measurableSet_Ioc
        have hinv_m : AEStronglyMeasurable (fun τ ↦ Real.sqrt (g τ)⁻¹)
            (volume.restrict (Ioc s₀ b)) :=
          ((Real.continuous_sqrt.comp_continuousOn hinv_cont).mono
            Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        have h1 : ∫ τ in Ioc s₀ b, ‖ζ τ‖ =
            ∫ τ in Ioc s₀ b, Real.sqrt (g τ)⁻¹ * (Real.sqrt (g τ) * ‖ζ τ‖) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
          have hτ_pos := hg_pos_Icc τ (Ioc_subset_Icc_self hτ)
          rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hτ_pos.le),
            inv_mul_cancel₀ hτ_pos.ne', Real.sqrt_one, one_mul]
        have h2 := setIntegral_mul_le_sqrt hinv_m (hsqrt_m.mul hm_ζ.norm)
          (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
          (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          hu_sq hv_sq
        have heq1 : ∫ τ in Ioc s₀ b, (Real.sqrt (g τ)⁻¹) ^ 2 = ∫ τ in Ioc s₀ b, (g τ)⁻¹ :=
          setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
            Real.sq_sqrt (inv_nonneg.mpr (hg.nonneg τ (hs₀'.1.le.trans hτ.1.le)))
        have heq2 : ∫ τ in Ioc s₀ b, (Real.sqrt (g τ) * ‖ζ τ‖) ^ 2 =
            ∫ τ in Ioc s₀ b, g τ * ‖ζ τ‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
            rw [mul_pow, Real.sq_sqrt (hg.nonneg τ (hs₀'.1.le.trans hτ.1.le))]
        dsimp only [Pi.mul_apply] at h2
        rw [heq1, heq2] at h2
        exact hnorm_sub.trans (h1 ▸ h2)
      calc
        ‖f b - f s₀‖ ^ 2 ≤
            (Real.sqrt (∫ τ in Ioc s₀ b, (g τ)⁻¹) *
              Real.sqrt (∫ τ in Ioc s₀ b, g τ * ‖ζ τ‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs0 2
        _ = (∫ τ in Ioc s₀ b, (g τ)⁻¹) * (∫ τ in Ioc s₀ b, g τ * ‖ζ τ‖ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦
              inv_nonneg.mpr (hg.nonneg τ (hs₀'.1.le.trans hτ.1.le))),
            Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦
              mul_nonneg (hg.nonneg τ (hs₀'.1.le.trans hτ.1.le)) (sq_nonneg _))]
    have hinv_bound : ∫ τ in Ioc s₀ b, (g τ)⁻¹ ≤ κ₁⁻¹ * (g b)⁻¹ := by
      have hderiv_inv : ∀ τ ∈ Icc s₀ b,
          HasDerivAt (fun t ↦ (g t)⁻¹) (-g' τ / g τ ^ 2) τ := fun τ hτ ↦
        (hg.hasDerivAt τ (hs₀'.1.trans_le hτ.1)).inv (hg_pos_Icc τ hτ).ne'
      have hcont_inv_deriv : ContinuousOn (fun τ ↦ -g' τ / g τ ^ 2) (Icc s₀ b) :=
        ((hg.continuousOn_deriv.mono fun τ (hτ : τ ∈ Icc s₀ b) ↦ hs₀'.1.trans_le hτ.1).neg).div
          ((hg.continuousOn.mono fun τ (hτ : τ ∈ Icc s₀ b) ↦ hs₀'.1.le.trans hτ.1).pow 2)
          fun τ hτ ↦ pow_ne_zero 2 (hg_pos_Icc τ hτ).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hderiv_inv τ (uIcc_of_le hlt.le ▸ hτ))
        (uIcc_of_le hlt.le ▸ hcont_inv_deriv).intervalIntegrable
      have hle_deriv : κ₁ * ∫ τ in Ioc s₀ b, (g τ)⁻¹ ≤ ∫ τ in Ioc s₀ b, -g' τ / g τ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          ((hinv_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul κ₁)
          (hcont_inv_deriv.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
          fun τ hτ ↦ ?_
        have hτ_pos := hg_pos_Icc τ (Ioc_subset_Icc_self hτ)
        rw [le_div_iff₀ (sq_pos_of_pos hτ_pos)]
        calc
          κ₁ * (g τ)⁻¹ * g τ ^ 2 = κ₁ * g τ := by field_simp [hτ_pos.ne']
          _ ≤ -g' τ := by linarith [hg.deriv_le τ (hs₀'.1.trans hτ.1)]
      rw [intervalIntegral.integral_of_le hlt.le] at hftc
      have hsub_le : (g b)⁻¹ - (g s₀)⁻¹ ≤ (g b)⁻¹ := sub_le_self _ (inv_nonneg.mpr hs₀'.2.le)
      exact (le_inv_mul_iff₀ hg.decayRate_pos).mpr (by linarith [hle_deriv, hftc, hsub_le])
    have hIoc_le_Ioi : ∫ τ in Ioc s₀ b, g τ * ‖ζ τ‖ ^ 2 ≤ ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 :=
      setIntegral_mono_set
        ((integrableOn_mul_norm_sq_pastHistorySpace hg.aestronglyMeasurable_Ioi
          hg.ae_nonneg_Ioi ζ).mono_set (Ioi_subset_Ioi hs₀'.1.le))
        ((hg.ae_nonneg_Ioi.filter_mono (ae_mono (Measure.restrict_mono (Ioi_subset_Ioi hs₀'.1.le)
          le_rfl))).mono fun τ hτ ↦ mul_nonneg hτ (sq_nonneg _))
        Ioc_subset_Ioi_self.eventuallySubset
    have hnorm_sq_fb : ‖f b‖ ^ 2 ≤ 2 * ‖f s₀‖ ^ 2 + 2 * ‖f b - f s₀‖ ^ 2 := by
      have htri : ‖f b‖ ≤ ‖f s₀‖ + ‖f b - f s₀‖ := by
        simpa only [add_sub_cancel] using norm_add_le (f s₀) (f b - f s₀)
      nlinarith [norm_nonneg (f b), norm_nonneg (f s₀), norm_nonneg (f b - f s₀),
        sq_nonneg (‖f s₀‖ - ‖f b - f s₀‖)]
    have hstep : ‖f b - f s₀‖ ^ 2 ≤
        (κ₁⁻¹ * (g b)⁻¹) * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 :=
      hcs_sq.trans (mul_le_mul hinv_bound hIoc_le_Ioi
        (setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦
          mul_nonneg (hg.nonneg τ (hs₀'.1.le.trans hτ.1.le)) (sq_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hg.decayRate_pos.le) (inv_nonneg.mpr hb'.2.le)))
    have hstep_gb : g b * ‖f b - f s₀‖ ^ 2 ≤ κ₁⁻¹ * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 := by
      calc
        g b * ‖f b - f s₀‖ ^ 2 ≤ g b * ((κ₁⁻¹ * (g b)⁻¹) * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep hb'.2.le
        _ = (g b * (g b)⁻¹) * κ₁⁻¹ * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 := by ring
        _ = κ₁⁻¹ * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 := by
          rw [mul_inv_cancel₀ hb'.2.ne', one_mul]
    have hgb_norm : g b * ‖f b‖ ^ 2 ≤ 2 * g b * ‖f s₀‖ ^ 2 + 2 * (g b * ‖f b - f s₀‖ ^ 2) := by
      calc
        g b * ‖f b‖ ^ 2 ≤ g b * (2 * ‖f s₀‖ ^ 2 + 2 * ‖f b - f s₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq_fb hb'.2.le
        _ = 2 * g b * ‖f s₀‖ ^ 2 + 2 * (g b * ‖f b - f s₀‖ ^ 2) := by ring
    have h_two : 2 * (g b * ‖f b - f s₀‖ ^ 2) ≤
        (2 / κ₁) * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep_gb (by norm_num)
    linarith [hgb_norm, h_two]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend_tail : Tendsto (fun s₀ ↦ (2 / κ₁) * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2)
      (pastHistoryLimitFilter g) (𝓝 0) := by
    have hF_int := integrableOn_mul_norm_sq_pastHistorySpace hg.aestronglyMeasurable_Ioi
      hg.ae_nonneg_Ioi ζ
    have hF_supp : ∀ τ ∈ Ioi (0 : ℝ), τ ∉ pastHistoryPosSet g → g τ * ‖ζ τ‖ ^ 2 = 0 :=
      fun τ hτ hnot ↦ by rw [eq_zero_of_notMem_pastHistoryPosSet hg hτ hnot, zero_mul]
    simpa only [mul_zero] using
      (tendsto_integral_Ioi_zero_pastHistoryLimitFilter hg hne hF_int hF_supp).const_mul (2 / κ₁)
  have hev_s₀ : ∀ᶠ s₀ in pastHistoryLimitFilter g,
      s₀ ∈ pastHistoryPosSet g ∧ (2 / κ₁) * ∫ τ in Ioi s₀, g τ * ‖ζ τ‖ ^ 2 < ε / 2 :=
    (eventually_mem_pastHistoryPosSet_limitFilter hg hne).and
      (htend_tail.eventually (gt_mem_nhds (half_pos hε)))
  have := neBot_pastHistoryLimitFilter g
  obtain ⟨s₀, hs₀, hs₀_lt⟩ := hev_s₀.exists
  have hlim_g : Tendsto (fun b ↦ 2 * g b * ‖f s₀‖ ^ 2) (pastHistoryLimitFilter g) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_zero_pastHistoryLimitFilter hg hne).const_mul 2).mul_const (‖f s₀‖ ^ 2)
  filter_upwards [eventually_mem_pastHistoryPosSet_limitFilter hg hne,
    eventually_gt_pastHistoryLimitFilter hg hne hs₀,
    hlim_g.eventually (gt_mem_nhds (half_pos hε))] with b hb hgt hb_lt
  have hnn : 0 ≤ g b * ‖f b‖ ^ 2 := mul_nonneg (mem_pastHistoryPosSet_iff.mp hb).2.le (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [hdiff_bound hs₀ hb hgt]

private lemma ae_neg_deriv_pastHistoryPrimitive_eq {E : Type*} (F : ℝ → H → E)
    (hF0 : ∀ s, g' s = 0 → ∀ x, F s x = F s 0)
    (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H] (ζ : PastHistorySpace g H) :
    (fun s ↦ F s ((pastHistoryPrimitive hg ζ) s)) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ F s (pastHistoryRawPrimitive g ζ s) := by
  have hpos := pastHistoryPrimitive_ae_eq_posSet hg ζ
  rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_pastHistoryPosSet hg).measurableSet] at hpos
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards
    [(ae_restrict_iff' measurableSet_Ioi).mp (ae_pastHistoryPosSet_of_deriv_ne_zero hg), hpos]
    with s hder hp hs
  by_cases hder0 : g' s = 0
  · simp [hF0 s hder0]
  · rw [hp (hder hs hder0)]

/-- Integrability of `(-g' s) * ‖(pastHistoryPrimitive hg ζ) s‖ ^ 2` on `(0, ∞)`. -/
theorem integrableOn_neg_deriv_mul_norm_sq_pastHistoryPrimitive
    (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H] (ζ : PastHistorySpace g H) :
    IntegrableOn (fun s ↦ (-g' s) * ‖(pastHistoryPrimitive hg ζ) s‖ ^ 2) (Ioi 0) volume :=
  (rawPrimitive_integrable_and_bound hg ζ).2.1.congr
    (ae_neg_deriv_pastHistoryPrimitive_eq (fun s x ↦ (-g' s) * ‖x‖ ^ 2)
      (fun s h _ ↦ by simp [h]) hg ζ).symm

/-- Integration-by-parts energy identity:
`RCLike.re ⟪ζ, pastHistoryPrimitive hg ζ⟫_ℂ` equals
`(1 / 2 : ℝ) * ∫ s in Ioi 0, (-g' s) * ‖(pastHistoryPrimitive hg ζ) s‖ ^ 2`. -/
theorem re_inner_self_pastHistoryPrimitive (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) :
    RCLike.re ⟪ζ, pastHistoryPrimitive hg ζ⟫_ℂ =
      (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (-g' s) * ‖(pastHistoryPrimitive hg ζ) s‖ ^ 2 := by
  let f := pastHistoryRawPrimitive g ζ
  let η := pastHistoryPrimitive hg ζ
  have hae_nd : (fun s ↦ (-g' s) * ‖η s‖ ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (-g' s) * ‖f s‖ ^ 2 :=
    ae_neg_deriv_pastHistoryPrimitive_eq (fun s x ↦ (-g' s) * ‖x‖ ^ 2)
      (fun s h _ ↦ by simp [h]) hg ζ
  have hae_ip : (fun s ↦ (g s : ℂ) * ⟪ζ s, η s⟫_ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ (g s : ℂ) * ⟪ζ s, f s⟫_ℂ := by
    have hpos := pastHistoryPrimitive_ae_eq_posSet hg ζ
    rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_pastHistoryPosSet hg).measurableSet] at hpos
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hpos] with s hp hs
    by_cases hgs : 0 < g s
    · rw [hp (mem_pastHistoryPosSet_iff.mpr ⟨hs, hgs⟩)]
    · rw [eq_zero_of_notMem_pastHistoryPosSet hg hs
        (fun h ↦ hgs (mem_pastHistoryPosSet_iff.mp h).2)]
      simp
  have hre_lhs : RCLike.re ⟪ζ, η⟫_ℂ = ∫ s in Ioi (0 : ℝ), g s * RCLike.re ⟪ζ s, f s⟫_ℂ := by
    rw [inner_eq_integral_pastHistorySpace hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi,
      ← integral_re (integrableOn_mul_inner_pastHistorySpace
        hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi ζ η)]
    refine integral_congr_ae (hae_ip.mono fun s hs ↦ ?_)
    dsimp only [RCLike.re_eq_complex_re]
    rw [show (g s : ℂ) * ⟪ζ s, η s⟫_ℂ = (g s : ℂ) * ⟪ζ s, f s⟫_ℂ from hs,
      Complex.re_ofReal_mul]
  rw [integral_congr_ae hae_nd, hre_lhs]
  rcases (pastHistoryPosSet g).eq_empty_or_nonempty with hemp | hne
  · have hf0 : ∀ s, f s = 0 := fun s ↦ pastHistoryRawPrimitive_eq_of_notMem g ζ (by simp [hemp])
    simp [hf0]
  · obtain ⟨b, hb_mem, hb_lim⟩ := exists_seq_tendsto_pastHistoryLimitFilter hg hne
    have hcov : AECover (volume.restrict (pastHistoryPosSet g)) atTop (fun n ↦ Ioc 0 (b n)) :=
      (aecover_pastHistoryPosSet_limitFilter hg hne).comp_tendsto hb_lim
    have h_res : ∀ n, (volume.restrict (pastHistoryPosSet g)).restrict (Ioc 0 (b n)) =
        volume.restrict (Ioc 0 (b n)) := fun n ↦
      Measure.restrict_restrict_of_subset
        (fun s hs ↦ pastHistoryPosSet_mem_of_le hg (hb_mem n) hs.1 hs.2)
    have hint_nd_pos : IntegrableOn (fun s ↦ (-g' s) * ‖f s‖ ^ 2) (pastHistoryPosSet g) volume :=
      (rawPrimitive_integrable_and_bound hg ζ).2.1.mono_set
        (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1)
    have hint_ip_Ioi : IntegrableOn (fun s ↦ g s * RCLike.re ⟪ζ s, f s⟫_ℂ) (Ioi 0) volume := by
      have h_inner := (integrableOn_mul_inner_pastHistorySpace
        hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi ζ η).re
      refine h_inner.congr (hae_ip.mono fun s hs ↦ ?_)
      dsimp only [RCLike.re_eq_complex_re]
      rw [show (g s : ℂ) * ⟪ζ s, η s⟫_ℂ = (g s : ℂ) * ⟪ζ s, f s⟫_ℂ from hs,
        Complex.re_ofReal_mul]
    have hint_ip_pos :
        IntegrableOn (fun s ↦ g s * RCLike.re ⟪ζ s, f s⟫_ℂ) (pastHistoryPosSet g) volume :=
      hint_ip_Ioi.mono_set (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1)
    have htend_nd : Tendsto (fun n ↦ ∫ s in Ioc 0 (b n), (-g' s) * ‖f s‖ ^ 2) atTop
        (𝓝 (∫ s in Ioi (0 : ℝ), (-g' s) * ‖f s‖ ^ 2)) := by
      have h_eq : ∫ s in Ioi (0 : ℝ), (-g' s) * ‖f s‖ ^ 2 =
          ∫ s in pastHistoryPosSet g, (-g' s) * ‖f s‖ ^ 2 := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1) ?_
        have hder_ae := (ae_restrict_iff' measurableSet_Ioi).mp
          (ae_pastHistoryPosSet_of_deriv_ne_zero hg)
        filter_upwards [hder_ae] with s hs hsdiff
        by_cases hder0 : g' s = 0
        · simp [hder0]
        · exact False.elim (hsdiff.2 (hs hsdiff.1 hder0))
      rw [h_eq]
      refine (hcov.integral_tendsto_of_countably_generated hint_nd_pos).congr fun n ↦ ?_
      rw [h_res n]
    have htend_ip : Tendsto (fun n ↦ 2 * ∫ s in Ioc 0 (b n), g s * RCLike.re ⟪ζ s, f s⟫_ℂ) atTop
        (𝓝 (2 * ∫ s in Ioi (0 : ℝ), g s * RCLike.re ⟪ζ s, f s⟫_ℂ)) := by
      have h_eq : ∫ s in Ioi (0 : ℝ), g s * RCLike.re ⟪ζ s, f s⟫_ℂ =
          ∫ s in pastHistoryPosSet g, g s * RCLike.re ⟪ζ s, f s⟫_ℂ :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1)
          fun s hs ↦ by rw [eq_zero_of_notMem_pastHistoryPosSet hg hs.1 hs.2, zero_mul]
      rw [h_eq]
      refine ((hcov.integral_tendsto_of_countably_generated hint_ip_pos).congr fun n ↦ ?_).const_mul
        2
      rw [h_res n]
    have htend_gb : Tendsto (fun n ↦ g (b n) * ‖f (b n)‖ ^ 2) atTop (𝓝 0) :=
      (tendsto_mul_norm_sq_rawPrimitive_zero hg hne ζ).comp hb_lim
    have heq_lim : ∫ s in Ioi (0 : ℝ), (-g' s) * ‖f s‖ ^ 2 =
        2 * ∫ s in Ioi (0 : ℝ), g s * RCLike.re ⟪ζ s, f s⟫_ℂ := by
      have h_sum := htend_gb.add htend_nd
      rw [zero_add] at h_sum
      exact tendsto_nhds_unique_of_eventuallyEq h_sum htend_ip
        (Eventually.of_forall fun n ↦ ibp_pastHistoryRawPrimitive_Ioc hg ζ (hb_mem n))
    linarith

/-- Lower coercivity bound
`(κ₁ / 2) * ‖pastHistoryPrimitive hg ζ‖ ^ 2 ≤ (⟪ζ, pastHistoryPrimitive hg ζ⟫_ℂ).re`. -/
theorem le_re_inner_self_pastHistoryPrimitive (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] (ζ : PastHistorySpace g H) :
    (κ₁ / 2) * ‖pastHistoryPrimitive hg ζ‖ ^ 2 ≤
      RCLike.re ⟪ζ, pastHistoryPrimitive hg ζ⟫_ℂ := by
  let η := pastHistoryPrimitive hg ζ
  rw [re_inner_self_pastHistoryPrimitive hg ζ,
    norm_sq_eq_integral_pastHistorySpace hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi]
  calc
    (κ₁ / 2) * ∫ s in Ioi (0 : ℝ), g s * ‖η s‖ ^ 2
      = (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (κ₁ * g s) * ‖η s‖ ^ 2 := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        ring
    _ ≤ (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (-g' s) * ‖η s‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hk_base : IntegrableOn (fun s ↦ κ₁ * (g s * ‖η s‖ ^ 2)) (Ioi 0) volume :=
          (integrableOn_mul_norm_sq_pastHistorySpace
            hg.aestronglyMeasurable_Ioi hg.ae_nonneg_Ioi η).const_mul κ₁
        have hk_int : IntegrableOn (fun s ↦ (κ₁ * g s) * ‖η s‖ ^ 2) (Ioi 0) volume :=
          hk_base.congr_fun (fun s _ ↦ by ring) measurableSet_Ioi
        refine setIntegral_mono_on hk_int
          (integrableOn_neg_deriv_mul_norm_sq_pastHistoryPrimitive hg ζ) measurableSet_Ioi
          fun s hs ↦ mul_le_mul_of_nonneg_right (by linarith [hg.deriv_le s hs]) (sq_nonneg _)

private lemma aestronglyMeasurable_neg_deriv_mul_inner
    (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H]
    (v : H) (ζ : PastHistorySpace g H) :
    AEStronglyMeasurable (fun s ↦ ((-g' s : ℝ) : ℂ) * ⟪v, (pastHistoryPrimitive hg ζ) s⟫_ℂ)
      (volume.restrict (Ioi 0)) := by
  let f := pastHistoryRawPrimitive g ζ
  have hm_raw : AEStronglyMeasurable (fun s ↦ ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ)
      (volume.restrict (Ioi 0)) := by
    have hnd : AEStronglyMeasurable (fun s ↦ ((-g' s : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
      (Complex.continuous_ofReal.comp_continuousOn hg.continuousOn_deriv.neg).aestronglyMeasurable
        measurableSet_Ioi
    have hf_m : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
      (aestronglyMeasurable_pastHistoryRawPrimitive hg ζ).mono_measure Measure.restrict_le_self
    exact hnd.mul (aestronglyMeasurable_const.inner hf_m)
  refine hm_raw.congr (ae_neg_deriv_pastHistoryPrimitive_eq
    (fun s x ↦ ((-g' s : ℝ) : ℂ) * ⟪v, x⟫_ℂ) (fun s h _ ↦ by simp [h]) hg ζ).symm

private lemma aestronglyMeasurable_sqrt_neg_deriv_mul_norm
    (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H] (ζ : PastHistorySpace g H) :
    AEStronglyMeasurable (fun s ↦ Real.sqrt (-g' s) * ‖(pastHistoryPrimitive hg ζ) s‖)
      (volume.restrict (Ioi 0)) := by
  let f := pastHistoryRawPrimitive g ζ
  have hm_raw : AEStronglyMeasurable (fun s ↦ Real.sqrt (-g' s) * ‖f s‖)
      (volume.restrict (Ioi 0)) := by
    have hnd : AEStronglyMeasurable (fun s ↦ Real.sqrt (-g' s)) (volume.restrict (Ioi 0)) :=
      (Real.continuous_sqrt.comp_continuousOn hg.continuousOn_deriv.neg).aestronglyMeasurable
        measurableSet_Ioi
    have hf_m : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
      (aestronglyMeasurable_pastHistoryRawPrimitive hg ζ).mono_measure Measure.restrict_le_self
    exact hnd.mul hf_m.norm
  refine hm_raw.congr (ae_neg_deriv_pastHistoryPrimitive_eq
    (fun s x ↦ Real.sqrt (-g' s) * ‖x‖) (fun s h _ ↦ by simp [h]) hg ζ).symm

private lemma integrableOn_neg_deriv_mul_inner_pastHistoryPrimitive
    (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H]
    (v : H) (ζ : PastHistorySpace g H) :
    IntegrableOn (fun s ↦ ((-g' s : ℝ) : ℂ) * ⟪v, (pastHistoryPrimitive hg ζ) s⟫_ℂ)
      (Ioi 0) volume := by
  let η := pastHistoryPrimitive hg ζ
  have hdom : IntegrableOn (fun s ↦ (‖v‖ / 2) * ((-g' s) + (-g' s) * ‖η s‖ ^ 2))
      (Ioi 0) volume :=
    (hg.integrableOn_neg_deriv.add
      (integrableOn_neg_deriv_mul_norm_sq_pastHistoryPrimitive hg ζ)).const_mul (‖v‖ / 2)
  refine hdom.mono' (aestronglyMeasurable_neg_deriv_mul_inner hg v ζ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hnd_nn : 0 ≤ -g' s := neg_nonneg.mpr (hg.deriv_nonpos hs)
  calc
    ‖((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ‖ = (-g' s) * ‖⟪v, η s⟫_ℂ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnd_nn]
    _ ≤ (-g' s) * (‖v‖ * ‖η s‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hnd_nn
    _ ≤ (‖v‖ / 2) * ((-g' s) + (-g' s) * ‖η s‖ ^ 2) := by
      have hsq : 2 * ‖η s‖ ≤ 1 + ‖η s‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖η s‖)]
      nlinarith [mul_le_mul_of_nonneg_left hsq hnd_nn, norm_nonneg v]

private lemma absCont_complex_inner {ζ : ℝ → H} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable ζ volume 0 b) (v : H) :
    AbsolutelyContinuousOnInterval (fun s ↦ (⟪v, ∫ τ in (0 : ℝ)..s, ζ τ⟫_ℂ).re) a b ∧
      AbsolutelyContinuousOnInterval (fun s ↦ (⟪v, ∫ τ in (0 : ℝ)..s, ζ τ⟫_ℂ).im) a b := by
  let F : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, ‖ζ τ‖
  have hint_norm : IntervalIntegrable (fun τ ↦ ‖ζ τ‖) volume 0 b := hint.norm
  have hF_ac : AbsolutelyContinuousOnInterval F a b := by
    refine (hint_norm.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by rw [uIcc_of_le (ha.trans hab)]; exact ⟨le_rfl, ha.trans hab⟩)).mono ?_
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha
  have hbound_diff : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖⟪v, ∫ τ in (0 : ℝ)..x, ζ τ⟫_ℂ - ⟪v, ∫ τ in (0 : ℝ)..y, ζ τ⟫_ℂ‖ ≤ ‖v‖ * |F x - F y| := by
    intro x hx y hy
    have h0b_x : uIcc 0 x ⊆ uIcc 0 b := by
      rw [uIcc_of_le (ha.trans hx.1), uIcc_of_le (ha.trans hab)]
      exact Icc_subset_Icc_right hx.2
    have h0b_y : uIcc 0 y ⊆ uIcc 0 b := by
      rw [uIcc_of_le (ha.trans hy.1), uIcc_of_le (ha.trans hab)]
      exact Icc_subset_Icc_right hy.2
    rw [← inner_sub_right, intervalIntegral.integral_interval_sub_left
      (hint.mono_set h0b_x) (hint.mono_set h0b_y)]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
    calc
      ‖∫ τ in y..x, ζ τ‖ ≤ |∫ τ in y..x, ‖ζ τ‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
      _ = |F x - F y| := by
        rw [intervalIntegral.integral_interval_sub_left
          (hint_norm.mono_set h0b_x) (hint_norm.mono_set h0b_y)]
  have h_of_comp : ∀ (π : ℂ → ℝ), (∀ z : ℂ, |π z| ≤ ‖z‖) →
      (∀ z w : ℂ, π z - π w = π (z - w)) →
      AbsolutelyContinuousOnInterval (fun s ↦ π ⟪v, ∫ τ in (0 : ℝ)..s, ζ τ⟫_ℂ) a b := by
    intro π hπ_le hπ_sub
    rw [AbsolutelyContinuousOnInterval]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
      ?_ (by simpa using Tendsto.const_mul ‖v‖ hF_ac)
    rw [eventually_inf_principal]
    filter_upwards with ⟨n, I⟩ hnI
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have h1 : (I i).1 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).1
    have h2 : (I i).2 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).2
    rw [Real.dist_eq, Real.dist_eq, hπ_sub]
    exact (hπ_le _).trans (hbound_diff _ h1 _ h2)
  exact ⟨h_of_comp Complex.re Complex.abs_re_le_norm Complex.sub_re,
    h_of_comp Complex.im Complex.abs_im_le_norm Complex.sub_im⟩

/-- Boundary-pairing identity against constant histories:
`⟪pastHistoryConstCLM hg.integrableOn v, ζ⟫_ℂ` equals
`∫ s in Ioi 0, ((-g' s : ℝ) : ℂ) * ⟪v, (pastHistoryPrimitive hg ζ) s⟫_ℂ`. -/
theorem inner_pastHistoryConstCLM_pastHistoryPrimitive_right
    (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H]
    (v : H) (ζ : PastHistorySpace g H) :
    ⟪pastHistoryConstCLM hg.integrableOn v, ζ⟫_ℂ =
      ∫ s in Ioi (0 : ℝ), ((-g' s : ℝ) : ℂ) * ⟪v, (pastHistoryPrimitive hg ζ) s⟫_ℂ := by
  let f := pastHistoryRawPrimitive g ζ
  let η := pastHistoryPrimitive hg ζ
  have hlhs_eq : ⟪pastHistoryConstCLM hg.integrableOn v, ζ⟫_ℂ =
      ∫ s in Ioi (0 : ℝ), (g s : ℂ) * ⟪v, ζ s⟫_ℂ := by
    rw [inner_pastHistoryConstCLM_left hg.integrableOn hg.ae_nonneg_Ioi,
      pastHistoryIntegralCLM_apply,
      ← integral_inner (integrableOn_smul_pastHistorySpace hg.integrableOn hg.ae_nonneg_Ioi ζ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [← Complex.coe_smul, inner_smul_right]
  have hint_lhs : IntegrableOn (fun s ↦ (g s : ℂ) * ⟪v, ζ s⟫_ℂ) (Ioi 0) volume := by
    have h_inner : IntegrableOn (fun s ↦ ⟪v, g s • ζ s⟫_ℂ) (Ioi 0) volume :=
      (innerSL ℂ v).integrable_comp
        (integrableOn_smul_pastHistorySpace hg.integrableOn hg.ae_nonneg_Ioi ζ)
    refine h_inner.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← Complex.coe_smul, inner_smul_right]
  have hint_rhs := integrableOn_neg_deriv_mul_inner_pastHistoryPrimitive hg v ζ
  rcases (pastHistoryPosSet g).eq_empty_or_nonempty with hemp | hne
  · have h_lhs0 : ∫ s in Ioi (0 : ℝ), (g s : ℂ) * ⟪v, ζ s⟫_ℂ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [eq_zero_of_notMem_pastHistoryPosSet hg hs (by simp [hemp]), Complex.ofReal_zero, zero_mul]
    have h_rhs0 : ∫ s in Ioi (0 : ℝ), ((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (ae_pastHistoryPosSet_of_deriv_ne_zero hg)] with s hs hs0
      by_cases hder0 : g' s = 0
      · simp [hder0]
      · exact False.elim (by simpa [hemp] using hs hs0 hder0)
    rw [hlhs_eq, h_lhs0, h_rhs0]
  · have h_ibp_Ioc : ∀ {b : ℝ}, b ∈ pastHistoryPosSet g →
        ∫ s in Ioc 0 b, (g s : ℂ) * ⟪v, ζ s⟫_ℂ =
          (g b : ℂ) * ⟪v, f b⟫_ℂ +
            ∫ s in Ioc 0 b, ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ := by
      intro b hb
      have hb' := mem_pastHistoryPosSet_iff.mp hb
      let φ : ℝ → ℂ := fun s ↦ ⟪v, ∫ τ in (0 : ℝ)..s, ζ τ⟫_ℂ
      have hint_b : IntervalIntegrable ζ volume 0 b :=
        intervalIntegrable_of_pastHistorySpace hg hb'.1 hb'.2 ζ
      have hφ_cont : ContinuousOn φ (Icc 0 b) := by
        have hcont_int : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, ζ τ) (Icc 0 b) := by
          simpa only [uIcc_of_le hb'.1.le] using
            intervalIntegral.continuousOn_primitive_interval' hint_b (by simp [hb'.1.le])
        exact continuousOn_const.inner hcont_int
      have hint_nd_φ : IntegrableOn (fun s ↦ ((-g' s : ℝ) : ℂ) * φ s) (Ioc 0 b) volume := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.norm
        have hnd_loc : IntegrableOn (fun s ↦ -g' s) (Ioc 0 b) volume :=
          hg.integrableOn_neg_deriv.mono_set Ioc_subset_Ioi_self
        have hm : AEStronglyMeasurable (fun s ↦ ((-g' s : ℝ) : ℂ) * φ s)
            (volume.restrict (Ioc 0 b)) :=
          (Complex.continuous_ofReal.comp_continuousOn
            (hg.continuousOn_deriv.mono Ioc_subset_Ioi_self).neg).aestronglyMeasurable
            measurableSet_Ioc |>.mul ((hφ_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc)
        refine (hnd_loc.mul_const B).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hnd_nn : 0 ≤ -g' s := neg_nonneg.mpr (hg.deriv_nonpos hs.1)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnd_nn]
        exact mul_le_mul_of_nonneg_left (by simpa using hB s (Ioc_subset_Icc_self hs)) hnd_nn
      have h_ab : ∀ a ∈ Ioo 0 b,
          ∫ s in a..b, (g s : ℂ) * ⟪v, ζ s⟫_ℂ =
            (g b : ℂ) * φ b - (g a : ℂ) * φ a +
              ∫ s in a..b, ((-g' s : ℝ) : ℂ) * φ s := by
        intro a ha
        have h_ac_re : AbsolutelyContinuousOnInterval (fun s ↦ g s * (φ s).re) a b :=
          (absCont_kernel_on_Icc hg ha.1 ha.2.le).mul
            (absCont_complex_inner ha.1.le ha.2.le hint_b v).1
        have h_ac_im : AbsolutelyContinuousOnInterval (fun s ↦ g s * (φ s).im) a b :=
          (absCont_kernel_on_Icc hg ha.1 ha.2.le).mul
            (absCont_complex_inner ha.1.le ha.2.le hint_b v).2
        have hftc_re := h_ac_re.integral_deriv_eq_sub
        have hftc_im := h_ac_im.integral_deriv_eq_sub
        have hae_deriv : ∀ᵐ s, s ∈ Ioc a b →
            HasDerivAt (fun t ↦ (g t : ℂ) * φ t)
              ((g' s : ℂ) * φ s + (g s : ℂ) * ⟪v, ζ s⟫_ℂ) s := by
          filter_upwards [hint_b.ae_hasDerivAt_integral] with s hs_f hsI
          have hsI_u : s ∈ uIcc 0 b := by
            rw [uIcc_of_le hb'.1.le]; exact ⟨ha.1.le.trans hsI.1.le, hsI.2⟩
          have hds_f : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, ζ τ) (ζ s) s :=
            hs_f hsI_u 0 (by rw [uIcc_of_le hb'.1.le]; exact ⟨le_rfl, hb'.1.le⟩)
          have hds_φ : HasDerivAt φ ⟪v, ζ s⟫_ℂ s := by
            simpa only [inner_zero_left, add_zero] using (hasDerivAt_const s v).inner ℂ hds_f
          have hds_g : HasDerivAt (fun t ↦ (g t : ℂ)) (g' s : ℂ) s :=
            (hg.hasDerivAt s (ha.1.trans hsI.1)).ofReal_comp
          exact hds_g.mul hds_φ
        have h_re_split :
            ((g b : ℂ) * φ b - (g a : ℂ) * φ a).re =
              ∫ s in a..b, ((g' s : ℂ) * φ s + (g s : ℂ) * ⟪v, ζ s⟫_ℂ).re := by
          rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hftc_re]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hae_deriv] with s hs hsI
          have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
            (hs (uIoc_of_le ha.2.le ▸ hsI))
          have hfn : (fun t ↦ g t * (φ t).re) = Complex.reCLM ∘ fun t ↦ (g t : ℂ) * φ t :=
            funext fun t ↦ by simp
          rw [hfn, hd_re.deriv]
          simp
        have h_im_split :
            ((g b : ℂ) * φ b - (g a : ℂ) * φ a).im =
              ∫ s in a..b, ((g' s : ℂ) * φ s + (g s : ℂ) * ⟪v, ζ s⟫_ℂ).im := by
          rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← hftc_im]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hae_deriv] with s hs hsI
          have hd_im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
            (hs (uIoc_of_le ha.2.le ▸ hsI))
          have hfn : (fun t ↦ g t * (φ t).im) = Complex.imCLM ∘ fun t ↦ (g t : ℂ) * φ t :=
            funext fun t ↦ by simp
          rw [hfn, hd_im.deriv]
          simp
        have h1 : IntervalIntegrable (fun s ↦ (g' s : ℂ) * φ s) volume a b := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
          simpa using (hint_nd_φ.mono_set (Ioc_subset_Ioc_left ha.1.le)).neg
        have h2 : IntervalIntegrable (fun s ↦ (g s : ℂ) * ⟪v, ζ s⟫_ℂ) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).mpr
            (hint_lhs.mono_set ((Ioc_subset_Ioc_left ha.1.le).trans Ioc_subset_Ioi_self))
        have h12 : IntervalIntegrable (fun s ↦ (g' s : ℂ) * φ s + (g s : ℂ) * ⟪v, ζ s⟫_ℂ)
            volume a b := h1.add h2
        have h_int_c : (g b : ℂ) * φ b - (g a : ℂ) * φ a =
            ∫ s in a..b, ((g' s : ℂ) * φ s + (g s : ℂ) * ⟪v, ζ s⟫_ℂ) := by
          apply Complex.ext
          · rw [h_re_split]
            simpa only [Complex.reCLM_apply] using
              Complex.reCLM.intervalIntegral_comp_comm h12
          · rw [h_im_split]
            simpa only [Complex.imCLM_apply] using
              Complex.imCLM.intervalIntegral_comp_comm h12
        rw [intervalIntegral.integral_add h1 h2] at h_int_c
        have h_neg : ∫ s in a..b, ((-g' s : ℝ) : ℂ) * φ s = -∫ s in a..b, (g' s : ℂ) * φ s := by
          have h_eq : (fun s ↦ ((-g' s : ℝ) : ℂ) * φ s) = fun s ↦ -((g' s : ℂ) * φ s) := by
            ext s; simp
          rw [h_eq, intervalIntegral.integral_neg]
        rw [h_neg]
        linear_combination -h_int_c
      have h_lim_lhs := tendsto_nhdsGT_zero_primitive_left hb'.1
        (hint_lhs.mono_set Ioc_subset_Ioi_self)
      have h_ga : Tendsto (fun a ↦ (g a : ℂ) * φ a) (𝓝[>] 0) (𝓝 0) := by
        have hg0 : ContinuousWithinAt (fun a ↦ (g a : ℂ)) (Ioi 0) 0 :=
          Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((hg.continuousOn 0 self_mem_Ici).mono Ioi_subset_Ici_self)
        have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 b] 0 :=
          le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT hb'.1))
        have hφ0 : ContinuousWithinAt φ (Ioi 0) 0 := (hφ_cont 0 ⟨le_rfl, hb'.1.le⟩).mono_left hnhds
        have hval : φ 0 = 0 := by simp [φ]
        simpa [hval] using hg0.tendsto.mul hφ0.tendsto
      have h_lim_rhs := (tendsto_const_nhds (x := (g b : ℂ) * φ b)).sub h_ga |>.add
        (tendsto_nhdsGT_zero_primitive_left hb'.1 hint_nd_φ)
      have heq := tendsto_nhds_unique_of_eventuallyEq h_lim_lhs
        (by simpa only [sub_zero] using h_lim_rhs)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb'.1) h_ab)
      rw [intervalIntegral.integral_of_le hb'.1.le, intervalIntegral.integral_of_le hb'.1.le] at heq
      have hfb : φ b = ⟪v, f b⟫_ℂ := by
        dsimp only [φ, f]; rw [pastHistoryRawPrimitive_eq_of_mem g ζ hb]
      have hc : ∫ s in Ioc 0 b, ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ =
          ∫ s in Ioc 0 b, ((-g' s : ℝ) : ℂ) * φ s :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          dsimp only [φ, f]
          rw [pastHistoryRawPrimitive_eq_integral_of_Icc hg ζ hb (Ioc_subset_Icc_self hs)]
      rw [heq, hfb, hc]
    obtain ⟨b, hb_mem, hb_lim⟩ := exists_seq_tendsto_pastHistoryLimitFilter hg hne
    have hcov : AECover (volume.restrict (pastHistoryPosSet g)) atTop (fun n ↦ Ioc 0 (b n)) :=
      (aecover_pastHistoryPosSet_limitFilter hg hne).comp_tendsto hb_lim
    have h_res : ∀ n, (volume.restrict (pastHistoryPosSet g)).restrict (Ioc 0 (b n)) =
        volume.restrict (Ioc 0 (b n)) := fun n ↦
      Measure.restrict_restrict_of_subset
        (fun s hs ↦ pastHistoryPosSet_mem_of_le hg (hb_mem n) hs.1 hs.2)
    have htend_lhs : Tendsto (fun n ↦ ∫ s in Ioc 0 (b n), (g s : ℂ) * ⟪v, ζ s⟫_ℂ) atTop
        (𝓝 (∫ s in Ioi (0 : ℝ), (g s : ℂ) * ⟪v, ζ s⟫_ℂ)) := by
      have h_eq : ∫ s in Ioi (0 : ℝ), (g s : ℂ) * ⟪v, ζ s⟫_ℂ =
          ∫ s in pastHistoryPosSet g, (g s : ℂ) * ⟪v, ζ s⟫_ℂ :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1)
          fun s hs ↦ by rw [eq_zero_of_notMem_pastHistoryPosSet hg hs.1 hs.2, Complex.ofReal_zero,
            zero_mul]
      rw [h_eq]
      refine (hcov.integral_tendsto_of_countably_generated
        (hint_lhs.mono_set (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1))).congr fun n ↦ ?_
      rw [h_res n]
    have htend_rhs_int : Tendsto (fun n ↦ ∫ s in Ioc 0 (b n), ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ)
        atTop (𝓝 (∫ s in Ioi (0 : ℝ), ((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ)) := by
      have hae_fn :
          (fun s ↦ ((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ) =ᵐ[volume.restrict (pastHistoryPosSet g)]
            fun s ↦ ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ :=
        (pastHistoryPrimitive_ae_eq_posSet hg ζ).mono fun s hs ↦ by
          dsimp only; rw [hs]
      have hae_fn_mem : ∀ᵐ s ∂volume, s ∈ pastHistoryPosSet g →
          ((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ = ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ := by
        rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_pastHistoryPosSet hg).measurableSet]
          at hae_fn
        exact hae_fn
      have h_eq : ∫ s in Ioi (0 : ℝ), ((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ =
          ∫ s in pastHistoryPosSet g, ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ := by
        rw [← setIntegral_congr_ae (isOpen_pastHistoryPosSet hg).measurableSet hae_fn_mem]
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1) ?_
        have hder_ae := (ae_restrict_iff' measurableSet_Ioi).mp
          (ae_pastHistoryPosSet_of_deriv_ne_zero hg)
        filter_upwards [hder_ae] with s hs hsdiff
        by_cases hder0 : g' s = 0
        · simp [hder0]
        · exact False.elim (hsdiff.2 (hs hsdiff.1 hder0))
      rw [h_eq]
      have hint_f_pos :
          IntegrableOn (fun s ↦ ((-g' s : ℝ) : ℂ) * ⟪v, f s⟫_ℂ) (pastHistoryPosSet g) volume :=
        (hint_rhs.mono_set (fun _ h ↦ (mem_pastHistoryPosSet_iff.mp h).1)).congr hae_fn
      refine (hcov.integral_tendsto_of_countably_generated hint_f_pos).congr fun n ↦ ?_
      rw [h_res n]
    have htend_bdry : Tendsto (fun n ↦ (g (b n) : ℂ) * ⟪v, f (b n)⟫_ℂ) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun n ↦ ‖(g (b n) : ℂ) * ⟪v, f (b n)⟫_ℂ‖) atTop (𝓝 0) := by
        have h_prod : Tendsto (fun n ↦ ‖v‖ * (Real.sqrt (g (b n)) *
            Real.sqrt (g (b n) * ‖f (b n)‖ ^ 2))) atTop (𝓝 0) := by
          have hg0 : Tendsto (fun n ↦ Real.sqrt (g (b n))) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Real.sqrt_zero] using
              Real.continuous_sqrt.continuousAt.tendsto.comp
                ((tendsto_zero_pastHistoryLimitFilter hg hne).comp hb_lim)
          have hfn0 : Tendsto (fun n ↦ Real.sqrt (g (b n) * ‖f (b n)‖ ^ 2)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Real.sqrt_zero] using
              Real.continuous_sqrt.continuousAt.tendsto.comp
                ((tendsto_mul_norm_sq_rawPrimitive_zero hg hne ζ).comp hb_lim)
          simpa only [mul_zero] using tendsto_const_nhds.mul (hg0.mul hfn0)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_prod
        have hg_nn : 0 ≤ g (b n) := (mem_pastHistoryPosSet_iff.mp (hb_mem n)).2.le
        calc
          ‖(g (b n) : ℂ) * ⟪v, f (b n)⟫_ℂ‖ = g (b n) * ‖⟪v, f (b n)⟫_ℂ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg_nn]
          _ ≤ g (b n) * (‖v‖ * ‖f (b n)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hg_nn
          _ = (Real.sqrt (g (b n)) * Real.sqrt (g (b n))) * (‖v‖ * ‖f (b n)‖) := by
            rw [Real.mul_self_sqrt hg_nn]
          _ = ‖v‖ * (Real.sqrt (g (b n)) * Real.sqrt (g (b n) * ‖f (b n)‖ ^ 2)) := by
            rw [Real.sqrt_mul hg_nn, Real.sqrt_sq (norm_nonneg _)]
            ring
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    rw [hlhs_eq]
    have h_sum := htend_bdry.add htend_rhs_int
    rw [zero_add] at h_sum
    exact tendsto_nhds_unique_of_eventuallyEq htend_lhs h_sum
      (Eventually.of_forall fun n ↦ h_ibp_Ioc (hb_mem n))

/-- Cauchy--Schwarz boundary-pairing estimate bounding
`‖⟪pastHistoryConstCLM hg.integrableOn v, ζ⟫_ℂ‖` by
`√(g 0) * √(∫ s in Ioi 0, (-g' s) * ‖(pastHistoryPrimitive hg ζ) s‖ ^ 2) * ‖v‖`. -/
theorem norm_inner_pastHistoryConstCLM_le_pastHistoryPrimitive
    (hg : IsExponentialMemoryKernel g g' κ₁) [CompleteSpace H]
    (v : H) (ζ : PastHistorySpace g H) :
    ‖⟪pastHistoryConstCLM hg.integrableOn v, ζ⟫_ℂ‖ ≤
      Real.sqrt (g 0) *
        Real.sqrt (∫ s in Ioi (0 : ℝ), (-g' s) * ‖(pastHistoryPrimitive hg ζ) s‖ ^ 2) * ‖v‖ := by
  let η := pastHistoryPrimitive hg ζ
  rw [inner_pastHistoryConstCLM_pastHistoryPrimitive_right hg v ζ]
  have h1 : ‖∫ s in Ioi (0 : ℝ), ((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ‖ ≤
      ∫ s in Ioi (0 : ℝ), ‖((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ‖ :=
    norm_integral_le_integral_norm _
  have hm_sqrt : AEStronglyMeasurable (fun s ↦ Real.sqrt (-g' s)) (volume.restrict (Ioi 0)) :=
    (Real.continuous_sqrt.comp_continuousOn hg.continuousOn_deriv.neg).aestronglyMeasurable
      measurableSet_Ioi
  have hm_prod := hm_sqrt.mul (aestronglyMeasurable_sqrt_neg_deriv_mul_norm hg ζ)
  have h_prod_int :
      IntegrableOn (fun s ↦ Real.sqrt (-g' s) * (Real.sqrt (-g' s) * ‖η s‖)) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ((-g' s) + (-g' s) * ‖η s‖ ^ 2))
        (Ioi 0) volume :=
      (hg.integrableOn_neg_deriv.add
        (integrableOn_neg_deriv_mul_norm_sq_pastHistoryPrimitive hg ζ)).const_mul (1 / 2)
    refine hdom.mono' hm_prod ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnd_nn : 0 ≤ -g' s := neg_nonneg.mpr (hg.deriv_nonpos hs)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))),
      ← mul_assoc, Real.mul_self_sqrt hnd_nn]
    nlinarith [sq_nonneg (1 - ‖η s‖)]
  have h2 : ∫ s in Ioi (0 : ℝ), ‖((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ‖ ≤
      ‖v‖ * ∫ s in Ioi (0 : ℝ), Real.sqrt (-g' s) * (Real.sqrt (-g' s) * ‖η s‖) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_neg_deriv_mul_inner_pastHistoryPrimitive hg v ζ).norm
      (h_prod_int.const_mul ‖v‖) measurableSet_Ioi fun s hs ↦ ?_
    have hnd_nn : 0 ≤ -g' s := neg_nonneg.mpr (hg.deriv_nonpos hs)
    calc
      ‖((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ‖ = (-g' s) * ‖⟪v, η s⟫_ℂ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnd_nn]
      _ ≤ (-g' s) * (‖v‖ * ‖η s‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hnd_nn
      _ = (Real.sqrt (-g' s) * Real.sqrt (-g' s)) * (‖v‖ * ‖η s‖) := by
        rw [Real.mul_self_sqrt hnd_nn]
      _ = ‖v‖ * (Real.sqrt (-g' s) * (Real.sqrt (-g' s) * ‖η s‖)) := by ring
  have hcs := setIntegral_mul_le_sqrt hm_sqrt (aestronglyMeasurable_sqrt_neg_deriv_mul_norm hg ζ)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (hg.integrableOn_neg_deriv.congr_fun (fun s hs ↦
      (Real.sq_sqrt (neg_nonneg.mpr (hg.deriv_nonpos hs))).symm) measurableSet_Ioi)
    ((integrableOn_neg_deriv_mul_norm_sq_pastHistoryPrimitive hg ζ).congr_fun (fun s hs ↦ by
      rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr (hg.deriv_nonpos hs))]) measurableSet_Ioi)
  have heq1 : ∫ s in Ioi (0 : ℝ), (Real.sqrt (-g' s)) ^ 2 = g 0 := by
    rw [← hg.integral_Ioi_neg_deriv]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      Real.sq_sqrt (neg_nonneg.mpr (hg.deriv_nonpos hs))
  have heq2 : ∫ s in Ioi (0 : ℝ), (Real.sqrt (-g' s) * ‖η s‖) ^ 2 =
      ∫ s in Ioi (0 : ℝ), (-g' s) * ‖η s‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr (hg.deriv_nonpos hs))]
  rw [heq1, heq2] at hcs
  calc
    ‖∫ s in Ioi (0 : ℝ), ((-g' s : ℝ) : ℂ) * ⟪v, η s⟫_ℂ‖
      ≤ ‖v‖ * ∫ s in Ioi (0 : ℝ), Real.sqrt (-g' s) * (Real.sqrt (-g' s) * ‖η s‖) := h1.trans h2
    _ ≤ ‖v‖ * (Real.sqrt (g 0) * Real.sqrt (∫ s in Ioi (0 : ℝ), (-g' s) * ‖η s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
    _ = Real.sqrt (g 0) * Real.sqrt (∫ s in Ioi (0 : ℝ), (-g' s) * ‖η s‖ ^ 2) * ‖v‖ := by ring

end EnergyAndBoundaryPairing

end MeasureTheory
