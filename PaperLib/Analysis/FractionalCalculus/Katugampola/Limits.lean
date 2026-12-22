module

public import PaperLib.Analysis.FractionalCalculus.Katugampola.Basic

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weighted $X_c^p$ Boundedness and Limiting Recovery for Katugampola Integrals

Establishes operator boundedness of left- and right-sided Katugampola fractional integrals on the
weighted spaces $X_c^p(a, b)$ and proves pointwise limiting recovery theorems connecting
Katugampola fractional integrals to Riemann–Liouville ($\rho \to 1$) and Hadamard ($\rho \to 0^+$)
fractional integrals inside `namespace MeasureTheory.Katugampola`:

- Schur-type weighted kernel boundedness on $X_c^p(a, b)$ for $1 \le p \le \infty$, yielding a.e.
  integrability (`ae_katugampolaIntegrable_of_memXcp`, `ae_katugampolaIntegrableRight_of_memXcp`),
  closure in $X_c^p(a, b)$ (`memXcp_katugampolaIntegral`, `memXcp_katugampolaIntegralRight`), and
  extended/real norm bounds (`xcpENorm_katugampolaIntegral_le`, `xcpNorm_katugampolaIntegral_le`,
  `xcpENorm_katugampolaIntegralRight_le`, `xcpNorm_katugampolaIntegralRight_le`) for $0 < a \le b$
  and $c \le \rho$, plus the $a \ge 0$ left-sided Beta-kernel version for $c < \rho$ (`*_of_lt`);
- Pointwise recovery of Riemann–Liouville integrals as $\rho \to 1$ under bare Riemann–Liouville
  integrability (`tendsto_katugampolaIntegral_nhds_one`,
  `tendsto_katugampolaIntegralRight_nhds_one`) and Hadamard integrals as $\rho \to 0^+$ under bare
  Hadamard integrability (`tendsto_katugampolaIntegral_nhdsGT_zero`,
  `tendsto_katugampolaIntegralRight_nhdsGT_zero`), plus continuous-function specializations
  (`*_of_continuousOn`, including $a = 0$ and $x = 0$ for $\rho \to 1$).

## Main declarations

All declarations below reside in `namespace MeasureTheory.Katugampola`:

- `MeasureTheory.Katugampola.ae_katugampolaIntegrable_of_memXcp`,
  `MeasureTheory.Katugampola.memXcp_katugampolaIntegral`,
  `MeasureTheory.Katugampola.xcpENorm_katugampolaIntegral_le`,
  `MeasureTheory.Katugampola.xcpNorm_katugampolaIntegral_le`
- `MeasureTheory.Katugampola.ae_katugampolaIntegrable_of_memXcp_of_lt`,
  `MeasureTheory.Katugampola.memXcp_katugampolaIntegral_of_lt`,
  `MeasureTheory.Katugampola.xcpENorm_katugampolaIntegral_le_of_lt`,
  `MeasureTheory.Katugampola.xcpNorm_katugampolaIntegral_le_of_lt`
- `MeasureTheory.Katugampola.ae_katugampolaIntegrableRight_of_memXcp`,
  `MeasureTheory.Katugampola.memXcp_katugampolaIntegralRight`,
  `MeasureTheory.Katugampola.xcpENorm_katugampolaIntegralRight_le`,
  `MeasureTheory.Katugampola.xcpNorm_katugampolaIntegralRight_le`
- `MeasureTheory.Katugampola.tendsto_katugampolaIntegral_nhds_one`,
  `MeasureTheory.Katugampola.tendsto_katugampolaIntegralRight_nhds_one`,
  `MeasureTheory.Katugampola.tendsto_katugampolaIntegral_nhdsGT_zero`,
  `MeasureTheory.Katugampola.tendsto_katugampolaIntegralRight_nhdsGT_zero`,
  `MeasureTheory.Katugampola.tendsto_katugampolaIntegral_nhds_one_of_continuousOn`,
  `MeasureTheory.Katugampola.tendsto_katugampolaIntegralRight_nhds_one_of_continuousOn`,
  `MeasureTheory.Katugampola.tendsto_katugampolaIntegral_nhdsGT_zero_of_continuousOn`,
  `MeasureTheory.Katugampola.tendsto_katugampolaIntegralRight_nhdsGT_zero_of_continuousOn`

## References

* Peter Olamide Olanipekun, *Fractional Integral Estimates of Hermite-Hadamard type in Global
  Nonpositive Curvature Spaces*, arXiv:2404.09400 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Katugampola

/-! ### Weighted $X_c^p$ Schur Boundedness for Katugampola Operators -/

section XcpBoundedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma schur_xcp_bound {a b c R C : ℝ} {p : ℝ≥0∞} (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hR : 0 ≤ R) (hC : 0 ≤ C) {K : ℝ → ℝ → ℝ} (hK_meas : Measurable (Function.uncurry K))
    (hK_nn : ∀ x t, 0 ≤ K x t)
    (hRow : ∀ᵐ x ∂xcpMeasure a b,
      ∫⁻ t, ENNReal.ofReal (K x t) ∂xcpMeasure a b ≤ ENNReal.ofReal R)
    (hCol : ∀ᵐ t ∂xcpMeasure a b,
      ∫⁻ x, ENNReal.ofReal (K x t) ∂xcpMeasure a b ≤ ENNReal.ofReal C)
    {f Tf : ℝ → E} (hf : MemXcp c p a b f)
    (hTf : ∀ x ∈ Ioo a b,
      (x ^ c) • Tf x = ∫ t, K x t • ((t ^ c) • f t) ∂xcpMeasure a b) :
    (∀ᵐ x ∂volume.restrict (Ioo a b),
      Integrable (fun t ↦ K x t • ((t ^ c) • f t)) (xcpMeasure a b)) ∧
      MemXcp c p a b Tf ∧
      xcpENorm c p a b Tf ≤
        ENNReal.ofReal (R ^ (1 - 1 / p.toReal) * C ^ (1 / p.toReal)) * xcpENorm c p a b f := by
  let ν := xcpMeasure a b
  let g : ℝ → E := fun t ↦ (t ^ c) • f t
  let Ke : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ ENNReal.ofReal (K x t)
  let φ : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t, Ke x t * ‖g t‖ₑ ∂ν
  have hf_m := (memXcp_iff.mp hf).1
  have hf_lt : xcpENorm c p a b f < ⊤ := (memXcp_iff.mp hf).2
  have hg_meas : AEStronglyMeasurable g ν := (aestronglyMeasurable_xcpMeasure_iff ha).mpr hf_m
  have hKe_meas : Measurable (Function.uncurry Ke) :=
    ENNReal.continuous_ofReal.measurable.comp hK_meas
  have hK_prod : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ K z.1 z.2 • g z.2) (ν.prod ν) :=
    hK_meas.aestronglyMeasurable.smul hg_meas.comp_snd
  have h_ae_meas : ∀ᵐ x ∂ν, AEStronglyMeasurable (fun t ↦ K x t • g t) ν := hK_prod.prodMk_left
  have h_int_meas : AEStronglyMeasurable (fun x ↦ ∫ t, K x t • g t ∂ν) ν :=
    hK_prod.integral_prod_right'
  have h_enorm_int : ∀ x, ‖∫ t, K x t • g t ∂ν‖ₑ ≤ φ x := fun x ↦ by
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr_ae ?_)
    filter_upwards with t
    rw [eNorm_smul, Real.eNorm_of_nonneg (hK_nn x t)]
  have h_phi_and_bound :
      (∀ᵐ x ∂ν, φ x < ⊤) ∧
      eLpNorm (fun x ↦ ∫ t, K x t • g t ∂ν) p ν ≤
        ENNReal.ofReal (R ^ (1 - 1 / p.toReal) * C ^ (1 / p.toReal)) * eLpNorm g p ν := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have h_top_const : R ^ (1 - 1 / (⊤ : ℝ≥0∞).toReal) * C ^ (1 / (⊤ : ℝ≥0∞).toReal) = R := by
        simp
      rw [h_top_const]
      have hg_lt' : eLpNorm g ⊤ ν < ⊤ := by simpa [xcpENorm_def] using hf_lt
      have hg_ae : ∀ᵐ t ∂ν, ‖g t‖ₑ ≤ eLpNorm g ⊤ ν := by
        simpa [eLpNorm_exponent_top hg_meas, eLpNormEssSup_eq_essSup_eNorm] using
          ENNReal.ae_le_essSup (fun t ↦ ‖g t‖ₑ)
      have hφ_le : ∀ᵐ x ∂ν, φ x ≤ ENNReal.ofReal R * eLpNorm g ⊤ ν := by
        filter_upwards [hRow] with x hx
        calc φ x = ∫⁻ t, Ke x t * ‖g t‖ₑ ∂ν := rfl
          _ ≤ ∫⁻ t, Ke x t * eLpNorm g ⊤ ν ∂ν := lintegral_mono_ae (hg_ae.mono fun _ ht ↦ by gcongr)
          _ = (∫⁻ t, Ke x t ∂ν) * eLpNorm g ⊤ ν :=
            lintegral_mul_const _ (hKe_meas.comp measurable_prodMk_left)
          _ ≤ ENNReal.ofReal R * eLpNorm g ⊤ ν := by gcongr
      refine ⟨hφ_le.mono fun x hx ↦ hx.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt'),
        ?_⟩
      rw [eLpNorm_exponent_top h_int_meas, eLpNormEssSup_eq_essSup_eNorm]
      exact essSup_le_of_ae_le _ (hφ_le.mono fun x hx ↦ (h_enorm_int x).trans hx)
    · have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hp_ge : 1 ≤ p.toReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
      set r := p.toReal; set a₁ := 1 - 1 / r; set a₂ := 1 / r
      have ha₁ : 0 ≤ a₁ := sub_nonneg.mpr (div_le_one_of_le₀ hp_ge (by positivity))
      have ha₂ : 0 ≤ a₂ := by positivity
      have ha12 : a₁ + a₂ = 1 := by ring
      have har : a₂ * r = 1 := one_div_mul_cancel hp_pos.ne'
      have h_lin_g : ∫⁻ t, ‖g t‖ₑ ^ r ∂ν < ⊤ :=
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top
          (by simpa [xcpENorm_def] using hf_lt)
      have h_holder_x : ∀ᵐ x ∂ν,
          (φ x) ^ r ≤ (ENNReal.ofReal R ^ a₁) ^ r * (∫⁻ t, Ke x t * ‖g t‖ₑ ^ r ∂ν) := by
        filter_upwards [hRow] with x hx
        have hKe_x : AEMeasurable (fun t ↦ Ke x t) ν :=
          (hKe_meas.comp measurable_prodMk_left).aemeasurable
        have h_ho := ENNReal.lintegral_mul_norm_pow_le hKe_x (hKe_x.mul (hg_meas.eNorm.pow_const r))
          ha₁ ha₂ ha12
        dsimp only [Pi.mul_apply] at h_ho
        have h_eq_lhs : φ x = ∫⁻ t, Ke x t ^ a₁ * (Ke x t * ‖g t‖ₑ ^ r) ^ a₂ ∂ν := by
          refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
          rw [ENNReal.mul_rpow_of_nonneg _ _ ha₂, ← mul_assoc,
            ← ENNReal.rpow_add_of_nonneg _ _ ha₁ ha₂, ha12, ENNReal.rpow_one,
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        rw [← h_eq_lhs] at h_ho
        have h_ho' : φ x ≤ ENNReal.ofReal R ^ a₁ * (∫⁻ t, Ke x t * ‖g t‖ₑ ^ r ∂ν) ^ a₂ :=
          h_ho.trans (by gcongr)
        calc (φ x) ^ r
            ≤ (ENNReal.ofReal R ^ a₁ * (∫⁻ t, Ke x t * ‖g t‖ₑ ^ r ∂ν) ^ a₂) ^ r :=
              ENNReal.rpow_le_rpow h_ho' hp_pos.le
          _ = (ENNReal.ofReal R ^ a₁) ^ r * (∫⁻ t, Ke x t * ‖g t‖ₑ ^ r ∂ν) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul, har, ENNReal.rpow_one]
      have h_prod_ae : AEMeasurable (fun z : ℝ × ℝ ↦ Ke z.1 z.2 * ‖g z.2‖ₑ ^ r) (ν.prod ν) :=
        hKe_meas.aemeasurable.mul (hg_meas.comp_snd.eNorm.pow_const r)
      have h_swap : ∫⁻ x, (∫⁻ t, Ke x t * ‖g t‖ₑ ^ r ∂ν) ∂ν =
          ∫⁻ t, (∫⁻ x, Ke x t ∂ν) * ‖g t‖ₑ ^ r ∂ν := by
        rw [lintegral_lintegral_swap h_prod_ae]
        exact lintegral_congr_ae (Eventually.of_forall fun _ ↦
          lintegral_mul_const _ (hKe_meas.comp measurable_prodMk_right))
      have h_int_r : ∫⁻ x, (φ x) ^ r ∂ν ≤
          ((ENNReal.ofReal R ^ a₁) ^ r * ENNReal.ofReal C) * ∫⁻ t, ‖g t‖ₑ ^ r ∂ν := by
        calc ∫⁻ x, (φ x) ^ r ∂ν
            ≤ ∫⁻ x, (ENNReal.ofReal R ^ a₁) ^ r * (∫⁻ t, Ke x t * ‖g t‖ₑ ^ r ∂ν) ∂ν :=
              lintegral_mono_ae h_holder_x
          _ = (ENNReal.ofReal R ^ a₁) ^ r * ∫⁻ x, (∫⁻ t, Ke x t * ‖g t‖ₑ ^ r ∂ν) ∂ν :=
              lintegral_const_mul'' _ h_prod_ae.lintegral_prod_right'
          _ = (ENNReal.ofReal R ^ a₁) ^ r * ∫⁻ t, (∫⁻ x, Ke x t ∂ν) * ‖g t‖ₑ ^ r ∂ν := by
              rw [h_swap]
          _ ≤ (ENNReal.ofReal R ^ a₁) ^ r * ∫⁻ t, ENNReal.ofReal C * ‖g t‖ₑ ^ r ∂ν :=
              mul_le_mul_of_nonneg_left (lintegral_mono_ae (hCol.mono fun _ ht ↦
                mul_le_mul_of_nonneg_right ht bot_le)) bot_le
          _ = ((ENNReal.ofReal R ^ a₁) ^ r * ENNReal.ofReal C) * ∫⁻ t, ‖g t‖ₑ ^ r ∂ν := by
              rw [lintegral_const_mul'' _ (hg_meas.eNorm.pow_const r), mul_assoc]
      have h_int_r_lt : ∫⁻ x, (φ x) ^ r ∂ν < ⊤ := h_int_r.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (ENNReal.rpow_lt_top_of_nonneg
          ha₁ ENNReal.ofReal_lt_top.ne).ne) ENNReal.ofReal_lt_top) h_lin_g)
      have h_phi_meas : AEMeasurable φ ν :=
        (hKe_meas.aemeasurable.mul hg_meas.comp_snd.eNorm).lintegral_prod_right'
      have h_phi_lt : ∀ᵐ x ∂ν, φ x < ⊤ := by
        filter_upwards [ae_lt_top' (h_phi_meas.pow_const r) h_int_r_lt.ne] with x hx
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx; exact hx.ne rfl
      refine ⟨h_phi_lt, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top h_int_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg_meas]
      calc (∫⁻ x, ‖∫ t, K x t • g t ∂ν‖ₑ ^ r ∂ν) ^ (1 / r)
          ≤ (∫⁻ x, (φ x) ^ r ∂ν) ^ (1 / r) := ENNReal.rpow_le_rpow (lintegral_mono fun x ↦
            ENNReal.rpow_le_rpow (h_enorm_int x) hp_pos.le) ha₂
        _ ≤ (((ENNReal.ofReal R ^ a₁) ^ r * ENNReal.ofReal C) * ∫⁻ t, ‖g t‖ₑ ^ r ∂ν) ^ a₂ :=
            ENNReal.rpow_le_rpow h_int_r ha₂
        _ = ENNReal.ofReal (R ^ a₁ * C ^ a₂) * (∫⁻ t, ‖g t‖ₑ ^ r ∂ν) ^ a₂ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ ha₂, ENNReal.mul_rpow_of_nonneg _ _ ha₂,
              ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
              ENNReal.ofReal_mul (Real.rpow_nonneg hR _),
              ENNReal.ofReal_rpow_of_nonneg hR ha₁, ENNReal.ofReal_rpow_of_nonneg hC ha₂]
  have h_ae_int_ν : ∀ᵐ x ∂ν, Integrable (fun t ↦ K x t • g t) ν := by
    filter_upwards [h_ae_meas, h_phi_and_bound.1] with x hxm hxf
    refine ⟨hxm, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_congr_ae (Eventually.of_forall fun t ↦ by
      rw [eNorm_smul, Real.eNorm_of_nonneg (hK_nn x t)])).trans_lt hxf
  have h_eq_ae : (fun x ↦ (x ^ c) • Tf x) =ᵐ[ν] fun x ↦ ∫ t, K x t • g t ∂ν := by
    filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le
      (ae_restrict_mem measurableSet_Ioo)] with x hx; exact hTf x hx
  have hTf_m : AEStronglyMeasurable Tf (volume.restrict (Ioo a b)) :=
    (aestronglyMeasurable_xcpMeasure_iff ha).mp (h_int_meas.congr h_eq_ae.symm)
  have hTf_bound : xcpENorm c p a b Tf ≤
      ENNReal.ofReal (R ^ (1 - 1 / p.toReal) * C ^ (1 / p.toReal)) * xcpENorm c p a b f := by
    rw [xcpENorm_def, xcpENorm_def, eLpNorm_congr_ae h_eq_ae]; exact h_phi_and_bound.2
  exact ⟨(ae_xcpMeasure_iff ha).mp h_ae_int_ν,
    memXcp_iff.mpr ⟨hTf_m, hTf_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)⟩,
    hTf_bound⟩

private lemma lintegral_xcpMeasure_ofReal_eq {a b : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ)
    (hg : Measurable g) :
    ∫⁻ t, ENNReal.ofReal (g t) ∂xcpMeasure a b = ∫⁻ t in Ioo a b, ENNReal.ofReal (t⁻¹ * g t) := by
  have hmeas_d : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) (volume.restrict (Ioo a b)) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_inv).aemeasurable
  rw [xcpMeasure_def, lintegral_withDensity_eq_lintegral_mul₀' (f := fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
    (g := fun t ↦ ENNReal.ofReal (g t)) hmeas_d hg.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Pi.mul_apply, ENNReal.ofReal_mul (inv_nonneg.mpr (ha.trans_lt ht.1).le)]

private lemma lintegral_Ioo_ite_eq {a b : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hs_sub : s ⊆ Ioo a b) (K g : ℝ → ℝ) (h_mem : ∀ t ∈ s, t⁻¹ * K t = g t)
    (h_not : ∀ t ∈ Ioo a b, t ∉ s → K t = 0) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (t⁻¹ * K t) = ∫⁻ t in s, ENNReal.ofReal (g t) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hs]
  refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht_s : t ∈ s
  · rw [Set.indicator_of_mem (hs_sub ht_s), Set.indicator_of_mem ht_s, h_mem t ht_s]
  · by_cases ht_ab : t ∈ Ioo a b
    · rw [Set.indicator_of_mem ht_ab, Set.indicator_of_notMem ht_s, h_not t ht_ab ht_s,
        mul_zero, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem ht_ab, Set.indicator_of_notMem ht_s]

private lemma lintegral_ofReal_const_mul {s : Set ℝ} {M : ℝ} (hM : 0 ≤ M) (k : ℝ → ℝ)
    (hk : AEMeasurable (fun t ↦ ENNReal.ofReal (k t)) (volume.restrict s)) :
    ∫⁻ t in s, ENNReal.ofReal (M * k t) = ENNReal.ofReal M * ∫⁻ t in s, ENNReal.ofReal (k t) := by
  rw [← lintegral_const_mul'' _ hk]
  exact lintegral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [ENNReal.ofReal_mul hM])

private lemma ofReal_mul_katugampola_le_left {ρ α a x b M : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hα : 0 ≤ α) (hax : a ≤ x) (hxb : x ≤ b) (hx_pos : 0 ≤ x) (ha : 0 ≤ a) :
    ENNReal.ofReal M * ENNReal.ofReal ((x ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ≤
      ENNReal.ofReal (M * ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) := by
  rw [← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM)
  have hsub : x ^ ρ - a ^ ρ ≤ b ^ ρ - a ^ ρ := sub_le_sub_right (Real.rpow_le_rpow hx_pos hxb hρ) _
  have hnn : 0 ≤ x ^ ρ - a ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow ha hax hρ)
  gcongr

private lemma ofReal_mul_katugampola_le_right {ρ α a x b M : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hα : 0 ≤ α) (hax : a ≤ x) (hxb : x ≤ b) (hx_pos : 0 ≤ x) (ha : 0 ≤ a) :
    ENNReal.ofReal M * ENNReal.ofReal ((b ^ ρ - x ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ≤
      ENNReal.ofReal (M * ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) := by
  rw [← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM)
  have hsub : b ^ ρ - x ^ ρ ≤ b ^ ρ - a ^ ρ := sub_le_sub_left (Real.rpow_le_rpow ha hax hρ) _
  have hnn : 0 ≤ b ^ ρ - x ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow hx_pos hxb hρ)
  gcongr

private lemma katugampola_const_nonneg {ρ α a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a ≤ b) : 0 ≤ (b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)) := by
  have hsub : 0 ≤ b ^ ρ - a ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow ha hab hρ.le)
  have hpow : 0 ≤ (b ^ ρ - a ^ ρ) ^ α := Real.rpow_nonneg hsub α
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma lintegral_katugampola_const_left {ρ α p q : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫⁻ t in Ioo p q,
        ENNReal.ofReal (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (q ^ ρ - t ^ ρ) ^ (α - 1)) =
      ENNReal.ofReal ((q ^ ρ - p ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) := by
  have hcont : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc p q) := continuousOn_const
  have hint : IntegrableOn
      (fun t ↦ ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (q ^ ρ - t ^ ρ) ^ (α - 1)) (Ioo p q) := by
    simpa only [smul_eq_mul, mul_one] using
      katugampolaIntegrable_iff.mp (ContinuousOn.katugampolaIntegrable hα hρ hp hcont)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pos : 0 < t := hp.trans_lt ht.1
    have hsub : 0 < q ^ ρ - t ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ht_pos.le ht.2 hρ)
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    positivity)]
  congr 1
  have hconst := katugampolaIntegral_const hρ hα hp hpq (1 : ℝ)
  rw [katugampolaIntegral_def] at hconst
  simpa only [smul_eq_mul, mul_one] using hconst

private lemma lintegral_katugampola_const_right {ρ α p q : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫⁻ t in Ioo p q,
        ENNReal.ofReal (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - p ^ ρ) ^ (α - 1)) =
      ENNReal.ofReal ((q ^ ρ - p ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) := by
  have hcont : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc p q) := continuousOn_const
  have hint : IntegrableOn
      (fun t ↦ ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - p ^ ρ) ^ (α - 1)) (Ioo p q) := by
    simpa only [smul_eq_mul, mul_one] using
      katugampolaIntegrableRight_iff.mp (ContinuousOn.katugampolaIntegrableRight hα hρ hp hcont)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pos : 0 < t := hp.trans_lt ht.1
    have hsub : 0 < t ^ ρ - p ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow hp ht.1 hρ)
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    positivity)]
  congr 1
  have hconst := katugampolaIntegralRight_const hρ hα hp hpq (1 : ℝ)
  rw [katugampolaIntegralRight_def] at hconst
  simpa only [smul_eq_mul, mul_one] using hconst

private lemma rpow_inv_mul_rpow_sub_eq_div_rpow {x t ρ c : ℝ} (hx : 0 < x) (ht : 0 < t) :
    t⁻¹ * (x ^ c * t ^ (ρ - c)) = (x / t) ^ c * t ^ (ρ - 1) := by
  rw [Real.div_rpow hx.le ht.le, Real.rpow_sub ht, Real.rpow_sub_one ht.ne']; ring

private lemma rpow_inv_mul_rpow_sub_eq_div_rpow_col {x t ρ c : ℝ} (hx : 0 < x) (ht : 0 < t) :
    x⁻¹ * (x ^ c * t ^ (ρ - c)) = (x / t) ^ (c - ρ) * x ^ (ρ - 1) := by
  rw [Real.div_rpow hx.le ht.le, Real.rpow_sub hx, Real.rpow_sub ht, Real.rpow_sub_one hx.ne']
  rw [← show t ^ ρ * t ^ (c - ρ) = t ^ c by rw [← Real.rpow_add ht, add_sub_cancel]]
  field_simp [(Real.rpow_pos_of_pos hx ρ).ne', (Real.rpow_pos_of_pos ht ρ).ne',
    (Real.rpow_pos_of_pos ht (c - ρ)).ne', hx.ne']

private lemma rpow_inv_mul_rpow_sub_eq_div_rpow_col_right {x t ρ c : ℝ} (hx : 0 < x) (ht : 0 < t) :
    x⁻¹ * (x ^ c * t ^ (ρ - c)) = (t / x) ^ (ρ - c) * x ^ (ρ - 1) := by
  rw [Real.div_rpow ht.le hx.le, Real.rpow_sub hx, Real.rpow_sub_one hx.ne']
  field_simp [(Real.rpow_pos_of_pos hx c).ne', hx.ne']

private noncomputable def katugampolaLeftKernel (ρ α c a b x t : ℝ) : ℝ :=
  if t ∈ Ioo a b ∧ x ∈ Ioo a b ∧ t < x then
    ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) * (x ^ ρ - t ^ ρ) ^ (α - 1)
  else 0

private lemma measurable_katugampolaLeftKernel (ρ α c a b : ℝ) :
    Measurable (Function.uncurry (katugampolaLeftKernel ρ α c a b)) := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo a b ∧ z.1 ∈ Ioo a b ∧ z.2 < z.1} :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_lt measurable_snd measurable_fst))
  refine Measurable.ite hs ?_ measurable_const
  exact (((measurable_const.mul (measurable_fst.pow_const c)).mul
    (measurable_snd.pow_const (ρ - c))).mul
    (((measurable_fst.pow_const ρ).sub (measurable_snd.pow_const ρ)).pow_const (α - 1)))

private lemma katugampolaLeftKernel_nonneg {ρ α c a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 ≤ a) (x t : ℝ) : 0 ≤ katugampolaLeftKernel ρ α c a b x t := by
  unfold katugampolaLeftKernel
  split_ifs with h
  · have ht_pos : 0 < t := ha.trans_lt h.1.1
    have hx_pos : 0 < x := ha.trans_lt h.2.1.1
    have hsub : 0 < x ^ ρ - t ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ht_pos.le h.2.2 hρ)
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    positivity
  · exact le_rfl

private lemma katugampolaLeftKernel_indicator_eq {ρ α c a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Ioo a b) (f : ℝ → E) :
    (fun t ↦ t⁻¹ • (katugampolaLeftKernel ρ α c a b x t • ((t ^ c) • f t))) =
      (Ioo a x).indicator (fun t ↦ (x ^ c) • ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
        (x ^ ρ - t ^ ρ) ^ (α - 1)) • f t)) := by
  ext t; by_cases ht : t ∈ Ioo a x
  · have ht_pos : 0 < t := ha.trans_lt ht.1
    rw [Set.indicator_of_mem ht, katugampolaLeftKernel]
    split_ifs with h
    · rw [smul_smul, smul_smul, smul_smul]; congr 1
      calc t⁻¹ * (ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) * (x ^ ρ - t ^ ρ) ^ (α - 1)) *
            t ^ c
          = x ^ c * (ρ ^ (1 - α) / Real.Gamma α * (t⁻¹ * t ^ (ρ - c) * t ^ c) *
              (x ^ ρ - t ^ ρ) ^ (α - 1)) := by ring
        _ = _ := by
            congr 3; rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            congr 1; ring
    · exact absurd ⟨⟨ht.1, ht.2.trans hx.2⟩, hx, ht.2⟩ h
  · rw [Set.indicator_of_notMem ht, katugampolaLeftKernel]
    split_ifs with h
    · exact absurd ⟨h.1.1, h.2.2⟩ ht
    · rw [zero_smul, smul_zero]

private lemma katugampolaLeftKernel_integrable_iff {ρ α c a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Ioo a b) (f : ℝ → E) :
    Integrable (fun t ↦ katugampolaLeftKernel ρ α c a b x t • ((t ^ c) • f t)) (xcpMeasure a b) ↔
      KatugampolaIntegrable ρ α a f x := by
  rw [integrable_xcpMeasure_iff ha, katugampolaIntegrable_iff,
    katugampolaLeftKernel_indicator_eq ha hx f,
    integrableOn_indicator_iff (s := Ioo a x) measurableSet_Ioo.nullMeasurableSet,
    inter_eq_left.mpr (Ioo_subset_Ioo_right hx.2.le)]
  exact integrable_fun_smul_iff (Real.rpow_pos_of_pos (ha.trans_lt hx.1) c).ne' _

private lemma katugampolaLeftKernel_integral_eq {ρ α c a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Ioo a b) (f : ℝ → E) :
    (x ^ c) • katugampolaIntegral ρ α a f x =
      ∫ t, katugampolaLeftKernel ρ α c a b x t • ((t ^ c) • f t) ∂xcpMeasure a b := by
  rw [integral_xcpMeasure_eq ha, katugampolaIntegral_def, ← integral_smul,
    katugampolaLeftKernel_indicator_eq ha hx f,
    setIntegral_indicator (measurableSet_Ioo : MeasurableSet (Ioo a x)),
    inter_eq_right.mpr (Ioo_subset_Ioo_right hx.2.le)]

private lemma katugampolaLeftKernel_col_bound {ρ α c a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 ≤ a) (hc : c ≤ ρ) :
    ∀ᵐ t ∂xcpMeasure a b,
      ∫⁻ x, ENNReal.ofReal (katugampolaLeftKernel ρ α c a b x t) ∂xcpMeasure a b ≤
        ENNReal.ofReal ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) := by
  filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le
    (ae_restrict_mem measurableSet_Ioo)] with t ht
  have ht_pos : 0 < t := ha.trans_lt ht.1
  rw [lintegral_xcpMeasure_ofReal_eq ha (fun x ↦ katugampolaLeftKernel ρ α c a b x t)
    ((measurable_katugampolaLeftKernel ρ α c a b).comp measurable_prodMk_right)]
  calc ∫⁻ x in Ioo a b, ENNReal.ofReal (x⁻¹ * katugampolaLeftKernel ρ α c a b x t)
      = ∫⁻ x in Ioo t b, ENNReal.ofReal ((x / t) ^ (c - ρ) * (ρ ^ (1 - α) / Real.Gamma α *
          x ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1))) := by
        refine lintegral_Ioo_ite_eq measurableSet_Ioo (Ioo_subset_Ioo_left ht.1.le) _ _
          (fun x hx ↦ ?_) (fun x _ hx_tb ↦ ?_)
        · have hx_pos : 0 < x := ht_pos.trans hx.1
          rw [katugampolaLeftKernel]; split_ifs with h
          · rw [show x⁻¹ * (ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) *
              (x ^ ρ - t ^ ρ) ^ (α - 1)) = (x⁻¹ * (x ^ c * t ^ (ρ - c))) *
              (ρ ^ (1 - α) / Real.Gamma α * (x ^ ρ - t ^ ρ) ^ (α - 1)) by ring,
              rpow_inv_mul_rpow_sub_eq_div_rpow_col hx_pos ht_pos]; ring
          · exact absurd ⟨ht, ⟨ht.1.trans hx.1, hx.2⟩, hx.1⟩ h
        · rw [katugampolaLeftKernel]; split_ifs with h
          · exact absurd ⟨h.2.2, h.2.1.2⟩ hx_tb
          · rfl
    _ ≤ ∫⁻ x in Ioo t b, ENNReal.ofReal (ρ ^ (1 - α) / Real.Gamma α * x ^ (ρ - 1) *
          (x ^ ρ - t ^ ρ) ^ (α - 1)) := by
        refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx_pos : 0 < x := ht_pos.trans hx.1
        have hsub : 0 < x ^ ρ - t ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ht_pos.le hx.1 hρ)
        have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
        have hxt_le : (x / t) ^ (c - ρ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div ht_pos).mpr hx.1.le) (sub_nonpos.mpr hc)
        exact ENNReal.ofReal_le_ofReal (by
          simpa using mul_le_mul_of_nonneg_right hxt_le (by positivity :
            0 ≤ ρ ^ (1 - α) / Real.Gamma α * x ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)))
    _ = ENNReal.ofReal ((b ^ ρ - t ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) :=
        lintegral_katugampola_const_right hρ hα ht_pos.le ht.2.le
    _ ≤ ENNReal.ofReal ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) := by
        simpa using ofReal_mul_katugampola_le_right zero_le_one hρ.le hα.le ht.1.le ht.2.le
          ht_pos.le ha

private lemma katugampolaLeftKernel_row_bound_pos {ρ α c a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 < a) :
    ∀ᵐ x ∂xcpMeasure a b,
      ∫⁻ t, ENNReal.ofReal (katugampolaLeftKernel ρ α c a b x t) ∂xcpMeasure a b ≤
        ENNReal.ofReal ((b / a) ^ max c 0 *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) := by
  filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le
    (ae_restrict_mem measurableSet_Ioo)] with x hx
  have hx_pos : 0 < x := ha.trans hx.1
  have hb_nn : 0 ≤ b := (ha.trans hx.1).le.trans hx.2.le
  rw [lintegral_xcpMeasure_ofReal_eq ha.le (fun t ↦ katugampolaLeftKernel ρ α c a b x t)
    ((measurable_katugampolaLeftKernel ρ α c a b).comp measurable_prodMk_left)]
  calc ∫⁻ t in Ioo a b, ENNReal.ofReal (t⁻¹ * katugampolaLeftKernel ρ α c a b x t)
      = ∫⁻ t in Ioo a x, ENNReal.ofReal ((x / t) ^ c * (ρ ^ (1 - α) / Real.Gamma α *
          t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1))) := by
        refine lintegral_Ioo_ite_eq measurableSet_Ioo (Ioo_subset_Ioo_right hx.2.le) _ _
          (fun t ht ↦ ?_) (fun t _ ht_ax ↦ ?_)
        · have ht_pos : 0 < t := ha.trans ht.1
          rw [katugampolaLeftKernel]; split_ifs with h
          · rw [show t⁻¹ * (ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) *
              (x ^ ρ - t ^ ρ) ^ (α - 1)) = (t⁻¹ * (x ^ c * t ^ (ρ - c))) *
              (ρ ^ (1 - α) / Real.Gamma α * (x ^ ρ - t ^ ρ) ^ (α - 1)) by ring,
              rpow_inv_mul_rpow_sub_eq_div_rpow hx_pos ht_pos]; ring
          · exact absurd ⟨⟨ht.1, ht.2.trans hx.2⟩, hx, ht.2⟩ h
        · rw [katugampolaLeftKernel]; split_ifs with h
          · exact absurd ⟨h.1.1, h.2.2⟩ ht_ax
          · rfl
    _ ≤ ∫⁻ t in Ioo a x, ENNReal.ofReal ((b / a) ^ max c 0 *
          (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1))) := by
        refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_pos : 0 < t := ha.trans ht.1
        have hsub : 0 < x ^ ρ - t ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ht_pos.le ht.2 hρ)
        have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
        have h_rpow_le : (x / t) ^ c ≤ (b / a) ^ max c 0 := by
          rcases le_total c 0 with hc0 | hc0
          · rw [max_eq_right hc0, Real.rpow_zero]
            exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div ht_pos).mpr ht.2.le) hc0
          · rw [max_eq_left hc0]
            exact Real.rpow_le_rpow (by positivity) (div_le_div₀ hb_nn hx.2.le ha ht.1.le) hc0
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h_rpow_le (by positivity))
    _ = ENNReal.ofReal ((b / a) ^ max c 0) *
          ∫⁻ t in Ioo a x, ENNReal.ofReal (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
            (x ^ ρ - t ^ ρ) ^ (α - 1)) :=
        lintegral_ofReal_const_mul (Real.rpow_nonneg (div_nonneg hb_nn ha.le) _) _ (by fun_prop)
    _ = ENNReal.ofReal ((b / a) ^ max c 0) *
          ENNReal.ofReal ((x ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) := by
        rw [lintegral_katugampola_const_left hρ hα ha.le hx.1.le]
    _ ≤ ENNReal.ofReal ((b / a) ^ max c 0 *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) :=
        ofReal_mul_katugampola_le_left (Real.rpow_nonneg (div_nonneg hb_nn ha.le) _) hρ.le hα.le
          hx.1.le hx.2.le hx_pos.le ha.le

private lemma katugampolaLeftKernel_row_bound_lt {ρ α c a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 ≤ a) (hc : c < ρ) :
    ∀ᵐ x ∂xcpMeasure a b,
      ∫⁻ t, ENNReal.ofReal (katugampolaLeftKernel ρ α c a b x t) ∂xcpMeasure a b ≤
        ENNReal.ofReal (b ^ (ρ * α) * Real.Gamma (1 - c / ρ) /
          (ρ ^ α * Real.Gamma (1 - c / ρ + α))) := by
  filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le
    (ae_restrict_mem measurableSet_Ioo)] with x hx
  have hx_pos : 0 < x := ha.trans_lt hx.1
  rw [lintegral_xcpMeasure_ofReal_eq ha (fun t ↦ katugampolaLeftKernel ρ α c a b x t)
    ((measurable_katugampolaLeftKernel ρ α c a b).comp measurable_prodMk_left)]
  have hint0 : IntegrableOn
      (fun t ↦ (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)) •
        t ^ (-c)) (Ioo 0 x) :=
    katugampolaIntegrable_iff.mp (katugampolaIntegrable_rpow_zero hρ hα (by linarith) hx_pos.le)
  have h_eval : ∫⁻ t in Ioo 0 x,
        ENNReal.ofReal (x ^ c * ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
          (x ^ ρ - t ^ ρ) ^ (α - 1)) * t ^ (-c))) =
      ENNReal.ofReal (x ^ (ρ * α) * Real.Gamma (1 - c / ρ) /
        (ρ ^ α * Real.Gamma (1 - c / ρ + α))) := by
    have hint_mul : IntegrableOn
        (fun t ↦ x ^ c * ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
          (x ^ ρ - t ^ ρ) ^ (α - 1)) * t ^ (-c))) (Ioo 0 x) :=
      (hint0.const_mul (x ^ c)).congr
        (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_assoc])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_mul (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_pos : 0 < t := ht.1
      have hsub : 0 < x ^ ρ - t ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ht_pos.le ht.2 hρ)
      have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα; positivity)]
    congr 1; rw [integral_const_mul]
    have hpow := katugampolaIntegral_rpow_zero hρ hα (by linarith : -ρ < -c) hx_pos
    rw [katugampolaIntegral_def] at hpow; simp only [smul_eq_mul] at hpow; rw [hpow]
    have hxc : x ^ c * x ^ (ρ * α + -c) = x ^ (ρ * α) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc x ^ c * (ρ ^ (-α) * (Real.Gamma (-c / ρ + 1) / Real.Gamma (α + -c / ρ + 1)) *
          x ^ (ρ * α + -c))
        = (x ^ c * x ^ (ρ * α + -c)) * ρ ^ (-α) *
            (Real.Gamma (1 - c / ρ) / Real.Gamma (1 - c / ρ + α)) := by
          rw [show -c / ρ + 1 = 1 - c / ρ by ring, show α + -c / ρ + 1 = 1 - c / ρ + α by ring]
          ring
      _ = x ^ (ρ * α) * Real.Gamma (1 - c / ρ) / (ρ ^ α * Real.Gamma (1 - c / ρ + α)) := by
          rw [hxc, Real.rpow_neg hρ.le]; ring
  calc ∫⁻ t in Ioo a b, ENNReal.ofReal (t⁻¹ * katugampolaLeftKernel ρ α c a b x t)
      = ∫⁻ t in Ioo a x, ENNReal.ofReal (x ^ c * ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
          (x ^ ρ - t ^ ρ) ^ (α - 1)) * t ^ (-c))) := by
        refine lintegral_Ioo_ite_eq measurableSet_Ioo (Ioo_subset_Ioo_right hx.2.le) _ _
          (fun t ht ↦ ?_) (fun t _ ht_ax ↦ ?_)
        · have ht_pos : 0 < t := ha.trans_lt ht.1
          rw [katugampolaLeftKernel]; split_ifs with h
          · have h_t : t⁻¹ * t ^ (ρ - c) = t ^ (ρ - 1) * t ^ (-c) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
              congr 1; ring
            calc t⁻¹ * (ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) *
                  (x ^ ρ - t ^ ρ) ^ (α - 1))
                = ρ ^ (1 - α) / Real.Gamma α * x ^ c * (t⁻¹ * t ^ (ρ - c)) *
                    (x ^ ρ - t ^ ρ) ^ (α - 1) := by ring
              _ = _ := by rw [h_t]; ring
          · exact absurd ⟨⟨ht.1, ht.2.trans hx.2⟩, hx, ht.2⟩ h
        · rw [katugampolaLeftKernel]; split_ifs with h
          · exact absurd ⟨h.1.1, h.2.2⟩ ht_ax
          · rfl
    _ ≤ ∫⁻ t in Ioo 0 x, ENNReal.ofReal (x ^ c * ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
          (x ^ ρ - t ^ ρ) ^ (α - 1)) * t ^ (-c))) := lintegral_mono_set (Ioo_subset_Ioo_left ha)
    _ = ENNReal.ofReal (x ^ (ρ * α) * Real.Gamma (1 - c / ρ) /
          (ρ ^ α * Real.Gamma (1 - c / ρ + α))) := h_eval
    _ ≤ ENNReal.ofReal (b ^ (ρ * α) * Real.Gamma (1 - c / ρ) /
          (ρ ^ α * Real.Gamma (1 - c / ρ + α))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1c : 0 < 1 - c / ρ := sub_pos.mpr ((div_lt_one hρ).mpr hc)
        have hG1 : 0 < Real.Gamma (1 - c / ρ) := Real.Gamma_pos_of_pos h1c
        have hG2 : 0 < Real.Gamma (1 - c / ρ + α) := Real.Gamma_pos_of_pos (by linarith)
        gcongr; exact hx.2.le

private lemma schur_katugampola_left_pos {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b),
      Integrable (fun t ↦ katugampolaLeftKernel ρ α c a b x t • ((t ^ c) • f t))
        (xcpMeasure a b)) ∧
      MemXcp c p a b (katugampolaIntegral ρ α a f) ∧
      xcpENorm c p a b (katugampolaIntegral ρ α a f) ≤
        ENNReal.ofReal (((b / a) ^ max c 0 *
            ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) ^ (1 - 1 / p.toReal) *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ^ (1 / p.toReal)) *
          xcpENorm c p a b f :=
  schur_xcp_bound ha.le hp
    (mul_nonneg (Real.rpow_nonneg (div_nonneg (ha.le.trans hab) ha.le) _)
      (katugampola_const_nonneg hρ hα ha.le hab))
    (katugampola_const_nonneg hρ hα ha.le hab)
    (measurable_katugampolaLeftKernel ρ α c a b) (katugampolaLeftKernel_nonneg hρ hα ha.le)
    (katugampolaLeftKernel_row_bound_pos hρ hα ha)
    (katugampolaLeftKernel_col_bound hρ hα ha.le hc) hf
    (fun _ hx ↦ katugampolaLeftKernel_integral_eq ha.le hx f)

private lemma schur_katugampola_left_lt {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c < ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), Integrable (fun t ↦
      katugampolaLeftKernel ρ α c a b x t • ((t ^ c) • f t)) (xcpMeasure a b)) ∧
      MemXcp c p a b (katugampolaIntegral ρ α a f) ∧
      xcpENorm c p a b (katugampolaIntegral ρ α a f) ≤ ENNReal.ofReal ((b ^ (ρ * α) *
        Real.Gamma (1 - c / ρ) / (ρ ^ α * Real.Gamma (1 - c / ρ + α))) ^ (1 - 1 / p.toReal) *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ^ (1 / p.toReal)) *
          xcpENorm c p a b f := by
  have h1c : 0 < 1 - c / ρ := sub_pos.mpr ((div_lt_one hρ).mpr hc)
  have hG1 : 0 < Real.Gamma (1 - c / ρ) := Real.Gamma_pos_of_pos h1c
  have hG2 : 0 < Real.Gamma (1 - c / ρ + α) := Real.Gamma_pos_of_pos (by linarith)
  have hb : 0 ≤ b := ha.trans hab
  exact schur_xcp_bound ha hp (by positivity) (katugampola_const_nonneg hρ hα ha hab)
    (measurable_katugampolaLeftKernel ρ α c a b) (katugampolaLeftKernel_nonneg hρ hα ha)
    (katugampolaLeftKernel_row_bound_lt hρ hα ha hc)
    (katugampolaLeftKernel_col_bound hρ hα ha hc.le) hf
    (fun _ hx ↦ katugampolaLeftKernel_integral_eq ha hx f)

private lemma xcpNorm_le_of_xcpENorm_le {c a b K : ℝ} {p : ℝ≥0∞} {f Tf : ℝ → E}
    (hK : 0 ≤ K) (hf : MemXcp c p a b f)
    (h : xcpENorm c p a b Tf ≤ ENNReal.ofReal K * xcpENorm c p a b f) :
    xcpNorm c p a b Tf ≤ K * xcpNorm c p a b f := by
  have h_toReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memXcp_iff.mp hf).2.ne) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, ← xcpNorm_def, ← xcpNorm_def] at h_toReal

/-- Left-sided a.e. Katugampola integrability for $f \in X_c^p(a, b)$ ($0 < a \le b$,
$c \le \rho$, $1 \le p$). -/
theorem ae_katugampolaIntegrable_of_memXcp {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrable ρ α a f x := by
  filter_upwards [(schur_katugampola_left_pos ha hab hα hρ hc hp hf).1,
    ae_restrict_mem measurableSet_Ioo] with x hx_int hx
  exact (katugampolaLeftKernel_integrable_iff ha.le hx f).mp hx_int

/-- Closure of $X_c^p(a, b)$ under `katugampolaIntegral` ($0 < a \le b$, $c \le \rho$,
$1 \le p$). -/
theorem memXcp_katugampolaIntegral {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) : MemXcp c p a b (katugampolaIntegral ρ α a f) :=
  (schur_katugampola_left_pos ha hab hα hρ hc hp hf).2.1

/-- Extended $X_c^p$ operator bound for `katugampolaIntegral` ($0 < a \le b$, $c \le \rho$,
$1 \le p$). -/
theorem xcpENorm_katugampolaIntegral_le {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    xcpENorm c p a b (katugampolaIntegral ρ α a f) ≤
      ENNReal.ofReal ((b / a) ^ (max c 0 * (1 - 1 / p.toReal)) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) * xcpENorm c p a b f := by
  refine (schur_katugampola_left_pos ha hab hα hρ hc hp hf).2.2.trans_eq ?_
  congr 2
  have hC_nn := katugampola_const_nonneg hρ hα ha.le hab
  have hba_nn : 0 ≤ b / a := div_nonneg (ha.le.trans hab) ha.le
  set a₁ := 1 - 1 / p.toReal; set a₂ := 1 / p.toReal
  have ha12 : a₁ + a₂ = 1 := by ring
  rw [Real.mul_rpow (Real.rpow_nonneg hba_nn _) hC_nn, ← Real.rpow_mul hba_nn, mul_assoc,
    ← Real.rpow_add' hC_nn (by rw [ha12]; exact one_ne_zero), ha12, Real.rpow_one]

/-- Real $X_c^p$ operator bound for `katugampolaIntegral` ($0 < a \le b$, $c \le \rho$,
$1 \le p$). -/
theorem xcpNorm_katugampolaIntegral_le {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    xcpNorm c p a b (katugampolaIntegral ρ α a f) ≤
      (b / a) ^ (max c 0 * (1 - 1 / p.toReal)) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) * xcpNorm c p a b f :=
  xcpNorm_le_of_xcpENorm_le (mul_nonneg (Real.rpow_nonneg (div_nonneg (ha.le.trans hab) ha.le) _)
    (katugampola_const_nonneg hρ hα ha.le hab)) hf
    (xcpENorm_katugampolaIntegral_le ha hab hα hρ hc hp hf)

/-- Left-sided a.e. Katugampola integrability for $f \in X_c^p(a, b)$ when $0 \le a \le b$
(including $a = 0$), $c < \rho$, and $1 \le p$. -/
theorem ae_katugampolaIntegrable_of_memXcp_of_lt {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c < ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrable ρ α a f x := by
  filter_upwards [(schur_katugampola_left_lt ha hab hα hρ hc hp hf).1,
    ae_restrict_mem measurableSet_Ioo] with x hx_int hx
  exact (katugampolaLeftKernel_integrable_iff ha hx f).mp hx_int

/-- Closure of $X_c^p(a, b)$ under `katugampolaIntegral` when $0 \le a \le b$ (including $a = 0$),
$c < \rho$, and $1 \le p$. -/
theorem memXcp_katugampolaIntegral_of_lt {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c < ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) : MemXcp c p a b (katugampolaIntegral ρ α a f) :=
  (schur_katugampola_left_lt ha hab hα hρ hc hp hf).2.1

/-- Extended $X_c^p$ operator bound for `katugampolaIntegral` when $0 \le a \le b$ (including
$a = 0$), $c < \rho$, and $1 \le p$. -/
theorem xcpENorm_katugampolaIntegral_le_of_lt {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c < ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    xcpENorm c p a b (katugampolaIntegral ρ α a f) ≤
      ENNReal.ofReal ((b ^ (ρ * α) * Real.Gamma (1 - c / ρ) /
        (ρ ^ α * Real.Gamma (1 - c / ρ + α))) ^ (1 - 1 / p.toReal) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ^ (1 / p.toReal)) *
        xcpENorm c p a b f :=
  (schur_katugampola_left_lt ha hab hα hρ hc hp hf).2.2

/-- Real $X_c^p$ operator bound for `katugampolaIntegral` when $0 \le a \le b$ (including $a = 0$),
$c < \rho$, and $1 \le p$. -/
theorem xcpNorm_katugampolaIntegral_le_of_lt {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c < ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    xcpNorm c p a b (katugampolaIntegral ρ α a f) ≤
      (b ^ (ρ * α) * Real.Gamma (1 - c / ρ) /
        (ρ ^ α * Real.Gamma (1 - c / ρ + α))) ^ (1 - 1 / p.toReal) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ^ (1 / p.toReal) *
        xcpNorm c p a b f := by
  have h1c : 0 < 1 - c / ρ := sub_pos.mpr ((div_lt_one hρ).mpr hc)
  have hG1 : 0 < Real.Gamma (1 - c / ρ) := Real.Gamma_pos_of_pos h1c
  have hG2 : 0 < Real.Gamma (1 - c / ρ + α) := Real.Gamma_pos_of_pos (by linarith)
  have hC_nn := katugampola_const_nonneg hρ hα ha hab
  have hb : 0 ≤ b := ha.trans hab
  exact xcpNorm_le_of_xcpENorm_le
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hC_nn _)) hf
    (xcpENorm_katugampolaIntegral_le_of_lt ha hab hα hρ hc hp hf)

private noncomputable def katugampolaRightKernel (ρ α c a b x t : ℝ) : ℝ :=
  if t ∈ Ioo a b ∧ x ∈ Ioo a b ∧ x < t then
    ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) * (t ^ ρ - x ^ ρ) ^ (α - 1)
  else 0

private lemma measurable_katugampolaRightKernel (ρ α c a b : ℝ) :
    Measurable (Function.uncurry (katugampolaRightKernel ρ α c a b)) := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo a b ∧ z.1 ∈ Ioo a b ∧ z.1 < z.2} :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
  refine Measurable.ite hs ?_ measurable_const
  exact (((measurable_const.mul (measurable_fst.pow_const c)).mul
    (measurable_snd.pow_const (ρ - c))).mul
    (((measurable_snd.pow_const ρ).sub (measurable_fst.pow_const ρ)).pow_const (α - 1)))

private lemma katugampolaRightKernel_nonneg {ρ α c a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 ≤ a) (x t : ℝ) : 0 ≤ katugampolaRightKernel ρ α c a b x t := by
  unfold katugampolaRightKernel
  split_ifs with h
  · have hx_pos : 0 < x := ha.trans_lt h.2.1.1
    have ht_pos : 0 < t := ha.trans_lt h.1.1
    have hsub : 0 < t ^ ρ - x ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow hx_pos.le h.2.2 hρ)
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    positivity
  · exact le_rfl

private lemma katugampolaRightKernel_indicator_eq {ρ α c a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Ioo a b) (f : ℝ → E) :
    (fun t ↦ t⁻¹ • (katugampolaRightKernel ρ α c a b x t • ((t ^ c) • f t))) =
      (Ioo x b).indicator (fun t ↦ (x ^ c) • ((ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
        (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t)) := by
  ext t; by_cases ht : t ∈ Ioo x b
  · have ht_pos : 0 < t := (ha.trans_lt hx.1).trans ht.1
    rw [Set.indicator_of_mem ht, katugampolaRightKernel]
    split_ifs with h
    · rw [smul_smul, smul_smul, smul_smul]; congr 1
      calc t⁻¹ * (ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) * (t ^ ρ - x ^ ρ) ^ (α - 1)) *
            t ^ c
          = x ^ c * (ρ ^ (1 - α) / Real.Gamma α * (t⁻¹ * t ^ (ρ - c) * t ^ c) *
              (t ^ ρ - x ^ ρ) ^ (α - 1)) := by ring
        _ = _ := by
            congr 3; rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            congr 1; ring
    · exact absurd ⟨⟨hx.1.trans ht.1, ht.2⟩, hx, ht.1⟩ h
  · rw [Set.indicator_of_notMem ht, katugampolaRightKernel]
    split_ifs with h
    · exact absurd ⟨h.2.2, h.1.2⟩ ht
    · rw [zero_smul, smul_zero]

private lemma katugampolaRightKernel_integrable_iff {ρ α c a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Ioo a b) (f : ℝ → E) :
    Integrable (fun t ↦ katugampolaRightKernel ρ α c a b x t • ((t ^ c) • f t))
        (xcpMeasure a b) ↔ KatugampolaIntegrableRight ρ α b f x := by
  rw [integrable_xcpMeasure_iff ha, katugampolaIntegrableRight_iff,
    katugampolaRightKernel_indicator_eq ha hx f,
    integrableOn_indicator_iff (s := Ioo x b) measurableSet_Ioo.nullMeasurableSet,
    inter_eq_left.mpr (Ioo_subset_Ioo_left hx.1.le)]
  exact integrable_fun_smul_iff (Real.rpow_pos_of_pos (ha.trans_lt hx.1) c).ne' _

private lemma katugampolaRightKernel_integral_eq {ρ α c a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Ioo a b) (f : ℝ → E) :
    (x ^ c) • katugampolaIntegralRight ρ α b f x =
      ∫ t, katugampolaRightKernel ρ α c a b x t • ((t ^ c) • f t) ∂xcpMeasure a b := by
  rw [integral_xcpMeasure_eq ha, katugampolaIntegralRight_def, ← integral_smul,
    katugampolaRightKernel_indicator_eq ha hx f,
    setIntegral_indicator (measurableSet_Ioo : MeasurableSet (Ioo x b)),
    inter_eq_right.mpr (Ioo_subset_Ioo_left hx.1.le)]

private lemma katugampolaRightKernel_row_bound {ρ α c a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 < a) :
    ∀ᵐ x ∂xcpMeasure a b,
      ∫⁻ t, ENNReal.ofReal (katugampolaRightKernel ρ α c a b x t) ∂xcpMeasure a b ≤
        ENNReal.ofReal ((b / a) ^ max (-c) 0 *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) := by
  filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le
    (ae_restrict_mem measurableSet_Ioo)] with x hx
  have hx_pos : 0 < x := ha.trans hx.1
  have hb_nn : 0 ≤ b := (ha.trans hx.1).le.trans hx.2.le
  rw [lintegral_xcpMeasure_ofReal_eq ha.le (fun t ↦ katugampolaRightKernel ρ α c a b x t)
    ((measurable_katugampolaRightKernel ρ α c a b).comp measurable_prodMk_left)]
  calc ∫⁻ t in Ioo a b, ENNReal.ofReal (t⁻¹ * katugampolaRightKernel ρ α c a b x t)
      = ∫⁻ t in Ioo x b, ENNReal.ofReal ((x / t) ^ c * (ρ ^ (1 - α) / Real.Gamma α *
          t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1))) := by
        refine lintegral_Ioo_ite_eq measurableSet_Ioo (Ioo_subset_Ioo_left hx.1.le) _ _
          (fun t ht ↦ ?_) (fun t _ ht_xb ↦ ?_)
        · have ht_pos : 0 < t := hx_pos.trans ht.1
          rw [katugampolaRightKernel]; split_ifs with h
          · rw [show t⁻¹ * (ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) *
              (t ^ ρ - x ^ ρ) ^ (α - 1)) = (t⁻¹ * (x ^ c * t ^ (ρ - c))) *
              (ρ ^ (1 - α) / Real.Gamma α * (t ^ ρ - x ^ ρ) ^ (α - 1)) by ring,
              rpow_inv_mul_rpow_sub_eq_div_rpow hx_pos ht_pos]; ring
          · exact absurd ⟨⟨hx.1.trans ht.1, ht.2⟩, hx, ht.1⟩ h
        · rw [katugampolaRightKernel]; split_ifs with h
          · exact absurd ⟨h.2.2, h.1.2⟩ ht_xb
          · rfl
    _ ≤ ∫⁻ t in Ioo x b, ENNReal.ofReal ((b / a) ^ max (-c) 0 *
          (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1))) := by
        refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_pos : 0 < t := hx_pos.trans ht.1
        have hsub : 0 < t ^ ρ - x ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow hx_pos.le ht.1 hρ)
        have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
        have h_rpow_le : (x / t) ^ c ≤ (b / a) ^ max (-c) 0 := by
          rcases le_total 0 c with hc0 | hc0
          · rw [max_eq_right (neg_nonpos.mpr hc0), Real.rpow_zero]
            exact Real.rpow_le_one (div_nonneg hx_pos.le ht_pos.le)
              ((div_le_one ht_pos).mpr ht.1.le) hc0
          · have hc_neg : 0 ≤ -c := neg_nonneg.mpr hc0
            have h_eq : (x / t) ^ c = (t / x) ^ (-c) := by
              rw [Real.rpow_neg (div_nonneg ht_pos.le hx_pos.le),
                ← Real.inv_rpow (div_nonneg ht_pos.le hx_pos.le), inv_div]
            rw [max_eq_left hc_neg, h_eq]
            exact Real.rpow_le_rpow (by positivity) (div_le_div₀ hb_nn ht.2.le ha hx.1.le) hc_neg
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h_rpow_le (by positivity))
    _ = ENNReal.ofReal ((b / a) ^ max (-c) 0) *
          ∫⁻ t in Ioo x b, ENNReal.ofReal (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) *
            (t ^ ρ - x ^ ρ) ^ (α - 1)) :=
        lintegral_ofReal_const_mul (Real.rpow_nonneg (div_nonneg hb_nn ha.le) _) _ (by fun_prop)
    _ = ENNReal.ofReal ((b / a) ^ max (-c) 0) *
          ENNReal.ofReal ((b ^ ρ - x ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) := by
        rw [lintegral_katugampola_const_right hρ hα hx_pos.le hx.2.le]
    _ ≤ ENNReal.ofReal ((b / a) ^ max (-c) 0 *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) :=
        ofReal_mul_katugampola_le_right (Real.rpow_nonneg (div_nonneg hb_nn ha.le) _) hρ.le hα.le
          hx.1.le hx.2.le hx_pos.le ha.le

private lemma katugampolaRightKernel_col_bound {ρ α c a b : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (ha : 0 < a) (hc : c ≤ ρ) :
    ∀ᵐ t ∂xcpMeasure a b,
      ∫⁻ x, ENNReal.ofReal (katugampolaRightKernel ρ α c a b x t) ∂xcpMeasure a b ≤
        ENNReal.ofReal ((b / a) ^ (ρ - c) *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) := by
  filter_upwards [(xcpMeasure_absolutelyContinuous a b).ae_le
    (ae_restrict_mem measurableSet_Ioo)] with t ht
  have ht_pos : 0 < t := ha.trans ht.1
  have hb_nn : 0 ≤ b := (ha.trans ht.1).le.trans ht.2.le
  rw [lintegral_xcpMeasure_ofReal_eq ha.le (fun x ↦ katugampolaRightKernel ρ α c a b x t)
    ((measurable_katugampolaRightKernel ρ α c a b).comp measurable_prodMk_right)]
  calc ∫⁻ x in Ioo a b, ENNReal.ofReal (x⁻¹ * katugampolaRightKernel ρ α c a b x t)
      = ∫⁻ x in Ioo a t, ENNReal.ofReal ((t / x) ^ (ρ - c) * (ρ ^ (1 - α) / Real.Gamma α *
          x ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1))) := by
        refine lintegral_Ioo_ite_eq measurableSet_Ioo (Ioo_subset_Ioo_right ht.2.le) _ _
          (fun x hx ↦ ?_) (fun x _ hx_at ↦ ?_)
        · have hx_pos : 0 < x := ha.trans hx.1
          rw [katugampolaRightKernel]; split_ifs with h
          · rw [show x⁻¹ * (ρ ^ (1 - α) / Real.Gamma α * x ^ c * t ^ (ρ - c) *
              (t ^ ρ - x ^ ρ) ^ (α - 1)) = (x⁻¹ * (x ^ c * t ^ (ρ - c))) *
              (ρ ^ (1 - α) / Real.Gamma α * (t ^ ρ - x ^ ρ) ^ (α - 1)) by ring,
              rpow_inv_mul_rpow_sub_eq_div_rpow_col_right hx_pos ht_pos]; ring
          · exact absurd ⟨ht, ⟨hx.1, hx.2.trans ht.2⟩, hx.2⟩ h
        · rw [katugampolaRightKernel]; split_ifs with h
          · exact absurd ⟨h.2.1.1, h.2.2⟩ hx_at
          · rfl
    _ ≤ ∫⁻ x in Ioo a t, ENNReal.ofReal ((b / a) ^ (ρ - c) *
          (ρ ^ (1 - α) / Real.Gamma α * x ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1))) := by
        refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx_pos : 0 < x := ha.trans hx.1
        have hsub : 0 < t ^ ρ - x ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow hx_pos.le hx.2 hρ)
        have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
        have h_rpow_le : (t / x) ^ (ρ - c) ≤ (b / a) ^ (ρ - c) :=
          Real.rpow_le_rpow (div_nonneg ht_pos.le hx_pos.le)
            (div_le_div₀ hb_nn ht.2.le ha hx.1.le) (sub_nonneg.mpr hc)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h_rpow_le (by positivity))
    _ = ENNReal.ofReal ((b / a) ^ (ρ - c)) *
          ∫⁻ x in Ioo a t, ENNReal.ofReal (ρ ^ (1 - α) / Real.Gamma α * x ^ (ρ - 1) *
            (t ^ ρ - x ^ ρ) ^ (α - 1)) :=
        lintegral_ofReal_const_mul (Real.rpow_nonneg (div_nonneg hb_nn ha.le) _) _ (by fun_prop)
    _ = ENNReal.ofReal ((b / a) ^ (ρ - c)) *
          ENNReal.ofReal ((t ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) := by
        rw [lintegral_katugampola_const_left hρ hα ha.le ht.1.le]
    _ ≤ ENNReal.ofReal ((b / a) ^ (ρ - c) *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) :=
        ofReal_mul_katugampola_le_left (Real.rpow_nonneg (div_nonneg hb_nn ha.le) _) hρ.le hα.le
          ht.1.le ht.2.le ht_pos.le ha.le

private lemma schur_katugampola_right {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), Integrable (fun t ↦
      katugampolaRightKernel ρ α c a b x t • ((t ^ c) • f t)) (xcpMeasure a b)) ∧
      MemXcp c p a b (katugampolaIntegralRight ρ α b f) ∧
      xcpENorm c p a b (katugampolaIntegralRight ρ α b f) ≤ ENNReal.ofReal (((b / a) ^ max (-c) 0 *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) ^ (1 - 1 / p.toReal) *
          ((b / a) ^ (ρ - c) * ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) ^
            (1 / p.toReal)) * xcpENorm c p a b f :=
  schur_xcp_bound ha.le hp (mul_nonneg (Real.rpow_nonneg (div_nonneg (ha.le.trans hab) ha.le) _)
    (katugampola_const_nonneg hρ hα ha.le hab))
    (mul_nonneg (Real.rpow_nonneg (div_nonneg (ha.le.trans hab) ha.le) _)
      (katugampola_const_nonneg hρ hα ha.le hab))
    (measurable_katugampolaRightKernel ρ α c a b) (katugampolaRightKernel_nonneg hρ hα ha.le)
    (katugampolaRightKernel_row_bound hρ hα ha) (katugampolaRightKernel_col_bound hρ hα ha hc)
    hf (fun _ hx ↦ katugampolaRightKernel_integral_eq ha.le hx f)

/-- Right-sided a.e. Katugampola integrability for $f \in X_c^p(a, b)$ ($0 < a \le b$,
$c \le \rho$, $1 \le p$). -/
theorem ae_katugampolaIntegrableRight_of_memXcp {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrableRight ρ α b f x := by
  filter_upwards [(schur_katugampola_right ha hab hα hρ hc hp hf).1,
    ae_restrict_mem measurableSet_Ioo] with x hx_int hx
  exact (katugampolaRightKernel_integrable_iff ha.le hx f).mp hx_int

/-- Closure of $X_c^p(a, b)$ under `katugampolaIntegralRight` ($0 < a \le b$, $c \le \rho$,
$1 \le p$). -/
theorem memXcp_katugampolaIntegralRight {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) : MemXcp c p a b (katugampolaIntegralRight ρ α b f) :=
  (schur_katugampola_right ha hab hα hρ hc hp hf).2.1

/-- Extended $X_c^p$ operator bound for `katugampolaIntegralRight` ($0 < a \le b$, $c \le \rho$,
$1 \le p$). -/
theorem xcpENorm_katugampolaIntegralRight_le {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    xcpENorm c p a b (katugampolaIntegralRight ρ α b f) ≤
      ENNReal.ofReal ((b / a) ^ (max (-c) 0 * (1 - 1 / p.toReal) + (ρ - c) * (1 / p.toReal)) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1)))) * xcpENorm c p a b f := by
  refine (schur_katugampola_right ha hab hα hρ hc hp hf).2.2.trans_eq ?_
  congr 2
  set C₀ := (b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))
  have hC₀ : 0 ≤ C₀ := katugampola_const_nonneg hρ hα ha.le hab
  have hba_pos : 0 < b / a := div_pos (ha.trans_le hab) ha
  set a₁ := 1 - 1 / p.toReal; set a₂ := 1 / p.toReal
  have ha12 : a₁ + a₂ = 1 := by ring
  rw [Real.mul_rpow (Real.rpow_nonneg hba_pos.le _) hC₀,
    Real.mul_rpow (Real.rpow_nonneg hba_pos.le _) hC₀,
    ← Real.rpow_mul hba_pos.le, ← Real.rpow_mul hba_pos.le]
  calc ((b / a) ^ (max (-c) 0 * a₁) * C₀ ^ a₁) * ((b / a) ^ ((ρ - c) * a₂) * C₀ ^ a₂)
      = ((b / a) ^ (max (-c) 0 * a₁) * (b / a) ^ ((ρ - c) * a₂)) * (C₀ ^ a₁ * C₀ ^ a₂) := by ring
    _ = (b / a) ^ (max (-c) 0 * a₁ + (ρ - c) * a₂) * C₀ := by
        rw [← Real.rpow_add hba_pos, ← Real.rpow_add' hC₀ (by rw [ha12]; exact one_ne_zero), ha12,
          Real.rpow_one]

/-- Real $X_c^p$ operator bound for `katugampolaIntegralRight` ($0 < a \le b$, $c \le \rho$,
$1 \le p$). -/
theorem xcpNorm_katugampolaIntegralRight_le {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    xcpNorm c p a b (katugampolaIntegralRight ρ α b f) ≤
      (b / a) ^ (max (-c) 0 * (1 - 1 / p.toReal) + (ρ - c) * (1 / p.toReal)) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) * xcpNorm c p a b f :=
  xcpNorm_le_of_xcpENorm_le (mul_nonneg (Real.rpow_nonneg (div_nonneg (ha.le.trans hab) ha.le) _)
    (katugampola_const_nonneg hρ hα ha.le hab)) hf
    (xcpENorm_katugampolaIntegralRight_le ha hab hα hρ hc hp hf)

end XcpBoundedness

/-! ### Limiting Recovery Theorems ($\rho \to 1$ and $\rho \to 0^+$) -/

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma rpow_sub_rpow_div_mvt {ρ u v : ℝ} (hρ : ρ ≠ 0) (hu : 0 < u) (huv : u < v) :
    ∃ ξ ∈ Ioo u v, (v ^ ρ - u ^ ρ) / ρ = ξ ^ (ρ - 1) * (v - u) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ ρ) (Icc u v) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hu.trans_le hs.1).ne'
  have hderiv : ∀ s ∈ Ioo u v, HasDerivAt (fun s : ℝ ↦ s ^ ρ) (ρ * s ^ (ρ - 1)) s :=
    fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hu.trans hs.1).ne')
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ ρ)
    (fun s ↦ ρ * s ^ (ρ - 1)) huv hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  have huv_ne : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  field_simp [hρ, huv_ne] at heq ⊢
  linarith

private lemma log_div_mvt {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ η ∈ Ioo u v, Real.log (v / u) = η⁻¹ * (v - u) := by
  have hcont : ContinuousOn Real.log (Icc u v) :=
    continuousOn_id.log fun s hs ↦ (hu.trans_le hs.1).ne'
  have hderiv : ∀ s ∈ Ioo u v, HasDerivAt Real.log s⁻¹ s :=
    fun s hs ↦ Real.hasDerivAt_log (hu.trans hs.1).ne'
  obtain ⟨η, hη, heq⟩ := exists_hasDerivAt_eq_slope Real.log (fun s ↦ s⁻¹) huv hcont hderiv
  refine ⟨η, hη, ?_⟩
  rw [Real.log_div (hu.trans huv).ne' hu.ne']
  have huv_ne : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  field_simp [huv_ne] at heq ⊢
  linarith

private lemma rpow_le_max_of_mem_Icc {u v w p₁ q p₂ : ℝ} (hu : 0 < u) (hw : w ∈ Icc u v)
    (hp₁ : p₁ ≤ q) (hq₂ : q ≤ p₂) (hp₁_le : p₁ ≤ 0) (hp₂_ge : 0 ≤ p₂) :
    w ^ q ≤ max (u ^ p₁) (v ^ p₂) := by
  rcases le_total w 1 with hw1 | hw1
  · exact (Real.rpow_le_rpow_of_exponent_ge (hu.trans_le hw.1) hw1 hp₁).trans
      ((Real.rpow_le_rpow_of_nonpos hu hw.1 hp₁_le).trans (le_max_left _ _))
  · exact (Real.rpow_le_rpow_of_exponent_le hw1 hq₂).trans
      ((Real.rpow_le_rpow (zero_le_one.trans hw1) hw.2 hp₂_ge).trans (le_max_right _ _))

private lemma min_le_rpow_of_mem_Icc {u v w p₁ q p₂ : ℝ} (hu : 0 < u) (hw : w ∈ Icc u v)
    (hp₁ : p₁ ≤ q) (hq₂ : q ≤ p₂) (hp₁_le : p₁ ≤ 0) (hp₂_ge : 0 ≤ p₂) :
    min (u ^ p₂) (v ^ p₁) ≤ w ^ q := by
  rcases le_total w 1 with hw1 | hw1
  · exact ((min_le_left _ _).trans (Real.rpow_le_rpow hu.le hw.1 hp₂_ge)).trans
      (Real.rpow_le_rpow_of_exponent_ge (hu.trans_le hw.1) hw1 hq₂)
  · exact ((min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hw1) hw.2
      hp₁_le)).trans (Real.rpow_le_rpow_of_exponent_le hw1 hp₁)

private lemma katugampola_kernel_rewrite {ρ α t u v : ℝ} (hρ : 0 < ρ) (hu : 0 ≤ u) (huv : u < v) :
    ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (v ^ ρ - u ^ ρ) ^ (α - 1) =
      ((v ^ ρ - u ^ ρ) / ρ) ^ (α - 1) * t ^ (ρ - 1) / Real.Gamma α := by
  have hsub : 0 ≤ v ^ ρ - u ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow hu huv.le hρ.le)
  rw [Real.div_rpow hsub hρ.le, div_eq_mul_inv ((v ^ ρ - u ^ ρ) ^ (α - 1)),
    ← Real.rpow_neg hρ.le, neg_sub]
  ring

private lemma katugampola_mvt_rl_ratio_bound {ρ α t u v w₁ w₂ : ℝ}
    (hρ : 0 < ρ) (hw₁ : 0 < w₁) (ht : t ∈ Icc w₁ w₂) (hu : u ∈ Icc w₁ w₂) (hv : v ∈ Icc w₁ w₂)
    (huv : u < v) {p₁ p₂ : ℝ} (hp₁ : p₁ ≤ ρ - 1) (hp₂ : ρ - 1 ≤ p₂)
    (hp₁_le : p₁ ≤ 0) (hp₂_ge : 0 ≤ p₂) (hα : 0 < α) (y : E) :
    ‖(ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (v ^ ρ - u ^ ρ) ^ (α - 1)) • y‖ ≤
      (max ((min (w₁ ^ p₂) (w₂ ^ p₁)) ^ (α - 1)) ((max (w₁ ^ p₁) (w₂ ^ p₂)) ^ (α - 1)) *
        max (w₁ ^ p₁) (w₂ ^ p₂)) * ‖((v - u) ^ (α - 1) / Real.Gamma α) • y‖ := by
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hu_pos : 0 < u := hw₁.trans_le hu.1
  have ht_pos : 0 < t := hw₁.trans_le ht.1
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  obtain ⟨ξ, hξ, hξ_eq⟩ := rpow_sub_rpow_div_mvt hρ.ne' hu_pos huv
  have hξ_mem : ξ ∈ Icc w₁ w₂ := ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
  have hξ_pos : 0 < ξ := hw₁.trans_le hξ_mem.1
  set m_lo := min (w₁ ^ p₂) (w₂ ^ p₁); set m_hi := max (w₁ ^ p₁) (w₂ ^ p₂)
  have hw₂_pos : 0 < w₂ := hw₁.trans_le (hu.1.trans hu.2)
  have hm_lo_pos : 0 < m_lo := lt_min (Real.rpow_pos_of_pos hw₁ _) (Real.rpow_pos_of_pos hw₂_pos _)
  have hξ_lo : m_lo ≤ ξ ^ (ρ - 1) := min_le_rpow_of_mem_Icc hw₁ hξ_mem hp₁ hp₂ hp₁_le hp₂_ge
  have hξ_hi : ξ ^ (ρ - 1) ≤ m_hi := rpow_le_max_of_mem_Icc hw₁ hξ_mem hp₁ hp₂ hp₁_le hp₂_ge
  have ht_hi : t ^ (ρ - 1) ≤ m_hi := rpow_le_max_of_mem_Icc hw₁ ht hp₁ hp₂ hp₁_le hp₂_ge
  have hξ_pow : (ξ ^ (ρ - 1)) ^ (α - 1) ≤ max (m_lo ^ (α - 1)) (m_hi ^ (α - 1)) := by
    rcases le_total α 1 with hα1 | hα1
    · exact (Real.rpow_le_rpow_of_nonpos hm_lo_pos hξ_lo (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (Real.rpow_nonneg hξ_pos.le _) hξ_hi (by linarith)).trans
        (le_max_right _ _)
  have h1 : 0 ≤ (ξ ^ (ρ - 1)) ^ (α - 1) := Real.rpow_nonneg (Real.rpow_nonneg hξ_pos.le _) _
  have h2 : 0 ≤ t ^ (ρ - 1) := Real.rpow_nonneg ht_pos.le _
  have h3 : 0 ≤ (v - u) ^ (α - 1) := Real.rpow_nonneg hvu_pos.le _
  have h4 : 0 ≤ (v - u) ^ (α - 1) / Real.Gamma α * ‖y‖ := by positivity
  rw [katugampola_kernel_rewrite hρ hu_pos.le huv, hξ_eq,
    Real.mul_rpow (Real.rpow_nonneg hξ_pos.le _) hvu_pos.le,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (ξ ^ (ρ - 1)) ^ (α - 1) * (v - u) ^ (α - 1) * t ^ (ρ - 1) / Real.Gamma α * ‖y‖
      = ((ξ ^ (ρ - 1)) ^ (α - 1) * t ^ (ρ - 1)) * ((v - u) ^ (α - 1) / Real.Gamma α * ‖y‖) := by
        ring
    _ ≤ (max (m_lo ^ (α - 1)) (m_hi ^ (α - 1)) * m_hi) *
          ((v - u) ^ (α - 1) / Real.Gamma α * ‖y‖) := by gcongr

private lemma rl_hadamard_kernel_ratio_le {α t u v w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (ht : t ∈ Icc w₁ w₂) (hu : u ∈ Icc w₁ w₂) (hv : v ∈ Icc w₁ w₂) (huv : u < v)
    (hα : 0 < α) (y : E) :
    ‖((v - u) ^ (α - 1) / Real.Gamma α) • y‖ ≤
      (max (w₁ ^ (α - 1)) (w₂ ^ (α - 1)) * w₂) *
        ‖((Real.log (v / u)) ^ (α - 1) / (Real.Gamma α * t)) • y‖ ∧
    ‖((Real.log (v / u)) ^ (α - 1) / (Real.Gamma α * t)) • y‖ ≤
      (max (w₂⁻¹ ^ (α - 1)) (w₁⁻¹ ^ (α - 1)) * w₁⁻¹) *
        ‖((v - u) ^ (α - 1) / Real.Gamma α) • y‖ := by
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hu_pos : 0 < u := hw₁.trans_le hu.1
  have ht_pos : 0 < t := hw₁.trans_le ht.1
  have hw₂_pos : 0 < w₂ := hw₁.trans_le (hu.1.trans hu.2)
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hlog_pos : 0 < Real.log (v / u) := Real.log_pos ((one_lt_div hu_pos).mpr huv)
  obtain ⟨η, hη, hη_eq⟩ := log_div_mvt hu_pos huv
  have hη_mem : η ∈ Icc w₁ w₂ := ⟨hu.1.trans hη.1.le, hη.2.le.trans hv.2⟩
  have hη_pos : 0 < η := hw₁.trans_le hη_mem.1
  have hvu_eq : v - u = η * Real.log (v / u) := by
    rw [hη_eq, ← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul]
  constructor
  · have hη_pow : η ^ (α - 1) ≤ max (w₁ ^ (α - 1)) (w₂ ^ (α - 1)) := by
      rcases le_total α 1 with hα1 | hα1
      · exact (Real.rpow_le_rpow_of_nonpos hw₁ hη_mem.1 (by linarith)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hη_pos.le hη_mem.2 (by linarith)).trans (le_max_right _ _)
    rw [hvu_eq, Real.mul_rpow hη_pos.le hlog_pos.le, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hRHS_nn : 0 ≤ Real.log (v / u) ^ (α - 1) / (Real.Gamma α * t) * ‖y‖ := by positivity
    calc η ^ (α - 1) * Real.log (v / u) ^ (α - 1) / Real.Gamma α * ‖y‖
        = (η ^ (α - 1) * t) * (Real.log (v / u) ^ (α - 1) / (Real.Gamma α * t) * ‖y‖) := by
          field_simp [ht_pos.ne', hG_pos.ne']
      _ ≤ (max (w₁ ^ (α - 1)) (w₂ ^ (α - 1)) * w₂) *
            (Real.log (v / u) ^ (α - 1) / (Real.Gamma α * t) * ‖y‖) := by
          gcongr; exact ht.2
  · have hη_inv_pow : (η⁻¹) ^ (α - 1) ≤ max (w₂⁻¹ ^ (α - 1)) (w₁⁻¹ ^ (α - 1)) := by
      rcases le_total α 1 with hα1 | hα1
      · exact (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hw₂_pos) (inv_anti₀ hη_pos hη_mem.2)
          (by linarith)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (inv_nonneg.mpr hη_pos.le) (inv_anti₀ hw₁ hη_mem.1)
          (by linarith)).trans (le_max_right _ _)
    rw [hη_eq, Real.mul_rpow (inv_nonneg.mpr hη_pos.le) hvu_pos.le, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hRHS_nn : 0 ≤ (v - u) ^ (α - 1) / Real.Gamma α * ‖y‖ := by positivity
    calc (η⁻¹) ^ (α - 1) * (v - u) ^ (α - 1) / (Real.Gamma α * t) * ‖y‖
        = ((η⁻¹) ^ (α - 1) * t⁻¹) * ((v - u) ^ (α - 1) / Real.Gamma α * ‖y‖) := by
          field_simp [ht_pos.ne', hG_pos.ne']
      _ ≤ (max (w₂⁻¹ ^ (α - 1)) (w₁⁻¹ ^ (α - 1)) * w₁⁻¹) *
            ((v - u) ^ (α - 1) / Real.Gamma α * ‖y‖) := by
          gcongr; exact ht.1

private lemma aestronglyMeasurable_of_smul_pos {s : Set ℝ} (hs : MeasurableSet s)
    {w : ℝ → ℝ} {f : ℝ → E} (hw : ContinuousOn w s) (hw_pos : ∀ t ∈ s, 0 < w t)
    (hm : AEStronglyMeasurable (fun t ↦ w t • f t) (volume.restrict s)) :
    AEStronglyMeasurable f (volume.restrict s) := by
  refine ((hw.inv₀ fun t ht ↦ (hw_pos t ht).ne').aestronglyMeasurable hs |>.smul hm).congr ?_
  filter_upwards [ae_restrict_mem hs] with t ht
  change (w t)⁻¹ • (w t • f t) = f t
  rw [smul_smul, inv_mul_cancel₀ (hw_pos t ht).ne', one_smul]

private lemma continuousOn_rl_left {α a x : ℝ} :
    ContinuousOn (fun t : ℝ ↦ (x - t) ^ (α - 1) / Real.Gamma α) (Ioo a x) :=
  ((continuousOn_const.sub continuousOn_id).rpow_const fun (t : ℝ) (ht : t ∈ Ioo a x) ↦
    Or.inl (sub_pos.mpr ht.2).ne').div_const _

private lemma continuousOn_rl_right {α b x : ℝ} :
    ContinuousOn (fun t : ℝ ↦ (t - x) ^ (α - 1) / Real.Gamma α) (Ioo x b) :=
  ((continuousOn_id.sub continuousOn_const).rpow_const fun (t : ℝ) (ht : t ∈ Ioo x b) ↦
    Or.inl (sub_pos.mpr ht.1).ne').div_const _

private lemma continuousOn_hadamard_left {α a x : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ContinuousOn (fun t : ℝ ↦ Real.log (x / t) ^ (α - 1) / (Real.Gamma α * t)) (Ioo a x) := by
  have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (x / t)) (Ioo a x) :=
    (continuousOn_const.div continuousOn_id
      fun (t : ℝ) (ht : t ∈ Ioo a x) ↦ (ha.trans ht.1).ne').log
      fun (t : ℝ) (ht : t ∈ Ioo a x) ↦ (div_pos (ha.trans (ht.1.trans ht.2)) (ha.trans ht.1)).ne'
  exact (hlog.rpow_const fun (t : ℝ) (ht : t ∈ Ioo a x) ↦
    Or.inl (Real.log_pos ((one_lt_div (ha.trans ht.1)).mpr ht.2)).ne').div
    (continuousOn_const.mul continuousOn_id)
    fun (t : ℝ) (ht : t ∈ Ioo a x) ↦ (mul_pos (Real.Gamma_pos_of_pos hα) (ha.trans ht.1)).ne'

private lemma continuousOn_hadamard_right {α b x : ℝ} (hx : 0 < x) (hα : 0 < α) :
    ContinuousOn (fun t : ℝ ↦ Real.log (t / x) ^ (α - 1) / (Real.Gamma α * t)) (Ioo x b) := by
  have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (t / x)) (Ioo x b) :=
    (continuousOn_id.div continuousOn_const fun (_ : ℝ) (_ : _ ∈ Ioo x b) ↦ hx.ne').log
      fun (t : ℝ) (ht : t ∈ Ioo x b) ↦ (div_pos (hx.trans ht.1) hx).ne'
  exact (hlog.rpow_const fun (t : ℝ) (ht : t ∈ Ioo x b) ↦
    Or.inl (Real.log_pos ((one_lt_div hx).mpr ht.1)).ne').div
    (continuousOn_const.mul continuousOn_id)
    fun (t : ℝ) (ht : t ∈ Ioo x b) ↦ (mul_pos (Real.Gamma_pos_of_pos hα) (hx.trans ht.1)).ne'

private lemma aestronglyMeasurable_katugampola_left_of_aes {ρ α a x : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hf : AEStronglyMeasurable f (volume.restrict (Ioo a x))) :
    AEStronglyMeasurable (fun t ↦
      (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (x ^ ρ - t ^ ρ) ^ (α - 1)) • f t)
      (volume.restrict (Ioo a x)) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Ioo a x) :=
    continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioo a x) ↦ Or.inl (ha.trans_lt ht.1).ne'
  have hpow' : ContinuousOn (fun t : ℝ ↦ t ^ (ρ - 1)) (Ioo a x) :=
    continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioo a x) ↦ Or.inl (ha.trans_lt ht.1).ne'
  have hsub : ContinuousOn (fun t : ℝ ↦ (x ^ ρ - t ^ ρ) ^ (α - 1)) (Ioo a x) :=
    (continuousOn_const.sub hpow).rpow_const fun (t : ℝ) (ht : t ∈ Ioo a x) ↦
      Or.inl (sub_pos.mpr (Real.rpow_lt_rpow (ha.trans_lt ht.1).le ht.2 hρ)).ne'
  exact (((continuousOn_const.mul hpow').mul hsub).aestronglyMeasurable measurableSet_Ioo).smul hf

private lemma aestronglyMeasurable_katugampola_right_of_aes {ρ α b x : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hf : AEStronglyMeasurable f (volume.restrict (Ioo x b))) :
    AEStronglyMeasurable (fun t ↦
      (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (t ^ ρ - x ^ ρ) ^ (α - 1)) • f t)
      (volume.restrict (Ioo x b)) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Ioo x b) :=
    continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioo x b) ↦ Or.inl (hx.trans_lt ht.1).ne'
  have hpow' : ContinuousOn (fun t : ℝ ↦ t ^ (ρ - 1)) (Ioo x b) :=
    continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioo x b) ↦ Or.inl (hx.trans_lt ht.1).ne'
  have hsub : ContinuousOn (fun t : ℝ ↦ (t ^ ρ - x ^ ρ) ^ (α - 1)) (Ioo x b) :=
    (hpow.sub continuousOn_const).rpow_const fun (t : ℝ) (ht : t ∈ Ioo x b) ↦
      Or.inl (sub_pos.mpr (Real.rpow_lt_rpow hx ht.1 hρ)).ne'
  exact (((continuousOn_const.mul hpow').mul hsub).aestronglyMeasurable measurableSet_Ioo).smul hf

/-- On $(a, x)$ ($0 < a < x$), Hadamard and Riemann–Liouville integrability are equivalent. -/
theorem hadamardIntegrable_iff_riemannLiouvilleIntegrable_on_pos {α a x : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hax : a < x) (hα : 0 < α) :
    HadamardIntegrable α a f x ↔ RiemannLiouvilleIntegrable α a f x := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  constructor <;> intro hf
  · have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo
      (continuousOn_hadamard_left ha hα)
      (fun t ht ↦ div_pos (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div (ha.trans ht.1)).mpr
        ht.2)) _) (mul_pos hG (ha.trans ht.1))) (hadamardIntegrable_iff.mp hf).aestronglyMeasurable
    rw [riemannLiouvilleIntegrable_iff]
    refine ((hadamardIntegrable_iff.mp hf).norm.const_mul
      (max (a ^ (α - 1)) (x ^ (α - 1)) * x)).mono'
      ((continuousOn_rl_left.aestronglyMeasurable measurableSet_Ioo).smul haes) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (rl_hadamard_kernel_ratio_le ha (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht)
      ⟨hax.le, le_rfl⟩ ht.2 hα (f t)).1
  · have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo continuousOn_rl_left
      (fun _ ht ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _) hG)
      (riemannLiouvilleIntegrable_iff.mp hf).aestronglyMeasurable
    rw [hadamardIntegrable_iff]
    refine ((riemannLiouvilleIntegrable_iff.mp hf).norm.const_mul
      (max (x⁻¹ ^ (α - 1)) (a⁻¹ ^ (α - 1)) * a⁻¹)).mono'
      (((continuousOn_hadamard_left ha hα).aestronglyMeasurable measurableSet_Ioo).smul haes) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (rl_hadamard_kernel_ratio_le ha (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht)
      ⟨hax.le, le_rfl⟩ ht.2 hα (f t)).2

/-- On $(x, b)$ ($0 < x < b$), right Hadamard and Riemann–Liouville integrability coincide. -/
theorem hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight_on_pos {α b x : ℝ} {f : ℝ → E}
    (hx : 0 < x) (hxb : x < b) (hα : 0 < α) :
    HadamardIntegrableRight α b f x ↔ RiemannLiouvilleIntegrableRight α b f x := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  constructor <;> intro hf
  · have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo
      (continuousOn_hadamard_right hx hα)
      (fun t ht ↦ div_pos (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hx).mpr ht.1)) _)
        (mul_pos hG (hx.trans ht.1))) (hadamardIntegrableRight_iff.mp hf).aestronglyMeasurable
    rw [riemannLiouvilleIntegrableRight_iff]
    refine ((hadamardIntegrableRight_iff.mp hf).norm.const_mul
      (max (x ^ (α - 1)) (b ^ (α - 1)) * b)).mono'
      ((continuousOn_rl_right.aestronglyMeasurable measurableSet_Ioo).smul haes) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (rl_hadamard_kernel_ratio_le hx (Ioo_subset_Icc_self ht) ⟨le_rfl, hxb.le⟩
      (Ioo_subset_Icc_self ht) ht.1 hα (f t)).1
  · have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo continuousOn_rl_right
      (fun _ ht ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _) hG)
      (riemannLiouvilleIntegrableRight_iff.mp hf).aestronglyMeasurable
    rw [hadamardIntegrableRight_iff]
    refine ((riemannLiouvilleIntegrableRight_iff.mp hf).norm.const_mul
      (max (b⁻¹ ^ (α - 1)) (x⁻¹ ^ (α - 1)) * x⁻¹)).mono'
      (((continuousOn_hadamard_right hx hα).aestronglyMeasurable measurableSet_Ioo).smul haes) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (rl_hadamard_kernel_ratio_le hx (Ioo_subset_Icc_self ht) ⟨le_rfl, hxb.le⟩
      (Ioo_subset_Icc_self ht) ht.1 hα (f t)).2

private lemma rpow_slope_tendsto_log_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun ρ : ℝ ↦ (v ^ ρ - u ^ ρ) / ρ) (𝓝[>] 0) (𝓝 (Real.log (v / u))) := by
  have hd (w : ℝ) (hw : 0 < w) : HasDerivAt (fun ρ : ℝ ↦ w ^ ρ) (Real.log w) 0 := by
    rw [show (fun ρ : ℝ ↦ w ^ ρ) = fun ρ ↦ Real.exp (Real.log w * ρ) from
      funext fun ρ ↦ Real.rpow_def_of_pos hw ρ]
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log w)).exp
  have h0 := ((hd v hv).sub (hd u hu)).tendsto_slope_zero_right
  simp only [Pi.sub_apply, zero_add, Real.rpow_zero, sub_self, sub_zero, smul_eq_mul,
    inv_mul_eq_div] at h0
  rwa [Real.log_div hv.ne' hu.ne']

private lemma katugampola_nhdsGT_zero_lim {α t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (huv : u < v)
    (y : E) :
    Tendsto (fun ρ : ℝ ↦
        (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (v ^ ρ - u ^ ρ) ^ (α - 1)) • y)
      (𝓝[>] 0) (𝓝 (((Real.log (v / u)) ^ (α - 1) / (Real.Gamma α * t)) • y)) := by
  have hlog_pos : 0 < Real.log (v / u) := Real.log_pos ((one_lt_div hu).mpr huv)
  have h_rpow_lim : Tendsto (fun ρ : ℝ ↦ ((v ^ ρ - u ^ ρ) / ρ) ^ (α - 1)) (𝓝[>] 0)
      (𝓝 ((Real.log (v / u)) ^ (α - 1))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hlog_pos.ne')).tendsto.comp
      (rpow_slope_tendsto_log_div hu (hu.trans huv))
  have h_t_lim : Tendsto (fun ρ : ℝ ↦ t ^ (ρ - 1)) (𝓝[>] 0) (𝓝 (t ^ (-1 : ℝ))) := by
    have hc : Tendsto (fun ρ : ℝ ↦ t ^ (ρ - 1)) (𝓝[>] 0) (𝓝 (t ^ ((0 : ℝ) - 1))) :=
      (continuousAt_const.rpow ((continuousAt_id (x := (0 : ℝ))).sub
        (continuousAt_const (y := (1 : ℝ)))) (Or.inl ht.ne')).tendsto.mono_left nhdsWithin_le_nhds
    rwa [zero_sub] at hc
  have h_prod := ((h_rpow_lim.mul h_t_lim).div_const (Real.Gamma α)).smul
    (tendsto_const_nhds (x := y))
  have hev : (fun ρ : ℝ ↦
        (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (v ^ ρ - u ^ ρ) ^ (α - 1)) • y) =ᶠ[𝓝[>] 0]
      fun ρ ↦ (((v ^ ρ - u ^ ρ) / ρ) ^ (α - 1) * t ^ (ρ - 1) / Real.Gamma α) • y := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [katugampola_kernel_rewrite hρ hu.le huv]
  simpa [Real.rpow_neg_one, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
    h_prod.congr' hev.symm

private lemma katugampola_nhds_one_lim {α t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (huv : u < v)
    (y : E) :
    Tendsto (fun ρ : ℝ ↦
        (ρ ^ (1 - α) / Real.Gamma α * t ^ (ρ - 1) * (v ^ ρ - u ^ ρ) ^ (α - 1)) • y)
      (𝓝 1) (𝓝 (((v - u) ^ (α - 1) / Real.Gamma α) • y)) := by
  have hc1 : Tendsto (fun ρ : ℝ ↦ ρ ^ (1 - α) / Real.Gamma α) (𝓝 1)
      (𝓝 (1 ^ (1 - α) / Real.Gamma α)) :=
    ((Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).div_const _).tendsto
  have hc2 : Tendsto (fun ρ : ℝ ↦ t ^ (ρ - 1)) (𝓝 1) (𝓝 (t ^ ((1 : ℝ) - 1))) :=
    (continuousAt_const.rpow ((continuousAt_id (x := (1 : ℝ))).sub
      (continuousAt_const (y := (1 : ℝ)))) (Or.inl ht.ne')).tendsto
  have hc3 : Tendsto (fun ρ : ℝ ↦ (v ^ ρ - u ^ ρ) ^ (α - 1)) (𝓝 1)
      (𝓝 ((v ^ (1 : ℝ) - u ^ (1 : ℝ)) ^ (α - 1))) :=
    (ContinuousAt.rpow ((continuousAt_const.rpow (continuousAt_id (x := (1 : ℝ)))
      (Or.inl (hu.trans huv).ne')).sub (continuousAt_const.rpow (continuousAt_id (x := (1 : ℝ)))
      (Or.inl hu.ne'))) continuousAt_const (Or.inl (by simpa using (sub_pos.mpr huv).ne'))).tendsto
  simpa [Real.one_rpow, Real.rpow_zero, Real.rpow_one, div_eq_mul_inv, mul_comm] using
    ((hc1.mul hc2).mul hc3).smul (tendsto_const_nhds (x := y))

/-- Recovery of the left-sided Riemann–Liouville fractional integral as $\rho \to 1$ under bare
Riemann–Liouville integrability: for $0 < a < x$, $\alpha > 0$, and
`RiemannLiouvilleIntegrable α a f x`,
$\lim_{\rho \to 1} ({}^\rho I_{a^+}^\alpha f)(x) = (I_{a^+}^\alpha f)(x)$. -/
theorem tendsto_katugampolaIntegral_nhds_one {α a x : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hax : a < x) (hα : 0 < α) (hf : RiemannLiouvilleIntegrable α a f x) :
    Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝 1)
      (𝓝 (riemannLiouvilleIntegral α a f x)) := by
  simp_rw [katugampolaIntegral_def]; rw [riemannLiouvilleIntegral_def]
  have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo continuousOn_rl_left
    (fun _ ht ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _) (Real.Gamma_pos_of_pos hα))
    (riemannLiouvilleIntegrable_iff.mp hf).aestronglyMeasurable
  have h_nhds : Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  set C := max ((min (a ^ (1 : ℝ)) (x ^ (-1 / 2 : ℝ))) ^ (α - 1))
    ((max (a ^ (-1 / 2 : ℝ)) (x ^ (1 : ℝ))) ^ (α - 1)) * max (a ^ (-1 / 2 : ℝ)) (x ^ (1 : ℝ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ C * ‖((x - t) ^ (α - 1) / Real.Gamma α) • f t‖) ?_ ?_
    ((riemannLiouvilleIntegrable_iff.mp hf).norm.const_mul C) ?_
  · filter_upwards [h_nhds] with ρ hρ
    exact aestronglyMeasurable_katugampola_left_of_aes (by linarith [hρ.1]) ha.le haes
  · filter_upwards [h_nhds] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_mvt_rl_ratio_bound (by linarith [hρ.1]) ha (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self ht) ⟨hax.le, le_rfl⟩ ht.2 (by linarith [hρ.1]) (by linarith [hρ.2])
      (by norm_num) (by norm_num) hα (f t)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_nhds_one_lim (ha.trans ht.1) (ha.trans ht.1) ht.2 (f t)

/-- Recovery of the right-sided Riemann–Liouville fractional integral as $\rho \to 1$ under bare
Riemann–Liouville integrability: for $0 < x < b$, $\alpha > 0$, and
`RiemannLiouvilleIntegrableRight α b f x`,
$\lim_{\rho \to 1} ({}^\rho I_{b^-}^\alpha f)(x) = (I_{b^-}^\alpha f)(x)$. -/
theorem tendsto_katugampolaIntegralRight_nhds_one {α b x : ℝ} {f : ℝ → E}
    (hx : 0 < x) (hxb : x < b) (hα : 0 < α) (hf : RiemannLiouvilleIntegrableRight α b f x) :
    Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝 1)
      (𝓝 (riemannLiouvilleIntegralRight α b f x)) := by
  simp_rw [katugampolaIntegralRight_def]; rw [riemannLiouvilleIntegralRight_def]
  have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo continuousOn_rl_right
    (fun _ ht ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _) (Real.Gamma_pos_of_pos hα))
    (riemannLiouvilleIntegrableRight_iff.mp hf).aestronglyMeasurable
  have h_nhds : Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  set C := max ((min (x ^ (1 : ℝ)) (b ^ (-1 / 2 : ℝ))) ^ (α - 1))
    ((max (x ^ (-1 / 2 : ℝ)) (b ^ (1 : ℝ))) ^ (α - 1)) * max (x ^ (-1 / 2 : ℝ)) (b ^ (1 : ℝ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ C * ‖((t - x) ^ (α - 1) / Real.Gamma α) • f t‖) ?_ ?_
    ((riemannLiouvilleIntegrableRight_iff.mp hf).norm.const_mul C) ?_
  · filter_upwards [h_nhds] with ρ hρ
    exact aestronglyMeasurable_katugampola_right_of_aes (by linarith [hρ.1]) hx.le haes
  · filter_upwards [h_nhds] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_mvt_rl_ratio_bound (by linarith [hρ.1]) hx (Ioo_subset_Icc_self ht)
      ⟨le_rfl, hxb.le⟩ (Ioo_subset_Icc_self ht) ht.1 (by linarith [hρ.1]) (by linarith [hρ.2])
      (by norm_num) (by norm_num) hα (f t)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_nhds_one_lim (hx.trans ht.1) hx ht.1 (f t)

/-- Recovery of the left-sided Hadamard fractional integral as $\rho \to 0^+$ under bare Hadamard
integrability: for $0 < a < x$, $\alpha > 0$, and `HadamardIntegrable α a f x`,
$\lim_{\rho \to 0^+} ({}^\rho I_{a^+}^\alpha f)(x) = (\mathcal{H}_{a^+}^\alpha f)(x)$. -/
theorem tendsto_katugampolaIntegral_nhdsGT_zero {α a x : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hax : a < x) (hα : 0 < α) (hf : HadamardIntegrable α a f x) :
    Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝[>] 0)
      (𝓝 (hadamardIntegral α a f x)) := by
  simp_rw [katugampolaIntegral_def]; rw [hadamardIntegral_def]
  have hrl := (hadamardIntegrable_iff_riemannLiouvilleIntegrable_on_pos ha hax hα).mp hf
  have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo continuousOn_rl_left
    (fun _ ht ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _) (Real.Gamma_pos_of_pos hα))
    (riemannLiouvilleIntegrable_iff.mp hrl).aestronglyMeasurable
  have h_nhds : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  set C := max ((min (a ^ (0 : ℝ)) (x ^ (-1 : ℝ))) ^ (α - 1))
    ((max (a ^ (-1 : ℝ)) (x ^ (0 : ℝ))) ^ (α - 1)) * max (a ^ (-1 : ℝ)) (x ^ (0 : ℝ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ C * ‖((x - t) ^ (α - 1) / Real.Gamma α) • f t‖) ?_ ?_
    ((riemannLiouvilleIntegrable_iff.mp hrl).norm.const_mul C) ?_
  · filter_upwards [h_nhds] with ρ hρ
    exact aestronglyMeasurable_katugampola_left_of_aes hρ.1 ha.le haes
  · filter_upwards [h_nhds] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_mvt_rl_ratio_bound hρ.1 ha (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht)
      ⟨hax.le, le_rfl⟩ ht.2 (by linarith [hρ.1]) (by linarith [hρ.2]) (by norm_num) le_rfl hα (f t)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_nhdsGT_zero_lim (ha.trans ht.1) (ha.trans ht.1) ht.2 (f t)

/-- Recovery of the right-sided Hadamard fractional integral as $\rho \to 0^+$ under bare Hadamard
integrability: for $0 < x < b$, $\alpha > 0$, and `HadamardIntegrableRight α b f x`,
$\lim_{\rho \to 0^+} ({}^\rho I_{b^-}^\alpha f)(x) = (\mathcal{H}_{b^-}^\alpha f)(x)$. -/
theorem tendsto_katugampolaIntegralRight_nhdsGT_zero {α b x : ℝ} {f : ℝ → E}
    (hx : 0 < x) (hxb : x < b) (hα : 0 < α) (hf : HadamardIntegrableRight α b f x) :
    Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝[>] 0)
      (𝓝 (hadamardIntegralRight α b f x)) := by
  simp_rw [katugampolaIntegralRight_def]; rw [hadamardIntegralRight_def]
  have hrl := (hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight_on_pos hx hxb hα).mp hf
  have haes := aestronglyMeasurable_of_smul_pos measurableSet_Ioo continuousOn_rl_right
    (fun _ ht ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _) (Real.Gamma_pos_of_pos hα))
    (riemannLiouvilleIntegrableRight_iff.mp hrl).aestronglyMeasurable
  have h_nhds : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  set C := max ((min (x ^ (0 : ℝ)) (b ^ (-1 : ℝ))) ^ (α - 1))
    ((max (x ^ (-1 : ℝ)) (b ^ (0 : ℝ))) ^ (α - 1)) * max (x ^ (-1 : ℝ)) (b ^ (0 : ℝ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ C * ‖((t - x) ^ (α - 1) / Real.Gamma α) • f t‖) ?_ ?_
    ((riemannLiouvilleIntegrableRight_iff.mp hrl).norm.const_mul C) ?_
  · filter_upwards [h_nhds] with ρ hρ
    exact aestronglyMeasurable_katugampola_right_of_aes hρ.1 hx.le haes
  · filter_upwards [h_nhds] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_mvt_rl_ratio_bound hρ.1 hx (Ioo_subset_Icc_self ht) ⟨le_rfl, hxb.le⟩
      (Ioo_subset_Icc_self ht) ht.1 (by linarith [hρ.1]) (by linarith [hρ.2]) (by norm_num) le_rfl
      hα (f t)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact katugampola_nhdsGT_zero_lim (hx.trans ht.1) hx ht.1 (f t)

/-- Continuous-function specialization of `tendsto_katugampolaIntegral_nhds_one`. -/
theorem tendsto_katugampolaIntegral_nhds_one_of_continuousOn {α a x : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hax : a < x) (hα : 0 < α) (hf : ContinuousOn f (Icc a x)) :
    Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝 1)
      (𝓝 (riemannLiouvilleIntegral α a f x)) :=
  tendsto_katugampolaIntegral_nhds_one ha hax hα (ContinuousOn.riemannLiouvilleIntegrable hα hf)

/-- Continuous-function specialization of `tendsto_katugampolaIntegralRight_nhds_one`. -/
theorem tendsto_katugampolaIntegralRight_nhds_one_of_continuousOn {α b x : ℝ} {f : ℝ → E}
    (hx : 0 < x) (hxb : x < b) (hα : 0 < α) (hf : ContinuousOn f (Icc x b)) :
    Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝 1)
      (𝓝 (riemannLiouvilleIntegralRight α b f x)) :=
  tendsto_katugampolaIntegralRight_nhds_one hx hxb hα
    ((katugampolaIntegrableRight_one_iff α b f x).mp
      (ContinuousOn.katugampolaIntegrableRight hα zero_lt_one hx.le hf))

/-- Continuous-function specialization of `tendsto_katugampolaIntegral_nhdsGT_zero`. -/
theorem tendsto_katugampolaIntegral_nhdsGT_zero_of_continuousOn {α a x : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hax : a < x) (hα : 0 < α) (hf : ContinuousOn f (Icc a x)) :
    Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝[>] 0)
      (𝓝 (hadamardIntegral α a f x)) :=
  tendsto_katugampolaIntegral_nhdsGT_zero ha hax hα (ContinuousOn.hadamardIntegrable hα ha hf)

/-- Continuous-function specialization of `tendsto_katugampolaIntegralRight_nhdsGT_zero`. -/
theorem tendsto_katugampolaIntegralRight_nhdsGT_zero_of_continuousOn {α b x : ℝ} {f : ℝ → E}
    (hx : 0 < x) (hxb : x < b) (hα : 0 < α) (hf : ContinuousOn f (Icc x b)) :
    Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝[>] 0)
      (𝓝 (hadamardIntegralRight α b f x)) :=
  tendsto_katugampolaIntegralRight_nhdsGT_zero hx hxb hα
    (ContinuousOn.hadamardIntegrableRight hα hx hf)

/-- Almost-everywhere limiting recovery for $f \in X_c^p(a, b)$ ($0 < a \le b$, $1 \le p$,
$c \le 1$, $\alpha > 0$): for Lebesgue-almost every $x \in (a, b)$,
`katugampolaIntegral ρ α a f x` converges to `riemannLiouvilleIntegral α a f x` as $\rho \to 1$
and to `hadamardIntegral α a f x` as $\rho \to 0^+$. -/
theorem ae_tendsto_katugampolaIntegral_of_memXcp {α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hc : c ≤ 1) (hp : 1 ≤ p) (hf : MemXcp c p a b f) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝 1)
          (𝓝 (riemannLiouvilleIntegral α a f x)) ∧
        Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝[>] 0)
          (𝓝 (hadamardIntegral α a f x)) := by
  filter_upwards [ae_katugampolaIntegrable_of_memXcp ha hab hα zero_lt_one hc hp hf,
    ae_restrict_mem measurableSet_Ioo] with x hx_int hx
  have hrl : RiemannLiouvilleIntegrable α a f x := (katugampolaIntegrable_one_iff α a f x).mp hx_int
  have hhad : HadamardIntegrable α a f x :=
    (hadamardIntegrable_iff_riemannLiouvilleIntegrable_on_pos ha hx.1 hα).mpr hrl
  exact ⟨tendsto_katugampolaIntegral_nhds_one ha hx.1 hα hrl,
    tendsto_katugampolaIntegral_nhdsGT_zero ha hx.1 hα hhad⟩

/-- Almost-everywhere right-sided limiting recovery for $f \in X_c^p(a, b)$ ($0 < a \le b$,
$1 \le p$, $c \le 1$, $\alpha > 0$): for Lebesgue-almost every $x \in (a, b)$,
`katugampolaIntegralRight ρ α b f x` converges to `riemannLiouvilleIntegralRight α b f x` as
$\rho \to 1$ and to `hadamardIntegralRight α b f x` as $\rho \to 0^+$. -/
theorem ae_tendsto_katugampolaIntegralRight_of_memXcp {α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hc : c ≤ 1) (hp : 1 ≤ p) (hf : MemXcp c p a b f) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝 1)
          (𝓝 (riemannLiouvilleIntegralRight α b f x)) ∧
        Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝[>] 0)
          (𝓝 (hadamardIntegralRight α b f x)) := by
  filter_upwards [ae_katugampolaIntegrableRight_of_memXcp ha hab hα zero_lt_one hc hp hf,
    ae_restrict_mem measurableSet_Ioo] with x hx_int hx
  have hrl : RiemannLiouvilleIntegrableRight α b f x :=
    (katugampolaIntegrableRight_one_iff α b f x).mp hx_int
  have hhad : HadamardIntegrableRight α b f x :=
    (hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight_on_pos (ha.trans hx.1) hx.2 hα).mpr
      hrl
  exact ⟨tendsto_katugampolaIntegralRight_nhds_one (ha.trans hx.1) hx.2 hα hrl,
    tendsto_katugampolaIntegralRight_nhdsGT_zero (ha.trans hx.1) hx.2 hα hhad⟩

end Limits

end MeasureTheory.Katugampola
