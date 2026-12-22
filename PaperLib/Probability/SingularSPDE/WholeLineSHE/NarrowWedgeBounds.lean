module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshBDG
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Moment and Increment Estimates for the Narrow-Wedge Walsh Convolution

Weighted $L^{2m}$ moment bounds (via the normalized field $U = Z / G_\alpha$), 2D Kolmogorov
$L^{14}$ increment bounds ($m = 7$, exponent $q = 3$, splitting $(0, t)$ at $r_0 / 2$), and
weighted $L^2$ difference contraction bounds for `lineNarrowWedgeMildIntegrand`.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

section NarrowWedgeConvolutionBounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private noncomputable def clampIoc {T : ℝ} (hT : 0 < T) (s : ℝ) : Ioc (0 : ℝ) T :=
  if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else ⟨T, hT, le_rfl⟩

private lemma measurable_clampIoc {T : ℝ} (hT : 0 < T) : Measurable (clampIoc hT) :=
  Measurable.dite measurable_id
    (measurable_const : Measurable fun _ : {s : ℝ // s ∉ Ioc (0 : ℝ) T} ↦ (⟨T, hT, le_rfl⟩ :
      Ioc (0 : ℝ) T))
    measurableSet_Ioc

private lemma clampIoc_of_mem {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) :
    clampIoc hT s = ⟨s, hs⟩ := dite_eq_left hs

private noncomputable def nwKernel {T : ℝ} (α lam : ℝ) (t : Ioc (0 : ℝ) T) (x : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 < t.val then
    lam * lineHeatKernel α (t.val - z.1) (x - z.2) * lineHeatKernel α z.1 z.2
  else 0

private lemma measurable_nwKernel {T : ℝ} (α lam : ℝ) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    Measurable (nwKernel α lam t x) := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < t.val} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  exact ((measurable_const.mul ((measurable_lineHeatKernel α).comp
    ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).mul
    (measurable_lineHeatKernel α)).ite hm measurable_const

omit mΩ in
private lemma lineNarrowWedgeMildIntegrand_eq_nwKernel_mul {T α : ℝ} (hα : 0 < α) (hT : 0 < T)
    (lam : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    lineNarrowWedgeMildIntegrand α lam Z t x =
      fun z om ↦ nwKernel α lam t x z *
        (Z om (clampIoc hT z.1) z.2 / lineHeatKernel α (clampIoc hT z.1).val z.2) := by
  ext z om
  rw [lineNarrowWedgeMildIntegrand_def]
  dsimp only [nwKernel]
  by_cases h : 0 < z.1 ∧ z.1 < t.val
  · have hmem : z.1 ∈ Ioc (0 : ℝ) T := ⟨h.1, h.2.le.trans t.property.2⟩
    rw [dite_eq_left h, ite_eq_left h, clampIoc_of_mem hT hmem]
    have hGne : lineHeatKernel α z.1 z.2 ≠ 0 := (lineHeatKernel_pos hα h.1 z.2).ne'
    dsimp only
    field_simp [hGne]
  · rw [dite_eq_right h, ite_eq_right h, zero_mul]

private lemma integral_nwKernel_sq {T α lam : ℝ} (hα : 0 < α) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ nwKernel α lam t x z ^ 2) posHalfLineSpaceTimeMeasure ∧
    ∫ z : ℝ × ℝ, nwKernel α lam t x z ^ 2 ∂posHalfLineSpaceTimeMeasure =
      lam ^ 2 * (Real.pi * √t.val / (2 * √(Real.pi * α))) * lineHeatKernel α t.val x ^ 2 := by
  let ν := posHalfLineSpaceTimeMeasure
  let F : ℝ × ℝ → ℝ := fun z ↦ nwKernel α lam t x z ^ 2
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ sq_nonneg _
  have hF_meas : Measurable F := (measurable_nwKernel α lam t x).pow_const 2
  have hinner : ∀ s : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (F (s, y)) =
      (Ioo 0 t.val).indicator
        (fun s ↦ ENNReal.ofReal ((lam ^ 2 * √t.val / (2 * √(Real.pi * α)) *
          lineHeatKernel α t.val x ^ 2) * (√((t.val - s) * s))⁻¹)) s := fun s ↦ by
    by_cases hs : 0 < s ∧ s < t.val
    · rw [indicator_of_mem hs]
      have hcongr : ∀ y : ℝ, ENNReal.ofReal (F (s, y)) = ENNReal.ofReal
          (lam ^ 2 * (lineHeatKernel α (t.val - s) (x - y) ^ 2 *
            lineHeatKernel α s y ^ 2)) := fun y ↦ by
        dsimp only [F, nwKernel]; rw [ite_eq_left hs]; congr 1; ring
      rw [lintegral_congr hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul (lam ^ 2))
        (.of_forall fun _ ↦ by positivity), MeasureTheory.integral_const_mul,
        integral_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x]
      congr 1; ring
    · rw [indicator_of_notMem hs]
      have h0 : ∀ y, ENNReal.ofReal (F (s, y)) = 0 := fun y ↦ by
        dsimp only [F, nwKernel]; rw [ite_eq_right hs]; simp
      simp [h0]
  have hlint : ∫⁻ z, ENNReal.ofReal (F z) ∂ν =
      ENNReal.ofReal (lam ^ 2 * (Real.pi * √t.val / (2 * √(Real.pi * α))) *
        lineHeatKernel α t.val x ^ 2) := by
    dsimp only [ν]
    rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hF_meas.ennreal_ofReal.aemeasurable]
    simp_rw [hinner]
    rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    have hbase : IntegrableOn (fun s : ℝ ↦ (√((t.val - s) * s))⁻¹) (Ioo 0 t.val) := by
      simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt t.property.1
    have hval : ∫ s in Ioo (0 : ℝ) t.val, (√((t.val - s) * s))⁻¹ = Real.pi := by
      simpa only [sub_zero] using integral_Ioo_inv_sqrt_mul_sqrt t.property.1
    rw [← ofReal_integral_eq_lintegral_ofReal (hbase.const_mul _)
      (.of_forall fun _ ↦ by positivity), MeasureTheory.integral_const_mul, hval]
    congr 1; ring
  have hF_int : Integrable F ν := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hF_nn), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF_nn) (by positivity)).mp hlint

/-- Weighted $L^{2m}$ moment estimate for the narrow-wedge Walsh stochastic convolution via the
normalized field $U = Z / G_\alpha$, preserving the Gaussian envelope $G_\alpha(t, x)^{2m}$. -/
theorem walsh_narrowWedgeMild_moment_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {m : ℕ} (hm : 1 ≤ m) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_meas : Measurable Z)
    (hZ_ad : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s y) =ᵐ[μ] Y)
    {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hZ_mom : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om s y) ^ (2 * m) ∂μ ≤
          B * Real.exp (γ * s.val) * lineHeatKernel α s.val y ^ (2 * m))
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) ∧
    MemLp (J (lineNarrowWedgeMildIntegrand α lam Z t x)) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
    ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ (2 * m) ∂μ ≤
      walshBdgConst m * (lam ^ 2 * Real.pi * √T / (2 * √(Real.pi * α))) ^ (m - 1) *
        (lam ^ 2 / (2 * √(Real.pi * α))) * B * Real.exp (γ * t.val) *
        lineHeatKernel α t.val x ^ (2 * m) *
        (√t.val * ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√((t.val -
            s) * s))⁻¹) := by
  let ν := posHalfLineSpaceTimeMeasure
  let f : ℝ × ℝ → ℝ := nwKernel α lam t x
  let U : ℝ × ℝ → Ω → ℝ := fun z om ↦
    Z om (clampIoc hT z.1) z.2 / lineHeatKernel α (clampIoc hT z.1).val z.2
  have hH_eq : lineNarrowWedgeMildIntegrand α lam Z t x = fun z om ↦ f z * U z om :=
    lineNarrowWedgeMildIntegrand_eq_nwKernel_mul hα hT lam Z t x
  have hU_meas : Measurable (Function.uncurry U) := by
    have hZm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampIoc hT p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ_meas).comp
        ((((measurable_clampIoc hT).comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hGm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ lineHeatKernel α (clampIoc hT p.1.1).val p.1.2) :=
      (measurable_lineHeatKernel α).comp
        (((measurable_subtypeVal.comp (measurable_clampIoc hT)).comp
          (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
    exact hZm.div hGm
  have hU_mom : ∀ z : ℝ × ℝ,
      MemLp (U z) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (U z om) ^ (2 * m) ∂μ ≤ B * Real.exp (γ * (clampIoc hT z.1).val) := fun z ↦ by
    let s := clampIoc hT z.1
    have hGpos : 0 < lineHeatKernel α s.val z.2 := lineHeatKernel_pos hα s.property.1 z.2
    have hmem : MemLp (U z) ((2 * m : ℕ) : ℝ≥0∞) μ := by
      have heq : U z = fun om ↦ (lineHeatKernel α s.val z.2)⁻¹ * Z om s z.2 := by
        ext om; dsimp only [U, s]; rw [div_eq_inv_mul]
      rw [heq]; exact (hZ_mom s z.2).1.const_mul _
    refine ⟨hmem, ?_⟩
    have hpow_eq : (fun om ↦ (U z om) ^ (2 * m)) = fun om ↦
        (lineHeatKernel α s.val z.2 ^ (2 * m))⁻¹ * (Z om s z.2) ^ (2 * m) := by
      ext om; dsimp only [U, s]; rw [div_pow, div_eq_inv_mul]
    rw [hpow_eq, integral_const_mul]
    calc (lineHeatKernel α s.val z.2 ^ (2 * m))⁻¹ * ∫ om, (Z om s z.2) ^ (2 * m) ∂μ
        ≤ (lineHeatKernel α s.val z.2 ^ (2 * m))⁻¹ *
            (B * Real.exp (γ * s.val) * lineHeatKernel α s.val z.2 ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left (hZ_mom s z.2).2 (by positivity)
      _ = B * Real.exp (γ * s.val) := by
          have hne : lineHeatKernel α s.val z.2 ^ (2 * m) ≠ 0 := (pow_pos hGpos _).ne'
          field_simp [hne]
  have hf_sq := integral_nwKernel_sq (lam := lam) hα t x
  -- Show lineNarrowWedgeMildIntegrand ∈ L²(ν × μ) via U ∈ L² bounded by 2(B e^{γT})^{1/m}
  let M₂ : ℝ := 2 * (B * Real.exp (γ * T)) ^ ((1 : ℝ) / m)
  have hM₂ : 0 ≤ M₂ := by positivity
  have hU_sq : ∀ z : ℝ × ℝ, ∫ om, (U z om) ^ 2 ∂μ ≤ M₂ := fun z ↦ by
    have h1 := integral_sq_le_two_mul_rpow_pow_even hm (hU_mom z).1
    have hex : Real.exp (γ * (clampIoc hT z.1).val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clampIoc hT z.1).property.2 hγ)
    have h2 : ∫ om, (U z om) ^ (2 * m) ∂μ ≤ B * Real.exp (γ * T) :=
      (hU_mom z).2.trans (mul_le_mul_of_nonneg_left hex hB)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _) h2 (by positivity))
      zero_le_two)
  have hH_lp :
      MemLp (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)) 2 (ν.prod μ) := by
    have hHm : Measurable (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)) := by
      have heq : Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x) =
          fun p ↦ f p.1 * Function.uncurry U p := by
        ext ⟨z, om⟩; exact congrFun (congrFun hH_eq z) om
      rw [heq]
      exact ((measurable_nwKernel α lam t x).comp measurable_fst).mul hU_meas
    refine memLp_two_iff_integrable_sq hHm.aestronglyMeasurable |>.mpr ?_
    refine ⟨(hHm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ (hHm.pow_const 2).ennreal_ofReal.aemeasurable]
    have hle_z : ∀ z : ℝ × ℝ,
        ∫⁻ om, ENNReal.ofReal ((Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)
            (z, om)) ^ 2) ∂μ ≤
          ENNReal.ofReal (M₂ * f z ^ 2) := fun z ↦ by
      have hcongr : ∀ om : Ω,
          ENNReal.ofReal ((Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)
            (z, om)) ^ 2) = ENNReal.ofReal (f z ^ 2 * (U z om) ^ 2) := fun om ↦ by
        congr 1; dsimp only [Function.uncurry]; rw [hH_eq]; ring
      rw [lintegral_congr hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_of_memLp_even hm (hU_mom z).1).integrable_sq.const_mul (f z ^ 2))
        (.of_forall fun _ ↦ by positivity), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc f z ^ 2 * ∫ om, (U z om) ^ 2 ∂μ
          ≤ f z ^ 2 * M₂ := mul_le_mul_of_nonneg_left (hU_sq z) (sq_nonneg _)
        _ = M₂ * f z ^ 2 := mul_comm _ _
    refine (lintegral_mono hle_z).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_sq.1.const_mul M₂)
      (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hH_pred := isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand hZ_ad hH_lp
  have hH_pred' : IsLinePredictableWalshIntegrand μ ℱ T fun z om ↦ f z * U z om := by
    rwa [← hH_eq]
  have hU_int_fn : Integrable (fun z : ℝ × ℝ ↦ f z ^ 2 * ∫ om, (U z om) ^ (2 * m) ∂μ) ν := by
    have hm_int : Measurable (fun z : ℝ × ℝ ↦ ∫ om, (U z om) ^ (2 * m) ∂μ) :=
      (hU_meas.pow_const (2 * m)).stronglyMeasurable.integral_prod_right'.measurable
    refine (hf_sq.1.const_mul (B * Real.exp (γ * T))).mono'
      (((measurable_nwKernel α lam t x).pow_const 2).mul hm_int).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _))]
    have hex : Real.exp (γ * (clampIoc hT z.1).val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clampIoc hT z.1).property.2 hγ)
    calc f z ^ 2 * ∫ om, (U z om) ^ (2 * m) ∂μ
        ≤ f z ^ 2 * (B * Real.exp (γ * T)) :=
          mul_le_mul_of_nonneg_left ((hU_mom z).2.trans (mul_le_mul_of_nonneg_left hex hB))
            (sq_nonneg _)
      _ = B * Real.exp (γ * T) * f z ^ 2 := mul_comm _ _
  obtain ⟨hmem, hbdg⟩ := walsh_integral_bdg_kernel_mul hJ hm hf_sq.1 hH_pred'
    hU_meas.aestronglyMeasurable
    (.of_forall fun z _ ↦ integrable_pow_even_of_memLp hm (hU_mom z).1) hU_int_fn
  rw [← hH_eq] at hmem hbdg
  refine ⟨hH_pred, hmem, hbdg.trans ?_⟩
  have hfac1 : (∫ z, f z ^ 2 ∂ν) ^ (m - 1) ≤
      (lam ^ 2 * Real.pi * √T / (2 * √(Real.pi * α))) ^ (m - 1) *
        (lineHeatKernel α t.val x ^ 2) ^ (m - 1) := by
    rw [hf_sq.2, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ (m - 1)) (by positivity)
    have hsq : √t.val ≤ √T := Real.sqrt_le_sqrt t.property.2
    calc lam ^ 2 * (Real.pi * √t.val / (2 * √(Real.pi * α)))
        = lam ^ 2 * Real.pi * √t.val / (2 * √(Real.pi * α)) := by ring
      _ ≤ lam ^ 2 * Real.pi * √T / (2 * √(Real.pi * α)) := by gcongr
  have hfac2 : ∫ z, f z ^ 2 * ∫ om, (U z om) ^ (2 * m) ∂μ ∂ν ≤
      (lam ^ 2 / (2 * √(Real.pi * α))) * B * Real.exp (γ * t.val) *
        lineHeatKernel α t.val x ^ 2 *
        (√t.val * ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√((t.val -
            s) * s))⁻¹) := by
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hU_int_fn]
    have hstep_s : ∀ s ∈ Ioi (0 : ℝ),
        (∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (U (s, y) om) ^ (2 * m) ∂μ) ≤
        (Ioo 0 t.val).indicator
          (fun s ↦ ((lam ^ 2 / (2 * √(Real.pi * α))) * B * Real.exp (γ * t.val) *
            lineHeatKernel α t.val x ^ 2 * √t.val) *
            (Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹)) s := fun s _ ↦ by
      by_cases hs : 0 < s ∧ s < t.val
      · rw [indicator_of_mem hs]
        have hs_mem : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans t.property.2⟩
        have hdom_y : Integrable (fun y : ℝ ↦ (lam ^ 2 * B * Real.exp (γ * s)) *
            (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2)) :=
          (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul _
        have hi_y : Integrable (fun y : ℝ ↦ f (s, y) ^ 2 * ∫ om, (U (s, y) om) ^ (2 * m) ∂μ) := by
          have hm_y : Measurable (fun y : ℝ ↦ ∫ om, (U (s, y) om) ^ (2 * m) ∂μ) :=
            ((hU_meas.comp ((measurable_const.prodMk measurable_fst).prodMk
              measurable_snd)).pow_const (2 * m)).stronglyMeasurable.integral_prod_right'.measurable
          refine hdom_y.mono'
            ((((measurable_nwKernel α lam t x).comp
              (measurable_const.prodMk measurable_id)).pow_const 2).mul hm_y).aestronglyMeasurable
            (.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _))]
          have hmy := (hU_mom (s, y)).2
          rw [clampIoc_of_mem hT hs_mem] at hmy
          dsimp only [f, nwKernel]; rw [ite_eq_left hs]
          calc (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
                ∫ om, (U (s, y) om) ^ (2 * m) ∂μ
              ≤ (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
                  (B * Real.exp (γ * s)) := mul_le_mul_of_nonneg_left hmy (sq_nonneg _)
            _ = lam ^ 2 * B * Real.exp (γ * s) *
                  (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by ring
        have h1 := integral_mono hi_y hdom_y fun y ↦ by
          have hmy := (hU_mom (s, y)).2
          rw [clampIoc_of_mem hT hs_mem] at hmy
          dsimp only [f, nwKernel]; rw [ite_eq_left hs]
          calc (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
                ∫ om, (U (s, y) om) ^ (2 * m) ∂μ
              ≤ (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
                  (B * Real.exp (γ * s)) := mul_le_mul_of_nonneg_left hmy (sq_nonneg _)
            _ = lam ^ 2 * B * Real.exp (γ * s) *
                  (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by ring
        rw [MeasureTheory.integral_const_mul,
          integral_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x] at h1
        have hex_γ : Real.exp (γ * s) = Real.exp (γ * t.val) * Real.exp (-(γ * (t.val - s))) := by
          rw [← Real.exp_add]; congr 1; ring
        refine h1.trans (le_of_eq ?_)
        rw [hex_γ]; ring
      · rw [indicator_of_notMem hs]
        have h0 : ∀ y, f (s, y) ^ 2 * ∫ om, (U (s, y) om) ^ (2 * m) ∂μ = 0 := fun y ↦ by
          dsimp only [f, nwKernel]; rw [ite_eq_right hs]; simp
        simp [h0]
    have hbase : IntegrableOn (fun s : ℝ ↦ (√((t.val - s) * s))⁻¹) (Ioo 0 t.val) := by
      simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt t.property.1
    have hint_rhs : IntegrableOn
        ((Ioo 0 t.val).indicator fun s ↦ ((lam ^ 2 / (2 * √(Real.pi * α))) * B *
          Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 2 * √t.val) *
          (Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹)) (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
        inter_eq_left.mpr Ioo_subset_Ioi_self]
      refine (hbase.mono' ?_ ?_).const_mul _
      · exact ((Real.continuous_exp.comp (by fun_prop)).measurable.mul
          ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (by positivity)]
        have he : Real.exp (-(γ * (t.val - s))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg ((t.val - s) * s))]
    have hmono := setIntegral_mono_on hU_int_fn.integral_prod_left hint_rhs measurableSet_Ioi
      hstep_s
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      MeasureTheory.integral_const_mul] at hmono
    refine hmono.trans (le_of_eq ?_); ring
  have hG_pow : (lineHeatKernel α t.val x ^ 2) ^ (m - 1) * lineHeatKernel α t.val x ^ 2 =
      lineHeatKernel α t.val x ^ (2 * m) := by
    rw [← pow_succ, show m - 1 + 1 = m by omega, ← pow_mul]
  calc walshBdgConst m * (∫ z, f z ^ 2 ∂ν) ^ (m - 1) *
        ∫ z, f z ^ 2 * ∫ om, (U z om) ^ (2 * m) ∂μ ∂ν
      ≤ walshBdgConst m *
          ((lam ^ 2 * Real.pi * √T / (2 * √(Real.pi * α))) ^ (m - 1) *
            (lineHeatKernel α t.val x ^ 2) ^ (m - 1)) *
          ((lam ^ 2 / (2 * √(Real.pi * α))) * B * Real.exp (γ * t.val) *
            lineHeatKernel α t.val x ^ 2 *
            (√t.val * ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√((t.val -
                s) * s))⁻¹)) :=
        by
          have hbdg_nn := (walshBdgConst_pos m).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hbdg_nn) hfac2
            (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _)
              (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)) (by positivity)
    _ = walshBdgConst m * (lam ^ 2 * Real.pi * √T / (2 * √(Real.pi * α))) ^ (m - 1) *
          (lam ^ 2 / (2 * √(Real.pi * α))) * B * Real.exp (γ * t.val) *
          ((lineHeatKernel α t.val x ^ 2) ^ (m - 1) * lineHeatKernel α t.val x ^ 2) *
          (√t.val * ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√((t.val -
              s) * s))⁻¹) := by
        ring
    _ = _ := by rw [hG_pow]

/-- Space-time $L^2$ increment estimate for the narrow-wedge weighted kernel `nwKernel` on
$[r_0, T] \times [k, k + 1]$, obtained by splitting the time integral at $r_0 / 2$. -/
private lemma integral_nwKernel_sub_sq_le {T α lam r₀ : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hr₀ : 0 < r₀) {L : ℝ} (_hL_nn : 0 ≤ L)
    (hL : ∀ r₁ r₂ u₁ u₂ : ℝ, r₀ / 2 ≤ r₁ → r₀ / 2 ≤ r₂ →
      |lineHeatKernel α r₁ u₁ - lineHeatKernel α r₂ u₂| ≤ L * (|r₁ - r₂| + |u₁ - u₂|))
    {k : ℤ} {t₁ t₂ : Ioc (0 : ℝ) T} (hr₁ : r₀ ≤ t₁.val) (hr₂ : r₀ ≤ t₂.val) (h21 : t₂.val ≤ t₁.val)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (hx₂ : x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    Integrable (fun z : ℝ × ℝ ↦ (nwKernel α lam t₁ x₁ z - nwKernel α lam t₂ x₂ z) ^ 2)
      posHalfLineSpaceTimeMeasure ∧
    ∫ z : ℝ × ℝ, (nwKernel α lam t₁ x₁ z - nwKernel α lam t₂ x₂ z) ^ 2
        ∂posHalfLineSpaceTimeMeasure ≤
      (lam ^ 2 * L ^ 2 * (√(r₀ / 2) / √(Real.pi * α)) * (T + 1) * √(T + 1) +
        ((2 * Real.pi * α * (r₀ / 2)) ^ (-(1 / 2 : ℝ))) ^ 2 *
          (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi))))) *
        √(|t₁.val - t₂.val| + |x₁ - x₂|) := by
  let ν := posHalfLineSpaceTimeMeasure
  let f₁ := nwKernel α lam t₁ x₁
  let f₂ := nwKernel α lam t₂ x₂
  have hsq1 := (integral_nwKernel_sq (lam := lam) hα t₁ x₁).1
  have hsq2 := (integral_nwKernel_sq (lam := lam) hα t₂ x₂).1
  have hi_12 : Integrable (fun z ↦ (f₁ z - f₂ z) ^ 2) ν :=
    ((hsq1.add hsq2).const_mul 2).mono'
      (((measurable_nwKernel α lam t₁ x₁).sub (measurable_nwKernel α lam t₂ x₂)).pow_const
        2).aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (f₁ z + f₂ z)])
  refine ⟨hi_12, ?_⟩
  let d : ℝ := |t₁.val - t₂.val| + |x₁ - x₂|
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdx_le1 : |x₁ - x₂| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩
  have hd_le : d ≤ T + 1 := by
    have hdt : |t₁.val - t₂.val| ≤ T := by
      rw [abs_of_nonneg (sub_nonneg.mpr h21)]; linarith [t₁.property.2, t₂.property.1]
    dsimp only [d]; linarith
  have hd2_le : d ^ 2 ≤ (T + 1) * √(T + 1) * √d := by
    have hsqd : √d ≤ √(T + 1) := Real.sqrt_le_sqrt hd_le
    calc d ^ 2 = d * (√d * √d) := by rw [Real.mul_self_sqrt hd_nn]; ring
      _ ≤ (T + 1) * (√(T + 1) * √d) := by gcongr
      _ = (T + 1) * √(T + 1) * √d := by ring
  rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hi_12]
  have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) (Ioi 0) :=
    hi_12.integral_prod_left
  have hsplit : ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2 =
      (∫ s in Ioc (0 : ℝ) (r₀ / 2), ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) +
        (∫ s in Ioc (r₀ / 2) t₁.val, ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) := by
    have hsupp : ∀ s ∈ Ioi (0 : ℝ),
        (∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) =
        (Ioc 0 t₁.val).indicator (fun s ↦ ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) s := fun s hs ↦ by
      by_cases hle : s ≤ t₁.val
      · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t₁.val from ⟨hs, hle⟩)]
      · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t₁.val from fun h ↦ hle h.2)]
        have h0 : ∀ y, (f₁ (s, y) - f₂ (s, y)) ^ 2 = 0 := fun y ↦ by
          dsimp only [f₁, f₂, nwKernel]
          rw [ite_eq_right fun h ↦ hle h.2.le, ite_eq_right fun h ↦ hle (h.2.le.trans h21)]; simp
        simp [h0]
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self]
    have hunion : Ioc (0 : ℝ) (r₀ / 2) ∪ Ioc (r₀ / 2) t₁.val = Ioc 0 t₁.val :=
      Ioc_union_Ioc_eq_Ioc (half_pos hr₀).le (by linarith)
    rw [← hunion]
    have hi_ioc : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) (Ioc 0 t₁.val) :=
      hint_s.mono_set Ioc_subset_Ioi_self
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi_ioc.mono_set (hunion ▸ subset_union_left))
      (hi_ioc.mono_set (hunion ▸ subset_union_right))
  rw [hsplit]
  -- Piece A: 0 < s ≤ r₀ / 2, use pointwise Lipschitz bound on G_α(tᵢ - s, xᵢ - y)
  have hpartA : ∫ s in Ioc (0 : ℝ) (r₀ / 2), ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2 ≤
      lam ^ 2 * L ^ 2 * (√(r₀ / 2) / √(Real.pi * α)) * (T + 1) * √(T + 1) * √d := by
    have hdomA : IntegrableOn (fun s : ℝ ↦ (lam ^ 2 * L ^ 2 * d ^ 2 / (2 * √(Real.pi * α))) *
        (√s)⁻¹) (Ioc 0 (r₀ / 2)) :=
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
        (integrableOn_inv_sqrt (half_pos hr₀).le)).const_mul _
    have hleA : ∀ s ∈ Ioc (0 : ℝ) (r₀ / 2),
        (∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) ≤
          (lam ^ 2 * L ^ 2 * d ^ 2 / (2 * √(Real.pi * α))) * (√s)⁻¹ := fun s hs ↦ by
      have hs1 : s < t₁.val := by linarith [hs.2, hr₁]
      have hs2 : s < t₂.val := by linarith [hs.2, hr₂]
      have hdom_y : Integrable (fun y : ℝ ↦ (lam ^ 2 * L ^ 2 * d ^ 2) *
          lineHeatKernel α s y ^ 2) := (integrable_lineHeatKernel_sq hα hs.1 0).congr
        (.of_forall fun y ↦ by dsimp only; rw [zero_sub, lineHeatKernel_neg]) |>.const_mul _
      have hpt_y : ∀ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2 ≤
          (lam ^ 2 * L ^ 2 * d ^ 2) * lineHeatKernel α s y ^ 2 := fun y ↦ by
        dsimp only [f₁, f₂, nwKernel]
        rw [ite_eq_left ⟨hs.1, hs1⟩, ite_eq_left ⟨hs.1, hs2⟩]
        have hdiff_eq : lam * lineHeatKernel α (t₁.val - s) (x₁ - y) * lineHeatKernel α s y -
            lam * lineHeatKernel α (t₂.val - s) (x₂ - y) * lineHeatKernel α s y =
            lam * (lineHeatKernel α (t₁.val - s) (x₁ - y) -
              lineHeatKernel α (t₂.val - s) (x₂ - y)) * lineHeatKernel α s y := by ring
        rw [hdiff_eq, mul_pow, mul_pow]
        have hlip := hL (t₁.val - s) (t₂.val - s) (x₁ - y) (x₂ - y) (by linarith [hs.2, hr₁])
          (by linarith [hs.2, hr₂])
        have hd_eq : |(t₁.val - s) - (t₂.val - s)| + |(x₁ - y) - (x₂ - y)| = d := by
          dsimp only [d]; congr 1 <;> ring_nf
        rw [hd_eq] at hlip
        have hsq : (lineHeatKernel α (t₁.val - s) (x₁ - y) -
            lineHeatKernel α (t₂.val - s) (x₂ - y)) ^ 2 ≤ (L * d) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        calc lam ^ 2 * (lineHeatKernel α (t₁.val - s) (x₁ - y) -
              lineHeatKernel α (t₂.val - s) (x₂ - y)) ^ 2 * lineHeatKernel α s y ^ 2
            ≤ lam ^ 2 * (L * d) ^ 2 * lineHeatKernel α s y ^ 2 := by gcongr
          _ = lam ^ 2 * L ^ 2 * d ^ 2 * lineHeatKernel α s y ^ 2 := by ring
      have hi_y : Integrable (fun y : ℝ ↦ (f₁ (s, y) - f₂ (s, y)) ^ 2) :=
        hdom_y.mono' ((((measurable_nwKernel α lam t₁ x₁).comp
          (measurable_const.prodMk measurable_id)).sub ((measurable_nwKernel α lam t₂ x₂).comp
            (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable
          (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_y y)
      have h1 := integral_mono hi_y hdom_y hpt_y
      rw [MeasureTheory.integral_const_mul] at h1
      have hsq_G : ∫ y : ℝ, lineHeatKernel α s y ^ 2 = (2 * √(Real.pi * α * s))⁻¹ := by
        have h := integral_lineHeatKernel_sq hα hs.1 0
        simpa only [zero_sub, lineHeatKernel_neg] using h
      rw [hsq_G] at h1
      refine h1.trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
      have hne1 : √(Real.pi * α) ≠ 0 := by positivity
      have hne2 : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      field_simp [hne1, hne2]
    have hmono := setIntegral_mono_on (hint_s.mono_set Ioc_subset_Ioi_self) hdomA
      measurableSet_Ioc hleA
    have heval : ∫ s in Ioo (0 : ℝ) (r₀ / 2), (√s)⁻¹ = 2 * √(r₀ / 2) := by
      have hsub : ∫ s in Ioo (0 : ℝ) (r₀ / 2), (√s)⁻¹ =
          ∫ s in Ioo (0 : ℝ) (r₀ / 2), (√(r₀ / 2 - s))⁻¹ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (half_pos hr₀).le,
          ← intervalIntegral.integral_of_le (half_pos hr₀).le]
        simpa [sub_zero, sub_self] using
          (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (√u)⁻¹) (r₀ / 2)
            (a := 0) (b := r₀ / 2)).symm
      rw [hsub, integral_Ioo_inv_sqrt_sub (half_pos hr₀).le]
    rw [MeasureTheory.integral_const_mul] at hmono
    conv_rhs at hmono => rw [integral_Ioc_eq_integral_Ioo, heval]
    have hsimpl : lam ^ 2 * L ^ 2 * d ^ 2 / (2 * √(Real.pi * α)) * (2 * √(r₀ / 2)) =
        lam ^ 2 * L ^ 2 * (√(r₀ / 2) / √(Real.pi * α)) * d ^ 2 := by
      have hne : √(Real.pi * α) ≠ 0 := by positivity
      field_simp [hne]
    rw [hsimpl] at hmono
    calc ∫ s in Ioc (0 : ℝ) (r₀ / 2), ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2
        ≤ lam ^ 2 * L ^ 2 * (√(r₀ / 2) / √(Real.pi * α)) * ((T + 1) * √(T + 1) * √d) :=
          hmono.trans (mul_le_mul_of_nonneg_left hd2_le (by positivity))
      _ = lam ^ 2 * L ^ 2 * (√(r₀ / 2) / √(Real.pi * α)) * (T + 1) * √(T + 1) * √d := by ring
  -- Piece B: r₀ / 2 < s ≤ t₁, pull out uniform bound G_α(s, y) ≤ K_r and use standard heat bounds
  let K_r : ℝ := (2 * Real.pi * α * (r₀ / 2)) ^ (-(1 / 2 : ℝ))
  have hKr_nn : 0 ≤ K_r := by positivity
  have hG_le_Kr : ∀ s y : ℝ, r₀ / 2 < s → lineHeatKernel α s y ≤ K_r := fun s y hs ↦ by
    have hs_pos : 0 < s := (half_pos hr₀).trans hs
    refine (lineHeatKernel_le hα hs_pos y).trans ?_
    dsimp only [K_r]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hs.le (by positivity))
        (by norm_num))
  have hpartB : ∫ s in Ioc (r₀ / 2) t₁.val, ∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2 ≤
      K_r ^ 2 * (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi)))) * √d := by
    let g₁ : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.1 ∧ z.1 < t₁.val then lam * lineHeatKernel α (t₁.val - z.1) (x₁ - z.2) else 0
    let gm : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.1 ∧ z.1 < t₂.val then lam * lineHeatKernel α (t₂.val - z.1) (x₁ - z.2) else 0
    let g₂ : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.1 ∧ z.1 < t₂.val then lam * lineHeatKernel α (t₂.val - z.1) (x₂ - z.2) else 0
    have hpt_B : ∀ s ∈ Ioc (r₀ / 2) t₁.val, ∀ y : ℝ,
        (f₁ (s, y) - f₂ (s, y)) ^ 2 ≤
          K_r ^ 2 * (2 * (g₁ (s, y) - gm (s, y)) ^ 2 + 2 * (gm (s, y) - g₂ (s, y)) ^ 2) := by
      intro s hs y
      have hf_fac : f₁ (s, y) - f₂ (s, y) = (g₁ (s, y) - g₂ (s, y)) * lineHeatKernel α s y := by
        dsimp only [f₁, f₂, nwKernel, g₁, g₂]
        by_cases h1 : 0 < s ∧ s < t₁.val
        · by_cases h2 : 0 < s ∧ s < t₂.val
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2]; ring
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2]; ring
        · by_cases h2 : 0 < s ∧ s < t₂.val
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
      rw [hf_fac, mul_pow]
      have hG2 : lineHeatKernel α s y ^ 2 ≤ K_r ^ 2 :=
        pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (hG_le_Kr s y hs.1) 2
      have htri : (g₁ (s, y) - g₂ (s, y)) ^ 2 ≤
          2 * (g₁ (s, y) - gm (s, y)) ^ 2 + 2 * (gm (s, y) - g₂ (s, y)) ^ 2 := by
        have heq : g₁ (s, y) - g₂ (s, y) = (g₁ (s, y) - gm (s, y)) + (gm (s, y) - g₂ (s, y)) := by
          ring
        rw [heq]; nlinarith [sq_nonneg ((g₁ (s, y) - gm (s, y)) - (gm (s, y) - g₂ (s, y)))]
      calc (g₁ (s, y) - g₂ (s, y)) ^ 2 * lineHeatKernel α s y ^ 2
          ≤ (2 * (g₁ (s, y) - gm (s, y)) ^ 2 + 2 * (gm (s, y) - g₂ (s, y)) ^ 2) * K_r ^ 2 :=
            mul_le_mul htri hG2 (sq_nonneg _) (by positivity)
        _ = K_r ^ 2 * (2 * (g₁ (s, y) - gm (s, y)) ^ 2 + 2 * (gm (s, y) - g₂ (s, y)) ^ 2) :=
            mul_comm _ _
    have hm1 : Measurable g₁ :=
      (measurable_const.mul ((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd)))).ite
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)) measurable_const
    have hmm : Measurable gm :=
      (measurable_const.mul ((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd)))).ite
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)) measurable_const
    have hm2 : Measurable g₂ :=
      (measurable_const.mul ((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd)))).ite
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)) measurable_const
    have hm_1m : Measurable (fun p : ℝ × ℝ ↦ (g₁ p - gm p) ^ 2) := (hm1.sub hmm).pow_const 2
    have hm_m2 : Measurable (fun p : ℝ × ℝ ↦ (gm p - g₂ p) ^ 2) := (hmm.sub hm2).pow_const 2
    have htime_s : ∀ s ∈ Ioc (0 : ℝ) t₁.val,
        Integrable (fun y : ℝ ↦ (g₁ (s, y) - gm (s, y)) ^ 2) := fun s hs ↦ by
      by_cases h1 : s < t₁.val
      · by_cases h2 : s < t₂.val
        · have hdom := ((integrable_lineHeatKernel_sq hα (sub_pos.mpr h1) x₁).add
            (integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁)).const_mul (2 * lam ^ 2)
          refine hdom.mono'
            (hm_1m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply, g₁, gm]
          rw [ite_eq_left ⟨hs.1, h1⟩, ite_eq_left ⟨hs.1, h2⟩]
          nlinarith [sq_nonneg (lam * lineHeatKernel α (t₁.val - s) (x₁ - y) +
            lam * lineHeatKernel α (t₂.val - s) (x₁ - y))]
        · refine ((integrable_lineHeatKernel_sq hα (sub_pos.mpr h1) x₁).const_mul (lam ^ 2)).congr
            (.of_forall fun y ↦ ?_)
          dsimp only [g₁, gm]; rw [ite_eq_left ⟨hs.1, h1⟩, ite_eq_right fun h ↦ h2 h.2]; ring
      · exact (integrable_zero ℝ ℝ volume).congr (.of_forall fun y ↦ by
          dsimp only [g₁, gm]
          rw [ite_eq_right fun h ↦ h1 h.2, ite_eq_right fun h ↦ h1 (h.2.trans_le h21)]; simp)
    have hspace_s : ∀ s ∈ Ioc (0 : ℝ) t₁.val,
        Integrable (fun y : ℝ ↦ (gm (s, y) - g₂ (s, y)) ^ 2) := fun s hs ↦ by
      by_cases h2 : s < t₂.val
      · have hdom := ((integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁).add
          (integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₂)).const_mul (2 * lam ^ 2)
        refine hdom.mono'
          (hm_m2.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply, gm, g₂]
        rw [ite_eq_left ⟨hs.1, h2⟩, ite_eq_left ⟨hs.1, h2⟩]
        nlinarith [sq_nonneg (lam * lineHeatKernel α (t₂.val - s) (x₁ - y) +
          lam * lineHeatKernel α (t₂.val - s) (x₂ - y))]
      · exact (integrable_zero ℝ ℝ volume).congr (.of_forall fun y ↦ by
          dsimp only [gm, g₂]
          rw [ite_eq_right fun h ↦ h2 h.2, ite_eq_right fun h ↦ h2 h.2]; simp)
    -- Integrability of the two outer integrals on (0, t₁]
    have htime_outer_int : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2)
        (Ioc 0 t₁.val) := by
      have hdom : IntegrableOn (fun s : ℝ ↦ (2 * lam ^ 2 / (2 * √(Real.pi * α))) *
          ((√(t₁.val - s))⁻¹ + (Ioc 0 t₂.val).indicator (fun s ↦ (√(t₂.val - s))⁻¹) s))
          (Ioc 0 t₁.val) := by
        have h1 := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
            (integrableOn_inv_sqrt_sub t₁.property.1.le)
        have h2 : IntegrableOn ((Ioc 0 t₂.val).indicator fun s ↦ (√(t₂.val -
            s))⁻¹) (Ioc 0 t₁.val) := by
          rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
            inter_eq_left.mpr (Ioc_subset_Ioc_right h21)]
          exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
              (integrableOn_inv_sqrt_sub t₂.property.1.le)
        exact (h1.add h2).const_mul _
      refine hdom.mono' hm_1m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      by_cases h1 : s < t₁.val
      · by_cases h2 : s < t₂.val
        · have hpt := integral_mono (htime_s s hs)
            (((integrable_lineHeatKernel_sq hα (sub_pos.mpr h1) x₁).add
              (integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁)).const_mul (2 * lam ^ 2))
            (fun y ↦ by
              dsimp only [Pi.add_apply, g₁, gm]
              rw [ite_eq_left ⟨hs.1, h1⟩, ite_eq_left ⟨hs.1, h2⟩]
              nlinarith [sq_nonneg (lam * lineHeatKernel α (t₁.val - s) (x₁ - y) +
                lam * lineHeatKernel α (t₂.val - s) (x₁ - y))])
          dsimp only [Pi.add_apply] at hpt
          rw [MeasureTheory.integral_const_mul, integral_add
            (integrable_lineHeatKernel_sq hα (sub_pos.mpr h1) x₁)
            (integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁),
            integral_lineHeatKernel_sq hα (sub_pos.mpr h1) x₁,
            integral_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁] at hpt
          rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t₂.val from ⟨hs.1, h2.le⟩)]
          refine hpt.trans (le_of_eq ?_)
          rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α),
            Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
          have hne0 : √(Real.pi * α) ≠ 0 := by positivity
          have hne1 : √(t₁.val - s) ≠ 0 := by positivity
          have hne2 : √(t₂.val - s) ≠ 0 := by positivity
          field_simp [hne0, hne1, hne2]
        · have hcongr : (fun y ↦ (g₁ (s, y) - gm (s, y)) ^ 2) = fun y ↦
              lam ^ 2 * lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2 := by
            ext y; dsimp only [g₁, gm]
            rw [ite_eq_left ⟨hs.1, h1⟩, ite_eq_right fun h ↦ h2 h.2]; ring
          rw [hcongr, MeasureTheory.integral_const_mul,
            integral_lineHeatKernel_sq hα (sub_pos.mpr h1) x₁,
            Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
          have hind_nn : 0 ≤ (Ioc 0 t₂.val).indicator (fun s ↦ (√(t₂.val - s))⁻¹) s :=
            indicator_nonneg (fun _ _ ↦ by positivity) s
          have hne0 : √(Real.pi * α) ≠ 0 := by positivity
          have hne1 : √(t₁.val - s) ≠ 0 := by positivity
          have h1eq : lam ^ 2 * (2 * (√(Real.pi * α) * √(t₁.val - s)))⁻¹ =
              (lam ^ 2 / (2 * √(Real.pi * α))) * (√(t₁.val - s))⁻¹ := by
            field_simp [hne0, hne1]
          have h2eq : 2 * lam ^ 2 / (2 * √(Real.pi * α)) = 2 * (lam ^ 2 / (2 * √(Real.pi * α))) :=
            by ring
          rw [h1eq, h2eq]
          have hnn1 : 0 ≤ lam ^ 2 / (2 * √(Real.pi * α)) := by positivity
          have hnn2 : 0 ≤ (√(t₁.val - s))⁻¹ := by positivity
          nlinarith
      · have h0 : ∀ y, (g₁ (s, y) - gm (s, y)) ^ 2 = 0 := fun y ↦ by
          dsimp only [g₁, gm]
          rw [ite_eq_right fun h ↦ h1 h.2, ite_eq_right fun h ↦ h1 (h.2.trans_le h21)]; simp
        simp only [h0, integral_zero]
        have hind_nn : 0 ≤ (Ioc 0 t₂.val).indicator (fun s ↦ (√(t₂.val - s))⁻¹) s :=
          indicator_nonneg (fun _ _ ↦ by positivity) s
        positivity
    have hspace_outer_int : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2)
        (Ioc 0 t₁.val) := by
      have hdom : IntegrableOn (fun s : ℝ ↦ (4 * lam ^ 2 / (2 * √(Real.pi * α))) *
          (Ioc 0 t₂.val).indicator (fun s ↦ (√(t₂.val - s))⁻¹) s) (Ioc 0 t₁.val) := by
        have h2 : IntegrableOn ((Ioc 0 t₂.val).indicator fun s ↦ (√(t₂.val -
            s))⁻¹) (Ioc 0 t₁.val) := by
          rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
            inter_eq_left.mpr (Ioc_subset_Ioc_right h21)]
          exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
              (integrableOn_inv_sqrt_sub t₂.property.1.le)
        exact h2.const_mul _
      refine hdom.mono' hm_m2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      by_cases h2 : s < t₂.val
      · have hpt := integral_mono (hspace_s s hs)
          (((integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁).add
            (integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₂)).const_mul (2 * lam ^ 2))
          (fun y ↦ by
            dsimp only [Pi.add_apply, gm, g₂]
            rw [ite_eq_left ⟨hs.1, h2⟩, ite_eq_left ⟨hs.1, h2⟩]
            nlinarith [sq_nonneg (lam * lineHeatKernel α (t₂.val - s) (x₁ - y) +
              lam * lineHeatKernel α (t₂.val - s) (x₂ - y))])
        dsimp only [Pi.add_apply] at hpt
        rw [MeasureTheory.integral_const_mul, integral_add
          (integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁)
          (integrable_lineHeatKernel_sq hα (sub_pos.mpr h2) x₂),
          integral_lineHeatKernel_sq hα (sub_pos.mpr h2) x₁,
          integral_lineHeatKernel_sq hα (sub_pos.mpr h2) x₂] at hpt
        rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t₂.val from ⟨hs.1, h2.le⟩)]
        refine hpt.trans (le_of_eq ?_)
        rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
        have hne0 : √(Real.pi * α) ≠ 0 := by positivity
        have hne2 : √(t₂.val - s) ≠ 0 := by positivity
        field_simp [hne0, hne2]; ring
      · have h0 : ∀ y, (gm (s, y) - g₂ (s, y)) ^ 2 = 0 := fun y ↦ by
          dsimp only [gm, g₂]
          rw [ite_eq_right fun h ↦ h2 h.2, ite_eq_right fun h ↦ h2 h.2]; simp
        simp only [h0, integral_zero]
        have hind_nn : 0 ≤ (Ioc 0 t₂.val).indicator (fun s ↦ (√(t₂.val - s))⁻¹) s :=
          indicator_nonneg (fun _ _ ↦ by positivity) s
        positivity
    have hdom_full : IntegrableOn (fun s : ℝ ↦ K_r ^ 2 *
        (2 * (∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) +
          2 * (∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2))) (Ioc 0 t₁.val) :=
      ((htime_outer_int.const_mul 2).add (hspace_outer_int.const_mul 2)).const_mul (K_r ^ 2)
    have hdom_B : IntegrableOn (fun s : ℝ ↦ K_r ^ 2 *
        (2 * (∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) +
          2 * (∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2))) (Ioc (r₀ / 2) t₁.val) :=
      hdom_full.mono_set (Ioc_subset_Ioc_left (half_pos hr₀).le)
    have hle_B : ∀ s ∈ Ioc (r₀ / 2) t₁.val,
        (∫ y : ℝ, (f₁ (s, y) - f₂ (s, y)) ^ 2) ≤
          K_r ^ 2 * (2 * (∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) +
            2 * (∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2)) := fun s hs ↦ by
      have hs0 : s ∈ Ioc (0 : ℝ) t₁.val := ⟨(half_pos hr₀).trans hs.1, hs.2⟩
      have hi_rhs : Integrable (fun y : ℝ ↦ K_r ^ 2 *
          (2 * (g₁ (s, y) - gm (s, y)) ^ 2 + 2 * (gm (s, y) - g₂ (s, y)) ^ 2)) :=
        (((htime_s s hs0).const_mul 2).add ((hspace_s s hs0).const_mul 2)).const_mul (K_r ^ 2)
      have hi_lhs : Integrable (fun y : ℝ ↦ (f₁ (s, y) - f₂ (s, y)) ^ 2) :=
        hi_rhs.mono' ((((measurable_nwKernel α lam t₁ x₁).comp
          (measurable_const.prodMk measurable_id)).sub ((measurable_nwKernel α lam t₂ x₂).comp
            (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable
          (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_B s hs y)
      have h1 := integral_mono hi_lhs hi_rhs (hpt_B s hs)
      rw [MeasureTheory.integral_const_mul, integral_add ((htime_s s hs0).const_mul 2)
        ((hspace_s s hs0).const_mul 2), MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul] at h1
      exact h1
    have hmono := setIntegral_mono_on
      (hint_s.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (half_pos hr₀).le)))
      hdom_B measurableSet_Ioc hle_B
    have hsub_le : ∫ s in Ioc (r₀ / 2) t₁.val, K_r ^ 2 *
        (2 * (∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) +
          2 * (∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2)) ≤
        K_r ^ 2 * (2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) +
          2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2)) := by
      have hsub := setIntegral_mono_set hdom_full
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
          (add_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _))
            (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _))))
        (Eventually.of_forall (Ioc_subset_Ioc_left (half_pos hr₀).le))
      conv_rhs at hsub =>
        rw [MeasureTheory.integral_const_mul, integral_add (htime_outer_int.const_mul 2)
          (hspace_outer_int.const_mul 2), MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
      exact hsub
    -- Evaluate the time and space integrals on (0, t₁] using HeatEstimates
    have htime_le : ∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2 ≤
        lam ^ 2 * (√2 / √(Real.pi * α)) * √(t₁.val - t₂.val) := by
      have hunion : Ioc (0 : ℝ) t₂.val ∪ Ioc t₂.val t₁.val = Ioc 0 t₁.val :=
        Ioc_union_Ioc_eq_Ioc t₂.property.1.le h21
      rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (htime_outer_int.mono_set (hunion ▸ subset_union_left))
        (htime_outer_int.mono_set (hunion ▸ subset_union_right))]
      have hL : ∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2 =
          lam ^ 2 * ∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ,
            (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ -
                y)) ^ 2 := by
        rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hcongr : (fun y ↦ (g₁ (s, y) - gm (s, y)) ^ 2) = fun y ↦
            lam ^ 2 * (lineHeatKernel α (t₁.val - s) (x₁ - y) -
              lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2 := by
          ext y; dsimp only [g₁, gm]
          rw [ite_eq_left ⟨hs.1, hs.2.trans_le h21⟩, ite_eq_left ⟨hs.1, hs.2⟩]; ring
        rw [hcongr, MeasureTheory.integral_const_mul]
      have hR : ∫ s in Ioc t₂.val t₁.val, ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2 =
          lam ^ 2 * ∫ s in Ioc t₂.val t₁.val, ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ -
              y) ^ 2 := by
        rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hcongr : (fun y ↦ (g₁ (s, y) - gm (s, y)) ^ 2) = fun y ↦
            lam ^ 2 * lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2 := by
          ext y; dsimp only [g₁, gm]
          rw [ite_eq_left ⟨t₂.property.1.trans hs.1, hs.2⟩, ite_eq_right fun h ↦ by linarith [h.2,
              hs.1]]
          ring
        rw [hcongr, MeasureTheory.integral_const_mul]
      rw [hL, hR, ← mul_add]
      calc lam ^ 2 * ((∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ,
              (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ -
                  y)) ^ 2) +
            (∫ s in Ioc t₂.val t₁.val, ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2))
          ≤ lam ^ 2 * ((√2 / √(Real.pi * α)) * √(t₁.val - t₂.val)) :=
            mul_le_mul_of_nonneg_left
                (integral_lineHeatKernel_temporal_inc_le hα t₂.property.1.le h21 x₁)
              (sq_nonneg _)
        _ = lam ^ 2 * (√2 / √(Real.pi * α)) * √(t₁.val - t₂.val) := by ring
    have hspace_le : ∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2 ≤
        lam ^ 2 * (9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂| := by
      have hunion : Ioc (0 : ℝ) t₂.val ∪ Ioc t₂.val t₁.val = Ioc 0 t₁.val :=
        Ioc_union_Ioc_eq_Ioc t₂.property.1.le h21
      rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hspace_outer_int.mono_set (hunion ▸ subset_union_left))
        (hspace_outer_int.mono_set (hunion ▸ subset_union_right))]
      have hL : ∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2 =
          lam ^ 2 * ∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ,
            (lineHeatKernel α (t₂.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₂ -
                y)) ^ 2 := by
        rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hcongr : (fun y ↦ (gm (s, y) - g₂ (s, y)) ^ 2) = fun y ↦
            lam ^ 2 * (lineHeatKernel α (t₂.val - s) (x₁ - y) -
              lineHeatKernel α (t₂.val - s) (x₂ - y)) ^ 2 := by
          ext y; dsimp only [gm, g₂]
          rw [ite_eq_left ⟨hs.1, hs.2⟩, ite_eq_left ⟨hs.1, hs.2⟩]; ring
        rw [hcongr, MeasureTheory.integral_const_mul]
      have hR : ∫ s in Ioc t₂.val t₁.val, ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have h0 : ∀ y, (gm (s, y) - g₂ (s, y)) ^ 2 = 0 := fun y ↦ by
          dsimp only [gm, g₂]
          rw [ite_eq_right fun h ↦ by linarith [h.2, hs.1],
            ite_eq_right fun h ↦ by linarith [h.2, hs.1]]; simp
        simp [h0]
      rw [hL, hR, add_zero]
      calc lam ^ 2 * ∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ,
            (lineHeatKernel α (t₂.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₂ - y)) ^ 2
          ≤ lam ^ 2 * ((9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂|) :=
            mul_le_mul_of_nonneg_left
                (integral_lineHeatKernel_spatial_inc_le hα t₂.property.1.le x₁ x₂)
              (sq_nonneg _)
        _ = lam ^ 2 * (9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂| := by ring
    have hdt : √(t₁.val - t₂.val) ≤ √d := by
      refine Real.sqrt_le_sqrt ?_
      dsimp only [d]; rw [abs_of_nonneg (sub_nonneg.mpr h21)]; linarith [abs_nonneg (x₁ - x₂)]
    have hdx : |x₁ - x₂| ≤ √d := by
      have h1 : √|x₁ - x₂| ≤ 1 := by
        calc √|x₁ - x₂| ≤ √1 := Real.sqrt_le_sqrt hdx_le1
          _ = 1 := Real.sqrt_one
      have hsq : |x₁ - x₂| ≤ √|x₁ - x₂| := by
        calc |x₁ - x₂| = √|x₁ - x₂| * √|x₁ - x₂| := (Real.mul_self_sqrt (abs_nonneg _)).symm
          _ ≤ 1 * √|x₁ - x₂| := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = √|x₁ - x₂| := one_mul _
      exact hsq.trans (Real.sqrt_le_sqrt (by dsimp only [d]; linarith [abs_nonneg (t₁.val -
          t₂.val)]))
    have hcomb : 2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) +
        2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2) ≤
        (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi)))) * √d := by
      have h1 : 2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) ≤
          2 * (lam ^ 2 * (√2 / √(Real.pi * α)) * √d) :=
        mul_le_mul_of_nonneg_left (htime_le.trans (mul_le_mul_of_nonneg_left hdt (by positivity)))
          zero_le_two
      have h2 : 2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2) ≤
          2 * (lam ^ 2 * (9 / (2 * α * √(2 * Real.pi))) * √d) :=
        mul_le_mul_of_nonneg_left (hspace_le.trans (mul_le_mul_of_nonneg_left hdx (by positivity)))
          zero_le_two
      linarith
    exact (hmono.trans hsub_le).trans
      (by
        calc K_r ^ 2 * (2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (g₁ (s, y) - gm (s, y)) ^ 2) +
              2 * (∫ s in Ioc (0 : ℝ) t₁.val, ∫ y : ℝ, (gm (s, y) - g₂ (s, y)) ^ 2))
            ≤ K_r ^ 2 * ((2 * lam ^ 2 * (√2 / √(Real.pi * α) +
                9 / (2 * α * √(2 * Real.pi)))) * √d) :=
              mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
          _ = _ := by ring)
  linarith

/-- Uniform 2D Kolmogorov $L^{14}$ increment constants ($m = 7$, exponent $q = 3$) for the
narrow-wedge Walsh stochastic convolution on every box $[T/(j+2), T/(j+1)] \times [k, k+1]$,
independent of $Z$ and $k$. -/
theorem walsh_narrowWedgeMild_increment_exists {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam B : ℝ} (hα : 0 < α) (hT : 0 < T) (hB : 0 ≤ B)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧
      ∀ {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}, Measurable Z →
        (∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
          ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s y) =ᵐ[μ] Y) →
        (∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
          MemLp (fun om ↦ Z om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
            ∫ om, (Z om s y) ^ (2 * 7) ∂μ ≤ B * lineHeatKernel α s.val y ^ (2 * 7)) →
        ∀ (j : ℕ) (k : ℤ) (t₁ t₂ : Ioc (0 : ℝ) T) (x₁ x₂ : ℝ),
          t₁.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
          t₂.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
          x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
          ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t₁ x₁) om -
              J (lineNarrowWedgeMildIntegrand α lam Z t₂ x₂) om) ^ (2 * 7) ∂μ ≤
            A j * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) := by
  let ν := posHalfLineSpaceTimeMeasure
  let rPt : ℕ → ℝ := fun j ↦ T / ((j : ℝ) + 2)
  have hr_pos : ∀ j, 0 < rPt j := fun j ↦ div_pos hT (by positivity)
  choose L hL_nn hL_lip using fun j ↦ abs_lineHeatKernel_sub_le_of_ge hα (half_pos (hr_pos j))
  let C_ker : ℕ → ℝ := fun j ↦
    lam ^ 2 * (L j) ^ 2 * (√(rPt j / 2) / √(Real.pi * α)) * (T + 1) * √(T + 1) +
      ((2 * Real.pi * α * (rPt j / 2)) ^ (-(1 / 2 : ℝ))) ^ 2 *
        (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi))))
  have hC_nn : ∀ j, 0 ≤ C_ker j := fun j ↦ by
    dsimp only [C_ker]; have := hL_nn j; positivity
  let A : ℕ → ℝ := fun j ↦ walshBdgConst 7 * B * (C_ker j) ^ 7 * √(T + 1)
  refine ⟨A, fun j ↦ by
    dsimp only [A]; have := (walshBdgConst_pos 7).le; have := hC_nn j; positivity, ?_⟩
  intro Z hZ_meas hZ_ad hZ_mom j k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂
  have hZ_mom0 : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om s y) ^ (2 * 7) ∂μ ≤
          B * Real.exp (0 * s.val) * lineHeatKernel α s.val y ^ (2 * 7) := fun s y ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hZ_mom s y
  have hpred₁ := (walsh_narrowWedgeMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num)
    hZ_meas hZ_ad hB le_rfl hZ_mom0 t₁ x₁).1
  have hpred₂ := (walsh_narrowWedgeMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num)
    hZ_meas hZ_ad hB le_rfl hZ_mom0 t₂ x₂).1
  let f : ℝ × ℝ → ℝ := fun z ↦ nwKernel α lam t₁ x₁ z - nwKernel α lam t₂ x₂ z
  let U : ℝ × ℝ → Ω → ℝ := fun z om ↦
    Z om (clampIoc hT z.1) z.2 / lineHeatKernel α (clampIoc hT z.1).val z.2
  have hsub_eq : lineNarrowWedgeMildIntegrand α lam Z t₁ x₁ -
      lineNarrowWedgeMildIntegrand α lam Z t₂ x₂ = fun z om ↦ f z * U z om := by
    ext z om
    change lineNarrowWedgeMildIntegrand α lam Z t₁ x₁ z om -
      lineNarrowWedgeMildIntegrand α lam Z t₂ x₂ z om = _
    rw [lineNarrowWedgeMildIntegrand_eq_nwKernel_mul hα hT lam Z t₁ x₁,
      lineNarrowWedgeMildIntegrand_eq_nwKernel_mul hα hT lam Z t₂ x₂]
    dsimp only [f, U]; ring
  have hpred_sub : IsLinePredictableWalshIntegrand μ ℱ T fun z om ↦ f z * U z om := by
    rw [← hsub_eq]; exact hpred₁.sub hpred₂
  have hJ_sub : (fun om ↦ J (lineNarrowWedgeMildIntegrand α lam Z t₁ x₁) om -
      J (lineNarrowWedgeMildIntegrand α lam Z t₂ x₂) om) =ᵐ[μ] J (fun z om ↦ f z * U z om) := by
    rw [← hsub_eq]; exact (hJ.map_sub hpred₁ hpred₂).symm
  have hf_bd : Integrable (fun z ↦ f z ^ 2) ν ∧
      ∫ z, f z ^ 2 ∂ν ≤ C_ker j * √(|t₁.val - t₂.val| + |x₁ - x₂|) := by
    rcases le_total t₂.val t₁.val with h21 | h12
    · exact integral_nwKernel_sub_sq_le (lam := lam) hα hT (hr_pos j) (hL_nn j) (hL_lip j)
        ht₁.1 ht₂.1 h21 hx₁ hx₂
    · have hswap := integral_nwKernel_sub_sq_le (lam := lam) hα hT (hr_pos j) (hL_nn j)
        (hL_lip j) ht₂.1 ht₁.1 h12 hx₂ hx₁
      have heq_fn : (fun z ↦ f z ^ 2) = fun z ↦
          (nwKernel α lam t₂ x₂ z - nwKernel α lam t₁ x₁ z) ^ 2 := by
        ext z; dsimp only [f]; ring
      rw [heq_fn, abs_sub_comm t₁.val t₂.val, abs_sub_comm x₁ x₂]
      exact hswap
  have hU_meas : Measurable (Function.uncurry U) := by
    have hZm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampIoc hT p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ_meas).comp
        ((((measurable_clampIoc hT).comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hGm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ lineHeatKernel α (clampIoc hT p.1.1).val p.1.2) :=
      (measurable_lineHeatKernel α).comp
        (((measurable_subtypeVal.comp (measurable_clampIoc hT)).comp
          (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
    exact hZm.div hGm
  have hU_mom : ∀ z : ℝ × ℝ,
      MemLp (U z) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧ ∫ om, (U z om) ^ (2 * 7) ∂μ ≤ B := fun z ↦ by
    let s := clampIoc hT z.1
    have hGpos : 0 < lineHeatKernel α s.val z.2 := lineHeatKernel_pos hα s.property.1 z.2
    have hmem : MemLp (U z) ((2 * 7 : ℕ) : ℝ≥0∞) μ := by
      have heq : U z = fun om ↦ (lineHeatKernel α s.val z.2)⁻¹ * Z om s z.2 := by
        ext om; dsimp only [U, s]; rw [div_eq_inv_mul]
      rw [heq]; exact (hZ_mom s z.2).1.const_mul _
    refine ⟨hmem, ?_⟩
    have hpow_eq : (fun om ↦ (U z om) ^ (2 * 7)) = fun om ↦
        (lineHeatKernel α s.val z.2 ^ (2 * 7))⁻¹ * (Z om s z.2) ^ (2 * 7) := by
      ext om; dsimp only [U, s]; rw [div_pow, div_eq_inv_mul]
    rw [hpow_eq, integral_const_mul]
    calc (lineHeatKernel α s.val z.2 ^ (2 * 7))⁻¹ * ∫ om, (Z om s z.2) ^ (2 * 7) ∂μ
        ≤ (lineHeatKernel α s.val z.2 ^ (2 * 7))⁻¹ * (B * lineHeatKernel α s.val z.2 ^ (2 * 7)) :=
          mul_le_mul_of_nonneg_left (hZ_mom s z.2).2 (by positivity)
      _ = B := by
          have hne : lineHeatKernel α s.val z.2 ^ (2 * 7) ≠ 0 := (pow_pos hGpos _).ne'
          field_simp [hne]
  have hf_meas : Measurable f :=
    (measurable_nwKernel α lam t₁ x₁).sub (measurable_nwKernel α lam t₂ x₂)
  have hU_int_fn : Integrable (fun z : ℝ × ℝ ↦ f z ^ 2 * ∫ om, (U z om) ^ (2 * 7) ∂μ) ν := by
    have hm_int : Measurable (fun z : ℝ × ℝ ↦ ∫ om, (U z om) ^ (2 * 7) ∂μ) :=
      (hU_meas.pow_const (2 * 7)).stronglyMeasurable.integral_prod_right'.measurable
    refine (hf_bd.1.const_mul B).mono' ((hf_meas.pow_const 2).mul hm_int).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _))]
    calc f z ^ 2 * ∫ om, (U z om) ^ (2 * 7) ∂μ
        ≤ f z ^ 2 * B := mul_le_mul_of_nonneg_left (hU_mom z).2 (sq_nonneg _)
      _ = B * f z ^ 2 := mul_comm _ _
  obtain ⟨_, hbdg⟩ := walsh_integral_bdg_kernel_mul hJ (m := 7) (by norm_num) hf_bd.1 hpred_sub
    hU_meas.aestronglyMeasurable
    (.of_forall fun z _ ↦ integrable_pow_even_of_memLp (by norm_num) (hU_mom z).1) hU_int_fn
  have hcongr : ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t₁ x₁) om -
        J (lineNarrowWedgeMildIntegrand α lam Z t₂ x₂) om) ^ (2 * 7) ∂μ =
      ∫ om, (J (fun z om ↦ f z * U z om) om) ^ (2 * 7) ∂μ :=
    integral_congr_ae (hJ_sub.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
  rw [hcongr]
  refine hbdg.trans ?_
  have hfac2_le : ∫ z, f z ^ 2 * ∫ om, (U z om) ^ (2 * 7) ∂μ ∂ν ≤ B * ∫ z, f z ^ 2 ∂ν := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_mono hU_int_fn (hf_bd.1.const_mul B) fun z ↦
      (mul_le_mul_of_nonneg_left (hU_mom z).2 (sq_nonneg _)).trans_eq (mul_comm _ _)
  let d : ℝ := |t₁.val - t₂.val| + |x₁ - x₂|
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hd_le : d ≤ T + 1 := by
    have hdx : |x₁ - x₂| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩
    have hdt : |t₁.val - t₂.val| ≤ T :=
      abs_le.mpr ⟨by linarith [t₁.property.1, t₂.property.2], by linarith [t₁.property.2,
          t₂.property.1]⟩
    dsimp only [d]; linarith
  have hpow7 : (∫ z, f z ^ 2 ∂ν) ^ 7 ≤ (C_ker j) ^ 7 * √(T + 1) * d ^ (3 : ℝ) := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hf_bd.2 7
    rw [mul_pow] at h1
    have hsq7 : (√(|t₁.val - t₂.val| + |x₁ - x₂|)) ^ 7 = √d * d ^ (3 : ℝ) := by
      have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast, show (7 : ℕ) = 1 + 2 * 3 by norm_num, pow_add, pow_one,
        pow_mul, Real.sq_sqrt hd_nn]
    rw [hsq7] at h1
    calc (∫ z, f z ^ 2 ∂ν) ^ 7
        ≤ C_ker j ^ 7 * (√d * d ^ (3 : ℝ)) := h1
      _ ≤ C_ker j ^ 7 * (√(T + 1) * d ^ (3 : ℝ)) := by gcongr
      _ = C_ker j ^ 7 * √(T + 1) * d ^ (3 : ℝ) := by ring
  calc walshBdgConst 7 * (∫ z, f z ^ 2 ∂ν) ^ (7 - 1) *
        ∫ z, f z ^ 2 * ∫ om, (U z om) ^ (2 * 7) ∂μ ∂ν
      ≤ walshBdgConst 7 * (∫ z, f z ^ 2 ∂ν) ^ 6 * (B * ∫ z, f z ^ 2 ∂ν) :=
        mul_le_mul_of_nonneg_left hfac2_le (mul_nonneg (walshBdgConst_pos 7).le
          (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
    _ = walshBdgConst 7 * B * (∫ z, f z ^ 2 ∂ν) ^ 7 := by ring
    _ ≤ walshBdgConst 7 * B * (C_ker j ^ 7 * √(T + 1) * d ^ (3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow7 (mul_nonneg (walshBdgConst_pos 7).le hB)
    _ = A j * d ^ (3 : ℝ) := by dsimp only [A]; ring

/-- Weighted $L^2$ difference contraction bound for the narrow-wedge Walsh convolution:
if $\mathbb{E}[(Z_1(s, y) - Z_2(s, y))^2] \le D e^{\gamma s} G_\alpha(s, y)^2$, then
$\mathbb{E}[(J(H_1) - J(H_2))^2] \le
(\lambda^2 / (2 \sqrt{\pi\alpha})) D e^{\gamma t} G_\alpha(t, x)^2
(\sqrt{t} \int_0^t e^{-\gamma (t - s)} ((t - s) s)^{-1/2}\,ds)$. -/
theorem walsh_narrowWedgeMild_diff_L2_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁_meas : Measurable Z₁) (hZ₂_meas : Measurable Z₂)
    (hpred₁ : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z₁ t x))
    (hpred₂ : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z₂ t x))
    {D γ : ℝ} (_hD : 0 ≤ D) (hγ : 0 ≤ γ)
    (hdiff : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z₁ om s y - Z₂ om s y) 2 μ ∧
        ∫ om, (Z₁ om s y - Z₂ om s y) ^ 2 ∂μ ≤
          D * Real.exp (γ * s.val) * lineHeatKernel α s.val y ^ 2)
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z₁ t x) om -
        J (lineNarrowWedgeMildIntegrand α lam Z₂ t x) om) ^ 2 ∂μ ≤
      (lam ^ 2 / (2 * √(Real.pi * α))) * D * Real.exp (γ * t.val) *
        lineHeatKernel α t.val x ^ 2 *
        (√t.val * ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√((t.val -
            s) * s))⁻¹) := by
  let ν := posHalfLineSpaceTimeMeasure
  let H₁ := lineNarrowWedgeMildIntegrand α lam Z₁ t x
  let H₂ := lineNarrowWedgeMildIntegrand α lam Z₂ t x
  have hsub := hJ.map_sub (hpred₁ t x) (hpred₂ t x)
  have hiso := (hJ.isometry (H₁ - H₂) ((hpred₁ t x).sub (hpred₂ t x))).2.2
  have hL : ∫ om, (J H₁ om - J H₂ om) ^ 2 ∂μ =
      ∫ p : (ℝ × ℝ) × Ω, ((H₁ - H₂) p.1 p.2) ^ 2 ∂(ν.prod μ) := by
    rw [← hiso]
    refine integral_congr_ae (hsub.symm.mono fun om hom ↦ ?_)
    have heq : J H₁ om - J H₂ om = J (H₁ - H₂) om := hom
    dsimp only; rw [heq]
  rw [hL]
  let f := nwKernel α lam t x
  let dU : ℝ × ℝ → Ω → ℝ := fun z om ↦
    (Z₁ om (clampIoc hT z.1) z.2 - Z₂ om (clampIoc hT z.1) z.2) /
      lineHeatKernel α (clampIoc hT z.1).val z.2
  have hH_eq : ∀ p : (ℝ × ℝ) × Ω, ((H₁ - H₂) p.1 p.2) ^ 2 = f p.1 ^ 2 * (dU p.1 p.2) ^ 2 :=
    fun p ↦ by
      change (H₁ p.1 p.2 - H₂ p.1 p.2) ^ 2 = _
      dsimp only [H₁, H₂]
      rw [lineNarrowWedgeMildIntegrand_eq_nwKernel_mul hα hT lam Z₁ t x,
        lineNarrowWedgeMildIntegrand_eq_nwKernel_mul hα hT lam Z₂ t x]
      dsimp only [f, dU]; ring
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × Ω ↦ f p.1 ^ 2 * (dU p.1 p.2) ^ 2) (ν.prod μ) :=
    (((hpred₁ t x).sub (hpred₂ t x)).memLp.integrable_sq).congr (.of_forall hH_eq)
  have heq_int : ∫ p : (ℝ × ℝ) × Ω, ((H₁ - H₂) p.1 p.2) ^ 2 ∂(ν.prod μ) =
      ∫ z : ℝ × ℝ, f z ^ 2 * ∫ om, (dU z om) ^ 2 ∂μ ∂ν := by
    rw [integral_congr_ae (.of_forall hH_eq), integral_prod _ hint_prod]
    exact integral_congr_ae (.of_forall fun z ↦ integral_const_mul (f z ^ 2) _)
  rw [heq_int]
  have hint_z : Integrable (fun z : ℝ × ℝ ↦ f z ^ 2 * ∫ om, (dU z om) ^ 2 ∂μ) ν :=
    hint_prod.integral_prod_left.congr (.of_forall fun z ↦ integral_const_mul (f z ^ 2) _)
  dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hint_z]
  have hstep_s : ∀ s ∈ Ioi (0 : ℝ),
      (∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (dU (s, y) om) ^ 2 ∂μ) ≤
      (Ioo 0 t.val).indicator
        (fun s ↦ ((lam ^ 2 / (2 * √(Real.pi * α))) * D * Real.exp (γ * t.val) *
          lineHeatKernel α t.val x ^ 2 * √t.val) *
          (Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹)) s := fun s _ ↦ by
    by_cases hs : 0 < s ∧ s < t.val
    · rw [indicator_of_mem hs]
      have hs_mem : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans t.property.2⟩
      have hdom_y : Integrable (fun y : ℝ ↦ (lam ^ 2 * D * Real.exp (γ * s)) *
          (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2)) :=
        (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul _
      have hdU_sq : ∀ y : ℝ, ∫ om, (dU (s, y) om) ^ 2 ∂μ ≤ D * Real.exp (γ * s) := fun y ↦ by
        have hGpos : 0 < lineHeatKernel α s y := lineHeatKernel_pos hα hs.1 y
        have hpow_eq : (fun om ↦ (dU (s, y) om) ^ 2) = fun om ↦
            (lineHeatKernel α s y ^ 2)⁻¹ * (Z₁ om ⟨s, hs_mem⟩ y - Z₂ om ⟨s, hs_mem⟩ y) ^ 2 := by
          ext om; dsimp only [dU]; rw [clampIoc_of_mem hT hs_mem, div_pow, div_eq_inv_mul]
        rw [hpow_eq, integral_const_mul]
        calc (lineHeatKernel α s y ^ 2)⁻¹ *
              ∫ om, (Z₁ om ⟨s, hs_mem⟩ y - Z₂ om ⟨s, hs_mem⟩ y) ^ 2 ∂μ
            ≤ (lineHeatKernel α s y ^ 2)⁻¹ * (D * Real.exp (γ * s) * lineHeatKernel α s y ^ 2) :=
              mul_le_mul_of_nonneg_left (hdiff ⟨s, hs_mem⟩ y).2 (by positivity)
          _ = D * Real.exp (γ * s) := by
              have hne : lineHeatKernel α s y ^ 2 ≠ 0 := (pow_pos hGpos 2).ne'
              field_simp [hne]
      have hdU_meas : Measurable (fun p : ℝ × Ω ↦ dU (s, p.1) p.2) :=
        (((measurable_eval_Ioc_path hZ₁_meas).comp
          (((measurable_const (a := clampIoc hT s)).prodMk measurable_fst).prodMk
            measurable_snd)).sub
          ((measurable_eval_Ioc_path hZ₂_meas).comp
            (((measurable_const (a := clampIoc hT s)).prodMk measurable_fst).prodMk
              measurable_snd))).div
          ((measurable_lineHeatKernel α).comp
            ((measurable_const (a := (clampIoc hT s).val)).prodMk measurable_fst))
      have hi_y : Integrable (fun y : ℝ ↦ f (s, y) ^ 2 * ∫ om, (dU (s, y) om) ^ 2 ∂μ) := by
        refine hdom_y.mono'
          ((((measurable_nwKernel α lam t x).comp
            (measurable_const.prodMk measurable_id)).pow_const 2).mul
            ((hdU_meas.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)
          ).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))]
        dsimp only [f, nwKernel]; rw [ite_eq_left hs]
        calc (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
              ∫ om, (dU (s, y) om) ^ 2 ∂μ
            ≤ (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
                (D * Real.exp (γ * s)) := mul_le_mul_of_nonneg_left (hdU_sq y) (sq_nonneg _)
          _ = lam ^ 2 * D * Real.exp (γ * s) *
                (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by ring
      have h1 := integral_mono hi_y hdom_y fun y ↦ by
        dsimp only [f, nwKernel]; rw [ite_eq_left hs]
        calc (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
              ∫ om, (dU (s, y) om) ^ 2 ∂μ
            ≤ (lam * lineHeatKernel α (t.val - s) (x - y) * lineHeatKernel α s y) ^ 2 *
                (D * Real.exp (γ * s)) := mul_le_mul_of_nonneg_left (hdU_sq y) (sq_nonneg _)
          _ = lam ^ 2 * D * Real.exp (γ * s) *
                (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by ring
      rw [MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x] at h1
      have hex_γ : Real.exp (γ * s) = Real.exp (γ * t.val) * Real.exp (-(γ * (t.val - s))) := by
        rw [← Real.exp_add]; congr 1; ring
      refine h1.trans (le_of_eq ?_); rw [hex_γ]; ring
    · rw [indicator_of_notMem hs]
      have h0 : ∀ y, f (s, y) ^ 2 * ∫ om, (dU (s, y) om) ^ 2 ∂μ = 0 := fun y ↦ by
        dsimp only [f, nwKernel]; rw [ite_eq_right hs]; simp
      simp [h0]
  have hbase : IntegrableOn (fun s : ℝ ↦ (√((t.val - s) * s))⁻¹) (Ioo 0 t.val) := by
    simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt t.property.1
  have hint_rhs : IntegrableOn
      ((Ioo 0 t.val).indicator fun s ↦ ((lam ^ 2 / (2 * √(Real.pi * α))) * D *
        Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 2 * √t.val) *
        (Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹)) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
    refine (hbase.mono' ?_ ?_).const_mul _
    · exact ((Real.continuous_exp.comp (by fun_prop)).measurable.mul
        ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have he : Real.exp (-(γ * (t.val - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg ((t.val - s) * s))]
  have hmono := setIntegral_mono_on hint_z.integral_prod_left hint_rhs measurableSet_Ioi hstep_s
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    MeasureTheory.integral_const_mul] at hmono
  refine hmono.trans (le_of_eq ?_); ring

end NarrowWedgeConvolutionBounds

end ProbabilityTheory
