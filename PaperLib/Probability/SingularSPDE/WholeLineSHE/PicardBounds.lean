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
# Moment and Increment Estimates for the Whole-Line Walsh Convolution

Weighted $L^{2m}$ moment bounds, 2D Kolmogorov $L^{14}$ increment bounds ($m = 7$, exponent
$q = 3$), and weighted $L^2$ difference contraction bounds for `lineSheMildIntegrand`.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 2. $L^{2m}$ Moment and 2D Increment Estimates for the Whole-Line Walsh Convolution -/

section WholeLineConvolutionBounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private noncomputable def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  if hs : s ∈ Icc (0 : ℝ) T then ⟨s, hs⟩ else ⟨0, le_rfl, hT⟩

private lemma measurable_clampIcc {T : ℝ} (hT : 0 ≤ T) : Measurable (clampIcc hT) :=
  Measurable.dite measurable_id
    (measurable_const : Measurable fun _ : {s : ℝ // s ∉ Icc (0 : ℝ) T} ↦ (⟨0, le_rfl, hT⟩ :
      Icc (0 : ℝ) T))
    measurableSet_Icc

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    clampIcc hT s = ⟨s, hs⟩ := dite_eq_left hs

private noncomputable def wholeLineKernel {T : ℝ} (α lam : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 < t.val then lam * lineHeatKernel α (t.val - z.1) (x - z.2) else 0

private lemma measurable_wholeLineKernel {T : ℝ} (α lam : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    Measurable (wholeLineKernel α lam t x) := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < t.val} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  exact (measurable_const.mul ((measurable_lineHeatKernel α).comp
    ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))).ite
    hm measurable_const

omit mΩ in
private lemma lineSheMildIntegrand_eq_kernel_mul {T : ℝ} (hT : 0 ≤ T) (α lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (t : Icc (0 : ℝ) T) (x : ℝ) :
    lineSheMildIntegrand α lam Z t x =
      fun z om ↦ wholeLineKernel α lam t x z * Z om (clampIcc hT z.1) z.2 := by
  ext z om
  rw [lineSheMildIntegrand_def]
  dsimp only [wholeLineKernel]
  by_cases h : 0 < z.1 ∧ z.1 < t.val
  · have hle : 0 < z.1 ∧ z.1 ≤ t.val := ⟨h.1, h.2.le⟩
    have hmem : z.1 ∈ Icc (0 : ℝ) T := ⟨h.1.le, h.2.le.trans t.property.2⟩
    rw [dite_eq_left hle, ite_eq_left h, clampIcc_of_mem hT hmem]
  · rw [ite_eq_right h, zero_mul]
    by_cases hle : 0 < z.1 ∧ z.1 ≤ t.val
    · have hker0 : lineHeatKernel α (t.val - z.1) (x - z.2) = 0 :=
        lineHeatKernel_of_time_nonpos (by linarith [hle.2, not_lt.mp fun hlt ↦ h ⟨hle.1, hlt⟩]) α _
      rw [dite_eq_left hle, hker0, mul_zero, zero_mul]
    · exact dite_eq_right hle

private lemma integrable_wholeLineKernel_sq_mul_exp {T α lam : ℝ} (hα : 0 < α) {a : ℝ} (ha : 0 ≤ a)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ wholeLineKernel α lam t x z ^ 2 * Real.exp (a * |z.2|))
      posHalfLineSpaceTimeMeasure ∧
    ∫ z : ℝ × ℝ, wholeLineKernel α lam t x z ^ 2 * Real.exp (a * |z.2|)
        ∂posHalfLineSpaceTimeMeasure ≤
      lam ^ 2 * (Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α)) * (2 * √t.val) *
        Real.exp (a * |x|) := by
  let ν := posHalfLineSpaceTimeMeasure
  let F : ℝ × ℝ → ℝ := fun z ↦ wholeLineKernel α lam t x z ^ 2 * Real.exp (a * |z.2|)
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ by dsimp only [F]; positivity
  have hF_meas : Measurable F :=
    ((measurable_wholeLineKernel α lam t x).pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (continuous_abs.measurable.comp measurable_snd)))
  have hinner_eq : ∀ s : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (F (s, y)) =
      if 0 < s ∧ s < t.val then
        ENNReal.ofReal (lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t.val - s) (x - y) ^ 2 *
          Real.exp (a * |y|))
      else 0 := fun s ↦ by
    by_cases hs : 0 < s ∧ s < t.val
    · rw [ite_eq_left hs]
      have hts : 0 < t.val - s := sub_pos.mpr hs.2
      have hcongr : ∀ y : ℝ, ENNReal.ofReal (F (s, y)) = ENNReal.ofReal
          (lam ^ 2 * (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|))) := fun y ↦ by
        dsimp only [F, wholeLineKernel]; rw [ite_eq_left hs]; congr 1; ring
      rw [lintegral_congr hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts a x).const_mul (lam ^ 2))
        (.of_forall fun y ↦ by positivity), MeasureTheory.integral_const_mul]
    · rw [ite_eq_right hs]
      have h0 : ∀ y, ENNReal.ofReal (F (s, y)) = 0 := fun y ↦ by
        dsimp only [F, wholeLineKernel]; rw [ite_eq_right hs]; simp
      simp [h0]
  have hlint_le : ∫⁻ z, ENNReal.ofReal (F z) ∂ν ≤
      ENNReal.ofReal (lam ^ 2 * (Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α)) * (2 * √t.val) *
        Real.exp (a * |x|)) := by
    dsimp only [ν]
    rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hF_meas.ennreal_ofReal.aemeasurable]
    simp_rw [hinner_eq]
    have hle_s : ∀ s ∈ Ioi (0 : ℝ),
        (if 0 < s ∧ s < t.val then
          ENNReal.ofReal (lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t.val - s) (x - y) ^ 2 *
            Real.exp (a * |y|))
        else 0) ≤
        (Ioo 0 t.val).indicator
          (fun s ↦ ENNReal.ofReal ((lam ^ 2 * (Real.exp (a ^ 2 * α * t.val / 4) /
            √(Real.pi * α)) * Real.exp (a * |x|)) * (√(t.val - s))⁻¹)) s := fun s _ ↦ by
      by_cases hs : 0 < s ∧ s < t.val
      · rw [ite_eq_left hs, indicator_of_mem hs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hts : 0 < t.val - s := sub_pos.mpr hs.2
        have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts ha x
        have hex : Real.exp (a ^ 2 * α * (t.val - s) / 4) ≤ Real.exp (a ^ 2 * α * t.val / 4) :=
          Real.exp_le_exp.mpr (by
            have hpos : 0 ≤ a ^ 2 * α := by positivity
            nlinarith [hs.1])
        calc lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)
            ≤ lam ^ 2 * ((Real.exp (a ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α * (t.val - s))) *
                Real.exp (a * |x|)) := mul_le_mul_of_nonneg_left hk (sq_nonneg _)
          _ ≤ lam ^ 2 * ((Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α * (t.val - s))) *
                Real.exp (a * |x|)) := by gcongr
          _ = (lam ^ 2 * (Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α)) *
                Real.exp (a * |x|)) * (√(t.val - s))⁻¹ := by
              rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
              have hne1 : √(Real.pi * α) ≠ 0 := by positivity
              have hne2 : √(t.val - s) ≠ 0 := by positivity
              field_simp [hne1, hne2]
      · rw [ite_eq_right hs, indicator_of_notMem hs]
    refine (setLIntegral_mono' measurableSet_Ioi hle_s).trans ?_
    rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    have hint_rhs : IntegrableOn (fun s : ℝ ↦ (lam ^ 2 * (Real.exp (a ^ 2 * α * t.val / 4) /
        √(Real.pi * α)) * Real.exp (a * |x|)) * (√(t.val - s))⁻¹) (Ioo 0 t.val) :=
      (integrableOn_inv_sqrt_sub t.property.1).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (.of_forall fun _ ↦ by positivity),
      MeasureTheory.integral_const_mul, integral_Ioo_inv_sqrt_sub t.property.1]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hF_int : Integrable F ν := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hF_nn)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

private lemma integral_wholeLineKernel_sq {T α lam : ℝ} (hα : 0 < α)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ wholeLineKernel α lam t x z ^ 2) posHalfLineSpaceTimeMeasure ∧
    ∫ z : ℝ × ℝ, wholeLineKernel α lam t x z ^ 2 ∂posHalfLineSpaceTimeMeasure =
      lam ^ 2 * (√t.val / √(Real.pi * α)) := by
  let ν := posHalfLineSpaceTimeMeasure
  have h0 := (integrable_wholeLineKernel_sq_mul_exp (lam := lam) hα le_rfl t x).1
  have hsq_int : Integrable (fun z : ℝ × ℝ ↦ wholeLineKernel α lam t x z ^ 2) ν := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using h0
  refine ⟨hsq_int, ?_⟩
  rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hsq_int]
  have heq_s : ∀ s ∈ Ioi (0 : ℝ),
      (∫ y : ℝ, wholeLineKernel α lam t x (s, y) ^ 2) =
      (Ioc 0 t.val).indicator
        (fun s ↦ lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t.val - s) (x - y) ^ 2) s := fun s hs ↦ by
    by_cases hlt : s < t.val
    · have hmem : s ∈ Ioc (0 : ℝ) t.val := ⟨hs, hlt.le⟩
      rw [indicator_of_mem hmem]
      have hcongr : (fun y : ℝ ↦ wholeLineKernel α lam t x (s, y) ^ 2) =
          fun y ↦ lam ^ 2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
        ext y; dsimp only [wholeLineKernel]; rw [ite_eq_left ⟨hs, hlt⟩]; ring
      rw [hcongr, MeasureTheory.integral_const_mul]
    · by_cases hle : s ≤ t.val
      · have heq : s = t.val := le_antisymm hle (not_lt.mp hlt)
        rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t.val from ⟨hs, hle⟩), heq, sub_self]
        have h0' : ∀ y, wholeLineKernel α lam t x (t.val, y) ^ 2 = 0 := fun y ↦ by
          dsimp only [wholeLineKernel]; simp
        simp [h0']
      · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t.val from fun h ↦ hle h.2)]
        have h0' : ∀ y, wholeLineKernel α lam t x (s, y) ^ 2 = 0 := fun y ↦ by
          dsimp only [wholeLineKernel]; rw [ite_eq_right fun h ↦ hlt h.2]; simp
        simp [h0']
  rw [setIntegral_congr_fun measurableSet_Ioi heq_s,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    MeasureTheory.integral_const_mul, integral_Ioc_lineHeatKernel_sq hα t.property.1 x]

/-- Weighted $L^{2m}$ moment estimate for the whole-line Walsh stochastic convolution:
if $\mathbb{E}[Z(s, y)^{2m}] \le B e^{\gamma s} e^{a |y|}$, then
$\mathbb{E}[J(\mathrm{lineSheMildIntegrand}\,Z\,t\,x)^{2m}] \le
C_m \cdot (\lambda^2 \sqrt{T} / \sqrt{\pi\alpha})^{m-1} \cdot
(\lambda^2 e^{a^2 \alpha T / 4} / \sqrt{\pi\alpha}) \cdot B e^{\gamma t} e^{a |x|}
\int_0^t e^{-\gamma(t - s)} (t - s)^{-1/2}\,ds$. -/
theorem walsh_lineSheMild_moment_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {m : ℕ} (hm : 1 ≤ m) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_meas : Measurable Z)
    (hZ_ad : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s y) =ᵐ[μ] Y)
    {B γ a : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hZ_mom : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om s y) ^ (2 * m) ∂μ ≤ B * Real.exp (γ * s.val) * Real.exp (a * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
    MemLp (J (lineSheMildIntegrand α lam Z t x)) ((2 * m : ℕ) : ℝ≥0∞) μ ∧
    ∫ om, (J (lineSheMildIntegrand α lam Z t x) om) ^ (2 * m) ∂μ ≤
      walshBdgConst m * (lam ^ 2 * √T / √(Real.pi * α)) ^ (m - 1) *
        (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
        B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
        ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹ := by
  let ν := posHalfLineSpaceTimeMeasure
  have hZ_2 : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧
        ∫ om, (Z om s y) ^ 2 ∂μ ≤
          (2 * ((B * Real.exp (γ * T)) ^ ((1 : ℝ) / m) + 1)) * Real.exp (a * |y|) := fun s y ↦ by
    have hm_s := hZ_mom s y
    refine ⟨memLp_two_of_memLp_even hm hm_s.1, ?_⟩
    have h2 := integral_sq_le_two_mul_rpow_pow_even hm hm_s.1
    have hex1 : Real.exp (γ * s.val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.property.2 hγ)
    have hprod : ∫ om, (Z om s y) ^ (2 * m) ∂μ ≤ (B * Real.exp (γ * T)) * Real.exp (a * |y|) :=
      hm_s.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex1 hB)
        (Real.exp_pos _).le)
    have hpow : (∫ om, (Z om s y) ^ (2 * m) ∂μ) ^ ((1 : ℝ) / m) ≤
        (B * Real.exp (γ * T)) ^ ((1 : ℝ) / m) * Real.exp (a * |y|) := by
      have hr : (Real.exp (a * |y|)) ^ ((1 : ℝ) / m) ≤ Real.exp (a * |y|) := by
        rw [← Real.exp_mul]
        refine Real.exp_le_exp.mpr ?_
        have hm1 : (1 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
        nlinarith [mul_nonneg ha (abs_nonneg y)]
      calc (∫ om, (Z om s y) ^ (2 * m) ∂μ) ^ ((1 : ℝ) / m)
          ≤ ((B * Real.exp (γ * T)) * Real.exp (a * |y|)) ^ ((1 : ℝ) / m) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)
              hprod (by positivity)
        _ = (B * Real.exp (γ * T)) ^ ((1 : ℝ) / m) * (Real.exp (a * |y|)) ^ ((1 : ℝ) / m) :=
            Real.mul_rpow (by positivity) (Real.exp_pos _).le
        _ ≤ (B * Real.exp (γ * T)) ^ ((1 : ℝ) / m) * Real.exp (a * |y|) :=
            mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg (by positivity) _)
    calc ∫ om, (Z om s y) ^ 2 ∂μ
        ≤ 2 * ((B * Real.exp (γ * T)) ^ ((1 : ℝ) / m) * Real.exp (a * |y|)) :=
          h2.trans (mul_le_mul_of_nonneg_left hpow zero_le_two)
      _ ≤ (2 * ((B * Real.exp (γ * T)) ^ ((1 : ℝ) / m) + 1)) * Real.exp (a * |y|) := by
          nlinarith [Real.exp_pos (a * |y|)]
  have hH_lp := (memLp_lineSheMildIntegrand (lam := lam) hα hZ_meas
    (by positivity) ha hZ_2 t x).1
  have hH_pred : IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) :=
    isLinePredictableWalshIntegrand_lineSheMildIntegrand hZ_ad hH_lp
  let f : ℝ × ℝ → ℝ := wholeLineKernel α lam t x
  let Zf : ℝ × ℝ → Ω → ℝ := fun z om ↦ Z om (clampIcc hT.le z.1) z.2
  have hH_eq : lineSheMildIntegrand α lam Z t x = fun z om ↦ f z * Zf z om :=
    lineSheMildIntegrand_eq_kernel_mul hT.le α lam Z t x
  have hZf_meas : Measurable (Function.uncurry Zf) :=
    (measurable_eval_Icc_path hZ_meas).comp
      ((((measurable_clampIcc hT.le).comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hf_sq := integral_wholeLineKernel_sq (lam := lam) hα t x
  have hZ_dom : Integrable (fun z : ℝ × ℝ ↦
      (B * Real.exp (γ * T)) * (f z ^ 2 * Real.exp (a * |z.2|))) ν :=
    (integrable_wholeLineKernel_sq_mul_exp (lam := lam) hα ha t x).1.const_mul _
  have hZ_int_fn : Integrable (fun z : ℝ × ℝ ↦ f z ^ 2 * ∫ om, (Zf z om) ^ (2 * m) ∂μ) ν := by
    have hm_int : Measurable (fun z : ℝ × ℝ ↦ ∫ om, (Zf z om) ^ (2 * m) ∂μ) :=
      (hZf_meas.pow_const (2 * m)).stronglyMeasurable.integral_prod_right'.measurable
    refine hZ_dom.mono'
      (((measurable_wholeLineKernel α lam t x).pow_const 2).mul hm_int).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _))]
    have hmz := (hZ_mom (clampIcc hT.le z.1) z.2).2
    have hex : Real.exp (γ * (clampIcc hT.le z.1).val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clampIcc hT.le z.1).property.2 hγ)
    calc f z ^ 2 * ∫ om, (Zf z om) ^ (2 * m) ∂μ
        ≤ f z ^ 2 * (B * Real.exp (γ * T) * Real.exp (a * |z.2|)) :=
          mul_le_mul_of_nonneg_left (hmz.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hex hB) (Real.exp_pos _).le)) (sq_nonneg _)
      _ = B * Real.exp (γ * T) * (f z ^ 2 * Real.exp (a * |z.2|)) := by ring
  have hH_pred' : IsLinePredictableWalshIntegrand μ ℱ T fun z om ↦ f z * Zf z om := by
    rwa [← hH_eq]
  obtain ⟨hmem, hbdg⟩ := walsh_integral_bdg_kernel_mul hJ hm hf_sq.1 hH_pred'
    hZf_meas.aestronglyMeasurable
    (.of_forall fun z _ ↦ integrable_pow_even_of_memLp hm (hZ_mom (clampIcc hT.le z.1) z.2).1)
    hZ_int_fn
  rw [← hH_eq] at hmem hbdg
  refine ⟨hH_pred, hmem, hbdg.trans ?_⟩
  have hfac1 : (∫ z, f z ^ 2 ∂ν) ^ (m - 1) ≤ (lam ^ 2 * √T / √(Real.pi * α)) ^ (m - 1) := by
    rw [hf_sq.2]
    refine pow_le_pow_left₀ (by positivity) ?_ (m - 1)
    have hsq : √t.val ≤ √T := Real.sqrt_le_sqrt t.property.2
    calc lam ^ 2 * (√t.val / √(Real.pi * α))
        = lam ^ 2 * √t.val / √(Real.pi * α) := by ring
      _ ≤ lam ^ 2 * √T / √(Real.pi * α) := by gcongr
  have hfac2 : ∫ z, f z ^ 2 * ∫ om, (Zf z om) ^ (2 * m) ∂μ ∂ν ≤
      (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
        B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
        ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹ := by
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hZ_int_fn]
    have hstep_s : ∀ s ∈ Ioi (0 : ℝ),
        (∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (Zf (s, y) om) ^ (2 * m) ∂μ) ≤
        (Ioo 0 t.val).indicator
          (fun s ↦ (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
            B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
            (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹)) s := fun s _ ↦ by
      by_cases hs : 0 < s ∧ s < t.val
      · rw [indicator_of_mem hs]
        have hts : 0 < t.val - s := sub_pos.mpr hs.2
        have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
        have hdom_y : Integrable (fun y : ℝ ↦ (lam ^ 2 * B * Real.exp (γ * s)) *
            (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|))) :=
          (integrable_lineHeatKernel_sq_mul_exp_abs hα hts a x).const_mul _
        have hi_y : Integrable (fun y : ℝ ↦ f (s, y) ^ 2 * ∫ om, (Zf (s, y) om) ^ (2 * m) ∂μ) := by
          have hm_y : Measurable (fun y : ℝ ↦ ∫ om, (Zf (s, y) om) ^ (2 * m) ∂μ) :=
            ((hZf_meas.comp ((measurable_const.prodMk measurable_fst).prodMk
              measurable_snd)).pow_const (2 * m)).stronglyMeasurable.integral_prod_right'.measurable
          refine hdom_y.mono'
            ((((measurable_wholeLineKernel α lam t x).comp
              (measurable_const.prodMk measurable_id)).pow_const 2).mul hm_y).aestronglyMeasurable
            (.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _))]
          dsimp only [f, Zf, wholeLineKernel]; rw [ite_eq_left hs, clampIcc_of_mem hT.le hs_mem]
          have hmy := (hZ_mom ⟨s, hs_mem⟩ y).2
          calc (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
                ∫ om, (Z om ⟨s, hs_mem⟩ y) ^ (2 * m) ∂μ
              ≤ (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
                  (B * Real.exp (γ * s) * Real.exp (a * |y|)) :=
                mul_le_mul_of_nonneg_left hmy (sq_nonneg _)
            _ = lam ^ 2 * B * Real.exp (γ * s) *
                  (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)) := by ring
        have h1 : ∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (Zf (s, y) om) ^ (2 * m) ∂μ ≤
            ∫ y : ℝ, (lam ^ 2 * B * Real.exp (γ * s)) *
              (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)) :=
          integral_mono hi_y hdom_y fun y ↦ by
            dsimp only [f, Zf, wholeLineKernel]; rw [ite_eq_left hs, clampIcc_of_mem hT.le hs_mem]
            have hmy := (hZ_mom ⟨s, hs_mem⟩ y).2
            calc (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
                  ∫ om, (Z om ⟨s, hs_mem⟩ y) ^ (2 * m) ∂μ
                ≤ (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
                    (B * Real.exp (γ * s) * Real.exp (a * |y|)) :=
                  mul_le_mul_of_nonneg_left hmy (sq_nonneg _)
              _ = lam ^ 2 * B * Real.exp (γ * s) *
                    (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)) := by ring
        rw [MeasureTheory.integral_const_mul] at h1
        have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts ha x
        have hex_t : Real.exp (a ^ 2 * α * (t.val - s) / 4) ≤ Real.exp (a ^ 2 * α * T / 4) :=
          Real.exp_le_exp.mpr (by
            have hpos : 0 ≤ a ^ 2 * α := by positivity
            nlinarith [hs.1, t.property.2])
        have hex_γ : Real.exp (γ * s) = Real.exp (γ * t.val) * Real.exp (-(γ * (t.val - s))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (Zf (s, y) om) ^ (2 * m) ∂μ
            ≤ lam ^ 2 * B * Real.exp (γ * s) *
                ((Real.exp (a ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α * (t.val - s))) *
                  Real.exp (a * |x|)) :=
              h1.trans (mul_le_mul_of_nonneg_left hk (by positivity))
          _ ≤ lam ^ 2 * B * Real.exp (γ * s) *
                ((Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α * (t.val - s))) *
                  Real.exp (a * |x|)) := by gcongr
          _ = (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
                B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
                (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) := by
              rw [hex_γ, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
              have hne1 : √(Real.pi * α) ≠ 0 := by positivity
              have hne2 : √(t.val - s) ≠ 0 := by positivity
              field_simp [hne1, hne2]
      · rw [indicator_of_notMem hs]
        have h0 : ∀ y, f (s, y) ^ 2 * ∫ om, (Zf (s, y) om) ^ (2 * m) ∂μ = 0 := fun y ↦ by
          dsimp only [f, wholeLineKernel]; rw [ite_eq_right hs]; simp
        simp [h0]
    have hint_rhs : IntegrableOn
        ((Ioo 0 t.val).indicator fun s ↦ (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
          B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
          (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹)) (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
        inter_eq_left.mpr Ioo_subset_Ioi_self]
      refine ((integrableOn_inv_sqrt_sub t.property.1).mono' ?_ ?_).const_mul _
      · exact ((Real.continuous_exp.comp (by fun_prop)).measurable.mul
          ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (by positivity)]
        have he : Real.exp (-(γ * (t.val - s))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (t.val - s))]
    have hmono := setIntegral_mono_on hZ_int_fn.integral_prod_left hint_rhs measurableSet_Ioi
      hstep_s
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      MeasureTheory.integral_const_mul] at hmono
    exact hmono
  calc walshBdgConst m * (∫ z, f z ^ 2 ∂ν) ^ (m - 1) *
        ∫ z, f z ^ 2 * ∫ om, (Zf z om) ^ (2 * m) ∂μ ∂ν
      ≤ walshBdgConst m * (lam ^ 2 * √T / √(Real.pi * α)) ^ (m - 1) *
        ((lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
          B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
          ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) := by
        have hbdg_nn := (walshBdgConst_pos m).le
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hbdg_nn) hfac2
          (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _)
            (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)) (by positivity)
    _ = _ := by ring

/-- Explicit box constant for the 2D Kolmogorov increment bound ($m = 7$, exponent $q = 3$) of
the whole-line Walsh stochastic convolution on $[0, T] \times [k, k + 1]$. -/
noncomputable def wholeLineIncBoxConst (α lam T B a : ℝ) (k : ℤ) : ℝ :=
  walshBdgConst 7 *
    (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi)))) ^ 6 *
    (4 * lam ^ 2 * B * (Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T) *
      Real.exp (a * (|(k : ℝ)| + 1)))

lemma wholeLineIncBoxConst_def (α lam T B a : ℝ) (k : ℤ) :
    wholeLineIncBoxConst α lam T B a k =
      walshBdgConst 7 *
        (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi)))) ^ 6 *
        (4 * lam ^ 2 * B * (Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T) *
          Real.exp (a * (|(k : ℝ)| + 1))) := rfl

lemma wholeLineIncBoxConst_nonneg {α lam T B a : ℝ} (hα : 0 < α) (hT : 0 < T) (hB : 0 ≤ B)
    (k : ℤ) : 0 ≤ wholeLineIncBoxConst α lam T B a k := by
  dsimp only [wholeLineIncBoxConst]
  have h1 := (walshBdgConst_pos 7).le
  positivity

/-- Monotonicity of `wholeLineIncBoxConst` in the box index distance $|k|$. -/
lemma wholeLineIncBoxConst_mono {α lam T B a : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hB : 0 ≤ B) (ha : 0 ≤ a) {k₁ k₂ : ℤ} (h : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) :
    wholeLineIncBoxConst α lam T B a k₁ ≤ wholeLineIncBoxConst α lam T B a k₂ := by
  dsimp only [wholeLineIncBoxConst]
  have h1 := (walshBdgConst_pos 7).le
  have hexp : Real.exp (a * (|(k₁ : ℝ)| + 1)) ≤ Real.exp (a * (|(k₂ : ℝ)| + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha)
  gcongr

private lemma integral_wholeLineKernel_sub_sq_le {T α lam : ℝ} (hα : 0 < α)
    {k : ℤ} {t₁ t₂ : Icc (0 : ℝ) T} (h21 : t₂.val ≤ t₁.val) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (hx₂ : x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    Integrable (fun z : ℝ × ℝ ↦ (wholeLineKernel α lam t₁ x₁ z - wholeLineKernel α lam t₂ x₂ z) ^ 2)
      posHalfLineSpaceTimeMeasure ∧
    ∫ z : ℝ × ℝ, (wholeLineKernel α lam t₁ x₁ z - wholeLineKernel α lam t₂ x₂ z) ^ 2
        ∂posHalfLineSpaceTimeMeasure ≤
      2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi))) *
        √(|t₁.val - t₂.val| + |x₁ - x₂|) := by
  let ν := posHalfLineSpaceTimeMeasure
  let f₁ := wholeLineKernel α lam t₁ x₁
  let f₂ := wholeLineKernel α lam t₂ x₂
  let fm := wholeLineKernel α lam t₂ x₁
  have hsq1 := (integral_wholeLineKernel_sq (lam := lam) hα t₁ x₁).1
  have hsq2 := (integral_wholeLineKernel_sq (lam := lam) hα t₂ x₂).1
  have hsqm := (integral_wholeLineKernel_sq (lam := lam) hα t₂ x₁).1
  have hdiff_int : ∀ g₁ g₂ : ℝ × ℝ → ℝ, Measurable g₁ → Measurable g₂ →
      Integrable (fun z ↦ g₁ z ^ 2) ν → Integrable (fun z ↦ g₂ z ^ 2) ν →
      Integrable (fun z ↦ (g₁ z - g₂ z) ^ 2) ν := fun g₁ g₂ hm₁ hm₂ hi₁ hi₂ ↦
    ((hi₁.add hi₂).const_mul 2).mono' ((hm₁.sub hm₂).pow_const 2).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (g₁ z + g₂ z)])
  have hi_12 : Integrable (fun z ↦ (f₁ z - f₂ z) ^ 2) ν :=
    hdiff_int f₁ f₂ (measurable_wholeLineKernel α lam t₁ x₁)
      (measurable_wholeLineKernel α lam t₂ x₂) hsq1 hsq2
  have hi_1m : Integrable (fun z ↦ (f₁ z - fm z) ^ 2) ν :=
    hdiff_int f₁ fm (measurable_wholeLineKernel α lam t₁ x₁)
      (measurable_wholeLineKernel α lam t₂ x₁) hsq1 hsqm
  have hi_m2 : Integrable (fun z ↦ (fm z - f₂ z) ^ 2) ν :=
    hdiff_int fm f₂ (measurable_wholeLineKernel α lam t₂ x₁)
      (measurable_wholeLineKernel α lam t₂ x₂) hsqm hsq2
  refine ⟨hi_12, ?_⟩
  have htri : ∫ z, (f₁ z - f₂ z) ^ 2 ∂ν ≤
      2 * ∫ z, (f₁ z - fm z) ^ 2 ∂ν + 2 * ∫ z, (fm z - f₂ z) ^ 2 ∂ν := by
    have hpt : ∀ z, (f₁ z - f₂ z) ^ 2 ≤ 2 * (f₁ z - fm z) ^ 2 + 2 * (fm z - f₂ z) ^ 2 := fun z ↦ by
      have heq : f₁ z - f₂ z = (f₁ z - fm z) + (fm z - f₂ z) := by ring
      rw [heq]; nlinarith [sq_nonneg ((f₁ z - fm z) - (fm z - f₂ z))]
    have hmono := integral_mono hi_12 ((hi_1m.const_mul 2).add (hi_m2.const_mul 2)) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hi_1m.const_mul 2) (hi_m2.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have htime : ∫ z, (f₁ z - fm z) ^ 2 ∂ν ≤
      lam ^ 2 * (√2 / √(Real.pi * α)) * √(t₁.val - t₂.val) := by
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hi_1m]
    have hstep : ∀ s ∈ Ioi (0 : ℝ),
        (∫ y : ℝ, (f₁ (s, y) - fm (s, y)) ^ 2) =
        (Ioc 0 t₁.val).indicator (fun s ↦
          if s ≤ t₂.val then
            lam ^ 2 * ∫ y : ℝ,
              (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2
          else lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2) s := fun s hs ↦ by
      by_cases hlt1 : s < t₁.val
      · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t₁.val from ⟨hs, hlt1.le⟩)]
        by_cases hlt2 : s < t₂.val
        · rw [ite_eq_left hlt2.le]
          have hcongr : (fun y : ℝ ↦ (f₁ (s, y) - fm (s, y)) ^ 2) = fun y ↦
              lam ^ 2 * (lineHeatKernel α (t₁.val - s) (x₁ - y) -
                lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2 := by
            ext y; dsimp only [f₁, fm, wholeLineKernel]
            rw [ite_eq_left ⟨hs, hlt1⟩, ite_eq_left ⟨hs, hlt2⟩]; ring
          rw [hcongr, MeasureTheory.integral_const_mul]
        · by_cases hle2 : s ≤ t₂.val
          · have heq : s = t₂.val := le_antisymm hle2 (not_lt.mp hlt2)
            rw [ite_eq_left hle2, heq, sub_self]
            have hcongr : (fun y : ℝ ↦ (f₁ (t₂.val, y) - fm (t₂.val, y)) ^ 2) = fun y ↦
                lam ^ 2 * (lineHeatKernel α (t₁.val - t₂.val) (x₁ - y) -
                  lineHeatKernel α 0 (x₁ - y)) ^ 2 := by
              ext y; dsimp only [f₁, fm, wholeLineKernel]
              rw [ite_eq_left ⟨heq ▸ hs, heq ▸ hlt1⟩, ite_eq_right (by simp),
                lineHeatKernel_of_time_nonpos le_rfl]; ring
            rw [hcongr, MeasureTheory.integral_const_mul]
          · rw [ite_eq_right hle2]
            have hcongr : (fun y : ℝ ↦ (f₁ (s, y) - fm (s, y)) ^ 2) = fun y ↦
                lam ^ 2 * lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2 := by
              ext y; dsimp only [f₁, fm, wholeLineKernel]
              rw [ite_eq_left ⟨hs, hlt1⟩, ite_eq_right fun h ↦ hlt2 h.2]; ring
            rw [hcongr, MeasureTheory.integral_const_mul]
      · by_cases hle1 : s ≤ t₁.val
        · have heq1 : s = t₁.val := le_antisymm hle1 (not_lt.mp hlt1)
          rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t₁.val from ⟨hs, hle1⟩), heq1, sub_self]
          have h0 : ∀ y, (f₁ (t₁.val, y) - fm (t₁.val, y)) ^ 2 = 0 := fun y ↦ by
            dsimp only [f₁, fm, wholeLineKernel]
            rw [ite_eq_right (by simp), ite_eq_right fun h ↦ by linarith [h.2]]; simp
          simp only [h0, integral_zero]
          by_cases hle2 : t₁.val ≤ t₂.val
          · have heq2 : t₂.val = t₁.val := le_antisymm h21 hle2
            rw [ite_eq_left hle2, heq2, sub_self]
            simp
          · rw [ite_eq_right hle2]; simp
        · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t₁.val from fun h ↦ hle1 h.2)]
          have h0 : ∀ y, (f₁ (s, y) - fm (s, y)) ^ 2 = 0 := fun y ↦ by
            dsimp only [f₁, fm, wholeLineKernel]
            rw [ite_eq_right fun h ↦ hlt1 h.2, ite_eq_right fun h ↦ hlt1 (h.2.trans_le h21)]; simp
          simp [h0]
    have hint_outer : IntegrableOn (fun s ↦ ∫ y : ℝ, (f₁ (s, y) - fm (s, y)) ^ 2) (Ioi 0) :=
      hi_1m.integral_prod_left
    have hint_ioc : IntegrableOn (fun s ↦
        if s ≤ t₂.val then
          lam ^ 2 * ∫ y : ℝ,
            (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2
        else lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2) (Ioc 0 t₁.val) := by
      have h1 : IntegrableOn (fun s ↦ (Ioc 0 t₁.val).indicator (fun s ↦
          if s ≤ t₂.val then
            lam ^ 2 * ∫ y : ℝ,
              (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2
          else lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2) s) (Ioi 0) :=
        hint_outer.congr_fun hstep measurableSet_Ioi
      rwa [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
        inter_eq_left.mpr Ioc_subset_Ioi_self] at h1
    rw [setIntegral_congr_fun measurableSet_Ioi hstep, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self]
    have hunion : Ioc (0 : ℝ) t₂.val ∪ Ioc t₂.val t₁.val = Ioc 0 t₁.val :=
      Ioc_union_Ioc_eq_Ioc t₂.property.1 h21
    rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_ioc.mono_set (hunion ▸ subset_union_left))
      (hint_ioc.mono_set (hunion ▸ subset_union_right))]
    have hL : ∫ s in Ioc (0 : ℝ) t₂.val, (if s ≤ t₂.val then
        lam ^ 2 * ∫ y : ℝ,
          (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2
      else lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2) =
      lam ^ 2 * ∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ,
        (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_left hs.2
    have hR : ∫ s in Ioc t₂.val t₁.val, (if s ≤ t₂.val then
        lam ^ 2 * ∫ y : ℝ,
          (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2
      else lam ^ 2 * ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2) =
      lam ^ 2 * ∫ s in Ioc t₂.val t₁.val, ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_right (not_le.mpr hs.1)
    rw [hL, hR, ← mul_add]
    calc lam ^ 2 * ((∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ,
            (lineHeatKernel α (t₁.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₁ - y)) ^ 2) +
          (∫ s in Ioc t₂.val t₁.val, ∫ y : ℝ, lineHeatKernel α (t₁.val - s) (x₁ - y) ^ 2))
        ≤ lam ^ 2 * ((√2 / √(Real.pi * α)) * √(t₁.val - t₂.val)) :=
          mul_le_mul_of_nonneg_left
              (integral_lineHeatKernel_temporal_inc_le hα t₂.property.1 h21 x₁)
            (sq_nonneg _)
      _ = lam ^ 2 * (√2 / √(Real.pi * α)) * √(t₁.val - t₂.val) := by ring
  have hspace : ∫ z, (fm z - f₂ z) ^ 2 ∂ν ≤
      lam ^ 2 * (9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂| := by
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hi_m2]
    have hstep : ∀ s ∈ Ioi (0 : ℝ),
        (∫ y : ℝ, (fm (s, y) - f₂ (s, y)) ^ 2) =
        (Ioc 0 t₂.val).indicator (fun s ↦
          lam ^ 2 * ∫ y : ℝ,
            (lineHeatKernel α (t₂.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₂ -
                y)) ^ 2) s :=
      fun s hs ↦ by
        by_cases hlt : s < t₂.val
        · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t₂.val from ⟨hs, hlt.le⟩)]
          have hcongr : (fun y : ℝ ↦ (fm (s, y) - f₂ (s, y)) ^ 2) = fun y ↦
              lam ^ 2 * (lineHeatKernel α (t₂.val - s) (x₁ - y) -
                lineHeatKernel α (t₂.val - s) (x₂ - y)) ^ 2 := by
            ext y; dsimp only [fm, f₂, wholeLineKernel]
            rw [ite_eq_left ⟨hs, hlt⟩, ite_eq_left ⟨hs, hlt⟩]; ring
          rw [hcongr, MeasureTheory.integral_const_mul]
        · by_cases hle : s ≤ t₂.val
          · have heq : s = t₂.val := le_antisymm hle (not_lt.mp hlt)
            rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t₂.val from ⟨hs, hle⟩), heq, sub_self]
            have h0 : ∀ y, (fm (t₂.val, y) - f₂ (t₂.val, y)) ^ 2 = 0 := fun y ↦ by
              dsimp only [fm, f₂, wholeLineKernel]
              rw [ite_eq_right (by simp), ite_eq_right (by simp)]; simp
            simp [h0]
          · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t₂.val from fun h ↦ hle h.2)]
            have h0 : ∀ y, (fm (s, y) - f₂ (s, y)) ^ 2 = 0 := fun y ↦ by
              dsimp only [fm, f₂, wholeLineKernel]
              rw [ite_eq_right fun h ↦ hlt h.2, ite_eq_right fun h ↦ hlt h.2]; simp
            simp [h0]
    rw [setIntegral_congr_fun measurableSet_Ioi hstep, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self, MeasureTheory.integral_const_mul]
    calc lam ^ 2 * ∫ s in Ioc (0 : ℝ) t₂.val, ∫ y : ℝ,
          (lineHeatKernel α (t₂.val - s) (x₁ - y) - lineHeatKernel α (t₂.val - s) (x₂ - y)) ^ 2
        ≤ lam ^ 2 * ((9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_left (integral_lineHeatKernel_spatial_inc_le hα t₂.property.1 x₁ x₂)
            (sq_nonneg _)
      _ = lam ^ 2 * (9 / (2 * α * √(2 * Real.pi))) * |x₁ - x₂| := by ring
  let d : ℝ := |t₁.val - t₂.val| + |x₁ - x₂|
  have hdt : √(t₁.val - t₂.val) ≤ √d := by
    refine Real.sqrt_le_sqrt ?_
    dsimp only [d]; rw [abs_of_nonneg (sub_nonneg.mpr h21)]; linarith [abs_nonneg (x₁ - x₂)]
  have hdx_le1 : |x₁ - x₂| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩
  have hdx : |x₁ - x₂| ≤ √d := by
    have hsq : |x₁ - x₂| ≤ √|x₁ - x₂| := by
      have h1 : √|x₁ - x₂| ≤ 1 := by
        calc √|x₁ - x₂| ≤ √1 := Real.sqrt_le_sqrt hdx_le1
          _ = 1 := Real.sqrt_one
      calc |x₁ - x₂| = √|x₁ - x₂| * √|x₁ - x₂| := (Real.mul_self_sqrt (abs_nonneg _)).symm
        _ ≤ 1 * √|x₁ - x₂| := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = √|x₁ - x₂| := one_mul _
    exact hsq.trans (Real.sqrt_le_sqrt (by dsimp only [d]; linarith [abs_nonneg (t₁.val - t₂.val)]))
  calc ∫ z, (f₁ z - f₂ z) ^ 2 ∂ν
      ≤ 2 * (lam ^ 2 * (√2 / √(Real.pi * α)) * √d) +
          2 * (lam ^ 2 * (9 / (2 * α * √(2 * Real.pi))) * √d) := by
        have h1 : 2 * ∫ z, (f₁ z - fm z) ^ 2 ∂ν ≤
            2 * (lam ^ 2 * (√2 / √(Real.pi * α)) * √d) :=
          mul_le_mul_of_nonneg_left (htime.trans (mul_le_mul_of_nonneg_left hdt (by positivity)))
            zero_le_two
        have h2 : 2 * ∫ z, (fm z - f₂ z) ^ 2 ∂ν ≤
            2 * (lam ^ 2 * (9 / (2 * α * √(2 * Real.pi))) * √d) :=
          mul_le_mul_of_nonneg_left (hspace.trans (mul_le_mul_of_nonneg_left hdx (by positivity)))
            zero_le_two
        linarith
    _ = 2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi))) * √d := by ring

/-- 2D Kolmogorov $L^{14}$ increment bound ($m = 7$, exponent $q = 3$) for the whole-line Walsh
stochastic convolution on any strip $[0, T] \times [k, k + 1]$, with box constant
`wholeLineIncBoxConst α lam T B a k` independent of $Z$. -/
theorem walsh_lineSheMild_increment_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_meas : Measurable Z)
    (hZ_ad : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s y) =ᵐ[μ] Y)
    {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hZ_mom : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om s y) ^ (2 * 7) ∂μ ≤ B * Real.exp (a * |y|))
    (k : ℤ) (t₁ t₂ : Icc (0 : ℝ) T) (x₁ x₂ : ℝ)
    (hx₁ : x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (hx₂ : x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
        J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ (2 * 7) ∂μ ≤
      wholeLineIncBoxConst α lam T B a k * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) := by
  let ν := posHalfLineSpaceTimeMeasure
  have hZ_mom0 : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om s y) ^ (2 * 7) ∂μ ≤ B * Real.exp (0 * s.val) * Real.exp (a * |y|) :=
    fun s y ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hZ_mom s y
  have hpred₁ := (walsh_lineSheMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num)
    hZ_meas hZ_ad hB le_rfl ha hZ_mom0 t₁ x₁).1
  have hpred₂ := (walsh_lineSheMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num)
    hZ_meas hZ_ad hB le_rfl ha hZ_mom0 t₂ x₂).1
  let f : ℝ × ℝ → ℝ := fun z ↦ wholeLineKernel α lam t₁ x₁ z - wholeLineKernel α lam t₂ x₂ z
  let Zf : ℝ × ℝ → Ω → ℝ := fun z om ↦ Z om (clampIcc hT.le z.1) z.2
  have hsub_eq : lineSheMildIntegrand α lam Z t₁ x₁ - lineSheMildIntegrand α lam Z t₂ x₂ =
      fun z om ↦ f z * Zf z om := by
    ext z om
    change lineSheMildIntegrand α lam Z t₁ x₁ z om - lineSheMildIntegrand α lam Z t₂ x₂ z om = _
    rw [lineSheMildIntegrand_eq_kernel_mul hT.le α lam Z t₁ x₁,
      lineSheMildIntegrand_eq_kernel_mul hT.le α lam Z t₂ x₂]
    dsimp only [f, Zf]; ring
  have hpred_sub : IsLinePredictableWalshIntegrand μ ℱ T fun z om ↦ f z * Zf z om := by
    rw [← hsub_eq]; exact hpred₁.sub hpred₂
  have hJ_sub : (fun om ↦ J (lineSheMildIntegrand α lam Z t₁ x₁) om -
      J (lineSheMildIntegrand α lam Z t₂ x₂) om) =ᵐ[μ] J (fun z om ↦ f z * Zf z om) := by
    rw [← hsub_eq]; exact (hJ.map_sub hpred₁ hpred₂).symm
  have hfac1_all : Integrable (fun z ↦ f z ^ 2) ν ∧
      ∫ z, f z ^ 2 ∂ν ≤
        2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi))) *
          √(|t₁.val - t₂.val| + |x₁ - x₂|) := by
    rcases le_total t₂.val t₁.val with h21 | h12
    · exact integral_wholeLineKernel_sub_sq_le (lam := lam) hα h21 hx₁ hx₂
    · have hswap := integral_wholeLineKernel_sub_sq_le (lam := lam) hα h12 hx₂ hx₁
      have heq_fn : (fun z ↦ f z ^ 2) = fun z ↦
          (wholeLineKernel α lam t₂ x₂ z - wholeLineKernel α lam t₁ x₁ z) ^ 2 := by
        ext z; dsimp only [f]; ring
      rw [heq_fn, abs_sub_comm t₁.val t₂.val, abs_sub_comm x₁ x₂]
      exact hswap
  have hZf_meas : Measurable (Function.uncurry Zf) :=
    (measurable_eval_Icc_path hZ_meas).comp
      ((((measurable_clampIcc hT.le).comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hf_meas : Measurable f :=
    (measurable_wholeLineKernel α lam t₁ x₁).sub (measurable_wholeLineKernel α lam t₂ x₂)
  have he1 := integrable_wholeLineKernel_sq_mul_exp (lam := lam) hα ha t₁ x₁
  have he2 := integrable_wholeLineKernel_sq_mul_exp (lam := lam) hα ha t₂ x₂
  have hdom_Z : Integrable (fun z : ℝ × ℝ ↦ (2 * B) *
      (wholeLineKernel α lam t₁ x₁ z ^ 2 * Real.exp (a * |z.2|) +
        wholeLineKernel α lam t₂ x₂ z ^ 2 * Real.exp (a * |z.2|))) ν :=
    (he1.1.add he2.1).const_mul (2 * B)
  have hZ_int_fn : Integrable (fun z : ℝ × ℝ ↦ f z ^ 2 * ∫ om, (Zf z om) ^ (2 * 7) ∂μ) ν := by
    have hm_int : Measurable (fun z : ℝ × ℝ ↦ ∫ om, (Zf z om) ^ (2 * 7) ∂μ) :=
      (hZf_meas.pow_const (2 * 7)).stronglyMeasurable.integral_prod_right'.measurable
    refine hdom_Z.mono' ((hf_meas.pow_const 2).mul hm_int).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _))]
    have hsq : f z ^ 2 ≤ 2 * (wholeLineKernel α lam t₁ x₁ z ^ 2 +
        wholeLineKernel α lam t₂ x₂ z ^ 2) := by
      dsimp only [f]; nlinarith [sq_nonneg (wholeLineKernel α lam t₁ x₁ z +
        wholeLineKernel α lam t₂ x₂ z)]
    have hmz := (hZ_mom (clampIcc hT.le z.1) z.2).2
    calc f z ^ 2 * ∫ om, (Zf z om) ^ (2 * 7) ∂μ
        ≤ (2 * (wholeLineKernel α lam t₁ x₁ z ^ 2 + wholeLineKernel α lam t₂ x₂ z ^ 2)) *
            (B * Real.exp (a * |z.2|)) :=
          mul_le_mul hsq hmz (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _) (by positivity)
      _ = 2 * B * (wholeLineKernel α lam t₁ x₁ z ^ 2 * Real.exp (a * |z.2|) +
            wholeLineKernel α lam t₂ x₂ z ^ 2 * Real.exp (a * |z.2|)) := by ring
  obtain ⟨_, hbdg⟩ := walsh_integral_bdg_kernel_mul hJ (m := 7) (by norm_num) hfac1_all.1
    hpred_sub hZf_meas.aestronglyMeasurable
    (.of_forall fun z _ ↦ integrable_pow_even_of_memLp (by norm_num)
      (hZ_mom (clampIcc hT.le z.1) z.2).1)
    hZ_int_fn
  have hcongr : ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
        J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ (2 * 7) ∂μ =
      ∫ om, (J (fun z om ↦ f z * Zf z om) om) ^ (2 * 7) ∂μ :=
    integral_congr_ae (hJ_sub.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
  rw [hcongr]
  refine hbdg.trans ?_
  let d : ℝ := |t₁.val - t₂.val| + |x₁ - x₂|
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hfac1_pow : (∫ z, f z ^ 2 ∂ν) ^ (7 - 1) ≤
      (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi)))) ^ 6 * d ^ (3 : ℝ) := by
    have hpow := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hfac1_all.2 6
    rw [mul_pow] at hpow
    have hsq6 : (√(|t₁.val - t₂.val| + |x₁ - x₂|)) ^ 6 = d ^ (3 : ℝ) := by
      have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hd_nn]
    rw [hsq6] at hpow
    exact hpow
  have hfac2_le : ∫ z, f z ^ 2 * ∫ om, (Zf z om) ^ (2 * 7) ∂μ ∂ν ≤
      4 * lam ^ 2 * B * (Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T) *
        Real.exp (a * (|(k : ℝ)| + 1)) := by
    have hmono := integral_mono hZ_int_fn hdom_Z fun z ↦ by
      have hsq : f z ^ 2 ≤ 2 * (wholeLineKernel α lam t₁ x₁ z ^ 2 +
          wholeLineKernel α lam t₂ x₂ z ^ 2) := by
        dsimp only [f]; nlinarith [sq_nonneg (wholeLineKernel α lam t₁ x₁ z +
          wholeLineKernel α lam t₂ x₂ z)]
      have hmz := (hZ_mom (clampIcc hT.le z.1) z.2).2
      calc f z ^ 2 * ∫ om, (Zf z om) ^ (2 * 7) ∂μ
          ≤ (2 * (wholeLineKernel α lam t₁ x₁ z ^ 2 + wholeLineKernel α lam t₂ x₂ z ^ 2)) *
              (B * Real.exp (a * |z.2|)) :=
            mul_le_mul hsq hmz (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _)
              (by positivity)
        _ = 2 * B * (wholeLineKernel α lam t₁ x₁ z ^ 2 * Real.exp (a * |z.2|) +
              wholeLineKernel α lam t₂ x₂ z ^ 2 * Real.exp (a * |z.2|)) := by ring
    rw [MeasureTheory.integral_const_mul, integral_add he1.1 he2.1] at hmono
    have hx_abs : ∀ x ∈ Icc (k : ℝ) ((k : ℝ) + 1), |x| ≤ |(k : ℝ)| + 1 := fun x hx ↦
      abs_le.mpr ⟨by linarith [hx.1, neg_abs_le (k : ℝ)], by linarith [hx.2, le_abs_self (k : ℝ)]⟩
    have hterm : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), x ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
        lam ^ 2 * (Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α)) * (2 * √t.val) *
          Real.exp (a * |x|) ≤
        lam ^ 2 * (Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T) *
          Real.exp (a * (|(k : ℝ)| + 1)) := fun t x hx ↦ by
      have hex_t : Real.exp (a ^ 2 * α * t.val / 4) ≤ Real.exp (a ^ 2 * α * T / 4) :=
        Real.exp_le_exp.mpr (by
          have hpos : 0 ≤ a ^ 2 * α := by positivity
          nlinarith [t.property.2])
      have hsq_t : √t.val ≤ √T := Real.sqrt_le_sqrt t.property.2
      have hex_x : Real.exp (a * |x|) ≤ Real.exp (a * (|(k : ℝ)| + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx_abs x hx) ha)
      gcongr
    have h1 := he1.2.trans (hterm t₁ x₁ hx₁)
    have h2 := he2.2.trans (hterm t₂ x₂ hx₂)
    calc ∫ z, f z ^ 2 * ∫ om, (Zf z om) ^ (2 * 7) ∂μ ∂ν
        ≤ 2 * B * (2 * (lam ^ 2 * (Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T) *
            Real.exp (a * (|(k : ℝ)| + 1)))) :=
          hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 4 * lam ^ 2 * B * (Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T) *
            Real.exp (a * (|(k : ℝ)| + 1)) := by ring
  calc walshBdgConst 7 * (∫ z, f z ^ 2 ∂ν) ^ (7 - 1) *
        ∫ z, f z ^ 2 * ∫ om, (Zf z om) ^ (2 * 7) ∂μ ∂ν
      ≤ walshBdgConst 7 *
          ((2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi)))) ^ 6 *
            d ^ (3 : ℝ)) *
          (4 * lam ^ 2 * B * (Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T) *
            Real.exp (a * (|(k : ℝ)| + 1))) := by
        have hbdg_nn := (walshBdgConst_pos 7).le
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfac1_pow hbdg_nn) hfac2_le
          (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _)
            (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _)) (by positivity)
    _ = wholeLineIncBoxConst α lam T B a k * d ^ (3 : ℝ) := by
        dsimp only [wholeLineIncBoxConst]; ring

/-- Weighted $L^2$ difference contraction bound for the whole-line Walsh convolution:
if $\mathbb{E}[(Z_1(s, y) - Z_2(s, y))^2] \le D e^{\gamma s} e^{a |y|}$, then
$\mathbb{E}[(J(H_1) - J(H_2))^2] \le
(\lambda^2 e^{a^2 \alpha T / 4} / \sqrt{\pi\alpha}) D e^{\gamma t} e^{a |x|}
\int_0^t e^{-\gamma (t - s)} (t - s)^{-1/2}\,ds$. -/
theorem walsh_lineSheMild_diff_L2_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁_meas : Measurable Z₁) (hZ₂_meas : Measurable Z₂)
    (hpred₁ : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z₁ t x))
    (hpred₂ : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z₂ t x))
    {D γ a : ℝ} (hD : 0 ≤ D) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hdiff : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z₁ om s y - Z₂ om s y) 2 μ ∧
        ∫ om, (Z₁ om s y - Z₂ om s y) ^ 2 ∂μ ≤ D * Real.exp (γ * s.val) * Real.exp (a * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    ∫ om, (J (lineSheMildIntegrand α lam Z₁ t x) om -
        J (lineSheMildIntegrand α lam Z₂ t x) om) ^ 2 ∂μ ≤
      (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
        D * Real.exp (γ * t.val) * Real.exp (a * |x|) *
        ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹ := by
  let ν := posHalfLineSpaceTimeMeasure
  let H₁ := lineSheMildIntegrand α lam Z₁ t x
  let H₂ := lineSheMildIntegrand α lam Z₂ t x
  have hsub := hJ.map_sub (hpred₁ t x) (hpred₂ t x)
  have hiso := (hJ.isometry (H₁ - H₂) ((hpred₁ t x).sub (hpred₂ t x))).2.2
  have hL : ∫ om, (J H₁ om - J H₂ om) ^ 2 ∂μ =
      ∫ p : (ℝ × ℝ) × Ω, ((H₁ - H₂) p.1 p.2) ^ 2 ∂(ν.prod μ) := by
    rw [← hiso]
    refine integral_congr_ae (hsub.symm.mono fun om hom ↦ ?_)
    have heq : J H₁ om - J H₂ om = J (H₁ - H₂) om := hom
    dsimp only; rw [heq]
  rw [hL]
  let f := wholeLineKernel α lam t x
  let dZ : ℝ × ℝ → Ω → ℝ := fun z om ↦ Z₁ om (clampIcc hT.le z.1) z.2 -
    Z₂ om (clampIcc hT.le z.1) z.2
  have hH_eq : ∀ p : (ℝ × ℝ) × Ω, ((H₁ - H₂) p.1 p.2) ^ 2 = f p.1 ^ 2 * (dZ p.1 p.2) ^ 2 :=
    fun p ↦ by
      change (H₁ p.1 p.2 - H₂ p.1 p.2) ^ 2 = _
      dsimp only [H₁, H₂]
      rw [lineSheMildIntegrand_eq_kernel_mul hT.le α lam Z₁ t x,
        lineSheMildIntegrand_eq_kernel_mul hT.le α lam Z₂ t x]
      dsimp only [f, dZ]; ring
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × Ω ↦ f p.1 ^ 2 * (dZ p.1 p.2) ^ 2) (ν.prod μ) := by
    refine (((hpred₁ t x).sub (hpred₂ t x)).memLp.integrable_sq).congr (.of_forall fun p ↦ ?_)
    exact hH_eq p
  have heq_int : ∫ p : (ℝ × ℝ) × Ω, ((H₁ - H₂) p.1 p.2) ^ 2 ∂(ν.prod μ) =
      ∫ z : ℝ × ℝ, f z ^ 2 * ∫ om, (dZ z om) ^ 2 ∂μ ∂ν := by
    rw [integral_congr_ae (.of_forall hH_eq), integral_prod _ hint_prod]
    exact integral_congr_ae (.of_forall fun z ↦ integral_const_mul (f z ^ 2) _)
  rw [heq_int]
  have hint_z : Integrable (fun z : ℝ × ℝ ↦ f z ^ 2 * ∫ om, (dZ z om) ^ 2 ∂μ) ν :=
    hint_prod.integral_prod_left.congr (.of_forall fun z ↦ integral_const_mul (f z ^ 2) _)
  dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hint_z]
  have hstep_s : ∀ s ∈ Ioi (0 : ℝ),
      (∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (dZ (s, y) om) ^ 2 ∂μ) ≤
      (Ioo 0 t.val).indicator
        (fun s ↦ (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
          D * Real.exp (γ * t.val) * Real.exp (a * |x|) *
          (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹)) s := fun s _ ↦ by
    by_cases hs : 0 < s ∧ s < t.val
    · rw [indicator_of_mem hs]
      have hts : 0 < t.val - s := sub_pos.mpr hs.2
      have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
      have hdom_y : Integrable (fun y : ℝ ↦ (lam ^ 2 * D * Real.exp (γ * s)) *
          (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|))) :=
        (integrable_lineHeatKernel_sq_mul_exp_abs hα hts a x).const_mul _
      have hdZ_meas : Measurable (fun p : ℝ × Ω ↦ dZ (s, p.1) p.2) :=
        ((measurable_eval_Icc_path hZ₁_meas).comp
          ((measurable_const (a := clampIcc hT.le s)).prodMk measurable_fst |>.prodMk
            measurable_snd)).sub
          ((measurable_eval_Icc_path hZ₂_meas).comp
            ((measurable_const (a := clampIcc hT.le s)).prodMk measurable_fst |>.prodMk
              measurable_snd))
      have hi_y : Integrable (fun y : ℝ ↦ f (s, y) ^ 2 * ∫ om, (dZ (s, y) om) ^ 2 ∂μ) := by
        refine hdom_y.mono'
          ((((measurable_wholeLineKernel α lam t x).comp
            (measurable_const.prodMk measurable_id)).pow_const 2).mul
            ((hdZ_meas.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)
          ).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))]
        dsimp only [f, dZ, wholeLineKernel]; rw [ite_eq_left hs, clampIcc_of_mem hT.le hs_mem]
        have hdy := (hdiff ⟨s, hs_mem⟩ y).2
        calc (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
              ∫ om, (Z₁ om ⟨s, hs_mem⟩ y - Z₂ om ⟨s, hs_mem⟩ y) ^ 2 ∂μ
            ≤ (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
                (D * Real.exp (γ * s) * Real.exp (a * |y|)) :=
              mul_le_mul_of_nonneg_left hdy (sq_nonneg _)
          _ = lam ^ 2 * D * Real.exp (γ * s) *
                (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)) := by ring
      have h1 : ∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (dZ (s, y) om) ^ 2 ∂μ ≤
          ∫ y : ℝ, (lam ^ 2 * D * Real.exp (γ * s)) *
            (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)) :=
        integral_mono hi_y hdom_y fun y ↦ by
          dsimp only [f, dZ, wholeLineKernel]; rw [ite_eq_left hs, clampIcc_of_mem hT.le hs_mem]
          have hdy := (hdiff ⟨s, hs_mem⟩ y).2
          calc (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
                ∫ om, (Z₁ om ⟨s, hs_mem⟩ y - Z₂ om ⟨s, hs_mem⟩ y) ^ 2 ∂μ
              ≤ (lam * lineHeatKernel α (t.val - s) (x - y)) ^ 2 *
                  (D * Real.exp (γ * s) * Real.exp (a * |y|)) :=
                mul_le_mul_of_nonneg_left hdy (sq_nonneg _)
            _ = lam ^ 2 * D * Real.exp (γ * s) *
                  (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)) := by ring
      rw [MeasureTheory.integral_const_mul] at h1
      have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts ha x
      have hex_t : Real.exp (a ^ 2 * α * (t.val - s) / 4) ≤ Real.exp (a ^ 2 * α * T / 4) :=
        Real.exp_le_exp.mpr (by
          have hpos : 0 ≤ a ^ 2 * α := by positivity
          nlinarith [hs.1, t.property.2])
      have hex_γ : Real.exp (γ * s) = Real.exp (γ * t.val) * Real.exp (-(γ * (t.val - s))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ∫ y : ℝ, f (s, y) ^ 2 * ∫ om, (dZ (s, y) om) ^ 2 ∂μ
          ≤ lam ^ 2 * D * Real.exp (γ * s) *
              ((Real.exp (a ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α * (t.val - s))) *
                Real.exp (a * |x|)) :=
            h1.trans (mul_le_mul_of_nonneg_left hk (by positivity))
        _ ≤ lam ^ 2 * D * Real.exp (γ * s) *
              ((Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α * (t.val - s))) *
                Real.exp (a * |x|)) := by gcongr
        _ = (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
              D * Real.exp (γ * t.val) * Real.exp (a * |x|) *
              (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) := by
            rw [hex_γ, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
            have hne1 : √(Real.pi * α) ≠ 0 := by positivity
            have hne2 : √(t.val - s) ≠ 0 := by positivity
            field_simp [hne1, hne2]
    · rw [indicator_of_notMem hs]
      have h0 : ∀ y, f (s, y) ^ 2 * ∫ om, (dZ (s, y) om) ^ 2 ∂μ = 0 := fun y ↦ by
        dsimp only [f, wholeLineKernel]; rw [ite_eq_right hs]; simp
      simp [h0]
  have hint_rhs : IntegrableOn
      ((Ioo 0 t.val).indicator fun s ↦ (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)) *
        D * Real.exp (γ * t.val) * Real.exp (a * |x|) *
        (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹)) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
    refine ((integrableOn_inv_sqrt_sub t.property.1).mono' ?_ ?_).const_mul _
    · exact ((Real.continuous_exp.comp (by fun_prop)).measurable.mul
        ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have he : Real.exp (-(γ * (t.val - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (t.val - s))]
  have hmono := setIntegral_mono_on hint_z.integral_prod_left hint_rhs measurableSet_Ioi hstep_s
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    MeasureTheory.integral_const_mul] at hmono
  exact hmono

end WholeLineConvolutionBounds

end ProbabilityTheory
