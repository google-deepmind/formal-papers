module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildSemiflow
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments

import PaperLib.Probability.SingularSPDE.WholeLineSHE.DyadicChaining
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PicardBounds
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Deterministic Heat Spreading, Horizon Restriction, and Box Fluctuation Bounds

Helper infrastructure for Mueller's (1991) strict positivity proof for the 1D whole-line
multiplicative stochastic heat equation:
* Continuous trapezoid profiles `trapFun x₀ R δ` and universal heat-propagator lower bounds
  `lineHeatPropagatorPath_trapFun_ge_interior`, `lineHeatPropagatorPath_trapFun_ge_end` with
  constant `muellerSpreadConst = (2π)^{-1/2} e^{-9/2}`.
* Horizon restriction `IsLineWalshIntegralFor.restrict` and
  `IsRandomInitMildSheSolution.restrict` from $[0, T]$ to $[0, S]$ ($0 < S \le T$).
* Quantitative $O(\Delta^{7/2})$ Markov bound on stochastic-convolution fluctuations over any
  small space-time box $[0, \Delta] \times [a, b] \subseteq [0, \Delta] \times [m, m + 1]$ of
  width $b - a \le \Delta$, obtained directly from `walsh_lineSheMild_increment_le` ($m = 7$,
  $q = 3$) and `exists_continuous_modification_unitSquare_integrable`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Continuous Trapezoid Profiles and Heat-Kernel Lower Bounds -/

section HeatSpreading

/-- Continuous trapezoid profile equal to `1` on $[x_0 - R, x_0 + R]$, linear on the ramps of
width $\delta > 0$, and `0` outside $(x_0 - R - \delta, x_0 + R + \delta)$. -/
@[expose] public noncomputable def trapFun (x₀ R δ : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x ↦ max 0 (min 1 ((R + δ - |x - x₀|) / δ)), by fun_prop⟩

public lemma trapFun_apply (x₀ R δ x : ℝ) :
    trapFun x₀ R δ x = max 0 (min 1 ((R + δ - |x - x₀|) / δ)) := rfl

public lemma trapFun_nonneg (x₀ R δ x : ℝ) : 0 ≤ trapFun x₀ R δ x :=
  le_max_left _ _

public lemma trapFun_le_one (x₀ R δ x : ℝ) : trapFun x₀ R δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

public lemma abs_trapFun_le_one (x₀ R δ x : ℝ) : |trapFun x₀ R δ x| ≤ 1 := by
  rw [abs_of_nonneg (trapFun_nonneg x₀ R δ x)]
  exact trapFun_le_one x₀ R δ x

public lemma trapFun_eq_one {x₀ R δ x : ℝ} (hδ : 0 < δ) (hx : |x - x₀| ≤ R) :
    trapFun x₀ R δ x = 1 := by
  rw [trapFun_apply]
  have h1 : 1 ≤ (R + δ - |x - x₀|) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

public lemma trapFun_eq_zero {x₀ R δ x : ℝ} (hδ : 0 < δ) (hx : R + δ ≤ |x - x₀|) :
    trapFun x₀ R δ x = 0 := by
  rw [trapFun_apply]
  have h1 : (R + δ - |x - x₀|) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

public lemma hasSubexpGrowth_trapFun (x₀ R δ : ℝ) : HasSubexpGrowth (trapFun x₀ R δ) :=
  ⟨1, zero_le_one, 0, le_rfl, fun x ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using abs_trapFun_le_one x₀ R δ x⟩

/-- Universal heat-spreading constant $c_* = (2\pi)^{-1/2} e^{-9/2} \in (0, 1]$. -/
@[expose] public noncomputable def muellerSpreadConst : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-9 / 2)

public lemma muellerSpreadConst_pos : 0 < muellerSpreadConst := by
  dsimp only [muellerSpreadConst]; positivity

public lemma muellerSpreadConst_le_one : muellerSpreadConst ≤ 1 := by
  dsimp only [muellerSpreadConst]
  have h1 : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    refine inv_le_one_of_one_le₀ ?_
    exact Real.one_le_rpow (by linarith [Real.two_le_pi]) (by norm_num)
  have h2 : Real.exp (-9 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  calc (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-9 / 2)
      ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := mul_one 1

/-- Lower bound for the heat kernel inside $|u| \le 3 \sqrt{\alpha s}$. -/
public lemma lineHeatKernel_ge_muellerSpreadConst {α s u : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hu : |u| ≤ 3 * √(α * s)) :
    muellerSpreadConst * (√(α * s))⁻¹ ≤ lineHeatKernel α s u := by
  rw [lineHeatKernel_of_pos hα hs u]
  have hαs : 0 < α * s := mul_pos hα hs
  have hpow : (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (√(α * s))⁻¹ := by
    rw [show 2 * Real.pi * α * s = (2 * Real.pi) * (α * s) by ring,
      Real.mul_rpow (by positivity) hαs.le, Real.rpow_neg hαs.le, Real.sqrt_eq_rpow]
  have hexp : Real.exp (-9 / 2) ≤ Real.exp (-(u ^ 2) / (2 * α * s)) := by
    refine Real.exp_le_exp.mpr ?_
    have husq : u ^ 2 ≤ 9 * (α * s) := by
      have h1 : |u| ^ 2 ≤ (3 * √(α * s)) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hαs.le] at h1
      linarith
    rw [show (-9 / 2 : ℝ) = -(9 * (α * s)) / (2 * α * s) by
      field_simp [hα.ne', hs.ne']]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hpow]
  dsimp only [muellerSpreadConst]
  calc (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-9 / 2) * (√(α * s))⁻¹
      = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (√(α * s))⁻¹ * Real.exp (-9 / 2) := by ring
    _ ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (√(α * s))⁻¹ * Real.exp (-(u ^ 2) / (2 * α * s)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Heat-propagator lower bound on a continuous trapezoid at time $s > 0$: whenever
$\sqrt{\alpha s} \le R$ and $|x - x_0| \le R + 2 \sqrt{\alpha s}$, we have
$P_s (\mathrm{trapFun}\ x_0\ R\ \delta)(x) \ge c_*$. -/
public lemma lineHeatPropagator_trapFun_ge {α s x₀ R δ x : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hδ : 0 < δ) (hR : √(α * s) ≤ R) (hx : |x - x₀| ≤ R + 2 * √(α * s)) :
    muellerSpreadConst ≤ lineHeatPropagator α s (trapFun x₀ R δ) x := by
  let σ : ℝ := √(α * s)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hs)
  have hab : ∃ a : ℝ, (∀ y ∈ Icc a (a + σ), |y - x₀| ≤ R) ∧
      (∀ y ∈ Icc a (a + σ), |x - y| ≤ 3 * σ) := by
    rcases le_or_gt x (x₀ - R) with hlo | h1
    · refine ⟨x₀ - R, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      · have hxlo : x₀ - R - 2 * σ ≤ x := by linarith [(abs_le.mp hx).1]
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · rcases le_or_gt x x₀ with hmid | h2
      · refine ⟨x, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      · rcases le_or_gt x (x₀ + R) with hmid2 | hhi
        · refine ⟨x - σ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
          · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
          · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        · refine ⟨x₀ + R - σ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
          · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
          · have hxhi : x ≤ x₀ + R + 2 * σ := by linarith [(abs_le.mp hx).2]
            rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  obtain ⟨a, hy_in, hy_dist⟩ := hab
  have hint : Integrable (fun y : ℝ ↦ lineHeatKernel α s (x - y) * trapFun x₀ R δ y) := by
    have hK : Integrable (fun y : ℝ ↦ lineHeatKernel α s (x - y)) :=
      ((integrable_lineHeatKernel hα hs).comp_sub_right x).congr (.of_forall fun y ↦ by
        change lineHeatKernel α s (y - x) = lineHeatKernel α s (x - y)
        rw [← lineHeatKernel_neg, neg_sub])
    refine hK.mono' ?_ (.of_forall fun y ↦ ?_)
    · have hc : Continuous (fun y : ℝ ↦ lineHeatKernel α s (x - y)) := by
        have heq : (fun y : ℝ ↦ lineHeatKernel α s (x - y)) = fun y ↦
            (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-((x - y) ^ 2) / (2 * α * s)) :=
          funext fun y ↦ lineHeatKernel_of_pos hα hs (x - y)
        rw [heq]; fun_prop
      exact (hc.mul (trapFun x₀ R δ).continuous).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _) (trapFun_nonneg _ _ _ _))]
      exact mul_le_of_le_one_right (lineHeatKernel_nonneg _ _ _) (trapFun_le_one _ _ _ _)
  have hset : ∫ y in Icc a (a + σ), lineHeatKernel α s (x - y) * trapFun x₀ R δ y ≤
      lineHeatPropagator α s (trapFun x₀ R δ) x := by
    rw [lineHeatPropagator_def]
    exact setIntegral_le_integral hint (.of_forall fun y ↦
      mul_nonneg (lineHeatKernel_nonneg _ _ _) (trapFun_nonneg _ _ _ _))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ muellerSpreadConst * σ⁻¹) (Icc a (a + σ)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hlow : ∫ _ in Icc a (a + σ), (muellerSpreadConst * σ⁻¹) ≤
      ∫ y in Icc a (a + σ), lineHeatKernel α s (x - y) * trapFun x₀ R δ y := by
    refine setIntegral_mono_on hconst_int hint.integrableOn measurableSet_Icc fun y hy ↦ ?_
    rw [trapFun_eq_one hδ (hy_in y hy), mul_one]
    exact lineHeatKernel_ge_muellerSpreadConst hα hs (hy_dist y hy)
  have hvol : ∫ _ in Icc a (a + σ), (muellerSpreadConst * σ⁻¹) = muellerSpreadConst := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show a + σ - a = σ by ring]
    field_simp [hσ_pos.ne']
  linarith

/-- Interior spreading lower bound along the continuous propagator path $[0, \Delta]$. -/
public lemma lineHeatPropagatorPath_trapFun_ge_interior {α Δ x₀ R δ : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (hR : √(α * Δ) ≤ R) (t : Icc (0 : ℝ) Δ) {x : ℝ} (hx : |x - x₀| ≤ R) :
    muellerSpreadConst ≤ lineHeatPropagatorPath α Δ (trapFun x₀ R δ) t x := by
  rcases eq_or_lt_of_le t.property.1 with h0 | ht_pos
  · have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) Δ := ⟨le_rfl, t.property.1.trans t.property.2⟩
    have ht0 : t = ⟨0, h0mem⟩ := Subtype.ext h0.symm
    rw [ht0, lineHeatPropagatorPath_zero hα (hasSubexpGrowth_trapFun x₀ R δ) h0mem x,
      trapFun_eq_one hδ hx]
    exact muellerSpreadConst_le_one
  · rw [lineHeatPropagatorPath_of_pos hα (hasSubexpGrowth_trapFun x₀ R δ) ht_pos x]
    have hR' : √(α * t.val) ≤ R :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left t.property.2 hα.le)).trans hR
    exact lineHeatPropagator_trapFun_ge hα ht_pos hδ hR'
      (by linarith [Real.sqrt_nonneg (α * t.val)])

/-- Terminal spreading lower bound at $t = \Delta$ extending the plateau width by
$2\sqrt{\alpha\Delta}$. -/
public lemma lineHeatPropagatorPath_trapFun_ge_end {α Δ x₀ R δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ)
    (hδ : 0 < δ) (hR : √(α * Δ) ≤ R) {x : ℝ} (hx : |x - x₀| ≤ R + 2 * √(α * Δ)) :
    muellerSpreadConst ≤
      lineHeatPropagatorPath α Δ (trapFun x₀ R δ) ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x := by
  rw [lineHeatPropagatorPath_of_pos hα (hasSubexpGrowth_trapFun x₀ R δ) hΔ x]
  exact lineHeatPropagator_trapFun_ge hα hΔ hδ hR hx

end HeatSpreading

/-! ### 2. Horizon Restriction for Walsh Integrals and Random-Initial Mild Solutions -/

section HorizonRestriction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Restricting a Walsh stochastic integral from $[0, T]$ to $[0, S]$ for any $S \le T$. -/
public theorem IsLineWalshIntegralFor.restrict {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {S T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (hST : S ≤ T) :
    IsLineWalshIntegralFor μ ℱ S W J where
  whiteNoise := hJ.whiteNoise
  causal_past := hJ.causal_past
  indep_future := hJ.indep_future
  det_eq ψ hψ hsupp := hJ.det_eq ψ hψ fun z hz ↦ hsupp z fun h ↦ hz ⟨h.1, h.2.trans hST⟩
  rect_eq a b ha hab hbS φ hφ Y hYm hYinf :=
    hJ.rect_eq a b ha hab (hbS.trans hST) φ hφ Y hYm hYinf
  map_add H₁ H₂ h₁ h₂ := hJ.map_add H₁ H₂ (h₁.mono hST) (h₂.mono hST)
  map_smul c H hH := hJ.map_smul c H (hH.mono hST)
  isometry H hH := hJ.isometry H (hH.mono hST)

/-- Continuous path restriction $C([0, T], C(\mathbb{R})) \to C([0, S], C(\mathbb{R}))$ for
$S \le T$. -/
@[expose] public def restrictPathIcc {S T : ℝ} (hST : S ≤ T) (f : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    C(Icc (0 : ℝ) S, C(ℝ, ℝ)) :=
  f.comp ⟨fun s : Icc (0 : ℝ) S ↦ ⟨s.val, s.property.1, s.property.2.trans hST⟩,
    continuous_subtypeVal.subtype_mk _⟩

@[simp] public lemma restrictPathIcc_apply {S T : ℝ} (hST : S ≤ T) (f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (s : Icc (0 : ℝ) S) :
    restrictPathIcc hST f s = f ⟨s.val, s.property.1, s.property.2.trans hST⟩ := rfl

public lemma measurable_restrictPathIcc {S T : ℝ} (hST : S ≤ T) :
    Measurable (restrictPathIcc hST) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s ↦
    ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
  exact ((continuous_eval_const x).comp (continuous_eval_const
    (⟨s.val, s.property.1, s.property.2.trans hST⟩ : Icc (0 : ℝ) T))).measurable

/-- Restricting a random-initial mild SHE solution on $[0, T]$ to $[0, S]$ ($0 < S \le T$). -/
public theorem IsRandomInitMildSheSolution.restrict {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {S T α lam : ℝ} (hα : 0 < α) (hST : S ≤ T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z) :
    IsRandomInitMildSheSolution μ ℱ S J α lam (fun om ↦ restrictPathIcc hST (Z om)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Z' : Ω → C(Icc (0 : ℝ) S, C(ℝ, ℝ)) := fun om ↦ restrictPathIcc hST (Z om)
  have hZ'_meas : Measurable Z' := (measurable_restrictPathIcc hST).comp hZ.measurable
  have hZ'_ad : ∀ (s : Icc (0 : ℝ) S) (x : ℝ),
      ∃ Y, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z' om s x) =ᵐ[μ] Y :=
    fun s x ↦ hZ.adapted ⟨s.val, s.property.1, s.property.2.trans hST⟩ x
  rcases hZ.growth with ⟨C, hC, a, ha, hbd⟩
  have hZ'_growth : HasExpGrowthBound μ S Z' :=
    ⟨C, hC, a, ha, fun s x ↦ hbd ⟨s.val, s.property.1, s.property.2.trans hST⟩ x⟩
  refine ⟨hZ'_meas, hZ'_ad, hZ'_growth, fun s hs x ↦ ?_⟩
  have hH_eq : lineSheMildIntegrand α lam Z' s x =
      lineSheMildIntegrand α lam Z ⟨s.val, s.property.1, s.property.2.trans hST⟩ x := by
    ext z om
    rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def]
    by_cases h : 0 < z.1 ∧ z.1 ≤ s.val
    · rw [dite_eq_left h, dite_eq_left h]; rfl
    · rw [dite_eq_right h, dite_eq_right h]
  have hpred : IsLinePredictableWalshIntegrand μ ℱ S (lineSheMildIntegrand α lam Z' s x) :=
    isLinePredictableWalshIntegrand_lineSheMildIntegrand hZ'_ad
      (memLp_lineSheMildIntegrand (lam := lam) hα hZ'_meas hC ha
        (fun r y ↦ hbd ⟨r.val, r.property.1, r.property.2.trans hST⟩ y) s x).1
  refine ⟨hpred, ?_⟩
  rw [hH_eq]
  exact (hZ.mild_eq ⟨s.val, s.property.1, s.property.2.trans hST⟩ hs x).2

end HorizonRestriction

/-! ### 3. Quantitative Box Fluctuation Markov Estimate -/

section BoxFluctuation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Universal spatial-independent $L^{14}$ chaining factor for stochastic-convolution box
estimates (`m = 7`, `q = 3`). -/
@[expose] public noncomputable def muellerChainConst : ℝ :=
  (2 * (4 : ℝ) ^ (1 / (14 : ℝ)) / (1 - (2 : ℝ) ^ (-((3 - 2 : ℝ) / (14 : ℝ))))) ^ 14

/-- Spatial-independent base constant in `wholeLineIncBoxConst α lam Δ B 0 m = base * √Δ`. -/
@[expose] public noncomputable def muellerIncBase (α lam B : ℝ) : ℝ :=
  walshBdgConst 7 *
    (2 * lam ^ 2 * (√2 / √(Real.pi * α) + 9 / (2 * α * √(2 * Real.pi)))) ^ 6 *
    (4 * lam ^ 2 * B * (1 / √(Real.pi * α)) * 2)

/-- Box-failure Markov prefactor for threshold $\varepsilon > 0$ (`O(\Delta^{7/2})` probability
per box of size $\Delta \times \Delta$). -/
@[expose] public noncomputable def muellerBoxConst (α lam B ε : ℝ) : ℝ :=
  muellerChainConst * muellerIncBase α lam B / ε ^ 14

public lemma muellerChainConst_nonneg : 0 ≤ muellerChainConst := by
  dsimp only [muellerChainConst]
  exact pow_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)))) 14

public lemma muellerIncBase_nonneg {α lam B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    0 ≤ muellerIncBase α lam B := by
  dsimp only [muellerIncBase]
  have := (walshBdgConst_pos 7).le
  positivity

public lemma muellerBoxConst_nonneg {α lam B ε : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hε : 0 < ε) :
    0 ≤ muellerBoxConst α lam B ε :=
  div_nonneg (mul_nonneg muellerChainConst_nonneg (muellerIncBase_nonneg hα hB)) (by positivity)

private lemma wholeLineIncBoxConst_zero_eq (α lam Δ B : ℝ) (m : ℤ) :
    wholeLineIncBoxConst α lam Δ B 0 m = muellerIncBase α lam B * √Δ := by
  rw [wholeLineIncBoxConst_def]
  dsimp only [muellerIncBase]
  simp only [zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
  ring

/-- Quantitative Markov bound on the uniform fluctuation of the stochastic convolution
$I(t, x) = Z(t, x) - P_t z_0(x)$ over any box $[0, \Delta] \times [a, b] \subseteq
[0, \Delta] \times [m, m + 1]$ with $0 < b - a \le \Delta$. -/
public theorem stochConv_box_bad_measure_le {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {α lam Δ B ε : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hB : 0 ≤ B) (hε : 0 < ε)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ Δ W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) Δ, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ Δ J α lam z₀ Z)
    (hZ14 : ∀ (t : Icc (0 : ℝ) Δ) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B)
    (m : ℤ) {a b : ℝ} (hab : a < b) (hba : b - a ≤ Δ)
    (ha_mem : a ∈ Icc (m : ℝ) ((m : ℝ) + 1)) (hb_mem : b ∈ Icc (m : ℝ) ((m : ℝ) + 1)) :
    μ {om | ∃ (t : Icc (0 : ℝ) Δ), ∃ x ∈ Icc a b,
        ε ≤ |Z om t x - lineHeatPropagatorPath α Δ z₀ t x|} ≤
      ENNReal.ofReal (muellerBoxConst α lam B ε * (√Δ * Δ ^ 3)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let P₀ : C(Icc (0 : ℝ) Δ, C(ℝ, ℝ)) := lineHeatPropagatorPath α Δ z₀
  let I : Ω → C(Icc (0 : ℝ) Δ, C(ℝ, ℝ)) := fun om ↦ Z om - P₀
  let τ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) Δ := fun u ↦
    ⟨Δ * u.val, mul_nonneg hΔ.le u.property.1,
      (mul_le_mul_of_nonneg_left u.property.2 hΔ.le).trans_eq (mul_one Δ)⟩
  let χ : Icc (0 : ℝ) 1 → ℝ := fun ξ ↦ a + (b - a) * ξ.val
  have hχ_mem : ∀ ξ : Icc (0 : ℝ) 1, χ ξ ∈ Icc (m : ℝ) ((m : ℝ) + 1) := fun ξ ↦ by
    dsimp only [χ]
    refine ⟨by linarith [ha_mem.1, mul_nonneg (sub_pos.mpr hab).le ξ.property.1], ?_⟩
    have h1 : (b - a) * ξ.val ≤ b - a :=
      (mul_le_mul_of_nonneg_left ξ.property.2 (sub_pos.mpr hab).le).trans_eq (mul_one _)
    linarith [hb_mem.2]
  have hτ_cont : Continuous τ := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  have hχ_cont : Continuous χ := continuous_const.add (continuous_const.mul continuous_subtypeVal)
  let Ibox : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) := fun om ↦
    ⟨fun p ↦ I om (τ p.1) (χ p.2),
      (I om).uncurry.continuous.comp ((hτ_cont.comp continuous_fst).prodMk
        (hχ_cont.comp continuous_snd))⟩
  let X : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → ℝ := fun p om ↦ Ibox om p
  have hI_zero : ∀ (om : Ω) (x : ℝ), I om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ x = 0 := fun om x ↦ by
    change Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ x - P₀ ⟨0, ⟨le_rfl, hΔ.le⟩⟩ x = 0
    rw [hZ.init ⟨le_rfl, hΔ.le⟩ om x, lineHeatPropagatorPath_zero hα hz₀ ⟨le_rfl, hΔ.le⟩ x,
      sub_self]
  have hI_ae_J : ∀ (t : Icc (0 : ℝ) Δ) (x : ℝ),
      (fun om ↦ I om t x) =ᵐ[μ] J (lineSheMildIntegrand α lam Z t x) := fun t x ↦ by
    rcases eq_or_lt_of_le t.property.1 with h0 | ht_pos
    · have ht0 : t = ⟨0, ⟨le_rfl, hΔ.le⟩⟩ := Subtype.ext h0.symm
      rw [ht0]
      have hH0 : lineSheMildIntegrand α lam Z ⟨0, ⟨le_rfl, hΔ.le⟩⟩ x = 0 := by
        ext z om; rw [lineSheMildIntegrand_def]
        exact dite_eq_right fun h ↦ by linarith [h.1, h.2]
      have hpred0 : IsLinePredictableWalshIntegrand μ ℱ Δ (0 : ℝ × ℝ → Ω → ℝ) :=
        ⟨MemLp.zero, Submodule.zero_mem _⟩
      have hJ0 : J (0 : ℝ × ℝ → Ω → ℝ) =ᵐ[μ] 0 := by
        simpa only [zero_smul] using hJ.map_smul (0 : ℝ) (0 : ℝ × ℝ → Ω → ℝ) hpred0
      rw [hH0]
      filter_upwards [hJ0] with om hom
      rw [hI_zero om x, hom]; rfl
    · have hm := (hZ.mild_eq t ht_pos x).2
      filter_upwards [hm] with om hom
      change Z om t x - P₀ t x = J (lineSheMildIntegrand α lam Z t x) om
      rw [lineHeatPropagatorPath_of_pos hα hz₀ ht_pos x]
      have h1 : Z om t x = lineHeatPropagator α t.val z₀ x +
          J (lineSheMildIntegrand α lam Z t x) om := hom
      linarith
  have hX_meas : ∀ p, Measurable (X p) := fun p ↦
    (((continuous_eval_const (χ p.2)).comp (continuous_eval_const (τ p.1))).measurable.comp
      hZ.measurable).sub measurable_const
  have hX_lp : ∀ p, MemLp (X p) ((2 * 7 : ℕ) : ℝ≥0∞) μ := fun p ↦
    (hZ14 (τ p.1) (χ p.2)).1.sub (memLp_const _)
  have hZ14_0 : ∀ (s : Icc (0 : ℝ) Δ) (y : ℝ),
      MemLp (fun om ↦ Z om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om s y) ^ (2 * 7) ∂μ ≤ B * Real.exp ((0 : ℝ) * |y|) := fun s y ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hZ14 s y
  let A : ℝ := muellerIncBase α lam B * (√Δ * Δ ^ 3)
  have hA_nn : 0 ≤ A := mul_nonneg (muellerIncBase_nonneg hα hB) (by positivity)
  have hX_inc : ∀ p₁ p₂ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫ om, (X p₁ om - X p₂ om) ^ (2 * 7) ∂μ ≤
        A * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℝ) := fun p₁ p₂ ↦ by
    have hcongr : ∫ om, (X p₁ om - X p₂ om) ^ (2 * 7) ∂μ =
        ∫ om, (J (lineSheMildIntegrand α lam Z (τ p₁.1) (χ p₁.2)) om -
          J (lineSheMildIntegrand α lam Z (τ p₂.1) (χ p₂.2)) om) ^ (2 * 7) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hI_ae_J (τ p₁.1) (χ p₁.2), hI_ae_J (τ p₂.1) (χ p₂.2)] with om h1 h2
      change (I om (τ p₁.1) (χ p₁.2) - I om (τ p₂.1) (χ p₂.2)) ^ (2 * 7) = _
      rw [h1, h2]
    rw [hcongr]
    have hinc := walsh_lineSheMild_increment_le (lam := lam) hα hΔ hJ hZ.measurable hZ.adapted
      hB le_rfl hZ14_0 m (τ p₁.1) (τ p₂.1) (χ p₁.2) (χ p₂.2) (hχ_mem p₁.2) (hχ_mem p₂.2)
    rw [wholeLineIncBoxConst_zero_eq] at hinc
    have hdist : |(τ p₁.1).val - (τ p₂.1).val| + |χ p₁.2 - χ p₂.2| ≤
        Δ * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) := by
      have ht_d : |(τ p₁.1).val - (τ p₂.1).val| = Δ * |p₁.1.val - p₂.1.val| := by
        change |Δ * p₁.1.val - Δ * p₂.1.val| = _
        rw [← mul_sub, abs_mul, abs_of_pos hΔ]
      have hx_d : |χ p₁.2 - χ p₂.2| ≤ Δ * |p₁.2.val - p₂.2.val| := by
        have heq : χ p₁.2 - χ p₂.2 = (b - a) * (p₁.2.val - p₂.2.val) := by dsimp only [χ]; ring
        rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
        exact mul_le_mul_of_nonneg_right hba (abs_nonneg _)
      linarith
    have hpow : (|(τ p₁.1).val - (τ p₂.1).val| + |χ p₁.2 - χ p₂.2|) ^ (3 : ℝ) ≤
        Δ ^ 3 * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℝ) := by
      calc (|(τ p₁.1).val - (τ p₂.1).val| + |χ p₁.2 - χ p₂.2|) ^ (3 : ℝ)
          ≤ (Δ * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|)) ^ (3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hdist (by norm_num)
        _ = Δ ^ (3 : ℝ) * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℝ) :=
            Real.mul_rpow hΔ.le (by positivity)
        _ = Δ ^ 3 * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc _ ≤ muellerIncBase α lam B * √Δ *
            (|(τ p₁.1).val - (τ p₂.1).val| + |χ p₁.2 - χ p₂.2|) ^ (3 : ℝ) := hinc
      _ ≤ muellerIncBase α lam B * √Δ *
            (Δ ^ 3 * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (muellerIncBase_nonneg hα hB) (Real.sqrt_nonneg _))
      _ = A * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ (3 : ℝ) := by dsimp only [A]; ring
  obtain ⟨Y, _hYm, hYmod, hYint, hYbd⟩ := exists_continuous_modification_unitSquare_integrable
    (μ := μ) (m := 7) (by norm_num) (q := 3) (by norm_num) hA_nn hX_meas hX_lp hX_inc
  -- Identify Y om = Ibox om a.s. via a countable dense subset of [0, 1]²
  obtain ⟨Q, hQ_cnt, hQ_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
  have hY_eq_Ibox : ∀ᵐ om ∂μ, Y om = Ibox om := by
    have hQ_ae : ∀ᵐ om ∂μ, ∀ p ∈ Q, Y om p = Ibox om p := by
      rw [ae_ball_iff hQ_cnt]; exact fun p _ ↦ hYmod p
    filter_upwards [hQ_ae] with om hom
    exact ContinuousMap.coe_injective
      (Continuous.ext_on hQ_dense (Y om).continuous (Ibox om).continuous hom)
  let p0 : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
    (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)
  have hIbox_0 : ∀ om, Ibox om p0 = 0 := fun om ↦ by
    change I om (τ ⟨0, le_rfl, zero_le_one⟩) (χ ⟨0, le_rfl, zero_le_one⟩) = 0
    have hτ0 : τ ⟨0, le_rfl, zero_le_one⟩ = ⟨0, ⟨le_rfl, hΔ.le⟩⟩ := Subtype.ext (mul_zero Δ)
    rw [hτ0]; exact hI_zero om _
  -- Show bad set is a.e. contained in {om | ε^14 ≤ ‖Y om - const (Y om p0)‖^14}
  let g : Ω → ℝ := fun om ↦ ‖Y om - ContinuousMap.const _ (Y om p0)‖ ^ 14
  have hsub_ae : ∀ᵐ om ∂μ,
      om ∈ {om | ∃ (t : Icc (0 : ℝ) Δ), ∃ x ∈ Icc a b, ε ≤ |Z om t x - P₀ t x|} →
      ε ^ 14 ≤ g om := by
    filter_upwards [hY_eq_Ibox] with om hom ⟨t, x, hx, hε_le⟩
    let u : Icc (0 : ℝ) 1 :=
      ⟨t.val / Δ, div_nonneg t.property.1 hΔ.le, (div_le_one hΔ).mpr t.property.2⟩
    let ξ : Icc (0 : ℝ) 1 := ⟨(x - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])⟩
    have hτu : τ u = t := Subtype.ext (by
      change Δ * (t.val / Δ) = t.val; field_simp [hΔ.ne'])
    have hχξ : χ ξ = x := by
      change a + (b - a) * ((x - a) / (b - a)) = x
      field_simp [(sub_pos.mpr hab).ne']; ring
    have hval : Ibox om (u, ξ) = Z om t x - P₀ t x := by
      change Z om (τ u) (χ ξ) - P₀ (τ u) (χ ξ) = _
      rw [hτu, hχξ]
    have hYp0 : Y om p0 = 0 := by rw [hom, hIbox_0 om]
    have hnorm : ε ≤ ‖Y om - ContinuousMap.const (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (Y om p0)‖ := by
      let fsub : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) :=
        Y om - ContinuousMap.const (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (Y om p0)
      calc ε ≤ |Z om t x - P₀ t x| := hε_le
        _ = |Y om (u, ξ) - Y om p0| := by rw [hom, hval, ← hom, hYp0, sub_zero]
        _ = ‖fsub (u, ξ)‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖fsub‖ := ContinuousMap.norm_coe_le_norm fsub (u, ξ)
    exact pow_le_pow_left₀ hε.le hnorm 14
  let S₁ : Set Ω := {om | ∃ (t : Icc (0 : ℝ) Δ), ∃ x ∈ Icc a b, ε ≤ |Z om t x - P₀ t x|}
  let S₂ : Set Ω := {om | ε ^ 14 ≤ g om}
  have hmeas_le : μ S₁ ≤ μ S₂ := by
    have h1 : ∀ᵐ om ∂μ, om ∉ S₁ \ S₂ := hsub_ae.mono fun om hom ⟨hA', hnot⟩ ↦ hnot (hom hA')
    have hnull : μ (S₁ \ S₂) = 0 := by
      rw [ae_iff] at h1
      have hset : {a : Ω | ¬ a ∉ S₁ \ S₂} = S₁ \ S₂ := by ext om; simp
      rwa [hset] at h1
    calc μ S₁
        ≤ μ ((S₁ \ S₂) ∪ S₂) := measure_mono fun om h ↦ by
          by_cases h2 : om ∈ S₂
          · exact Or.inr h2
          · exact Or.inl ⟨h, h2⟩
      _ ≤ μ (S₁ \ S₂) + μ S₂ := measure_union_le _ _
      _ = μ S₂ := by rw [hnull, zero_add]
  -- Markov's inequality using Integrable g
  have hmarkov : μ.real S₂ * ε ^ 14 ≤ ∫ om, g om ∂μ := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (.of_forall fun om ↦ pow_nonneg (norm_nonneg _) 14) hYint (ε ^ 14)
    simpa only [mul_comm, S₂] using h
  have hg_bd : ∫ om, g om ∂μ ≤ muellerChainConst * A := by
    have h1 : (2 * 7 : ℕ) = 14 := by norm_num
    have hcast : (2 : ℝ) * ((7 : ℕ) : ℝ) = (14 : ℝ) := by norm_num
    simpa only [g, p0, muellerChainConst, h1, hcast] using hYbd
  have hreal_le : μ.real S₂ ≤ muellerBoxConst α lam B ε * (√Δ * Δ ^ 3) := by
    rw [show muellerBoxConst α lam B ε * (√Δ * Δ ^ 3) =
        muellerChainConst * A / ε ^ 14 by dsimp only [muellerBoxConst, A]; ring]
    rw [le_div_iff₀ (by positivity)]
    exact hmarkov.trans hg_bd
  have hfin : μ S₂ ≠ ∞ := measure_ne_top μ _
  refine hmeas_le.trans ?_
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Covering bound over an entire spatial interval $[x_0 - S, x_0 + S]$ ($S \ge 0$) by sub-boxes
of width $1 / M \le \Delta$ inside unit integer strips $[m, m + 1]$. -/
public theorem stochConv_interval_bad_measure_le {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {α lam Δ B ε : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hB : 0 ≤ B) (hε : 0 < ε)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ Δ W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) Δ, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ Δ J α lam z₀ Z)
    (hZ14 : ∀ (t : Icc (0 : ℝ) Δ) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B)
    (x₀ : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    μ {om | ∃ (t : Icc (0 : ℝ) Δ), ∃ x ∈ Icc (x₀ - S) (x₀ + S),
        ε ≤ |Z om t x - lineHeatPropagatorPath α Δ z₀ t x|} ≤
      ENNReal.ofReal ((2 * S + 3) * (1 / Δ + 1) * muellerBoxConst α lam B ε * (√Δ * Δ ^ 3)) := by
  let M : ℕ := max 1 ⌈1 / Δ⌉₊
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_inv : 1 / (M : ℝ) ≤ Δ := by
    rw [div_le_iff₀ hMr_pos]
    have h1 : 1 / Δ ≤ (M : ℝ) :=
      (Nat.le_ceil (1 / Δ)).trans (by exact_mod_cast le_max_right 1 ⌈1 / Δ⌉₊)
    have := mul_le_mul_of_nonneg_right h1 hΔ.le
    rw [div_mul_cancel₀ 1 hΔ.ne'] at this
    linarith
  have hM_le : (M : ℝ) ≤ 1 / Δ + 1 := by
    rcases le_total 1 ⌈1 / Δ⌉₊ with h | h
    · have hEq : M = ⌈1 / Δ⌉₊ := max_eq_right h
      rw [hEq]
      exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / Δ)).le
    · have hEq : M = 1 := max_eq_left h
      rw [hEq, Nat.cast_one]
      linarith [div_pos zero_lt_one hΔ]
  let mLo : ℤ := ⌊x₀ - S⌋
  let mHi : ℤ := ⌈x₀ + S⌉
  have hmLo_le : mLo ≤ mHi := by
    have h1 : (mLo : ℝ) ≤ (mHi : ℝ) :=
      (Int.floor_le (x₀ - S)).trans ((by linarith : x₀ - S ≤ x₀ + S).trans (Int.le_ceil (x₀ + S)))
    exact_mod_cast h1
  let boxIdx : Finset (ℤ × ℕ) := Finset.Icc mLo mHi ×ˢ Finset.range M
  let cellLo : ℤ × ℕ → ℝ := fun p ↦ (p.1 : ℝ) + (p.2 : ℝ) / (M : ℝ)
  let cellHi : ℤ × ℕ → ℝ := fun p ↦ (p.1 : ℝ) + ((p.2 : ℝ) + 1) / (M : ℝ)
  let badBox : ℤ × ℕ → Set Ω := fun p ↦
    {om | ∃ (t : Icc (0 : ℝ) Δ), ∃ x ∈ Icc (cellLo p) (cellHi p),
      ε ≤ |Z om t x - lineHeatPropagatorPath α Δ z₀ t x|}
  have hcov : {om | ∃ (t : Icc (0 : ℝ) Δ), ∃ x ∈ Icc (x₀ - S) (x₀ + S),
      ε ≤ |Z om t x - lineHeatPropagatorPath α Δ z₀ t x|} ⊆ ⋃ p ∈ boxIdx, badBox p := by
    rintro om ⟨t, x, hx, hge⟩
    let m : ℤ := ⌊x⌋
    have hm_mem : m ∈ Finset.Icc mLo mHi := by
      refine Finset.mem_Icc.mpr ⟨Int.floor_mono hx.1, ?_⟩
      have h1 : (m : ℝ) ≤ (mHi : ℝ) := (Int.floor_le x).trans (hx.2.trans (Int.le_ceil _))
      exact_mod_cast h1
    have hxm_nn : 0 ≤ x - (m : ℝ) := sub_nonneg.mpr (Int.floor_le x)
    have hxm_lt : x - (m : ℝ) < 1 := by linarith [Int.lt_floor_add_one x]
    let j : ℕ := ⌊(x - (m : ℝ)) * (M : ℝ)⌋₊
    have hj_lt : j < M := by
      rw [Nat.floor_lt (mul_nonneg hxm_nn hMr_pos.le)]
      calc (x - (m : ℝ)) * (M : ℝ) < 1 * (M : ℝ) := mul_lt_mul_of_pos_right hxm_lt hMr_pos
        _ = (M : ℝ) := one_mul _
    have hx_lo : cellLo (m, j) ≤ x := by
      dsimp only [cellLo]
      have h1 : (j : ℝ) ≤ (x - (m : ℝ)) * (M : ℝ) := Nat.floor_le (mul_nonneg hxm_nn hMr_pos.le)
      have h2 : (j : ℝ) / (M : ℝ) ≤ x - (m : ℝ) := (div_le_iff₀ hMr_pos).mpr h1
      linarith
    have hx_hi : x ≤ cellHi (m, j) := by
      dsimp only [cellHi]
      have h1 : (x - (m : ℝ)) * (M : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : x - (m : ℝ) < ((j : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hMr_pos).mpr h1
      linarith
    exact Set.mem_biUnion (Finset.mem_product.mpr ⟨hm_mem, Finset.mem_range.mpr hj_lt⟩)
      ⟨t, x, ⟨hx_lo, hx_hi⟩, hge⟩
  have hcard : (boxIdx.card : ℝ) ≤ (2 * S + 3) * (1 / Δ + 1) := by
    rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
    have hIcc_card : ((Finset.Icc mLo mHi).card : ℝ) ≤ 2 * S + 3 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ mHi + 1 - mLo := by omega
      have hcast : ((mHi + 1 - mLo).toNat : ℝ) = (mHi : ℝ) + 1 - (mLo : ℝ) := by
        have h1 : ((mHi + 1 - mLo).toNat : ℤ) = mHi + 1 - mLo := Int.toNat_of_nonneg hnn
        exact_mod_cast h1
      rw [hcast]
      have hlo : x₀ - S - 1 < (mLo : ℝ) := Int.sub_one_lt_floor (x₀ - S)
      have hhi : (mHi : ℝ) < x₀ + S + 1 := Int.ceil_lt_add_one (x₀ + S)
      linarith
    exact mul_le_mul hIcc_card hM_le hMr_pos.le (by linarith)
  have hterm : ∀ p ∈ boxIdx, μ (badBox p) ≤
      ENNReal.ofReal (muellerBoxConst α lam B ε * (√Δ * Δ ^ 3)) := by
    intro p hp
    have hj_lt : p.2 < M := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hdiff : cellHi p - cellLo p = 1 / (M : ℝ) := by
      dsimp only [cellLo, cellHi]; field_simp [hMr_pos.ne']; ring
    have hab : cellLo p < cellHi p := by linarith [div_pos zero_lt_one hMr_pos]
    have hba : cellHi p - cellLo p ≤ Δ := hdiff.le.trans hM_inv
    have ha_mem : cellLo p ∈ Icc (p.1 : ℝ) ((p.1 : ℝ) + 1) := by
      dsimp only [cellLo]
      have h1 : (p.2 : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMr_pos).mpr (by exact_mod_cast hj_lt.le)
      exact ⟨by linarith [div_nonneg (Nat.cast_nonneg p.2) hMr_pos.le], by linarith⟩
    have hb_mem : cellHi p ∈ Icc (p.1 : ℝ) ((p.1 : ℝ) + 1) := by
      dsimp only [cellHi]
      have h1 : ((p.2 : ℝ) + 1) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMr_pos]
        exact_mod_cast hj_lt
      exact ⟨by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (p.2 : ℝ) + 1) hMr_pos.le],
        by linarith⟩
    exact stochConv_box_bad_measure_le hα hΔ hB hε hJ hz₀ hZ hZ14 p.1 hab hba ha_mem hb_mem
  calc μ {om | ∃ (t : Icc (0 : ℝ) Δ), ∃ x ∈ Icc (x₀ - S) (x₀ + S),
          ε ≤ |Z om t x - lineHeatPropagatorPath α Δ z₀ t x|}
      ≤ μ (⋃ p ∈ boxIdx, badBox p) := measure_mono hcov
    _ ≤ ∑ p ∈ boxIdx, μ (badBox p) := measure_biUnion_finset_le boxIdx badBox
    _ ≤ ∑ _ ∈ boxIdx, ENNReal.ofReal (muellerBoxConst α lam B ε * (√Δ * Δ ^ 3)) :=
        Finset.sum_le_sum hterm
    _ = (boxIdx.card : ℝ≥0∞) * ENNReal.ofReal (muellerBoxConst α lam B ε * (√Δ * Δ ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((boxIdx.card : ℝ) * (muellerBoxConst α lam B ε * (√Δ * Δ ^ 3))) := by
        rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((2 * S + 3) * (1 / Δ + 1) * muellerBoxConst α lam B ε * (√Δ * Δ ^ 3)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hbox_nn : 0 ≤ muellerBoxConst α lam B ε * (√Δ * Δ ^ 3) :=
          mul_nonneg (muellerBoxConst_nonneg hα hB hε) (by positivity)
        calc (boxIdx.card : ℝ) * (muellerBoxConst α lam B ε * (√Δ * Δ ^ 3))
            ≤ ((2 * S + 3) * (1 / Δ + 1)) * (muellerBoxConst α lam B ε * (√Δ * Δ ^ 3)) :=
              mul_le_mul_of_nonneg_right hcard hbox_nn
          _ = (2 * S + 3) * (1 / Δ + 1) * muellerBoxConst α lam B ε * (√Δ * Δ ^ 3) := by ring

end BoxFluctuation

end ProbabilityTheory
