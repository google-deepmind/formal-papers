module

public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Campbell First-Moment Formulas on Compact Intervals and Rectangles

This module establishes Campbell first-moment expectation identities for continuous functions
integrated over compact 1D intervals `Set.Icc a b` and 2D rectangles
`Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂` under homogeneous Poisson random measures
(`TauCeti.Probability.IsPoissonRandomMeasure`) and point-configuration random measures, together
with canonical simple-configuration realizations on `PointConfig ℝ` and `PointConfig (ℝ × ℝ)`
pushed forward from `MeasureTheory.Measure.poissonLaw`.

## Main declarations

* `MeasureTheory.integral_Icc_pointConfig_toMeasure`:
  Identifies `∫ x in Set.Icc a b, f x ∂ω.toMeasure` with the point-configuration sum
  `∑' x : (ω.window (Set.Icc a b)).pts, f x.1` for continuous-on-interval functions.
* `MeasureTheory.integral_Icc_prod_pointConfig_toMeasure`:
  Identifies `∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, f x ∂ω.toMeasure` with
  `∑' x : (ω.window (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)).pts, f x.1`.
* `ProbabilityTheory.campbell_Icc_isPoissonRandomMeasure` and
  `ProbabilityTheory.campbell_Icc_prod_isPoissonRandomMeasure`:
  Integrability and Campbell first-moment expectation formulas on `Set.Icc a b` and
  `Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂` for `IsPoissonRandomMeasure`.
* `ProbabilityTheory.campbell_Icc_pointConfig` and
  `ProbabilityTheory.campbell_Icc_prod_pointConfig`:
  Campbell first-moment expectation formulas for `PointConfig ℝ` and `PointConfig (ℝ × ℝ)` random
  point configurations whose induced counting measure is a homogeneous Poisson random measure.
* `ProbabilityTheory.isPoissonRandomMeasure_ofMeasure_poissonLaw_real` and
  `ProbabilityTheory.isPoissonRandomMeasure_ofMeasure_poissonLaw_prod_real`:
  Canonical simple point-configuration realizations of homogeneous Poisson random measures on `ℝ`
  and `ℝ × ℝ` via `PointConfig.ofMeasure` pushed forward from `Measure.poissonLaw`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

private lemma measurable_indicator_of_continuousOn {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {W : Set E} (hW : MeasurableSet W) {f : E → ℝ} (hf : ContinuousOn f W) :
    Measurable (W.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  let g : W → ℝ := Set.domRestrict W f
  have hgCont : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  have hOpen1 : IsOpen (g ⁻¹' U) := hgCont.isOpen_preimage U hU
  obtain ⟨V, hVOpen, hVEq⟩ := isOpen_induced_iff.mp hOpen1
  have hPre :
      (W.indicator f) ⁻¹' U =
        (W ∩ V) ∪ (if (0 : ℝ) ∈ U then Wᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ W
    · have hxSub : (⟨x, hx⟩ : W) ∈ g ⁻¹' U ↔ x ∈ V := by
        rw [← hVEq]
        rfl
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0, ← hxSub, g, Set.domRestrict_apply]
    · by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hPre]
  refine (hW.inter hVOpen.measurableSet).union ?_
  split_ifs
  · exact hW.compl
  · exact MeasurableSet.empty

private lemma integrable_indicator_window {E : Type*}
    [PseudoMetricSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ω : ProbabilityTheory.PointConfig E) {W : Set E} (hWMeas : MeasurableSet W)
    (hWComp : IsCompact W) {f : E → ℝ} (hf : ContinuousOn f W) :
    Integrable (W.indicator f) (ω.window W).toMeasure := by
  have hIntOn : IntegrableOn f W ω.toMeasure := hf.integrableOn_compact hWComp
  have hIndOn : IntegrableOn (W.indicator f) W ω.toMeasure := hIntOn.indicator hWMeas
  rw [ProbabilityTheory.PointConfig.toMeasure_window ω hWMeas]
  exact hIndOn

/-- Point-configuration sum representation on a compact interval `Set.Icc a b`: for any
`ω : PointConfig ℝ` and `f : ℝ → ℝ` continuous on `Set.Icc a b`, the set integral against
`ω.toMeasure` equals the sum over points of `ω.window (Set.Icc a b)`. -/
theorem integral_Icc_pointConfig_toMeasure
    (ω : ProbabilityTheory.PointConfig ℝ) {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ x in Set.Icc a b, f x ∂ω.toMeasure) =
      ∑' x : (ω.window (Set.Icc a b)).pts, f x.val := by
  let W : Set ℝ := Set.Icc a b
  have hWMeas : MeasurableSet W := measurableSet_Icc
  have hIndInt : Integrable (W.indicator f) (ω.window W).toMeasure :=
    integrable_indicator_window ω hWMeas isCompact_Icc hf
  have hMeas : Measurable (W.indicator f) := measurable_indicator_of_continuousOn hWMeas hf
  have hPtEq :
      (∫ x in W, f x ∂ω.toMeasure) = ∫ x, W.indicator f x ∂(ω.window W).toMeasure := by
    rw [ProbabilityTheory.PointConfig.toMeasure_window ω hWMeas]
    refine setIntegral_congr_fun hWMeas fun x hx ↦ (Set.indicator_of_mem hx f).symm
  rw [hPtEq, ProbabilityTheory.PointConfig.integral_toMeasure (ω.window W) hMeas hIndInt]
  refine tsum_congr fun x ↦ ?_
  have hxPts : x.val ∈ (ω.window W).pts := x.property
  simp only [ProbabilityTheory.PointConfig.window_def, Set.mem_inter_iff] at hxPts
  exact Set.indicator_of_mem hxPts.2 f

/-- Point-configuration sum representation on a compact rectangle `Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂`:
for any `ω : PointConfig (ℝ × ℝ)` and `f : ℝ × ℝ → ℝ` continuous on the rectangle, the set
integral against `ω.toMeasure` equals the sum over points of the windowed configuration. -/
theorem integral_Icc_prod_pointConfig_toMeasure
    (ω : ProbabilityTheory.PointConfig (ℝ × ℝ)) {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :
    (∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, f x ∂ω.toMeasure) =
      ∑' x : (ω.window (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)).pts, f x.val := by
  let W : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hWMeas : MeasurableSet W := measurableSet_Icc.prod measurableSet_Icc
  have hIndInt : Integrable (W.indicator f) (ω.window W).toMeasure :=
    integrable_indicator_window ω hWMeas (isCompact_Icc.prod isCompact_Icc) hf
  have hMeas : Measurable (W.indicator f) := measurable_indicator_of_continuousOn hWMeas hf
  have hPtEq :
      (∫ x in W, f x ∂ω.toMeasure) = ∫ x, W.indicator f x ∂(ω.window W).toMeasure := by
    rw [ProbabilityTheory.PointConfig.toMeasure_window ω hWMeas]
    refine setIntegral_congr_fun hWMeas fun x hx ↦ (Set.indicator_of_mem hx f).symm
  rw [hPtEq, ProbabilityTheory.PointConfig.integral_toMeasure (ω.window W) hMeas hIndInt]
  refine tsum_congr fun x ↦ ?_
  have hxPts : x.val ∈ (ω.window W).pts := x.property
  simp only [ProbabilityTheory.PointConfig.window_def, Set.mem_inter_iff] at hxPts
  exact Set.indicator_of_mem hxPts.2 f

end MeasureTheory

namespace ProbabilityTheory

private lemma lintegral_lintegral_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {φ : X → ℝ≥0∞}
    (hφ : Measurable φ) :
    (∫⁻ ω, ∫⁻ x, φ x ∂N ω ∂P) = ∫⁻ x, φ x ∂Λ := by
  have hLaw := h.hasLaw_poissonLaw
  have hMeasInt : Measurable fun μ : Measure X ↦ ∫⁻ x, φ x ∂μ :=
    Measure.measurable_lintegral hφ
  rw [hLaw.lintegral_comp hMeasInt.aemeasurable, ← Measure.lintegral_join hφ.aemeasurable,
    Measure.join_poissonLaw]

private lemma ae_integrable_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {g : X → ℝ}
    (hgMeas : Measurable g) (hgInt : Integrable g Λ) :
    ∀ᵐ ω ∂P, Integrable g (N ω) := by
  have hNormMeas : Measurable (fun x ↦ ‖g x‖ₑ) := hgMeas.eNorm
  have hFin : (∫⁻ ω, ∫⁻ x, ‖g x‖ₑ ∂N ω ∂P) < ∞ := by
    rw [lintegral_lintegral_of_isPoissonRandomMeasure h hNormMeas]
    exact hgInt.hasFiniteIntegral
  have hAe := ae_lt_top ((Measure.measurable_lintegral hNormMeas).comp h.measurable) hFin.ne
  filter_upwards [hAe] with ω hω
  exact ⟨hgMeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr hω⟩

private lemma integrable_integral_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {g : X → ℝ}
    (hgMeas : Measurable g) (hgInt : Integrable g Λ) :
    Integrable (fun ω ↦ ∫ x, g x ∂N ω) P := by
  have hgPosMeas : Measurable (fun x ↦ ENNReal.ofReal (g x)) :=
    ENNReal.measurable_ofReal.comp hgMeas
  have hgNegMeas : Measurable (fun x ↦ ENNReal.ofReal (-g x)) :=
    ENNReal.measurable_ofReal.comp hgMeas.neg
  let F : Ω → ℝ := fun ω ↦
    (∫⁻ x, ENNReal.ofReal (g x) ∂N ω).toReal -
      (∫⁻ x, ENNReal.ofReal (-g x) ∂N ω).toReal
  have hFMeas : Measurable F :=
    (ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral hgPosMeas).comp h.measurable)).sub
      (ENNReal.measurable_toReal.comp
        ((Measure.measurable_lintegral hgNegMeas).comp h.measurable))
  have hAeEq : (fun ω ↦ ∫ x, g x ∂N ω) =ᵐ[P] F := by
    filter_upwards [ae_integrable_of_isPoissonRandomMeasure h hgMeas hgInt] with ω hω
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  refine ⟨hFMeas.aestronglyMeasurable.congr hAeEq.symm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    (∫⁻ ω, ‖∫ x, g x ∂N ω‖ₑ ∂P)
        ≤ ∫⁻ ω, ∫⁻ x, ‖g x‖ₑ ∂N ω ∂P :=
          lintegral_mono fun ω ↦ eNorm_integral_le_lintegral_eNorm g
    _ = ∫⁻ x, ‖g x‖ₑ ∂Λ := lintegral_lintegral_of_isPoissonRandomMeasure h hgMeas.eNorm
    _ < ∞ := hgInt.hasFiniteIntegral

private lemma integral_nonneg_lintegral_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {φ : X → ℝ}
    (hφMeas : Measurable φ) (hφBound : (∫⁻ x, ENNReal.ofReal (φ x) ∂Λ) < ∞) :
    Integrable (fun ω ↦ (∫⁻ x, ENNReal.ofReal (φ x) ∂N ω).toReal) P ∧
      (∫ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂N ω).toReal ∂P) =
        (∫⁻ x, ENNReal.ofReal (φ x) ∂Λ).toReal := by
  let ψ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hψMeas : Measurable ψ := ENNReal.measurable_ofReal.comp hφMeas
  let p : Ω → ℝ := fun ω ↦ (∫⁻ x, ψ x ∂N ω).toReal
  have hpMeas : Measurable p :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hψMeas).comp h.measurable)
  have hpFin : (∫⁻ ω, ∫⁻ x, ψ x ∂N ω ∂P) < ∞ := by
    rw [lintegral_lintegral_of_isPoissonRandomMeasure h hψMeas]
    exact hφBound
  have hpInt : Integrable p P := by
    refine ⟨hpMeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    calc
      (∫⁻ ω, ‖p ω‖ₑ ∂P)
          = ∫⁻ ω, ENNReal.ofReal (p ω) ∂P := by
            refine lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal ENNReal.toReal_nonneg
      _ ≤ ∫⁻ ω, ∫⁻ x, ψ x ∂N ω ∂P :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_toReal_le
      _ < ∞ := hpFin
  refine ⟨hpInt, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hpInt]
  have hpNegZero : (∫⁻ ω, ENNReal.ofReal (-p ω) ∂P) = 0 := by
    have hzero : (fun ω ↦ ENNReal.ofReal (-p ω)) = fun _ ↦ 0 := by
      ext ω
      exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    simp [hzero]
  have hAeLt : ∀ᵐ ω ∂P, ∫⁻ x, ψ x ∂N ω < ∞ :=
    ae_lt_top ((Measure.measurable_lintegral hψMeas).comp h.measurable) hpFin.ne
  have hAeOfReal : (fun ω ↦ ENNReal.ofReal (p ω)) =ᵐ[P] fun ω ↦ ∫⁻ x, ψ x ∂N ω := by
    filter_upwards [hAeLt] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  rw [hpNegZero, ENNReal.toReal_zero, sub_zero, lintegral_congr_ae hAeOfReal,
    lintegral_lintegral_of_isPoissonRandomMeasure h hψMeas]

private lemma integral_integral_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {g : X → ℝ}
    (hgMeas : Measurable g) (hgInt : Integrable g Λ) :
    (∫ ω, (∫ x, g x ∂N ω) ∂P) = ∫ x, g x ∂Λ := by
  have hPosBound : (∫⁻ x, ENNReal.ofReal (g x) ∂Λ) < ∞ := by
    calc
      (∫⁻ x, ENNReal.ofReal (g x) ∂Λ)
          ≤ ∫⁻ x, ‖g x‖ₑ ∂Λ := lintegral_mono fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ < ∞ := hgInt.hasFiniteIntegral
  have hNegBound : (∫⁻ x, ENNReal.ofReal (-g x) ∂Λ) < ∞ := by
    calc
      (∫⁻ x, ENNReal.ofReal (-g x) ∂Λ)
          ≤ ∫⁻ x, ‖g x‖ₑ ∂Λ := lintegral_mono fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
      _ < ∞ := hgInt.hasFiniteIntegral
  obtain ⟨hpInt, hpEq⟩ :=
    integral_nonneg_lintegral_of_isPoissonRandomMeasure h hgMeas hPosBound
  obtain ⟨hqInt, hqEq⟩ :=
    integral_nonneg_lintegral_of_isPoissonRandomMeasure h (φ := fun x ↦ -g x) hgMeas.neg hNegBound
  have hAeEq :
      (fun ω ↦ ∫ x, g x ∂N ω) =ᵐ[P]
        fun ω ↦ (∫⁻ x, ENNReal.ofReal (g x) ∂N ω).toReal -
          (∫⁻ x, ENNReal.ofReal (-g x) ∂N ω).toReal := by
    filter_upwards [ae_integrable_of_isPoissonRandomMeasure h hgMeas hgInt] with ω hω
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  rw [integral_congr_ae hAeEq, integral_sub hpInt hqInt, hpEq, hqEq,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgInt]

/-- Campbell first-moment formula on a compact 1D interval `Set.Icc a b` (`a ≤ b`) for a
homogeneous Poisson random measure `N` on `ℝ` with intensity `ρ ≥ 0` and any function `f`
continuous on `Set.Icc a b`. -/
theorem campbell_Icc_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N ((ENNReal.ofReal ρ) • volume))
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Integrable (fun ω ↦ ∫ x in Set.Icc a b, f x ∂N ω) P ∧
      (∫ ω, (∫ x in Set.Icc a b, f x ∂N ω) ∂P) = ρ * ∫ x in a..b, f x := by
  let W : Set ℝ := Set.Icc a b
  let g : ℝ → ℝ := W.indicator f
  have hWMeas : MeasurableSet W := measurableSet_Icc
  have hgMeas : Measurable g := MeasureTheory.measurable_indicator_of_continuousOn hWMeas hf
  have hgIntVol : Integrable g (volume : Measure ℝ) :=
    (hf.integrableOn_compact isCompact_Icc).integrable_indicator hWMeas
  have hgIntLam : Integrable g ((ENNReal.ofReal ρ) • (volume : Measure ℝ)) :=
    hgIntVol.smul_measure ENNReal.ofReal_ne_top
  have : IsLocallyFiniteMeasure ((ENNReal.ofReal ρ) • (volume : Measure ℝ)) :=
    (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have hFunEq :
      (fun ω ↦ ∫ x in Set.Icc a b, f x ∂N ω) = fun ω ↦ ∫ x, g x ∂N ω :=
    funext fun ω ↦ (integral_indicator hWMeas).symm
  rw [hFunEq]
  refine ⟨integrable_integral_of_isPoissonRandomMeasure hp hgMeas hgIntLam, ?_⟩
  rw [integral_integral_of_isPoissonRandomMeasure hp hgMeas hgIntLam, integral_smul_measure,
    ENNReal.toReal_ofReal hρ, smul_eq_mul, integral_indicator hWMeas, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Campbell first-moment formula on a compact 2D rectangle `Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂`
(`a₁ ≤ b₁`, `a₂ ≤ b₂`) for a homogeneous Poisson random measure `N` on `ℝ × ℝ` with intensity
`β ≥ 0` and any function `f` continuous on the rectangle. -/
theorem campbell_Icc_prod_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {β : ℝ} (hβ : 0 ≤ β)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N ((ENNReal.ofReal β) • volume))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :
    Integrable (fun ω ↦ ∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, f x ∂N ω) P ∧
      (∫ ω, (∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, f x ∂N ω) ∂P) =
        β * ∫ y in a₂..b₂, ∫ x in a₁..b₁, f (x, y) := by
  let W : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  let g : ℝ × ℝ → ℝ := W.indicator f
  have hWMeas : MeasurableSet W := measurableSet_Icc.prod measurableSet_Icc
  have hgMeas : Measurable g := MeasureTheory.measurable_indicator_of_continuousOn hWMeas hf
  have hfIntOn : IntegrableOn f W (volume : Measure (ℝ × ℝ)) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hgIntVol : Integrable g (volume : Measure (ℝ × ℝ)) :=
    hfIntOn.integrable_indicator hWMeas
  have hgIntLam : Integrable g ((ENNReal.ofReal β) • (volume : Measure (ℝ × ℝ))) :=
    hgIntVol.smul_measure ENNReal.ofReal_ne_top
  have : IsLocallyFiniteMeasure ((ENNReal.ofReal β) • (volume : Measure (ℝ × ℝ))) :=
    (volume : Measure (ℝ × ℝ)).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have hFunEq :
      (fun ω ↦ ∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, f x ∂N ω) = fun ω ↦ ∫ x, g x ∂N ω :=
    funext fun ω ↦ (integral_indicator hWMeas).symm
  rw [hFunEq]
  refine ⟨integrable_integral_of_isPoissonRandomMeasure hp hgMeas hgIntLam, ?_⟩
  rw [integral_integral_of_isPoissonRandomMeasure hp hgMeas hgIntLam, integral_smul_measure,
    ENNReal.toReal_ofReal hβ, smul_eq_mul, integral_indicator hWMeas]
  congr 1
  have hProd :
      ((volume : Measure (ℝ × ℝ)).restrict W) =
        ((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)).prod
          ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hfIntProd : Integrable f
      (((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)).prod
        ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂))) := by
    rwa [← hProd]
  rw [hProd, integral_prod_symm f hfIntProd]
  have hInner (y : ℝ) :
      (∫ x, f (x, y) ∂(volume : Measure ℝ).restrict (Set.Icc a₁ b₁)) =
        ∫ x in a₁..b₁, f (x, y) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₁]
  simp_rw [hInner]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₂]

/-- Campbell first-moment expectation for a `PointConfig ℝ` random point configuration whose
induced counting measure is a homogeneous Poisson random measure of intensity `ρ`. -/
theorem campbell_Icc_pointConfig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Φ : Ω → PointConfig ℝ) {ρ : ℝ≥0}
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (Φ ω).toMeasure)
      ((ρ : ℝ≥0∞) • volume))
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ ω, (∑' x : ((Φ ω).window (Set.Icc a b)).pts, f x.val) ∂P) =
      (ρ : ℝ) * ∫ x in a..b, f x := by
  have hp' : TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (Φ ω).toMeasure)
      ((ENNReal.ofReal (ρ : ℝ)) • (volume : Measure ℝ)) := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hEq :
      (fun ω : Ω ↦ ∑' x : ((Φ ω).window (Set.Icc a b)).pts, f x.val) =
        fun ω : Ω ↦ ∫ x in Set.Icc a b, f x ∂(Φ ω).toMeasure :=
    funext fun ω ↦ (MeasureTheory.integral_Icc_pointConfig_toMeasure (Φ ω) hf).symm
  rw [hEq]
  exact (campbell_Icc_isPoissonRandomMeasure ρ.coe_nonneg hp' hab hf).2

/-- Campbell first-moment expectation for a `PointConfig (ℝ × ℝ)` random point configuration whose
induced counting measure is a homogeneous Poisson random measure of intensity `β`. -/
theorem campbell_Icc_prod_pointConfig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Φ : Ω → PointConfig (ℝ × ℝ)) {β : ℝ≥0}
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (Φ ω).toMeasure)
      ((β : ℝ≥0∞) • volume))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :
    (∫ ω, (∑' x : ((Φ ω).window (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)).pts, f x.val) ∂P) =
      (β : ℝ) * ∫ y in a₂..b₂, ∫ x in a₁..b₁, f (x, y) := by
  have hp' : TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (Φ ω).toMeasure)
      ((ENNReal.ofReal (β : ℝ)) • (volume : Measure (ℝ × ℝ))) := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hEq :
      (fun ω : Ω ↦ ∑' x : ((Φ ω).window (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)).pts, f x.val) =
        fun ω : Ω ↦ ∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, f x ∂(Φ ω).toMeasure :=
    funext fun ω ↦ (MeasureTheory.integral_Icc_prod_pointConfig_toMeasure (Φ ω) hf).symm
  rw [hEq]
  exact (campbell_Icc_prod_isPoissonRandomMeasure β.coe_nonneg hp' ha₁ ha₂ hf).2

private lemma poissonMeasure_two_le_le (r : ℝ≥0) :
    poissonMeasure r {k : ℕ | 2 ≤ k} ≤ ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by
  have hLint := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (fun k ↦ Nat.cast_nonneg (k.descFactorial 2)) r
    (TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2)
  have hPoint (k : ℕ) :
      (2 : ℝ≥0∞) * {k : ℕ | 2 ≤ k}.indicator (1 : ℕ → ℝ≥0∞) k ≤
        ENNReal.ofReal (k.descFactorial 2 : ℝ) := by
    rw [ENNReal.ofReal_natCast]
    by_cases hk : 2 ≤ k
    · simp only [Set.mem_ofPred_eq, hk, Set.indicator_of_mem, Pi.one_apply, mul_one]
      rcases k with _ | _ | k
      · omega
      · omega
      · have hdesc : 2 ≤ (k + 2).descFactorial 2 := by
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
          have hsub : k + 2 - 1 = k + 1 := by omega
          rw [hsub]
          nlinarith
        exact_mod_cast hdesc
    · simp [hk]
  have hMul : (2 : ℝ≥0∞) * poissonMeasure r {k : ℕ | 2 ≤ k} ≤ ENNReal.ofReal ((r : ℝ) ^ 2) := by
    calc
      (2 : ℝ≥0∞) * poissonMeasure r {k : ℕ | 2 ≤ k}
          = ∫⁻ k, (2 : ℝ≥0∞) * {k : ℕ | 2 ≤ k}.indicator (1 : ℕ → ℝ≥0∞) k
              ∂poissonMeasure r := by
            rw [lintegral_const_mul _ (Measurable.of_discrete), lintegral_indicator_one
              (MeasurableSet.of_discrete)]
      _ ≤ ∫⁻ k, ENNReal.ofReal (k.descFactorial 2 : ℝ) ∂poissonMeasure r :=
            lintegral_mono hPoint
      _ = ENNReal.ofReal ((r : ℝ) ^ 2) := hLint
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    (by simpa [mul_comm] using hMul)

private lemma ae_simple_on_of_dyadic {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {Λ : Measure S} [SigmaFinite Λ] {B : Set S} {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    {cell : (m : ℕ) → ι m → Set S} (hCov : ∀ m, B ⊆ ⋃ i, cell m i)
    (hMeas : ∀ m i, MeasurableSet (cell m i)) {c : ℝ≥0}
    (hCell : ∀ m i, Λ (cell m i) ≤ ENNReal.ofReal ((c : ℝ) / (Fintype.card (ι m) : ℝ)))
    (hPos : ∀ m, 0 < Fintype.card (ι m))
    (hTendsto : Filter.Tendsto (fun m ↦ (Fintype.card (ι m) : ℝ)⁻¹) Filter.atTop (nhds 0))
    (hIV : ∀ᵐ μ ∂Λ.poissonLaw, μ.IsIntegerValued) :
    ∀ᵐ μ ∂Λ.poissonLaw, ∀ x ∈ B, μ {x} ≤ 1 := by
  let hprm := Measure.isPoissonRandomMeasure_poissonLaw Λ
  let Bad : Set (Measure S) := {μ | μ.IsIntegerValued ∧ ∃ x ∈ B, 1 < μ {x}}
  have hBound (m : ℕ) :
      Λ.poissonLaw Bad ≤ ENNReal.ofReal ((c : ℝ) ^ 2 / 2 * (Fintype.card (ι m) : ℝ)⁻¹) := by
    have hSub : Bad ⊆ ⋃ i : ι m, {μ : Measure S | (2 : ℝ≥0∞) ≤ μ (cell m i)} := by
      rintro μ ⟨hμIV, x, hxB, hxGt⟩
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hCov m hxB)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hTwoLe : (2 : ℝ≥0∞) ≤ μ {x} := by
        rcases Measure.isIntegerValued_iff.mp hμIV {x} (measurableSet_singleton x) with
          ⟨n, hn⟩ | htop
        · rw [hn] at hxGt ⊢
          have hn1 : 1 < n := by exact_mod_cast hxGt
          exact_mod_cast (by omega : 2 ≤ n)
        · rw [htop]
          exact le_top
      exact hTwoLe.trans (measure_mono (Set.singleton_subset_iff.mpr hxi))
    have hCellProb (i : ι m) :
        Λ.poissonLaw {μ : Measure S | (2 : ℝ≥0∞) ≤ μ (cell m i)} ≤
          ENNReal.ofReal (((c : ℝ) / (Fintype.card (ι m) : ℝ)) ^ 2 / 2) := by
      have hFin : Λ (cell m i) < ∞ :=
        (hCell m i).trans_lt ENNReal.ofReal_lt_top
      have hLaw := hprm.hasLaw (hMeas m i) hFin
      have hMapEq :
          Measure.map (fun μ : Measure S ↦ μ (cell m i)) Λ.poissonLaw =
            (poissonMeasure (Λ (cell m i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞) := by
        simpa only [id_eq] using hLaw.map_eq
      have hPre :
          Λ.poissonLaw {μ : Measure S | (2 : ℝ≥0∞) ≤ μ (cell m i)} =
            poissonMeasure (Λ (cell m i)).toNNReal {k : ℕ | 2 ≤ k} := by
        have hEq1 :
            {μ : Measure S | (2 : ℝ≥0∞) ≤ μ (cell m i)} =
              (fun μ : Measure S ↦ μ (cell m i)) ⁻¹' Set.Ici (2 : ℝ≥0∞) := rfl
        have hEq2 :
            (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ici (2 : ℝ≥0∞) = {k : ℕ | 2 ≤ k} := by
          ext k
          simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
          exact_mod_cast Iff.rfl
        rw [hEq1, ← Measure.map_apply (Measure.measurable_coe (hMeas m i)) measurableSet_Ici,
          hMapEq, Measure.map_apply Measurable.of_discrete measurableSet_Ici, hEq2]
      rw [hPre]
      refine (poissonMeasure_two_le_le _).trans (ENNReal.ofReal_le_ofReal ?_)
      have hToReal :
          ((Λ (cell m i)).toNNReal : ℝ) ≤ (c : ℝ) / (Fintype.card (ι m) : ℝ) := by
        have h1 :
            (Λ (cell m i)).toReal ≤
              (ENNReal.ofReal ((c : ℝ) / (Fintype.card (ι m) : ℝ))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCell m i)
        rwa [ENNReal.toReal_ofReal (by positivity), ← ENNReal.coe_toNNReal hFin.ne,
          ENNReal.coe_toReal] at h1
      have hSq :
          ((Λ (cell m i)).toNNReal : ℝ) ^ 2 ≤ ((c : ℝ) / (Fintype.card (ι m) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (NNReal.coe_nonneg _) hToReal 2
      linarith
    have hUnion :
        Λ.poissonLaw Bad ≤
          ∑ i : ι m, Λ.poissonLaw {μ : Measure S | (2 : ℝ≥0∞) ≤ μ (cell m i)} :=
      (measure_mono hSub).trans (measure_iUnion_fintype_le Λ.poissonLaw _)
    have hCardPos : (0 : ℝ) < (Fintype.card (ι m) : ℝ) := Nat.cast_pos.mpr (hPos m)
    have hEqAlg :
        (Fintype.card (ι m) : ℝ≥0∞) *
            ENNReal.ofReal (((c : ℝ) / (Fintype.card (ι m) : ℝ)) ^ 2 / 2) =
          ENNReal.ofReal ((c : ℝ) ^ 2 / 2 * (Fintype.card (ι m) : ℝ)⁻¹) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      field_simp [hCardPos.ne']
    calc
      Λ.poissonLaw Bad
          ≤ ∑ _i : ι m, ENNReal.ofReal (((c : ℝ) / (Fintype.card (ι m) : ℝ)) ^ 2 / 2) :=
            hUnion.trans (Finset.sum_le_sum fun i _ ↦ hCellProb i)
      _ = (Fintype.card (ι m) : ℝ≥0∞) *
            ENNReal.ofReal (((c : ℝ) / (Fintype.card (ι m) : ℝ)) ^ 2 / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((c : ℝ) ^ 2 / 2 * (Fintype.card (ι m) : ℝ)⁻¹) := hEqAlg
  have hLim :
      Filter.Tendsto (fun m ↦ ENNReal.ofReal ((c : ℝ) ^ 2 / 2 * (Fintype.card (ι m) : ℝ)⁻¹))
        Filter.atTop (nhds 0) := by
    have hLimReal :
        Filter.Tendsto (fun m ↦ (c : ℝ) ^ 2 / 2 * (Fintype.card (ι m) : ℝ)⁻¹)
          Filter.atTop (nhds ((c : ℝ) ^ 2 / 2 * 0)) :=
      tendsto_const_nhds.mul hTendsto
    rw [mul_zero] at hLimReal
    have hComp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLimReal
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hComp
  have hNull : Λ.poissonLaw Bad = 0 :=
    le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Filter.Eventually.of_forall hBound))
      zero_le
  have hNotBad : ∀ᵐ μ ∂Λ.poissonLaw, ¬ (μ.IsIntegerValued ∧ ∃ x ∈ B, 1 < μ {x}) :=
    ae_iff.mpr (by simpa [Bad] using hNull)
  filter_upwards [hIV, hNotBad] with μ hμIV hμNot x hxB
  by_contra hGt
  exact hμNot ⟨hμIV, x, hxB, lt_of_not_ge hGt⟩

private def dyadicInterval (k : ℤ) (m : ℕ) (i : Fin (2 ^ m)) : Set ℝ :=
  Set.Icc ((k : ℝ) + (i : ℝ) / (2 : ℝ) ^ m) ((k : ℝ) + ((i : ℝ) + 1) / (2 : ℝ) ^ m)

private lemma subset_iUnion_dyadicInterval (k : ℤ) (m : ℕ) :
    Set.Icc (k : ℝ) (k + 1) ⊆ ⋃ i : Fin (2 ^ m), dyadicInterval k m i := by
  intro x ⟨hxLo, hxHi⟩
  have hTwoPos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  by_cases hxTop : x = (k : ℝ) + 1
  · have hPos : 0 < 2 ^ m := by positivity
    let i : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt hPos zero_lt_one⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
    · have hiLe : (i : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
        exact_mod_cast h1
      have hDiv : (i : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one hTwoPos).mpr hiLe
      linarith
    · have hiEq : (i : ℝ) + 1 = (2 : ℝ) ^ m := by
        have h1 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.succ_le_of_lt hPos)
        exact_mod_cast h1
      rw [hxTop, hiEq, div_self hTwoPos.ne']
  · have hxLt : x < (k : ℝ) + 1 := lt_of_le_of_ne hxHi hxTop
    let n : ℕ := ⌊(x - (k : ℝ)) * (2 : ℝ) ^ m⌋₊
    have hnNonneg : 0 ≤ (x - (k : ℝ)) * (2 : ℝ) ^ m := by positivity
    have hnLt : n < 2 ^ m := by
      rw [Nat.floor_lt hnNonneg]
      have hSub : x - (k : ℝ) < 1 := by linarith
      calc
        (x - (k : ℝ)) * (2 : ℝ) ^ m < 1 * (2 : ℝ) ^ m := mul_lt_mul_of_pos_right hSub hTwoPos
        _ = ((2 ^ m : ℕ) : ℝ) := by norm_num
    refine Set.mem_iUnion.mpr ⟨⟨n, hnLt⟩, ?_, ?_⟩
    · have hFloorLe : (n : ℝ) ≤ (x - (k : ℝ)) * (2 : ℝ) ^ m := Nat.floor_le hnNonneg
      have hDiv : (n : ℝ) / (2 : ℝ) ^ m ≤ x - (k : ℝ) := (div_le_iff₀ hTwoPos).mpr hFloorLe
      linarith
    · have hLtSucc : (x - (k : ℝ)) * (2 : ℝ) ^ m < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hDiv : x - (k : ℝ) ≤ ((n : ℝ) + 1) / (2 : ℝ) ^ m :=
        (le_div_iff₀ hTwoPos).mpr hLtSucc.le
      linarith

private lemma volume_dyadicInterval (k : ℤ) (m : ℕ) (i : Fin (2 ^ m)) :
    (volume : Measure ℝ) (dyadicInterval k m i) = ENNReal.ofReal ((2 : ℝ) ^ m)⁻¹ := by
  rw [dyadicInterval, Real.volume_Icc]
  congr 1
  field_simp
  ring

private lemma isPoissonRandomMeasure_ofMeasure_of_ae_simple {S : Type*} [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] [WeaklyLocallyCompactSpace S]
    [SigmaCompactSpace S] (Λ : Measure S) [SigmaFinite Λ] [IsFiniteMeasureOnCompacts Λ]
    (hSimple : ∀ᵐ μ ∂Λ.poissonLaw, ∀ x : S, μ {x} ≤ 1) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (Λ.poissonLaw.map PointConfig.ofMeasure) PointConfig.toMeasure Λ := by
  have hprm := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hAeEq : (id : Measure S → Measure S) =ᵐ[Λ.poissonLaw]
      fun μ ↦ (PointConfig.ofMeasure μ).toMeasure := by
    filter_upwards [hprm.ae_isLocallyFiniteMeasure, hprm.ae_isIntegerValued, hSimple] with
      μ hLF hIV hS
    have : IsLocallyFiniteMeasure μ := hLF
    exact (PointConfig.toMeasure_ofMeasure hIV hS).symm
  have hCompMeas : Measurable (fun μ : Measure S ↦ (PointConfig.ofMeasure μ).toMeasure) :=
    PointConfig.measurable_toMeasure.comp PointConfig.measurable_ofMeasure
  have hCompPrm :
      TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw
        (fun μ : Measure S ↦ (PointConfig.ofMeasure μ).toMeasure) Λ :=
    hprm.congr hCompMeas hAeEq
  have hIdent :
      IdentDistrib (fun μ : Measure S ↦ (PointConfig.ofMeasure μ).toMeasure)
        PointConfig.toMeasure Λ.poissonLaw (Λ.poissonLaw.map PointConfig.ofMeasure) := by
    refine ⟨hCompMeas.aemeasurable, PointConfig.measurable_toMeasure.aemeasurable, ?_⟩
    change Λ.poissonLaw.map (PointConfig.toMeasure ∘ PointConfig.ofMeasure) =
      (Λ.poissonLaw.map PointConfig.ofMeasure).map PointConfig.toMeasure
    exact (Measure.map_map PointConfig.measurable_toMeasure PointConfig.measurable_ofMeasure).symm
  exact hCompPrm.of_identDistrib PointConfig.measurable_toMeasure hIdent

/-- Canonical simple point-configuration realization of a homogeneous Poisson random measure on `ℝ`
with intensity `ρ`: pushing `((ρ : ℝ≥0∞) • volume).poissonLaw` forward along
`PointConfig.ofMeasure` makes `PointConfig.toMeasure` a Poisson random measure with intensity
`(ρ : ℝ≥0∞) • volume`. -/
theorem isPoissonRandomMeasure_ofMeasure_poissonLaw_real (ρ : ℝ≥0) :
    TauCeti.Probability.IsPoissonRandomMeasure
      ((((ρ : ℝ≥0∞) • (volume : Measure ℝ)).poissonLaw).map PointConfig.ofMeasure)
      PointConfig.toMeasure ((ρ : ℝ≥0∞) • volume) := by
  let Λ : Measure ℝ := (ρ : ℝ≥0∞) • (volume : Measure ℝ)
  have : IsLocallyFiniteMeasure Λ :=
    (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hprm := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hSimpleBox (k : ℤ) : ∀ᵐ μ ∂Λ.poissonLaw, ∀ x ∈ Set.Icc (k : ℝ) (k + 1), μ {x} ≤ 1 := by
    refine ae_simple_on_of_dyadic (c := ρ) (subset_iUnion_dyadicInterval k)
      (fun _ _ ↦ measurableSet_Icc) (fun m i ↦ ?_)
      (fun m ↦ by simp only [Fintype.card_fin]; positivity) ?_ hprm.ae_isIntegerValued
    · simp only [Λ, smul_apply, smul_eq_mul, volume_dyadicInterval, Fintype.card_fin]
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg ρ), div_eq_mul_inv]
      push_cast
      exact le_rfl
    · simpa [Fintype.card_fin, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hSimple : ∀ᵐ μ ∂Λ.poissonLaw, ∀ x : ℝ, μ {x} ≤ 1 := by
    filter_upwards [ae_all_iff.mpr hSimpleBox] with μ hμ x
    exact hμ ⌊x⌋ x ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  exact isPoissonRandomMeasure_ofMeasure_of_ae_simple Λ hSimple

/-- Canonical simple point-configuration realization of a homogeneous Poisson random measure on
`ℝ × ℝ` with intensity `β`: pushing `((β : ℝ≥0∞) • volume).poissonLaw` forward along
`PointConfig.ofMeasure` makes `PointConfig.toMeasure` a Poisson random measure with intensity
`(β : ℝ≥0∞) • volume`. -/
theorem isPoissonRandomMeasure_ofMeasure_poissonLaw_prod_real (β : ℝ≥0) :
    TauCeti.Probability.IsPoissonRandomMeasure
      ((((β : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))).poissonLaw).map PointConfig.ofMeasure)
      PointConfig.toMeasure ((β : ℝ≥0∞) • volume) := by
  let Λ : Measure (ℝ × ℝ) := (β : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))
  have : IsLocallyFiniteMeasure Λ :=
    (volume : Measure (ℝ × ℝ)).isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hprm := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hSimpleBox (k : ℤ × ℤ) :
      ∀ᵐ μ ∂Λ.poissonLaw,
        ∀ x ∈ Set.Icc (k.1 : ℝ) (k.1 + 1) ×ˢ Set.Icc (k.2 : ℝ) (k.2 + 1), μ {x} ≤ 1 := by
    let cell (m : ℕ) (p : Fin (2 ^ m) × Fin (2 ^ m)) : Set (ℝ × ℝ) :=
      dyadicInterval k.1 m p.1 ×ˢ dyadicInterval k.2 m p.2
    have hCov (m : ℕ) :
        Set.Icc (k.1 : ℝ) (k.1 + 1) ×ˢ Set.Icc (k.2 : ℝ) (k.2 + 1) ⊆ ⋃ p, cell m p := by
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (subset_iUnion_dyadicInterval k.1 m hx₁)
      obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp (subset_iUnion_dyadicInterval k.2 m hx₂)
      exact Set.mem_iUnion.mpr ⟨(i₁, i₂), hi₁, hi₂⟩
    refine ae_simple_on_of_dyadic (c := β) hCov
      (fun _ _ ↦ measurableSet_Icc.prod measurableSet_Icc)
      (fun m p ↦ ?_) (fun m ↦ by simp only [Fintype.card_prod, Fintype.card_fin]; positivity)
      ?_ hprm.ae_isIntegerValued
    · simp only [Λ, smul_apply, smul_eq_mul, cell, Measure.volume_eq_prod,
        Measure.prod_prod, volume_dyadicInterval, Fintype.card_prod, Fintype.card_fin]
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg β),
        div_eq_mul_inv]
      push_cast
      rw [mul_inv]
    · have hLim1 : Filter.Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) Filter.atTop (nhds 0) := by
        simpa [inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv] using
        (by simpa [mul_zero] using hLim1.mul hLim1)
  have hSimple : ∀ᵐ μ ∂Λ.poissonLaw, ∀ x : ℝ × ℝ, μ {x} ≤ 1 := by
    filter_upwards [ae_all_iff.mpr hSimpleBox] with μ hμ x
    exact hμ (⌊x.1⌋, ⌊x.2⌋) x
      ⟨⟨Int.floor_le x.1, (Int.lt_floor_add_one x.1).le⟩,
        ⟨Int.floor_le x.2, (Int.lt_floor_add_one x.2).le⟩⟩
  exact isPoissonRandomMeasure_ofMeasure_of_ae_simple Λ hSimple

end ProbabilityTheory
