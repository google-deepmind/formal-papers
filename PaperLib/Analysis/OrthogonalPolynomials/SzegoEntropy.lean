module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.OrthogonalPolynomials.CircleMeasure

import PaperLib.Analysis.OrthogonalPolynomials.CircleFatou
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Szegő Measures and Relative Entropy on the Unit Circle

Develops the Szegő class `IsSzegoMeasure` and the Szegő relative entropy `szegoEntropy μ z`
on the open unit disk `‖z‖ < 1`, including full topological support, nonnegativity via Jensen's
inequality, Harnack–Jensen monotonicity, explicit Haar and Poisson-kernel witnesses, and almost
everywhere nontangential and radial convergence to zero via Fatou's limit theorems.

## Main declarations

* `MeasureTheory.IsSzegoMeasure`, `MeasureTheory.isSzegoMeasure_def`,
  `MeasureTheory.isSzegoMeasure_iff`, `MeasureTheory.IsSzegoMeasure.support_eq_univ`,
  `MeasureTheory.IsSzegoMeasure.infinite_support`,
  `MeasureTheory.IsSzegoMeasure.integrable_log_mul_poissonKernel`: the Szegő class of finite
  Borel measures on `Circle` with `circleLebesgueMeasure`-a.e. positive Radon–Nikodym
  derivative and log-integrable density.
* `MeasureTheory.szegoEntropy`, `MeasureTheory.szegoEntropy_def`,
  `MeasureTheory.szegoEntropy_nonneg`,
  `MeasureTheory.szegoEntropy_le_of_mul_poissonKernel_le`,
  `MeasureTheory.mul_szegoEntropy_le_of_mul_poissonKernel_le`: Szegő relative entropy on the open
  unit disk, nonnegativity, and Harnack–Jensen monotonicity.
* `MeasureTheory.isSzegoMeasure_circleLebesgueMeasure`,
  `MeasureTheory.szegoEntropy_circleLebesgueMeasure_eq_zero`,
  `MeasureTheory.isSzegoMeasure_of_continuous_pos`,
  `MeasureTheory.szegoEntropy_poissonKernelMeasure`: Haar and positive continuous density
  witnesses and exact entropy formula for Poisson-kernel measures.
* `MeasureTheory.tendsto_szegoEntropy_nontangential_ae`,
  `MeasureTheory.tendsto_szegoEntropy_radial_ae`: almost everywhere nontangential and radial
  convergence of Szegő relative entropy to zero.

## References

* Roman Bessonov, *On rate of convergence for universality limits*, arXiv:2306.13722 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

private lemma continuous_circle_coe : Continuous ((↑) : Circle → ℂ) :=
  continuous_subtypeVal

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Circle) [IsFiniteMeasure μ] {f : Circle → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Szegő Measures and Szegő Relative Entropy -/

/-- A finite Borel measure `μ` on `Circle` belongs to the **Szegő class** if its Radon–Nikodym
derivative `w(ξ) = (μ.rnDeriv circleLebesgueMeasure ξ).toReal` is positive
`circleLebesgueMeasure`-almost everywhere and `log ∘ w` is integrable against
`circleLebesgueMeasure`. -/
def IsSzegoMeasure (μ : Measure Circle) : Prop :=
  (∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < (μ.rnDeriv circleLebesgueMeasure ξ).toReal) ∧
    Integrable (fun ξ : Circle ↦ Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
      circleLebesgueMeasure

/-- Definitional unfolding of `MeasureTheory.IsSzegoMeasure`. -/
theorem isSzegoMeasure_def (μ : Measure Circle) :
    IsSzegoMeasure μ ↔
      (∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < (μ.rnDeriv circleLebesgueMeasure ξ).toReal) ∧
        Integrable (fun ξ : Circle ↦ Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
          circleLebesgueMeasure :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsSzegoMeasure`. -/
theorem isSzegoMeasure_iff (μ : Measure Circle) :
    IsSzegoMeasure μ ↔
      (∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < (μ.rnDeriv circleLebesgueMeasure ξ).toReal) ∧
        Integrable (fun ξ : Circle ↦ Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
          circleLebesgueMeasure :=
  Iff.rfl

/-- A Szegő measure has full topological support `Set.univ` on `Circle`. -/
theorem IsSzegoMeasure.support_eq_univ {μ : Measure Circle}
    (hμ : IsSzegoMeasure μ) : μ.support = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hUz
  obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hUz
  have hpos_m : 0 < circleLebesgueMeasure V :=
    (Measure.mem_support_iff_forall (μ := circleLebesgueMeasure) z).mp
      (by rw [support_circleLebesgueMeasure]; exact mem_univ z) V (hVopen.mem_nhds hzV)
  have hwd_pos : 0 < (circleLebesgueMeasure.withDensity (μ.rnDeriv circleLebesgueMeasure)) V := by
    rw [withDensity_apply _ hVopen.measurableSet]
    have hae_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure,
        0 < μ.rnDeriv circleLebesgueMeasure ξ := by
      filter_upwards [hμ.1] with ξ hξ
      by_contra! hle
      have h0 : μ.rnDeriv circleLebesgueMeasure ξ = 0 := nonpos_iff_eq_zero.mp hle
      rw [h0, ENNReal.toReal_zero] at hξ
      exact lt_irrefl 0 hξ
    rw [setLIntegral_pos_iff (Measure.measurable_rnDeriv _ _)]
    have hcompl0 :
        circleLebesgueMeasure (Function.support (μ.rnDeriv circleLebesgueMeasure))ᶜ = 0 := by
      rw [ae_iff] at hae_pos
      convert hae_pos using 2
      ext ξ; simp [Function.mem_support, pos_iff_ne_zero]
    by_contra! hzero
    have hzero_eq : circleLebesgueMeasure
        (Function.support (μ.rnDeriv circleLebesgueMeasure) ∩ V) = 0 :=
      nonpos_iff_eq_zero.mp hzero
    have hle_sum : circleLebesgueMeasure V ≤
        circleLebesgueMeasure (Function.support (μ.rnDeriv circleLebesgueMeasure) ∩ V) +
          circleLebesgueMeasure (Function.support (μ.rnDeriv circleLebesgueMeasure))ᶜ :=
      calc
        circleLebesgueMeasure V
            ≤ circleLebesgueMeasure (Function.support (μ.rnDeriv circleLebesgueMeasure) ∩ V ∪
                (Function.support (μ.rnDeriv circleLebesgueMeasure))ᶜ) :=
              measure_mono fun x hx ↦ by
                by_cases h : x ∈ Function.support (μ.rnDeriv circleLebesgueMeasure)
                · exact Or.inl ⟨h, hx⟩
                · exact Or.inr h
        _ ≤ _ := measure_union_le _ _
    rw [hzero_eq, hcompl0, add_zero] at hle_sum
    exact hpos_m.not_ge hle_sum
  exact lt_of_lt_of_le hwd_pos ((Measure.le_iff'.1 (Measure.withDensity_rnDeriv_le _ _) V).trans
    (measure_mono hVU))

/-- A Szegő measure has infinite topological support on `Circle`. -/
theorem IsSzegoMeasure.infinite_support {μ : Measure Circle}
    (hμ : IsSzegoMeasure μ) : μ.support.Infinite := by
  rw [hμ.support_eq_univ]
  exact ((Set.Ioc_infinite Real.two_pi_pos).image
    (Circle.exp_injOn_Ioc (by norm_num : 2 * Real.pi - 0 ≤ 2 * Real.pi))).mono (Set.subset_univ _)

private lemma poissonKernel_circle_continuous {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun ξ : Circle ↦ poissonKernel 0 z (ξ : ℂ)) := by
  have hden : ∀ ξ : Circle, ‖(ξ : ℂ) - z‖ ^ 2 ≠ 0 := fun ξ ↦
    pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hz)
      (by simpa [Circle.norm_coe] using norm_sub_norm_le (ξ : ℂ) z)))
  simp_rw [poissonKernel_def, sub_zero, Circle.norm_coe, one_pow]
  exact continuous_const.div (((continuous_circle_coe.sub continuous_const).norm).pow 2) hden

private lemma poissonKernel_circle_pos_and_bound {z : ℂ} (hz : ‖z‖ < 1) :
    (∀ ξ : Circle, 0 < poissonKernel 0 z (ξ : ℂ)) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
        ∀ ξ : Circle, C₁ ≤ poissonKernel 0 z (ξ : ℂ) ∧ poissonKernel 0 z (ξ : ℂ) ≤ C₂ := by
  have h1 : ∀ ξ : Circle, 1 - ‖z‖ ≤ ‖(ξ : ℂ) - z‖ := fun ξ ↦ by
    simpa [Circle.norm_coe] using norm_sub_norm_le (ξ : ℂ) z
  have h2 : ∀ ξ : Circle, ‖(ξ : ℂ) - z‖ ≤ 1 + ‖z‖ := fun ξ ↦
    (norm_sub_le (ξ : ℂ) z).trans (by rw [Circle.norm_coe])
  have h1_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have h2_pos : 0 < 1 + ‖z‖ := by positivity
  have hnum_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine ⟨fun ξ ↦ by
      rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
      exact div_pos hnum_pos (pow_pos (h1_pos.trans_le (h1 ξ)) 2),
    (1 - ‖z‖) / (1 + ‖z‖), (1 + ‖z‖) / (1 - ‖z‖), div_pos h1_pos h2_pos, ?_, fun ξ ↦ ?_⟩
  · rw [div_le_div_iff₀ h2_pos h1_pos]
    nlinarith [norm_nonneg z]
  · rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
    have hnum_eq : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
    have hden_pos : 0 < ‖(ξ : ℂ) - z‖ ^ 2 := pow_pos (h1_pos.trans_le (h1 ξ)) 2
    constructor
    · calc
        (1 - ‖z‖) / (1 + ‖z‖) = ((1 - ‖z‖) * (1 + ‖z‖)) / (1 + ‖z‖) ^ 2 := by
          field_simp [h2_pos.ne']
        _ ≤ ((1 - ‖z‖) * (1 + ‖z‖)) / ‖(ξ : ℂ) - z‖ ^ 2 :=
          div_le_div_of_nonneg_left (hnum_eq ▸ hnum_pos.le) hden_pos
            (pow_le_pow_left₀ (norm_nonneg _) (h2 ξ) 2)
        _ = (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2 := by rw [hnum_eq]
    · calc
        (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2
            = ((1 - ‖z‖) * (1 + ‖z‖)) / ‖(ξ : ℂ) - z‖ ^ 2 := by rw [hnum_eq]
        _ ≤ ((1 - ‖z‖) * (1 + ‖z‖)) / (1 - ‖z‖) ^ 2 :=
          div_le_div_of_nonneg_left (hnum_eq ▸ hnum_pos.le) (pow_pos h1_pos 2)
            (pow_le_pow_left₀ h1_pos.le (h1 ξ) 2)
        _ = (1 + ‖z‖) / (1 - ‖z‖) := by field_simp [h1_pos.ne']

/-- For a Szegő measure `μ` and any `‖z‖ < 1`,
`ξ ↦ log ((μ.rnDeriv circleLebesgueMeasure ξ).toReal) * poissonKernel 0 z ξ` is integrable with
respect to `circleLebesgueMeasure`. -/
theorem IsSzegoMeasure.integrable_log_mul_poissonKernel {μ : Measure Circle}
    (hμ : IsSzegoMeasure μ) {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable
      (fun ξ : Circle ↦ Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
        poissonKernel 0 z (ξ : ℂ))
      circleLebesgueMeasure := by
  have hcont := poissonKernel_circle_continuous hz
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hint :=
    hμ.2.bdd_mul hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ hC ξ (mem_univ ξ))
  simpa only [mul_comm] using hint

/-- The **Szegő relative entropy** of a measure `μ` on `Circle` evaluated at `z ∈ 𝔻`:
`S(μ; z) = log (∫ ξ, P_z(ξ) dμ(ξ)) - ∫ ξ, log w(ξ) P_z(ξ) dm(ξ)`,
where `w(ξ) = (μ.rnDeriv circleLebesgueMeasure ξ).toReal`. -/
def szegoEntropy (μ : Measure Circle) (z : ℂ) : ℝ :=
  Real.log (∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ) -
    ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
      poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure

/-- Definitional unfolding of `MeasureTheory.szegoEntropy`. -/
theorem szegoEntropy_def (μ : Measure Circle) (z : ℂ) :
    szegoEntropy μ z =
      Real.log (∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ) -
        ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
          poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure :=
  rfl

private lemma rnDeriv_integrable_of_isFiniteMeasure (μ : Measure Circle) [IsFiniteMeasure μ] :
    Integrable (fun ξ : Circle ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
      circleLebesgueMeasure := by
  refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
  exact (lt_of_le_of_lt Measure.lintegral_rnDeriv_le (measure_lt_top μ Set.univ)).ne

private lemma integral_ge_withDensity_of_nonneg (μ : Measure Circle) [IsFiniteMeasure μ]
    {p : Circle → ℝ} (hp_cont : Continuous p) (hp_nn : ∀ ξ : Circle, 0 ≤ p ξ) :
    ∫ ξ : Circle, p ξ * (μ.rnDeriv circleLebesgueMeasure ξ).toReal ∂circleLebesgueMeasure ≤
      ∫ ξ : Circle, p ξ ∂μ := by
  have hwd_eq : ∫ ξ : Circle, p ξ
      ∂(circleLebesgueMeasure.withDensity (μ.rnDeriv circleLebesgueMeasure)) =
      ∫ ξ : Circle, p ξ * (μ.rnDeriv circleLebesgueMeasure ξ).toReal
        ∂circleLebesgueMeasure := by
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (μ.rnDeriv_lt_top circleLebesgueMeasure)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  rw [← hwd_eq]
  exact integral_mono_measure (Measure.withDensity_rnDeriv_le μ circleLebesgueMeasure)
    (Eventually.of_forall hp_nn) (integrable_of_continuous_circle μ hp_cont)

private lemma pos_and_integral_log_mul_le_log_integral {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsSzegoMeasure μ) {p : Circle → ℝ} (hp_cont : Continuous p)
    (hp_nn : ∀ ξ : Circle, 0 ≤ p ξ)
    (hp_one : ∫ ξ : Circle, p ξ ∂circleLebesgueMeasure = 1) :
    0 < ∫ ξ : Circle, p ξ * (μ.rnDeriv circleLebesgueMeasure ξ).toReal ∂circleLebesgueMeasure ∧
      ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * p ξ
          ∂circleLebesgueMeasure ≤
        Real.log (∫ ξ : Circle, p ξ * (μ.rnDeriv circleLebesgueMeasure ξ).toReal
          ∂circleLebesgueMeasure) := by
  let p_enn : Circle → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (p ξ)
  let ν : Measure Circle := circleLebesgueMeasure.withDensity p_enn
  have hp_int := integrable_of_continuous_circle circleLebesgueMeasure hp_cont
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall hp_nn),
      hp_one, ENNReal.ofReal_one]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hp_cont.continuousOn
  let w : Circle → ℝ := fun ξ ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal
  have hw_pos : ∀ᵐ ξ ∂ν, w ξ ∈ Ioi (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le hμ.1
  have hw_int : Integrable w ν := by
    rw [show ν = circleLebesgueMeasure.withDensity p_enn from rfl,
      integrable_withDensity_iff_integrable_smul' (hp_cont.measurable.ennreal_ofReal)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq : (fun ξ : Circle ↦ (p_enn ξ).toReal • w ξ) = fun ξ ↦ p ξ * w ξ := by
      ext ξ
      dsimp only [p_enn, w]
      rw [ENNReal.toReal_ofReal (hp_nn ξ), smul_eq_mul]
    rw [h_eq]
    exact (rnDeriv_integrable_of_isFiniteMeasure μ).bdd_mul hp_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hB ξ (mem_univ ξ))
  have hlog_int : Integrable (Real.log ∘ w) ν := by
    rw [show ν = circleLebesgueMeasure.withDensity p_enn from rfl,
      integrable_withDensity_iff_integrable_smul' (hp_cont.measurable.ennreal_ofReal)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq : (fun ξ : Circle ↦ (p_enn ξ).toReal • (Real.log ∘ w) ξ) =
        fun ξ ↦ p ξ * Real.log (w ξ) := by
      ext ξ
      dsimp only [p_enn, w, Function.comp_apply]
      rw [ENNReal.toReal_ofReal (hp_nn ξ), smul_eq_mul]
    rw [h_eq]
    exact hμ.2.bdd_mul hp_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ hB ξ (mem_univ ξ))
  let C : ℝ := ∫ ξ : Circle, w ξ ∂ν
  have hC_pos : 0 < C := by
    dsimp only [C]
    rw [← setIntegral_univ, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.le)) hw_int.integrableOn]
    rw [Function.support]
    have hcomp : ν ({ξ : Circle | w ξ ≠ 0} ∩ Set.univ)ᶜ = 0 := by
      rw [Set.inter_univ, Set.compl_ofPred]
      rw [ae_iff] at hw_pos
      refine measure_mono_null (fun ξ hξ ↦ ?_) hw_pos
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_Ioi, not_lt] at hξ ⊢
      exact hξ.le
    by_contra! hzero
    have hzero_eq : ν ({ξ : Circle | w ξ ≠ 0} ∩ Set.univ) = 0 := nonpos_iff_eq_zero.mp hzero
    have hnull : NullMeasurableSet ({ξ : Circle | w ξ ≠ 0} ∩ Set.univ)ᶜ ν :=
      NullMeasurableSet.of_null hcomp
    have hsum := measure_add_measure_compl₀ hnull.of_compl
    rw [hzero_eq, hcomp, zero_add] at hsum
    rw [measure_univ] at hsum
    exact one_ne_zero hsum.symm
  have hjensen_pt : ∀ᵐ ξ : Circle ∂ν, Real.log (w ξ) ≤ Real.log C + w ξ / C - 1 := by
    filter_upwards [hw_pos] with ξ hξ
    have hle := Real.log_le_sub_one_of_pos (div_pos hξ hC_pos)
    rw [Real.log_div hξ.ne' hC_pos.ne'] at hle
    linarith
  have hjensen : ∫ ξ : Circle, Real.log (w ξ) ∂ν ≤ Real.log C := by
    have h1 : ∫ ξ : Circle, (Real.log ∘ w) ξ ∂ν ≤
        ∫ ξ : Circle, (Real.log C + w ξ / C - 1) ∂ν :=
      integral_mono_ae hlog_int
        (((integrable_const _).add (hw_int.div_const C)).sub (integrable_const 1)) hjensen_pt
    have h2 : ∫ ξ : Circle, (Real.log C + w ξ / C - 1) ∂ν = Real.log C := by
      have hadd : Integrable (fun ξ : Circle ↦ Real.log C + w ξ / C) ν :=
        (integrable_const _).add (hw_int.div_const C)
      rw [integral_sub hadd (integrable_const (1 : ℝ)),
        integral_add (integrable_const (Real.log C)) (hw_int.div_const C),
        integral_const, integral_const, smul_eq_mul, smul_eq_mul,
        show ν.real Set.univ = 1 by simp [measureReal_def],
        one_mul, one_mul, integral_div, show ∫ ξ : Circle, w ξ ∂ν = C from rfl,
        div_self hC_pos.ne', add_sub_cancel_right]
    exact h1.trans_eq h2
  have hlog_eq : ∫ ξ : Circle, Real.log (w ξ) ∂ν =
      ∫ ξ : Circle, Real.log (w ξ) * p ξ ∂circleLebesgueMeasure := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [p_enn, w]
    rw [ENNReal.toReal_ofReal (hp_nn ξ), smul_eq_mul, mul_comm]
  have hC_eq : C = ∫ ξ : Circle, p ξ * w ξ ∂circleLebesgueMeasure := by
    dsimp [C]
    rw [integral_withDensity_eq_integral_toReal_smul hp_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [p_enn, w]
    rw [ENNReal.toReal_ofReal (hp_nn ξ), smul_eq_mul]
  exact ⟨hC_eq ▸ hC_pos, hlog_eq ▸ hjensen.trans_eq (congrArg Real.log hC_eq)⟩

/-- **Nonnegativity of Szegő relative entropy** (Jensen's inequality for `log`):
for any finite Szegő measure `μ` on `Circle` and any `z : ℂ` with `‖z‖ < 1`,
`0 ≤ szegoEntropy μ z`. -/
theorem szegoEntropy_nonneg {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsSzegoMeasure μ) {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ szegoEntropy μ z := by
  obtain ⟨hP_pos, _⟩ := poissonKernel_circle_pos_and_bound hz
  let p : Circle → ℝ := fun ξ ↦ poissonKernel 0 z (ξ : ℂ)
  have hp_cont := poissonKernel_circle_continuous hz
  obtain ⟨hC_pos, hjensen⟩ := pos_and_integral_log_mul_le_log_integral hμ hp_cont
    (fun ξ ↦ (hP_pos ξ).le) (integral_poissonKernel_circleLebesgueMeasure hz)
  have hlogC_le : Real.log (∫ ξ : Circle, p ξ * (μ.rnDeriv circleLebesgueMeasure ξ).toReal
        ∂circleLebesgueMeasure) ≤
      Real.log (∫ ξ : Circle, p ξ ∂μ) :=
    Real.log_le_log hC_pos (integral_ge_withDensity_of_nonneg μ hp_cont fun ξ ↦ (hP_pos ξ).le)
  rw [szegoEntropy_def]
  linarith

/-- **Harnack–Jensen monotonicity** for Szegő entropy: if `∫ P_z dμ ≤ K * ∫ P_w dμ` with
`0 < K` and `‖z‖ < 1`,
`szegoEntropy μ z ≤ Real.log K + Real.log (∫ P_w dμ) - ∫ (log ∘ rnDeriv) * P_z dm`. -/
theorem szegoEntropy_le_of_mul_poissonKernel_le {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsSzegoMeasure μ) {z w : ℂ} (hz : ‖z‖ < 1) {K : ℝ} (hK : 0 < K)
    (hle : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ ≤
      K * ∫ ξ : Circle, poissonKernel 0 w (ξ : ℂ) ∂μ) :
    szegoEntropy μ z ≤
      Real.log K + Real.log (∫ ξ : Circle, poissonKernel 0 w (ξ : ℂ) ∂μ) -
        ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
          poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure := by
  have hpos_z : 0 < ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ := by
    obtain ⟨_, C₁, _, hC₁, _, hP_bounds⟩ := poissonKernel_circle_pos_and_bound hz
    have hle_c : ∫ ξ : Circle, C₁ ∂μ ≤ ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ :=
      integral_mono (integrable_const C₁)
        (integrable_of_continuous_circle μ (poissonKernel_circle_continuous hz))
        (fun ξ ↦ (hP_bounds ξ).1)
    have hμ_pos : 0 < μ.real Set.univ := by
      have hsupp : (1 : Circle) ∈ μ.support := by rw [hμ.support_eq_univ]; exact mem_univ _
      exact ENNReal.toReal_pos
        ((Measure.mem_support_iff_forall (μ := μ) 1).mp hsupp Set.univ (univ_mem)).ne'
        (measure_ne_top μ _)
    have hC₁_pos : 0 < ∫ ξ : Circle, C₁ ∂μ := by
      rw [integral_const, smul_eq_mul]
      exact mul_pos hμ_pos hC₁
    exact lt_of_lt_of_le hC₁_pos hle_c
  have hpos_w : 0 < ∫ ξ : Circle, poissonKernel 0 w (ξ : ℂ) ∂μ :=
    (mul_pos_iff_of_pos_left hK).mp (lt_of_lt_of_le hpos_z hle)
  have hlog : Real.log (∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ) ≤
      Real.log K + Real.log (∫ ξ : Circle, poissonKernel 0 w (ξ : ℂ) ∂μ) := by
    rw [← Real.log_mul hK.ne' hpos_w.ne']
    exact Real.log_le_log hpos_z hle
  rw [szegoEntropy_def]
  linarith

/-- **Pointwise Harnack–Jensen monotonicity** for Szegő entropy: if `0 ≤ θ ≤ 1`,
`‖z₁‖ < 1`, `‖z₂‖ < 1`, and `θ * P_{z₁}(ξ) ≤ P_{z₂}(ξ)` for all `ξ ∈ Circle`, then
`θ * szegoEntropy μ z₁ ≤ szegoEntropy μ z₂`. -/
theorem mul_szegoEntropy_le_of_mul_poissonKernel_le {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsSzegoMeasure μ) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hle : ∀ ξ : Circle, θ * poissonKernel 0 z₁ (ξ : ℂ) ≤ poissonKernel 0 z₂ (ξ : ℂ)) :
    θ * szegoEntropy μ z₁ ≤ szegoEntropy μ z₂ := by
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
  · rw [zero_mul]
    exact szegoEntropy_nonneg hμ hz₂
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ_lt
  · have hP_eq : ∀ ξ : Circle, poissonKernel 0 z₁ (ξ : ℂ) = poissonKernel 0 z₂ (ξ : ℂ) := by
      let d : Circle → ℝ := fun ξ ↦ poissonKernel 0 z₂ (ξ : ℂ) - poissonKernel 0 z₁ (ξ : ℂ)
      have hd_cont : Continuous d :=
        (poissonKernel_circle_continuous hz₂).sub (poissonKernel_circle_continuous hz₁)
      have hd_nn : ∀ ξ : Circle, 0 ≤ d ξ := fun ξ ↦ sub_nonneg.mpr (by simpa using hle ξ)
      have hd_int : ∫ ξ : Circle, d ξ ∂circleLebesgueMeasure = 0 := by
        rw [integral_sub
            (integrable_of_continuous_circle _ (poissonKernel_circle_continuous hz₂))
            (integrable_of_continuous_circle _ (poissonKernel_circle_continuous hz₁)),
          integral_poissonKernel_circleLebesgueMeasure hz₂,
          integral_poissonKernel_circleLebesgueMeasure hz₁, sub_self]
      intro ξ
      by_contra hne
      have hd_pos : 0 < d ξ :=
        lt_of_le_of_ne (hd_nn ξ) (fun h ↦ hne (sub_eq_zero.mp h.symm).symm)
      let U : Set Circle := {u : Circle | d ξ / 2 < d u}
      have hU_open : IsOpen U := isOpen_lt continuous_const hd_cont
      have hξU : ξ ∈ U := by dsimp [U]; linarith
      have hsupp_m : ξ ∈ circleLebesgueMeasure.support := by
        rw [support_circleLebesgueMeasure]; exact mem_univ ξ
      have hU_meas : 0 < circleLebesgueMeasure.real U :=
        ENNReal.toReal_pos
          ((Measure.mem_support_iff_forall (μ := circleLebesgueMeasure) ξ).mp hsupp_m U
            (hU_open.mem_nhds hξU)).ne' (measure_ne_top _ _)
      have hmono : ∫ u : Circle, U.indicator (fun _ ↦ d ξ / 2) u ∂circleLebesgueMeasure ≤
          ∫ u : Circle, d u ∂circleLebesgueMeasure := by
        refine integral_mono
          ((integrable_const (d ξ / 2)).indicator hU_open.measurableSet)
          (integrable_of_continuous_circle _ hd_cont) fun u ↦ ?_
        by_cases hu : u ∈ U
        · simp only [Set.indicator_of_mem hu]; exact (show d ξ / 2 < d u from hu).le
        · simp only [Set.indicator_of_notMem hu]; exact hd_nn u
      have hind_eq : ∫ u : Circle, U.indicator (fun _ ↦ d ξ / 2) u ∂circleLebesgueMeasure =
          circleLebesgueMeasure.real U * (d ξ / 2) := by
        rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul]
      have hpos_int : 0 < ∫ u : Circle, d u ∂circleLebesgueMeasure :=
        lt_of_lt_of_le (mul_pos hU_meas (half_pos hd_pos)) (hind_eq ▸ hmono)
      linarith
    have h1 : ∫ ξ : Circle, poissonKernel 0 z₁ (ξ : ℂ) ∂μ =
        ∫ ξ : Circle, poissonKernel 0 z₂ (ξ : ℂ) ∂μ :=
      integral_congr_ae (Eventually.of_forall hP_eq)
    have h2 : ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
          poissonKernel 0 z₁ (ξ : ℂ) ∂circleLebesgueMeasure =
        ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
          poissonKernel 0 z₂ (ξ : ℂ) ∂circleLebesgueMeasure :=
      integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [hP_eq ξ])
    rw [one_mul, szegoEntropy_def, szegoEntropy_def, h1, h2]
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  let p₁ : Circle → ℝ := fun ξ ↦ poissonKernel 0 z₁ (ξ : ℂ)
  let p₂ : Circle → ℝ := fun ξ ↦ poissonKernel 0 z₂ (ξ : ℂ)
  let q : Circle → ℝ := fun ξ ↦ (p₂ ξ - θ * p₁ ξ) / (1 - θ)
  have hp₁_cont := poissonKernel_circle_continuous hz₁
  have hp₂_cont := poissonKernel_circle_continuous hz₂
  have hq_cont : Continuous q := (hp₂_cont.sub (continuous_const.mul hp₁_cont)).div_const _
  have hq_nn : ∀ ξ : Circle, 0 ≤ q ξ := fun ξ ↦
    div_nonneg (sub_nonneg.mpr (hle ξ)) h1mθ_pos.le
  have hq_one : ∫ ξ : Circle, q ξ ∂circleLebesgueMeasure = 1 := by
    have hp₁_int := integrable_of_continuous_circle circleLebesgueMeasure hp₁_cont
    have hp₂_int := integrable_of_continuous_circle circleLebesgueMeasure hp₂_cont
    rw [show q = fun ξ ↦ (p₂ ξ - θ * p₁ ξ) / (1 - θ) from rfl, integral_div,
      integral_sub hp₂_int (hp₁_int.const_mul θ), integral_const_mul,
      integral_poissonKernel_circleLebesgueMeasure hz₂,
      integral_poissonKernel_circleLebesgueMeasure hz₁, mul_one, div_self h1mθ_pos.ne']
  obtain ⟨hJq_pos, hjensen_q⟩ := pos_and_integral_log_mul_le_log_integral hμ hq_cont hq_nn hq_one
  let I₁ : ℝ := ∫ ξ : Circle, p₁ ξ ∂μ
  let I₂ : ℝ := ∫ ξ : Circle, p₂ ξ ∂μ
  let Iq : ℝ := ∫ ξ : Circle, q ξ ∂μ
  have hIq_pos : 0 < Iq :=
    lt_of_lt_of_le hJq_pos (integral_ge_withDensity_of_nonneg μ hq_cont hq_nn)
  have hI₁_pos : 0 < I₁ := by
    obtain ⟨hP₁_pos, _⟩ := poissonKernel_circle_pos_and_bound hz₁
    obtain ⟨hJ₁_pos, _⟩ := pos_and_integral_log_mul_le_log_integral hμ hp₁_cont
      (fun ξ ↦ (hP₁_pos ξ).le) (integral_poissonKernel_circleLebesgueMeasure hz₁)
    exact lt_of_lt_of_le hJ₁_pos
      (integral_ge_withDensity_of_nonneg μ hp₁_cont fun ξ ↦ (hP₁_pos ξ).le)
  have hp₁_intμ := integrable_of_continuous_circle μ hp₁_cont
  have hp₂_intμ := integrable_of_continuous_circle μ hp₂_cont
  have hq_intμ := integrable_of_continuous_circle μ hq_cont
  have hp₂_decomp : ∀ ξ : Circle, p₂ ξ = θ * p₁ ξ + (1 - θ) * q ξ := fun ξ ↦ by
    dsimp [q]
    field_simp [h1mθ_pos.ne']
    ring
  have hI₂_eq : I₂ = θ * I₁ + (1 - θ) * Iq := by
    dsimp [I₂, I₁, Iq]
    rw [show (fun ξ ↦ p₂ ξ) = fun ξ ↦ θ * p₁ ξ + (1 - θ) * q ξ from funext hp₂_decomp,
      integral_add (hp₁_intμ.const_mul θ) (hq_intμ.const_mul (1 - θ)),
      integral_const_mul, integral_const_mul]
  have hI₂_pos : 0 < I₂ := by rw [hI₂_eq]; positivity
  have hlog_conc : θ * Real.log I₁ + (1 - θ) * Real.log Iq ≤ Real.log I₂ := by
    have hle1 := Real.log_le_sub_one_of_pos (div_pos hI₁_pos hI₂_pos)
    have hle2 := Real.log_le_sub_one_of_pos (div_pos hIq_pos hI₂_pos)
    rw [Real.log_div hI₁_pos.ne' hI₂_pos.ne'] at hle1
    rw [Real.log_div hIq_pos.ne' hI₂_pos.ne'] at hle2
    have hm1 := mul_le_mul_of_nonneg_left hle1 hθ_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hle2 h1mθ_pos.le
    have hrhs : θ * (I₁ / I₂ - 1) + (1 - θ) * (Iq / I₂ - 1) = 0 := by
      calc
        θ * (I₁ / I₂ - 1) + (1 - θ) * (Iq / I₂ - 1)
            = (θ * I₁ + (1 - θ) * Iq) / I₂ - 1 := by ring
        _ = I₂ / I₂ - 1 := by rw [← hI₂_eq]
        _ = 0 := by rw [div_self hI₂_pos.ne', sub_self]
    linarith
  have hlog_q_le :
      ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * q ξ
          ∂circleLebesgueMeasure ≤
        Real.log Iq :=
    hjensen_q.trans (Real.log_le_log hJq_pos (integral_ge_withDensity_of_nonneg μ hq_cont hq_nn))
  have hL₂_eq :
      ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * p₂ ξ
          ∂circleLebesgueMeasure =
        θ * ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * p₁ ξ
            ∂circleLebesgueMeasure +
          (1 - θ) * ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * q ξ
            ∂circleLebesgueMeasure := by
    let wlog : Circle → ℝ := fun ξ ↦ Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal
    have hL₁_int := hμ.integrable_log_mul_poissonKernel hz₁
    have hLq_int : Integrable (fun ξ : Circle ↦ wlog ξ * q ξ) circleLebesgueMeasure := by
      have h_eq : (fun ξ : Circle ↦ wlog ξ * q ξ) = fun ξ ↦ q ξ * wlog ξ := by ext ξ; ring
      rw [h_eq]
      obtain ⟨Bq, hBq⟩ := isCompact_univ.exists_bound_of_continuousOn hq_cont.continuousOn
      exact hμ.2.bdd_mul hq_cont.aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ hBq ξ (mem_univ ξ))
    have h_eq : (fun ξ : Circle ↦ wlog ξ * p₂ ξ) =
        fun ξ ↦ θ * (wlog ξ * p₁ ξ) + (1 - θ) * (wlog ξ * q ξ) := by
      ext ξ
      rw [hp₂_decomp ξ]
      ring
    change ∫ ξ : Circle, wlog ξ * p₂ ξ ∂circleLebesgueMeasure =
      θ * ∫ ξ : Circle, wlog ξ * p₁ ξ ∂circleLebesgueMeasure +
        (1 - θ) * ∫ ξ : Circle, wlog ξ * q ξ ∂circleLebesgueMeasure
    rw [h_eq, integral_add (hL₁_int.const_mul θ) (hLq_int.const_mul (1 - θ)),
      integral_const_mul, integral_const_mul]
  have hmul_q : (1 - θ) *
      ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * q ξ
        ∂circleLebesgueMeasure ≤ (1 - θ) * Real.log Iq :=
    mul_le_mul_of_nonneg_left hlog_q_le h1mθ_pos.le
  rw [szegoEntropy_def, szegoEntropy_def]
  change θ * (Real.log I₁ -
      ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * p₁ ξ
        ∂circleLebesgueMeasure) ≤
    Real.log I₂ -
      ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * p₂ ξ
        ∂circleLebesgueMeasure
  linarith

/-- Normalized Haar measure `circleLebesgueMeasure` is a Szegő measure. -/
theorem isSzegoMeasure_circleLebesgueMeasure : IsSzegoMeasure circleLebesgueMeasure := by
  have hrn := Measure.rnDeriv_self circleLebesgueMeasure
  refine ⟨hrn.mono fun _ h ↦ by rw [h, ENNReal.toReal_one]; exact zero_lt_one, ?_⟩
  exact (integrable_zero _ _ _).congr (by filter_upwards [hrn] with ξ hξ; simp [hξ])

/-- For normalized Haar measure `circleLebesgueMeasure`, the Szegő relative entropy vanishes
identically on the open unit disk. -/
theorem szegoEntropy_circleLebesgueMeasure_eq_zero {z : ℂ} (hz : ‖z‖ < 1) :
    szegoEntropy circleLebesgueMeasure z = 0 := by
  rw [szegoEntropy_def, integral_poissonKernel_circleLebesgueMeasure hz, Real.log_one, zero_sub]
  have hcongr : (fun ξ : Circle ↦
        Real.log (circleLebesgueMeasure.rnDeriv circleLebesgueMeasure ξ).toReal *
          poissonKernel 0 z (ξ : ℂ)) =ᵐ[circleLebesgueMeasure] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Measure.rnDeriv_self circleLebesgueMeasure] with ξ hξ
    simp [hξ]
  rw [integral_congr_ae hcongr, integral_zero, neg_zero]

private lemma circleDensityMeasure_eq_withDensity_of_continuous {φ : ℂ → ℝ} (hφc : Continuous φ)
    (hφ_nonneg : ∀ ξ : Circle, 0 ≤ φ (ξ : ℂ)) :
    TauCeti.circleDensityMeasure φ =
      circleLebesgueMeasure.withDensity (fun ξ : Circle ↦ ENNReal.ofReal (φ (ξ : ℂ))) := by
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure φ) :=
    TauCeti.isFiniteMeasure_circleDensityMeasure (hφc.continuousOn.circleIntegrable (by positivity))
  have hφ_enn : AEMeasurable (fun ξ : Circle ↦ ENNReal.ofReal (φ (ξ : ℂ))) circleLebesgueMeasure :=
    (hφc.comp continuous_circle_coe).measurable.ennreal_ofReal.aemeasurable
  have : IsFiniteMeasure (circleLebesgueMeasure.withDensity
      (fun ξ : Circle ↦ ENNReal.ofReal (φ (ξ : ℂ)))) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_of_continuous_circle circleLebesgueMeasure
        (hφc.comp continuous_circle_coe)).hasFiniteIntegral
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have h1 : ∫ z : Circle, f z ∂TauCeti.circleDensityMeasure φ =
      Real.circleAverage (fun ζ : ℂ ↦
        φ ζ • if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0) 0 1 := by
    have hI := TauCeti.integral_circleDensityMeasure (E := ℝ)
      (hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable
      (fun z hz ↦ hφ_nonneg ⟨z, hz⟩)
      (fun ζ : ℂ ↦ if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0)
    have hcong : ∫ z : Circle, f z ∂TauCeti.circleDensityMeasure φ =
        ∫ z : Circle, (if h : ‖(z : ℂ)‖ = 1 then
          f ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr h⟩ else 0)
          ∂TauCeti.circleDensityMeasure φ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [Circle.norm_coe z, dite_true]; rfl)
    rw [hcong, hI]
  have h2 : ∫ z : Circle, f z ∂(circleLebesgueMeasure.withDensity
        (fun ξ : Circle ↦ ENNReal.ofReal (φ (ξ : ℂ)))) =
      Real.circleAverage (fun ζ : ℂ ↦
        φ ζ • if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0) 0 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_enn
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun z : Circle ↦ (ENNReal.ofReal (φ (z : ℂ))).toReal • f z) =
        fun z : Circle ↦ φ (z : ℂ) •
          if h : ‖(z : ℂ)‖ = 1 then f ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr h⟩ else 0 := by
      ext z
      simp only [ENNReal.toReal_ofReal (hφ_nonneg z), Circle.norm_coe z, dite_true]; rfl
    rw [integral_congr_ae (Eventually.of_forall fun z ↦ congrFun hcongr z),
      integral_circleLebesgueMeasure_eq_circleAverage
        (fun ζ : ℂ ↦ φ ζ • if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0)]
  rw [h1, h2]

private lemma rnDeriv_circleDensityMeasure_ae {φ : ℂ → ℝ} (hφc : Continuous φ)
    (hφ_nonneg : ∀ ξ : Circle, 0 ≤ φ (ξ : ℂ)) :
    (TauCeti.circleDensityMeasure φ).rnDeriv circleLebesgueMeasure =ᵐ[circleLebesgueMeasure]
      fun ξ : Circle ↦ ENNReal.ofReal (φ (ξ : ℂ)) := by
  rw [circleDensityMeasure_eq_withDensity_of_continuous hφc hφ_nonneg]
  exact Measure.rnDeriv_withDensity circleLebesgueMeasure
    (hφc.comp continuous_circle_coe).measurable.ennreal_ofReal

/-- Any continuous strictly positive density on the unit circle defines a Szegő measure via
`TauCeti.circleDensityMeasure φ`. -/
theorem isSzegoMeasure_of_continuous_pos {φ : ℂ → ℝ} (hφc : Continuous φ)
    (hφ_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < φ z) :
    IsSzegoMeasure (TauCeti.circleDensityMeasure φ) := by
  have hφ_nonneg : ∀ ξ : Circle, 0 ≤ φ (ξ : ℂ) := fun ξ ↦ (hφ_pos _ ξ.property).le
  have hrn := rnDeriv_circleDensityMeasure_ae hφc hφ_nonneg
  refine ⟨hrn.mono fun ξ hξ ↦ ?_, ?_⟩
  · rw [hξ, ENNReal.toReal_ofReal (hφ_nonneg ξ)]
    exact hφ_pos _ ξ.property
  have hlog_cont : Continuous (fun ξ : Circle ↦ Real.log (φ (ξ : ℂ))) :=
    Continuous.log (hφc.comp continuous_circle_coe) fun ξ ↦ (hφ_pos _ ξ.property).ne'
  refine (integrable_of_continuous_circle circleLebesgueMeasure hlog_cont).congr ?_
  filter_upwards [hrn] with ξ hξ
  rw [hξ, ENNReal.toReal_ofReal (hφ_nonneg ξ)]

private lemma circleDensityMeasure_poissonKernel_eq {w : ℂ} (hw : ‖w‖ < 1) :
    TauCeti.circleDensityMeasure (fun ξ : ℂ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) =
      TauCeti.circleDensityMeasure
        (fun ξ : ℂ ↦ (1 - ‖w‖ ^ 2) / (max (1 - ‖w‖) ‖1 - w * ξ‖) ^ 2) := by
  let ψ : ℂ → ℝ := fun ξ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2
  let φ : ℂ → ℝ := fun ξ ↦ (1 - ‖w‖ ^ 2) / (max (1 - ‖w‖) ‖1 - w * ξ‖) ^ 2
  have hden_pos : ∀ ξ : ℂ, 0 < max (1 - ‖w‖) ‖1 - w * ξ‖ := fun ξ ↦
    lt_of_lt_of_le (sub_pos.mpr hw) (le_max_left _ _)
  have hφc : Continuous φ := continuous_const.div
    ((continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)).norm).pow 2)
    fun ξ ↦ pow_ne_zero 2 (hden_pos ξ).ne'
  have hφ_eq : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, φ ξ = ψ ξ := fun ξ hξ ↦ by
    rw [mem_sphere_zero_iff_norm] at hξ
    have hle : 1 - ‖w‖ ≤ ‖1 - w * ξ‖ := by
      simpa [norm_mul, hξ, mul_one] using norm_sub_norm_le (1 : ℂ) (w * ξ)
    simp [φ, ψ, max_eq_right hle]
  have h_eq_fn : (fun θ : ℝ ↦ ψ (circleMap 0 1 θ)) = fun θ ↦ φ (circleMap 0 1 θ) := by
    ext θ; exact (hφ_eq _ (circleMap_mem_sphere 0 zero_le_one θ)).symm
  have hcont_c : Continuous (fun θ : ℝ ↦ ψ (circleMap 0 1 θ)) := by
    rw [h_eq_fn]; exact hφc.comp (continuous_circleMap 0 1)
  have hci1 : CircleIntegrable ψ 0 1 := by
    rw [CircleIntegrable, h_eq_fn]
    exact hφc.continuousOn.circleIntegrable (by positivity)
  have hci2 : CircleIntegrable φ 0 1 := hφc.continuousOn.circleIntegrable (by positivity)
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure ψ) :=
    TauCeti.isFiniteMeasure_circleDensityMeasure hci1
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure φ) :=
    TauCeti.isFiniteMeasure_circleDensityMeasure hci2
  have hnum_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hψ_nn : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ ψ z := fun _ _ ↦
    div_nonneg hnum_nn (sq_nonneg _)
  have hφ_nn : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ φ z := fun _ _ ↦
    div_nonneg hnum_nn (sq_nonneg _)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let G : ℂ → ℝ := fun ζ ↦ if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0
  have h1 := TauCeti.integral_circleDensityMeasure (E := ℝ)
    (hcont_c.aestronglyMeasurable (μ := volume.restrict (Ioc 0 (2 * π)))) hψ_nn G
  have h2 := TauCeti.integral_circleDensityMeasure (E := ℝ)
    ((hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable
      (μ := volume.restrict (Ioc 0 (2 * π)))) hφ_nn G
  have hcong : ∀ m : Measure Circle, (∫ z : Circle, f z ∂m) = ∫ z : Circle, G (z : ℂ) ∂m :=
    fun m ↦ integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [G, Circle.norm_coe z, dite_true]; rfl)
  rw [hcong _, hcong _, h1, h2]
  exact Real.circleAverage_congr_sphere fun ξ hξ ↦ by
    rw [abs_one] at hξ
    change ψ ξ • G ξ = φ ξ • G ξ
    rw [hφ_eq ξ hξ]

/-- For `‖w‖ < 1` and `‖z‖ < 1`, the Szegő relative entropy of the Poisson-kernel measure
`μ_w = TauCeti.circleDensityMeasure (fun ξ ↦ (1 - ‖w‖^2) / ‖1 - w * ξ‖^2)` at `z` is
`Real.log ((1 - ‖w * z‖ ^ 2) / (1 - ‖w‖ ^ 2))`. -/
theorem szegoEntropy_poissonKernelMeasure {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    szegoEntropy
      (TauCeti.circleDensityMeasure (fun ξ : ℂ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2)) z =
      Real.log ((1 - ‖w * z‖ ^ 2) / (1 - ‖w‖ ^ 2)) := by
  let φ : ℂ → ℝ := fun ξ ↦ (1 - ‖w‖ ^ 2) / (max (1 - ‖w‖) ‖1 - w * ξ‖) ^ 2
  have hden_pos : ∀ ξ : ℂ, 0 < max (1 - ‖w‖) ‖1 - w * ξ‖ := fun ξ ↦
    lt_of_lt_of_le (sub_pos.mpr hw) (le_max_left _ _)
  have hφc : Continuous φ := continuous_const.div
    ((continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)).norm).pow 2)
    fun ξ ↦ pow_ne_zero 2 (hden_pos ξ).ne'
  have hφ_eq : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1,
      φ ξ = (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2 := fun ξ hξ ↦ by
    rw [mem_sphere_zero_iff_norm] at hξ
    have hle : 1 - ‖w‖ ≤ ‖1 - w * ξ‖ := by
      simpa [norm_mul, hξ, mul_one] using norm_sub_norm_le (1 : ℂ) (w * ξ)
    simp [φ, max_eq_right hle]
  have hφ_pos : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, 0 < φ ξ := fun ξ hξ ↦ by
    rw [hφ_eq ξ hξ]
    rw [mem_sphere_zero_iff_norm] at hξ
    have hden : 0 < ‖1 - w * ξ‖ := by
      have hle : 1 - ‖w‖ ≤ ‖1 - w * ξ‖ := by
        simpa [norm_mul, hξ, mul_one] using norm_sub_norm_le (1 : ℂ) (w * ξ)
      linarith
    exact div_pos (by nlinarith [norm_nonneg w]) (pow_pos hden 2)
  have hφ_nonneg : ∀ ξ : Circle, 0 ≤ φ (ξ : ℂ) := fun ξ ↦ (hφ_pos _ ξ.property).le
  have hmeas_eq : TauCeti.circleDensityMeasure (fun ξ : ℂ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) =
      TauCeti.circleDensityMeasure φ := circleDensityMeasure_poissonKernel_eq hw
  have hne_one : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, 1 - w * u ≠ 0 := fun u hu heq ↦ by
    rw [mem_closedBall_zero_iff] at hu
    have h1 : ‖w * u‖ = 1 := by
      have : w * u = 1 := (sub_eq_zero.mp heq).symm
      rw [this, norm_one]
    have h2 : ‖w * u‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg w) hu).trans_lt hw
    linarith
  have hslit : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, 1 - w * u ∈ Complex.slitPlane := fun u hu ↦ by
    rw [mem_closedBall_zero_iff] at hu
    rw [Complex.mem_slitPlane_iff]
    left
    have hwu : (w * u).re ≤ ‖w * u‖ := Complex.re_le_norm _
    have hnorm : ‖w * u‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg w) hu).trans_lt hw
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hre_rat : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      ((1 + w * u) / (1 - w * u)).re = (1 - ‖w * u‖ ^ 2) / ‖1 - w * u‖ ^ 2 := fun u _ ↦ by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, zero_add, zero_sub, mul_neg]
    have hsq : (w * u).re ^ 2 + (w * u).im ^ 2 = ‖w * u‖ ^ 2 := by
      have h1 := Complex.normSq_eq_norm_sq (w * u)
      have h2 := Complex.normSq_apply (w * u)
      linarith [show (w * u).re ^ 2 = (w * u).re * (w * u).re from sq _,
        show (w * u).im ^ 2 = (w * u).im * (w * u).im from sq _]
    linarith
  rw [hmeas_eq, szegoEntropy_def]
  have hP_contOn : ContinuousOn (fun ξ : ℂ ↦ poissonKernel 0 z ξ) (Metric.sphere (0 : ℂ) 1) := by
    intro ξ hξ
    have hden : ‖ξ - z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (by
      have hsub := norm_sub_norm_le ξ z; rw [mem_sphere_zero_iff_norm.mp hξ] at hsub; linarith))
    have hfun : (fun u : ℂ ↦ poissonKernel 0 z u) =
        fun u ↦ (‖u‖ ^ 2 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2 := by ext u; simp [poissonKernel_def]
    rw [hfun]
    exact (((continuousAt_id.norm.pow 2).sub continuousAt_const).div
      ((continuousAt_id.sub continuousAt_const).norm.pow 2) hden).continuousWithinAt
  have hre_pois_fn : ∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) 1) →
      Real.circleAverage (fun ξ : ℂ ↦ poissonKernel 0 z ξ * (f ξ).re) 0 1 = (f z).re := by
    intro f hf
    have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
      closure_ball 0 zero_ne_one.symm
    have hdc : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1) :=
      ⟨fun u hu ↦ hf u (hcl ▸ subset_closure hu) |>.mono ball_subset_closedBall,
        hcl ▸ hf.continuousOn⟩
    have hpois := hdc.circleAverage_poissonKernel_smul (by simpa [mem_ball_zero_iff] using hz)
    have hcont_smul : ContinuousOn (fun ξ : ℂ ↦ poissonKernel 0 z ξ • f ξ)
        (Metric.sphere (0 : ℂ) |1|) := by
      rw [abs_one]; exact hP_contOn.smul (hf.continuousOn.mono sphere_subset_closedBall)
    have hint_f : CircleIntegrable (fun ξ : ℂ ↦ poissonKernel 0 z ξ • f ξ) 0 1 :=
      hcont_smul.circleIntegrable'
    have hre_avg : (Real.circleAverage (fun ξ : ℂ ↦ poissonKernel 0 z ξ • f ξ) 0 1).re =
        Real.circleAverage (fun ξ : ℂ ↦ poissonKernel 0 z ξ * (f ξ).re) 0 1 := by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      change (((2 * π)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..2 * π,
          poissonKernel 0 z (circleMap 0 1 θ) • f (circleMap 0 1 θ)).re =
        (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π,
          poissonKernel 0 z (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re
      rw [Complex.real_smul, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hint_f, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Complex.reCLM_apply, Complex.real_smul]
    have hpois' : Real.circleAverage (fun ξ : ℂ ↦ poissonKernel 0 z ξ • f ξ) 0 1 = f z := hpois
    rw [← hre_avg, hpois']
  have hint_P : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂TauCeti.circleDensityMeasure φ =
      (1 - ‖w * z‖ ^ 2) / ‖1 - w * z‖ ^ 2 := by
    rw [TauCeti.integral_circleDensityMeasure (E := ℝ)
      (hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable
      (fun ξ hξ ↦ (hφ_pos _ hξ).le) (fun ξ : ℂ ↦ poissonKernel 0 z ξ)]
    have hcongr_avg : Set.EqOn
        (fun ξ : ℂ ↦ φ ξ • poissonKernel 0 z ξ)
        (fun ξ : ℂ ↦ poissonKernel 0 z ξ * ((1 + w * ξ) / (1 - w * ξ)).re)
        (Metric.sphere (0 : ℂ) |1|) := fun ξ hξ ↦ by
      rw [abs_one] at hξ
      dsimp only
      rw [smul_eq_mul, hφ_eq ξ hξ, hre_rat ξ (sphere_subset_closedBall hξ),
        norm_mul, mem_sphere_zero_iff_norm.mp hξ, mul_one, mul_comm]
    rw [Real.circleAverage_congr_sphere hcongr_avg]
    let g : ℂ → ℂ := fun u ↦ (1 + w * u) / (1 - w * u)
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) := fun u hu ↦
      (((differentiableAt_const 1).add ((differentiableAt_const w).mul differentiableAt_id)).div
        ((differentiableAt_const 1).sub ((differentiableAt_const w).mul differentiableAt_id))
        (hne_one u hu)).differentiableWithinAt
    rw [hre_pois_fn g hg_diff, hre_rat z (ball_subset_closedBall (by simpa using hz))]
  have hint_log : ∫ ξ : Circle,
      Real.log ((TauCeti.circleDensityMeasure φ).rnDeriv circleLebesgueMeasure ξ).toReal *
        poissonKernel 0 z (ξ : ℂ) ∂circleLebesgueMeasure =
      Real.log ((1 - ‖w‖ ^ 2) / ‖1 - w * z‖ ^ 2) := by
    have hrn := rnDeriv_circleDensityMeasure_ae hφc hφ_nonneg
    have hcongr : (fun ξ : Circle ↦
          Real.log ((TauCeti.circleDensityMeasure φ).rnDeriv circleLebesgueMeasure ξ).toReal *
            poissonKernel 0 z (ξ : ℂ)) =ᵐ[circleLebesgueMeasure]
        fun ξ : Circle ↦ Real.log (φ (ξ : ℂ)) * poissonKernel 0 z (ξ : ℂ) := by
      filter_upwards [hrn] with ξ hξ
      have hξ' : (TauCeti.circleDensityMeasure φ).rnDeriv circleLebesgueMeasure ξ =
          ENNReal.ofReal (φ (ξ : ℂ)) := hξ
      rw [hξ', ENNReal.toReal_ofReal (hφ_nonneg ξ)]
    rw [integral_congr_ae hcongr, integral_circleLebesgueMeasure_eq_circleAverage
      (fun ξ : ℂ ↦ Real.log (φ ξ) * poissonKernel 0 z ξ)]
    let L : ℂ → ℂ := fun u ↦ Complex.log (1 - w * u)
    have hL_diff : DifferentiableOn ℂ L (Metric.closedBall (0 : ℂ) 1) := fun u hu ↦ by
      have hd : HasDerivAt L (-w * (1 - w * u)⁻¹) u := by
        have h1 : HasDerivAt (fun x : ℂ ↦ 1 - w * x) (-w) u := by
          have h1' := (hasDerivAt_const u (1 : ℂ)).sub ((hasDerivAt_id u).const_mul w)
          refine h1'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
          ring
        have h2 := (Complex.hasDerivAt_log (hslit u hu)).comp u h1
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        ring
      exact hd.differentiableAt.differentiableWithinAt
    have hL_avg_val :
        Real.circleAverage (fun ξ : ℂ ↦ poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖) 0 1 =
        Real.log ‖1 - w * z‖ := by
      have h1 : (fun ξ : ℂ ↦ poissonKernel 0 z ξ * (L ξ).re) =
          fun ξ ↦ poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖ := by
        ext ξ; simp [L, Complex.log_re]
      rw [← h1, hre_pois_fn L hL_diff]
      exact Complex.log_re (1 - w * z)
    have hnum_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hcongr_log : Set.EqOn
        (fun ξ : ℂ ↦ Real.log (φ ξ) * poissonKernel 0 z ξ)
        (fun ξ : ℂ ↦ Real.log (1 - ‖w‖ ^ 2) * poissonKernel 0 z ξ -
          2 * (poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖))
        (Metric.sphere (0 : ℂ) |1|) := fun ξ hξ ↦ by
      rw [abs_one] at hξ
      have hden_pos' : 0 < ‖1 - w * ξ‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (hne_one ξ (sphere_subset_closedBall hξ))) 2
      dsimp only
      rw [hφ_eq ξ hξ, Real.log_div hnum_pos.ne' hden_pos'.ne', Real.log_pow]
      push_cast; ring
    rw [Real.circleAverage_congr_sphere hcongr_log]
    have h1_int : CircleIntegrable
        (fun ξ : ℂ ↦ Real.log (1 - ‖w‖ ^ 2) * poissonKernel 0 z ξ) 0 1 := by
      have hP' : ContinuousOn (fun ξ : ℂ ↦ poissonKernel 0 z ξ) (Metric.sphere (0 : ℂ) |1|) := by
        rw [abs_one]; exact hP_contOn
      exact (continuousOn_const.mul hP').circleIntegrable'
    have h2_int : CircleIntegrable
        (fun ξ : ℂ ↦ 2 * (poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖)) 0 1 := by
      have hcont_l : ContinuousOn (fun ξ : ℂ ↦ Real.log ‖1 - w * ξ‖)
          (Metric.sphere (0 : ℂ) |1|) := by
        rw [abs_one]
        intro ξ hξ
        have hcont_n : Continuous (fun u : ℂ ↦ ‖1 - w * u‖) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).norm
        have hnz : ‖1 - w * ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_one ξ (sphere_subset_closedBall hξ))
        exact ((Real.continuousAt_log hnz).comp (f := fun u : ℂ ↦ ‖1 - w * u‖)
          hcont_n.continuousAt).continuousWithinAt
      have hP' : ContinuousOn (fun ξ : ℂ ↦ poissonKernel 0 z ξ) (Metric.sphere (0 : ℂ) |1|) := by
        rw [abs_one]; exact hP_contOn
      exact (continuousOn_const.mul (hP'.mul hcont_l)).circleIntegrable'
    have hsub_eq : (fun ξ : ℂ ↦ Real.log (1 - ‖w‖ ^ 2) * poissonKernel 0 z ξ -
          2 * (poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖)) =
        (fun ξ : ℂ ↦ Real.log (1 - ‖w‖ ^ 2) * poissonKernel 0 z ξ) -
          (fun ξ : ℂ ↦ 2 * (poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖)) := rfl
    have hsmul1 :
        Real.circleAverage (fun ξ : ℂ ↦ Real.log (1 - ‖w‖ ^ 2) * poissonKernel 0 z ξ) 0 1 =
        Real.log (1 - ‖w‖ ^ 2) * Real.circleAverage (fun ξ : ℂ ↦ poissonKernel 0 z ξ) 0 1 :=
      Real.circleAverage_fun_smul (a := Real.log (1 - ‖w‖ ^ 2)) (f := fun ξ ↦ poissonKernel 0 z ξ)
    have hsmul2 :
        Real.circleAverage (fun ξ : ℂ ↦ 2 * (poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖)) 0 1 =
        2 * Real.circleAverage (fun ξ : ℂ ↦ poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖) 0 1 :=
      Real.circleAverage_fun_smul (a := (2 : ℝ))
        (f := fun ξ ↦ poissonKernel 0 z ξ * Real.log ‖1 - w * ξ‖)
    rw [hsub_eq, Real.circleAverage_sub h1_int h2_int, hsmul1, hsmul2,
      ← integral_circleLebesgueMeasure_eq_circleAverage,
      integral_poissonKernel_circleLebesgueMeasure hz, mul_one, hL_avg_val]
    have hnz : 0 < ‖1 - w * z‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (hne_one z (ball_subset_closedBall (by simpa using hz)))) 2
    rw [Real.log_div hnum_pos.ne' hnz.ne', Real.log_pow]
    push_cast; ring
  rw [hint_P, hint_log]
  have h1 : 0 < 1 - ‖w * z‖ ^ 2 := by
    have hnorm : ‖w * z‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg w) hz.le).trans_lt hw
    nlinarith [norm_nonneg (w * z)]
  have h2 : 0 < ‖1 - w * z‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (hne_one z (ball_subset_closedBall (by simpa using hz)))) 2
  have h3 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [Real.log_div h1.ne' h2.ne', Real.log_div h3.ne' h2.ne', Real.log_div h1.ne' h3.ne']
  ring

/-- **Almost everywhere nontangential convergence of Szegő relative entropy to zero**:
for every finite Szegő measure `μ` on `Circle` and `circleLebesgueMeasure`-almost every
`ζ : Circle`, `z ↦ (szegoEntropy μ z : ℂ)` has nontangential limit `0` at `(ζ : ℂ)`. -/
theorem tendsto_szegoEntropy_nontangential_ae {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsSzegoMeasure μ) :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure,
      Complex.HasNontangentialLimit (fun z : ℂ ↦ (szegoEntropy μ z : ℂ)) (ζ : ℂ) 0 := by
  let g : Circle → ℝ := fun ξ ↦ Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal
  let g_pos : Circle → ℝ := fun ξ ↦ max (g ξ) 0
  let g_neg : Circle → ℝ := fun ξ ↦ max (-g ξ) 0
  let ν_pos : Measure Circle := circleLebesgueMeasure.withDensity
    (fun ξ : Circle ↦ ENNReal.ofReal (g_pos ξ))
  let ν_neg : Measure Circle := circleLebesgueMeasure.withDensity
    (fun ξ : Circle ↦ ENNReal.ofReal (g_neg ξ))
  have hg_meas : Measurable g :=
    (Real.measurable_log.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hg_pos_meas : Measurable (fun ξ : Circle ↦ ENNReal.ofReal (g_pos ξ)) :=
    ((measurable_id.max (measurable_const (a := (0 : ℝ)))).comp hg_meas).ennreal_ofReal
  have hg_neg_meas : Measurable (fun ξ : Circle ↦ ENNReal.ofReal (g_neg ξ)) :=
    ((measurable_id.max (measurable_const (a := (0 : ℝ)))).comp hg_meas.neg).ennreal_ofReal
  have hg_pos_int : Integrable g_pos circleLebesgueMeasure := hμ.2.pos_part
  have hg_neg_int : Integrable g_neg circleLebesgueMeasure := hμ.2.neg_part
  have hν_pos_fin : IsFiniteMeasure ν_pos :=
    isFiniteMeasure_withDensity_ofReal hg_pos_int.hasFiniteIntegral
  have hν_neg_fin : IsFiniteMeasure ν_neg :=
    isFiniteMeasure_withDensity_ofReal hg_neg_int.hasFiniteIntegral
  have h_fatou_μ := tendsto_integral_poissonKernel_nontangential_ae μ
  have h_fatou_pos := tendsto_integral_poissonKernel_nontangential_ae ν_pos
  have h_fatou_neg := tendsto_integral_poissonKernel_nontangential_ae ν_neg
  have hrn_pos : ν_pos.rnDeriv circleLebesgueMeasure =ᵐ[circleLebesgueMeasure]
      fun ξ : Circle ↦ ENNReal.ofReal (g_pos ξ) :=
    Measure.rnDeriv_withDensity circleLebesgueMeasure hg_pos_meas
  have hrn_neg : ν_neg.rnDeriv circleLebesgueMeasure =ᵐ[circleLebesgueMeasure]
      fun ξ : Circle ↦ ENNReal.ofReal (g_neg ξ) :=
    Measure.rnDeriv_withDensity circleLebesgueMeasure hg_neg_meas
  filter_upwards [hμ.1, h_fatou_μ, h_fatou_pos, h_fatou_neg, hrn_pos, hrn_neg] with
      ζ hw_pos hlim_μ hlim_pos hlim_neg hrn_p hrn_n
  rw [Complex.hasNontangentialLimit_iff] at hlim_μ hlim_pos hlim_neg ⊢
  intro M hM
  have hlim_μ_real : Tendsto
      (fun z : ℂ ↦ ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ)
      (𝓝[Complex.stolzRegion (ζ : ℂ) M] (ζ : ℂ))
      (𝓝 (μ.rnDeriv circleLebesgueMeasure ζ).toReal) := by
    have hre := (Complex.continuous_re.tendsto
      ((μ.rnDeriv circleLebesgueMeasure ζ).toReal : ℂ)).comp (hlim_μ M hM)
    simpa only [Function.comp_def, Complex.ofReal_re] using hre
  have hlim_log_μ : Tendsto
      (fun z : ℂ ↦ Real.log (∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ))
      (𝓝[Complex.stolzRegion (ζ : ℂ) M] (ζ : ℂ)) (𝓝 (g ζ)) :=
    (Real.continuousAt_log hw_pos.ne').tendsto.comp hlim_μ_real
  have hlim_pos_real : Tendsto
      (fun z : ℂ ↦ ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_pos)
      (𝓝[Complex.stolzRegion (ζ : ℂ) M] (ζ : ℂ)) (𝓝 (g_pos ζ)) := by
    have hp_val : (ν_pos.rnDeriv circleLebesgueMeasure ζ).toReal = g_pos ζ := by
      have h' : ν_pos.rnDeriv circleLebesgueMeasure ζ = ENNReal.ofReal (g_pos ζ) := hrn_p
      rw [h', ENNReal.toReal_ofReal (le_max_right _ _)]
    have hre := (Complex.continuous_re.tendsto
      ((ν_pos.rnDeriv circleLebesgueMeasure ζ).toReal : ℂ)).comp (hlim_pos M hM)
    simpa only [Function.comp_def, Complex.ofReal_re, hp_val] using hre
  have hlim_neg_real : Tendsto
      (fun z : ℂ ↦ ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_neg)
      (𝓝[Complex.stolzRegion (ζ : ℂ) M] (ζ : ℂ)) (𝓝 (g_neg ζ)) := by
    have hn_val : (ν_neg.rnDeriv circleLebesgueMeasure ζ).toReal = g_neg ζ := by
      have h' : ν_neg.rnDeriv circleLebesgueMeasure ζ = ENNReal.ofReal (g_neg ζ) := hrn_n
      rw [h', ENNReal.toReal_ofReal (le_max_right _ _)]
    have hre := (Complex.continuous_re.tendsto
      ((ν_neg.rnDeriv circleLebesgueMeasure ζ).toReal : ℂ)).comp (hlim_neg M hM)
    simpa only [Function.comp_def, Complex.ofReal_re, hn_val] using hre
  have hlim_sub : Tendsto (fun z : ℂ ↦
        (∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_pos) -
          ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_neg)
      (𝓝[Complex.stolzRegion (ζ : ℂ) M] (ζ : ℂ)) (𝓝 (g ζ)) := by
    have hg_eq : g_pos ζ - g_neg ζ = g ζ := max_zero_sub_max_neg_zero_eq_self (g ζ)
    rw [← hg_eq]
    exact hlim_pos_real.sub hlim_neg_real
  have hev : ∀ᶠ z : ℂ in 𝓝[Complex.stolzRegion (ζ : ℂ) M] (ζ : ℂ),
      szegoEntropy μ z =
        Real.log (∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂μ) -
          ((∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_pos) -
            ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_neg) := by
    filter_upwards [self_mem_nhdsWithin] with z hz_mem
    have hz : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.mem_stolzRegion_iff.mp hz_mem).1
    obtain ⟨hP_pos, _, C₂, _, _, hP_bounds⟩ := poissonKernel_circle_pos_and_bound hz
    have hP_cont := poissonKernel_circle_continuous hz
    have hP_bdd : ∀ ξ : Circle, ‖poissonKernel 0 z (ξ : ℂ)‖ ≤ C₂ := fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hP_pos ξ)]; exact (hP_bounds ξ).2
    have hp_eq : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_pos =
        ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) * g_pos ξ ∂circleLebesgueMeasure := by
      rw [integral_withDensity_eq_integral_toReal_smul hg_pos_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      change (ENNReal.ofReal (g_pos ξ)).toReal * poissonKernel 0 z (ξ : ℂ) =
        poissonKernel 0 z (ξ : ℂ) * g_pos ξ
      rw [ENNReal.toReal_ofReal (le_max_right (g ξ) 0), mul_comm]
    have hn_eq : ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) ∂ν_neg =
        ∫ ξ : Circle, poissonKernel 0 z (ξ : ℂ) * g_neg ξ ∂circleLebesgueMeasure := by
      rw [integral_withDensity_eq_integral_toReal_smul hg_neg_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      change (ENNReal.ofReal (g_neg ξ)).toReal * poissonKernel 0 z (ξ : ℂ) =
        poissonKernel 0 z (ξ : ℂ) * g_neg ξ
      rw [ENNReal.toReal_ofReal (le_max_right (-g ξ) 0), mul_comm]
    have hint_p := hg_pos_int.bdd_mul hP_cont.aestronglyMeasurable (Eventually.of_forall hP_bdd)
    have hint_n := hg_neg_int.bdd_mul hP_cont.aestronglyMeasurable (Eventually.of_forall hP_bdd)
    rw [szegoEntropy_def, hp_eq, hn_eq, ← integral_sub hint_p hint_n]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    change Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * poissonKernel 0 z (ξ : ℂ) =
      poissonKernel 0 z (ξ : ℂ) * g_pos ξ - poissonKernel 0 z (ξ : ℂ) * g_neg ξ
    dsimp [g_pos, g_neg, g]
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self, mul_comm]
  have hdiff := hlim_log_μ.sub hlim_sub
  rw [sub_self] at hdiff
  have hdiff_c := ((Complex.continuous_ofReal.tendsto 0).comp
    (hdiff.congr' (hev.mono fun _ h ↦ h.symm)))
  simpa only [Function.comp_def, Complex.ofReal_zero] using hdiff_c

/-- **Almost everywhere radial convergence of Szegő relative entropy to zero**:
for every finite Szegő measure `μ` on `Circle` and `circleLebesgueMeasure`-almost every
`ζ : Circle`, `szegoEntropy μ (r * ζ) → 0` as `r → 1⁻`. -/
theorem tendsto_szegoEntropy_radial_ae {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsSzegoMeasure μ) :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure,
      Tendsto (fun r : ℝ ↦ szegoEntropy μ ((r : ℂ) * (ζ : ℂ))) (𝓝[<] 1) (𝓝 0) := by
  filter_upwards [tendsto_szegoEntropy_nontangential_ae hμ] with ζ hnt
  have hrad := (Complex.continuous_re.tendsto 0).comp (hnt.tendsto_radial (Circle.norm_coe ζ))
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using hrad

end MeasureTheory

