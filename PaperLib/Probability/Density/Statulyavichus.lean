module

public import PaperLib.Probability.Density.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Statulyavichus' Density–Variance Inequality

This module establishes Statulyavichus' density–variance inequality for real-valued random
variables admitting a probability density function with respect to Lebesgue measure, together with
uniform attainment and Gaussian/Dirac sharpness witnesses.

## Main declarations

* `ProbabilityTheory.one_div_twelve_le_densityEssSup_sq_mul_evariance`: extended-nonnegative
  Statulyavichus inequality `1 / 12 ≤ densityEssSup (P.map X) ^ 2 * evariance X P` for every
  probability space real random variable `X` with `[HasPDF X P]`.
* `ProbabilityTheory.one_div_twelve_le_densityMax_sq_mul_variance`: real-valued Statulyavichus
  inequality `1 / 12 ≤ densityMax (P.map X) ^ 2 * Var[X; P]` under `MemLp X 2 P` and
  `densityEssSup (P.map X) ≠ ⊤`.
* `ProbabilityTheory.one_div_twelve_le_densityMax_sq_mul_variance_id`: specialization to the
  identity random variable on a Borel probability measure `μ` on `ℝ` with `[HasPDF id μ]`.
* `ProbabilityTheory.densityMax_sq_mul_variance_uniformMeasure`,
  `ProbabilityTheory.densityEssSup_sq_mul_evariance_uniformMeasure`: exact equality `1 / 12` for
  every nondegenerate uniform interval law `TauCeti.Probability.uniformMeasure a b` (`a < b`).
* `ProbabilityTheory.densityMax_gaussianReal_zero_one`,
  `ProbabilityTheory.one_div_twelve_lt_densityMax_sq_mul_variance_gaussianReal`: standard Gaussian
  evaluation `densityMax (gaussianReal 0 1) = (Real.sqrt (2 * Real.pi))⁻¹` and strict inequality
  `1 / 12 < densityMax (gaussianReal 0 1) ^ 2 * Var[id; gaussianReal 0 1]`.
* `ProbabilityTheory.densityEssSup_sq_mul_evariance_dirac_zero`: Dirac point mass counterexample
  showing necessity of the density hypothesis (`0 < 1 / 12`).

## References

* Sergey G. Bobkov, Alexey A. Naumov, Vladimir V. Ulyanov, *Two-sided inequalities for the
  density function's maximum of weighted sum of chi-square variables*, arXiv:2012.10747 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Statulyavichus' inequality -/

private lemma one_div_twelve_le_densityEssSup_sq_mul_evariance_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} [HasPDF X P] (hX : Measurable X) :
    (1 / 12 : ℝ≥0∞) ≤ densityEssSup (P.map X) ^ 2 * evariance X P := by
  have hM_pos : 0 < densityEssSup (P.map X) := densityEssSup_pos_of_hasPDF
  have heVar_ne : evariance X P ≠ 0 := evariance_ne_zero_of_hasPDF
  by_cases hM_top : densityEssSup (P.map X) = ⊤
  · rw [hM_top, ENNReal.top_pow two_ne_zero, ENNReal.top_mul heVar_ne]
    exact le_top
  by_cases heVar_top : evariance X P = ⊤
  · have hM_sq_ne : densityEssSup (P.map X) ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos.ne'
    rw [heVar_top, ENNReal.mul_top hM_sq_ne]
    exact le_top
  set M : ℝ := densityMax (P.map X)
  set μ₀ : ℝ := P[X]
  have hM_eq : ENNReal.ofReal M = densityEssSup (P.map X) := ofReal_densityMax hM_top
  have hM_nn : 0 ≤ M := densityMax_nonneg (P.map X)
  have hM_pos' : 0 < M := ENNReal.ofReal_pos.mp (hM_eq.symm ▸ hM_pos)
  have htail : ∀ {t : ℝ}, 0 ≤ t →
      ENNReal.ofReal (1 - 2 * M * t) ≤ P {ω | t ≤ |X ω - μ₀|} := by
    intro t ht
    have hset : {ω | |X ω - μ₀| < t} = X ⁻¹' Set.Ioo (μ₀ - t) (μ₀ + t) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
      constructor <;> intro h <;> constructor <;> linarith
    have hmeas_lt : MeasurableSet {ω | |X ω - μ₀| < t} := by
      rw [hset]
      exact measurableSet_Ioo.preimage hX
    have hcompl : {ω | |X ω - μ₀| < t}ᶜ = {ω | t ≤ |X ω - μ₀|} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hlt_bound : P {ω | |X ω - μ₀| < t} ≤ ENNReal.ofReal (2 * M * t) := by
      calc
        P {ω | |X ω - μ₀| < t} = P (X ⁻¹' Set.Ioo (μ₀ - t) (μ₀ + t)) := by rw [hset]
        _ = (P.map X) (Set.Ioo (μ₀ - t) (μ₀ + t)) :=
          (Measure.map_apply hX measurableSet_Ioo).symm
        _ ≤ densityEssSup (P.map X) * volume (Set.Ioo (μ₀ - t) (μ₀ + t)) := by
          have hac : P.map X ≪ volume := HasPDF.absolutelyContinuous
          exact measure_le_densityEssSup_mul hac _
        _ = ENNReal.ofReal M * ENNReal.ofReal (2 * t) := by
          rw [← hM_eq, Real.volume_Ioo]
          ring_nf
        _ = ENNReal.ofReal (2 * M * t) := by
          rw [← ENNReal.ofReal_mul hM_nn]
          ring_nf
    have hsum : P {ω | |X ω - μ₀| < t} + P {ω | t ≤ |X ω - μ₀|} = 1 := by
      rw [← hcompl, measure_add_measure_compl hmeas_lt, measure_univ]
    have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * M * t) + P {ω | t ≤ |X ω - μ₀|} := by
      calc
        (1 : ℝ≥0∞) = P {ω | |X ω - μ₀| < t} + P {ω | t ≤ |X ω - μ₀|} := hsum.symm
        _ ≤ ENNReal.ofReal (2 * M * t) + P {ω | t ≤ |X ω - μ₀|} :=
          add_le_add hlt_bound le_rfl
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    exact tsub_le_iff_left.mpr hle1
  have hf_nn : 0 ≤ᵐ[P] fun ω ↦ |X ω - μ₀| := Filter.Eventually.of_forall fun ω ↦ abs_nonneg _
  have hf_mble : AEMeasurable (fun ω ↦ |X ω - μ₀|) P :=
    (continuous_abs.measurable.comp (hX.sub_const μ₀)).aemeasurable
  have hlayer : evariance X P =
      ENNReal.ofReal 2 * ∫⁻ t in Set.Ioi 0, P {ω | t ≤ |X ω - μ₀|} * ENNReal.ofReal t := by
    rw [evariance_eq_lintegral_ofReal X P]
    have hl := lintegral_rpow_eq_lintegral_meas_le_mul P hf_nn hf_mble two_pos
    have hlhs : (∫⁻ ω, ENNReal.ofReal ((X ω - μ₀) ^ 2) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (|X ω - μ₀| ^ (2 : ℝ)) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.rpow_two, sq_abs]
    rw [hlhs, hl]
    congr 2
    ext t
    norm_num
  set b : ℝ := 1 / (2 * M)
  have hb_pos : 0 < b := by positivity
  have hsub : Set.Ioc 0 b ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have hmono_int :
      (∫⁻ t in Set.Ioc 0 b, ENNReal.ofReal (t - 2 * M * t ^ 2)) ≤
        ∫⁻ t in Set.Ioi 0, P {ω | t ≤ |X ω - μ₀|} * ENNReal.ofReal t := by
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    have htb : 2 * M * t ≤ 1 := by
      calc
        2 * M * t ≤ 2 * M * b := by gcongr; exact ht.2
        _ = 1 := by dsimp [b]; field_simp
    have hsub_nn : 0 ≤ 1 - 2 * M * t := sub_nonneg.mpr htb
    calc
      ENNReal.ofReal (t - 2 * M * t ^ 2)
          = ENNReal.ofReal ((1 - 2 * M * t) * t) := by ring_nf
      _ = ENNReal.ofReal (1 - 2 * M * t) * ENNReal.ofReal t := ENNReal.ofReal_mul hsub_nn
      _ ≤ P {ω | t ≤ |X ω - μ₀|} * ENNReal.ofReal t :=
        mul_le_mul_left (htail ht0) _
  have hint_eq : ∫⁻ t in Set.Ioc 0 b, ENNReal.ofReal (t - 2 * M * t ^ 2) =
      ENNReal.ofReal (1 / (24 * M ^ 2)) := by
    have hint_on : Integrable (fun t : ℝ ↦ t - 2 * M * t ^ 2) (volume.restrict (Set.Ioc 0 b)) := by
      have hc : Continuous (fun t : ℝ ↦ t - 2 * M * t ^ 2) := by fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 b)] fun t : ℝ ↦ t - 2 * M * t ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      have htb : 2 * M * t ≤ 1 := by
        calc
          2 * M * t ≤ 2 * M * b := by gcongr; exact ht.2
          _ = 1 := by dsimp [b]; field_simp
      have hfact : t - 2 * M * t ^ 2 = t * (1 - 2 * M * t) := by ring
      rw [hfact]
      exact mul_nonneg ht0 (sub_nonneg.mpr htb)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le hb_pos.le]
    have hval : ∫ t in (0 : ℝ)..b, (t - 2 * M * t ^ 2) = 1 / (24 * M ^ 2) := by
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 b :=
        continuous_id.intervalIntegrable 0 b
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * M * t ^ 2) volume 0 b :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 b
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      dsimp [b]
      field_simp
      ring
    rw [hval]
  have heVar_lb : ENNReal.ofReal (1 / (12 * M ^ 2)) ≤ evariance X P := by
    calc
      ENNReal.ofReal (1 / (12 * M ^ 2))
          = ENNReal.ofReal (2 * (1 / (24 * M ^ 2))) := by ring_nf
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (1 / (24 * M ^ 2)) := ENNReal.ofReal_mul (by norm_num)
      _ = ENNReal.ofReal 2 * ∫⁻ t in Set.Ioc 0 b, ENNReal.ofReal (t - 2 * M * t ^ 2) := by
        rw [hint_eq]
      _ ≤ ENNReal.ofReal 2 * ∫⁻ t in Set.Ioi 0, P {ω | t ≤ |X ω - μ₀|} * ENNReal.ofReal t :=
        mul_le_mul_right hmono_int _
      _ = evariance X P := hlayer.symm
  have h12_eq : (1 / 12 : ℝ≥0∞) = ENNReal.ofReal (1 / 12 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  calc
    (1 / 12 : ℝ≥0∞) = ENNReal.ofReal (1 / 12 : ℝ) := h12_eq
    _ = ENNReal.ofReal (M ^ 2 * (1 / (12 * M ^ 2))) := by
      congr 1
      field_simp
    _ = ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (1 / (12 * M ^ 2)) :=
      ENNReal.ofReal_mul (sq_nonneg M)
    _ = densityEssSup (P.map X) ^ 2 * ENNReal.ofReal (1 / (12 * M ^ 2)) := by
      rw [← hM_eq, ENNReal.ofReal_pow hM_nn 2]
    _ ≤ densityEssSup (P.map X) ^ 2 * evariance X P := mul_le_mul_right heVar_lb _

/-- **Statulyavichus' density–variance inequality** in extended-nonnegative form: any real random
variable `X` on a probability space admitting a Lebesgue density (`[HasPDF X P]`) satisfies
`1 / 12 ≤ densityEssSup (P.map X) ^ 2 * evariance X P` in `ℝ≥0∞`. -/
theorem one_div_twelve_le_densityEssSup_sq_mul_evariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} [HasPDF X P] :
    (1 / 12 : ℝ≥0∞) ≤ densityEssSup (P.map X) ^ 2 * evariance X P := by
  have hXm : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hXY : X =ᵐ[P] hXm.mk X := hXm.ae_eq_mk
  have hpdf : HasPDF (hXm.mk X) P := HasPDF.congr hXY
  rw [Measure.map_congr hXY, evariance_congr hXY]
  exact @one_div_twelve_le_densityEssSup_sq_mul_evariance_of_measurable
    _ _ _ _ (hXm.mk X) hpdf hXm.measurable_mk

/-- **Statulyavichus' density–variance inequality** in real-valued form: if `X` admits a Lebesgue
density (`[HasPDF X P]`), is square-integrable (`MemLp X 2 P`), and has finite essential density
supremum (`densityEssSup (P.map X) ≠ ⊤`), then `1 / 12 ≤ densityMax (P.map X) ^ 2 * Var[X; P]`. -/
theorem one_div_twelve_le_densityMax_sq_mul_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} [HasPDF X P] (hX2 : MemLp X 2 P) (hM : densityEssSup (P.map X) ≠ ⊤) :
    1 / 12 ≤ densityMax (P.map X) ^ 2 * Var[X; P] := by
  have h1 := one_div_twelve_le_densityEssSup_sq_mul_evariance (X := X) (P := P)
  have h12 : (1 / 12 : ℝ≥0∞) = ENNReal.ofReal (1 / 12 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hprod : densityEssSup (P.map X) ^ 2 * evariance X P =
      ENNReal.ofReal (densityMax (P.map X) ^ 2 * Var[X; P]) := by
    rw [← ofReal_densityMax hM, ← ofReal_variance hX2,
      ← ENNReal.ofReal_pow (densityMax_nonneg _) 2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [h12, hprod, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))]
    at h1
  exact h1

/-- Specialization of `ProbabilityTheory.one_div_twelve_le_densityMax_sq_mul_variance` to the
identity random variable on a Borel probability measure `μ` on `ℝ` satisfying
`[HasPDF (id : ℝ → ℝ) μ]`, `MemLp id 2 μ`, and `densityEssSup μ ≠ ⊤`. -/
theorem one_div_twelve_le_densityMax_sq_mul_variance_id
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [HasPDF (id : ℝ → ℝ) μ]
    (h2 : MemLp id 2 μ) (hM : densityEssSup μ ≠ ⊤) :
    1 / 12 ≤ densityMax μ ^ 2 * Var[id; μ] := by
  simpa only [Measure.map_id] using
    one_div_twelve_le_densityMax_sq_mul_variance (X := (id : ℝ → ℝ)) (P := μ) h2
      (by simpa only [Measure.map_id] using hM)

/-! ### Uniform attainment and sharpness witnesses -/

/-- Every nondegenerate uniform interval law `TauCeti.Probability.uniformMeasure a b` (`a < b`)
attains equality in the real-valued Statulyavichus inequality. -/
theorem densityMax_sq_mul_variance_uniformMeasure {a b : ℝ} (hab : a < b) :
    densityMax (TauCeti.Probability.uniformMeasure a b) ^ 2 *
        Var[id; TauCeti.Probability.uniformMeasure a b] = 1 / 12 := by
  rw [densityMax_uniformMeasure hab, TauCeti.Probability.variance_id_uniformMeasure hab.le]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp

/-- Every nondegenerate uniform interval law `TauCeti.Probability.uniformMeasure a b` (`a < b`)
attains equality in the extended-nonnegative Statulyavichus inequality. -/
theorem densityEssSup_sq_mul_evariance_uniformMeasure {a b : ℝ} (hab : a < b) :
    densityEssSup (TauCeti.Probability.uniformMeasure a b) ^ 2 *
        evariance id (TauCeti.Probability.uniformMeasure a b) = 1 / 12 := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hmem : MemLp id 2 (TauCeti.Probability.uniformMeasure a b) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact TauCeti.Probability.integrable_uniformMeasure
      ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [densityEssSup_uniformMeasure hab, ← ofReal_variance hmem,
    TauCeti.Probability.variance_id_uniformMeasure hab.le]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hba_pos.le) 2,
    ← ENNReal.ofReal_mul (sq_nonneg _),
    show ((b - a)⁻¹) ^ 2 * ((b - a) ^ 2 / 12) = (1 / 12 : ℝ) by field_simp,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The real essential density supremum of the standard Gaussian distribution `gaussianReal 0 1`
equals `(Real.sqrt (2 * Real.pi))⁻¹`. -/
theorem densityMax_gaussianReal_zero_one :
    densityMax (gaussianReal 0 1) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hle : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    have hcoeff : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    simpa using mul_le_mul_of_nonneg_left hexp hcoeff
  have hbdd : BddAbove (Set.range (gaussianPDFReal 0 1)) := by
    refine ⟨(Real.sqrt (2 * Real.pi))⁻¹, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hle x
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hsup : sSup (Set.range (gaussianPDFReal 0 1)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨x, rfl⟩
      exact hle x
    · refine le_csSup hbdd ⟨0, ?_⟩
      simp [gaussianPDFReal_def]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    densityMax_withDensity_of_continuous hcont (gaussianPDFReal_nonneg 0 1) hbdd, hsup]

/-- The standard Gaussian distribution `gaussianReal 0 1` strictly exceeds the constant `1 / 12`
in Statulyavichus' inequality (`1 / (2 * π) > 1 / 12`). -/
theorem one_div_twelve_lt_densityMax_sq_mul_variance_gaussianReal :
    1 / 12 < densityMax (gaussianReal 0 1) ^ 2 * Var[id; gaussianReal 0 1] := by
  rw [densityMax_gaussianReal_zero_one, variance_id_gaussianReal]
  simp only [NNReal.coe_one, mul_one, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  rw [one_div, inv_lt_inv₀ (by norm_num) (by positivity)]
  linarith [Real.pi_lt_d2]

/-- The Dirac point mass at `0` violates the density hypothesis and attains `0 < 1 / 12` in the
extended-nonnegative density–variance product. -/
theorem densityEssSup_sq_mul_evariance_dirac_zero :
    densityEssSup (Measure.dirac (0 : ℝ)) ^ 2 * evariance id (Measure.dirac (0 : ℝ)) = 0 := by
  rw [densityEssSup_dirac_zero, zero_pow two_ne_zero, zero_mul]

end ProbabilityTheory
