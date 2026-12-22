module

public import PaperLib.Statistics.Dependence.Concordance.Spearman
public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Characterizations, Population Grade Correlation, and Hoeffding's Grade Identity

This module establishes the sharp boundary and independence characterizations for copula
Spearman's rho and Schweizer–Wolff's sigma, develops population Spearman grade correlation, and
proves Hoeffding's grade-correlation copula identity and the Schweizer–Wolff independence
criterion:

1. **Sharp Boundary and Independence Characterizations**: Uniqueness of extremal copulas
   `C.spearmanRho = 1 ↔ C = Copula.frechetUpper`, `C.spearmanRho = -1 ↔ C = Copula.frechetLower`,
   and `C.schweizerWolffSigma = 0 ↔ C = Copula.indep`.
2. **Population Spearman Grade Correlation**: Definition `ProbabilityTheory.spearmanGradeCorr` as
   the Pearson correlation of marginal grade transforms, symmetry, almost-everywhere congruence,
   and `[-1, 1]` range bounds.
3. **Hoeffding's Grade-Correlation Identity and Copula Independence Criterion**: Marginal
   atom-freeness propagation (`nullSingletonClass_fst_map_prodMk`,
   `nullSingletonClass_snd_map_prodMk`), exact identification of `spearmanGradeCorr X Y μ` with
   `spearmanRho` of `sklarCopula`, and equivalence of vanishing `schweizerWolffSigma` of
   `sklarCopula` with `X ⟂ᵢ[μ] Y`.

## Main declarations

* `ProbabilityTheory.Copula.spearmanRho_eq_one_iff`,
  `ProbabilityTheory.Copula.spearmanRho_eq_neg_one_iff`,
  `ProbabilityTheory.Copula.schweizerWolffSigma_eq_zero_iff`: boundary and independence
  characterizations of `M`, `W`, and `Π`.
* `ProbabilityTheory.spearmanGradeCorr`, `ProbabilityTheory.spearmanGradeCorr_comm`,
  `ProbabilityTheory.spearmanGradeCorr_congr_ae`,
  `ProbabilityTheory.abs_spearmanGradeCorr_le_one`,
  `ProbabilityTheory.spearmanGradeCorr_mem_Icc`: population Spearman grade correlation and its
  basic properties.
* `ProbabilityTheory.nullSingletonClass_fst_map_prodMk`,
  `ProbabilityTheory.nullSingletonClass_snd_map_prodMk`,
  `ProbabilityTheory.spearmanGradeCorr_eq_spearmanRho_sklarCopula`,
  `ProbabilityTheory.schweizerWolffSigma_sklarCopula_eq_zero_iff_indepFun`: Hoeffding's
  grade-correlation identity and the Schweizer–Wolff independence criterion.

## References

* Eric C. K. Cheung, Oscar Peralta, Jae-Kyung Woo, *Multivariate matrix-exponential affine
  mixtures and their applications in risk theory*, arXiv:2201.11122 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Sharp Boundary and Independence Characterizations -/

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_subtypeVal.map_eq,
    unitInterval.measurableEmbedding_subtypeVal.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_sub_pow (a b c : ℝ) (n : ℕ) :
    (∫ x in a..b, (x - c) ^ n) = ((b - c) ^ (n + 1) - (a - c) ^ (n + 1)) / (n + 1) := by
  have hd : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t - c) ^ (n + 1)) (((n : ℝ) + 1) * (x - c) ^ n) x := fun x _ ↦ by
    simpa [id_eq, mul_one, Pi.pow_def] using ((hasDerivAt_id x).sub_const c).pow (n + 1)
  have hc_int : Continuous fun x : ℝ ↦ ((n : ℝ) + 1) * (x - c) ^ n :=
    continuous_const.mul ((continuous_id.sub continuous_const).pow n)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_int.intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hint
  have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hnpos]; linarith

private lemma integral_unitInterval_coe : (∫ u : unitInterval, (u : ℝ)) = 1 / 2 := by
  have h := intervalIntegral_sub_pow 0 1 0 1; simp only [pow_one, sub_zero] at h
  rw [show (∫ u : unitInterval, (u : ℝ)) = ∫ u : unitInterval, id (u : ℝ) from rfl,
    integral_unitInterval_eq_intervalIntegral id]
  simpa only [id_eq] using h.trans (by norm_num)

namespace Copula

private lemma integrable_uncurry (C : Copula) :
    Integrable (fun p : unitInterval × unitInterval ↦ C p.1 p.2) volume :=
  integrable_of_continuous_compact C.continuous_uncurry

private lemma continuous_sub_indep (C : Copula) :
    Continuous (fun p : unitInterval × unitInterval ↦ C p.1 p.2 - (p.1 : ℝ) * p.2) :=
  C.continuous_uncurry.sub
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd))

private lemma exists_Ioo_subset_ball (u₀ : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : unitInterval, Set.Ioo α β ⊆ Metric.ball u₀ ε ∧ 0 < volume (Set.Ioo α β) := by
  let a : ℝ := max 0 ((u₀ : ℝ) - ε / 2)
  let b : ℝ := min 1 ((u₀ : ℝ) + ε / 2)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [u₀.property.1]))
    (lt_min (by linarith [u₀.property.2]) (by linarith))
  refine ⟨⟨a, le_max_left _ _, hab.le.trans (min_le_left _ _)⟩,
    ⟨b, (le_max_left _ _).trans hab.le, min_le_left _ _⟩, fun x hx ↦ ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 ((u₀ : ℝ) - ε / 2), show a < (x : ℝ) from hx.1],
      by linarith [min_le_right 1 ((u₀ : ℝ) + ε / 2), show (x : ℝ) < b from hx.2]⟩
  · rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]; linarith

private lemma eq_zero_of_continuous_of_nonneg_of_integral_eq_zero
    {g : unitInterval × unitInterval → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg_int : ∫ p, g p = 0) : ∀ p, g p = 0 := by
  have hae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg (integrable_of_continuous_compact hg_cont)).mp hg_int
  intro p; by_contra hp
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hg_cont) p ((hg_nonneg p).lt_of_ne' hp)
  obtain ⟨α₁, β₁, hsub₁, hvol₁⟩ := exists_Ioo_subset_ball p.1 hε
  obtain ⟨α₂, β₂, hsub₂, hvol₂⟩ := exists_Ioo_subset_ball p.2 hε
  have hrect_sub : Set.Ioo α₁ β₁ ×ˢ Set.Ioo α₂ β₂ ⊆ {q | g q ≠ 0} := fun q hq ↦
    (hball (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
               exact ⟨Metric.mem_ball.mp (hsub₁ hq.1), Metric.mem_ball.mp (hsub₂ hq.2)⟩)).ne'
  have hrect_pos : 0 < (volume : Measure (unitInterval × unitInterval))
      (Set.Ioo α₁ β₁ ×ˢ Set.Ioo α₂ β₂) := by
    rw [Measure.volume_eq_prod unitInterval unitInterval, Measure.prod_prod]
    exact ENNReal.mul_pos hvol₁.ne' hvol₂.ne'
  exact hrect_pos.ne' (measure_mono_null hrect_sub (ae_iff.mp hae))

/-- **Boundary characterization at `+1`**: `C.spearmanRho = 1 ↔ C = Copula.frechetUpper`. -/
theorem spearmanRho_eq_one_iff (C : Copula) : C.spearmanRho = 1 ↔ C = frechetUpper := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ spearmanRho_frechetUpper⟩
  have hu := spearmanRho_frechetUpper; rw [spearmanRho_def] at h hu
  have hzero := eq_zero_of_continuous_of_nonneg_of_integral_eq_zero
    (g := fun p : unitInterval × unitInterval ↦ frechetUpper p.1 p.2 - C p.1 p.2)
    (frechetUpper.continuous_uncurry.sub C.continuous_uncurry)
    (fun p ↦ sub_nonneg.mpr (le_top (a := C) p.1 p.2))
    (by rw [integral_sub frechetUpper.integrable_uncurry C.integrable_uncurry]; linarith)
  ext u v; linarith [hzero (u, v)]

/-- **Boundary characterization at `-1`**: `C.spearmanRho = -1 ↔ C = Copula.frechetLower`. -/
theorem spearmanRho_eq_neg_one_iff (C : Copula) : C.spearmanRho = -1 ↔ C = frechetLower := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ spearmanRho_frechetLower⟩
  have hl := spearmanRho_frechetLower; rw [spearmanRho_def] at h hl
  have hzero := eq_zero_of_continuous_of_nonneg_of_integral_eq_zero
    (g := fun p : unitInterval × unitInterval ↦ C p.1 p.2 - frechetLower p.1 p.2)
    (C.continuous_uncurry.sub frechetLower.continuous_uncurry)
    (fun p ↦ sub_nonneg.mpr (bot_le (a := C) p.1 p.2))
    (by rw [integral_sub C.integrable_uncurry frechetLower.integrable_uncurry]; linarith)
  ext u v; linarith [hzero (u, v)]

/-- **Schweizer–Wolff independence characterization**: `C.schweizerWolffSigma = 0 ↔ C = indep`. -/
theorem schweizerWolffSigma_eq_zero_iff (C : Copula) :
    C.schweizerWolffSigma = 0 ↔ C = indep := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schweizerWolffSigma_indep⟩
  rw [schweizerWolffSigma_def] at h
  have hzero := eq_zero_of_continuous_of_nonneg_of_integral_eq_zero
    (g := fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - (p.1 : ℝ) * p.2|)
    C.continuous_sub_indep.abs (fun _ ↦ abs_nonneg _) (by linarith)
  ext u v; rw [indep_apply]; linarith [abs_eq_zero.mp (hzero (u, v))]

end Copula

/-! ### 2. Population Spearman Grade Correlation -/

section GradeCorrelation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X X' Y Y' : Ω → ℝ} {μ : Measure Ω}

/-- **Population Spearman's grade correlation**, defined as the Pearson correlation of the
marginal grade transforms `cdf (μ.map X) ∘ X` and `cdf (μ.map Y) ∘ Y`. -/
def spearmanGradeCorr (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  pearsonCorr (cdf (μ.map X) ∘ X) (cdf (μ.map Y) ∘ Y) μ

/-- Definitional unfolding of `ProbabilityTheory.spearmanGradeCorr`. -/
theorem spearmanGradeCorr_def (X Y : Ω → ℝ) (μ : Measure Ω) :
    spearmanGradeCorr X Y μ = pearsonCorr (cdf (μ.map X) ∘ X) (cdf (μ.map Y) ∘ Y) μ := (rfl)

/-- Population Spearman grade correlation is symmetric in `X` and `Y`. -/
theorem spearmanGradeCorr_comm (X Y : Ω → ℝ) (μ : Measure Ω) :
    spearmanGradeCorr X Y μ = spearmanGradeCorr Y X μ := by
  rw [spearmanGradeCorr_def, spearmanGradeCorr_def, pearsonCorr_comm]

/-- Almost-everywhere congruence of population Spearman grade correlation. -/
theorem spearmanGradeCorr_congr_ae (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    spearmanGradeCorr X Y μ = spearmanGradeCorr X' Y' μ := by
  rw [spearmanGradeCorr_def, spearmanGradeCorr_def, Measure.map_congr hX, Measure.map_congr hY]
  exact pearsonCorr_congr (hX.fun_comp (cdf (μ.map X'))) (hY.fun_comp (cdf (μ.map Y')))

private lemma memLp_cdf_map_comp [IsFiniteMeasure μ] (hX : AEMeasurable X μ) :
    MemLp (cdf (μ.map X) ∘ X) 2 μ := (μ.map X).memLp_cdf_comp hX 2

/-- `|spearmanGradeCorr X Y μ| ≤ 1` for almost-everywhere measurable `X, Y` under finite `μ`. -/
theorem abs_spearmanGradeCorr_le_one [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) : |spearmanGradeCorr X Y μ| ≤ 1 := by
  rw [spearmanGradeCorr_def]
  exact abs_pearsonCorr_le_one (memLp_cdf_map_comp hX) (memLp_cdf_map_comp hY)

/-- `spearmanGradeCorr X Y μ ∈ Set.Icc (-1) 1` for almost-everywhere measurable `X, Y` under
finite `μ`. -/
theorem spearmanGradeCorr_mem_Icc [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) : spearmanGradeCorr X Y μ ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_spearmanGradeCorr_le_one hX hY)

end GradeCorrelation

/-! ### 3. Hoeffding's Grade-Correlation Identity and Copula Independence Criterion -/

section HoeffdingGradeIdentity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Atom-freeness of `(μ.map fun ω ↦ (X ω, Y ω)).fst` when `μ.map X` has null singletons. -/
theorem nullSingletonClass_fst_map_prodMk (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] :
    NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).fst := by
  rw [Measure.fst_map_prodMk₀ hX hY]; infer_instance

/-- Atom-freeness of `(μ.map fun ω ↦ (X ω, Y ω)).snd` when `μ.map Y` has null singletons. -/
theorem nullSingletonClass_snd_map_prodMk (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map Y)] :
    NullSingletonClass (μ.map fun ω ↦ (X ω, Y ω)).snd := by
  rw [Measure.snd_map_prodMk₀ hX hY]; infer_instance

private lemma map_cdf_comp_eq_volume_restrict [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    [NullSingletonClass (μ.map X)] :
    μ.map (cdf (μ.map X) ∘ X) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [← AEMeasurable.map_map_of_aemeasurable (monotone_cdf (μ.map X)).measurable.aemeasurable hX,
    (μ.map X).cdf_map_eq_volume_restrict]

private lemma integral_cdf_comp [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    [NullSingletonClass (μ.map X)] : (∫ ω, (cdf (μ.map X) ∘ X) ω ∂μ) = 1 / 2 := by
  have hU : AEMeasurable (cdf (μ.map X) ∘ X) μ :=
    (monotone_cdf (μ.map X)).measurable.comp_aemeasurable hX
  have hm := integral_map hU aestronglyMeasurable_id
  rw [map_cdf_comp_eq_volume_restrict hX, ← integral_unitInterval_eq_setIntegral id] at hm
  simp only [id_eq] at hm
  exact hm.symm.trans integral_unitInterval_coe

private lemma variance_cdf_comp [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    [NullSingletonClass (μ.map X)] : Var[cdf (μ.map X) ∘ X; μ] = 1 / 12 := by
  have hU : AEMeasurable (cdf (μ.map X) ∘ X) μ :=
    (monotone_cdf (μ.map X)).measurable.comp_aemeasurable hX
  rw [variance_eq_integral hU, integral_cdf_comp hX]
  have hm := integral_map (f := fun t : ℝ ↦ (t - 1 / 2) ^ 2) hU (by fun_prop)
  rw [map_cdf_comp_eq_volume_restrict hX,
    ← integral_unitInterval_eq_setIntegral (fun t : ℝ ↦ (t - 1 / 2) ^ 2),
    integral_unitInterval_eq_intervalIntegral (fun t : ℝ ↦ (t - 1 / 2) ^ 2),
    intervalIntegral_sub_pow 0 1 (1 / 2) 2] at hm
  exact hm.symm.trans (by norm_num)

/-- **Hoeffding's grade-correlation identity**: for real random variables `X` and `Y` with
atom-free marginal laws, `spearmanGradeCorr X Y μ` equals `spearmanRho` of their Sklar copula. -/
theorem spearmanGradeCorr_eq_spearmanRho_sklarCopula [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    spearmanGradeCorr X Y μ =
      (@sklarCopula (μ.map fun ω ↦ (X ω, Y ω)) inferInstance
        (nullSingletonClass_fst_map_prodMk hX hY)
        (nullSingletonClass_snd_map_prodMk hX hY)).spearmanRho := by
  let π : Measure (ℝ × ℝ) := μ.map fun ω ↦ (X ω, Y ω)
  let _ : NullSingletonClass π.fst := nullSingletonClass_fst_map_prodMk hX hY
  let _ : NullSingletonClass π.snd := nullSingletonClass_snd_map_prodMk hX hY
  let U : Ω → ℝ := cdf (μ.map X) ∘ X
  let V : Ω → ℝ := cdf (μ.map Y) ∘ Y
  have hU_Lp : MemLp U 2 μ := memLp_cdf_map_comp hX
  have hV_Lp : MemLp V 2 μ := memLp_cdf_map_comp hY
  have hEU : μ[U] = 1 / 2 := integral_cdf_comp hX
  have hEV : μ[V] = 1 / 2 := integral_cdf_comp hY
  let E : Set ((ℝ × ℝ) × (unitInterval × unitInterval)) :=
    {q | cdf π.fst q.1.1 ≤ q.2.1 ∧ cdf π.snd q.1.2 ≤ q.2.2}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le ((monotone_cdf π.fst).measurable.comp (measurable_fst.comp measurable_fst))
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd))).inter
      (measurableSet_le ((monotone_cdf π.snd).measurable.comp (measurable_snd.comp measurable_fst))
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)))
  let Ψ : (ℝ × ℝ) × (unitInterval × unitInterval) → ℝ := E.indicator 1
  have hΨ_int : Integrable Ψ (π.prod (volume : Measure (unitInterval × unitInterval))) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hIci_int (x : unitInterval) :
      (∫ u : unitInterval, (Set.Ici x).indicator (1 : unitInterval → ℝ) u) = 1 - (x : ℝ) := by
    rw [integral_indicator_one measurableSet_Ici, measureReal_def, unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg x)]
  have hΨ_left (z : ℝ × ℝ) : (∫ p : unitInterval × unitInterval, Ψ (z, p)) =
      (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2) := by
    let u₀ : unitInterval := cdfUnit π.fst z.1
    let v₀ : unitInterval := cdfUnit π.snd z.2
    have hprod_ind (p : unitInterval × unitInterval) :
        Ψ (z, p) = (Set.Ici u₀).indicator (1 : unitInterval → ℝ) p.1 *
          (Set.Ici v₀).indicator (1 : unitInterval → ℝ) p.2 := by
      have hu_iff : cdf π.fst z.1 ≤ p.1 ↔ p.1 ∈ Set.Ici u₀ := by
        rw [Set.mem_Ici, ← Subtype.coe_le_coe, coe_cdfUnit]
      have hv_iff : cdf π.snd z.2 ≤ p.2 ↔ p.2 ∈ Set.Ici v₀ := by
        rw [Set.mem_Ici, ← Subtype.coe_le_coe, coe_cdfUnit]
      by_cases hu : p.1 ∈ Set.Ici u₀ <;> by_cases hv : p.2 ∈ Set.Ici v₀ <;>
        simp [Ψ, E, hu, hv, hu_iff, hv_iff]
    simp_rw [hprod_ind]
    rw [Measure.volume_eq_prod unitInterval unitInterval, integral_prod_mul, hIci_int, hIci_int,
      coe_cdfUnit, coe_cdfUnit]
  have hΨ_right (p : unitInterval × unitInterval) :
      (∫ z : ℝ × ℝ, Ψ (z, p) ∂π) = sklarCopula π p.1 p.2 := by
    have hm : MeasurableSet {z : ℝ × ℝ | cdf π.fst z.1 ≤ p.1 ∧ cdf π.snd z.2 ≤ p.2} :=
      (measurableSet_le ((monotone_cdf π.fst).measurable.comp measurable_fst)
        measurable_const).inter
        (measurableSet_le ((monotone_cdf π.snd).measurable.comp measurable_snd) measurable_const)
    exact (integral_indicator_one hm).trans (sklarCopula_apply π p.1 p.2).symm
  have hcop_int : (∫ p : unitInterval × unitInterval, sklarCopula π p.1 p.2) =
      ∫ ω, (1 - U ω) * (1 - V ω) ∂μ := by
    calc (∫ p : unitInterval × unitInterval, sklarCopula π p.1 p.2)
        = ∫ p : unitInterval × unitInterval, ∫ z : ℝ × ℝ, Ψ (z, p) ∂π := by simp_rw [← hΨ_right]
      _ = ∫ z : ℝ × ℝ, (∫ p : unitInterval × unitInterval, Ψ (z, p)) ∂π :=
          (integral_prod_symm Ψ hΨ_int).symm.trans (integral_prod Ψ hΨ_int)
      _ = ∫ z : ℝ × ℝ, (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2) ∂π := by simp_rw [hΨ_left]
      _ = ∫ ω, (1 - U ω) * (1 - V ω) ∂μ := by
          have hg : Measurable fun z : ℝ × ℝ ↦ (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2) :=
            (measurable_const.sub ((monotone_cdf π.fst).measurable.comp measurable_fst)).mul
              (measurable_const.sub ((monotone_cdf π.snd).measurable.comp measurable_snd))
          rw [integral_map (f := fun z : ℝ × ℝ ↦ (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2))
            (hX.prodMk hY) hg.aestronglyMeasurable, Measure.fst_map_prodMk₀ hX hY,
            Measure.snd_map_prodMk₀ hX hY]
          rfl
  have hexpand : (∫ ω, (1 - U ω) * (1 - V ω) ∂μ) = ∫ ω, U ω * V ω ∂μ := by
    have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
    have hU_int : Integrable U μ := hU_Lp.integrable one_le_two
    have hV_int : Integrable V μ := hV_Lp.integrable one_le_two
    have h1U : Integrable (fun ω ↦ 1 - U ω) μ := h1.sub hU_int
    have h1UV : Integrable (fun ω ↦ (1 - U ω) - V ω) μ := h1U.sub hV_int
    have hUV_int : Integrable (fun ω ↦ U ω * V ω) μ := hU_Lp.integrable_mul hV_Lp
    have hfun : (fun ω ↦ (1 - U ω) * (1 - V ω)) = fun ω ↦ ((1 - U ω) - V ω) + U ω * V ω :=
      funext fun _ ↦ by ring
    rw [hfun, integral_add h1UV hUV_int, integral_sub h1U hV_int, integral_sub h1 hU_int,
      integral_const, probReal_univ, one_smul]
    change (1 - μ[U] - μ[V]) + ∫ ω, U ω * V ω ∂μ = ∫ ω, U ω * V ω ∂μ
    rw [hEU, hEV]; ring
  have hcov : cov[U, V; μ] =
      (∫ p : unitInterval × unitInterval, sklarCopula π p.1 p.2) - 1 / 4 := by
    rw [covariance_eq_sub hU_Lp hV_Lp, hEU, hEV, hcop_int, hexpand]
    change (∫ ω, U ω * V ω ∂μ) - 1 / 2 * (1 / 2) = (∫ ω, U ω * V ω ∂μ) - 1 / 4; ring
  rw [spearmanGradeCorr_def, pearsonCorr_def]
  change cov[U, V; μ] / (√Var[U; μ] * √Var[V; μ]) = (sklarCopula π).spearmanRho
  rw [hcov, variance_cdf_comp hX, variance_cdf_comp hY,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 12), Copula.spearmanRho_def]
  ring

/-- **Schweizer–Wolff independence criterion**: for real random variables `X` and `Y` with
atom-free marginal laws, `schweizerWolffSigma` of their Sklar copula vanishes iff `X ⟂ᵢ[μ] Y`. -/
theorem schweizerWolffSigma_sklarCopula_eq_zero_iff_indepFun [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    (@sklarCopula (μ.map fun ω ↦ (X ω, Y ω)) inferInstance
      (nullSingletonClass_fst_map_prodMk hX hY)
      (nullSingletonClass_snd_map_prodMk hX hY)).schweizerWolffSigma = 0 ↔ X ⟂ᵢ[μ] Y := by
  let π : Measure (ℝ × ℝ) := μ.map fun ω ↦ (X ω, Y ω)
  let _ : NullSingletonClass π.fst := nullSingletonClass_fst_map_prodMk hX hY
  let _ : NullSingletonClass π.snd := nullSingletonClass_snd_map_prodMk hX hY
  rw [Copula.schweizerWolffSigma_eq_zero_iff, indepFun_iff_map_prod_eq_prod_map_map hX hY]
  change sklarCopula π = Copula.indep ↔ π = (μ.map X).prod (μ.map Y)
  refine ⟨fun hcop ↦ eq_of_jointCdf_eq fun x y ↦ ?_,
    fun hprod ↦ (eq_sklarCopula_of_jointCdf_eq π fun x y ↦ ?_).symm⟩
  · rw [jointCdf_eq_sklarCopula π x y, hcop, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit,
      Measure.fst_map_prodMk₀ hX hY, Measure.snd_map_prodMk₀ hX hY, jointCdf_prod]
  · rw [hprod, jointCdf_prod, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit,
      Measure.fst_prod, Measure.snd_prod]

end HoeffdingGradeIdentity

end ProbabilityTheory

end

end
