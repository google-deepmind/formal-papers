module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MisiurewiczFixedScale
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy

import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import PaperLib.Topology.MetricSpace.BoxDimension
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Metric Mean Dimension Variational Principles (Gutman–Śpiewak, Romagnoli, & Shi–Katok)

This module proves both the unconditional non-invertible Shi–Katok and Misiurewicz–Romagnoli
variational principles for arbitrary continuous self-maps `f : X → X` and the multi-way
Gutman–Śpiewak / Katok variational principles for homeomorphisms `e : X ≃ₜ X` on compact Borel
metric spaces (Gutman–Śpiewak 2020; Shi 2022), and formalizes the open non-invertible
small-diameter partition variational principle following the `Mathlib` `RiemannHypothesis` pattern
(`PaperLib/CONJECTURES.md`):

1. the topological upper and lower metric mean dimensions `upperMetricMeanDim` and
   `lowerMetricMeanDim`,
2. the ergodic-measure Katok lower and upper scale entropy rates (`katokLowerScaleEntropy` and
   `katokUpperScaleEntropy` for every `0 < δ < 1`, proved unconditionally for **every continuous,
   not necessarily invertible** transformation `f : X → X` via Romagnoli's open-cover entropy), and
3. the invariant-measure small-diameter partition entropy rate (`supSmallDiamPartitionEntropy`,
   Gutman–Śpiewak variational principle for homeomorphisms `e : X ≃ₜ X`, together with the
   unconditional lower bound for all continuous self-maps and the unconditional finite-topological-
   entropy case).

Note that the infimum over small-diameter partitions does not commute with ergodic disintegration
in general, so the partition-entropy variational principle ranges over all invariant Borel
probability measures (`supSmallDiamPartitionEntropy`), whereas the Katok scale-entropy variational
principles range over ergodic Borel probability measures via Romagnoli's open-cover entropy
disintegration and the non-invertible Shapira cover-entropy formula.

## Main declarations

- **Unconditional comparisons and continuous-map bounds**:
  - `Dynamics.smallDiamPartitionEntropy_le_kolmogorovSinaiEntropy`,
    `Dynamics.smallDiamPartitionEntropy_le_openCoverMeasureEntropy`,
    `Dynamics.katokUpperScaleEntropy_le_smallDiamPartitionEntropy`:
    Kolmogorov–Sinai, open-cover, and Katok comparisons for `smallDiamPartitionEntropy`.
  - `Dynamics.exists_measurePreserving_romagnoliOpenCoverEntropy_ge_scaleEntropySep`:
    for any continuous self-map `f : X → X`, `0 < r < ε`, and any finite measurable cover `𝒰` of
    `Set.univ` with `∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ r` on a compact nonempty Borel metric
    space, constructs an `f`-invariant Borel probability measure `ν` satisfying
    `scaleEntropySep f Set.univ ε ≤ ENNReal.ofReal (romagnoliOpenCoverEntropy f ν 𝒰)`.
  - `Dynamics.scaleEntropySep_le_sup_ergodic_katokLowerScaleEntropy_continuous`:
    unconditional fixed-scale bridge `scaleEntropySep f Set.univ ε ≤ ⨆_{ν ergodic}
    katokLowerScaleEntropy ν f (ε / 8) δ` for every continuous self-map `f : X → X` (`δ < 1`).
  - `Dynamics.scaleEntropySep_le_supSmallDiamPartitionEntropy`,
    `Dynamics.upperMetricMeanDim_le_limsup_supSmallDiamPartitionEntropy`,
    `Dynamics.lowerMetricMeanDim_le_liminf_supSmallDiamPartitionEntropy`,
    `Dynamics.limsup_sup_ergodic_katokUpperScaleEntropy_le_upperMetricMeanDim`,
    `Dynamics.liminf_sup_ergodic_katokUpperScaleEntropy_le_lowerMetricMeanDim`:
    unconditional lower and Katok-upper variational bounds for arbitrary continuous maps.
- **Unconditional non-invertible Shi–Katok variational principles (`f : X → X` continuous)**:
  - `Dynamics.upperMetricMeanDim_eq_limsup_sup_ergodic_katokLowerScaleEntropy_continuous`,
    `Dynamics.upperMetricMeanDim_eq_limsup_sup_ergodic_katokUpperScaleEntropy_continuous`,
    `Dynamics.lowerMetricMeanDim_eq_liminf_sup_ergodic_katokLowerScaleEntropy_continuous`,
    `Dynamics.lowerMetricMeanDim_eq_liminf_sup_ergodic_katokUpperScaleEntropy_continuous`.
- **Homeomorphism Gutman–Śpiewak and Katok variational principles (`e : X ≃ₜ X`)**:
  - `Dynamics.smallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy`,
    `Dynamics.supSmallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy`,
    `Dynamics.supSmallDiamPartitionEntropy_le_scaleEntropySpan`,
    `Dynamics.upperMetricMeanDim_eq_limsup_supSmallDiamPartitionEntropy`,
    `Dynamics.upperMetricMeanDim_eq_limsup_sup_ergodic_katokLowerScaleEntropy`,
    `Dynamics.upperMetricMeanDim_eq_limsup_sup_ergodic_katokUpperScaleEntropy`,
    `Dynamics.lowerMetricMeanDim_eq_liminf_supSmallDiamPartitionEntropy`,
    `Dynamics.lowerMetricMeanDim_eq_liminf_sup_ergodic_katokLowerScaleEntropy`,
    `Dynamics.lowerMetricMeanDim_eq_liminf_sup_ergodic_katokUpperScaleEntropy`.
- **`[Nontrivial]` non-vacuity and separation witnesses**:
  - `Dynamics.lowerMetricMeanDim_twoSidedShift_icc_weighted_eq_one`,
    `Dynamics.upperMetricMeanDim_twoSidedShift_icc_weighted_eq_one`,
    `Dynamics.exists_nontrivial_smallDiamPartitionEntropy_zero_and_pos`,
    `Dynamics.exists_nontrivial_homeomorph_metricMeanDim_variational_zero_and_one`.
- **Open non-invertible small-diameter partition variational principle**:
  - `Dynamics.HasSmallDiamPartitionVariationalPrinciple`,
    `Dynamics.SmallDiamPartitionVariationalConjecture`: canonical object-wise and global `Prop`
    statements (`RiemannHypothesis` pattern; Lindenstrauss–Tsukamoto 2018, Section III.C;
    Gutman–Śpiewak 2020).
  - `Dynamics.hasSmallDiamPartitionVariationalPrinciple_iff_le`,
    `Dynamics.hasSmallDiamPartitionVariationalPrinciple_isEmpty`,
    `Dynamics.hasSmallDiamPartitionVariationalPrinciple_homeomorph`,
    `Dynamics.hasSmallDiamPartitionVariationalPrinciple_of_coverEntropy_lt_top`: proved in Lean with
    standard axioms, upper-bound equivalence and unconditional proved special cases (empty spaces,
    all
    homeomorphisms, and all continuous maps of finite topological entropy).
-/

@[expose] public section

namespace Dynamics

open Bornology ENNReal ExpGrowth Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory Topology Uniformity

/-! ## Section 1: Logarithmic Rescaling Helpers on `𝓝[>] (0 : ℝ)` -/

section LogRescaling

private noncomputable def negLogENNVar (ε : ℝ) : ℝ≥0∞ := ENNReal.ofReal (-Real.log ε)

private lemma negLogENNVar_ne_zero {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : negLogENNVar ε ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (neg_pos.mpr (Real.log_neg h0 h1))).ne'

private lemma tendsto_mul_nhdsGT_var {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [mul_zero] using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds,
     Eventually.mono self_mem_nhdsWithin fun _ hε ↦ mul_pos hc hε⟩

private lemma tendsto_negLog_div_negLog_mul_var {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε) (𝓝[>] 0) (𝓝 1) := by
  have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) + (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds (x := (1 : ℝ)).add h0
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hnlog : -Real.log ε ≠ 0 := neg_ne_zero.mpr (Real.log_neg hε.1 hε.2).ne
    rw [Real.log_mul hc.ne' hε.1.ne', neg_add, add_div, div_self hnlog, add_comm]
  have henn : Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact ENNReal.ofReal_div_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))

private lemma limsup_div_negLog_comp_mul_le_var (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    limsup (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ H ε / negLogENNVar ε) (𝓝[>] 0) := by
  have hfac : (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) *
      (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_mul_nhdsGT_var hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε _ hcε
    dsimp only [Pi.mul_apply]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← mul_assoc (negLogENNVar (c * ε))⁻¹,
      ENNReal.inv_mul_cancel (negLogENNVar_ne_zero hcε.1 hcε.2) ENNReal.ofReal_ne_top, one_mul]
  have hv_sup : limsup (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul_var hc).limsup_eq
  calc limsup (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) (𝓝[>] 0)
      = limsup ((fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) *
          (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε)) (𝓝[>] 0) := limsup_congr hfac
    _ ≤ limsup (fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) (𝓝[>] 0) *
          limsup (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε) (𝓝[>] 0) :=
        ENNReal.limsup_mul_le'
          (Or.inr (by rw [hv_sup]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [hv_sup]; exact one_ne_zero))
    _ = limsup (fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) (𝓝[>] 0) := by rw [hv_sup, mul_one]
    _ ≤ limsup (fun ε : ℝ ↦ H ε / negLogENNVar ε) (𝓝[>] 0) :=
        (tendsto_mul_nhdsGT_var hc).limsup_comp_le_limsup (u := fun ε : ℝ ↦ H ε / negLogENNVar ε)

private lemma limsup_div_negLog_comp_mul_var (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    limsup (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ H ε / negLogENNVar ε) (𝓝[>] 0) := by
  refine le_antisymm (limsup_div_negLog_comp_mul_le_var H hc) ?_
  have hinv : (fun ε : ℝ ↦ H ε / negLogENNVar ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * (c⁻¹ * ε)) / negLogENNVar ε) :=
    Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by dsimp only; rw [mul_inv_cancel_left₀ hc.ne']
  exact (limsup_congr hinv).trans_le
    (limsup_div_negLog_comp_mul_le_var (fun δ ↦ H (c * δ)) (inv_pos.mpr hc))

private lemma liminf_div_negLog_comp_mul_ge_var (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    liminf (fun ε : ℝ ↦ H ε / negLogENNVar ε) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) (𝓝[>] 0) := by
  have hfac : (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) *
      (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_mul_nhdsGT_var hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε _ hcε
    dsimp only [Pi.mul_apply]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← mul_assoc (negLogENNVar (c * ε))⁻¹,
      ENNReal.inv_mul_cancel (negLogENNVar_ne_zero hcε.1 hcε.2) ENNReal.ofReal_ne_top, one_mul]
  have hv_inf : liminf (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul_var hc).liminf_eq
  calc liminf (fun ε : ℝ ↦ H ε / negLogENNVar ε) (𝓝[>] 0)
      ≤ liminf (fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) (𝓝[>] 0) :=
        (tendsto_mul_nhdsGT_var hc).liminf_le_liminf_comp (u := fun ε : ℝ ↦ H ε / negLogENNVar ε)
    _ = liminf (fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) (𝓝[>] 0) *
          liminf (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε) (𝓝[>] 0) := by
        rw [hv_inf, mul_one]
    _ ≤ liminf ((fun ε : ℝ ↦ H (c * ε) / negLogENNVar (c * ε)) *
          (fun ε : ℝ ↦ negLogENNVar (c * ε) / negLogENNVar ε)) (𝓝[>] 0) := ENNReal.le_liminf_mul
    _ = liminf (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) (𝓝[>] 0) := (liminf_congr hfac).symm

private lemma liminf_div_negLog_comp_mul_var (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    liminf (fun ε : ℝ ↦ H (c * ε) / negLogENNVar ε) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ H ε / negLogENNVar ε) (𝓝[>] 0) := by
  refine le_antisymm ?_ (liminf_div_negLog_comp_mul_ge_var H hc)
  have hinv : (fun ε : ℝ ↦ H ε / negLogENNVar ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * (c⁻¹ * ε)) / negLogENNVar ε) :=
    Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by dsimp only; rw [mul_inv_cancel_left₀ hc.ne']
  exact (liminf_div_negLog_comp_mul_ge_var (fun δ ↦ H (c * δ)) (inv_pos.mpr hc)).trans_eq
    (liminf_congr hinv).symm

private lemma tendsto_negLog_inv_zero_var :
    Tendsto (fun ε : ℝ ↦ (negLogENNVar ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have henn : Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact ENNReal.ofReal_inv_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))

private lemma limsup_div_negLog_eq_zero_of_eventually_le_var {H : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hH : ∀ᶠ ε in 𝓝[>] (0 : ℝ), H ε ≤ C) :
    limsup (fun ε : ℝ ↦ H ε / negLogENNVar ε) (𝓝[>] 0) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hlim : Tendsto (fun ε : ℝ ↦ C * (negLogENNVar ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul tendsto_negLog_inv_zero_var (Or.inr hC)
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup (hH.mono fun ε hε ↦ by rw [div_eq_mul_inv]; exact mul_le_mul_left hε _)

private lemma isEmpty_probabilityMeasure {X : Type*} [MeasurableSpace X] [IsEmpty X] :
    IsEmpty (ProbabilityMeasure X) :=
  ⟨fun μ ↦ by
    have h1 : (μ : Measure X) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr ‹IsEmpty X›, measure_empty] at h1
    exact zero_ne_one h1⟩

private lemma supSmallDiamPartitionEntropy_of_isEmpty {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [IsEmpty X] (f : X → X) (ε : ℝ) :
    supSmallDiamPartitionEntropy f ε = 0 := by
  have : IsEmpty (ProbabilityMeasure X) := isEmpty_probabilityMeasure
  exact nonpos_iff_eq_zero.mp (iSup₂_le fun μ _ ↦ isEmptyElim μ)

private lemma sup_ergodic_katokLowerScaleEntropy_of_isEmpty {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [IsEmpty X] (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    (⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
      katokLowerScaleEntropy (μ : Measure X) f ε δ) = 0 := by
  have : IsEmpty (ProbabilityMeasure X) := isEmpty_probabilityMeasure
  exact nonpos_iff_eq_zero.mp (iSup₂_le fun μ _ ↦ isEmptyElim μ)

private lemma sup_ergodic_katokUpperScaleEntropy_of_isEmpty {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [IsEmpty X] (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    (⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
      katokUpperScaleEntropy (μ : Measure X) f ε δ) = 0 := by
  have : IsEmpty (ProbabilityMeasure X) := isEmpty_probabilityMeasure
  exact nonpos_iff_eq_zero.mp (iSup₂_le fun μ _ ↦ isEmptyElim μ)

end LogRescaling

/-! ## Section 2: Scale-Wise Sandwich via HMRY Disintegration and Shapira's Formula -/

section ScaleSandwich

/-- `Dynamics.smallDiamPartitionEntropy` is bounded above by `kolmogorovSinaiEntropy f μ` whenever
at least one finite measurable partition of `Set.univ` has parts of diameter `< ε`. -/
theorem smallDiamPartitionEntropy_le_kolmogorovSinaiEntropy
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (f : X → X) (μ : Measure X) {ε : ℝ}
    {ξ : Finpartition (Set.univ : Set X)} (hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C)
    (hξ_diam : ∀ C ∈ ξ.parts, Metric.diam C < ε) :
    smallDiamPartitionEntropy f μ ε ≤ kolmogorovSinaiEntropy f μ := by
  refine (smallDiamPartitionEntropy_le_of_finpartition f μ hξ_meas hξ_diam).trans ?_
  rw [kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy f μ P))
    ξ hξ_meas

/-- Comparison with `MeasureTheory.openCoverMeasureEntropy`: if `𝒰` is a finite measurable cover
of `Set.univ` whose members are all bounded of diameter strictly less than `ε`, then
`smallDiamPartitionEntropy f μ ε ≤ ENNReal.ofReal (openCoverMeasureEntropy f μ 𝒰)`. -/
theorem smallDiamPartitionEntropy_le_openCoverMeasureEntropy
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (f : X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] {ε : ℝ} {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < ε) :
    smallDiamPartitionEntropy f μ ε ≤ ENNReal.ofReal (openCoverMeasureEntropy f μ 𝒰) := by
  obtain ⟨ξ₀, hξ₀_meas, hξ₀_ref⟩ :=
    exists_measurable_finpartition_refining h𝒰_fin h𝒰_meas h𝒰_cov
  have hle_real : ∀ r : ℝ, openCoverMeasureEntropy f μ 𝒰 < r →
      smallDiamPartitionEntropy f μ ε ≤ ENNReal.ofReal r := by
    intro r hr
    by_contra hnot
    have hgt : ENNReal.ofReal r < smallDiamPartitionEntropy f μ ε := lt_of_not_ge hnot
    have hξ_all : ∀ ξ : Finpartition (Set.univ : Set X),
        (∀ C ∈ ξ.parts, MeasurableSet C) → IsCoverRefinement (ξ.parts : Set (Set X)) 𝒰 →
        r ≤ dynamicalPartitionEntropy f μ ξ := fun ξ hξ_m hξ_r ↦ by
      have hξ_d : ∀ C ∈ ξ.parts, Metric.diam C < ε := fun C hC ↦ by
        obtain ⟨U, hU, hCU⟩ := hξ_r C (Finset.mem_coe.mpr hC)
        exact (Metric.diam_mono hCU (hdiam U hU).1).trans_lt (hdiam U hU).2
      have hlt' : ENNReal.ofReal r < ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ) :=
        hgt.trans_le (smallDiamPartitionEntropy_le_of_finpartition f μ hξ_m hξ_d)
      have hpos : 0 < dynamicalPartitionEntropy f μ ξ :=
        ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt')
      exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt').le
    have hge : r ≤ openCoverMeasureEntropy f μ 𝒰 := by
      rw [openCoverMeasureEntropy_def]
      exact le_csInf ⟨dynamicalPartitionEntropy f μ ξ₀, ξ₀, hξ₀_meas, hξ₀_ref, rfl⟩
        fun _ ⟨ξ, hξ_m, hξ_r, hEq⟩ ↦ hEq ▸ hξ_all ξ hξ_m hξ_r
    exact not_lt_of_ge hge hr
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top c with rfl | hc_fin
  · exact le_top
  have hlt_real : openCoverMeasureEntropy f μ 𝒰 < c.toReal := by
    rw [← ENNReal.ofReal_lt_iff_lt_toReal (openCoverMeasureEntropy_nonneg f μ 𝒰) hc_fin.ne]
    exact hc
  exact (hle_real c.toReal hlt_real).trans_eq (ENNReal.ofReal_toReal hc_fin.ne)

/-- Scale-wise lower bound: for any continuous map `f : X → X` on a compact Borel metric
space and every `ε > 0`, `scaleEntropySep f Set.univ ε ≤ supSmallDiamPartitionEntropy f ε`. -/
theorem scaleEntropySep_le_supSmallDiamPartitionEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    scaleEntropySep f Set.univ ε ≤ supSmallDiamPartitionEntropy f ε := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · rw [Set.univ_eq_empty_iff.mpr hEmpty, scaleEntropySep_empty]
    exact zero_le
  · obtain ⟨ν, hν, hle, _⟩ :=
      exists_measurePreserving_smallDiamPartitionEntropy_ge_scaleEntropySep hf hε
    exact hle.trans (le_supSmallDiamPartitionEntropy ν hν ε)

/-- Lower variational bound for upper metric mean dimension (arbitrary continuous self-map on a
compact Borel metric space):
`upperMetricMeanDim f Set.univ ≤ limsup_{ε → 0⁺} supSmallDiamPartitionEntropy f ε / (-log ε)`. -/
theorem upperMetricMeanDim_le_limsup_supSmallDiamPartitionEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) :
    upperMetricMeanDim f Set.univ ≤
      limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · rw [Set.univ_eq_empty_iff.mpr hEmpty, upperMetricMeanDim_empty]; exact zero_le
  · rw [upperMetricMeanDim_eq_limsup_sep]
    refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ENNReal.div_le_div_right (scaleEntropySep_le_supSmallDiamPartitionEntropy hf hε) _

/-- Lower variational bound for lower metric mean dimension (arbitrary continuous self-map on a
compact Borel metric space):
`lowerMetricMeanDim f Set.univ ≤ liminf_{ε → 0⁺} supSmallDiamPartitionEntropy f ε / (-log ε)`. -/
theorem lowerMetricMeanDim_le_liminf_supSmallDiamPartitionEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) :
    lowerMetricMeanDim f Set.univ ≤
      liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · rw [Set.univ_eq_empty_iff.mpr hEmpty, lowerMetricMeanDim_empty]; exact zero_le
  · rw [lowerMetricMeanDim_eq_liminf_sep]
    refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ENNReal.div_le_div_right (scaleEntropySep_le_supSmallDiamPartitionEntropy hf hε) _

/-- **Katok upper bound by small-diameter partition entropy**: on a compact pseudometric space,
for any ergodic probability-preserving transformation `(f, μ)`, any `ε : ℝ`, and any `δ > 0`,
`katokUpperScaleEntropy μ f ε δ ≤ smallDiamPartitionEntropy f μ ε`. -/
theorem katokUpperScaleEntropy_le_smallDiamPartitionEntropy
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    (ε : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokUpperScaleEntropy μ f ε δ ≤ smallDiamPartitionEntropy f μ ε := by
  rw [smallDiamPartitionEntropy_def]
  refine le_iInf₂ fun ξ ⟨hξ_meas, hξ_diam⟩ ↦ ?_
  exact katokUpperScaleEntropy_le_dynamicalPartitionEntropy_of_diam_lt hErg hξ_meas
    (fun C hC x hx y hy ↦ (Metric.dist_le_diam_of_mem
      (isCompact_univ.isBounded.subset (Set.subset_univ C)) hx hy).trans_lt (hξ_diam C hC)) hδ

/-- **HMRY–Shapira Fixed-Scale Bridge**: on a compact Borel metric space `X`, for any homeomorphism
`e : X ≃ₜ X`, any `e`-invariant Borel probability measure `μ`, any `ε > 0`, and any `δ < 1`,
`smallDiamPartitionEntropy e μ ε ≤
  ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e ν), katokLowerScaleEntropy ν e (ε / 8) δ`. -/
theorem smallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) {μ : Measure X} [IsProbabilityMeasure μ] (hμ : MeasurePreserving e μ μ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ1 : δ < 1) :
    smallDiamPartitionEntropy e μ ε ≤
      ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
        katokLowerScaleEntropy (ν : Measure X) e (ε / 8) δ := by
  classical
  -- Step 1: Pick a finite open cover `𝒰` with `diam U ≤ ε / 2 < ε` and Lebesgue number `≥ ε / 8`:
  obtain ⟨𝒰, h𝒰_open, h𝒰_diam_le, h𝒰_leb⟩ :=
    exists_finset_openCover_univ_diam_le_lebesgue_ge (X := X) (half_pos hε)
  have h𝒰_fin : (𝒰 : Set (Set X)).Finite := 𝒰.finite_toSet
  have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set X)), MeasurableSet U :=
    fun U hU ↦ (h𝒰_open.isOpen hU).measurableSet
  have h𝒰_diam_lt : ∀ U ∈ (𝒰 : Set (Set X)), IsBounded U ∧ Metric.diam U < ε := fun U hU ↦
    ⟨(h𝒰_diam_le U hU).1, (h𝒰_diam_le U hU).2.trans_lt (half_lt_self hε)⟩
  have hleb8 : ∀ x : X, ∃ U ∈ (𝒰 : Set (Set X)), Metric.ball x (ε / 8) ⊆ U := fun x ↦ by
    simpa [show (ε / 2) / 4 = ε / 8 by ring] using h𝒰_leb x
  -- Step 2: `smallDiamPartitionEntropy e μ ε ≤ ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰)`:
  have hstep1 : smallDiamPartitionEntropy e μ ε ≤
      ENNReal.ofReal (openCoverMeasureEntropy e μ (𝒰 : Set (Set X))) :=
    smallDiamPartitionEntropy_le_openCoverMeasureEntropy e μ h𝒰_fin h𝒰_meas h𝒰_open.isSetCover
      h𝒰_diam_lt
  -- Step 3: For every `e`-ergodic `ν`, Shapira's lower bound gives
  -- `ENNReal.ofReal (openCoverMeasureEntropy e ν 𝒰) ≤ katokLowerScaleEntropy ν e (ε / 8) δ`:
  let em : X ≃ᵐ X := e.toMeasurableEquiv
  have hcoe_em : (em : X → X) = (e : X → X) := rfl
  have hshapira : ∀ (ν : ProbabilityMeasure X), Ergodic e (ν : Measure X) →
      ENNReal.ofReal (openCoverMeasureEntropy e (ν : Measure X) (𝒰 : Set (Set X))) ≤
        katokLowerScaleEntropy (ν : Measure X) e (ε / 8) δ := by
    intro ν hν_erg
    have hν_erg_m : Ergodic em (ν : Measure X) := hcoe_em ▸ hν_erg
    have hcov_low : ENNReal.ofReal (openCoverMeasureEntropy em (ν : Measure X) (𝒰 : Set (Set X))) ≤
        katokOpenCoverLowerEntropy (ν : Measure X) em (𝒰 : Set (Set X)) δ :=
      openCoverMeasureEntropy_le_katokOpenCoverLowerEntropy hν_erg_m h𝒰_fin h𝒰_meas
        h𝒰_open.isSetCover hδ1
    have hmono : katokOpenCoverLowerEntropy (ν : Measure X) em (𝒰 : Set (Set X)) δ ≤
        katokLowerScaleEntropy (ν : Measure X) em (ε / 8) δ := by
      rw [katokOpenCoverLowerEntropy_def, katokLowerScaleEntropy_def]
      refine EReal.toENNReal_le_toENNReal (expGrowthInf_eventually_monotone ?_)
      filter_upwards [eventually_ge_atTop 1] with n _
      exact ENat.toENNReal_mono (katokOpenCoverMincard_le_katokBallMincard _ em n hleb8 δ)
    exact hcoe_em ▸ hcov_low.trans hmono
  -- Step 4: Use `exists_finset_convex_comb_ergodic_openCoverMeasureEntropy_le` to bound
  -- `ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰)` by the supremum over ergodic `ν`!
  refine hstep1.trans (ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_)
  let η : ℝ := (η_nn : ℝ)
  have hη : 0 < η := NNReal.coe_pos.mpr hη_pos
  obtain ⟨j, w, νs, hw_pos, hw_sum, hν_erg, hcomb_le, _⟩ :=
    hμ.exists_finset_convex_comb_ergodic_openCoverMeasureEntropy_le (φ := fun _ : X ↦ (0 : ℝ))
      h𝒰_fin h𝒰_open continuous_const hη
  have hj_ne : (Finset.univ : Finset (Fin j)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw_sum
  -- Pick `i₀` maximizing `openCoverMeasureEntropy e (νs i) 𝒰` on `Fin j`:
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun i : Fin j ↦ openCoverMeasureEntropy e (νs i : Measure X) (𝒰 : Set (Set X))) hj_ne
  have hsum_le_i₀ :
      (∑ i : Fin j, w i * openCoverMeasureEntropy e (νs i : Measure X) (𝒰 : Set (Set X))) ≤
        openCoverMeasureEntropy e (νs i₀ : Measure X) (𝒰 : Set (Set X)) := by
    calc ∑ i : Fin j, w i * openCoverMeasureEntropy e (νs i : Measure X) (𝒰 : Set (Set X))
        ≤ ∑ i : Fin j, w i * openCoverMeasureEntropy e (νs i₀ : Measure X) (𝒰 : Set (Set X)) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hi₀_max i hi) (hw_pos i).le
      _ = openCoverMeasureEntropy e (νs i₀ : Measure X) (𝒰 : Set (Set X)) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
  have hμ_le_i₀ : openCoverMeasureEntropy e μ (𝒰 : Set (Set X)) ≤
      openCoverMeasureEntropy e (νs i₀ : Measure X) (𝒰 : Set (Set X)) + η :=
    hcomb_le.trans (add_le_add_left hsum_le_i₀ η)
  calc ENNReal.ofReal (openCoverMeasureEntropy e μ (𝒰 : Set (Set X)))
      ≤ ENNReal.ofReal
          (openCoverMeasureEntropy e (νs i₀ : Measure X) (𝒰 : Set (Set X)) + η) :=
        ENNReal.ofReal_le_ofReal hμ_le_i₀
    _ = ENNReal.ofReal (openCoverMeasureEntropy e (νs i₀ : Measure X) (𝒰 : Set (Set X))) +
          ENNReal.ofReal η :=
        ENNReal.ofReal_add (openCoverMeasureEntropy_nonneg _ _ _) hη.le
    _ ≤ katokLowerScaleEntropy (νs i₀ : Measure X) e (ε / 8) δ + η_nn := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add (hshapira (νs i₀) (hν_erg i₀)) le_rfl
    _ ≤ (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
          katokLowerScaleEntropy (ν : Measure X) e (ε / 8) δ) + η_nn :=
        add_le_add (le_iSup₂ (f := fun (ν : ProbabilityMeasure X)
          (_ : Ergodic e (ν : Measure X)) ↦ katokLowerScaleEntropy (ν : Measure X) e (ε / 8) δ)
          (νs i₀) (hν_erg i₀)) le_rfl

/-- Supremum version of `Dynamics.smallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy`:
for any homeomorphism `e : X ≃ₜ X` on a compact Borel metric space, `ε > 0`, and `δ < 1`,
`supSmallDiamPartitionEntropy e ε ≤
  ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e ν), katokLowerScaleEntropy ν e (ε / 8) δ`. -/
theorem supSmallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ1 : δ < 1) :
    supSmallDiamPartitionEntropy e ε ≤
      ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
        katokLowerScaleEntropy (ν : Measure X) e (ε / 8) δ :=
  iSup₂_le fun _ hμ ↦
    smallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy e hμ hε hδ1

/-- Ergodic Katok upper scale entropy is bounded above by `scaleEntropySpan` whenever `0 < δ`. -/
theorem sup_ergodic_katokUpperScaleEntropy_le_scaleEntropySpan
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (f : X → X) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) :
    (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic f (ν : Measure X)),
      katokUpperScaleEntropy (ν : Measure X) f ε δ) ≤
      scaleEntropySpan f Set.univ ε :=
  iSup₂_le fun ν _ ↦ katokUpperScaleEntropy_le_scaleEntropySpan (ν : Measure X) f ε hδ0

/-- Unconditional Katok upper variational bound for upper metric mean dimension (arbitrary map `f`
and `0 < δ`). -/
theorem limsup_sup_ergodic_katokUpperScaleEntropy_le_upperMetricMeanDim
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (f : X → X)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) :
    limsup (fun ε : ℝ ↦
      (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic f (ν : Measure X)),
        katokUpperScaleEntropy (ν : Measure X) f ε δ) / ENNReal.ofReal (-Real.log ε))
      (𝓝[>] 0) ≤ upperMetricMeanDim f Set.univ := by
  rw [upperMetricMeanDim_def]
  exact limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
    (sup_ergodic_katokUpperScaleEntropy_le_scaleEntropySpan f ε hδ0) _)

/-- Unconditional Katok upper variational bound for lower metric mean dimension (arbitrary map `f`
and `0 < δ`). -/
theorem liminf_sup_ergodic_katokUpperScaleEntropy_le_lowerMetricMeanDim
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (f : X → X)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) :
    liminf (fun ε : ℝ ↦
      (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic f (ν : Measure X)),
        katokUpperScaleEntropy (ν : Measure X) f ε δ) / ENNReal.ofReal (-Real.log ε))
      (𝓝[>] 0) ≤ lowerMetricMeanDim f Set.univ := by
  rw [lowerMetricMeanDim_def]
  exact liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
    (sup_ergodic_katokUpperScaleEntropy_le_scaleEntropySpan f ε hδ0) _)

/-- Scale-wise upper bound closing the Gutman–Śpiewak sandwich for homeomorphisms:
for any homeomorphism `e : X ≃ₜ X` on a compact Borel metric space and `ε > 0`,
`supSmallDiamPartitionEntropy e ε ≤ scaleEntropySpan e Set.univ (ε / 8)`. -/
theorem supSmallDiamPartitionEntropy_le_scaleEntropySpan
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) {ε : ℝ} (hε : 0 < ε) :
    supSmallDiamPartitionEntropy e ε ≤ scaleEntropySpan e Set.univ (ε / 8) := by
  have hδ0 : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  calc supSmallDiamPartitionEntropy e ε
      ≤ ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
          katokLowerScaleEntropy (ν : Measure X) e (ε / 8) (1 / 2) :=
        supSmallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy e hε hδ1
    _ ≤ ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
          katokUpperScaleEntropy (ν : Measure X) e (ε / 8) (1 / 2) :=
        iSup₂_mono fun ν _ ↦ katokLowerScaleEntropy_le_upper (ν : Measure X) e (ε / 8) (1 / 2)
    _ ≤ scaleEntropySpan e Set.univ (ε / 8) :=
        sup_ergodic_katokUpperScaleEntropy_le_scaleEntropySpan e (ε / 8) hδ0

end ScaleSandwich

/-! ## Section 3: Variational Principles for Upper and Lower Metric Mean Dimension -/

section VariationalPrinciples

/-- **Gutman–Śpiewak Variational Principle for Upper Metric Mean Dimension**:
on a compact Borel metric space `X`, for every homeomorphism `e : X ≃ₜ X`,
`upperMetricMeanDim e Set.univ =
  limsup_{ε → 0⁺} supSmallDiamPartitionEntropy e ε / ENNReal.ofReal (-Real.log ε)`. -/
theorem upperMetricMeanDim_eq_limsup_supSmallDiamPartitionEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ X) :
    upperMetricMeanDim e Set.univ =
      limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [supSmallDiamPartitionEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, upperMetricMeanDim_empty, limsup_const]
  refine le_antisymm
    (upperMetricMeanDim_le_limsup_supSmallDiamPartitionEntropy e.continuous) ?_
  have hle : limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / negLogENNVar ε) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ scaleEntropySpan e Set.univ ((1 / 8 : ℝ) * ε) / negLogENNVar ε)
        (𝓝[>] 0) := by
    refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa [one_div, inv_mul_eq_div] using
      ENNReal.div_le_div_right (supSmallDiamPartitionEntropy_le_scaleEntropySpan e hε) _
  exact hle.trans_eq
    ((limsup_div_negLog_comp_mul_var (scaleEntropySpan e Set.univ) (by norm_num)).trans
      (upperMetricMeanDim_def e Set.univ).symm)

/-- **Shi–Shapira Ergodic Katok Lower Variational Principle for Upper Metric Mean Dimension**:
on a compact Borel metric space `X`, for every homeomorphism `e : X ≃ₜ X` and every `0 < δ < 1`,
`upperMetricMeanDim e Set.univ =
  limsup_{ε → 0⁺} (⨆_{ν ergodic} katokLowerScaleEntropy ν e ε δ) / (-log ε)`. -/
theorem upperMetricMeanDim_eq_limsup_sup_ergodic_katokLowerScaleEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ X) {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    upperMetricMeanDim e Set.univ =
      limsup (fun ε : ℝ ↦
        (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
          katokLowerScaleEntropy (ν : Measure X) e ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokLowerScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, upperMetricMeanDim_empty, limsup_const]
  let KL : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
      katokLowerScaleEntropy (ν : Measure X) e ε δ
  let KU : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
      katokUpperScaleEntropy (ν : Measure X) e ε δ
  refine le_antisymm ?_ ?_
  · rw [upperMetricMeanDim_eq_limsup_supSmallDiamPartitionEntropy e]
    have hle : limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / negLogENNVar ε) (𝓝[>] 0) ≤
        limsup (fun ε : ℝ ↦ KL ((1 / 8 : ℝ) * ε) / negLogENNVar ε) (𝓝[>] 0) := by
      refine limsup_le_limsup ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simpa [KL, one_div, inv_mul_eq_div] using ENNReal.div_le_div_right
        (supSmallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy e hε hδ1) _
    exact hle.trans_eq (limsup_div_negLog_comp_mul_var KL (by norm_num))
  · refine (limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)).trans
      (limsup_sup_ergodic_katokUpperScaleEntropy_le_upperMetricMeanDim e hδ0)
    exact (iSup₂_mono fun ν _ ↦ katokLowerScaleEntropy_le_upper (ν : Measure X) e ε δ : KL ε ≤ KU ε)

/-- **Shi–Shapira Ergodic Katok Upper Variational Principle for Upper Metric Mean Dimension**:
on a compact Borel metric space `X`, for every homeomorphism `e : X ≃ₜ X` and every `0 < δ < 1`,
`upperMetricMeanDim e Set.univ =
  limsup_{ε → 0⁺} (⨆_{ν ergodic} katokUpperScaleEntropy ν e ε δ) / (-log ε)`. -/
theorem upperMetricMeanDim_eq_limsup_sup_ergodic_katokUpperScaleEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ X) {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    upperMetricMeanDim e Set.univ =
      limsup (fun ε : ℝ ↦
        (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
          katokUpperScaleEntropy (ν : Measure X) e ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokUpperScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, upperMetricMeanDim_empty, limsup_const]
  refine le_antisymm ?_ (limsup_sup_ergodic_katokUpperScaleEntropy_le_upperMetricMeanDim e hδ0)
  rw [upperMetricMeanDim_eq_limsup_sup_ergodic_katokLowerScaleEntropy e hδ0 hδ1]
  refine limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)
  exact iSup₂_mono fun ν _ ↦ katokLowerScaleEntropy_le_upper (ν : Measure X) e ε δ

/-- **Gutman–Śpiewak Variational Principle for Lower Metric Mean Dimension**:
on a compact Borel metric space `X`, for every homeomorphism `e : X ≃ₜ X`,
`lowerMetricMeanDim e Set.univ =
  liminf_{ε → 0⁺} supSmallDiamPartitionEntropy e ε / ENNReal.ofReal (-Real.log ε)`. -/
theorem lowerMetricMeanDim_eq_liminf_supSmallDiamPartitionEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ X) :
    lowerMetricMeanDim e Set.univ =
      liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [supSmallDiamPartitionEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, lowerMetricMeanDim_empty, liminf_const]
  refine le_antisymm
    (lowerMetricMeanDim_le_liminf_supSmallDiamPartitionEntropy e.continuous) ?_
  have hle : liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / negLogENNVar ε) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ scaleEntropySpan e Set.univ ((1 / 8 : ℝ) * ε) / negLogENNVar ε)
        (𝓝[>] 0) := by
    refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa [one_div, inv_mul_eq_div] using
      ENNReal.div_le_div_right (supSmallDiamPartitionEntropy_le_scaleEntropySpan e hε) _
  exact hle.trans_eq
    ((liminf_div_negLog_comp_mul_var (scaleEntropySpan e Set.univ) (by norm_num)).trans
      (lowerMetricMeanDim_def e Set.univ).symm)

/-- **Shi–Shapira Ergodic Katok Lower Variational Principle for Lower Metric Mean Dimension**:
on a compact Borel metric space `X`, for every homeomorphism `e : X ≃ₜ X` and every `0 < δ < 1`,
`lowerMetricMeanDim e Set.univ =
  liminf_{ε → 0⁺} (⨆_{ν ergodic} katokLowerScaleEntropy ν e ε δ) / (-log ε)`. -/
theorem lowerMetricMeanDim_eq_liminf_sup_ergodic_katokLowerScaleEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ X) {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    lowerMetricMeanDim e Set.univ =
      liminf (fun ε : ℝ ↦
        (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
          katokLowerScaleEntropy (ν : Measure X) e ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokLowerScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, lowerMetricMeanDim_empty, liminf_const]
  let KL : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
      katokLowerScaleEntropy (ν : Measure X) e ε δ
  let KU : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
      katokUpperScaleEntropy (ν : Measure X) e ε δ
  refine le_antisymm ?_ ?_
  · rw [lowerMetricMeanDim_eq_liminf_supSmallDiamPartitionEntropy e]
    have hle : liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / negLogENNVar ε) (𝓝[>] 0) ≤
        liminf (fun ε : ℝ ↦ KL ((1 / 8 : ℝ) * ε) / negLogENNVar ε) (𝓝[>] 0) := by
      refine liminf_le_liminf ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simpa [KL, one_div, inv_mul_eq_div] using ENNReal.div_le_div_right
        (supSmallDiamPartitionEntropy_le_sup_ergodic_katokLowerScaleEntropy e hε hδ1) _
    exact hle.trans_eq (liminf_div_negLog_comp_mul_var KL (by norm_num))
  · refine (liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)).trans
      (liminf_sup_ergodic_katokUpperScaleEntropy_le_lowerMetricMeanDim e hδ0)
    exact (iSup₂_mono fun ν _ ↦ katokLowerScaleEntropy_le_upper (ν : Measure X) e ε δ : KL ε ≤ KU ε)

/-- **Shi–Shapira Ergodic Katok Upper Variational Principle for Lower Metric Mean Dimension**:
on a compact Borel metric space `X`, for every homeomorphism `e : X ≃ₜ X` and every `0 < δ < 1`,
`lowerMetricMeanDim e Set.univ =
  liminf_{ε → 0⁺} (⨆_{ν ergodic} katokUpperScaleEntropy ν e ε δ) / (-log ε)`. -/
theorem lowerMetricMeanDim_eq_liminf_sup_ergodic_katokUpperScaleEntropy
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ X) {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    lowerMetricMeanDim e Set.univ =
      liminf (fun ε : ℝ ↦
        (⨆ (ν : ProbabilityMeasure X) (_ : Ergodic e (ν : Measure X)),
          katokUpperScaleEntropy (ν : Measure X) e ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokUpperScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, lowerMetricMeanDim_empty, liminf_const]
  refine le_antisymm ?_ (liminf_sup_ergodic_katokUpperScaleEntropy_le_lowerMetricMeanDim e hδ0)
  rw [lowerMetricMeanDim_eq_liminf_sup_ergodic_katokLowerScaleEntropy e hδ0 hδ1]
  refine liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)
  exact iSup₂_mono fun ν _ ↦ katokLowerScaleEntropy_le_upper (ν : Measure X) e ε δ

/-- **Misiurewicz–Romagnoli Fixed-Scale Lower Bound** (for all continuous, not necessarily
invertible self-maps `f : X → X`): on a compact nonempty Borel metric space `X`, for any `ε > 0`,
`r < ε`, and any finite measurable cover `𝒰` of `Set.univ` whose members are bounded of diameter at
most `r`, there exists an `f`-invariant Borel probability measure `ν` satisfying
`scaleEntropySep f Set.univ ε ≤ ENNReal.ofReal (romagnoliOpenCoverEntropy f ν 𝒰)`. -/
theorem exists_measurePreserving_romagnoliOpenCoverEntropy_ge_scaleEntropySep
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {ε r : ℝ} (hε : 0 < ε) (hr : r < ε) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    (h𝒰_diam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ r) :
    ∃ ν : ProbabilityMeasure X,
      MeasurePreserving f (ν : Measure X) (ν : Measure X) ∧
      scaleEntropySep f Set.univ ε ≤
        ENNReal.ofReal (romagnoliOpenCoverEntropy f (ν : Measure X) 𝒰) := by
  obtain ⟨ν, hν_mp, _, hpart⟩ :=
    exists_measurePreserving_smallDiamPartitionEntropy_ge_scaleEntropySep hf hε
  refine ⟨ν, hν_mp, ?_⟩
  have hsep_lt_top : scaleEntropySep f Set.univ ε < ⊤ := by
    have hhalf_mem : metricEntourage (X := X) (ε / 2) ∈ 𝓤 X :=
      Metric.mem_uniformity_dist.mpr ⟨ε / 2, half_pos hε, fun {_ _} h ↦ h⟩
    rw [scaleEntropySep_def]
    refine lt_top_iff_ne_top.mpr (EReal.toENNReal_ne_top_iff.mpr <| ne_of_lt ?_)
    refine (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_).trans_lt
      (coverEntropyEntourage_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ f _)
        hhalf_mem)
    exact (metricSepMaxcard_le_netMaxcard_half f Set.univ n hε).trans
      (netMaxcard_le_coverMincard f Set.univ n)
  set β : ℝ := (scaleEntropySep f Set.univ ε).toReal
  have hβ_eq : ENNReal.ofReal β = scaleEntropySep f Set.univ ε :=
    ENNReal.ofReal_toReal hsep_lt_top.ne
  rw [← hβ_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hstat_ge : ∀ q : ℕ, 1 ≤ q →
      β ≤ openCoverStaticEntropy (ν : Measure X) (dynSetCover f 𝒰 q) / (q : ℝ) := by
    intro q hq
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [le_div_iff₀ hq_pos]
    have hUq_fin := dynSetCover_finite (f := f) h𝒰_fin q
    have hUq_meas := dynSetCover_measurable hf.measurable h𝒰_meas q
    have hUq_cov : IsSetCover Set.univ (dynSetCover f 𝒰 q) :=
      h𝒰_cov.dynSetCover_univ (T := f) Set.univ q
    obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card hUq_fin hUq_meas hUq_cov
    rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ_meas, href, hEq⟩ ↦ hEq ▸ ?_
    have hξ_bowen : ∀ C ∈ ξ.parts, ∀ x ∈ C, ∀ y ∈ C, bowenDist f q x y ≤ r := by
      intro C hC x hx y hy
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
      obtain ⟨E, hE, hCE⟩ := href C (Finset.mem_coe.mpr hC)
      obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
      rw [bowenDist_succ, Finset.sup'_le_iff]
      intro k _
      have hxk : f^[k.val] x ∈ A k := Set.mem_iInter.mp (hCE hx) k
      have hyk : f^[k.val] y ∈ A k := Set.mem_iInter.mp (hCE hy) k
      exact (Metric.dist_le_diam_of_mem (h𝒰_diam (A k) (hA k)).1 hxk hyk).trans
        (h𝒰_diam (A k) (hA k)).2
    have hle_enn := hpart hq hr hξ_meas hξ_bowen
    rw [← hβ_eq] at hle_enn
    have hdiv_nonneg : 0 ≤ partitionEntropy (ν : Measure X) ξ / (q : ℝ) :=
      div_nonneg (partitionEntropy_nonneg ξ) hq_pos.le
    exact (le_div_iff₀ hq_pos).mp ((ENNReal.ofReal_le_ofReal_iff hdiv_nonneg).mp hle_enn)
  exact ge_of_tendsto (hν_mp.tendsto_openCoverStaticEntropy_div h𝒰_fin h𝒰_meas h𝒰_cov)
    ((eventually_ge_atTop 1).mono hstat_ge)

/-- **Unconditional Non-Invertible Fixed-Scale Katok Lower Bound**: on a compact Borel metric
space `X`, for every continuous self-map `f : X → X`, every `ε > 0`, and every `δ < 1`,
`scaleEntropySep f Set.univ ε ≤
  ⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f μ), katokLowerScaleEntropy μ f (ε / 8) δ`. -/
theorem scaleEntropySep_le_sup_ergodic_katokLowerScaleEntropy_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ1 : δ < 1) :
    scaleEntropySep f Set.univ ε ≤
      ⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
        katokLowerScaleEntropy (μ : Measure X) f (ε / 8) δ := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · rw [Set.univ_eq_empty_iff.mpr hEmpty, scaleEntropySep_empty]
    exact zero_le
  obtain ⟨𝒰, h𝒰_open, h𝒰_diam, h𝒰_leb⟩ :=
    exists_finset_openCover_univ_diam_le_lebesgue_ge (X := X) (half_pos hε)
  have h𝒰_fin : (𝒰 : Set (Set X)).Finite := 𝒰.finite_toSet
  have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set X)), MeasurableSet U :=
    fun U hU ↦ (h𝒰_open.isOpen hU).measurableSet
  have hleb8 : ∀ x : X, ∃ U ∈ (𝒰 : Set (Set X)), Metric.ball x (ε / 8) ⊆ U := fun x ↦ by
    simpa [show (ε / 2) / 4 = ε / 8 by ring] using h𝒰_leb x
  obtain ⟨ν, hν_mp, hsep_le⟩ :=
    exists_measurePreserving_romagnoliOpenCoverEntropy_ge_scaleEntropySep hf hε (half_lt_self hε)
      h𝒰_fin h𝒰_meas h𝒰_open.isSetCover h𝒰_diam
  refine hsep_le.trans (ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_)
  let η : ℝ := (η_nn : ℝ)
  have hη : 0 < η := NNReal.coe_pos.mpr hη_pos
  obtain ⟨j, w, μs, hw_pos, hw_sum, hμ_erg, hcomb_le, _⟩ :=
    hν_mp.exists_finset_convex_comb_ergodic_romagnoliOpenCoverEntropy_le (φ := fun _ : X ↦ (0 : ℝ))
      h𝒰_fin h𝒰_open continuous_const hη
  have hj_ne : (Finset.univ : Finset (Fin j)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw_sum
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun i : Fin j ↦ romagnoliOpenCoverEntropy f (μs i : Measure X) (𝒰 : Set (Set X))) hj_ne
  have hsum_le_i₀ :
      (∑ i : Fin j, w i * romagnoliOpenCoverEntropy f (μs i : Measure X) (𝒰 : Set (Set X))) ≤
        romagnoliOpenCoverEntropy f (μs i₀ : Measure X) (𝒰 : Set (Set X)) := by
    calc ∑ i : Fin j, w i * romagnoliOpenCoverEntropy f (μs i : Measure X) (𝒰 : Set (Set X))
        ≤ ∑ i : Fin j, w i * romagnoliOpenCoverEntropy f (μs i₀ : Measure X) (𝒰 : Set (Set X)) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hi₀_max i hi) (hw_pos i).le
      _ = romagnoliOpenCoverEntropy f (μs i₀ : Measure X) (𝒰 : Set (Set X)) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
  have hdiam_pt : ∀ U ∈ (𝒰 : Set (Set X)), ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε / 2 :=
    fun U hU x hx y hy ↦ (Metric.dist_le_diam_of_mem (h𝒰_diam U hU).1 hx hy).trans (h𝒰_diam U hU).2
  have hrom_i₀_le :
      ENNReal.ofReal (romagnoliOpenCoverEntropy f (μs i₀ : Measure X) (𝒰 : Set (Set X))) ≤
        katokLowerScaleEntropy (μs i₀ : Measure X) f (ε / 8) δ := by
    rcases eq_zero_or_pos δ with rfl | hδ0
    · have hhalf_lt : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
      exact (katokUpperScaleEntropy_le_romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy
        (hμ_erg i₀) h𝒰_fin h𝒰_meas h𝒰_open.isSetCover (half_pos hε).le (half_lt_self hε)
        hdiam_pt hleb8 (by norm_num : (0 : ℝ≥0∞) < 1 / 2) hhalf_lt).2.trans
        (katokLowerScaleEntropy_anti_delta _ f (ε / 8) zero_le)
    · exact (katokUpperScaleEntropy_le_romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy
        (hμ_erg i₀) h𝒰_fin h𝒰_meas h𝒰_open.isSetCover (half_pos hε).le (half_lt_self hε)
        hdiam_pt hleb8 hδ0 hδ1).2
  calc ENNReal.ofReal (romagnoliOpenCoverEntropy f (ν : Measure X) (𝒰 : Set (Set X)))
      ≤ ENNReal.ofReal
          (romagnoliOpenCoverEntropy f (μs i₀ : Measure X) (𝒰 : Set (Set X)) + η) :=
        ENNReal.ofReal_le_ofReal (hcomb_le.trans (add_le_add_left hsum_le_i₀ η))
    _ = ENNReal.ofReal (romagnoliOpenCoverEntropy f (μs i₀ : Measure X) (𝒰 : Set (Set X))) +
          ENNReal.ofReal η :=
        ENNReal.ofReal_add (romagnoliOpenCoverEntropy_nonneg _ _ _) hη.le
    _ ≤ katokLowerScaleEntropy (μs i₀ : Measure X) f (ε / 8) δ + η_nn := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add hrom_i₀_le le_rfl
    _ ≤ (⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
          katokLowerScaleEntropy (μ : Measure X) f (ε / 8) δ) + η_nn :=
        add_le_add (le_iSup₂ (f := fun (μ : ProbabilityMeasure X)
          (_ : Ergodic f (μ : Measure X)) ↦ katokLowerScaleEntropy (μ : Measure X) f (ε / 8) δ)
          (μs i₀) (hμ_erg i₀)) le_rfl

/-- **Unconditional Non-Invertible Shi–Katok Lower Variational Principle for Upper Metric Mean
Dimension**: on a compact Borel metric space `X`, for **every continuous** (not necessarily
invertible) map `f : X → X` and every `0 < δ < 1`,
`upperMetricMeanDim f Set.univ =
  limsup_{ε → 0⁺} (⨆_{μ ergodic} katokLowerScaleEntropy μ f ε δ) / (-log ε)`. -/
theorem upperMetricMeanDim_eq_limsup_sup_ergodic_katokLowerScaleEntropy_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    upperMetricMeanDim f Set.univ =
      limsup (fun ε : ℝ ↦
        (⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
          katokLowerScaleEntropy (μ : Measure X) f ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokLowerScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, upperMetricMeanDim_empty, limsup_const]
  let KL : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
      katokLowerScaleEntropy (μ : Measure X) f ε δ
  let KU : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
      katokUpperScaleEntropy (μ : Measure X) f ε δ
  refine le_antisymm ?_ ?_
  · rw [upperMetricMeanDim_eq_limsup_sep]
    have hle : limsup (fun ε : ℝ ↦ scaleEntropySep f Set.univ ε / negLogENNVar ε) (𝓝[>] 0) ≤
        limsup (fun ε : ℝ ↦ KL ((1 / 8 : ℝ) * ε) / negLogENNVar ε) (𝓝[>] 0) := by
      refine limsup_le_limsup ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simpa [KL, one_div, inv_mul_eq_div] using ENNReal.div_le_div_right
        (scaleEntropySep_le_sup_ergodic_katokLowerScaleEntropy_continuous hf hε hδ1) _
    exact hle.trans_eq (limsup_div_negLog_comp_mul_var KL (by norm_num))
  · refine (limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)).trans
      (limsup_sup_ergodic_katokUpperScaleEntropy_le_upperMetricMeanDim f hδ0)
    exact (iSup₂_mono fun μ _ ↦ katokLowerScaleEntropy_le_upper (μ : Measure X) f ε δ : KL ε ≤ KU ε)

/-- **Unconditional Non-Invertible Shi–Katok Upper Variational Principle for Upper Metric Mean
Dimension**: on a compact Borel metric space `X`, for **every continuous** (not necessarily
invertible) map `f : X → X` and every `0 < δ < 1`,
`upperMetricMeanDim f Set.univ =
  limsup_{ε → 0⁺} (⨆_{μ ergodic} katokUpperScaleEntropy μ f ε δ) / (-log ε)`. -/
theorem upperMetricMeanDim_eq_limsup_sup_ergodic_katokUpperScaleEntropy_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    upperMetricMeanDim f Set.univ =
      limsup (fun ε : ℝ ↦
        (⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
          katokUpperScaleEntropy (μ : Measure X) f ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokUpperScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, upperMetricMeanDim_empty, limsup_const]
  refine le_antisymm ?_ (limsup_sup_ergodic_katokUpperScaleEntropy_le_upperMetricMeanDim f hδ0)
  rw [upperMetricMeanDim_eq_limsup_sup_ergodic_katokLowerScaleEntropy_continuous hf hδ0 hδ1]
  refine limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)
  exact iSup₂_mono fun μ _ ↦ katokLowerScaleEntropy_le_upper (μ : Measure X) f ε δ

/-- **Unconditional Non-Invertible Shi–Katok Lower Variational Principle for Lower Metric Mean
Dimension**: on a compact Borel metric space `X`, for **every continuous** (not necessarily
invertible) map `f : X → X` and every `0 < δ < 1`,
`lowerMetricMeanDim f Set.univ =
  liminf_{ε → 0⁺} (⨆_{μ ergodic} katokLowerScaleEntropy μ f ε δ) / (-log ε)`. -/
theorem lowerMetricMeanDim_eq_liminf_sup_ergodic_katokLowerScaleEntropy_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    lowerMetricMeanDim f Set.univ =
      liminf (fun ε : ℝ ↦
        (⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
          katokLowerScaleEntropy (μ : Measure X) f ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokLowerScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, lowerMetricMeanDim_empty, liminf_const]
  let KL : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
      katokLowerScaleEntropy (μ : Measure X) f ε δ
  let KU : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
      katokUpperScaleEntropy (μ : Measure X) f ε δ
  refine le_antisymm ?_ ?_
  · rw [lowerMetricMeanDim_eq_liminf_sep]
    have hle : liminf (fun ε : ℝ ↦ scaleEntropySep f Set.univ ε / negLogENNVar ε) (𝓝[>] 0) ≤
        liminf (fun ε : ℝ ↦ KL ((1 / 8 : ℝ) * ε) / negLogENNVar ε) (𝓝[>] 0) := by
      refine liminf_le_liminf ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simpa [KL, one_div, inv_mul_eq_div] using ENNReal.div_le_div_right
        (scaleEntropySep_le_sup_ergodic_katokLowerScaleEntropy_continuous hf hε hδ1) _
    exact hle.trans_eq (liminf_div_negLog_comp_mul_var KL (by norm_num))
  · refine (liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)).trans
      (liminf_sup_ergodic_katokUpperScaleEntropy_le_lowerMetricMeanDim f hδ0)
    exact (iSup₂_mono fun μ _ ↦ katokLowerScaleEntropy_le_upper (μ : Measure X) f ε δ : KL ε ≤ KU ε)

/-- **Unconditional Non-Invertible Shi–Katok Upper Variational Principle for Lower Metric Mean
Dimension**: on a compact Borel metric space `X`, for **every continuous** (not necessarily
invertible) map `f : X → X` and every `0 < δ < 1`,
`lowerMetricMeanDim f Set.univ =
  liminf_{ε → 0⁺} (⨆_{μ ergodic} katokUpperScaleEntropy μ f ε δ) / (-log ε)`. -/
theorem lowerMetricMeanDim_eq_liminf_sup_ergodic_katokUpperScaleEntropy_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    lowerMetricMeanDim f Set.univ =
      liminf (fun ε : ℝ ↦
        (⨆ (μ : ProbabilityMeasure X) (_ : Ergodic f (μ : Measure X)),
          katokUpperScaleEntropy (μ : Measure X) f ε δ) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · simp_rw [sup_ergodic_katokUpperScaleEntropy_of_isEmpty, ENNReal.zero_div,
      Set.univ_eq_empty_iff.mpr hEmpty, lowerMetricMeanDim_empty, liminf_const]
  refine le_antisymm ?_ (liminf_sup_ergodic_katokUpperScaleEntropy_le_lowerMetricMeanDim f hδ0)
  rw [lowerMetricMeanDim_eq_liminf_sup_ergodic_katokLowerScaleEntropy_continuous hf hδ0 hδ1]
  refine liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)
  exact iSup₂_mono fun μ _ ↦ katokLowerScaleEntropy_le_upper (μ : Measure X) f ε δ

end VariationalPrinciples

/-! ## Section 4: Exact Full-Shift Evaluations and `[Nontrivial]` Witnesses -/

section Witnesses

/-- Bundled homeomorphism for the two-sided full shift `Dynamics.twoSidedShift K` on `ℤ → K`
equipped with `Pi.topologicalSpace` (and hence also under `Dynamics.shiftWeightedMetricSpace K`). -/
noncomputable def twoSidedShiftHomeomorph (K : Type*) [TopologicalSpace K] :
    (ℤ → K) ≃ₜ (ℤ → K) where
  toFun := twoSidedShift K
  invFun x i := x (i - 1)
  left_inv x := funext fun i ↦ by simp [twoSidedShift_apply]
  right_inv x := funext fun i ↦ by simp [twoSidedShift_apply]
  continuous_toFun := (twoSidedShift K).continuous
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (i - 1)

/-- Coercion of `Dynamics.twoSidedShiftHomeomorph K` is definitionally
`Dynamics.twoSidedShift K`. -/
@[simp, grind =]
lemma coe_twoSidedShiftHomeomorph (K : Type*) [TopologicalSpace K] :
    (twoSidedShiftHomeomorph K : (ℤ → K) → (ℤ → K)) = twoSidedShift K := rfl

/-- The two-sided full shift on `[0, 1] = Set.Icc (0 : ℝ) 1` equipped with the dyadically weighted
product metric `Dynamics.shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)` has upper metric mean
dimension equal to `1`. -/
theorem upperMetricMeanDim_twoSidedShift_icc_weighted_eq_one :
    @upperMetricMeanDim (ℤ → Set.Icc (0 : ℝ) 1)
      (shiftWeightedPseudoMetricSpace (Set.Icc (0 : ℝ) 1))
      (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
  rw [upperMetricMeanDim_twoSidedShift_weighted]
  have hiso : Isometry ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) := fun _ _ ↦ rfl
  have h1 := (hiso.biLipschitzWith.biLipschitzOnWith (s := Set.univ)).upperBoxDim_image
  rw [Set.image_univ, Subtype.range_coe, Metric.upperBoxDim_Icc_zero_one] at h1
  exact h1.symm

/-- The two-sided full shift on `[0, 1] = Set.Icc (0 : ℝ) 1` equipped with the dyadically weighted
product metric `Dynamics.shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)` has lower metric mean
dimension equal to `1`. -/
theorem lowerMetricMeanDim_twoSidedShift_icc_weighted_eq_one :
    @lowerMetricMeanDim (ℤ → Set.Icc (0 : ℝ) 1)
      (shiftWeightedPseudoMetricSpace (Set.Icc (0 : ℝ) 1))
      (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
  let _ : MetricSpace (ℤ → Set.Icc (0 : ℝ) 1) := shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)
  change lowerMetricMeanDim (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ = 1
  refine le_antisymm
    ((lowerMetricMeanDim_le_upperMetricMeanDim _ _).trans_eq
      upperMetricMeanDim_twoSidedShift_icc_weighted_eq_one) ?_
  rw [lowerMetricMeanDim_eq_liminf_sep]
  have hk₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let k₀ : Set.Icc (0 : ℝ) 1 := ⟨0, hk₀⟩
  have hsep_lb : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ENNReal.ofReal (Real.log ((2 * ε)⁻¹)) ≤
        scaleEntropySep (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ ε := by
    intro ε hε hε_half
    let M : ℕ := ⌊(2 * ε)⁻¹⌋₊
    have hinv_gt_one : 1 < (2 * ε)⁻¹ := one_lt_inv_iff₀.mpr ⟨by positivity, by linarith⟩
    have hM_pos : 0 < M := Nat.floor_pos.mpr hinv_gt_one.le
    have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hM_le : (M : ℝ) ≤ (2 * ε)⁻¹ := Nat.floor_le (by positivity)
    have hstep_gt : ε < 1 / (M : ℝ) := by
      have h2ε_le : 2 * ε ≤ 1 / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos_r]
        have hmul := mul_le_mul_of_nonneg_left hM_le (by positivity : (0 : ℝ) ≤ 2 * ε)
        rwa [mul_inv_cancel₀ (by positivity : (2 * ε : ℝ) ≠ 0)] at hmul
      linarith
    let pt : Fin (M + 1) → Set.Icc (0 : ℝ) 1 := fun r ↦
      ⟨(r.val : ℝ) / (M : ℝ),
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ r.isLt) hM_pos_r.le⟩⟩
    have hcard_sep : ∀ n : ℕ, 1 ≤ n →
        (((M + 1) ^ n : ℕ) : ℕ∞) ≤
          metricSepMaxcard (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ n ε := fun n _ ↦ by
      classical
      let embed : (Fin n → Fin (M + 1)) → (ℤ → Set.Icc (0 : ℝ) 1) := fun w i ↦
        if hi : 0 ≤ i ∧ i < (n : ℤ) then pt (w ⟨i.toNat, by omega⟩) else k₀
      have hinj : Function.Injective embed := fun w₁ w₂ heq ↦ by
        funext j
        have h := congrFun heq (j.val : ℤ)
        have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
        simp only [embed, dite_eq_left hcond] at h
        have hval : ((w₁ j).val : ℝ) / (M : ℝ) = ((w₂ j).val : ℝ) / (M : ℝ) :=
          congrArg Subtype.val h
        have hnat : (w₁ j).val = (w₂ j).val := by
          exact_mod_cast (div_left_inj₀ hM_pos_r.ne').mp hval
        exact Fin.ext hnat
      let S : Finset (ℤ → Set.Icc (0 : ℝ) 1) :=
        (Finset.univ : Finset (Fin n → Fin (M + 1))).image embed
      have hS_sep : IsMetricSeparated (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ n ε
          (S : Set (ℤ → Set.Icc (0 : ℝ) 1)) := by
        refine ⟨subset_univ _, fun x hx y hy hxy ↦ ?_⟩
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg embed h))
        refine ⟨j.val, j.isLt, ?_⟩
        have hcoord := div_two_pow_le_shiftWeightedDist
          ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.val] (embed w₁))
          ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.val] (embed w₂)) 0
        have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
        have he1 : ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.val] (embed w₁)) 0 = pt (w₁ j) := by
          rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
        have he2 : ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.val] (embed w₂)) 0 = pt (w₂ j) := by
          rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
        rw [he1, he2, Int.natAbs_zero, pow_zero, div_one] at hcoord
        have hdist_ge : 1 / (M : ℝ) ≤ dist (pt (w₁ j)) (pt (w₂ j)) := by
          change 1 / (M : ℝ) ≤ |((w₁ j).val : ℝ) / (M : ℝ) - ((w₂ j).val : ℝ) / (M : ℝ)|
          rw [← sub_div, abs_div, abs_of_pos hM_pos_r]
          refine div_le_div_of_nonneg_right ?_ hM_pos_r.le
          have hne_nat : (w₁ j).val ≠ (w₂ j).val := Fin.val_ne_of_ne hj
          rcases lt_or_gt_of_ne hne_nat with hlt | hgt
          · have hle1 : ((w₁ j).val : ℝ) + 1 ≤ ((w₂ j).val : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · have hle1 : ((w₂ j).val : ℝ) + 1 ≤ ((w₁ j).val : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        exact (hstep_gt.le.trans hdist_ge).trans hcoord
      have hScard : S.card = (M + 1) ^ n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
      rw [← hScard, metricSepMaxcard_def]
      exact le_iSup₂ (f := fun (s : Finset (ℤ → Set.Icc (0 : ℝ) 1))
        (_ : IsMetricSeparated (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ n ε s) ↦
        (s.card : ℕ∞)) S hS_sep
    have hpow : expGrowthSup (fun n : ℕ ↦ (((M + 1 : ℕ) : ℝ≥0∞) ^ n)) ≤
        expGrowthSup (fun n : ℕ ↦
          (metricSepMaxcard (twoSidedShift (Set.Icc (0 : ℝ) 1)) Set.univ n ε : ℝ≥0∞)) :=
      expGrowthSup_eventually_monotone <| eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have h1 := ENat.toENNReal_mono (hcard_sep n hn)
        rwa [ENat.toENNReal_coe, Nat.cast_pow] at h1⟩
    rw [expGrowthSup_pow] at hpow
    have hlog_eq : ENNReal.log ((M + 1 : ℕ) : ℝ≥0∞) = (Real.log ((M + 1 : ℕ) : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (Nat.succ_pos M))]
    have hM1_ge : (2 * ε)⁻¹ ≤ ((M + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
    have hlog_le : Real.log ((2 * ε)⁻¹) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hM1_ge
    refine (ENNReal.ofReal_le_ofReal hlog_le).trans ?_
    rw [scaleEntropySep_def, ← EReal.real_coe_toENNReal, ← hlog_eq]
    exact EReal.toENNReal_le_toENNReal hpow
  have htend_one : Tendsto
      (fun ε : ℝ ↦ ENNReal.ofReal (Real.log ((2 * ε)⁻¹)) / ENNReal.ofReal (-Real.log ε))
      (𝓝[>] 0) (𝓝 1) := by
    refine (tendsto_negLog_div_negLog_mul_var (c := 2) zero_lt_two).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    dsimp only [negLogENNVar]
    rw [Real.log_inv]
  rw [← htend_one.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact ENNReal.div_le_div_right (hsep_lb hε.1 hε.2) _

/-- **`[Nontrivial]` zero and positive separation witnesses for `smallDiamPartitionEntropy` and
`supSmallDiamPartitionEntropy`**:
1. On `ℤ → Bool` (nontrivial compact Borel metric space under `shiftWeightedMetricSpace Bool`),
   the identity map has `supSmallDiamPartitionEntropy id ε = 0` for all `ε > 0`;
2. On `ℤ → Bool`, the two-sided full shift has
   `0 < supSmallDiamPartitionEntropy (twoSidedShift Bool) (1 / 2)`
   (in fact `≥ ENNReal.ofReal (Real.log 2)`). -/
theorem exists_nontrivial_smallDiamPartitionEntropy_zero_and_pos :
    (∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
        (_ : BorelSpace X) (_ : Nontrivial X) (f : X → X),
      Continuous f ∧ ∀ ε > 0, supSmallDiamPartitionEntropy f ε = 0) ∧
    (∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
        (_ : BorelSpace Y) (_ : Nontrivial Y) (g : Y → Y) (ν : ProbabilityMeasure Y),
      Continuous g ∧ MeasurePreserving g (ν : Measure Y) (ν : Measure Y) ∧
      0 < smallDiamPartitionEntropy g (ν : Measure Y) (1 / 2) ∧
      0 < supSmallDiamPartitionEntropy g (1 / 2)) := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  have hcompB : CompactSpace (ℤ → Bool) := Pi.compactSpace
  have hbB : BorelSpace (ℤ → Bool) := Pi.borelSpace
  have hntB : Nontrivial (ℤ → Bool) := ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by
    simpa using congrFun h 0⟩
  have hcont_shift : Continuous (twoSidedShift Bool) := (twoSidedShift Bool).continuous
  refine ⟨⟨ℤ → Bool, inferInstance, hcompB, inferInstance, hbB, hntB, id, continuous_id, ?_⟩, ?_⟩
  · intro ε hε
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun μ _ ↦ ?_)
    obtain ⟨𝒰, h𝒰_open, h𝒰_diam, _⟩ :=
      exists_finset_openCover_univ_diam_le_lebesgue_ge (X := ℤ → Bool) (half_pos hε)
    obtain ⟨ξ, hξ_meas, hξ_ref⟩ := exists_measurable_finpartition_refining 𝒰.finite_toSet
      (fun U hU ↦ (h𝒰_open.isOpen hU).measurableSet) h𝒰_open.isSetCover
    have hξ_diam : ∀ C ∈ ξ.parts, Metric.diam C < ε := fun C hC ↦ by
      obtain ⟨U, hU, hCU⟩ := hξ_ref C (Finset.mem_coe.mpr hC)
      exact (Metric.diam_mono hCU (h𝒰_diam U hU).1).trans_lt
        ((h𝒰_diam U hU).2.trans_lt (half_lt_self hε))
    exact (smallDiamPartitionEntropy_le_of_finpartition id (μ : Measure (ℤ → Bool))
      hξ_meas hξ_diam).trans_eq (by simp)
  · have hneB : Nonempty (ℤ → Bool) := ⟨fun _ ↦ false⟩
    obtain ⟨ν, hν_mp, hν_ge, _⟩ :=
      exists_measurePreserving_smallDiamPartitionEntropy_ge_scaleEntropySep hcont_shift
        (by norm_num : (0 : ℝ) < 1 / 2)
    have hsep_pos : 0 < scaleEntropySep (twoSidedShift Bool) Set.univ (1 / 2) := by
      have hcard_ge : ∀ n : ℕ, 1 ≤ n →
          ((2 ^ n : ℕ) : ℕ∞) ≤ metricSepMaxcard (twoSidedShift Bool) Set.univ n (1 / 2) := by
        intro n _
        classical
        let embed : (Fin n → Bool) → (ℤ → Bool) := fun w i ↦
          if hi : 0 ≤ i ∧ i < (n : ℤ) then w ⟨i.toNat, by omega⟩ else false
        have hinj : Function.Injective embed := fun w₁ w₂ heq ↦ by
          funext j
          have h := congrFun heq (j.val : ℤ)
          have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
          simpa [embed, dite_eq_left hcond] using h
        let S : Finset (ℤ → Bool) := (Finset.univ : Finset (Fin n → Bool)).image embed
        have hS_sep : IsMetricSeparated (twoSidedShift Bool) Set.univ n (1 / 2)
            (S : Set (ℤ → Bool)) := by
          refine ⟨subset_univ _, fun x hx y hy hxy ↦ ?_⟩
          obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg embed h))
          refine ⟨j.val, j.isLt, ?_⟩
          have hcoord := div_two_pow_le_shiftWeightedDist
            ((twoSidedShift Bool)^[j.val] (embed w₁)) ((twoSidedShift Bool)^[j.val] (embed w₂)) 0
          have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
          have he1 : ((twoSidedShift Bool)^[j.val] (embed w₁)) 0 = w₁ j := by
            rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
          have he2 : ((twoSidedShift Bool)^[j.val] (embed w₂)) 0 = w₂ j := by
            rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
          rw [he1, he2, Int.natAbs_zero, pow_zero, div_one] at hcoord
          have hd1 : dist (w₁ j) (w₂ j) = 1 := ite_eq_right hj
          exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hd1 ▸ hcoord)
        have hScard : S.card = 2 ^ n := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
        rw [← hScard, metricSepMaxcard_def]
        exact le_iSup₂ (f := fun (s : Finset (ℤ → Bool))
          (_ : IsMetricSeparated (twoSidedShift Bool) Set.univ n (1 / 2) s) ↦ (s.card : ℕ∞))
          S hS_sep
      have hpow : expGrowthSup (fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ n)) ≤
          expGrowthSup (fun n : ℕ ↦
            (metricSepMaxcard (twoSidedShift Bool) Set.univ n (1 / 2) : ℝ≥0∞)) :=
        expGrowthSup_eventually_monotone <| eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have h1 := ENat.toENNReal_mono (hcard_ge n hn)
          rwa [ENat.toENNReal_coe, Nat.cast_pow, Nat.cast_ofNat] at h1⟩
      rw [expGrowthSup_pow] at hpow
      have hlog2 : ENNReal.log (2 : ℝ≥0∞) = (Real.log 2 : EReal) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos zero_lt_two]
      have hle_log2 : ENNReal.ofReal (Real.log 2) ≤
          scaleEntropySep (twoSidedShift Bool) Set.univ (1 / 2) := by
        rw [scaleEntropySep_def, ← EReal.real_coe_toENNReal, ← hlog2]
        exact EReal.toENNReal_le_toENNReal hpow
      exact (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).trans_le hle_log2
    have hpos_ν : 0 < smallDiamPartitionEntropy (twoSidedShift Bool) (ν : Measure (ℤ → Bool))
        (1 / 2) := hsep_pos.trans_le hν_ge
    exact ⟨ℤ → Bool, inferInstance, hcompB, inferInstance, hbB, hntB, twoSidedShift Bool, ν,
      hcont_shift, hν_mp, hpos_ν, hpos_ν.trans_le (le_supSmallDiamPartitionEntropy ν hν_mp (1 / 2))⟩

/-- **`[Nontrivial]` homeomorphism witnesses for the metric mean dimension variational principles**:
1. On `ℤ → Bool` (nontrivial compact Borel metric space), the shift homeomorphism
   `twoSidedShiftHomeomorph Bool` has `upperMetricMeanDim = lowerMetricMeanDim = 0` (even though its
   topological entropy is `log 2 > 0`);
2. On `ℤ → Set.Icc (0 : ℝ) 1` (nontrivial compact Borel metric space), the shift homeomorphism
   `twoSidedShiftHomeomorph (Set.Icc (0 : ℝ) 1)` has `upperMetricMeanDim = lowerMetricMeanDim = 1`,
   simultaneously realized by both the Gutman–Śpiewak partition-entropy limit and the Shi–Shapira
   ergodic Katok scale-entropy limit. -/
theorem exists_nontrivial_homeomorph_metricMeanDim_variational_zero_and_one :
    (∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
        (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : Nontrivial X) (e : X ≃ₜ X),
      (e : X → X) ≠ id ∧
      upperMetricMeanDim e Set.univ = 0 ∧
      limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) = 0) ∧
    (∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y)
        (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : Nontrivial Y) (e : Y ≃ₜ Y),
      upperMetricMeanDim e Set.univ = 1 ∧
      lowerMetricMeanDim e Set.univ = 1 ∧
      limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy e ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) = 1 ∧
      liminf (fun ε : ℝ ↦
        (⨆ (ν : ProbabilityMeasure Y) (_ : Ergodic e (ν : Measure Y)),
          katokLowerScaleEntropy (ν : Measure Y) e ε (1 / 2)) / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) = 1) := by
  refine ⟨?_, ?_⟩
  · let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    have hcompB : CompactSpace (ℤ → Bool) := Pi.compactSpace
    have hbB : BorelSpace (ℤ → Bool) := Pi.borelSpace
    have hntB : Nontrivial (ℤ → Bool) := ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by
      simpa using congrFun h 0⟩
    have hneB : Nonempty (ℤ → Bool) := ⟨fun _ ↦ false⟩
    let eB : (ℤ → Bool) ≃ₜ (ℤ → Bool) := twoSidedShiftHomeomorph Bool
    have hzero : upperMetricMeanDim eB Set.univ = 0 :=
      upperMetricMeanDim_twoSidedShift_bool_weighted_eq_zero
    refine ⟨ℤ → Bool, inferInstance, hcompB, hneB, inferInstance, hbB, hntB, eB, ?_, hzero, ?_⟩
    · intro hid
      have h0 := congrFun (congrFun hid (fun i ↦ decide (i = 1))) 0
      simp [eB] at h0
    · rw [← upperMetricMeanDim_eq_limsup_supSmallDiamPartitionEntropy eB, hzero]
  · let I := Set.Icc (0 : ℝ) 1
    let _ : MetricSpace (ℤ → I) := shiftWeightedMetricSpace I
    have hcompI : CompactSpace (ℤ → I) := Pi.compactSpace
    have hbI : BorelSpace (ℤ → I) := Pi.borelSpace
    have hntI : Nontrivial (ℤ → I) := ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩,
      fun _ ↦ ⟨1, zero_le_one, le_rfl⟩, fun h ↦ by
        have h0 := congrArg Subtype.val (congrFun h 0)
        norm_num at h0⟩
    have hneI : Nonempty (ℤ → I) := ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩⟩
    let eI : (ℤ → I) ≃ₜ (ℤ → I) := twoSidedShiftHomeomorph I
    have hupper : upperMetricMeanDim eI Set.univ = 1 :=
      upperMetricMeanDim_twoSidedShift_icc_weighted_eq_one
    have hlower : lowerMetricMeanDim eI Set.univ = 1 :=
      lowerMetricMeanDim_twoSidedShift_icc_weighted_eq_one
    refine ⟨ℤ → I, inferInstance, hcompI, hneI, inferInstance, hbI, hntI, eI,
      hupper, hlower, ?_, ?_⟩
    · rw [← upperMetricMeanDim_eq_limsup_supSmallDiamPartitionEntropy eI, hupper]
    · have hδ0 : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
      have hδ1 : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
      rw [← lowerMetricMeanDim_eq_liminf_sup_ergodic_katokLowerScaleEntropy eI hδ0 hδ1, hlower]

end Witnesses

/-! ## Section 5: Open Non-Invertible Small-Diameter Partition Variational Principle -/

section OpenConjecture

/-- Object-wise small-diameter partition variational principle for a map `f : X → X` on a
pseudometric measurable space: both `upperMetricMeanDim f Set.univ` and
`lowerMetricMeanDim f Set.univ` equal the logarithmic scaling limits of
`supSmallDiamPartitionEntropy f ε` as `ε → 0⁺`.

Proved unconditionally for all homeomorphisms (Gutman–Śpiewak 2020) and for all continuous
self-maps of finite topological entropy; open in general for arbitrary non-invertible continuous
self-maps on compact metric spaces (Lindenstrauss–Tsukamoto 2018, Section III.C). -/
def HasSmallDiamPartitionVariationalPrinciple {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (f : X → X) : Prop :=
  upperMetricMeanDim f Set.univ =
    limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
      (𝓝[>] 0) ∧
  lowerMetricMeanDim f Set.univ =
    liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
      (𝓝[>] 0)

/-- Unfolding lemma for `Dynamics.HasSmallDiamPartitionVariationalPrinciple`. -/
theorem hasSmallDiamPartitionVariationalPrinciple_def {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (f : X → X) :
    HasSmallDiamPartitionVariationalPrinciple f =
      (upperMetricMeanDim f Set.univ =
        limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
          (𝓝[>] 0) ∧
      lowerMetricMeanDim f Set.univ =
        liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
          (𝓝[>] 0)) := rfl

/-- Characterization of `Dynamics.HasSmallDiamPartitionVariationalPrinciple` as the conjunction of
upper and lower metric mean dimension partition-entropy variational equalities. -/
@[simp, grind =]
theorem hasSmallDiamPartitionVariationalPrinciple_iff {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (f : X → X) :
    HasSmallDiamPartitionVariationalPrinciple f ↔
      upperMetricMeanDim f Set.univ =
        limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
          (𝓝[>] 0) ∧
      lowerMetricMeanDim f Set.univ =
        liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
          (𝓝[>] 0) := Iff.rfl

/-- Projection of `Dynamics.HasSmallDiamPartitionVariationalPrinciple` to upper metric mean
dimension. -/
theorem HasSmallDiamPartitionVariationalPrinciple.upperMetricMeanDim_eq
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {f : X → X}
    (hf : HasSmallDiamPartitionVariationalPrinciple f) :
    upperMetricMeanDim f Set.univ =
      limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) :=
  hf.1

/-- Projection of `Dynamics.HasSmallDiamPartitionVariationalPrinciple` to lower metric mean
dimension. -/
theorem HasSmallDiamPartitionVariationalPrinciple.lowerMetricMeanDim_eq
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {f : X → X}
    (hf : HasSmallDiamPartitionVariationalPrinciple f) :
    lowerMetricMeanDim f Set.univ =
      liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) :=
  hf.2

/-- Canonical global open conjecture (`RiemannHypothesis` pattern, `PaperLib/CONJECTURES.md`)
asserting that every continuous self-map `f : X → X` on a compact Borel metric space satisfies the
Gutman–Śpiewak small-diameter partition variational principle
`Dynamics.HasSmallDiamPartitionVariationalPrinciple f` (Lindenstrauss–Tsukamoto 2018,
Section III.C; Gutman–Śpiewak 2020). -/
def SmallDiamPartitionVariationalConjecture : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → X), Continuous f → HasSmallDiamPartitionVariationalPrinciple f

/-- Unfolding lemma for `Dynamics.SmallDiamPartitionVariationalConjecture`. -/
theorem smallDiamPartitionVariationalConjecture_def :
    SmallDiamPartitionVariationalConjecture =
      (∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
        (f : X → X), Continuous f → HasSmallDiamPartitionVariationalPrinciple f) := rfl

/-- Instantiates `Dynamics.SmallDiamPartitionVariationalConjecture` on a compact Borel metric
space `(X : Type)` and continuous map `f : X → X`. -/
theorem SmallDiamPartitionVariationalConjecture.apply
    (hConj : SmallDiamPartitionVariationalConjecture)
    {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) :
    HasSmallDiamPartitionVariationalPrinciple f :=
  hConj X f hf

/-- Because the Misiurewicz lower variational bounds hold unconditionally for every continuous map
on a compact Borel metric space, `Dynamics.HasSmallDiamPartitionVariationalPrinciple f` reduces
equivalently to the reverse upper bounds `limsup ≤ upperMetricMeanDim` and
`liminf ≤ lowerMetricMeanDim`. -/
theorem hasSmallDiamPartitionVariationalPrinciple_iff_le
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) :
    HasSmallDiamPartitionVariationalPrinciple f ↔
      limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) ≤ upperMetricMeanDim f Set.univ ∧
      liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) ≤ lowerMetricMeanDim f Set.univ := by
  refine ⟨fun h ↦ ⟨h.1.ge, h.2.ge⟩, fun ⟨hup, hlow⟩ ↦ ⟨?_, ?_⟩⟩
  · exact le_antisymm (upperMetricMeanDim_le_limsup_supSmallDiamPartitionEntropy hf) hup
  · exact le_antisymm (lowerMetricMeanDim_le_liminf_supSmallDiamPartitionEntropy hf) hlow

/-- Unconditional verification of `Dynamics.HasSmallDiamPartitionVariationalPrinciple` on any
empty pseudometric measurable space. -/
theorem hasSmallDiamPartitionVariationalPrinciple_isEmpty
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [IsEmpty X] (f : X → X) :
    HasSmallDiamPartitionVariationalPrinciple f := by
  simp_rw [hasSmallDiamPartitionVariationalPrinciple_iff,
    supSmallDiamPartitionEntropy_of_isEmpty, ENNReal.zero_div,
    Set.univ_eq_empty_iff.mpr ‹IsEmpty X›, upperMetricMeanDim_empty, lowerMetricMeanDim_empty,
    limsup_const, liminf_const, and_self]

/-- Unconditional **Gutman–Śpiewak Variational Principle** for every homeomorphism `e : X ≃ₜ X` on
a compact Borel metric space `X`: `HasSmallDiamPartitionVariationalPrinciple e`. -/
theorem hasSmallDiamPartitionVariationalPrinciple_homeomorph
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) :
    HasSmallDiamPartitionVariationalPrinciple e :=
  ⟨upperMetricMeanDim_eq_limsup_supSmallDiamPartitionEntropy e,
   lowerMetricMeanDim_eq_liminf_supSmallDiamPartitionEntropy e⟩

/-- Unconditional verification of `Dynamics.HasSmallDiamPartitionVariationalPrinciple` for
**every continuous** (not necessarily invertible) self-map `f : X → X` of finite topological
entropy (`coverEntropy f Set.univ < ⊤`) on a compact Borel metric space `X`. -/
theorem hasSmallDiamPartitionVariationalPrinciple_of_coverEntropy_lt_top
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (htop : coverEntropy f Set.univ < ⊤) :
    HasSmallDiamPartitionVariationalPrinciple f := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · exact hasSmallDiamPartitionVariationalPrinciple_isEmpty f
  have hup_zero : upperMetricMeanDim f Set.univ = 0 :=
    upperMetricMeanDim_eq_zero_of_coverEntropy_lt_top htop
  have hlow_zero : lowerMetricMeanDim f Set.univ = 0 :=
    nonpos_iff_eq_zero.mp ((lowerMetricMeanDim_le_upperMetricMeanDim f Set.univ).trans_eq hup_zero)
  have hsup_le : ∀ ε : ℝ, 0 < ε →
      supSmallDiamPartitionEntropy f ε ≤ (coverEntropy f Set.univ).toENNReal := by
    intro ε hε
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨𝒰, h𝒰_open, h𝒰_diam, _⟩ :=
      exists_finset_openCover_univ_diam_le_lebesgue_ge (X := X) (half_pos hε)
    obtain ⟨ξ, hξ_meas, hξ_ref⟩ := exists_measurable_finpartition_refining 𝒰.finite_toSet
      (fun U hU ↦ (h𝒰_open.isOpen hU).measurableSet) h𝒰_open.isSetCover
    have hξ_diam : ∀ C ∈ ξ.parts, Metric.diam C < ε := fun C hC ↦ by
      obtain ⟨U, hU, hCU⟩ := hξ_ref C (Finset.mem_coe.mpr hC)
      exact (Metric.diam_mono hCU (h𝒰_diam U hU).1).trans_lt
        ((h𝒰_diam U hU).2.trans_lt (half_lt_self hε))
    have hks_le : kolmogorovSinaiEntropy f (μ : Measure X) ≤
        (coverEntropy f Set.univ).toENNReal := by
      simpa only [EReal.toENNReal_coe] using
        EReal.toENNReal_le_toENNReal (kolmogorovSinaiEntropy_le_coverEntropy_metric hf hμ)
    exact (smallDiamPartitionEntropy_le_kolmogorovSinaiEntropy f (μ : Measure X)
      hξ_meas hξ_diam).trans hks_le
  have hlim_zero :
      limsup (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / negLogENNVar ε) (𝓝[>] 0) = 0 :=
    limsup_div_negLog_eq_zero_of_eventually_le_var (EReal.toENNReal_ne_top_iff.mpr htop.ne)
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hsup_le ε hε)
  have hinf_zero :
      liminf (fun ε : ℝ ↦ supSmallDiamPartitionEntropy f ε / negLogENNVar ε) (𝓝[>] 0) = 0 :=
    nonpos_iff_eq_zero.mp ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans_eq
      hlim_zero)
  exact ⟨hup_zero.trans hlim_zero.symm, hlow_zero.trans hinf_zero.symm⟩

end OpenConjecture

end Dynamics
