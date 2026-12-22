module

public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Polishness and Density Constructors on Locally Finite Measures under the Vague Topology

This module establishes the Polish structure and density-integration API on
`MeasureTheory.LocallyFiniteMeasure X` equipped with the vague topology
(`PaperLib.Probability.RandomMeasure.VagueConvergence`):

1. **Locally integrable density measures**: `LocallyFiniteMeasure.ofDensity` associates to any
   locally finite reference measure `μ` and locally integrable function `f : X → ℝ` the locally
   finite measure `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`, together with exact pairing
   against `C_c(X, ℝ)` and dominated vague convergence of density families.
2. **Closed cutoff-tower embedding into `ℕ → FiniteMeasure X`**: on any locally compact Polish
   Borel space `X`, multiplying a locally finite measure against Urysohn `[0, 1]`-valued cutoff
   functions along `CompactExhaustion.choice X` yields a closed topological embedding into the
   countable product `ℕ → FiniteMeasure X`, whose image is carved out by the closed compatibility
   relations `(ν m).testAgainstNN g = (ν (m + 1)).testAgainstNN (g * χ m)`.
3. **Polishness and canonical complete vague metric**: `IsCompletelyMetrizableSpace` and
   `PolishSpace` instances on `LocallyFiniteMeasure X`, the compatible complete metric
   `LocallyFiniteMeasure.vagueMetricSpace`, and non-vacuity witnesses on `ℝ`.

## Main declarations

- `MeasureTheory.LocallyFiniteMeasure.ofDensity`,
  `MeasureTheory.LocallyFiniteMeasure.toMeasure_ofDensity`,
  `MeasureTheory.LocallyFiniteMeasure.ofDensity_zero`,
  `MeasureTheory.LocallyFiniteMeasure.integral_ofDensity`,
  `MeasureTheory.LocallyFiniteMeasure.integral_ofDensity_of_nonneg`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_ofDensity_of_dominated`:
  locally integrable density constructor, compactly supported integral formula, and dominated
  vague convergence.
- `MeasureTheory.LocallyFiniteMeasure.exists_isClosedEmbedding_pi_finiteMeasure`,
  `MeasureTheory.LocallyFiniteMeasure.instIsCompletelyMetrizableSpace`,
  `MeasureTheory.LocallyFiniteMeasure.instPolishSpace`,
  `MeasureTheory.LocallyFiniteMeasure.vagueMetricSpace`,
  `MeasureTheory.LocallyFiniteMeasure.vagueMetricSpace_toTopologicalSpace_eq`,
  `MeasureTheory.LocallyFiniteMeasure.completeSpace_vagueMetricSpace`:
  closed embedding into `ℕ → FiniteMeasure X`, Polishness, and compatible complete metric.
- `MeasureTheory.LocallyFiniteMeasure.polishSpace_real`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_ofDensity_real_witness`:
  concrete witnesses on `ℝ`.

## References

* Yan Ru Pei, *Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz
  gases*, arXiv:2609.28503 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported

namespace MeasureTheory.LocallyFiniteMeasure

/-! ### Part 1: Locally Integrable Density Constructor and Vague Pairing -/

section Density

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma isLocallyFiniteMeasure_withDensity_ofReal (μ : Measure X)
    {f : X → ℝ} (hf : LocallyIntegrable f μ) :
    IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs_nhds, hs_int⟩ := hf x
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hs_nhds
  refine ⟨U, hU_open.mem_nhds hxU, ?_⟩
  rw [withDensity_apply _ hU_open.measurableSet]
  calc ∫⁻ y in U, ENNReal.ofReal (f y) ∂μ
      ≤ ∫⁻ y in s, ENNReal.ofReal (f y) ∂μ := lintegral_mono_set hU_sub
    _ ≤ ∫⁻ y in s, ‖f y‖ₑ ∂μ := lintegral_mono fun y ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_abs_self (f y))
    _ < ⊤ := hs_int.2

/-- Locally finite measure with real density `max (f x) 0` with respect to a reference measure
`μ`, associated to a locally integrable function `f : X → ℝ`. -/
def ofDensity (μ : Measure X) (f : X → ℝ)
    (hf : LocallyIntegrable f μ) : LocallyFiniteMeasure X :=
  ⟨μ.withDensity fun x ↦ ENNReal.ofReal (f x), isLocallyFiniteMeasure_withDensity_ofReal μ hf⟩

/-- Underlying `Measure X` of `LocallyFiniteMeasure.ofDensity`. -/
@[simp, grind =]
theorem toMeasure_ofDensity (μ : Measure X) (f : X → ℝ)
    (hf : LocallyIntegrable f μ) :
    ((ofDensity μ f hf : LocallyFiniteMeasure X) : Measure X) =
      μ.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  rfl

/-- The density measure associated to the zero function is `0`. -/
@[simp]
theorem ofDensity_zero (μ : Measure X) (h0 : LocallyIntegrable (0 : X → ℝ) μ) :
    ofDensity μ 0 h0 = 0 := by
  ext s hs
  simp [toMeasure_ofDensity]

/-- Integrating `φ : C_c(X, ℝ)` against `ofDensity μ f hf` yields `∫ x, max (f x) 0 * φ x ∂μ`. -/
theorem integral_ofDensity [SecondCountableTopology X] (μ : Measure X)
    {f : X → ℝ} (hf : LocallyIntegrable f μ) (φ : C_c(X, ℝ)) :
    ∫ x, φ x ∂(ofDensity μ f hf : Measure X) = ∫ x, max (f x) 0 * φ x ∂μ := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [toMeasure_ofDensity,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases h : 0 ≤ f x
  · simp [max_eq_left h, ENNReal.toReal_ofReal h]
  · have hnp : f x ≤ 0 := le_of_not_ge h
    simp [max_eq_right hnp, ENNReal.ofReal_of_nonpos hnp]

/-- When `0 ≤ᵐ[μ] f`, integrating `φ : C_c(X, ℝ)` against `ofDensity μ f hf` equals
`∫ x, φ x * f x ∂μ`. -/
theorem integral_ofDensity_of_nonneg [SecondCountableTopology X] (μ : Measure X)
    {f : X → ℝ} (hf : LocallyIntegrable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (φ : C_c(X, ℝ)) :
    ∫ x, φ x ∂(ofDensity μ f hf : Measure X) = ∫ x, φ x * f x ∂μ := by
  rw [integral_ofDensity μ hf φ]
  refine integral_congr_ae ?_
  filter_upwards [hf_nn] with x hx
  have hx' : 0 ≤ f x := hx
  rw [max_eq_left hx', mul_comm]

/-- Dominated vague convergence for locally integrable nonnegative density measures: if `fs n → f`
`μ`-almost everywhere and `fs n` is dominated on every compact set by a `μ`-integrable bound, then
`ofDensity μ (fs n)` converges vaguely to `ofDensity μ f`. -/
theorem tendsto_ofDensity_of_dominated [SecondCountableTopology X] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (μ : Measure X)
    {fs : ι → X → ℝ} {f : X → ℝ}
    (hfs : ∀ i, LocallyIntegrable (fs i) μ) (hf : LocallyIntegrable f μ)
    (hfs_nn : ∀ i, 0 ≤ᵐ[μ] fs i) (hf_nn : 0 ≤ᵐ[μ] f)
    (hdom : ∀ K : Set X, IsCompact K → ∃ bound : X → ℝ, IntegrableOn bound K μ ∧
      ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict K, fs i x ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ fs i x) l (𝓝 (f x))) :
    Tendsto (fun i ↦ ofDensity μ (fs i) (hfs i)) l (𝓝 (ofDensity μ f hf)) := by
  rw [tendsto_iff_forall_integral_tendsto]
  intro φ
  simp_rw [integral_ofDensity_of_nonneg μ (hfs _) (hfs_nn _) φ,
    integral_ofDensity_of_nonneg μ hf hf_nn φ]
  let K : Set X := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  have hK_meas : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  obtain ⟨bound, hbound_int, hbound_ev⟩ := hdom K hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image φ.continuous.abs.continuousOn
  let M : ℝ := max C 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  have hφ_le : ∀ x : X, |φ x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, abs_zero]
      exact hM_nn
  have hrestr : ∀ g : X → ℝ, (∫ x, φ x * g x ∂μ) = ∫ x in K, φ x * g x ∂μ := fun g ↦ by
    rw [← integral_indicator hK_meas]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hx]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hx, h0]
  simp_rw [hrestr]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ M * |bound x|)
    ?_ ?_ (hbound_int.norm.const_mul M) ?_
  · exact Eventually.of_forall fun i ↦
      (φ.continuous.aestronglyMeasurable.mul (hfs i).aestronglyMeasurable).restrict
  · filter_upwards [hbound_ev] with i hi
    have hnn_K : ∀ᵐ x ∂μ.restrict K, 0 ≤ fs i x := ae_restrict_of_ae (hfs_nn i)
    filter_upwards [hi, hnn_K] with x hxb hx0
    have hx0' : 0 ≤ fs i x := hx0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0']
    exact mul_le_mul (hφ_le x) (hxb.trans (le_abs_self _)) hx0' hM_nn
  · filter_upwards [ae_restrict_of_ae hlim] with x hx
    exact tendsto_const_nhds.mul hx

end Density

/-! ### Part 2: Closed Cutoff-Tower Embedding and Polishness -/

section CutoffAux

variable {X : Type*} [TopologicalSpace X]

private def cutoffBCNN (χ : C_c(X, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) : X →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ Real.toNNReal (χ x), continuous_real_toNNReal.comp χ.continuous⟩
    1 fun x y ↦ by
      rw [NNReal.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.coe_toNNReal _ (hχ x).1, Real.coe_toNNReal _ (hχ y).1]
      exact abs_sub_le_iff.mpr
        ⟨by linarith [(hχ x).2, (hχ y).1], by linarith [(hχ y).2, (hχ x).1]⟩

private lemma coe_cutoffBCNN_apply (χ : C_c(X, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (x : X) :
    ((cutoffBCNN χ hχ x : ℝ≥0) : ℝ) = χ x :=
  Real.coe_toNNReal _ (hχ x).1

private def bcfCoeReal (h : X →ᵇ ℝ≥0) : X →ᵇ ℝ :=
  h.comp NNReal.toReal NNReal.isometry_coe.lipschitzWith

private lemma bcfCoeReal_apply (h : X →ᵇ ℝ≥0) (x : X) : bcfCoeReal h x = (h x : ℝ) :=
  rfl

private lemma max_mul_of_nonneg_right (a b : ℝ) (hb : 0 ≤ b) :
    max (a * b) 0 = max a 0 * b := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left (mul_nonneg ha hb), max_eq_left ha]
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg ha hb), max_eq_right ha, zero_mul]

end CutoffAux

section PolishVague

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]

private def cutoffFiniteMeasure (χ : C_c(X, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (μ : LocallyFiniteMeasure X) : FiniteMeasure X :=
  ⟨(μ : Measure X).withDensity (fun x ↦ (cutoffBCNN χ hχ x : ℝ≥0∞)), by
    refine ⟨?_⟩
    let K : Set X := tsupport χ
    have hK : IsCompact K := χ.hasCompactSupport
    have hK_meas : MeasurableSet K := (isClosed_tsupport χ).measurableSet
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, (cutoffBCNN χ hχ x : ℝ≥0∞) ∂(μ : Measure X)
        ≤ ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(μ : Measure X) := lintegral_mono fun x ↦ by
          by_cases hx : x ∈ K
          · simp only [hx, indicator_of_mem]
            rw [← ENNReal.ofReal_coe_nnreal, coe_cutoffBCNN_apply]
            exact (ENNReal.ofReal_le_ofReal (hχ x).2).trans_eq ENNReal.ofReal_one
          · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
            have hnn0 : cutoffBCNN χ hχ x = 0 := NNReal.eq (by rw [coe_cutoffBCNN_apply, h0]; rfl)
            simp [hx, hnn0]
      _ = (μ : Measure X) K := by
          rw [lintegral_indicator hK_meas, lintegral_const, one_mul,
            Measure.restrict_apply MeasurableSet.univ, univ_inter]
      _ < ⊤ := hK.measure_lt_top⟩

private lemma cutoffFiniteMeasure_testAgainstNN (χ : C_c(X, ℝ)) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (μ : LocallyFiniteMeasure X) (g : X →ᵇ ℝ≥0) :
    ((cutoffFiniteMeasure χ hχ μ).testAgainstNN g : ℝ) =
      ∫ x, ((g x : ℝ) * χ x) ∂(μ : Measure X) := by
  have hgχ_cc : HasCompactSupport (fun x : X ↦ (g x : ℝ) * χ x) :=
    χ.hasCompactSupport.mul_left
  let φ : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ (g x : ℝ) * χ x, (NNReal.continuous_coe.comp g.continuous).mul χ.continuous⟩,
      hgχ_cc⟩
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg (NNReal.coe_nonneg _) (hχ x).1
  have hφ_int : Integrable φ (μ : Measure X) := φ.continuous.integrable_of_hasCompactSupport hgχ_cc
  have hmeas_χ : Measurable (fun x : X ↦ (cutoffBCNN χ hχ x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (cutoffBCNN χ hχ).continuous.measurable
  have hmeas_g : Measurable (fun x : X ↦ (g x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  have hl : ((cutoffFiniteMeasure χ hχ μ).testAgainstNN g : ℝ≥0∞) =
      ∫⁻ x, ENNReal.ofReal (φ x) ∂(μ : Measure X) := by
    rw [FiniteMeasure.testAgainstNN_coe_eq]
    change ∫⁻ x, (g x : ℝ≥0∞) ∂((μ : Measure X).withDensity fun x ↦ (cutoffBCNN χ hχ x : ℝ≥0∞)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_χ hmeas_g]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply, φ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ← coe_cutoffBCNN_apply χ hχ x, ENNReal.ofReal_coe_nnreal, mul_comm]
  have hr : ∫⁻ x, ENNReal.ofReal (φ x) ∂(μ : Measure X) =
      ENNReal.ofReal (∫ x, φ x ∂(μ : Measure X)) :=
    (ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn)).symm
  rw [hr] at hl
  have h_int_nn : 0 ≤ ∫ x, φ x ∂(μ : Measure X) := integral_nonneg hφ_nn
  exact ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) h_int_nn |>.mp
    (by simpa [ENNReal.ofReal_coe_nnreal] using hl)

omit [LocallyCompactSpace X] [PolishSpace X] in
private lemma integral_finiteMeasure_eq_sub_testAgainstNN (ν : FiniteMeasure X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(ν : Measure X) =
      ((ν.testAgainstNN f.nnrealPart : ℝ) - (ν.testAgainstNN (-f).nnrealPart : ℝ)) := by
  let fpos : X →ᵇ ℝ := bcfCoeReal f.nnrealPart
  let fneg : X →ᵇ ℝ := bcfCoeReal (-f).nnrealPart
  have hpos_int : Integrable (fun x ↦ (fpos x : ℝ)) (ν : Measure X) :=
    fpos.integrable (ν : Measure X)
  have hneg_int : Integrable (fun x ↦ (fneg x : ℝ)) (ν : Measure X) :=
    fneg.integrable (ν : Measure X)
  have hdecomp : ∀ x : X, f x = fpos x - fneg x := fun x ↦ by
    change f x = max (f x) 0 - max (-f x) 0
    rcases le_total 0 (f x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hval : ∀ h : X →ᵇ ℝ≥0, ∫ x, (h x : ℝ) ∂(ν : Measure X) = (ν.testAgainstNN h : ℝ) :=
      fun h ↦ by
    let hb : X →ᵇ ℝ := bcfCoeReal h
    have hh_int : Integrable (fun x ↦ (h x : ℝ)) (ν : Measure X) := hb.integrable (ν : Measure X)
    have hl : ENNReal.ofReal (∫ x, (h x : ℝ) ∂(ν : Measure X)) = (ν.testAgainstNN h : ℝ≥0∞) := by
      rw [ofReal_integral_eq_lintegral_ofReal hh_int
        (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _), FiniteMeasure.testAgainstNN_coe_eq]
      refine lintegral_congr fun x ↦ by simp [ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)
      (NNReal.coe_nonneg _) |>.mp (by simpa [ENNReal.ofReal_coe_nnreal] using hl)
  calc ∫ x, f x ∂(ν : Measure X)
      = ∫ x, (fpos x - fneg x) ∂(ν : Measure X) :=
        integral_congr_ae (Eventually.of_forall hdecomp)
    _ = (∫ x, fpos x ∂(ν : Measure X)) - ∫ x, fneg x ∂(ν : Measure X) :=
        integral_sub hpos_int hneg_int
    _ = (ν.testAgainstNN f.nnrealPart : ℝ) - (ν.testAgainstNN (-f).nnrealPart : ℝ) := by
        rw [← hval f.nnrealPart, ← hval (-f).nnrealPart]
        rfl

/-- **Closed cutoff-tower embedding**: on a locally compact Polish Borel space `X`,
`LocallyFiniteMeasure X` admits a closed topological embedding into the countable product
`ℕ → FiniteMeasure X`. -/
theorem exists_isClosedEmbedding_pi_finiteMeasure :
    ∃ Ψ : LocallyFiniteMeasure X → (ℕ → FiniteMeasure X), Topology.IsClosedEmbedding Ψ := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hcut : ∀ m : ℕ, ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (K m) ∧
      tsupport χ ⊆ interior (K (m + 1)) ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun m ↦ by
    obtain ⟨g, hg1, hgcomp, hgsupp, hgIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact m) isOpen_interior (K.subset_interior_succ m)
    exact ⟨⟨g, hgcomp⟩, hg1, hgsupp, hgIcc⟩
  choose χ hχ1 hχsupp hχIcc using hcut
  let χb : ℕ → (X →ᵇ ℝ≥0) := fun m ↦ cutoffBCNN (χ m) (hχIcc m)
  have hχ_mul : ∀ m k : ℕ, m < k → ∀ x : X, χ m x * χ k x = χ m x := fun m k hmk x ↦ by
    by_cases hx : x ∈ tsupport (χ m)
    · have hxK : x ∈ K k :=
        K.subset (Nat.succ_le_of_lt hmk) (interior_subset (hχsupp m hx))
      rw [hχ1 k hxK, Pi.one_apply, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let Ψ : LocallyFiniteMeasure X → (ℕ → FiniteMeasure X) :=
    fun μ m ↦ cutoffFiniteMeasure (χ m) (hχIcc m) μ
  have hΨ_cont : Continuous Ψ := by
    refine continuous_pi fun m ↦ ?_
    rw [FiniteMeasure.continuous_iff_forall_continuous_lintegral]
    intro g
    have heq : (fun μ : LocallyFiniteMeasure X ↦ ∫⁻ x, g x ∂(Ψ μ m : Measure X)) =
        fun μ : LocallyFiniteMeasure X ↦
          ENNReal.ofReal (∫ x, ((g x : ℝ) * χ m x) ∂(μ : Measure X)) := by
      ext μ
      rw [← FiniteMeasure.testAgainstNN_coe_eq, ← cutoffFiniteMeasure_testAgainstNN,
        ENNReal.ofReal_coe_nnreal]
    rw [heq]
    let φ : C_c(X, ℝ) :=
      ⟨⟨fun x ↦ (g x : ℝ) * χ m x,
          (NNReal.continuous_coe.comp g.continuous).mul (χ m).continuous⟩,
        (χ m).hasCompactSupport.mul_left⟩
    exact ENNReal.continuous_ofReal.comp (continuous_integral φ)
  have hΨ_ind : Topology.IsInducing Ψ := by
    rw [Topology.isInducing_iff_nhds]
    intro μ
    refine le_antisymm hΨ_cont.continuousAt.tendsto.le_comap ?_
    have hlim : Tendsto (Ψ ∘ id) (Filter.comap Ψ (𝓝 (Ψ μ))) (𝓝 (Ψ μ)) := tendsto_comap
    change Tendsto id (Filter.comap Ψ (𝓝 (Ψ μ))) (𝓝 μ)
    rw [tendsto_iff_forall_integral_tendsto]
    intro f
    obtain ⟨m, hfm⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
    let fb : X →ᵇ ℝ := f.toBoundedContinuousFunction
    have hf_eq : ∀ ν : LocallyFiniteMeasure X,
        ∫ x, f x ∂(ν : Measure X) = ∫ x, fb x ∂(Ψ ν m : Measure X) := fun ν ↦ by
      have hfχ : ∀ x : X, f x = fb x * χ m x := fun x ↦ by
        by_cases hx : x ∈ tsupport f
        · change f x = f x * χ m x
          rw [hχ1 m (hfm hx), Pi.one_apply, mul_one]
        · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
          change f x = f x * χ m x
          simp [h0]
      have hpos : ∫ x, ((fb.nnrealPart x : ℝ) * χ m x) ∂(ν : Measure X) =
          ((Ψ ν m).testAgainstNN fb.nnrealPart : ℝ) :=
        (cutoffFiniteMeasure_testAgainstNN (χ m) (hχIcc m) ν fb.nnrealPart).symm
      have hneg : ∫ x, (((-fb).nnrealPart x : ℝ) * χ m x) ∂(ν : Measure X) =
          ((Ψ ν m).testAgainstNN (-fb).nnrealPart : ℝ) :=
        (cutoffFiniteMeasure_testAgainstNN (χ m) (hχIcc m) ν (-fb).nnrealPart).symm
      rw [integral_finiteMeasure_eq_sub_testAgainstNN (Ψ ν m) fb, ← hpos, ← hneg]
      let φpos : C_c(X, ℝ) :=
        ⟨⟨fun x ↦ (fb.nnrealPart x : ℝ) * χ m x,
            (NNReal.continuous_coe.comp fb.nnrealPart.continuous).mul (χ m).continuous⟩,
          (χ m).hasCompactSupport.mul_left⟩
      let φneg : C_c(X, ℝ) :=
        ⟨⟨fun x ↦ ((-fb).nnrealPart x : ℝ) * χ m x,
            (NNReal.continuous_coe.comp (-fb).nnrealPart.continuous).mul (χ m).continuous⟩,
          (χ m).hasCompactSupport.mul_left⟩
      have hint_pos : Integrable φpos (ν : Measure X) :=
        φpos.continuous.integrable_of_hasCompactSupport φpos.hasCompactSupport
      have hint_neg : Integrable φneg (ν : Measure X) :=
        φneg.continuous.integrable_of_hasCompactSupport φneg.hasCompactSupport
      change ∫ x, f x ∂(ν : Measure X) =
        (∫ x, φpos x ∂(ν : Measure X)) - ∫ x, φneg x ∂(ν : Measure X)
      rw [← integral_sub hint_pos hint_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hdec : fb x = (fb.nnrealPart x : ℝ) - ((-fb).nnrealPart x : ℝ) := by
        change f x = max (f x) 0 - max (-f x) 0
        rcases le_total 0 (f x) with h | h
        · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      calc f x = fb x * χ m x := hfχ x
        _ = ((fb.nnrealPart x : ℝ) - ((-fb).nnrealPart x : ℝ)) * χ m x := by rw [hdec]
        _ = φpos x - φneg x := sub_mul _ _ _
    simp_rw [id_eq, hf_eq]
    have hm_lim : Tendsto (fun ν : LocallyFiniteMeasure X ↦ Ψ ν m)
        (Filter.comap Ψ (𝓝 (Ψ μ))) (𝓝 (Ψ μ m)) := (tendsto_pi_nhds.mp hlim) m
    simp_rw [integral_finiteMeasure_eq_sub_testAgainstNN _ fb]
    exact (NNReal.continuous_coe.tendsto _ |>.comp
      ((FiniteMeasure.continuous_testAgainstNN_eval fb.nnrealPart).tendsto _ |>.comp hm_lim)).sub
      (NNReal.continuous_coe.tendsto _ |>.comp
      ((FiniteMeasure.continuous_testAgainstNN_eval (-fb).nnrealPart).tendsto _ |>.comp hm_lim))
  have hΨ_inj : Injective Ψ := fun μ₁ μ₂ h ↦ by
    have hsep : Inseparable μ₁ μ₂ := hΨ_ind.inseparable_iff.mp (by rw [h])
    exact hsep.eq
  let Compat : Set (ℕ → FiniteMeasure X) :=
    ⋂ (m : ℕ) (g : X →ᵇ ℝ≥0),
      {ν | (ν m).testAgainstNN g = (ν (m + 1)).testAgainstNN (g * χb m)}
  have hCompat_closed : IsClosed Compat :=
    isClosed_iInter fun m ↦ isClosed_iInter fun g ↦
      isClosed_eq
        ((FiniteMeasure.continuous_testAgainstNN_eval g).comp (continuous_apply m))
        ((FiniteMeasure.continuous_testAgainstNN_eval (g * χb m)).comp (continuous_apply (m + 1)))
  have hrange : range Ψ = Compat := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨μ, rfl⟩
      simp only [Compat, mem_iInter, mem_ofPred_eq]
      intro m g
      ext
      rw [cutoffFiniteMeasure_testAgainstNN, cutoffFiniteMeasure_testAgainstNN]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change (g x : ℝ) * χ m x = ((g x : ℝ) * (χb m x : ℝ)) * χ (m + 1) x
      rw [coe_cutoffBCNN_apply, mul_assoc, hχ_mul m (m + 1) (Nat.lt_succ_self m) x]
    · intro ν hν
      have hstep : ∀ (m : ℕ) (g : X →ᵇ ℝ≥0),
          (ν m).testAgainstNN g = (ν (m + 1)).testAgainstNN (g * χb m) := fun m g ↦ by
        simp only [Compat, mem_iInter, mem_ofPred_eq] at hν
        exact hν m g
      have hiter : ∀ (m d : ℕ) (g : X →ᵇ ℝ≥0),
          (ν m).testAgainstNN g = (ν (m + 1 + d)).testAgainstNN (g * χb m) := by
        intro m d
        induction d with
        | zero => intro g; simpa using hstep m g
        | succ d ih =>
          intro g
          rw [ih g, show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega,
            hstep (m + 1 + d) (g * χb m)]
          congr 1
          ext x
          change (g x : ℝ) * (χb m x : ℝ) * (χb (m + 1 + d) x : ℝ) = (g x : ℝ) * (χb m x : ℝ)
          rw [coe_cutoffBCNN_apply, coe_cutoffBCNN_apply, mul_assoc,
            hχ_mul m (m + 1 + d) (by omega) x]
      have hint_step : ∀ {m k : ℕ}, m < k → ∀ (fb : X →ᵇ ℝ),
          ∫ x, fb x ∂(ν m : Measure X) =
            ∫ x, (fb * bcfCoeReal (χb m)) x ∂(ν k : Measure X) := by
        intro m k hmk fb
        obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = m + 1 + d := ⟨k - (m + 1), by omega⟩
        let fb' : X →ᵇ ℝ := fb * bcfCoeReal (χb m)
        have hpos_eq : fb'.nnrealPart = fb.nnrealPart * χb m := by
          ext x
          change max (fb x * (χb m x : ℝ)) 0 = max (fb x) 0 * (χb m x : ℝ)
          rw [coe_cutoffBCNN_apply]
          exact max_mul_of_nonneg_right (fb x) (χ m x) (hχIcc m x).1
        have hneg_eq : (-fb').nnrealPart = (-fb).nnrealPart * χb m := by
          ext x
          change max (-(fb x * (χb m x : ℝ))) 0 = max (-fb x) 0 * (χb m x : ℝ)
          rw [coe_cutoffBCNN_apply, show -(fb x * χ m x) = (-fb x) * χ m x by ring]
          exact max_mul_of_nonneg_right (-fb x) (χ m x) (hχIcc m x).1
        rw [integral_finiteMeasure_eq_sub_testAgainstNN (ν m) fb,
          integral_finiteMeasure_eq_sub_testAgainstNN (ν (m + 1 + d)) fb',
          hpos_eq, hneg_eq, hiter m d fb.nnrealPart, hiter m d (-fb).nnrealPart]
      have h_indep : ∀ (f : C_c(X, ℝ)) {m k : ℕ},
          tsupport f ⊆ K m → tsupport f ⊆ K k →
          ∫ x, f x ∂(ν m : Measure X) = ∫ x, f x ∂(ν k : Measure X) := by
        intro f m k hfm hfk
        have haux : ∀ {a b : ℕ}, a < b → tsupport f ⊆ K a →
            ∫ x, f x ∂(ν a : Measure X) = ∫ x, f x ∂(ν b : Measure X) := by
          intro a b hab hfa
          let fb : X →ᵇ ℝ := f.toBoundedContinuousFunction
          have hmul_eq : fb * bcfCoeReal (χb a) = fb := by
            ext x
            change f x * (χb a x : ℝ) = f x
            rw [coe_cutoffBCNN_apply]
            by_cases hx : x ∈ tsupport f
            · rw [hχ1 a (hfa hx), Pi.one_apply, mul_one]
            · simp [image_eq_zero_of_notMem_tsupport hx]
          change ∫ x, fb x ∂(ν a : Measure X) = ∫ x, fb x ∂(ν b : Measure X)
          rw [hint_step hab fb, hmul_eq]
        rcases lt_trichotomy m k with hlt | rfl | hgt
        · exact haux hlt hfm
        · rfl
        · exact (haux hgt hfk).symm
      let idxOf : C_c(X, ℝ) → ℕ :=
        fun f ↦ (K.exists_superset_of_isCompact f.hasCompactSupport).choose
      have hidxOf : ∀ f : C_c(X, ℝ), tsupport f ⊆ K (idxOf f) :=
        fun f ↦ (K.exists_superset_of_isCompact f.hasCompactSupport).choose_spec
      have hval_at : ∀ (f : C_c(X, ℝ)) {m : ℕ}, tsupport f ⊆ K m →
          ∫ x, f x ∂(ν (idxOf f) : Measure X) = ∫ x, f x ∂(ν m : Measure X) :=
        fun f {_} hm ↦ h_indep f (hidxOf f) hm
      let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
        { toFun := fun f ↦ ∫ x, f x ∂(ν (idxOf f) : Measure X)
          map_add' := fun f₁ f₂ ↦ by
            let M : ℕ := max (idxOf f₁) (idxOf f₂)
            have hf₁M : tsupport f₁ ⊆ K M := (hidxOf f₁).trans (K.subset (le_max_left _ _))
            have hf₂M : tsupport f₂ ⊆ K M := (hidxOf f₂).trans (K.subset (le_max_right _ _))
            have hsumM : tsupport (f₁ + f₂ : C_c(X, ℝ)) ⊆ K M :=
              (tsupport_add (f := ⇑f₁) (g := ⇑f₂)).trans (union_subset hf₁M hf₂M)
            rw [hval_at (f₁ + f₂) hsumM, hval_at f₁ hf₁M, hval_at f₂ hf₂M]
            exact integral_add
              (f₁.toBoundedContinuousFunction.integrable (ν M : Measure X))
              (f₂.toBoundedContinuousFunction.integrable (ν M : Measure X))
          map_smul' := fun c f ↦ by
            have hsmul : tsupport (c • f : C_c(X, ℝ)) ⊆ K (idxOf f) :=
              (tsupport_smul_subset_right (fun _ : X ↦ c) ⇑f).trans (hidxOf f)
            rw [hval_at (c • f) hsmul, RingHom.id_apply, smul_eq_mul]
            exact integral_const_mul c _
          monotone' := fun f₁ f₂ hle ↦ by
            let M : ℕ := max (idxOf f₁) (idxOf f₂)
            have hf₁M : tsupport f₁ ⊆ K M := (hidxOf f₁).trans (K.subset (le_max_left _ _))
            have hf₂M : tsupport f₂ ⊆ K M := (hidxOf f₂).trans (K.subset (le_max_right _ _))
            dsimp only
            rw [hval_at f₁ hf₁M, hval_at f₂ hf₂M]
            exact integral_mono
              (f₁.toBoundedContinuousFunction.integrable (ν M : Measure X))
              (f₂.toBoundedContinuousFunction.integrable (ν M : Measure X)) hle }
      let μ : LocallyFiniteMeasure X := ⟨RealRMK.rieszMeasure Λ, inferInstance⟩
      refine ⟨μ, funext fun m ↦ ?_⟩
      refine FiniteMeasure.ext_of_forall_lintegral_eq fun g ↦ ?_
      rw [← FiniteMeasure.testAgainstNN_coe_eq, ← FiniteMeasure.testAgainstNN_coe_eq,
        ENNReal.coe_inj]
      ext
      rw [cutoffFiniteMeasure_testAgainstNN (χ m) (hχIcc m) μ g, hstep m g]
      let φ : C_c(X, ℝ) :=
        ⟨⟨fun x ↦ (g x : ℝ) * χ m x,
            (NNReal.continuous_coe.comp g.continuous).mul (χ m).continuous⟩,
          (χ m).hasCompactSupport.mul_left⟩
      have hφ_supp : tsupport φ ⊆ K (m + 1) :=
        (tsupport_mul_subset_right (f := fun x : X ↦ (g x : ℝ)) (g := ⇑(χ m))).trans
          ((hχsupp m).trans interior_subset)
      have hriesz : ∫ x, φ x ∂(μ : Measure X) = Λ φ := RealRMK.integral_rieszMeasure Λ φ
      change ∫ x, φ x ∂(μ : Measure X) = ((ν (m + 1)).testAgainstNN (g * χb m) : ℝ)
      rw [hriesz]
      change ∫ x, φ x ∂(ν (idxOf φ) : Measure X) = ((ν (m + 1)).testAgainstNN (g * χb m) : ℝ)
      rw [hval_at φ hφ_supp]
      let gb : X →ᵇ ℝ := bcfCoeReal (g * χb m)
      have hφ_eq_gb : (φ : X → ℝ) = gb := by
        ext x
        change (g x : ℝ) * χ m x = (g x : ℝ) * (χb m x : ℝ)
        rw [coe_cutoffBCNN_apply]
      have hgb_pos : gb.nnrealPart = g * χb m := by
        ext x
        change max ((g x : ℝ) * (χb m x : ℝ)) 0 = (g x : ℝ) * (χb m x : ℝ)
        rw [coe_cutoffBCNN_apply]
        exact max_eq_left (mul_nonneg (NNReal.coe_nonneg _) (hχIcc m x).1)
      have hgb_neg : (-gb).nnrealPart = 0 := by
        ext x
        change max (-((g x : ℝ) * (χb m x : ℝ))) 0 = 0
        rw [coe_cutoffBCNN_apply]
        exact max_eq_right (neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg _) (hχIcc m x).1))
      change ∫ x, φ x ∂(ν (m + 1) : Measure X) = _
      simp_rw [hφ_eq_gb]
      rw [integral_finiteMeasure_eq_sub_testAgainstNN (ν (m + 1)) gb, hgb_pos, hgb_neg,
        FiniteMeasure.testAgainstNN_zero, NNReal.coe_zero, sub_zero]
  exact ⟨Ψ, ⟨⟨hΨ_ind, hΨ_inj⟩, hrange ▸ hCompat_closed⟩⟩

/-- On a locally compact Polish Borel space `X`, `LocallyFiniteMeasure X` is completely
metrizable under the vague topology. -/
instance instIsCompletelyMetrizableSpace :
    IsCompletelyMetrizableSpace (LocallyFiniteMeasure X) :=
  let ⟨_, hΨ⟩ := exists_isClosedEmbedding_pi_finiteMeasure (X := X)
  hΨ.IsCompletelyMetrizableSpace

/-- On a locally compact Polish Borel space `X`, `LocallyFiniteMeasure X` is a Polish space under
the vague topology. -/
instance instPolishSpace : PolishSpace (LocallyFiniteMeasure X) :=
  let ⟨_, hΨ⟩ := exists_isClosedEmbedding_pi_finiteMeasure (X := X)
  hΨ.polishSpace

/-- Canonical complete metric on `LocallyFiniteMeasure X` whose induced topology coincides
definitionally with the vague topology. -/
@[instance_reducible]
def vagueMetricSpace : MetricSpace (LocallyFiniteMeasure X) :=
  TopologicalSpace.completelyMetrizableMetric (LocallyFiniteMeasure X)

/-- The topology induced by `vagueMetricSpace` is definitionally the vague topology on
`LocallyFiniteMeasure X`. -/
theorem vagueMetricSpace_toTopologicalSpace_eq :
    (vagueMetricSpace (X := X)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (LocallyFiniteMeasure X)) := by
  rfl

/-- `LocallyFiniteMeasure X` is complete with respect to `vagueMetricSpace`. -/
theorem completeSpace_vagueMetricSpace :
    @CompleteSpace (LocallyFiniteMeasure X) (vagueMetricSpace (X := X)).toUniformSpace :=
  TopologicalSpace.complete_completelyMetrizableMetric (LocallyFiniteMeasure X)

end PolishVague

section Witnesses

/-- Concrete non-vacuity witness: `LocallyFiniteMeasure ℝ` is a Polish space under the vague
topology. -/
theorem polishSpace_real : PolishSpace (LocallyFiniteMeasure ℝ) :=
  inferInstance

/-- Concrete non-vacuity witness: the uniformly vanishing constant densities `x ↦ 1 / (n + 1)` on
`ℝ` converge vaguely to `0 : LocallyFiniteMeasure ℝ`, even though each has infinite total mass on
`ℝ`. -/
theorem tendsto_ofDensity_real_witness :
    Tendsto
      (fun n : ℕ ↦
        ofDensity (volume : Measure ℝ) (fun _ : ℝ ↦ (1 : ℝ) / ((n : ℝ) + 1))
          (locallyIntegrable_const _))
      atTop (𝓝 (0 : LocallyFiniteMeasure ℝ)) := by
  rw [← ofDensity_zero (volume : Measure ℝ) (locallyIntegrable_const 0)]
  refine tendsto_ofDensity_of_dominated (volume : Measure ℝ)
    (fun n ↦ locallyIntegrable_const _) (locallyIntegrable_const 0)
    (fun n ↦ Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (fun K hK ↦ ⟨fun _ ↦ 1, integrableOn_const hK.measure_lt_top.ne,
      Eventually.of_forall fun n ↦ Eventually.of_forall fun _ ↦
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩)
    (Eventually.of_forall fun _ ↦ ?_)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end Witnesses

end MeasureTheory.LocallyFiniteMeasure
