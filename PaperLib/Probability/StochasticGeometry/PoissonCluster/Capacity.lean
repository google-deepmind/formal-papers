module

public import PaperLib.Probability.StochasticGeometry.PoissonCluster.Basic
public import PaperLib.Probability.StochasticGeometry.BooleanModel

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Boolean Capacity Functional and Comparison Bounds for Neyman–Scott Cluster Processes

This module establishes the exact Choquet hitting capacity functional for Boolean germ–grain sets
driven by stationary Neyman–Scott Poisson cluster processes on finite-dimensional real inner
product spaces, specializes to closed Euclidean balls in both extended (`ℝ≥0∞`) and real-valued
(`ℝ`) forms with outer Lebesgue integrability, proves stochastic domination by the matched-intensity
independent Poisson Boolean model, establishes monotonicity on compact sets and stationary
point-coverage formulas, and provides positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

In `PaperLib.ProbabilityTheory`:
- `IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess`: exact Choquet capacity functional
  for compact template grain `K₀` and compact test set `K`.
- `IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_closedBall`,
  `integrable_one_sub_exp_measure_closedBall_add`,
  `IsPoissonRandomMeasure.toReal_capacityFunctional_neymanScottProcess_closedBall`: closed-ball
  Boolean capacity formula in `ℝ≥0∞` and `ℝ` together with Lebesgue integrability of the outer
  cluster-hitting integrand.
- `IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_le_poisson`,
  `IsPoissonRandomMeasure.toReal_capacityFunctional_neymanScottProcess_le_poisson`: clustering
  comparison inequality showing that Neyman–Scott Boolean capacity is bounded above by the
  independent Poisson Boolean capacity of equal mean grain intensity.
- `IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_mono`,
  `IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_singleton`,
  `IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_singleton_zero`: monotonicity on
  compact test sets and translation-invariant point coverage at `K = {y}` and `K = {0}`.
- `IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_zero_daughter`,
  `neymanScottLaw_unitDisk_capacity_witness_euclidean`,
  `neymanScottProcess_zero_daughter_witness_euclidean`: positive and negative Boolean capacity
  witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

- Sung Nok Chiu, Dietrich Stoyan, Wilfrid S. Kendall, and Joseph Mecke, *Stochastic Geometry and
  its Applications*, 3rd ed., John Wiley & Sons, 2013, doi:10.1002/9781118658222.
- Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2017, doi:10.1017/9781316104477.
- Jerzy Neyman and Elizabeth L. Scott, *Statistical Approach to Problems of Cosmology*, J. R. Stat.
  Soc. Ser. B 20 (1958), 1–43, doi:10.1111/j.2517-6161.1958.tb00272.x.
- John F. C. Kingman, *Completely random measures*, Pacific J. Math. 21 (1967), 59–78,
  doi:10.2140/pjm.1967.21.59.
* Kaushlendra Pandey, Abhishek Gupta, *On the Coverage Performance of Boolean-Poisson Cluster
  Models for Wireless Sensor Networks*, arXiv:2001.11920 (2020) (source licensed under CC0 1.0).

## Tags

stochastic geometry, Neyman-Scott cluster process, Boolean model, Choquet capacity functional,
Poisson point process
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.ProbabilityTheory

section Helpers

private lemma one_sub_expNeg_le_self (u : ℝ≥0∞) :
    1 - (ENNReal.expNeg u : ℝ≥0∞) ≤ u := by
  rcases eq_or_ne u ∞ with rfl | hu
  · simp
  · lift u to ℝ≥0 using hu
    rw [ENNReal.expNeg_coe]
    change 1 - ENNReal.ofReal (Real.exp (-(u : ℝ))) ≤ (u : ℝ≥0∞)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(u : ℝ))])

private lemma one_sub_expNeg_eq_ofReal {u : ℝ≥0∞} (hu : u ≠ ∞) :
    1 - (ENNReal.expNeg u : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-u.toReal)) := by
  lift u to ℝ≥0 using hu
  rw [ENNReal.expNeg_coe, ENNReal.coe_toReal]
  change 1 - ENNReal.ofReal (Real.exp (-(u : ℝ))) = ENNReal.ofReal (1 - Real.exp (-(u : ℝ)))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]

private lemma toReal_one_sub_expNeg_ofReal {c : ℝ} (hc : 0 ≤ c) :
    (1 - (ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0∞)).toReal = 1 - Real.exp (-c) := by
  lift c to ℝ≥0 using hc
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.expNeg_coe]
  change (1 - ENNReal.ofReal (Real.exp (-(c : ℝ)))).toReal = 1 - Real.exp (-(c : ℝ))
  have hle : ENNReal.ofReal (Real.exp (-(c : ℝ))) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr c.val_nonneg))
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private lemma mem_preimage_add_hittingLocus_closedBall {E : Type*} [NormedAddCommGroup E]
    (x y : E) (R : ℝ) (K : Set E) :
    y ∈ (fun u : E ↦ x + u) ⁻¹'
        hittingLocus (fun z : E ↦ z +ᵥ Metric.closedBall (0 : E) R) K ↔
      y ∈ Metric.closedBall (-x) R + K := by
  simp only [mem_preimage, mem_hittingLocus_iff, Set.Nonempty, mem_inter_iff, mem_vadd_set,
    vadd_eq_add, Metric.mem_closedBall, dist_zero_right, Set.mem_add]
  constructor
  · rintro ⟨k, ⟨u, hu, rfl⟩, hk⟩
    refine ⟨-x - u, ?_, (x + y) + u, hk, by abel⟩
    rw [dist_eq_norm, show (-x - u) - (-x) = -u by abel, norm_neg]
    exact hu
  · rintro ⟨b, hb, k, hk, rfl⟩
    refine ⟨k, ⟨-x - b, ?_, by abel⟩, hk⟩
    rw [dist_eq_norm] at hb
    rw [show -x - b = -(b - (-x)) by abel, norm_neg]
    exact hb

private lemma preimage_add_hittingLocus_closedBall_eq {E : Type*} [NormedAddCommGroup E]
    (x : E) (R : ℝ) (K : Set E) :
    (fun u : E ↦ x + u) ⁻¹' hittingLocus (fun z : E ↦ z +ᵥ Metric.closedBall (0 : E) R) K =
      Metric.closedBall (-x) R + K :=
  Set.ext fun y ↦ mem_preimage_add_hittingLocus_closedBall x y R K

private lemma preimage_sub_hittingLocus_closedBall_eq {E : Type*} [NormedAddCommGroup E]
    (x : E) (R : ℝ) (K : Set E) :
    (fun u : E ↦ -x + u) ⁻¹' hittingLocus (fun z : E ↦ z +ᵥ Metric.closedBall (0 : E) R) K =
      Metric.closedBall x R + K := by
  simpa using preimage_add_hittingLocus_closedBall_eq (-x) R K

private lemma measurable_measure_closedBall_add {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (νd : Measure E) [SigmaFinite νd] (R : ℝ) {K : Set E} (hK : IsCompact K) :
    Measurable fun x : E ↦ νd (Metric.closedBall x R + K) := by
  let H : Set E := hittingLocus (fun z : E ↦ z +ᵥ Metric.closedBall (0 : E) R) K
  have hH : MeasurableSet H :=
    (isCompact_hittingLocus_vadd (isCompact_closedBall (0 : E) R) hK).isClosed.measurableSet
  let S : Set (E × E) := (fun q : E × E ↦ -q.1 + q.2) ⁻¹' H
  have hS : MeasurableSet S :=
    hH.preimage (continuous_fst.neg.add continuous_snd).measurable
  have heq : (fun x : E ↦ νd (Metric.closedBall x R + K)) =
      fun x : E ↦ ∫⁻ y, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂νd := by
    ext x
    have hsec : {y : E | (x, y) ∈ S} = Metric.closedBall x R + K := by
      rw [← preimage_sub_hittingLocus_closedBall_eq x R K]
      rfl
    have hind : (fun y : E ↦ S.indicator (1 : E × E → ℝ≥0∞) (x, y)) =
        (Metric.closedBall x R + K).indicator 1 := by
      ext y
      have hmem : (x, y) ∈ S ↔ y ∈ Metric.closedBall x R + K := by
        rw [← hsec]
        rfl
      by_cases hy : y ∈ Metric.closedBall x R + K <;> simp [hmem, hy]
    have hmeas_set : MeasurableSet (Metric.closedBall x R + K) := by
      rw [← preimage_sub_hittingLocus_closedBall_eq x R K]
      exact hH.preimage (continuous_const.add continuous_id).measurable
    rw [hind, lintegral_indicator_one hmeas_set]
  rw [heq]
  exact (measurable_one.indicator hS).lintegral_prod_right'

private lemma lintegral_neg_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f (-x) ∂(volume : Measure E) = ∫⁻ x : E, f x ∂(volume : Measure E) := by
  rw [← lintegral_map hf measurable_neg]
  change ∫⁻ x : E, f x ∂(volume : Measure E).neg = _
  rw [Measure.neg_eq_self]

private lemma lintegral_measure_preimage_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (νd : Measure E) [SigmaFinite νd] {H : Set E} (hH : MeasurableSet H) :
    ∫⁻ x : E, νd ((fun y : E ↦ x + y) ⁻¹' H) ∂(volume : Measure E) =
      νd Set.univ * volume H := by
  let S : Set (E × E) := (fun q : E × E ↦ q.1 + q.2) ⁻¹' H
  have hS : MeasurableSet S := hH.preimage measurable_add
  have hlhs : (∫⁻ x, νd ((fun y ↦ x + y) ⁻¹' H) ∂(volume : Measure E)) =
      ∫⁻ x, ∫⁻ y, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂νd ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    have hsec : {y : E | (x, y) ∈ S} = (fun y ↦ x + y) ⁻¹' H := rfl
    rw [← hsec]
    exact (lintegral_indicator_one (measurable_prodMk_left hS)).symm
  have hrhs : (∫⁻ y, ∫⁻ x, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume ∂νd) =
      νd Set.univ * volume H := by
    have hsec (y : E) : (∫⁻ x, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume) = volume H := by
      have hsec_x : {x : E | (x, y) ∈ S} = (fun x ↦ x + y) ⁻¹' H := rfl
      calc
        ∫⁻ x, S.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume
          = volume {x : E | (x, y) ∈ S} := lintegral_indicator_one (measurable_prodMk_right hS)
        _ = volume ((fun x ↦ x + y) ⁻¹' H) := by rw [hsec_x]
        _ = volume H := measure_preimage_add_right volume y H
    simp_rw [hsec]
    simp [mul_comm]
  rw [hlhs, lintegral_lintegral_swap (f := fun x y ↦ S.indicator (1 : E × E → ℝ≥0∞) (x, y))
    (measurable_one.indicator hS).aemeasurable, hrhs]

end Helpers

/-! ### General Neyman–Scott Boolean capacity functional -/

section BooleanCapacity

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma capacityFunctional_neymanScottProcess_of_sigmaFinite
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {Λp νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M (Λp.prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞)
    (hloc : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (neymanScottProcess M ω))
    (hint : ∀ᵐ ω ∂P, (neymanScottProcess M ω).IsIntegerValued)
    {K₀ K : Set E} (hK₀ : IsCompact K₀) (hK : IsCompact K) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) K =
      1 - (ENNReal.expNeg (∫⁻ x : E,
        (1 - (ENNReal.expNeg (νd ((fun y : E ↦ x + y) ⁻¹'
          hittingLocus (fun z : E ↦ z +ᵥ K₀) K)) : ℝ≥0∞)) ∂Λp) : ℝ≥0∞) := by
  let G : E → Set E := fun z ↦ z +ᵥ K₀
  let H : Set E := hittingLocus G K
  have hH_meas : MeasurableSet H := (isCompact_hittingLocus_vadd hK₀ hK).isClosed.measurableSet
  let g : E × Measure E → ℝ≥0∞ := fun p ↦ clusterPointMap p H
  have hg : Measurable g := (Measure.measurable_coe hH_meas).comp measurable_clusterPointMap
  let S : Set (E × Measure E) := {p | clusterPointMap p H ≠ 0}
  have hS : MeasurableSet S := (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage hg
  have hzero_iff (ω : Ω) : neymanScottProcess M ω H = 0 ↔ M ω S = 0 := by
    rw [neymanScottProcess_apply M ω hH_meas]
    change ∫⁻ p, g p ∂M ω = 0 ↔ M ω {p | g p ≠ 0} = 0
    rw [lintegral_eq_zero_iff hg, EventuallyEq, ae_iff]
    rfl
  have hae : ({ω | (germGrainSet G (neymanScottProcess M ω) ∩ K).Nonempty} : Set Ω) =ᵐ[P]
      {ω | M ω S = 0}ᶜ := by
    filter_upwards [hloc, hint] with ω hω_loc hω_int
    have : IsLocallyFiniteMeasure (neymanScottProcess M ω) := hω_loc
    simp only [mem_compl_iff, mem_ofPred_eq, ← hzero_iff ω]
    exact hω_int.germGrainSet_inter_nonempty_iff hH_meas
  let := h.isProbabilityMeasure
  have hm_zero : MeasurableSet {ω | M ω S = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hS).comp h.measurable) measurable_const
  rw [Measure.capacityFunctional_def, measure_congr hae, prob_compl_eq_one_sub hm_zero,
    ← P.laplaceFunctional_indicator_top h.measurable hS,
    h.laplaceFunctional_eq_expNeg (measurable_const.indicator hS)]
  have hind : (fun p : E × Measure E ↦
      1 - (ENNReal.expNeg (S.indicator (fun _ ↦ (∞ : ℝ≥0∞)) p) : ℝ≥0∞)) = S.indicator 1 := by
    ext p
    by_cases hp : p ∈ S <;> simp [hp]
  rw [hind, lintegral_indicator_one hS, Measure.prod_apply hS]
  congr 3
  refine lintegral_congr fun x ↦ ?_
  have hν_prm : IsPoissonRandomMeasure νd.poissonLaw id νd := isPoissonRandomMeasure_poissonLaw νd
  let Ax : Set E := (fun y : E ↦ x + y) ⁻¹' H
  have hAx : MeasurableSet Ax := hH_meas.preimage (measurable_const.add measurable_id)
  have hae_μ : ({μ : Measure E | (x, μ) ∈ S} : Set (Measure E)) =ᵐ[νd.poissonLaw]
      {μ : Measure E | μ Ax = 0}ᶜ := by
    filter_upwards [hν_prm.ae_lt_top MeasurableSet.univ hνd] with μ hμ
    have hμ' : μ Set.univ < ∞ := hμ
    simp only [S, mem_compl_iff, mem_ofPred_eq, clusterPointMap_of_lt_top (p := (x, μ)) hμ', Ax]
    rw [Measure.map_apply (by fun_prop : Measurable fun y : E ↦ x + y) hH_meas]
  have hm_μ : MeasurableSet {μ : Measure E | μ Ax = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hAx) measurable_const
  have hvoid : νd.poissonLaw {μ : Measure E | μ Ax = 0} = (ENNReal.expNeg (νd Ax) : ℝ≥0∞) := by
    simpa [Measure.voidProb_def] using hν_prm.voidProb_eq hAx
  change νd.poissonLaw {μ : Measure E | (x, μ) ∈ S} = _
  rw [measure_congr hae_μ, prob_compl_eq_one_sub hm_μ, hvoid]

/-- **Choquet capacity functional of a stationary Neyman–Scott Boolean model.** For a Poisson
germ–cluster process `M` on a finite-dimensional real inner product space `E` with parent intensity
`rate • volume` and finite-mass daughter intensity `νd`, the hitting probability of a compact set
`K` by the germ–grain union `⋃ z ∈ neymanScottProcess M ω, z +ᵥ K₀` equals
`1 - exp(-rate * ∫ (1 - exp(-νd ((fun y ↦ x + y) ⁻¹' hittingLocus (fun z ↦ z +ᵥ K₀) K))) dx)`. -/
theorem IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {K₀ K : Set E} (hK₀ : IsCompact K₀) (hK : IsCompact K) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) K =
      1 - (ENNReal.expNeg ((rate : ℝ≥0∞) * ∫⁻ x : E,
        (1 - (ENNReal.expNeg (νd ((fun y : E ↦ x + y) ⁻¹'
          hittingLocus (fun z : E ↦ z +ᵥ K₀) K)) : ℝ≥0∞)) ∂volume) : ℝ≥0∞) := by
  have : IsFiniteMeasureOnCompacts ((rate : ℝ≥0∞) • (volume : Measure E)) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.coe_ne_top
  rw [capacityFunctional_neymanScottProcess_of_sigmaFinite h hνd
    (IsPoissonRandomMeasure.ae_isLocallyFiniteMeasure_neymanScottProcess h hνd)
    (IsPoissonRandomMeasure.ae_isIntegerValued_neymanScottProcess h hνd) hK₀ hK,
    lintegral_smul_measure, smul_eq_mul]

/-- **Closed-ball Boolean capacity formula (`ℝ≥0∞` form) for Neyman–Scott cluster processes.**
When the template grain is a closed ball `Metric.closedBall 0 R`, reflection invariance
of Lebesgue volume expresses the capacity functional of any compact test set `K` in terms of the
Minkowski sums `Metric.closedBall x R + K`. -/
theorem IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_closedBall
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {R : ℝ} {K : Set E} (hK : IsCompact K) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ Metric.closedBall (0 : E) R)
          (neymanScottProcess M ω)) K =
      1 - (ENNReal.expNeg ((rate : ℝ≥0∞) * ∫⁻ x : E,
        (1 - (ENNReal.expNeg (νd (Metric.closedBall x R + K)) : ℝ≥0∞)) ∂volume) : ℝ≥0∞) := by
  rw [IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess h hνd
    (isCompact_closedBall (0 : E) R) hK]
  simp_rw [preimage_add_hittingLocus_closedBall_eq]
  have hmeas : Measurable fun x : E ↦
      1 - (ENNReal.expNeg (νd (Metric.closedBall x R + K)) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_measure_closedBall_add νd R hK)))
  rw [lintegral_neg_volume hmeas]

/-- **Lebesgue integrability of the outer closed-ball cluster-hitting integrand.** For any
finite-mass daughter measure `νd`, radius `R : ℝ`, and compact test set `K : Set E`, the function
`x ↦ 1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal)` is integrable with respect to
Lebesgue volume on `E`. -/
theorem integrable_one_sub_exp_measure_closedBall_add
    {νd : Measure E} [SigmaFinite νd] (hνd : νd Set.univ < ∞)
    (R : ℝ) {K : Set E} (hK : IsCompact K) :
    Integrable (fun x : E ↦ 1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal))
      (volume : Measure E) := by
  have hf_meas : Measurable fun x : E ↦
      1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal) :=
    measurable_const.sub (Real.measurable_exp.comp
      (Measurable.neg (Measurable.ennreal_toReal (measurable_measure_closedBall_add νd R hK))))
  obtain ⟨M, hKM⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hsub (x : E) : Metric.closedBall x R + K ⊆ Metric.closedBall x (R + M) := by
    rintro y ⟨b, hb, k, hk, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hb ⊢
    have hk' : ‖k‖ ≤ M := by simpa [dist_zero_right] using hKM hk
    calc
      ‖b + k - x‖ = ‖(b - x) + k‖ := by abel_nf
      _ ≤ ‖b - x‖ + ‖k‖ := norm_add_le _ _
      _ ≤ R + M := add_le_add hb hk'
  let g : E → ℝ := fun x ↦ (νd (Metric.closedBall x (R + M))).toReal
  have hg_meas_enn : Measurable fun x : E ↦ νd (Metric.closedBall x (R + M)) := by
    have heq : (fun x : E ↦ νd (Metric.closedBall x (R + M))) =
        fun x : E ↦ νd (Metric.closedBall x (R + M) + {(0 : E)}) := by
      ext x; simp
    rw [heq]
    exact measurable_measure_closedBall_add νd (R + M) isCompact_singleton
  have hg_meas : Measurable g := hg_meas_enn.ennreal_toReal
  have hg_lintegral : (∫⁻ x : E, ‖g x‖ₑ ∂(volume : Measure E)) < ∞ := by
    have heq_enorm : (fun x : E ↦ ‖g x‖ₑ) = fun x : E ↦ νd (Metric.closedBall x (R + M)) := by
      ext x
      have hfin : νd (Metric.closedBall x (R + M)) ≠ ∞ :=
        ne_top_of_le_ne_top hνd.ne (measure_mono (subset_univ _))
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    rw [heq_enorm]
    let S' : Set (E × E) := {q : E × E | dist q.2 q.1 ≤ R + M}
    have hS' : MeasurableSet S' :=
      isClosed_le (continuous_snd.dist continuous_fst) continuous_const |>.measurableSet
    have hlhs : (∫⁻ x : E, νd (Metric.closedBall x (R + M)) ∂volume) =
        ∫⁻ x : E, ∫⁻ y : E, S'.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂νd ∂volume := by
      refine lintegral_congr fun x ↦ ?_
      have hsec : {y : E | (x, y) ∈ S'} = Metric.closedBall x (R + M) := rfl
      rw [← hsec]
      exact (lintegral_indicator_one (measurable_prodMk_left hS')).symm
    have hrhs : (∫⁻ y : E, ∫⁻ x : E, S'.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume ∂νd) =
        νd Set.univ * volume (Metric.closedBall (0 : E) (R + M)) := by
      have hsec (y : E) : (∫⁻ x : E, S'.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume) =
          volume (Metric.closedBall (0 : E) (R + M)) := by
        have hsec_x : {x : E | (x, y) ∈ S'} = Metric.closedBall y (R + M) := by
          ext x; simp [S', dist_comm]
        have hball : Metric.closedBall y (R + M) = y +ᵥ Metric.closedBall (0 : E) (R + M) := by
          ext x
          simp only [Metric.mem_closedBall, mem_vadd_set, vadd_eq_add, dist_eq_norm]
          exact ⟨fun hx ↦ ⟨x - y, by simpa using hx, add_sub_cancel y x⟩,
            fun ⟨u, hu, hxu⟩ ↦ by rw [← hxu]; simpa using hu⟩
        calc
          ∫⁻ x : E, S'.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume
            = volume {x : E | (x, y) ∈ S'} := lintegral_indicator_one (measurable_prodMk_right hS')
          _ = volume (Metric.closedBall y (R + M)) := by rw [hsec_x]
          _ = volume (Metric.closedBall (0 : E) (R + M)) := by rw [hball, measure_vadd]
      simp_rw [hsec]
      simp [mul_comm]
    rw [hlhs, lintegral_lintegral_swap (f := fun x y ↦ S'.indicator (1 : E × E → ℝ≥0∞) (x, y))
      (measurable_one.indicator hS').aemeasurable, hrhs]
    exact ENNReal.mul_lt_top hνd (isCompact_closedBall (0 : E) (R + M)).measure_lt_top
  have hg_int : Integrable g (volume : Measure E) :=
    ⟨hg_meas.aestronglyMeasurable, hg_lintegral⟩
  refine hg_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  set u : ℝ := (νd (Metric.closedBall x R + K)).toReal
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hf_nonneg : 0 ≤ 1 - Real.exp (-u) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0))
  have hf_le_u : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  have hu_le_g : u ≤ g x :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top hνd.ne (measure_mono (subset_univ _)))
      (measure_mono (hsub x))
  rw [Real.norm_of_nonneg hf_nonneg]
  exact hf_le_u.trans hu_le_g

/-- **Closed-ball Boolean capacity formula (`ℝ` form) for Neyman–Scott cluster processes.** For any
radius `R : ℝ` and compact test set `K : Set E`, the real-valued Choquet capacity equals
`1 - Real.exp (-(rate : ℝ) * ∫ x, (1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal)) ∂vol)`.
-/
theorem IsPoissonRandomMeasure.toReal_capacityFunctional_neymanScottProcess_closedBall
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {R : ℝ} {K : Set E} (hK : IsCompact K) :
    (P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ Metric.closedBall (0 : E) R)
          (neymanScottProcess M ω)) K).toReal =
      1 - Real.exp (-(rate : ℝ) * ∫ x : E,
        (1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal)) ∂volume) := by
  rw [IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_closedBall h hνd hK]
  have heq_integrand : (fun x : E ↦
      1 - (ENNReal.expNeg (νd (Metric.closedBall x R + K)) : ℝ≥0∞)) =
      fun x : E ↦ ENNReal.ofReal (1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal)) := by
    ext x
    exact one_sub_expNeg_eq_ofReal (ne_top_of_le_ne_top hνd.ne (measure_mono (subset_univ _)))
  have hf_int := integrable_one_sub_exp_measure_closedBall_add hνd R hK
  have hf_nonneg : ∀ x : E, 0 ≤ 1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal) :=
    fun x ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hint_eq : (∫⁻ x : E,
      ENNReal.ofReal (1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal)) ∂volume) =
      ENNReal.ofReal (∫ x : E,
        (1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal)) ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg)).symm
  have hI_nonneg : 0 ≤ ∫ x : E,
      (1 - Real.exp (-(νd (Metric.closedBall x R + K)).toReal)) ∂volume :=
    integral_nonneg hf_nonneg
  have hrate_eq : (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  rw [heq_integrand, hint_eq, hrate_eq, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
    toReal_one_sub_expNeg_ofReal (mul_nonneg (NNReal.coe_nonneg rate) hI_nonneg), neg_mul]

end BooleanCapacity

/-! ### Comparison, monotonicity, and stationary point coverage -/

section ComparisonAndPointCoverage

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Clustering comparison inequality (`ℝ≥0∞` form).** The Choquet capacity functional of a
stationary Neyman–Scott Boolean model with parent rate `rate` and finite-mass daughter measure `νd`
is bounded above by that of an independent Poisson Boolean model with matched mean grain intensity
`(rate * νd Set.univ) • volume`. -/
theorem IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_le_poisson
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {K₀ K : Set E} (hK₀ : IsCompact K₀) (hK : IsCompact K) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) K ≤
      1 - (ENNReal.expNeg ((rate : ℝ≥0∞) * νd Set.univ *
        volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K)) : ℝ≥0∞) := by
  rw [IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess h hνd hK₀ hK]
  refine ENNReal.monotone_one_sub_expNeg ?_
  rw [mul_assoc]
  gcongr
  have hH_meas : MeasurableSet (hittingLocus (fun z : E ↦ z +ᵥ K₀) K) :=
    (isCompact_hittingLocus_vadd hK₀ hK).isClosed.measurableSet
  calc
    ∫⁻ x : E, (1 - (ENNReal.expNeg (νd ((fun y : E ↦ x + y) ⁻¹'
        hittingLocus (fun z : E ↦ z +ᵥ K₀) K)) : ℝ≥0∞)) ∂volume
      ≤ ∫⁻ x : E, νd ((fun y : E ↦ x + y) ⁻¹'
          hittingLocus (fun z : E ↦ z +ᵥ K₀) K) ∂volume :=
        lintegral_mono fun x ↦ one_sub_expNeg_le_self _
    _ = νd Set.univ * volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K) :=
        lintegral_measure_preimage_add νd hH_meas

/-- **Clustering comparison inequality (`ℝ` form).** Real-valued upper bound comparing the
Neyman–Scott Boolean capacity of a compact set `K` against the matched-intensity Poisson Boolean
capacity `1 - Real.exp (-(rate : ℝ) * (νd Set.univ).toReal * (volume (hittingLocus ... K)).toReal)`.
-/
theorem IsPoissonRandomMeasure.toReal_capacityFunctional_neymanScottProcess_le_poisson
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {K₀ K : Set E} (hK₀ : IsCompact K₀) (hK : IsCompact K) :
    (P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) K).toReal ≤
      1 - Real.exp (-(rate : ℝ) * (νd Set.univ).toReal *
        (volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K)).toReal) := by
  have hle :=
    IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_le_poisson h hνd hK₀ hK
  have hrhs_ne_top : (1 - (ENNReal.expNeg ((rate : ℝ≥0∞) * νd Set.univ *
      volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K)) : ℝ≥0∞)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle
  have hvol_ne_top : volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K) ≠ ∞ :=
    (isCompact_hittingLocus_vadd hK₀ hK).measure_lt_top.ne
  have hprod_eq : (rate : ℝ≥0∞) * νd Set.univ * volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K) =
      ENNReal.ofReal ((rate : ℝ) * (νd Set.univ).toReal *
        (volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K)).toReal) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg rate) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (NNReal.coe_nonneg rate), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal hνd.ne, ENNReal.ofReal_toReal hvol_ne_top]
  have hprod_nonneg : 0 ≤ (rate : ℝ) * (νd Set.univ).toReal *
      (volume (hittingLocus (fun z : E ↦ z +ᵥ K₀) K)).toReal :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg rate) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  rw [hprod_eq, toReal_one_sub_expNeg_ofReal hprod_nonneg] at htoReal
  simpa [neg_mul] using htoReal

/-- **Monotonicity of the Neyman–Scott Boolean capacity functional on compact sets.** For any fixed
compact template grain `K₀ : Set E`, `K ↦ P.capacityFunctional ... K` is monotone with respect to
inclusion of compact test sets `K₁ ⊆ K₂`. -/
theorem IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_mono
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {K₀ K₁ K₂ : Set E}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK : K₁ ⊆ K₂) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) K₁ ≤
      P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) K₂ := by
  rw [IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess h hνd hK₀ hK₁,
    IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess h hνd hK₀ hK₂]
  refine ENNReal.monotone_one_sub_expNeg (mul_le_mul_right (lintegral_mono fun x ↦ ?_) _)
  exact ENNReal.monotone_one_sub_expNeg
    (measure_mono (preimage_mono (hittingLocus_mono _ hK)))

/-- **Stationary point-coverage probability of a Neyman–Scott Boolean model.** For every location
`y : E`, the point-coverage probability `P {ω | y ∈ ⋃ z ∈ neymanScottProcess M ω, z +ᵥ K₀}` is
independent of `y` and equals
`1 - exp(-rate * ∫ (1 - exp(-νd (x +ᵥ (-K₀)))) dx)`. -/
theorem IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_singleton
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {K₀ : Set E} (hK₀ : IsCompact K₀) (y : E) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) {y} =
      1 - (ENNReal.expNeg ((rate : ℝ≥0∞) * ∫⁻ x : E,
        (1 - (ENNReal.expNeg (νd (x +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume) : ℝ≥0∞) := by
  rw [IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess h hνd hK₀ isCompact_singleton]
  have hpre (x : E) : (fun u : E ↦ x + u) ⁻¹' hittingLocus (fun z : E ↦ z +ᵥ K₀) {y} =
      (y - x) +ᵥ (-K₀) := by
    ext u
    simp only [mem_preimage, hittingLocus_singleton, mem_vadd_set, vadd_eq_add, Set.mem_neg]
    exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨-k, by simpa using hk, by rw [← hxk]; abel⟩,
      fun ⟨z, hz, hxz⟩ ↦ ⟨-z, hz, by rw [← hxz]; abel⟩⟩
  simp_rw [hpre]
  have hmeas_vadd : Measurable fun x : E ↦ 1 - (ENNReal.expNeg (νd (x +ᵥ (-K₀))) : ℝ≥0∞) := by
    let H : Set E := -K₀
    have hH : MeasurableSet H := hK₀.neg.isClosed.measurableSet
    let S : Set (E × E) := (fun q : E × E ↦ -q.1 + q.2) ⁻¹' H
    have hS : MeasurableSet S := hH.preimage (continuous_fst.neg.add continuous_snd).measurable
    have heq (x : E) : νd (x +ᵥ (-K₀)) =
        ∫⁻ u, S.indicator (1 : E × E → ℝ≥0∞) (x, u) ∂νd := by
      have hsec : {u : E | (x, u) ∈ S} = x +ᵥ (-K₀) := by
        ext u
        simp only [S, H, mem_ofPred_eq, mem_preimage, Set.mem_neg, mem_vadd_set, vadd_eq_add]
        exact ⟨fun hxu ↦ ⟨-x + u, hxu, by abel⟩,
          fun ⟨z, hz, hxz⟩ ↦ by rw [← hxz]; simpa using hz⟩
      rw [← hsec]
      exact (lintegral_indicator_one (measurable_prodMk_left hS)).symm
    simp_rw [heq]
    exact measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_one.indicator hS).lintegral_prod_right'))
  have hshift : (∫⁻ x : E, (1 - (ENNReal.expNeg (νd ((y - x) +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume) =
      ∫⁻ x : E, (1 - (ENNReal.expNeg (νd (x +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume := by
    have h1 : (∫⁻ x : E, (1 - (ENNReal.expNeg (νd ((y + (-x)) +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume) =
        ∫⁻ x : E, (1 - (ENNReal.expNeg (νd ((y + x) +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume :=
      lintegral_neg_volume (hmeas_vadd.comp (measurable_const.add measurable_id))
    have h2 : (∫⁻ x : E, (1 - (ENNReal.expNeg (νd ((y + x) +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume) =
        ∫⁻ x : E, (1 - (ENNReal.expNeg (νd (x +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume :=
      lintegral_add_left_eq_self
        (fun x : E ↦ 1 - (ENNReal.expNeg (νd (x +ᵥ (-K₀))) : ℝ≥0∞)) y
    simpa only [sub_eq_add_neg] using h1.trans h2
  rw [hshift]

/-- **Origin point-coverage probability of a Neyman–Scott Boolean model.** Specialization of
`IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_singleton` to `K = {0}`. -/
theorem IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_singleton_zero
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)}
    {rate : ℝ≥0} {νd : Measure E} [SigmaFinite νd]
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod νd.poissonLaw))
    (hνd : νd Set.univ < ∞) {K₀ : Set E} (hK₀ : IsCompact K₀) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) {0} =
      1 - (ENNReal.expNeg ((rate : ℝ≥0∞) * ∫⁻ x : E,
        (1 - (ENNReal.expNeg (νd (x +ᵥ (-K₀))) : ℝ≥0∞)) ∂volume) : ℝ≥0∞) :=
  IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_singleton h hνd hK₀ 0

/-- **Zero-daughter vanishing law.** When the daughter intensity measure vanishes (`νd = 0`), the
Boolean capacity functional of `neymanScottProcess M` vanishes on every compact test set `K`. -/
theorem IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_zero_daughter
    {P : Measure Ω} {M : Ω → Measure (E × Measure E)} {rate : ℝ≥0}
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure E)).prod (0 : Measure E).poissonLaw))
    {K₀ K : Set E} (hK₀ : IsCompact K₀) (hK : IsCompact K) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : E ↦ z +ᵥ K₀) (neymanScottProcess M ω)) K = 0 := by
  rw [IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess h
    (by simp : (0 : Measure E) Set.univ < ∞) hK₀ hK]
  simp

end ComparisonAndPointCoverage

/-! ### Domain-authentic witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Positive witness on `EuclideanSpace ℝ (Fin 2)`.** Under the canonical unit-rate Neyman–Scott
process with unit Dirac daughter intensity `νd = (1 : ℝ≥0∞) • Measure.dirac 0`, the closed-ball
Boolean capacity of `{0}` at radius `1` equals `1 - Real.exp (-(1 - Real.exp (-1)) * Real.pi)`,
which lies strictly between `0` and `1` and strictly below the matched-intensity Poisson Boolean
upper bound `1 - Real.exp (-Real.pi)`. -/
theorem neymanScottLaw_unitDisk_capacity_witness_euclidean :
    let Λp : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 : ℝ≥0) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    let νd : Measure (EuclideanSpace ℝ (Fin 2)) := (1 : ℝ≥0) • Measure.dirac 0
    let cap : ℝ :=
      ((neymanScottLaw Λp νd).capacityFunctional
        (fun ξ ↦ germGrainSet
          (fun z : EuclideanSpace ℝ (Fin 2) ↦
            z +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (neymanScottProcess id ξ)) {0}).toReal
    cap = 1 - Real.exp (-(1 - Real.exp (-1)) * Real.pi) ∧
      0 < cap ∧ cap < 1 - Real.exp (-Real.pi) ∧ cap < 1 := by
  intro Λp νd cap
  have hνd : νd Set.univ < ∞ := by simp [νd]
  have hprm : IsPoissonRandomMeasure (neymanScottLaw Λp νd) id
      ((((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        νd.poissonLaw) := by
    have h0 := isPoissonRandomMeasure_neymanScottLaw Λp νd
    rwa [neymanScottGermIntensity_def] at h0
  have hcap_eq : cap = 1 - Real.exp (-(1 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2),
      (1 - Real.exp (-(νd (Metric.closedBall x 1 + {0})).toReal)) ∂volume) := by
    dsimp [cap]
    exact IsPoissonRandomMeasure.toReal_capacityFunctional_neymanScottProcess_closedBall
      hprm hνd isCompact_singleton
  have hint_fn : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 - Real.exp (-(νd (Metric.closedBall x 1 + {0})).toReal)) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun _ ↦ 1 - Real.exp (-1)) := by
    ext x
    have hadd : Metric.closedBall x 1 + ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        Metric.closedBall x 1 := by simp
    rw [hadd]
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall x 1 := by
        simpa [Metric.mem_closedBall, dist_comm] using hx
      simp [νd, hx, Measure.dirac_apply' _ measurableSet_closedBall, h0]
    · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Metric.closedBall x 1 := by
        simpa [Metric.mem_closedBall, dist_comm] using hx
      simp [νd, hx, Measure.dirac_apply' _ measurableSet_closedBall, h0]
  have hint_val : (∫ x : EuclideanSpace ℝ (Fin 2),
      (1 - Real.exp (-(νd (Metric.closedBall x 1 + {0})).toReal)) ∂volume) =
      (1 - Real.exp (-1)) * Real.pi := by
    rw [hint_fn, integral_indicator measurableSet_closedBall, setIntegral_const,
      smul_eq_mul, mul_comm, Measure.real_def, EuclideanSpace.volume_closedBall_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  have hcap_exact : cap = 1 - Real.exp (-(1 - Real.exp (-1)) * Real.pi) := by
    rw [hcap_eq, hint_val]
    ring_nf
  have hexp1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harg_pos : 0 < (1 - Real.exp (-1)) * Real.pi :=
    mul_pos (sub_pos.mpr hexp1_lt) hpi_pos
  have harg_lt : (1 - Real.exp (-1)) * Real.pi < Real.pi :=
    mul_lt_of_lt_one_left hpi_pos (sub_lt_self 1 hexp1_pos)
  refine ⟨hcap_exact, ?_, ?_, ?_⟩
  · rw [hcap_exact, show -(1 - Real.exp (-1)) * Real.pi = -((1 - Real.exp (-1)) * Real.pi) by ring]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr harg_pos))
  · rw [hcap_exact, show -(1 - Real.exp (-1)) * Real.pi = -((1 - Real.exp (-1)) * Real.pi) by ring]
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg harg_lt)) 1
  · rw [hcap_exact]
    exact sub_lt_self 1 (Real.exp_pos _)

/-- **Negative witness on `EuclideanSpace ℝ (Fin 2)`.** When the daughter intensity measure vanishes
(`νd = 0`), the Boolean capacity functional of `neymanScottProcess M` vanishes on every compact
test set `K`. -/
theorem neymanScottProcess_zero_daughter_witness_euclidean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)))}
    {rate : ℝ≥0}
    (h : IsPoissonRandomMeasure P M
      (((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        (0 : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw))
    {K₀ K : Set (EuclideanSpace ℝ (Fin 2))} (hK₀ : IsCompact K₀) (hK : IsCompact K) :
    P.capacityFunctional
        (fun ω ↦ germGrainSet (fun z : EuclideanSpace ℝ (Fin 2) ↦ z +ᵥ K₀)
          (neymanScottProcess M ω)) K = 0 :=
  IsPoissonRandomMeasure.capacityFunctional_neymanScottProcess_zero_daughter h hK₀ hK

end Witnesses

end PaperLib.ProbabilityTheory
