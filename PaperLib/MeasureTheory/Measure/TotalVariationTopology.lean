module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.Coupling.PseudoMinorization
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Discrete
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Total Variation Metric, Topology, Covariance Stability, and Finite-Support Weak Density

This module develops the metric and topological structure induced on `ProbabilityMeasure Ω` by
Mathlib's total variation distance `tvDist` (with normalization `tvDist μ ν ∈ [0, 2]`), compares it
with the weak topology, identifies both topologies with the Euclidean simplex topology on finite
discrete spaces, establishes convexity and mixture identities for total variation distance and
covariance, and proves weak density of finitely supported probability measures on second-countable
pseudometric spaces.

## Main declarations

- **Total variation metric and topology**:
  `MeasureTheory.ProbabilityMeasure.tvMetricSpace`, `MeasureTheory.ProbabilityMeasure.tvTopology`,
  `MeasureTheory.ProbabilityMeasure.tvMetricSpace_dist`,
  `MeasureTheory.ProbabilityMeasure.tvMetricSpace_edist`,
  `MeasureTheory.ProbabilityMeasure.tvTopology_def`,
  `MeasureTheory.ProbabilityMeasure.isOpen_tvTopology_iff`,
  `MeasureTheory.ProbabilityMeasure.mem_tvInterior_iff`.
- **Comparison with the weak topology**:
  `MeasureTheory.ProbabilityMeasure.continuous_id_tvTopology_weak`,
  `MeasureTheory.ProbabilityMeasure.tvTopology_le_weak`,
  `MeasureTheory.ProbabilityMeasure.weakInterior_subset_tvInterior`,
  `MeasureTheory.ProbabilityMeasure.weakInterior_eq_empty_of_tvInterior_eq_empty`.
- **Finite discrete coincidence and probability simplex**:
  `MeasureTheory.ProbabilityMeasure.toMassVector`,
  `MeasureTheory.ProbabilityMeasure.toMassVector_def`,
  `MeasureTheory.ProbabilityMeasure.toMassVector_apply`,
  `MeasureTheory.ProbabilityMeasure.toMassVector_nonneg`,
  `MeasureTheory.ProbabilityMeasure.sum_toMassVector`,
  `MeasureTheory.ProbabilityMeasure.toMassVector_injective`,
  `MeasureTheory.ProbabilityMeasure.tvDist_eq_sum_abs_toMassVector`,
  `MeasureTheory.ProbabilityMeasure.tvTopology_eq_weak_of_finite`,
  `MeasureTheory.ProbabilityMeasure.isEmbedding_toMassVector`,
  `MeasureTheory.ProbabilityMeasure.range_toMassVector`,
  `MeasureTheory.ProbabilityMeasure.homeomorphSimplex`,
  `MeasureTheory.ProbabilityMeasure.homeomorphSimplex_apply`,
  `MeasureTheory.ProbabilityMeasure.homeomorphSimplex_symm_apply`,
  `MeasureTheory.ProbabilityMeasure.convex_image_toMassVector_iff`.
- **Convex combinations and total variation distance**:
  `MeasureTheory.ProbabilityMeasure.ofReal_add_ofReal_one_sub`,
  `MeasureTheory.ProbabilityMeasure.convex_toMeasure_iff_convexComb`,
  `MeasureTheory.ProbabilityMeasure.convex_toMeasure_iff_real`,
  `MeasureTheory.ProbabilityMeasure.tvDist_convexComb_left`,
  `MeasureTheory.ProbabilityMeasure.tvDist_convexComb_left_le`,
  `MeasureTheory.ProbabilityMeasure.tvDist_convexComb_right`,
  `MeasureTheory.ProbabilityMeasure.tvDist_convexComb_right_le`.
- **Total-variation Lipschitz continuity and mixture decomposition of covariance**:
  `ProbabilityTheory.abs_covariance_sub_covariance_le_mul_tvDist`,
  `ProbabilityTheory.abs_covariance_sub_covariance_le_three_mul_tvDist`,
  `ProbabilityTheory.integral_convexComb`,
  `ProbabilityTheory.integral_mul_sub_mul_integral_convexComb`,
  `ProbabilityTheory.covariance_convexComb`.
- **Weak density of finitely supported probability measures**:
  `MeasureTheory.ProbabilityMeasure.exists_finset_support_mem_nhds`.
- **Witnesses**:
  `MeasureTheory.ProbabilityMeasure.tvTopology_lt_weak_real`,
  `MeasureTheory.ProbabilityMeasure.tvTopology_eq_weak_bool`.

## References

* Jonathan Root, Mark Kon, *The Topology of Negatively Associated Distributions*,
  arXiv:2304.09737 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

namespace ProbabilityMeasure

/-! ### 1. Total variation metric and topology on `ProbabilityMeasure Ω` -/

section TVMetric

variable (Ω : Type*) [MeasurableSpace Ω]

/-- The **total variation metric space** on `ProbabilityMeasure Ω`, with real distance
`tvDist (μ : Measure Ω) (ν : Measure Ω)` and extended distance
`etvDist (μ : Measure Ω) (ν : Measure Ω)`. Declared as a `def` rather than an `instance` because
`ProbabilityMeasure Ω` already carries the weak topology when `Ω` is a topological space. -/
@[instance_reducible]
def tvMetricSpace : MetricSpace (ProbabilityMeasure Ω) where
  dist μ ν := tvDist (μ : Measure Ω) (ν : Measure Ω)
  dist_self μ := tvDist_self (μ : Measure Ω)
  dist_comm μ ν := tvDist_comm (μ : Measure Ω) (ν : Measure Ω)
  dist_triangle μ ν ξ := tvDist_triangle (μ : Measure Ω) (ν : Measure Ω) (ξ : Measure Ω)
  edist μ ν := etvDist (μ : Measure Ω) (ν : Measure Ω)
  edist_dist μ ν := (ofReal_tvDist (μ : Measure Ω) (ν : Measure Ω)).symm
  eq_of_dist_eq_zero h := toMeasure_injective (tvDist_eq_zero_iff.mp h)

/-- The **total variation topology** on `ProbabilityMeasure Ω`, induced by `tvMetricSpace Ω`. -/
@[instance_reducible]
def tvTopology : TopologicalSpace (ProbabilityMeasure Ω) :=
  (tvMetricSpace Ω).toUniformSpace.toTopologicalSpace

variable {Ω}

@[simp]
theorem tvMetricSpace_dist (μ ν : ProbabilityMeasure Ω) :
    @dist _ (tvMetricSpace Ω).toDist μ ν = tvDist (μ : Measure Ω) (ν : Measure Ω) := by rfl

@[simp]
theorem tvMetricSpace_edist (μ ν : ProbabilityMeasure Ω) :
    @edist _ (tvMetricSpace Ω).toEDist μ ν = etvDist (μ : Measure Ω) (ν : Measure Ω) := by rfl

theorem tvTopology_def :
    tvTopology Ω = (tvMetricSpace Ω).toUniformSpace.toTopologicalSpace := by rfl

/-- Open sets in the total variation topology are characterized by `tvDist` open balls. -/
theorem isOpen_tvTopology_iff (S : Set (ProbabilityMeasure Ω)) :
    @IsOpen _ (tvTopology Ω) S ↔
      ∀ μ ∈ S, ∃ ε > 0, ∀ ν : ProbabilityMeasure Ω,
        tvDist (μ : Measure Ω) (ν : Measure Ω) < ε → ν ∈ S := by
  let _ : MetricSpace (ProbabilityMeasure Ω) := tvMetricSpace Ω
  rw [tvTopology_def, Metric.isOpen_iff]
  constructor
  · intro h μ hμ
    obtain ⟨ε, hε, hball⟩ := h μ hμ
    refine ⟨ε, hε, fun ν hν ↦ hball ?_⟩
    simpa [Metric.mem_ball, dist_comm, tvMetricSpace_dist] using hν
  · intro h μ hμ
    obtain ⟨ε, hε, hball⟩ := h μ hμ
    refine ⟨ε, hε, fun ν hν ↦ hball ν ?_⟩
    simpa [Metric.mem_ball, dist_comm, tvMetricSpace_dist] using hν

/-- Membership in the total variation interior is characterized by containment of a positive-radius
`tvDist` ball. -/
theorem mem_tvInterior_iff {S : Set (ProbabilityMeasure Ω)} {μ : ProbabilityMeasure Ω} :
    μ ∈ @interior _ (tvTopology Ω) S ↔
      ∃ ε > 0, ∀ ν : ProbabilityMeasure Ω,
        tvDist (μ : Measure Ω) (ν : Measure Ω) < ε → ν ∈ S := by
  let _ : MetricSpace (ProbabilityMeasure Ω) := tvMetricSpace Ω
  rw [tvTopology_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    refine ⟨ε, hε, fun ν hν ↦ hball ?_⟩
    simpa [Metric.mem_ball, dist_comm, tvMetricSpace_dist] using hν
  · rintro ⟨ε, hε, hball⟩
    refine ⟨ε, hε, fun ν hν ↦ hball ν ?_⟩
    simpa [Metric.mem_ball, dist_comm, tvMetricSpace_dist] using hν

end TVMetric

/-! ### 2. Comparison with the weak topology -/

section WeakComparison

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- The identity map from `ProbabilityMeasure Ω` equipped with the total variation topology to
`ProbabilityMeasure Ω` equipped with the weak topology is continuous. -/
theorem continuous_id_tvTopology_weak :
    @Continuous (ProbabilityMeasure Ω) (ProbabilityMeasure Ω) (tvTopology Ω) inferInstance id := by
  rw [@continuous_iff_forall_continuous_integral Ω _ _ _ (ProbabilityMeasure Ω) (tvTopology Ω) id]
  intro f
  rw [tvTopology_def]
  rw [@Metric.continuous_iff (ProbabilityMeasure Ω) ℝ (tvMetricSpace Ω).toPseudoMetricSpace _]
  intro μ ε hε
  refine ⟨ε / (‖f‖ + 1), div_pos hε (by positivity), fun ν hν ↦ ?_⟩
  rw [Real.dist_eq]
  have hf_meas : Measurable (f : Ω → ℝ) := f.continuous.measurable
  have hbound : ∀ x : Ω, |f x| ≤ ‖f‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have htv : |∫ x, f x ∂(ν : Measure Ω) - ∫ x, f x ∂(μ : Measure Ω)| ≤
      ‖f‖ * tvDist (ν : Measure Ω) (μ : Measure Ω) :=
    abs_integral_sub_le_mul_tvDist hf_meas hbound
  have hnorm_lt : ‖f‖ < ‖f‖ + 1 := lt_add_one ‖f‖
  have hdist : tvDist (ν : Measure Ω) (μ : Measure Ω) < ε / (‖f‖ + 1) := by
    simpa [tvMetricSpace_dist] using hν
  calc |∫ x, f x ∂(ν : Measure Ω) - ∫ x, f x ∂(μ : Measure Ω)|
      ≤ ‖f‖ * tvDist (ν : Measure Ω) (μ : Measure Ω) := htv
    _ ≤ (‖f‖ + 1) * tvDist (ν : Measure Ω) (μ : Measure Ω) :=
        mul_le_mul_of_nonneg_right hnorm_lt.le tvDist_nonneg
    _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- The total variation topology on `ProbabilityMeasure Ω` is finer than the weak topology. -/
theorem tvTopology_le_weak :
    tvTopology Ω ≤ (inferInstance : TopologicalSpace (ProbabilityMeasure Ω)) :=
  (continuous_id_iff_le (t := tvTopology Ω) (t' := inferInstance)).mp
    continuous_id_tvTopology_weak

/-- Every weakly interior point of a set of probability measures is also an interior point in the
total variation topology. -/
theorem weakInterior_subset_tvInterior (S : Set (ProbabilityMeasure Ω)) :
    interior S ⊆ @interior _ (tvTopology Ω) S :=
  @interior_maximal _ (tvTopology Ω) _ _ interior_subset (tvTopology_le_weak _ isOpen_interior)

/-- If a set of probability measures has empty total variation interior, then it has empty weak
interior. -/
theorem weakInterior_eq_empty_of_tvInterior_eq_empty {S : Set (ProbabilityMeasure Ω)}
    (h : @interior _ (tvTopology Ω) S = ∅) : interior S = ∅ :=
  eq_empty_of_subset (weakInterior_subset_tvInterior S) h

end WeakComparison

/-! ### 3. Finite discrete coincidence and probability simplex homeomorphism -/

section MassVector

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probability mass vector `x ↦ μ.real {x}` of a probability measure. -/
def toMassVector (μ : ProbabilityMeasure Ω) : Ω → ℝ :=
  fun x ↦ (μ : Measure Ω).real {x}

theorem toMassVector_def (μ : ProbabilityMeasure Ω) :
    toMassVector μ = fun x ↦ (μ : Measure Ω).real {x} := by rfl

@[simp]
theorem toMassVector_apply (μ : ProbabilityMeasure Ω) (x : Ω) :
    toMassVector μ x = (μ : Measure Ω).real {x} := by rfl

/-- Every coordinate of `toMassVector μ` is nonnegative. -/
theorem toMassVector_nonneg (μ : ProbabilityMeasure Ω) (x : Ω) :
    0 ≤ toMassVector μ x :=
  measureReal_nonneg

/-- On a finite space with measurable singletons, the coordinates of `toMassVector μ` sum to `1`. -/
theorem sum_toMassVector [Fintype Ω] [MeasurableSingletonClass Ω] (μ : ProbabilityMeasure Ω) :
    ∑ x : Ω, toMassVector μ x = 1 := by
  have h := sum_measureReal_singleton (μ := (μ : Measure Ω)) Finset.univ
  simpa [toMassVector_def, probReal_univ] using h

/-- On a finite space with measurable singletons, a probability measure is uniquely determined by
its mass vector. -/
theorem toMassVector_injective [Finite Ω] [MeasurableSingletonClass Ω] :
    Function.Injective (toMassVector (Ω := Ω)) := by
  classical
  have := Fintype.ofFinite Ω
  intro μ ν h
  apply toMeasure_injective
  ext s _
  have hμ : (μ : Measure Ω) s = ∑ x ∈ s.toFinset, (μ : Measure Ω) {x} := by
    rw [← measure_biUnion_finset (by intro x _ y _ hxy; simp [hxy])
      (fun x _ ↦ measurableSet_singleton x)]
    congr 1
    ext x
    simp
  have hν : (ν : Measure Ω) s = ∑ x ∈ s.toFinset, (ν : Measure Ω) {x} := by
    rw [← measure_biUnion_finset (by intro x _ y _ hxy; simp [hxy])
      (fun x _ ↦ measurableSet_singleton x)]
    congr 1
    ext x
    simp
  rw [hμ, hν]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : (μ : Measure Ω).real {x} = (ν : Measure Ω).real {x} := congr_fun h x
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure Ω) {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure Ω) {x})]
  exact congrArg ENNReal.ofReal hx

/-- On a finite space with measurable singletons, total variation distance is the `ℓ¹` distance
between mass vectors. -/
theorem tvDist_eq_sum_abs_toMassVector [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ ν : ProbabilityMeasure Ω) :
    tvDist (μ : Measure Ω) (ν : Measure Ω) =
      ∑ x : Ω, |toMassVector μ x - toMassVector ν x| := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  rfl

/-- The range of `toMassVector` is the standard probability simplex in `Ω → ℝ`. -/
theorem range_toMassVector [Fintype Ω] [MeasurableSingletonClass Ω] :
    range (toMassVector (Ω := Ω)) = {p : Ω → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1} := by
  classical
  ext p
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨toMassVector_nonneg μ, sum_toMassVector μ⟩
  · rintro ⟨hp0, hpsum⟩
    let μ₀ : Measure Ω := ∑ x : Ω, ENNReal.ofReal (p x) • Measure.dirac x
    have hprob : IsProbabilityMeasure μ₀ := by
      constructor
      have h1 : μ₀ univ = ∑ x : Ω, ENNReal.ofReal (p x) := by
        simp [μ₀]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp0 x), hpsum, ENNReal.ofReal_one]
    refine ⟨μ₀.toProbabilityMeasure, ?_⟩
    ext x
    rw [toMassVector_apply, Measure.coe_toProbabilityMeasure, measureReal_def]
    have hx : μ₀ {x} = ENNReal.ofReal (p x) := by
      have hfin : μ₀ {x} = ∑ y : Ω, (ENNReal.ofReal (p y) • Measure.dirac y) {x} := by
        simp [μ₀]
      rw [hfin, Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Measure.dirac_apply' y (measurableSet_singleton x), Ne.symm hyx]
      · intro hx'
        exact (hx' (Finset.mem_univ x)).elim
    rw [hx, ENNReal.toReal_ofReal (hp0 x)]

/-- On a finite space with measurable singletons, convexity of a set of probability measures in
`Ω → ℝ` is equivalent to `ℝ≥0∞`-convexity of the underlying set of measures. -/
theorem convex_image_toMassVector_iff [Finite Ω] [MeasurableSingletonClass Ω]
    (S : Set (ProbabilityMeasure Ω)) :
    Convex ℝ (toMassVector '' S) ↔ Convex ℝ≥0∞ (toMeasure '' S) := by
  constructor
  · intro hS
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b _ _ hab
    have ha_ne : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
    have hb_ne : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
    have hsum : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
    obtain ⟨ρ, hρS, hρeq⟩ :=
      hS ⟨μ, hμ, rfl⟩ ⟨ν, hν, rfl⟩ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum
    refine ⟨ρ, hρS, ?_⟩
    have hmass : toMassVector ρ = toMassVector (convexComb hab μ ν) := by
      ext x
      have hx := congr_fun hρeq x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toMassVector_apply] at hx ⊢
      rw [hx, toMeasure_convexComb]
      simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ha_ne (measure_ne_top _ _))
          (ENNReal.mul_ne_top hb_ne (measure_ne_top _ _)),
        ENNReal.toReal_mul]
    have hρ_eq : ρ = convexComb hab μ ν := toMassVector_injective hmass
    rw [hρ_eq, toMeasure_convexComb]
  · intro hS
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
    have hsum : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    obtain ⟨ρ, hρS, hρeq⟩ := hS ⟨μ, hμ, rfl⟩ ⟨ν, hν, rfl⟩ zero_le zero_le hsum
    refine ⟨ρ, hρS, ?_⟩
    ext x
    simp only [toMassVector_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hρeq]
    simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end MassVector

section FiniteSimplex

variable {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [TopologicalSpace Ω] [DiscreteTopology Ω] in
private lemma continuous_id_to_tvTopology_of_coord_continuous [Finite Ω]
    (t : TopologicalSpace (ProbabilityMeasure Ω))
    (hcoord : ∀ x : Ω,
      @Continuous (ProbabilityMeasure Ω) ℝ t inferInstance (fun ν ↦ toMassVector ν x)) :
    @Continuous (ProbabilityMeasure Ω) (ProbabilityMeasure Ω) t (tvTopology Ω) id := by
  have := Fintype.ofFinite Ω
  rw [tvTopology_def, @continuous_iff_continuousAt _ _ t
    (tvMetricSpace Ω).toUniformSpace.toTopologicalSpace]
  intro μ
  rw [@Metric.continuousAt_iff' (ProbabilityMeasure Ω) (ProbabilityMeasure Ω)
    (tvMetricSpace Ω).toPseudoMetricSpace t id μ]
  intro ε hε
  rcases isEmpty_or_nonempty Ω with hE | hN
  · exact Filter.Eventually.of_forall fun ν ↦ by
      have hμν : ν = μ := toMassVector_injective (funext fun x ↦ (IsEmpty.false x).elim)
      simpa [hμν, tvMetricSpace_dist] using hε
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hev_coord : ∀ x : Ω,
      ∀ᶠ ν in @nhds _ t μ,
        |toMassVector ν x - toMassVector μ x| < ε / (Fintype.card Ω : ℝ) := by
    intro x
    have hlim : Tendsto (fun ν : ProbabilityMeasure Ω ↦ toMassVector ν x) (@nhds _ t μ)
        (𝓝 (toMassVector μ x)) := (hcoord x).continuousAt
    rw [Metric.tendsto_nhds] at hlim
    filter_upwards [hlim (ε / (Fintype.card Ω : ℝ)) (div_pos hε hcard)] with ν hν
    simpa [Real.dist_eq] using hν
  filter_upwards [(Filter.eventually_all).mpr hev_coord] with ν hν
  rw [tvMetricSpace_dist, tvDist_eq_sum_abs_toMassVector]
  calc ∑ x : Ω, |toMassVector ν x - toMassVector μ x|
      < ∑ _x : Ω, (ε / (Fintype.card Ω : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hν x
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']

/-- On a finite discrete space, the total variation topology coincides with the weak topology. -/
theorem tvTopology_eq_weak_of_finite [Finite Ω] :
    tvTopology Ω = (inferInstance : TopologicalSpace (ProbabilityMeasure Ω)) := by
  refine le_antisymm tvTopology_le_weak ?_
  rw [← continuous_id_iff_le (t := inferInstance) (t' := tvTopology Ω)]
  refine continuous_id_to_tvTopology_of_coord_continuous inferInstance fun x ↦ ?_
  have hnn : Continuous fun ν : ProbabilityMeasure Ω ↦ ν {x} :=
    (continuous_iff_forall_continuous_singleton.mp continuous_id) x
  have hcoe : Continuous fun ν : ProbabilityMeasure Ω ↦ ((ν {x} : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp hnn
  convert hcoe using 1
  ext ν
  simp [toMassVector_apply, ProbabilityMeasure.measureReal_eq_coe_coeFn]

/-- On a finite discrete space, `toMassVector` is a topological embedding of `ProbabilityMeasure Ω`
(with the weak topology) into `Ω → ℝ`. -/
theorem isEmbedding_toMassVector [Finite Ω] :
    IsEmbedding (toMassVector (Ω := Ω)) := by
  refine ⟨⟨?_⟩, toMassVector_injective⟩
  refine tvTopology_eq_weak_of_finite.symm.trans (le_antisymm ?_ ?_)
  · rw [← continuous_id_iff_le (t := tvTopology Ω)
      (t' := TopologicalSpace.induced toMassVector inferInstance)]
    have hcont_pi : @Continuous (ProbabilityMeasure Ω) (Ω → ℝ) (tvTopology Ω) inferInstance
        toMassVector := by
      rw [@continuous_pi_iff (ProbabilityMeasure Ω) Ω (fun _ ↦ ℝ) (tvTopology Ω) _]
      intro x
      rw [tvTopology_def,
        @Metric.continuous_iff (ProbabilityMeasure Ω) ℝ (tvMetricSpace Ω).toPseudoMetricSpace _]
      intro μ ε hε
      refine ⟨ε, hε, fun ν hν ↦ ?_⟩
      rw [Real.dist_eq]
      have hdist : tvDist (ν : Measure Ω) (μ : Measure Ω) < ε := by
        simpa [tvMetricSpace_dist] using hν
      exact (abs_measureReal_sub_le_tvDist (measurableSet_singleton x)).trans_lt hdist
    exact (continuous_induced_rng (t₁ := tvTopology Ω)).mpr hcont_pi
  · rw [← continuous_id_iff_le
      (t := TopologicalSpace.induced toMassVector inferInstance) (t' := tvTopology Ω)]
    refine continuous_id_to_tvTopology_of_coord_continuous
      (TopologicalSpace.induced toMassVector inferInstance) fun x ↦ ?_
    rw [@continuous_def (ProbabilityMeasure Ω) ℝ
      (TopologicalSpace.induced toMassVector inferInstance) inferInstance]
    intro s hs
    exact ⟨(fun p : Ω → ℝ ↦ p x) ⁻¹' s, hs.preimage (continuous_apply x), rfl⟩

/-- Homeomorphism between `ProbabilityMeasure Ω` (with the weak topology, equivalently the total
variation topology) and the standard probability simplex in `Ω → ℝ`. -/
def homeomorphSimplex [Fintype Ω] :
    ProbabilityMeasure Ω ≃ₜ {p : Ω → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1} :=
  isEmbedding_toMassVector.toHomeomorph.trans (Homeomorph.setCongr range_toMassVector)

@[simp]
theorem homeomorphSimplex_apply [Fintype Ω] (μ : ProbabilityMeasure Ω) :
    ((homeomorphSimplex μ : {p : Ω → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}) : Ω → ℝ) =
      toMassVector μ := by
  rfl

/-- The mass vector of `homeomorphSimplex.symm p` recovers the simplex point `p`. -/
theorem homeomorphSimplex_symm_apply [Fintype Ω]
    (p : {p : Ω → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}) (x : Ω) :
    toMassVector (homeomorphSimplex.symm p) x = p.val x := by
  have h : ((homeomorphSimplex (homeomorphSimplex.symm p) :
      {q : Ω → ℝ // (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1}) : Ω → ℝ) = p.val := by
    simp
  rw [homeomorphSimplex_apply] at h
  exact congr_fun h x

end FiniteSimplex

/-! ### 4. Convex combinations and total variation distance -/

section ConvexCombTV

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For `t ∈ [0, 1]`, the extended-nonnegative real weights `ENNReal.ofReal t` and
`ENNReal.ofReal (1 - t)` sum to `1`. -/
theorem ofReal_add_ofReal_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
  rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]

/-- A set of probability measures has `ℝ≥0∞`-convex image under `toMeasure` if and only if it is
closed under `ProbabilityMeasure.convexComb`. -/
theorem convex_toMeasure_iff_convexComb (S : Set (ProbabilityMeasure Ω)) :
    Convex ℝ≥0∞ (toMeasure '' S) ↔
      ∀ ⦃μ ν : ProbabilityMeasure Ω⦄, μ ∈ S → ν ∈ S →
        ∀ ⦃a b : ℝ≥0∞⦄ (hab : a + b = 1), convexComb hab μ ν ∈ S := by
  constructor
  · intro hS μ ν hμ hν a b hab
    obtain ⟨ρ, hρS, hρeq⟩ := hS ⟨μ, hμ, rfl⟩ ⟨ν, hν, rfl⟩ zero_le zero_le hab
    have hEq : convexComb hab μ ν = ρ :=
      toMeasure_injective ((toMeasure_convexComb hab μ ν).trans hρeq.symm)
    exact hEq ▸ hρS
  · intro hS
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b _ _ hab
    exact ⟨convexComb hab μ ν, hS hμ hν hab, toMeasure_convexComb hab μ ν⟩

/-- A set of probability measures has `ℝ≥0∞`-convex image under `toMeasure` if and only if it is
closed under real-parameter convex combinations `t ∈ [0, 1]`. -/
theorem convex_toMeasure_iff_real (S : Set (ProbabilityMeasure Ω)) :
    Convex ℝ≥0∞ (toMeasure '' S) ↔
      ∀ ⦃μ ν : ProbabilityMeasure Ω⦄, μ ∈ S → ν ∈ S →
        ∀ ⦃t : ℝ⦄ (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          convexComb (ofReal_add_ofReal_one_sub ht0 ht1) μ ν ∈ S := by
  rw [convex_toMeasure_iff_convexComb]
  constructor
  · intro hS μ ν hμ hν t ht0 ht1
    exact hS hμ hν (ofReal_add_ofReal_one_sub ht0 ht1)
  · intro hS μ ν hμ hν a b hab
    have ha_ne : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
    have hb_ne : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have hsum : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
    have ha1 : a.toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := b)]
    have hb_eq : 1 - a.toReal = b.toReal := by linarith
    have hcomb :
        convexComb hab μ ν = convexComb (ofReal_add_ofReal_one_sub ha0 ha1) μ ν := by
      apply toMeasure_injective
      simp [toMeasure_convexComb, hb_eq, ENNReal.ofReal_toReal ha_ne, ENNReal.ofReal_toReal hb_ne]
    rw [hcomb]
    exact hS hμ hν ha0 ha1

/-- Total variation distance from a convex combination `a • μ + b • ν` to its left endpoint `μ`. -/
theorem tvDist_convexComb_left {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure Ω) :
    tvDist (convexComb hab μ ν : Measure Ω) (μ : Measure Ω) =
      b.toReal * tvDist (μ : Measure Ω) (ν : Measure Ω) := by
  have hb_ne : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have ha_ne : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hμ_split : (μ : Measure Ω) = a • (μ : Measure Ω) + b • (μ : Measure Ω) := by
    rw [← add_smul, hab, one_smul]
  have : IsFiniteMeasure (a • (μ : Measure Ω)) := ⟨by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact lt_top_iff_ne_top.mpr ha_ne⟩
  have : IsFiniteMeasure (b • (μ : Measure Ω)) := ⟨by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact lt_top_iff_ne_top.mpr hb_ne⟩
  have : IsFiniteMeasure (b • (ν : Measure Ω)) := ⟨by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact lt_top_iff_ne_top.mpr hb_ne⟩
  rw [toMeasure_convexComb]
  conv_lhs => arg 2; rw [hμ_split]
  rw [ProbabilityTheory.tvDist_add_left_cancel, ProbabilityTheory.tvDist_smul hb_ne, tvDist_comm]

/-- Upper bound `tvDist (a • μ + b • ν) μ ≤ 2 * b.toReal`. -/
theorem tvDist_convexComb_left_le {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure Ω) :
    tvDist (convexComb hab μ ν : Measure Ω) (μ : Measure Ω) ≤ 2 * b.toReal := by
  rw [tvDist_convexComb_left hab μ ν]
  have h2 : tvDist (μ : Measure Ω) (ν : Measure Ω) ≤ 2 := by
    have h := tvDist_le_add (μ := (μ : Measure Ω)) (ν := (ν : Measure Ω))
    rw [probReal_univ, probReal_univ] at h
    linarith
  calc b.toReal * tvDist (μ : Measure Ω) (ν : Measure Ω)
      ≤ b.toReal * 2 := mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
    _ = 2 * b.toReal := mul_comm _ _

/-- Total variation distance from a convex combination `a • μ + b • ν` to its right endpoint `ν`. -/
theorem tvDist_convexComb_right {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure Ω) :
    tvDist (convexComb hab μ ν : Measure Ω) (ν : Measure Ω) =
      a.toReal * tvDist (μ : Measure Ω) (ν : Measure Ω) := by
  rw [convexComb_comm hab μ ν, tvDist_convexComb_left _ ν μ, tvDist_comm]

/-- Upper bound `tvDist (a • μ + b • ν) ν ≤ 2 * a.toReal`. -/
theorem tvDist_convexComb_right_le {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure Ω) :
    tvDist (convexComb hab μ ν : Measure Ω) (ν : Measure Ω) ≤ 2 * a.toReal := by
  rw [convexComb_comm hab μ ν]
  exact tvDist_convexComb_left_le _ ν μ

end ConvexCombTV

/-! ### 6. Weak density of finitely supported probability measures -/

section WeakDensityFinset

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [MeasurableSingletonClass X]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
private lemma finset_dirac_sum_of_map_simpleFunc (μ : Measure X) [IsProbabilityMeasure μ]
    (g : SimpleFunc X X) :
    let ν : Measure X := μ.map g
    let s : Finset X := g.range.filter (fun x ↦ 0 < ν.real {x})
    s.Nonempty ∧ (∀ x ∈ s, 0 < ν.real {x}) ∧ ν = ∑ x ∈ s, ν {x} • Measure.dirac x := by
  classical
  intro ν s
  have hrange_eq : ν = ∑ x ∈ g.range, ν {x} • Measure.dirac x := by
    ext A hA
    have hpre : g ⁻¹' A = ⋃ x ∈ g.range, g ⁻¹' (A ∩ {x}) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      constructor
      · intro hω
        exact ⟨g ω, g.mem_range_self ω, hω, rfl⟩
      · rintro ⟨x, _, hω, _⟩
        exact hω
    have hdisj : (g.range : Set X).PairwiseDisjoint (fun x ↦ g ⁻¹' (A ∩ {x})) := by
      intro x _ y _ hxy
      rw [Function.onFun, Set.disjoint_left]
      intro ω hωx hωy
      exact hxy (hωx.2.symm.trans hωy.2)
    have hmeas : ∀ x ∈ g.range, MeasurableSet (g ⁻¹' (A ∩ {x})) :=
      fun x _ ↦ g.measurable (hA.inter (measurableSet_singleton x))
    have hfin_apply : (∑ x ∈ g.range, ν {x} • Measure.dirac x) A =
        ∑ x ∈ g.range, (ν {x} • Measure.dirac x) A := by
      simp
    rw [hfin_apply, Measure.map_apply g.measurable hA, hpre,
      measure_biUnion_finset hdisj hmeas]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x hA, Measure.map_apply g.measurable
      (measurableSet_singleton x)]
    by_cases hx : x ∈ A
    · have hinter : A ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hx)
      rw [hinter, indicator_of_mem hx, Pi.one_apply, mul_one]
    · have hinter : A ∩ {x} = ∅ := inter_singleton_eq_empty.mpr hx
      rw [hinter, preimage_empty, measure_empty, indicator_of_notMem hx, mul_zero]
  have hsum_eq : ∑ x ∈ g.range, ν {x} • Measure.dirac x = ∑ x ∈ s, ν {x} • Measure.dirac x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxs ↦ ?_
    have hle : ν.real {x} ≤ 0 := by
      simp only [s, Finset.mem_filter, hx, true_and, not_lt] at hxs
      exact hxs
    have hzero_real : ν.real {x} = 0 := le_antisymm hle measureReal_nonneg
    have hzero : ν {x} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero_real
      exact hzero_real.resolve_right (measure_ne_top ν {x})
    simp [hzero]
  have hν_eq : ν = ∑ x ∈ s, ν {x} • Measure.dirac x := hrange_eq.trans hsum_eq
  have hs_ne : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : ν univ = 0 := by rw [hν_eq, hne]; simp
    exact one_ne_zero (measure_univ.symm.trans h0)
  have hs_pos : ∀ x ∈ s, 0 < ν.real {x} := fun x hx ↦ (Finset.mem_filter.mp hx).2
  exact ⟨hs_ne, hs_pos, hν_eq⟩

/-- **Weak density of finitely supported probability measures**: on a second-countable pseudometric
space with `OpensMeasurableSpace` and `MeasurableSingletonClass`, every weak neighborhood of a
probability measure `μ` contains a finitely supported probability measure `ν` written as a finite
strictly positive combination of Dirac masses. -/
theorem exists_finset_support_mem_nhds (μ : ProbabilityMeasure X)
    {U : Set (ProbabilityMeasure X)} (hU : U ∈ 𝓝 μ) :
    ∃ (ν : ProbabilityMeasure X) (s : Finset X),
      ν ∈ U ∧ s.Nonempty ∧ (∀ x ∈ s, 0 < (ν : Measure X).real {x}) ∧
        (ν : Measure X) = ∑ x ∈ s, (ν : Measure X) {x} • Measure.dirac x := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ := (μ : Measure X))
  let f : ℕ → SimpleFunc X X := stronglyMeasurable_id.approx
  have hlim : Tendsto (fun n ↦ μ.map (f n)) atTop (𝓝 μ) := by
    have h := (tendstoInDistribution_of_ae_tendsto (μ' := (μ : Measure X))
      (fun n ↦ (f n).measurable.aemeasurable) aemeasurable_id
      (.of_forall stronglyMeasurable_id.tendsto_approx)).tendsto
    simpa only [Measure.map_id, Measure.toProbabilityMeasure_map,
      ProbabilityMeasure.toProbabilityMeasure_coe] using h
  obtain ⟨N, hN⟩ := (hlim.eventually hU).exists
  refine ⟨μ.map (f N), ?_⟩
  have hmap : ((μ.map (f N) : ProbabilityMeasure X) : Measure X) = (μ : Measure X).map (f N) :=
    toMeasure_map μ
  obtain ⟨hs_ne, hs_pos, hsum⟩ := finset_dirac_sum_of_map_simpleFunc (μ : Measure X) (f N)
  refine ⟨_, hN, hs_ne, ?_, ?_⟩
  · simpa only [hmap] using hs_pos
  · simpa only [hmap] using hsum

end WeakDensityFinset

/-! ### 7. Non-vacuity witnesses -/

section Witnesses

/-- On `ℝ`, the total variation topology on `ProbabilityMeasure ℝ` is strictly finer than the weak
topology: `δ_{1/(n+1)} → δ_0` weakly while `tvDist (δ_{1/(n+1)}) (δ_0) = 2`. -/
theorem tvTopology_lt_weak_real :
    tvTopology ℝ < (inferInstance : TopologicalSpace (ProbabilityMeasure ℝ)) := by
  refine lt_of_le_of_ne tvTopology_le_weak ?_
  intro hEq
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let seq : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨Measure.dirac ((n + 1 : ℝ)⁻¹), inferInstance⟩
  have hweak : Tendsto seq atTop (𝓝 μ₀) := by
    rw [tendsto_iff_forall_integral_tendsto]
    intro f
    have hseq_eval : (fun n : ℕ ↦ ∫ x, f x ∂(seq n : Measure ℝ)) =
        fun n : ℕ ↦ f ((n + 1 : ℝ)⁻¹) := by
      ext n
      simp [seq, integral_dirac]
    have h0_eval : ∫ x, f x ∂(μ₀ : Measure ℝ) = f 0 := by
      simp [μ₀, integral_dirac]
    rw [hseq_eval, h0_eval]
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact f.continuous.continuousAt.tendsto.comp hinv
  have htv : Tendsto seq atTop (@nhds _ (tvTopology ℝ) μ₀) := by
    change Tendsto seq atTop (@nhds _ (inferInstance : TopologicalSpace (ProbabilityMeasure ℝ)) μ₀)
      at hweak
    rwa [hEq]
  rw [tvTopology_def, @Metric.tendsto_nhds (ProbabilityMeasure ℝ) ℕ
    (tvMetricSpace ℝ).toPseudoMetricSpace] at htv
  obtain ⟨N, hN⟩ := (htv 1 zero_lt_one).exists
  have hne : ((N + 1 : ℝ)⁻¹) ≠ (0 : ℝ) := inv_ne_zero (by positivity)
  have hdist : tvDist (Measure.dirac ((N + 1 : ℝ)⁻¹)) (Measure.dirac (0 : ℝ)) = 2 := by
    rw [tvDist_dirac_dirac, ite_eq_right (fun h ↦ (hne h).elim)]
  have hlt : tvDist (Measure.dirac ((N + 1 : ℝ)⁻¹)) (Measure.dirac (0 : ℝ)) < 1 := by
    rw [tvMetricSpace_dist] at hN
    exact hN
  linarith

/-- On `Bool` (a nontrivial finite discrete space), the total variation topology and weak topology
on `ProbabilityMeasure Bool` coincide. -/
theorem tvTopology_eq_weak_bool :
    tvTopology Bool = (inferInstance : TopologicalSpace (ProbabilityMeasure Bool)) :=
  tvTopology_eq_weak_of_finite

end Witnesses

end ProbabilityMeasure

end MeasureTheory

/-! ### 5. Total-variation Lipschitz continuity and mixture decomposition of covariance -/

namespace ProbabilityTheory

open MeasureTheory

section CovarianceTV

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_two_of_measurable_abs_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

private lemma abs_integral_le_of_abs_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  have hint : Integrable f μ := (memLp_two_of_measurable_abs_le hf hM).integrable one_le_two
  calc |∫ x, f x ∂μ|
      ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, M ∂μ := integral_mono hint.abs (integrable_const M) hM
    _ = M := by simp

/-- **Total-variation Lipschitz continuity of covariance**: for bounded measurable observables
`|f| ≤ M₁`, `|g| ≤ M₂`, covariance is `3 * M₁ * M₂`-Lipschitz with respect to `tvDist`. -/
theorem abs_covariance_sub_covariance_le_mul_tvDist {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : Ω → ℝ} {M₁ M₂ : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfM : ∀ x, |f x| ≤ M₁) (hgM : ∀ x, |g x| ≤ M₂) :
    |cov[f, g; μ] - cov[f, g; ν]| ≤ 3 * M₁ * M₂ * tvDist μ ν := by
  have hfμ : MemLp f 2 μ := memLp_two_of_measurable_abs_le hf hfM
  have hgμ : MemLp g 2 μ := memLp_two_of_measurable_abs_le hg hgM
  have hfν : MemLp f 2 ν := memLp_two_of_measurable_abs_le hf hfM
  have hgν : MemLp g 2 ν := memLp_two_of_measurable_abs_le hg hgM
  rw [covariance_eq_sub hfμ hgμ, covariance_eq_sub hfν hgν]
  have hfgM : ∀ x, |(f * g) x| ≤ M₁ * M₂ := fun x ↦ by
    have hM1 : 0 ≤ M₁ := (abs_nonneg (f x)).trans (hfM x)
    have hM2 : 0 ≤ M₂ := (abs_nonneg (g x)).trans (hgM x)
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hfM x) (hgM x) (abs_nonneg _) hM1
  have h1 : |∫ x, (f * g) x ∂μ - ∫ x, (f * g) x ∂ν| ≤ (M₁ * M₂) * tvDist μ ν :=
    abs_integral_sub_le_mul_tvDist (hf.mul hg) hfgM
  have h2 : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M₁ * tvDist μ ν :=
    abs_integral_sub_le_mul_tvDist hf hfM
  have h3 : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ M₂ * tvDist μ ν :=
    abs_integral_sub_le_mul_tvDist hg hgM
  have hf_int : |∫ x, f x ∂μ| ≤ M₁ := abs_integral_le_of_abs_le hf hfM
  have hg_int : |∫ x, g x ∂ν| ≤ M₂ := abs_integral_le_of_abs_le hg hgM
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans hf_int
  have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans hg_int
  have hsplit :
      (∫ x, (f * g) x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)) -
        (∫ x, (f * g) x ∂ν - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)) =
      (∫ x, (f * g) x ∂μ - ∫ x, (f * g) x ∂ν) -
        (∫ x, f x ∂μ) * (∫ x, g x ∂μ - ∫ x, g x ∂ν) -
        (∫ x, f x ∂μ - ∫ x, f x ∂ν) * (∫ x, g x ∂ν) := by ring
  rw [hsplit]
  calc |(∫ x, (f * g) x ∂μ - ∫ x, (f * g) x ∂ν) -
          (∫ x, f x ∂μ) * (∫ x, g x ∂μ - ∫ x, g x ∂ν) -
          (∫ x, f x ∂μ - ∫ x, f x ∂ν) * (∫ x, g x ∂ν)|
      ≤ |(∫ x, (f * g) x ∂μ - ∫ x, (f * g) x ∂ν) -
          (∫ x, f x ∂μ) * (∫ x, g x ∂μ - ∫ x, g x ∂ν)| +
          |(∫ x, f x ∂μ - ∫ x, f x ∂ν) * (∫ x, g x ∂ν)| := abs_sub _ _
    _ ≤ |∫ x, (f * g) x ∂μ - ∫ x, (f * g) x ∂ν| +
          |(∫ x, f x ∂μ) * (∫ x, g x ∂μ - ∫ x, g x ∂ν)| +
          |(∫ x, f x ∂μ - ∫ x, f x ∂ν) * (∫ x, g x ∂ν)| := by
        gcongr; exact abs_sub _ _
    _ = |∫ x, (f * g) x ∂μ - ∫ x, (f * g) x ∂ν| +
          |∫ x, f x ∂μ| * |∫ x, g x ∂μ - ∫ x, g x ∂ν| +
          |∫ x, f x ∂μ - ∫ x, f x ∂ν| * |∫ x, g x ∂ν| := by
        rw [abs_mul, abs_mul]
    _ ≤ (M₁ * M₂) * tvDist μ ν + M₁ * (M₂ * tvDist μ ν) + (M₁ * tvDist μ ν) * M₂ := by
        have ht1 : |∫ x, f x ∂μ| * |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ M₁ * (M₂ * tvDist μ ν) :=
          mul_le_mul hf_int h3 (abs_nonneg _) hM1
        have ht2 : |∫ x, f x ∂μ - ∫ x, f x ∂ν| * |∫ x, g x ∂ν| ≤ (M₁ * tvDist μ ν) * M₂ :=
          mul_le_mul h2 hg_int (abs_nonneg _) (mul_nonneg hM1 tvDist_nonneg)
        linarith
    _ = 3 * M₁ * M₂ * tvDist μ ν := by ring

/-- Specialization of `abs_covariance_sub_covariance_le_mul_tvDist` to unit-bounded observables
`|f| ≤ 1`, `|g| ≤ 1`. -/
theorem abs_covariance_sub_covariance_le_three_mul_tvDist {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) :
    |cov[f, g; μ] - cov[f, g; ν]| ≤ 3 * tvDist μ ν := by
  simpa using abs_covariance_sub_covariance_le_mul_tvDist hf hg hf1 hg1

/-- Integration against a convex combination of probability measures is the corresponding convex
combination of integrals. -/
theorem integral_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure Ω)
    {f : Ω → ℝ} (hfμ : Integrable f (μ : Measure Ω)) (hfν : Integrable f (ν : Measure Ω)) :
    ∫ x, f x ∂(ProbabilityMeasure.convexComb hab μ ν : Measure Ω) =
      a.toReal * ∫ x, f x ∂(μ : Measure Ω) + b.toReal * ∫ x, f x ∂(ν : Measure Ω) := by
  have ha_ne : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_ne : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hfμ.smul_measure ha_ne) (hfν.smul_measure hb_ne),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Exact mixture decomposition of the centered product identity
`∫ f g - (∫ f)(∫ g)` under a convex combination of probability measures. -/
theorem integral_mul_sub_mul_integral_convexComb {a b : ℝ≥0∞} (hab : a + b = 1)
    (μ ν : ProbabilityMeasure Ω) {f g : Ω → ℝ}
    (hfμ : Integrable f (μ : Measure Ω)) (hgμ : Integrable g (μ : Measure Ω))
    (hfgμ : Integrable (fun x ↦ f x * g x) (μ : Measure Ω))
    (hfν : Integrable f (ν : Measure Ω)) (hgν : Integrable g (ν : Measure Ω))
    (hfgν : Integrable (fun x ↦ f x * g x) (ν : Measure Ω)) :
    let ρ : ProbabilityMeasure Ω := ProbabilityMeasure.convexComb hab μ ν
    (∫ x, f x * g x ∂(ρ : Measure Ω)) -
        (∫ x, f x ∂(ρ : Measure Ω)) * (∫ x, g x ∂(ρ : Measure Ω)) =
      a.toReal * ((∫ x, f x * g x ∂(μ : Measure Ω)) -
          (∫ x, f x ∂(μ : Measure Ω)) * (∫ x, g x ∂(μ : Measure Ω))) +
      b.toReal * ((∫ x, f x * g x ∂(ν : Measure Ω)) -
          (∫ x, f x ∂(ν : Measure Ω)) * (∫ x, g x ∂(ν : Measure Ω))) +
      a.toReal * b.toReal *
        ((∫ x, f x ∂(μ : Measure Ω)) - (∫ x, f x ∂(ν : Measure Ω))) *
        ((∫ x, g x ∂(μ : Measure Ω)) - (∫ x, g x ∂(ν : Measure Ω))) := by
  have ha_ne : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_ne : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hsum : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
  intro ρ
  rw [integral_convexComb hab μ ν hfgμ hfgν, integral_convexComb hab μ ν hfμ hfν,
    integral_convexComb hab μ ν hgμ hgν]
  have hb_eq : b.toReal = 1 - a.toReal := by linarith
  rw [hb_eq]
  ring

/-- **Mixture covariance decomposition (law of total covariance for binary mixtures)**: for square-
integrable observables `f, g`, the covariance under `a • μ + b • ν` equals the weighted average of
the component covariances plus `a.toReal * b.toReal * (μ[f] - ν[f]) * (μ[g] - ν[g])`. -/
theorem covariance_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) (μ ν : ProbabilityMeasure Ω)
    {f g : Ω → ℝ}
    (hfμ : MemLp f 2 (μ : Measure Ω)) (hgμ : MemLp g 2 (μ : Measure Ω))
    (hfν : MemLp f 2 (ν : Measure Ω)) (hgν : MemLp g 2 (ν : Measure Ω)) :
    cov[f, g; (ProbabilityMeasure.convexComb hab μ ν : Measure Ω)] =
      a.toReal * cov[f, g; (μ : Measure Ω)] + b.toReal * cov[f, g; (ν : Measure Ω)] +
      a.toReal * b.toReal *
        ((∫ x, f x ∂(μ : Measure Ω)) - (∫ x, f x ∂(ν : Measure Ω))) *
        ((∫ x, g x ∂(μ : Measure Ω)) - (∫ x, g x ∂(ν : Measure Ω))) := by
  have ha_ne : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_ne : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hρf : MemLp f 2 (ProbabilityMeasure.convexComb hab μ ν : Measure Ω) := by
    rw [ProbabilityMeasure.toMeasure_convexComb]
    exact (hfμ.smul_measure ha_ne).add_measure (hfν.smul_measure hb_ne)
  have hρg : MemLp g 2 (ProbabilityMeasure.convexComb hab μ ν : Measure Ω) := by
    rw [ProbabilityMeasure.toMeasure_convexComb]
    exact (hgμ.smul_measure ha_ne).add_measure (hgν.smul_measure hb_ne)
  rw [covariance_eq_sub hρf hρg, covariance_eq_sub hfμ hgμ, covariance_eq_sub hfν hgν]
  exact integral_mul_sub_mul_integral_convexComb hab μ ν
    (hfμ.integrable one_le_two) (hgμ.integrable one_le_two) (hfμ.integrable_mul hgμ)
    (hfν.integrable one_le_two) (hgν.integrable one_le_two) (hfν.integrable_mul hgν)

end CovarianceTV

end ProbabilityTheory
