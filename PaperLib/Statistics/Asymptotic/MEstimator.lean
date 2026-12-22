module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Consistency, Argmax Rates, and Bahadur Linearization of $M$- and $Z$-Estimators

This module develops the three-stage asymptotic theory of point estimators defined as approximate
maximizers of random criteria ($M$-estimators) or approximate zeros of normed-space estimating
equations ($Z$-estimators): (1) measurable vanishing-tolerance predicates and population
identifiability, (2) Wald–van der Vaart compactness identifiability and uniform-envelope
consistency in probability, and (3) quadratic argmax $O_P(r_i^{-1})$ rate bounds, normed-space
Bahadur representation and distributional convergence $-V^{-1}(Z)$ without third derivatives, and
finite-dimensional Huber sandwich covariance $V^{-1} \Sigma (V^{-1})^{\top}$ collapsing to
$V^{-1}$ under Bartlett's identity $\Sigma = V$.

## Main declarations

* `ProbabilityTheory.IsApproxMaximizer`, `ProbabilityTheory.IsWellSeparatedMaximizer`,
  `ProbabilityTheory.IsApproxZEstimatorAtRate`, `ProbabilityTheory.IsApproxZEstimator`,
  `ProbabilityTheory.HasIdentifiableZero`: estimator and identifiability predicates.
* `ProbabilityTheory.isWellSeparatedMaximizer_of_compact`,
  `ProbabilityTheory.hasIdentifiableZero_of_compact`,
  `ProbabilityTheory.exists_measurable_superset_tendsto_of_isApproxMaximizer`,
  `ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer`,
  `ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxZEstimator`: Wald–van der Vaart
  consistency theorems.
* `MeasureTheory.TendstoInDistribution.exists_eventually_measureReal_norm_ge_lt`,
  `ProbabilityTheory.mul_dist_le_of_quadratic_curvature`,
  `ProbabilityTheory.uniformTight_mul_dist_of_quadratic_curvature`,
  `ProbabilityTheory.tendsto_bahadur_representation_of_zEstimator`,
  `ProbabilityTheory.tendstoInDistribution_of_zEstimator_bahadur`,
  `ProbabilityTheory.tendstoInDistribution_huber_sandwich_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_information_equality_multivariateGaussian`: uniform
  tightness of weakly convergent sequences, quadratic argmax rate bounds, normed-space Bahadur
  linearization, and Huber sandwich normality.
* `ProbabilityTheory.exists_wellSeparated_and_identifiableZero_witnesses`,
  `ProbabilityTheory.exists_approxMaximizer_and_approxZEstimator_witnesses`,
  `ProbabilityTheory.exists_approxZEstimatorAtRate_witnesses`,
  `ProbabilityTheory.exists_huber_sandwich_normality_witness`: `[Nontrivial]` separation and active
  2D Gaussian sandwich witnesses.

## References

* Richard A. Lockhart, Chandanie W. Navaratna, *On comparison of estimators for proportional
  error nonlinear regression models in the limit of small measurement error*, arXiv:1911.09680
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- If `X` converges in distribution to `Z` in a normed group, then for every `η > 0` there
exists `K ≥ 1` such that `P_i {ω | K ≤ ‖X i ω‖} < η` eventually along `l`. -/
theorem TendstoInDistribution.exists_eventually_measureReal_norm_ge_lt
    {J F Ω' : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {l : Filter J} {X : (i : J) → Ω i → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z P P') {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in l, (P i).real {ω | K ≤ ‖X i ω‖} < η := by
  have hnorm : TendstoInDistribution (fun i ω ↦ ‖X i ω‖) l (fun ω' ↦ ‖Z ω'‖) P P' :=
    hXZ.continuous_comp continuous_norm
  let μN : ProbabilityMeasure ℝ := ⟨P'.map (fun ω' ↦ ‖Z ω'‖), inferInstance⟩
  let C : ℕ → Set ℝ := fun M ↦ Set.Ici ((M : ℝ) + 1)
  have hC_anti : Antitone C := fun a b hab x (hx : ((b : ℝ) + 1) ≤ x) ↦ by
    change ((a : ℝ) + 1) ≤ x; linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_Ici, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt x; exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μN : Measure ℝ) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (s := C) (fun _ ↦ isClosed_Ici.nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μN : Measure ℝ) _⟩
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hlt : (l.limsup fun i ↦ ((P i).map (fun ω ↦ ‖X i ω‖)) (C M)) < ENNReal.ofReal η :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hnorm.tendsto isClosed_Ici).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  rw [Measure.map_apply_of_aemeasurable (hnorm.forall_aemeasurable i) measurableSet_Ici] at hi
  exact ENNReal.toReal_lt_of_lt_ofReal hi

end MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Approximate $M$-Estimators, Approximate $Z$-Estimators, and Identifiability -/

section Definitions

variable {ι Θ F : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- `θ_hat : (i : ι) → Ω i → Θ` is an **approximate $M$-estimator** of `M_crit` relative to `θ₀`
along `l` under `P` if measurable nonnegative tolerances `η i` tend to `0` in `(P i).real`
probability along `l` and satisfy `M_crit i ω θ₀ - η i ω ≤ M_crit i ω (θ_hat i ω)` everywhere. -/
def IsApproxMaximizer (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    (M_crit : (i : ι) → Ω i → Θ → ℝ) (θ₀ : Θ) (θ_hat : (i : ι) → Ω i → Θ) : Prop :=
  ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
    ∀ i ω, M_crit i ω θ₀ - η i ω ≤ M_crit i ω (θ_hat i ω)

/-- Unfolding lemma for `IsApproxMaximizer`. -/
theorem isApproxMaximizer_def (l : Filter ι) (P : (i : ι) → Measure (Ω i))
    (M_crit : (i : ι) → Ω i → Θ → ℝ) (θ₀ : Θ) (θ_hat : (i : ι) → Ω i → Θ) :
    IsApproxMaximizer l P M_crit θ₀ θ_hat =
      ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
        (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
        ∀ i ω, M_crit i ω θ₀ - η i ω ≤ M_crit i ω (θ_hat i ω) := by rfl

/-- Characterization of `IsApproxMaximizer`. -/
@[simp, grind =]
theorem isApproxMaximizer_iff {l : Filter ι} {P : (i : ι) → Measure (Ω i)}
    {M_crit : (i : ι) → Ω i → Θ → ℝ} {θ₀ : Θ} {θ_hat : (i : ι) → Ω i → Θ} :
    IsApproxMaximizer l P M_crit θ₀ θ_hat ↔
      ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
        (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
        ∀ i ω, M_crit i ω θ₀ - η i ω ≤ M_crit i ω (θ_hat i ω) := by rfl

/-- A deterministic criterion `M : Θ → ℝ` on a pseudometric space `Θ` is **well-separated at its
maximizer `θ₀`** if every exterior shell `{θ | ε ≤ dist θ θ₀}` (`ε > 0`) has a strictly positive
criterion gap below `M θ₀`. -/
def IsWellSeparatedMaximizer [PseudoMetricSpace Θ] (M : Θ → ℝ) (θ₀ : Θ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Θ, ε ≤ dist θ θ₀ → M θ ≤ M θ₀ - δ

/-- Unfolding lemma for `IsWellSeparatedMaximizer`. -/
theorem isWellSeparatedMaximizer_def [PseudoMetricSpace Θ] (M : Θ → ℝ) (θ₀ : Θ) :
    IsWellSeparatedMaximizer M θ₀ =
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Θ, ε ≤ dist θ θ₀ → M θ ≤ M θ₀ - δ := by rfl

/-- Characterization of `IsWellSeparatedMaximizer`. -/
@[simp, grind =]
theorem isWellSeparatedMaximizer_iff [PseudoMetricSpace Θ] {M : Θ → ℝ} {θ₀ : Θ} :
    IsWellSeparatedMaximizer M θ₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Θ, ε ≤ dist θ θ₀ → M θ ≤ M θ₀ - δ := by rfl

/-- Every `θ : Θ` satisfies `M θ ≤ M θ₀` when `M` is well-separated at `θ₀` on a metric space. -/
theorem IsWellSeparatedMaximizer.le {Θ : Type*} [MetricSpace Θ] {M : Θ → ℝ} {θ₀ : Θ}
    (hM : IsWellSeparatedMaximizer M θ₀) (θ : Θ) : M θ ≤ M θ₀ := by
  by_cases hne : θ = θ₀
  · subst hne; exact le_rfl
  · obtain ⟨δ, hδ_pos, hsep⟩ := hM (dist θ θ₀) (dist_pos.mpr hne)
    linarith [hsep θ le_rfl]

/-- Given estimating equations `Ψ_est : (i : ι) → Ω i → Θ → F` into a seminormed group `F`,
`θ_hat` is an **approximate $Z$-estimator at rate `r`** along `l` under `P` if measurable
nonnegative tolerances `η i` tend to `0` in `(P i).real`-probability and satisfy
`r i * ‖Ψ_est i ω (θ_hat i ω)‖ ≤ η i ω` everywhere. -/
def IsApproxZEstimatorAtRate [SeminormedAddCommGroup F] (l : Filter ι)
    (P : (i : ι) → Measure (Ω i)) (r : ι → ℝ) (Ψ_est : (i : ι) → Ω i → Θ → F)
    (θ_hat : (i : ι) → Ω i → Θ) : Prop :=
  ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
    ∀ i ω, r i * ‖Ψ_est i ω (θ_hat i ω)‖ ≤ η i ω

/-- Unfolding lemma for `IsApproxZEstimatorAtRate`. -/
theorem isApproxZEstimatorAtRate_def [SeminormedAddCommGroup F] (l : Filter ι)
    (P : (i : ι) → Measure (Ω i)) (r : ι → ℝ) (Ψ_est : (i : ι) → Ω i → Θ → F)
    (θ_hat : (i : ι) → Ω i → Θ) :
    IsApproxZEstimatorAtRate l P r Ψ_est θ_hat =
      ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
        (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
        ∀ i ω, r i * ‖Ψ_est i ω (θ_hat i ω)‖ ≤ η i ω := by rfl

/-- Characterization of `IsApproxZEstimatorAtRate`. -/
@[simp, grind =]
theorem isApproxZEstimatorAtRate_iff [SeminormedAddCommGroup F] {l : Filter ι}
    {P : (i : ι) → Measure (Ω i)} {r : ι → ℝ} {Ψ_est : (i : ι) → Ω i → Θ → F}
    {θ_hat : (i : ι) → Ω i → Θ} :
    IsApproxZEstimatorAtRate l P r Ψ_est θ_hat ↔
      ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
        (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
        ∀ i ω, r i * ‖Ψ_est i ω (θ_hat i ω)‖ ≤ η i ω := by rfl

/-- Under finite measures `P i`, `IsApproxZEstimatorAtRate` implies direct tail convergence
`(P i).real {ω | c ≤ r i * ‖Ψ_est i ω (θ_hat i ω)‖} → 0` for all `c > 0`. -/
theorem IsApproxZEstimatorAtRate.tendsto_measureReal [SeminormedAddCommGroup F]
    {l : Filter ι} {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {r : ι → ℝ} {Ψ_est : (i : ι) → Ω i → Θ → F} {θ_hat : (i : ι) → Ω i → Θ}
    (hZ : IsApproxZEstimatorAtRate l P r Ψ_est θ_hat) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun i ↦ (P i).real {ω | c ≤ r i * ‖Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0) := by
  obtain ⟨η, _, _, hη_tend, hη_le⟩ := hZ
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun i ↦ measureReal_mono fun ω hω ↦ le_trans hω (hη_le i ω)) (hη_tend c hc)

/-- When `ω ↦ ‖Ψ_est i ω (θ_hat i ω)‖` is measurable and `0 ≤ r i`, `IsApproxZEstimatorAtRate` is
equivalent to `(P i).real {ω | c ≤ r i * ‖Ψ_est i ω (θ_hat i ω)‖} → 0` for all `c > 0`. -/
theorem isApproxZEstimatorAtRate_iff_tendsto_of_measurable [SeminormedAddCommGroup F]
    {l : Filter ι} {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {r : ι → ℝ} {Ψ_est : (i : ι) → Ω i → Θ → F} {θ_hat : (i : ι) → Ω i → Θ}
    (hr : ∀ i, 0 ≤ r i) (hmeas : ∀ i, Measurable (fun ω ↦ ‖Ψ_est i ω (θ_hat i ω)‖)) :
    IsApproxZEstimatorAtRate l P r Ψ_est θ_hat ↔
      ∀ c : ℝ, 0 < c →
        Tendsto (fun i ↦ (P i).real {ω | c ≤ r i * ‖Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0) where
  mp hZ _ hc := hZ.tendsto_measureReal hc
  mpr htend := ⟨fun i ω ↦ r i * ‖Ψ_est i ω (θ_hat i ω)‖, fun i ↦ measurable_const.mul (hmeas i),
    fun i ω ↦ mul_nonneg (hr i) (norm_nonneg (Ψ_est i ω (θ_hat i ω))), htend, fun _ _ ↦ le_rfl⟩

/-- Unit-scale **approximate $Z$-estimator** (`r = fun _ ↦ 1`) along `l` under `P`. -/
def IsApproxZEstimator [SeminormedAddCommGroup F] (l : Filter ι)
    (P : (i : ι) → Measure (Ω i)) (Ψ_est : (i : ι) → Ω i → Θ → F)
    (θ_hat : (i : ι) → Ω i → Θ) : Prop :=
  IsApproxZEstimatorAtRate l P (fun _ ↦ 1) Ψ_est θ_hat

/-- Unfolding lemma for `IsApproxZEstimator`. -/
theorem isApproxZEstimator_def [SeminormedAddCommGroup F] (l : Filter ι)
    (P : (i : ι) → Measure (Ω i)) (Ψ_est : (i : ι) → Ω i → Θ → F)
    (θ_hat : (i : ι) → Ω i → Θ) :
    IsApproxZEstimator l P Ψ_est θ_hat =
      IsApproxZEstimatorAtRate l P (fun _ ↦ 1) Ψ_est θ_hat := by rfl

/-- Characterization of `IsApproxZEstimator`. -/
@[simp, grind =]
theorem isApproxZEstimator_iff [SeminormedAddCommGroup F] {l : Filter ι}
    {P : (i : ι) → Measure (Ω i)} {Ψ_est : (i : ι) → Ω i → Θ → F}
    {θ_hat : (i : ι) → Ω i → Θ} :
    IsApproxZEstimator l P Ψ_est θ_hat ↔
      ∃ η : (i : ι) → Ω i → ℝ, (∀ i, Measurable (η i)) ∧ (∀ i ω, 0 ≤ η i ω) ∧
        (∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0)) ∧
        ∀ i ω, ‖Ψ_est i ω (θ_hat i ω)‖ ≤ η i ω := by
  simp only [isApproxZEstimator_def, isApproxZEstimatorAtRate_iff, one_mul]

/-- Measurable-residual characterization of unit-scale `IsApproxZEstimator`. -/
theorem isApproxZEstimator_iff_tendsto_of_measurable [SeminormedAddCommGroup F]
    {l : Filter ι} {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Ψ_est : (i : ι) → Ω i → Θ → F} {θ_hat : (i : ι) → Ω i → Θ}
    (hmeas : ∀ i, Measurable (fun ω ↦ ‖Ψ_est i ω (θ_hat i ω)‖)) :
    IsApproxZEstimator l P Ψ_est θ_hat ↔
      ∀ c : ℝ, 0 < c →
        Tendsto (fun i ↦ (P i).real {ω | c ≤ ‖Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0) := by
  simpa only [isApproxZEstimator_def, one_mul] using
    isApproxZEstimatorAtRate_iff_tendsto_of_measurable (fun _ ↦ zero_le_one) hmeas

/-- A deterministic estimating map `Ψ : Θ → F` on a pseudometric space `Θ` into a seminormed group
`F` has an **identifiable zero at `θ₀`** if `Ψ θ₀ = 0` and `‖Ψ θ‖` is bounded away from zero on
every exterior shell `{θ | ε ≤ dist θ θ₀}` (`ε > 0`). -/
def HasIdentifiableZero [PseudoMetricSpace Θ] [SeminormedAddCommGroup F]
    (Ψ : Θ → F) (θ₀ : Θ) : Prop :=
  Ψ θ₀ = 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Θ, ε ≤ dist θ θ₀ → δ ≤ ‖Ψ θ‖

/-- Unfolding lemma for `HasIdentifiableZero`. -/
theorem hasIdentifiableZero_def [PseudoMetricSpace Θ] [SeminormedAddCommGroup F]
    (Ψ : Θ → F) (θ₀ : Θ) :
    HasIdentifiableZero Ψ θ₀ =
      (Ψ θ₀ = 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Θ, ε ≤ dist θ θ₀ → δ ≤ ‖Ψ θ‖) := by rfl

/-- Characterization of `HasIdentifiableZero`. -/
@[simp, grind =]
theorem hasIdentifiableZero_iff [PseudoMetricSpace Θ] [SeminormedAddCommGroup F]
    {Ψ : Θ → F} {θ₀ : Θ} :
    HasIdentifiableZero Ψ θ₀ ↔
      Ψ θ₀ = 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Θ, ε ≤ dist θ θ₀ → δ ≤ ‖Ψ θ‖ := by rfl

/-- `Ψ` has an identifiable zero at `θ₀` if and only if `Ψ θ₀ = 0` and `θ ↦ -‖Ψ θ‖` is a
well-separated maximizer at `θ₀`. -/
theorem hasIdentifiableZero_iff_isWellSeparatedMaximizer_neg_norm
    [PseudoMetricSpace Θ] [NormedAddCommGroup F] {Ψ : Θ → F} {θ₀ : Θ} :
    HasIdentifiableZero Ψ θ₀ ↔
      Ψ θ₀ = 0 ∧ IsWellSeparatedMaximizer (fun θ ↦ -‖Ψ θ‖) θ₀ := by
  rw [hasIdentifiableZero_iff, isWellSeparatedMaximizer_iff]
  refine and_congr_right fun h0 ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun θ _ ↦ ?_
  rw [h0, norm_zero, neg_zero, zero_sub, neg_le_neg_iff]

end Definitions

/-! ### 2. Wald–van der Vaart Consistency of $M$- and $Z$-Estimators -/

section Consistency

/-- **Compactness implies well-separation**: on a compact metric space `Θ`, if `M : Θ → ℝ` is upper
semicontinuous and strictly maximized at `θ₀` (`∀ θ ≠ θ₀, M θ < M θ₀`), then `M` is well-separated
at `θ₀`. -/
theorem isWellSeparatedMaximizer_of_compact {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    {M : Θ → ℝ} {θ₀ : Θ} (hM : UpperSemicontinuous M) (hmax : ∀ θ ≠ θ₀, M θ < M θ₀) :
    IsWellSeparatedMaximizer M θ₀ := by
  rw [isWellSeparatedMaximizer_iff]; intro ε hε
  let K : Set Θ := {θ : Θ | ε ≤ dist θ θ₀}
  have hK_closed : IsClosed K := isClosed_le continuous_const (continuous_id.dist continuous_const)
  by_cases hK_ne : K.Nonempty
  · obtain ⟨θ_star, hθ_in, hθ_max⟩ :=
      UpperSemicontinuousOn.exists_isMaxOn hK_ne hK_closed.isCompact (hM.upperSemicontinuousOn K)
    have hne : θ_star ≠ θ₀ := fun heq ↦ by
      subst heq; have hge : ε ≤ dist θ_star θ_star := hθ_in; rw [dist_self] at hge; linarith
    refine ⟨(M θ₀ - M θ_star) / 2, by linarith [hmax θ_star hne], fun θ hθ ↦ ?_⟩
    linarith [isMaxOn_iff.mp hθ_max θ hθ, hmax θ_star hne]
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨1, zero_lt_one, fun θ hθ ↦ ?_⟩
    have hmem : θ ∈ K := hθ; rw [hK_ne] at hmem; exact False.elim hmem

/-- **Compactness implies identifiable zero**: on a compact metric space `Θ`, if `Ψ : Θ → F` is
continuous into a normed group `F`, `Ψ θ₀ = 0`, and `Ψ θ ≠ 0` for all `θ ≠ θ₀`, then `Ψ` has an
identifiable zero at `θ₀`. -/
theorem hasIdentifiableZero_of_compact {Θ F : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [NormedAddCommGroup F] {Ψ : Θ → F} {θ₀ : Θ} (hΨ : Continuous Ψ) (hΨ0 : Ψ θ₀ = 0)
    (huniq : ∀ θ ≠ θ₀, Ψ θ ≠ 0) :
    HasIdentifiableZero Ψ θ₀ := by
  rw [hasIdentifiableZero_iff_isWellSeparatedMaximizer_neg_norm]
  refine ⟨hΨ0, isWellSeparatedMaximizer_of_compact hΨ.norm.neg.upperSemicontinuous fun θ hne ↦ ?_⟩
  rw [hΨ0, norm_zero, neg_zero, neg_lt_zero]; exact norm_pos_iff.mpr (huniq θ hne)

section FiniteMeasureConsistency

variable {ι Θ F : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {l : Filter ι}

/-- **Measurable outer-envelope bound for $M$-estimator consistency**: under well-separation,
`IsApproxMaximizer`, and uniform discrepancy envelopes `|M_crit i ω θ - M θ| ≤ U i ω` with
`(P i).real {c ≤ U i} → 0`, for every `ε > 0` there exist measurable events `B i` containing
`{ω | ε ≤ dist (θ_hat i ω) θ₀}` with `(P i).real (B i) → 0` along `l`. -/
theorem exists_measurable_superset_tendsto_of_isApproxMaximizer [PseudoMetricSpace Θ]
    {M : Θ → ℝ} {M_crit : (i : ι) → Ω i → Θ → ℝ}
    {θ₀ : Θ} {θ_hat : (i : ι) → Ω i → Θ} {U : (i : ι) → Ω i → ℝ}
    (hsep : IsWellSeparatedMaximizer M θ₀) (hmax : IsApproxMaximizer l P M_crit θ₀ θ_hat)
    (hU_meas : ∀ i, Measurable (U i)) (hU_bound : ∀ i ω θ, |M_crit i ω θ - M θ| ≤ U i ω)
    (hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ U i ω}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (B i)) ∧
      (∀ i, {ω | ε ≤ dist (θ_hat i ω) θ₀} ⊆ B i) ∧
      Tendsto (fun i ↦ (P i).real (B i)) l (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
  obtain ⟨η, hη_meas, _, hη_tend, hη_opt⟩ := hmax
  let B : (i : ι) → Set (Ω i) := fun i ↦ {ω | δ ≤ 2 * U i ω + η i ω}
  have hB_meas (i : ι) : MeasurableSet (B i) :=
    measurableSet_le measurable_const ((measurable_const.mul (hU_meas i)).add (hη_meas i))
  have hB_sub (i : ι) : {ω : Ω i | ε ≤ dist (θ_hat i ω) θ₀} ⊆ B i := fun ω hω ↦ by
    change δ ≤ 2 * U i ω + η i ω
    linarith [hδ (θ_hat i ω) hω, (abs_le.mp (hU_bound i ω θ₀)).1, hη_opt i ω,
      (abs_le.mp (hU_bound i ω (θ_hat i ω))).2]
  have hB_union (i : ι) : B i ⊆ {ω | δ / 3 ≤ U i ω} ∪ {ω | δ / 3 ≤ η i ω} := fun ω hω ↦ by
    simp only [B, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt; linarith [hlt.1, hlt.2]
  have h_dom : Tendsto (fun i ↦ (P i).real {ω | δ / 3 ≤ U i ω} +
      (P i).real {ω | δ / 3 ≤ η i ω}) l (𝓝 0) := by
    simpa only [add_zero] using
      (hU_tend (δ / 3) (by positivity)).add (hη_tend (δ / 3) (by positivity))
  exact ⟨B, hB_meas, hB_sub, squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun i ↦ (measureReal_mono (hB_union i)).trans (measureReal_union_le _ _)) h_dom⟩

/-- **Sandwiched-event $M$-estimator consistency**: for events `A i ⊆ {ω | δ ≤ 2 * U i ω + η i ω}`
with `δ > 0` and vanishing-in-probability `U i` and `η i`, `(P i).real (A i) → 0` along `l`. -/
theorem tendsto_measureReal_of_superset_of_isApproxMaximizer
    {U η : (i : ι) → Ω i → ℝ} {A : (i : ι) → Set (Ω i)} {δ : ℝ} (hδ_pos : 0 < δ)
    (hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ U i ω}) l (𝓝 0))
    (hη_tend : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ η i ω}) l (𝓝 0))
    (hA_le : ∀ i, A i ⊆ {ω | δ ≤ 2 * U i ω + η i ω}) :
    Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 0) := by
  have h_dom : Tendsto (fun i ↦ (P i).real {ω | δ / 3 ≤ U i ω} +
      (P i).real {ω | δ / 3 ≤ η i ω}) l (𝓝 0) := by
    simpa only [add_zero] using
      (hU_tend (δ / 3) (by positivity)).add (hη_tend (δ / 3) (by positivity))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) h_dom
  have hsub : A i ⊆ {ω | δ / 3 ≤ U i ω} ∪ {ω | δ / 3 ≤ η i ω} := fun ω hω ↦ by
    have hδ_le : δ ≤ 2 * U i ω + η i ω := hA_le i hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]; by_contra! hlt; linarith [hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Wald–van der Vaart $M$-estimator consistency**: under `IsWellSeparatedMaximizer M θ₀`,
`IsApproxMaximizer l P M_crit θ₀ θ_hat`, and measurable uniform discrepancy bounds
`|M_crit i ω θ - M θ| ≤ U i ω` with `(P i).real {c ≤ U i} → 0`,
`(P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀} → 0` along `l` for every `ε > 0`. -/
theorem tendsto_measureReal_dist_ge_of_isApproxMaximizer [PseudoMetricSpace Θ]
    {M : Θ → ℝ} {M_crit : (i : ι) → Ω i → Θ → ℝ}
    {θ₀ : Θ} {θ_hat : (i : ι) → Ω i → Θ} {U : (i : ι) → Ω i → ℝ}
    (hsep : IsWellSeparatedMaximizer M θ₀) (hmax : IsApproxMaximizer l P M_crit θ₀ θ_hat)
    (hU_meas : ∀ i, Measurable (U i)) (hU_bound : ∀ i ω θ, |M_crit i ω θ - M θ| ≤ U i ω)
    (hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ U i ω}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0) := by
  obtain ⟨B, _, hB_sub, hB_tend⟩ :=
    exists_measurable_superset_tendsto_of_isApproxMaximizer hsep hmax hU_meas hU_bound hU_tend hε
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono (hB_sub i)) hB_tend

/-- **Wald–van der Vaart $Z$-estimator consistency**: under `HasIdentifiableZero Ψ θ₀`,
`IsApproxZEstimator l P Ψ_est θ_hat`, and uniform norm envelopes `‖Ψ_est i ω θ - Ψ θ‖ ≤ U i ω`
with `(P i).real {c ≤ U i} → 0`, `(P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀} → 0` along `l` for
every `ε > 0`. -/
theorem tendsto_measureReal_dist_ge_of_isApproxZEstimator
    [PseudoMetricSpace Θ] [SeminormedAddCommGroup F]
    {Ψ : Θ → F} {Ψ_est : (i : ι) → Ω i → Θ → F}
    {θ₀ : Θ} {θ_hat : (i : ι) → Ω i → Θ} {U : (i : ι) → Ω i → ℝ}
    (hid : HasIdentifiableZero Ψ θ₀) (hZ : IsApproxZEstimator l P Ψ_est θ_hat)
    (hU_bound : ∀ i ω θ, ‖Ψ_est i ω θ - Ψ θ‖ ≤ U i ω)
    (hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ U i ω}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0) := by
  obtain ⟨_, hsep⟩ := hid
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
  obtain ⟨η, _, _, hη_tend, hη_le⟩ := isApproxZEstimator_iff.mp hZ
  have hsub (i : ι) : {ω : Ω i | ε ≤ dist (θ_hat i ω) θ₀} ⊆
      {ω | δ / 2 ≤ U i ω} ∪ {ω | δ / 2 ≤ η i ω} := fun ω hω ↦ by
    have hδ_norm : δ ≤ ‖Ψ (θ_hat i ω)‖ := hδ (θ_hat i ω) hω
    have htri : ‖Ψ (θ_hat i ω)‖ ≤ U i ω + η i ω :=
      calc ‖Ψ (θ_hat i ω)‖
          = ‖Ψ_est i ω (θ_hat i ω) - (Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω))‖ := by abel_nf
        _ ≤ ‖Ψ_est i ω (θ_hat i ω)‖ + ‖Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)‖ := norm_sub_le _ _
        _ ≤ η i ω + U i ω := add_le_add (hη_le i ω) (hU_bound i ω (θ_hat i ω))
        _ = U i ω + η i ω := add_comm _ _
    simp only [Set.mem_union, Set.mem_ofPred_eq]; by_contra! hlt; linarith [hlt.1, hlt.2]
  have h_dom : Tendsto (fun i ↦ (P i).real {ω | δ / 2 ≤ U i ω} +
      (P i).real {ω | δ / 2 ≤ η i ω}) l (𝓝 0) := by
    simpa only [add_zero] using
      (hU_tend (δ / 2) (by positivity)).add (hη_tend (δ / 2) (by positivity))
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun i ↦ (measureReal_mono (hsub i)).trans (measureReal_union_le _ _)) h_dom

end FiniteMeasureConsistency

end Consistency

/-! ### 3. Quadratic Argmax Rate Bound, Normed-Space Bahadur Linearization, and Huber Sandwich -/

section QuadraticArgmaxRate

/-- **Deterministic quadratic argmax rate bound**: if `M θ - M θ₀ ≤ -κ * dist θ θ₀ ^ 2` (`κ > 0`),
`M_i θ₀ - η ≤ M_i θ` (`0 ≤ η`), and `(M_i θ - M θ) - (M_i θ₀ - M θ₀) ≤ r⁻¹ * G * dist θ θ₀ +
(κ / 2) * dist θ θ₀ ^ 2` (`0 < r`, `0 ≤ G`), then
`r * dist θ θ₀ ≤ (2 / κ) * G + √(2 / κ) * (r * √η)`. -/
theorem mul_dist_le_of_quadratic_curvature {Θ : Type*} [PseudoMetricSpace Θ]
    {M M_i : Θ → ℝ} {θ θ₀ : Θ} {r κ η G : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hcurv : M θ - M θ₀ ≤ -κ * dist θ θ₀ ^ 2) (hopt : M_i θ₀ - η ≤ M_i θ)
    (hinc : (M_i θ - M θ) - (M_i θ₀ - M θ₀) ≤ r⁻¹ * G * dist θ θ₀ + (κ / 2) * dist θ θ₀ ^ 2) :
    r * dist θ θ₀ ≤ (2 / κ) * G + √(2 / κ) * (r * √η) := by
  let d : ℝ := dist θ θ₀
  have hquad : (κ / 2) * d ^ 2 ≤ r⁻¹ * G * d + η := by linarith
  let a : ℝ := κ⁻¹ * r⁻¹ * G
  let b : ℝ := √(2 / κ) * √η
  have hsq : (d - a) ^ 2 ≤ a ^ 2 + (2 / κ) * η := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2 / κ)
    have h_lhs : (2 / κ) * ((κ / 2) * d ^ 2) = d ^ 2 := by field_simp
    rw [h_lhs, mul_add] at hmul
    calc (d - a) ^ 2 = d ^ 2 - (2 / κ) * (r⁻¹ * G * d) + a ^ 2 := by dsimp [a]; field_simp; ring
      _ ≤ a ^ 2 + (2 / κ) * η := by linarith
  have hb_sq : b ^ 2 = (2 / κ) * η := by
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hη]
  have hsq2 : (d - a) ^ 2 ≤ (a + b) ^ 2 :=
    calc (d - a) ^ 2 ≤ a ^ 2 + b ^ 2 := hb_sq ▸ hsq
      _ ≤ (a + b) ^ 2 := by nlinarith [ (by positivity : 0 ≤ a), (by positivity : 0 ≤ b)]
  have hd_sub : d - a ≤ a + b := (abs_le_of_sq_le_sq' hsq2 (by positivity)).2
  calc r * d ≤ r * (2 * a + b) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    _ = (2 / κ) * G + √(2 / κ) * (r * √η) := by dsimp [a, b]; field_simp

/-- Local-ball version of `ProbabilityTheory.mul_dist_le_of_quadratic_curvature` on
`{θ' | dist θ' θ₀ < δ₀}`. -/
theorem mul_dist_le_of_local_quadratic_curvature {Θ : Type*} [PseudoMetricSpace Θ]
    {M M_i : Θ → ℝ} {θ θ₀ : Θ} {r κ δ₀ η G : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hδ : dist θ θ₀ < δ₀) (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hcurv : ∀ θ' : Θ, dist θ' θ₀ < δ₀ → M θ' - M θ₀ ≤ -κ * dist θ' θ₀ ^ 2)
    (hopt : M_i θ₀ - η ≤ M_i θ)
    (hinc : (M_i θ - M θ) - (M_i θ₀ - M θ₀) ≤ r⁻¹ * G * dist θ θ₀ + (κ / 2) * dist θ θ₀ ^ 2) :
    r * dist θ θ₀ ≤ (2 / κ) * G + √(2 / κ) * (r * √η) :=
  mul_dist_le_of_quadratic_curvature hr hκ hη hG (hcurv θ hδ) hopt hinc

/-- **Stochastic $O_P(1)$ quadratic argmax rate bound**: if `(P i).real {δ₀ ≤ dist (θ_hat i) θ₀} →
0`, `r i ^ 2 * η i → 0` in probability, and `G i ≥ 0` is uniformly tight in probability along `l`,
then `r i * dist (θ_hat i ω) θ₀` is uniformly tight in probability along `l`. -/
theorem uniformTight_mul_dist_of_quadratic_curvature
    {ι Θ : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [PseudoMetricSpace Θ]
    {l : Filter ι} {r : ι → ℝ} {M : Θ → ℝ} {M_crit : (i : ι) → Ω i → Θ → ℝ}
    {θ₀ : Θ} {θ_hat : (i : ι) → Ω i → Θ} {η G : (i : ι) → Ω i → ℝ} {κ δ₀ : ℝ}
    (hr : ∀ᶠ i in l, 0 < r i) (hκ : 0 < κ)
    (hcurv : ∀ θ : Θ, dist θ θ₀ < δ₀ → M θ - M θ₀ ≤ -κ * dist θ θ₀ ^ 2)
    (hη_nn : ∀ i ω, 0 ≤ η i ω) (hG_nn : ∀ i ω, 0 ≤ G i ω)
    (hopt : ∀ i ω, M_crit i ω θ₀ - η i ω ≤ M_crit i ω (θ_hat i ω))
    (hinc : ∀ i ω, dist (θ_hat i ω) θ₀ < δ₀ →
      (M_crit i ω (θ_hat i ω) - M (θ_hat i ω)) - (M_crit i ω θ₀ - M θ₀) ≤
        (r i)⁻¹ * G i ω * dist (θ_hat i ω) θ₀ + (κ / 2) * dist (θ_hat i ω) θ₀ ^ 2)
    (hcons : Tendsto (fun i ↦ (P i).real {ω | δ₀ ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0))
    (hη_rate : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ r i ^ 2 * η i ω}) l (𝓝 0))
    (hG_tight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, (P i).real {ω | K ≤ G i ω} < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ i in l, (P i).real {ω | C ≤ r i * dist (θ_hat i ω) θ₀} < ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨K, hK_pos, hev_G⟩ := hG_tight (ε / 3) hε3
  let C : ℝ := (2 / κ) * K + √(2 / κ) + 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hr, hev_G, hcons.eventually (gt_mem_nhds hε3),
    (hη_rate 1 zero_lt_one).eventually (gt_mem_nhds hε3)] with i hri_pos hiG hicons hiη
  have hsub : {ω : Ω i | C ≤ r i * dist (θ_hat i ω) θ₀} ⊆
      ({ω | δ₀ ≤ dist (θ_hat i ω) θ₀} ∪ {ω | K ≤ G i ω}) ∪ {ω | 1 ≤ r i ^ 2 * η i ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood; obtain ⟨⟨hδ_lt, hG_lt⟩, hη_lt⟩ := hgood
    have hdet := mul_dist_le_of_local_quadratic_curvature hri_pos hκ hδ_lt (hη_nn i ω) (hG_nn i ω)
      hcurv (hopt i ω) (hinc i ω hδ_lt)
    have hr_sqrt_η : r i * √(η i ω) ≤ 1 := by
      have hsq_le : (r i * √(η i ω)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hη_nn i ω), one_pow]; exact hη_lt.le
      exact (abs_le_of_sq_le_sq' hsq_le zero_le_one).2
    have h1 : (2 / κ) * G i ω ≤ (2 / κ) * K := mul_le_mul_of_nonneg_left hG_lt.le (by positivity)
    have h2 : √(2 / κ) * (r i * √(η i ω)) ≤ √(2 / κ) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hr_sqrt_η
    exact not_le_of_gt (by dsimp [C]; linarith : r i * dist (θ_hat i ω) θ₀ < C) hω
  have hicons' : (P i).real {ω | δ₀ ≤ dist (θ_hat i ω) θ₀} < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hicons
  have hiη' : (P i).real {ω | 1 ≤ r i ^ 2 * η i ω} < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hiη
  calc (P i).real {ω | C ≤ r i * dist (θ_hat i ω) θ₀}
      ≤ (P i).real (({ω | δ₀ ≤ dist (θ_hat i ω) θ₀} ∪ {ω | K ≤ G i ω}) ∪
          {ω | 1 ≤ r i ^ 2 * η i ω}) := measureReal_mono hsub
    _ ≤ ((P i).real {ω | δ₀ ≤ dist (θ_hat i ω) θ₀} + (P i).real {ω | K ≤ G i ω}) +
          (P i).real {ω | 1 ≤ r i ^ 2 * η i ω} :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ < ε := by linarith

end QuadraticArgmaxRate

section BahadurAndSandwich

private lemma measureReal_quad_union_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S A₁ A₂ A₃ A₄ : Set α} {η : ℝ} (hsub : S ⊆ (A₁ ∪ A₂) ∪ (A₃ ∪ A₄))
    (h₁ : μ.real A₁ < η / 4) (h₂ : μ.real A₂ < η / 4)
    (h₃ : μ.real A₃ < η / 4) (h₄ : μ.real A₄ < η / 4) : μ.real S < η :=
  calc μ.real S ≤ μ.real ((A₁ ∪ A₂) ∪ (A₃ ∪ A₄)) := measureReal_mono hsub
    _ ≤ (μ.real A₁ + μ.real A₂) + (μ.real A₃ + μ.real A₄) :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
          (measureReal_union_le _ _))
    _ < η := by linarith

section BahadurNormed

variable {ι E F Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {l : Filter ι} {r : ι → ℝ} {Ψ : E → F} {V : E ≃L[ℝ] F} {θ₀ : E}
  {Ψ_est : (i : ι) → Ω i → E → F} {θ_hat : (i : ι) → Ω i → E} {Z : Ω' → F}

private lemma exists_eventually_mul_norm_sub_gt_lt_of_zEstimator
    {c : ℝ} (hc_pos : 0 < c) (hV_lower : ∀ h : E, c * ‖h‖ ≤ ‖V h‖)
    (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0) (hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] F) θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P')
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in l, (P i).real {ω | M < r i * ‖θ_hat i ω - θ₀‖} < η := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨K, _, hev_K⟩ := hCLT.exists_eventually_measureReal_norm_ge_lt hη4
  have hc4_pos : 0 < c / 4 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound hc4_pos)
  let R : E → F := fun θ ↦ Ψ θ - V (θ - θ₀)
  let ΔΨ : (i : ι) → Ω i → F := fun i ω ↦
    (Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)
  let M : ℝ := max 1 ((2 / c) * (K + 1 + c / 4))
  refine ⟨M, le_max_left _ _, ?_⟩
  filter_upwards [hev_K, (hθ_cons δ hδ_pos).eventually (gt_mem_nhds hη4),
    (hZ_approx 1 zero_lt_one).eventually (gt_mem_nhds hη4),
    (hequicont (c / 4) hc4_pos).eventually (gt_mem_nhds hη4),
    hr.eventually (eventually_gt_atTop 0)] with i hiK hiθ hiZ hieq hri_pos
  have hsub : {ω : Ω i | M < r i * ‖θ_hat i ω - θ₀‖} ⊆
      ({ω | K ≤ ‖r i • Ψ_est i ω θ₀‖} ∪ {ω | δ ≤ ‖θ_hat i ω - θ₀‖}) ∪
      ({ω | 1 ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖} ∪
        {ω | (c / 4) * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤ ‖ΔΨ i ω‖}) := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood; obtain ⟨⟨hK_lt, hδ_lt⟩, ⟨hZ_lt, heq_lt⟩⟩ := hgood
    have hR_le : ‖R (θ_hat i ω)‖ ≤ (c / 4) * ‖θ_hat i ω - θ₀‖ := by
      simpa only [R, hΨ0, sub_zero, ContinuousLinearEquiv.coe_coe] using
        hδ (by rwa [dist_eq_norm] : dist (θ_hat i ω) θ₀ < δ)
    have hm : V (θ_hat i ω - θ₀) =
        Ψ_est i ω (θ_hat i ω) - Ψ_est i ω θ₀ - ΔΨ i ω - R (θ_hat i ω) := by
      dsimp [ΔΨ, R]; rw [hΨ0, sub_zero]; abel
    have half_c : (c / 2) * ‖θ_hat i ω - θ₀‖ ≤
        ‖Ψ_est i ω θ₀‖ + ‖Ψ_est i ω (θ_hat i ω)‖ + (c / 4) * (r i)⁻¹ := by
      have hV_ub : ‖V (θ_hat i ω - θ₀)‖ ≤
          ‖Ψ_est i ω θ₀‖ + ‖Ψ_est i ω (θ_hat i ω)‖ + ‖ΔΨ i ω‖ + ‖R (θ_hat i ω)‖ := by
        rw [hm]; linarith [norm_sub_le (Ψ_est i ω (θ_hat i ω) - Ψ_est i ω θ₀ - ΔΨ i ω)
          (R (θ_hat i ω)), norm_sub_le (Ψ_est i ω (θ_hat i ω) - Ψ_est i ω θ₀) (ΔΨ i ω),
          norm_sub_le (Ψ_est i ω (θ_hat i ω)) (Ψ_est i ω θ₀)]
      linarith [(hV_lower (θ_hat i ω - θ₀)).trans hV_ub, heq_lt, hR_le]
    have hr_Psi0 : r i * ‖Ψ_est i ω θ₀‖ < K := by
      rwa [norm_smul, Real.norm_of_nonneg hri_pos.le] at hK_lt
    have hr_Psi_hat : r i * ‖Ψ_est i ω (θ_hat i ω)‖ < 1 := by
      rwa [norm_smul, Real.norm_of_nonneg hri_pos.le] at hZ_lt
    have hr_inv : r i * ((c / 4) * (r i)⁻¹) = c / 4 := by field_simp [hri_pos.ne']
    have h_prod : (c / 2) * (r i * ‖θ_hat i ω - θ₀‖) ≤ K + 1 + c / 4 := by
      linarith [mul_le_mul_of_nonneg_left half_c hri_pos.le,
        show (c / 2) * (r i * ‖θ_hat i ω - θ₀‖) = r i * ((c / 2) * ‖θ_hat i ω - θ₀‖) by ring]
    have h1 := mul_le_mul_of_nonneg_left h_prod (by positivity : 0 ≤ 2 / c)
    have h2 : (2 / c) * ((c / 2) * (r i * ‖θ_hat i ω - θ₀‖)) = r i * ‖θ_hat i ω - θ₀‖ := by
      field_simp [hc_pos.ne']
    rw [h2] at h1; exact not_le_of_gt hω (h1.trans (le_max_right _ _))
  refine measureReal_quad_union_lt hsub hiK ?_ ?_ ?_
  · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hiθ
  · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hiZ
  · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hieq

/-- **Normed-space Bahadur linearization in probability**: if `Ψ : E → F` has Fréchet derivative
`V : E ≃L[ℝ] F` at `θ₀` with `Ψ θ₀ = 0`, `r → +∞` along `l`, `θ_hat i → θ₀` in `(P i).real`
probability, `r i • Ψ_est i · (θ_hat i ·) → 0` in probability, the stochastic equicontinuity
remainder is `o_P(r⁻¹ + ‖θ_hat - θ₀‖)`, and `r i • Ψ_est i · θ₀ → Z` in distribution, then
`‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖ → 0` in `(P i).real`-probability along
`l`. -/
theorem tendsto_bahadur_representation_of_zEstimator
    (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0) (hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] F) θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖}) l (𝓝 0) := by
  by_cases hE : Subsingleton E
  · have h0 (i : ι) (ω : Ω i) : r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀) = 0 :=
      Subsingleton.elim _ _
    have hemp (i : ι) : {ω : Ω i | ε ≤ 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hε
    simp_rw [h0, norm_zero, hemp, measureReal_empty]; exact tendsto_const_nhds
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hV_inv_le (x : E) : ‖x‖ ≤ ‖(V.symm : F →L[ℝ] E)‖ * ‖V x‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, V.symm_apply_apply] using
        (V.symm : F →L[ℝ] E).le_opNorm (V x)
    have hVsymm_pos : 0 < ‖(V.symm : F →L[ℝ] E)‖ := by
      by_contra! hnonpos
      linarith [norm_pos_iff.mpr hv₀, hV_inv_le v₀,
        mul_nonpos_of_nonpos_of_nonneg hnonpos (norm_nonneg (V v₀))]
    let c : ℝ := ‖(V.symm : F →L[ℝ] E)‖⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hVsymm_pos
    have hV_lower (h : E) : c * ‖h‖ ≤ ‖V h‖ :=
      calc c * ‖h‖ ≤ c * (‖(V.symm : F →L[ℝ] E)‖ * ‖V h‖) :=
            mul_le_mul_of_nonneg_left (hV_inv_le h) hc_pos.le
        _ = ‖V h‖ := by dsimp [c]; field_simp [hVsymm_pos.ne']
    let R : E → F := fun θ ↦ Ψ θ - V (θ - θ₀)
    let ΔΨ : (i : ι) → Ω i → F := fun i ω ↦
      (Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)
    rw [Metric.tendsto_nhds]; intro η hη
    have hη4 : 0 < η / 4 := by positivity
    obtain ⟨M, _, hev_M⟩ := exists_eventually_mul_norm_sub_gt_lt_of_zEstimator hc_pos hV_lower
      hr hΨ0 hΨ_deriv hθ_cons hZ_approx hequicont hCLT hη4
    let α : ℝ := ε / (4 * ‖(V.symm : F →L[ℝ] E)‖ * (M + 1))
    have hα_pos : 0 < α := by positivity
    let β : ℝ := ε / (4 * ‖(V.symm : F →L[ℝ] E)‖)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound hα_pos)
    filter_upwards [hev_M, (hθ_cons δ' hδ'_pos).eventually (gt_mem_nhds hη4),
      (hZ_approx β (by positivity)).eventually (gt_mem_nhds hη4),
      (hequicont α hα_pos).eventually (gt_mem_nhds hη4),
      hr.eventually (eventually_gt_atTop 0)] with i hiM hiθ hiZ hieq hri_pos
    have hsub : {ω : Ω i | ε ≤ ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖} ⊆
        ({ω | M < r i * ‖θ_hat i ω - θ₀‖} ∪ {ω | δ' ≤ ‖θ_hat i ω - θ₀‖}) ∪
        ({ω | β ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖} ∪
          {ω | α * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤ ‖ΔΨ i ω‖}) := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hgood; obtain ⟨⟨hM_le, hδ'_lt⟩, ⟨hZ_lt, heq_lt⟩⟩ := hgood
      have hR_le : ‖R (θ_hat i ω)‖ ≤ α * ‖θ_hat i ω - θ₀‖ := by
        simpa only [R, hΨ0, sub_zero, ContinuousLinearEquiv.coe_coe] using
          hδ' (by rwa [dist_eq_norm] : dist (θ_hat i ω) θ₀ < δ')
      have hid : r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀) =
          V.symm (r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω - r i • R (θ_hat i ω)) := by
        have hmaster : V (θ_hat i ω - θ₀) + Ψ_est i ω θ₀ =
            Ψ_est i ω (θ_hat i ω) - ΔΨ i ω - R (θ_hat i ω) := by
          dsimp [ΔΨ, R]; rw [hΨ0, sub_zero]; abel
        rw [← V.symm_apply_apply (r i • (θ_hat i ω - θ₀)), ← map_add, map_smul, ← smul_add,
          hmaster, smul_sub, smul_sub]
      have hnorm_le : ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖ ≤
          ‖(V.symm : F →L[ℝ] E)‖ *
            (‖r i • Ψ_est i ω (θ_hat i ω)‖ + r i * ‖ΔΨ i ω‖ + r i * ‖R (θ_hat i ω)‖) := by
        rw [hid]
        have hop := (V.symm : F →L[ℝ] E).le_opNorm
          (r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω - r i • R (θ_hat i ω))
        rw [ContinuousLinearEquiv.coe_coe] at hop
        refine hop.trans (mul_le_mul_of_nonneg_left ?_ hVsymm_pos.le)
        have htri : ‖r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω - r i • R (θ_hat i ω)‖ ≤
            ‖r i • Ψ_est i ω (θ_hat i ω)‖ + ‖r i • ΔΨ i ω‖ + ‖r i • R (θ_hat i ω)‖ := by
          linarith [norm_sub_le (r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω)
            (r i • R (θ_hat i ω)), norm_sub_le (r i • Ψ_est i ω (θ_hat i ω)) (r i • ΔΨ i ω)]
        simpa only [norm_smul (r i) (ΔΨ i ω), norm_smul (r i) (R (θ_hat i ω)),
          Real.norm_of_nonneg hri_pos.le] using htri
      have hr_Δ : r i * ‖ΔΨ i ω‖ ≤ α * (1 + M) :=
        calc r i * ‖ΔΨ i ω‖ ≤ r i * (α * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖)) :=
              mul_le_mul_of_nonneg_left heq_lt.le hri_pos.le
          _ = α * (r i * (r i)⁻¹ + r i * ‖θ_hat i ω - θ₀‖) := by ring
          _ = α * (1 + r i * ‖θ_hat i ω - θ₀‖) := by rw [mul_inv_cancel₀ hri_pos.ne']
          _ ≤ α * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
      have hr_R : r i * ‖R (θ_hat i ω)‖ ≤ α * M :=
        calc r i * ‖R (θ_hat i ω)‖ ≤ α * (r i * ‖θ_hat i ω - θ₀‖) := by
              linarith [mul_le_mul_of_nonneg_left hR_le hri_pos.le]
          _ ≤ α * M := mul_le_mul_of_nonneg_left hM_le hα_pos.le
      have h1 : ‖(V.symm : F →L[ℝ] E)‖ * ‖r i • Ψ_est i ω (θ_hat i ω)‖ < ε / 4 := by
        have h2 : ‖(V.symm : F →L[ℝ] E)‖ * β = ε / 4 := by dsimp [β]; field_simp [hVsymm_pos.ne']
        exact h2 ▸ mul_lt_mul_of_pos_left hZ_lt hVsymm_pos
      have h2 : ‖(V.symm : F →L[ℝ] E)‖ * (α * (1 + M)) = ε / 4 := by
        dsimp [α]; field_simp [hVsymm_pos.ne', (by positivity : (0 : ℝ) < M + 1).ne']; ring
      have h3 : ‖(V.symm : F →L[ℝ] E)‖ * (α * M) ≤ ε / 4 := by
        linarith [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith : M ≤ 1 + M) hα_pos.le) hVsymm_pos.le]
      exact not_le_of_gt (by
        linarith [hnorm_le, mul_le_mul_of_nonneg_left hr_Δ hVsymm_pos.le,
          mul_le_mul_of_nonneg_left hr_R hVsymm_pos.le]) hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine measureReal_quad_union_lt hsub hiM ?_ ?_ ?_
    · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hiθ
    · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hiZ
    · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hieq

section BahadurDistributional

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [l.IsCountablyGenerated]

/-- **Normed-space asymptotic distributional convergence of $Z$-estimators**: under the hypotheses
of `ProbabilityTheory.tendsto_bahadur_representation_of_zEstimator` on a second-countable real
normed Borel space `E` and a real normed Borel space `F` along a countably generated filter `l`, if
each `θ_hat i` is `(P i)`-a.e. measurable, then `r i • (θ_hat i ω - θ₀)` converges in distribution
along `l` to `ω' ↦ -V.symm (Z ω')`. -/
theorem tendstoInDistribution_of_zEstimator_bahadur
    (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0) (hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] F) θ₀)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P') :
    TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l (fun ω' ↦ -V.symm (Z ω')) P P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (hCLT.continuous_comp (g := fun y : F ↦ -V.symm y) V.symm.continuous.neg)
    (fun i ↦ (measurable_const_smul (r i)).comp_aemeasurable ((hθ_meas i).sub_const θ₀))
    fun ε hε ↦ (tendsto_bahadur_representation_of_zEstimator hr hΨ0 hΨ_deriv hθ_cons hZ_approx
      hequicont hCLT hε).congr fun i ↦ ?_
  congr 1; ext ω; simp only [Function.comp_apply, dist_eq_norm, sub_neg_eq_add]

/-- Combined **Bahadur representation and distributional convergence** for normed-space
$Z$-estimators. -/
theorem bahadur_representation_and_tendstoInDistribution
    (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0) (hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] F) θ₀)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P') :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖}) l (𝓝 0)) ∧
    TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l (fun ω' ↦ -V.symm (Z ω')) P P' :=
  ⟨fun _ hε ↦ tendsto_bahadur_representation_of_zEstimator hr hΨ0 hΨ_deriv hθ_cons hZ_approx
      hequicont hCLT hε,
    tendstoInDistribution_of_zEstimator_bahadur hr hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx
      hequicont hCLT⟩

end BahadurDistributional

end BahadurNormed

section HuberSandwich

variable {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

private lemma inv_mul_self_mul_inv_transpose_eq_inv
    {V : Matrix I₀ I₀ ℝ} (hV : V.PosDef) :
    V⁻¹ * V * V⁻¹.transpose = V⁻¹ := by
  have hunit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hsymm : V⁻¹.transpose = V⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.inv.isHermitian.eq
  rw [Matrix.nonsing_inv_mul V hunit, Matrix.one_mul, hsymm]

section SandwichLimit

variable {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
  {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
  {Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀} {V S : Matrix I₀ I₀ ℝ}
  {θ₀ : EuclideanSpace ℝ I₀}
  {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀}
  {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
  {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → EuclideanSpace ℝ I₀}

/-- **Huber sandwich asymptotic normality**: on `EuclideanSpace ℝ I₀` (`[Fintype I₀]
[DecidableEq I₀]`), if `Ψ` has nonsingular Jacobian `V` at `θ₀` (`IsUnit V.det`,
`HasFDerivAt Ψ (Matrix.toEuclideanCLM V) θ₀`), `Ψ θ₀ = 0`, `r i • Ψ_est i · θ₀ → Z` in distribution
with `HasLaw Z (multivariateGaussian 0 S) P'` (`S.PosSemidef`), and the consistency, approximate
$Z$-estimator, and stochastic equicontinuity conditions hold, then `r i • (θ_hat i ω - θ₀)`
converges in distribution along `l` to any `W` with Huber sandwich Gaussian law
`multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)`. -/
theorem tendstoInDistribution_huber_sandwich_multivariateGaussian
    (hV : IsUnit V.det) (hS : S.PosSemidef) (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hW : HasLaw W (multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)) P'') :
    TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l W P P'' := by
  have hV_ne : V.det ≠ 0 := isUnit_iff_ne_zero.mp hV
  have hΨ_deriv' : HasFDerivAt Ψ (V.toEuclideanCLE hV_ne :
      EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ I₀) θ₀ := by
    rwa [Matrix.coe_toEuclideanCLE]
  have hbah := tendstoInDistribution_of_zEstimator_bahadur (V := V.toEuclideanCLE hV_ne)
    hr hΨ0 hΨ_deriv' hθ_meas hθ_cons hZ_approx hequicont hCLT
  let L : Matrix I₀ I₀ ℝ := -V⁻¹
  have hfun : (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')) =
      (fun x ↦ L.toEuclideanLin x + 0) ∘ Z := by ext ω' k; simp [L]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ I₀ ↦ L.toEuclideanLin x + 0) := by fun_prop
  have hmap : P'.map (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')) =
      multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose) := by
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS L 0, map_zero, add_zero]
    have hcov : L * S * L.transpose = V⁻¹ * S * V⁻¹.transpose := by
      change (-V⁻¹) * S * (-V⁻¹).transpose = V⁻¹ * S * V⁻¹.transpose
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hcov]
  have hpm : (P'.map (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω'))).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hmap.trans hW.map_eq.symm)
  exact ⟨hbah.forall_aemeasurable, hW.aemeasurable, hpm ▸ hbah.tendsto⟩

/-- **Bartlett information-equality asymptotic normality**: when `V : Matrix I₀ I₀ ℝ` is symmetric
positive definite (`V.PosDef`) and `r i • Ψ_est i · θ₀` converges in distribution to
`multivariateGaussian 0 V`, `r i • (θ_hat i ω - θ₀)` converges in distribution along `l` to any `W`
with inverse-information Gaussian law `multivariateGaussian 0 V⁻¹`. -/
theorem tendstoInDistribution_information_equality_multivariateGaussian
    (hV : V.PosDef) (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 V) P')
    (hW : HasLaw W (multivariateGaussian 0 V⁻¹) P'') :
    TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l W P P'' :=
  tendstoInDistribution_huber_sandwich_multivariateGaussian
    ((Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit) hV.posSemidef hr hΨ0 hΨ_deriv hθ_meas hθ_cons
    hZ_approx hequicont hCLT hZ ((inv_mul_self_mul_inv_transpose_eq_inv hV).symm ▸ hW)

end SandwichLimit

end HuberSandwich

end BahadurAndSandwich

/-! ### 4. Non-Vacuity, Separation, and 2D Huber Sandwich Witnesses -/

section NonVacuityWitnesses

/-- Positive and negative separation witnesses on the nontrivial parameter space `ℝ` for both
`ProbabilityTheory.IsWellSeparatedMaximizer` and `ProbabilityTheory.HasIdentifiableZero`. -/
theorem exists_wellSeparated_and_identifiableZero_witnesses :
    Nontrivial ℝ ∧
      (∃ M : ℝ → ℝ, IsWellSeparatedMaximizer M 0) ∧
      (∃ M : ℝ → ℝ, ¬ IsWellSeparatedMaximizer M 0) ∧
      (∃ Ψ : ℝ → ℝ, HasIdentifiableZero Ψ 0) ∧
      (∃ Ψ : ℝ → ℝ, ¬ HasIdentifiableZero Ψ 0) := by
  refine ⟨inferInstance, ⟨fun θ ↦ -θ ^ 2, ?_⟩, ⟨fun _ ↦ 0, ?_⟩, ⟨id, ?_⟩, ⟨fun _ ↦ 0, ?_⟩⟩
  · rw [isWellSeparatedMaximizer_iff]; intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun θ hθ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hθ
    have hsq : ε ^ 2 ≤ θ ^ 2 := by nlinarith [abs_nonneg θ, sq_abs θ]
    linarith
  · rw [isWellSeparatedMaximizer_iff]; push Not
    exact ⟨1, zero_lt_one, fun δ hδ ↦ ⟨1, by simp, by linarith⟩⟩
  · rw [hasIdentifiableZero_iff]
    exact ⟨rfl, fun ε hε ↦ ⟨ε, hε, fun θ hθ ↦ by simpa [Real.dist_eq] using hθ⟩⟩
  · rw [hasIdentifiableZero_iff]; rintro ⟨_, hsep⟩
    obtain ⟨δ, hδ, hle⟩ := hsep 1 zero_lt_one
    have h0 : δ ≤ ‖(0 : ℝ)‖ := hle 1 (by simp)
    rw [norm_zero] at h0; linarith

/-- Positive and negative separation witnesses on `ℝ` equipped with `gaussianReal 0 1` for both
`ProbabilityTheory.IsApproxMaximizer` and `ProbabilityTheory.IsApproxZEstimator`. -/
theorem exists_approxMaximizer_and_approxZEstimator_witnesses :
    Nontrivial ℝ ∧
      (∃ (M_crit : ℕ → ℝ → ℝ → ℝ) (θ_hat : ℕ → ℝ → ℝ),
        IsApproxMaximizer atTop (fun _ ↦ gaussianReal 0 1) M_crit 0 θ_hat) ∧
      (∃ (M_crit : ℕ → ℝ → ℝ → ℝ) (θ_hat : ℕ → ℝ → ℝ),
        ¬ IsApproxMaximizer atTop (fun _ ↦ gaussianReal 0 1) M_crit 0 θ_hat) ∧
      (∃ (Ψ_est : ℕ → ℝ → ℝ → ℝ) (θ_hat : ℕ → ℝ → ℝ),
        IsApproxZEstimator atTop (fun _ ↦ gaussianReal 0 1) Ψ_est θ_hat) ∧
      (∃ (Ψ_est : ℕ → ℝ → ℝ → ℝ) (θ_hat : ℕ → ℝ → ℝ),
        ¬ IsApproxZEstimator atTop (fun _ ↦ gaussianReal 0 1) Ψ_est θ_hat) := by
  let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hdecay : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦ (P n).real {ω : ℝ | c ≤ 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
    intro c hc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)] with n hn
    have hemp : {ω : ℝ | c ≤ 1 / ((n : ℝ) + 1)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hn
    change 0 = (P n).real {ω : ℝ | c ≤ 1 / ((n : ℝ) + 1)}; rw [hemp, measureReal_empty]
  refine ⟨inferInstance,
    ⟨fun _ _ θ ↦ -θ ^ 2, fun n _ ↦ (√((n : ℝ) + 1))⁻¹, ?_⟩,
    ⟨fun _ _ θ ↦ -θ ^ 2, fun _ _ ↦ 1, ?_⟩,
    ⟨fun _ _ θ ↦ θ, fun n _ ↦ 1 / ((n : ℝ) + 1), ?_⟩,
    ⟨fun _ _ θ ↦ θ, fun _ _ ↦ 1, ?_⟩⟩
  · rw [isApproxMaximizer_iff]
    refine ⟨fun n _ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ measurable_const, fun n _ ↦ by positivity,
      hdecay, fun n _ ↦ ?_⟩
    change -(0 : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ≤ -((√((n : ℝ) + 1))⁻¹) ^ 2
    rw [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), one_div]; linarith
  · rw [isApproxMaximizer_iff]; rintro ⟨η, _, _, hη_tend, hη_opt⟩
    have hge1 (n : ℕ) : {ω : ℝ | (1 : ℝ) ≤ η n ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; linarith [hη_opt n ω]
    have h1 : Tendsto (fun n : ℕ ↦ (P n).real {ω : ℝ | (1 : ℝ) ≤ η n ω}) atTop (𝓝 1) := by
      simp_rw [hge1, probReal_univ]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 (hη_tend 1 zero_lt_one))
  · rw [isApproxZEstimator_iff]
    refine ⟨fun n _ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ measurable_const, fun n _ ↦ by positivity,
      hdecay, fun n _ ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
  · rw [isApproxZEstimator_iff]; rintro ⟨η, _, _, hη_tend, hη_le⟩
    have hge1 (n : ℕ) : {ω : ℝ | (1 : ℝ) ≤ η n ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h := hη_le n ω; rwa [norm_one] at h
    have h1 : Tendsto (fun n : ℕ ↦ (P n).real {ω : ℝ | (1 : ℝ) ≤ η n ω}) atTop (𝓝 1) := by
      simp_rw [hge1, probReal_univ]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 (hη_tend 1 zero_lt_one))

/-- Positive and negative separation witnesses on `ℝ` equipped with `gaussianReal 0 1` for
`ProbabilityTheory.IsApproxZEstimatorAtRate` at the diverging rate `r n = (n : ℝ) + 1`. -/
theorem exists_approxZEstimatorAtRate_witnesses :
    Nontrivial ℝ ∧
      (∃ (Ψ_est : ℕ → ℝ → ℝ → ℝ) (θ_hat : ℕ → ℝ → ℝ),
        IsApproxZEstimatorAtRate atTop (fun _ ↦ gaussianReal 0 1)
          (fun n : ℕ ↦ (n : ℝ) + 1) Ψ_est θ_hat) ∧
      (∃ (Ψ_est : ℕ → ℝ → ℝ → ℝ) (θ_hat : ℕ → ℝ → ℝ),
        ¬ IsApproxZEstimatorAtRate atTop (fun _ ↦ gaussianReal 0 1)
          (fun n : ℕ ↦ (n : ℝ) + 1) Ψ_est θ_hat) := by
  let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hdecay : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦ (P n).real {ω : ℝ | c ≤ 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
    intro c hc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)] with n hn
    have hemp : {ω : ℝ | c ≤ 1 / ((n : ℝ) + 1)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hn
    change 0 = (P n).real {ω : ℝ | c ≤ 1 / ((n : ℝ) + 1)}; rw [hemp, measureReal_empty]
  refine ⟨inferInstance,
    ⟨fun _ _ θ ↦ θ, fun n _ ↦ 1 / ((n : ℝ) + 1) ^ 2, ?_⟩,
    ⟨fun _ _ θ ↦ θ, fun n _ ↦ 1 / ((n : ℝ) + 1), ?_⟩⟩
  · rw [isApproxZEstimatorAtRate_iff]
    refine ⟨fun n _ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ measurable_const, fun n _ ↦ by positivity,
      hdecay, fun n _ ↦ ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hmul : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2) = 1 / ((n : ℝ) + 1) := by
      field_simp [hpos.ne']
    exact hmul.le
  · rw [isApproxZEstimatorAtRate_iff]; rintro ⟨η, _, _, hη_tend, hη_le⟩
    have hge1 (n : ℕ) : {ω : ℝ | (1 : ℝ) ≤ η n ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h := hη_le n ω
      rw [Real.norm_of_nonneg (by positivity), mul_one_div_cancel hpos.ne'] at h
      exact h
    have h1 : Tendsto (fun n : ℕ ↦ (P n).real {ω : ℝ | (1 : ℝ) ≤ η n ω}) atTop (𝓝 1) := by
      simp_rw [hge1, probReal_univ]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 (hη_tend 1 zero_lt_one))

private noncomputable def witnessBreadMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 0], ![0, 1]]

private noncomputable def witnessMeatMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4, 0], ![0, 1]]

private lemma isUnit_det_witnessBreadMatrix : IsUnit witnessBreadMatrix.det := by
  have hdet : witnessBreadMatrix.det = 2 := by rw [Matrix.det_fin_two]; simp [witnessBreadMatrix]
  rw [hdet]; exact isUnit_iff_ne_zero.mpr two_ne_zero

private lemma posSemidef_witnessMeatMatrix : witnessMeatMatrix.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMeatMatrix], fun x ↦ ?_⟩
  have hval : star x ⬝ᵥ witnessMeatMatrix.mulVec x = 4 * x 0 ^ 2 + x 1 ^ 2 := by
    simp [witnessMeatMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]; positivity

private lemma sandwich_witness_eq_one :
    witnessBreadMatrix⁻¹ * witnessMeatMatrix * witnessBreadMatrix⁻¹.transpose =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hinv : witnessBreadMatrix⁻¹ = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessBreadMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]; ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessMeatMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of
`ProbabilityTheory.tendstoInDistribution_huber_sandwich_multivariateGaussian` with anisotropic bread
matrix `V = diag(2, 1)` and meat matrix `S = diag(4, 1)` (`S ≠ V`), whose sandwich covariance
`V⁻¹ * S * V⁻¹ᵀ = 1` produces standard 2D Gaussian asymptotic normality around a nonzero `θ₀`. -/
theorem exists_huber_sandwich_normality_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (V S : Matrix (Fin 2) (Fin 2) ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2))
        (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (Ψ_est : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (θ_hat : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ),
        θ₀ ≠ 0 ∧ V ≠ S ∧ IsUnit V.det ∧ S.PosSemidef ∧
        Tendsto r atTop atTop ∧ Ψ θ₀ = 0 ∧
        HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀ ∧
        (∀ n, AEMeasurable (θ_hat n) (multivariateGaussian 0 S)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (multivariateGaussian 0 S).real
          {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (multivariateGaussian 0 S).real
          {ω | ε ≤ ‖r n • Ψ_est n ω (θ_hat n ω)‖}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (multivariateGaussian 0 S).real
          {ω | ε * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
            ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0)) ∧
        TendstoInDistribution (fun n ω ↦ r n • Ψ_est n ω θ₀) atTop id
          (fun _ ↦ multivariateGaussian 0 S) (multivariateGaussian 0 S) ∧
        TendstoInDistribution (fun n ω ↦ r n • (θ_hat n ω - θ₀)) atTop id
          (fun _ ↦ multivariateGaussian 0 S)
          (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let V := witnessBreadMatrix
  let S := witnessMeatMatrix
  have hV_unit : IsUnit V.det := isUnit_det_witnessBreadMatrix
  have hS_psd : S.PosSemidef := posSemidef_witnessMeatMatrix
  have hVS_ne : V ≠ S := fun h ↦ by
    have h00 : V 0 0 = S 0 0 := congrFun (congrFun h 0) 0
    simp [V, S, witnessBreadMatrix, witnessMeatMatrix] at h00
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
  have _ : IsProbabilityMeasure P₀ := inferInstance
  let θ₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -1]
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_pos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_top : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let LV := Matrix.toEuclideanCLM (𝕜 := ℝ) V
  let LV_inv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
  let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ ↦ LV (θ - θ₀)
  let Ψ_est : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω θ ↦ Ψ θ + (r n)⁻¹ • ω
  let θ_hat : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ θ₀ - (r n)⁻¹ • LV_inv ω
  have hΨ0 : Ψ θ₀ = 0 := by simp [Ψ]
  have hΨ_deriv : HasFDerivAt Ψ LV θ₀ := by
    have heq : Ψ = fun θ ↦ LV θ - LV θ₀ := by ext θ i; simp [Ψ]
    rw [heq]; exact (LV.hasFDerivAt (x := θ₀)).sub_const (LV θ₀)
  have hθ_meas (n : ℕ) : AEMeasurable (θ_hat n) P₀ :=
    (measurable_const.sub (LV_inv.measurable.const_smul (r n)⁻¹)).aemeasurable
  have hΨ_theta0 : (fun n (ω : EuclideanSpace ℝ (Fin 2)) ↦ r n • Ψ_est n ω θ₀) = fun _ ↦ id := by
    ext n ω i; simp [Ψ_est, hΨ0, smul_smul, (hr_pos n).ne']
  have hCLT : TendstoInDistribution (fun n ω ↦ r n • Ψ_est n ω θ₀) atTop id (fun _ ↦ P₀) P₀ := by
    rw [hΨ_theta0]; exact tendstoInDistribution_const aemeasurable_id
  have hscale_hat : (fun n (ω : EuclideanSpace ℝ (Fin 2)) ↦ r n • (θ_hat n ω - θ₀)) =
      fun _ ω ↦ -LV_inv ω := by
    ext n ω i; simp [θ_hat, smul_neg, smul_smul, (hr_pos n).ne']
  have hCLT_hat : TendstoInDistribution (fun n ω ↦ r n • (θ_hat n ω - θ₀)) atTop
      (fun ω ↦ -LV_inv ω) (fun _ ↦ P₀) P₀ := by
    rw [hscale_hat]
    exact tendstoInDistribution_const LV_inv.continuous.neg.measurable.aemeasurable
  have hθ_cons (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr_top hCLT_hat hε
  have hZ_exact (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : Ψ_est n ω (θ_hat n ω) = 0 := by
    have hV_mul (x : EuclideanSpace ℝ (Fin 2)) : LV (LV_inv x) = x :=
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        (isUnit_iff_ne_zero.mp hV_unit) x
    dsimp [Ψ_est, Ψ, θ_hat]; rw [sub_sub_cancel_left, map_neg, map_smul, hV_mul, neg_add_cancel]
  have h_emp_tend {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hS : ∀ n ω, ω ∉ S n) :
      Tendsto (fun n ↦ P₀.real (S n)) atTop (𝓝 0) := by
    simp_rw [fun n ↦ Set.eq_empty_of_forall_notMem (hS n), measureReal_empty]
    exact tendsto_const_nhds
  have hZ_approx (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ ‖r n • Ψ_est n ω (θ_hat n ω)‖}) atTop (𝓝 0) :=
    h_emp_tend fun n ω (hge : ε ≤ ‖r n • Ψ_est n ω (θ_hat n ω)‖) ↦ by
      rw [hZ_exact, smul_zero, norm_zero] at hge; exact not_lt_of_ge hge hε
  have hequicont (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P₀.real {ω | ε * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
        ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) :=
    h_emp_tend fun n ω hge ↦ by
      have hge' : ε * ((r n)⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
          ‖(Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀)‖ := hge
      have hdiff : (Ψ_est n ω (θ_hat n ω) - Ψ (θ_hat n ω)) - (Ψ_est n ω θ₀ - Ψ θ₀) = 0 := by
        dsimp [Ψ_est]; abel
      rw [hdiff, norm_zero] at hge'
      exact not_lt_of_ge hge'
        (mul_pos hε (add_pos_of_pos_of_nonneg (inv_pos.mpr (hr_pos n)) (norm_nonneg _)))
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose))
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    sandwich_witness_eq_one.symm ▸ HasLaw.id
  have hsandwich := tendstoInDistribution_huber_sandwich_multivariateGaussian
    hV_unit hS_psd hr_top hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT HasLaw.id hW_law
  exact ⟨hnt, V, S, θ₀, Ψ, Ψ_est, θ_hat, r, hθ₀_ne, hVS_ne, hV_unit, hS_psd, hr_top, hΨ0,
    hΨ_deriv, hθ_meas, hθ_cons, hZ_approx, hequicont, hCLT, hsandwich⟩

end NonVacuityWitnesses

end ProbabilityTheory

end
