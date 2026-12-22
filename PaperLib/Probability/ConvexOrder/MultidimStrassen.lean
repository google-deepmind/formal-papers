module

public import PaperLib.Probability.ConvexOrder.Coupling
public import PaperLib.Probability.Independence.InfiniteConvolution.ThreeSeries

import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Duality.BoundedBelow

/-!
# Measure Standard Deviation and the Multidimensional Strassen Theorem

This module develops the scalar standard deviation of measures on real normed and inner product
spaces, its affine equivariance, degeneracy characterization, and monotonicity under convex
stochastic order, and proves Strassen's theorem in finite-dimensional real inner product spaces:
two Borel probability measures stand in `ProbabilityTheory.ConvexOrder` if and only if they admit
a transport-plan one-step martingale coupling (`ProbabilityTheory.IsMartingaleCouplingMeasure`).

The multidimensional Strassen existence proof combines:
1. Weak (narrow) compactness and convexity of `TauCeti.IsCoupling` on Polish spaces together with
   uniform tail-retraction continuity of `π ↦ ∫ p, ⟪Φ p.1, p.2 - p.1⟫ ∂π` for continuous compactly
   supported vector fields `Φ : E → E`.
2. Finite-dimensional Hahn–Banach separation on `Fin N → ℝ` and `TauCeti`'s Polish Kantorovich
   duality (`TauCeti.isLUB_kantorovichDualValue_of_lowerSemicontinuous_bddBelow`)
   applied to `c(x, y) = ⟪Ψ x, y - x⟫`, bounding any dual-feasible pair `(φ, ψ)` via the Lipschitz
   convex envelope `h y = ⨆ x, (φ x - ⟪Ψ x, y - x⟫)`.
3. Finite intersection compactness and radial-cutoff measure extensionality lifting vanishing
   against compactly supported continuous vector fields to cylinder set-integral equality.

## Main declarations

* `ProbabilityTheory.measureStdDev`, `ProbabilityTheory.measureStdDev_def`,
  `ProbabilityTheory.measureStdDev_zero`, `ProbabilityTheory.measureStdDev_nonneg`,
  `ProbabilityTheory.measureStdDev_sq`, `ProbabilityTheory.measureStdDev_dirac`: scalar standard
  deviation `√(measureVariance η)` and basic algebraic identities.
* `ProbabilityTheory.measureMean_map_smul`, `ProbabilityTheory.measureVariance_map_smul`,
  `ProbabilityTheory.measureStdDev_map_smul`, `ProbabilityTheory.measureMean_map_add_const`,
  `ProbabilityTheory.measureVariance_map_add_const`,
  `ProbabilityTheory.measureStdDev_map_add_const`: dilation equivariance and translation
  invariance of mean, variance, and standard deviation.
* `ProbabilityTheory.convexOrder_dirac_measureMean`,
  `ProbabilityTheory.measureVariance_eq_zero_iff`, `ProbabilityTheory.measureStdDev_eq_zero_iff`,
  `ProbabilityTheory.measureVariance_le_of_convexOrder`,
  `ProbabilityTheory.measureStdDev_le_of_convexOrder`: Jensen barycenter lower bound, Dirac
  characterization of zero variance/standard deviation, and convex-order monotonicity of variance
  and standard deviation.
* `ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder`,
  `ProbabilityTheory.exists_isMartingaleCouplingMeasure_iff_convexOrder`: multidimensional
  Strassen martingale coupling existence and characterization in finite-dimensional real inner
  product Borel spaces.
* `ProbabilityTheory.exists_ne_isMartingaleCouplingMeasure_euclideanSpace_two`,
  `ProbabilityTheory.not_exists_isMartingaleCouplingMeasure_of_measureMean_ne`,
  `ProbabilityTheory.exists_not_isMartingaleCouplingMeasure_euclideanSpace_two`: positive and
  negative non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and Banach spaces.

## References

* Karol Bołbotowski, Guy Bouchitté, *Sharp inequalities between Zolotarev and Wasserstein
  distances in $\mathrm{P}_2(\mathbb{R}^d)$*, arXiv:2511.00232 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Standard deviation, affine equivariance, and convex-order variance monotonicity -/

section MeasureStdDevBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The scalar standard deviation $\sigma_\eta = \sqrt{V(\eta)}$ of a measure $\eta$ on a real
normed space $E$. -/
noncomputable def measureStdDev (η : Measure E) : ℝ :=
  Real.sqrt (measureVariance η)

/-- Definitional unfolding of `ProbabilityTheory.measureStdDev`. -/
theorem measureStdDev_def (η : Measure E) :
    measureStdDev η = Real.sqrt (measureVariance η) := by rfl

/-- The standard deviation of the zero measure is $0$. -/
@[simp, grind =]
theorem measureStdDev_zero : measureStdDev (0 : Measure E) = 0 := by
  rw [measureStdDev_def, measureVariance_zero, Real.sqrt_zero]

/-- For every measure $\eta$, `measureStdDev η` is nonnegative. -/
theorem measureStdDev_nonneg (η : Measure E) : 0 ≤ measureStdDev η :=
  Real.sqrt_nonneg (measureVariance η)

/-- Squaring `measureStdDev η` recovers `measureVariance η`. -/
@[simp, grind =]
theorem measureStdDev_sq (η : Measure E) : measureStdDev η ^ 2 = measureVariance η :=
  Real.sq_sqrt (measureVariance_nonneg η)

/-- The standard deviation of `Measure.dirac a` is $0$ in a complete real normed space with
measurable singletons. -/
@[simp, grind =]
theorem measureStdDev_dirac [MeasurableSingletonClass E] [CompleteSpace E] (a : E) :
    measureStdDev (Measure.dirac a) = 0 := by
  rw [measureStdDev_def, measureVariance_dirac, Real.sqrt_zero]

end MeasureStdDevBasic

section AffineEquivarianceHelpers

private lemma not_integrable_norm_sub_sq_of_not_integrable_id {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {η : Measure E}
    [IsFiniteMeasure η] (hη : ¬ Integrable (id : E → E) η) (m : E) :
    ¬ Integrable (fun x : E ↦ ‖x - m‖ ^ 2) η := by
  intro hsq
  apply hη
  refine ((integrable_const (1 + ‖m‖)).add hsq).mono' continuous_id.aestronglyMeasurable
    (ae_of_all η fun x ↦ ?_)
  have htri : ‖x‖ ≤ ‖x - m‖ + ‖m‖ := norm_le_norm_sub_add x m
  have hquad : ‖x - m‖ ≤ 1 + ‖x - m‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - m‖ - 1), norm_nonneg (x - m)]
  change ‖x‖ ≤ 1 + ‖m‖ + ‖x - m‖ ^ 2
  linarith

end AffineEquivarianceHelpers

section AffineEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushing a Borel measure $\eta$ on a second-countable real normed space forward along scalar
multiplication $x \mapsto c \bullet x$ scales its mean by $c$. -/
theorem measureMean_map_smul (c : ℝ) (η : Measure E) :
    measureMean (η.map fun x ↦ c • x) = c • measureMean η := by
  rw [measureMean_def, measureMean_def,
    integral_map (f := fun y : E ↦ y) (continuous_const_smul c).measurable.aemeasurable
      continuous_id.aestronglyMeasurable,
    integral_smul]

/-- Pushing a Borel measure $\eta$ on a second-countable real normed space forward along scalar
multiplication $x \mapsto c \bullet x$ scales its variance by $c ^ 2$. -/
theorem measureVariance_map_smul (c : ℝ) (η : Measure E) :
    measureVariance (η.map fun x ↦ c • x) = c ^ 2 * measureVariance η := by
  rw [measureVariance_def, measureMean_map_smul,
    integral_map (continuous_const_smul c).measurable.aemeasurable
      (by fun_prop : Continuous fun y : E ↦ ‖y - c • measureMean η‖ ^ 2).aestronglyMeasurable]
  simp_rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, ← measureVariance_def]

/-- Pushing a Borel measure $\eta$ on a second-countable real normed space forward along scalar
multiplication $x \mapsto c \bullet x$ scales its standard deviation by $|c|$. -/
theorem measureStdDev_map_smul (c : ℝ) (η : Measure E) :
    measureStdDev (η.map fun x ↦ c • x) = |c| * measureStdDev η := by
  rw [measureStdDev_def, measureVariance_map_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← measureStdDev_def]

/-- Translating a Borel probability measure $\eta$ with integrable identity by $x \mapsto x + a$
shifts its mean by $a$. -/
theorem measureMean_map_add_const [CompleteSpace E] {η : Measure E} [IsProbabilityMeasure η]
    (hη : Integrable (id : E → E) η) (a : E) :
    measureMean (η.map fun x ↦ x + a) = measureMean η + a := by
  rw [measureMean_def, measureMean_def,
    integral_map (f := fun y : E ↦ y) (measurable_add_const a).aemeasurable
      continuous_id.aestronglyMeasurable,
    integral_add (f := fun x : E ↦ x) hη (integrable_const a),
    integral_const, probReal_univ, one_smul]

/-- Variance is invariant under translation $x \mapsto x + a$ for any Borel probability measure
$\eta$ on a second-countable real Banach space. -/
theorem measureVariance_map_add_const [CompleteSpace E] (η : Measure E) [IsProbabilityMeasure η]
    (a : E) :
    measureVariance (η.map fun x ↦ x + a) = measureVariance η := by
  by_cases hη : Integrable (id : E → E) η
  · rw [measureVariance_def, measureMean_map_add_const hη a,
      integral_map (measurable_add_const a).aemeasurable
        (by fun_prop : Continuous fun y : E ↦ ‖y - (measureMean η + a)‖ ^ 2).aestronglyMeasurable]
    simp_rw [add_sub_add_right_eq_sub, ← measureVariance_def]
  · have : IsProbabilityMeasure (η.map fun x ↦ x + a) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const a).aemeasurable).mpr inferInstance
    have hmap_not_int : ¬ Integrable (id : E → E) (η.map fun x ↦ x + a) := fun hmap ↦
      hη (((integrable_map_measure continuous_id.aestronglyMeasurable
        (measurable_add_const a).aemeasurable).mp hmap |>.sub (integrable_const a)).congr
        (ae_of_all η fun x ↦ add_sub_cancel_right x a))
    rw [measureVariance_def, measureVariance_def,
      integral_undef (not_integrable_norm_sub_sq_of_not_integrable_id hmap_not_int _),
      integral_undef (not_integrable_norm_sub_sq_of_not_integrable_id hη _)]

/-- Standard deviation is invariant under translation $x \mapsto x + a$ for any Borel probability
measure $\eta$ on a second-countable real Banach space. -/
theorem measureStdDev_map_add_const [CompleteSpace E] (η : Measure E) [IsProbabilityMeasure η]
    (a : E) :
    measureStdDev (η.map fun x ↦ x + a) = measureStdDev η := by
  rw [measureStdDev_def, measureVariance_map_add_const, ← measureStdDev_def]

end AffineEquivariance

section VarianceAndConvexOrder

/-- By Jensen's inequality, any Borel measure $\mu$ with finite first moment on a real Banach space
dominates the Dirac mass at its mean `Measure.dirac (measureMean μ)` in
`ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_dirac_measureMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (hμ : HasFiniteFirstMoment μ) :
    ConvexOrder (Measure.dirac (measureMean μ)) μ :=
  convexOrder_dirac_of_integral_id_eq hμ (measureMean_def μ).symm

/-- For a Borel probability measure $\eta$ on a real Banach space with `MemLp id 2 η`, the variance
`measureVariance η` vanishes if and only if $\eta$ is the Dirac mass at `measureMean η`. -/
theorem measureVariance_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {η : Measure E}
    [IsProbabilityMeasure η] (hη : MemLp (id : E → E) 2 η) :
    measureVariance η = 0 ↔ η = Measure.dirac (measureMean η) := by
  refine ⟨fun hzero ↦ ?_, fun hdirac ↦ by rw [hdirac, measureVariance_dirac]⟩
  set m : E := measureMean η
  have hint : Integrable (fun x : E ↦ ‖x - m‖ ^ 2) η :=
    (hη.sub (memLp_const m)).integrable_norm_pow two_ne_zero
  rw [measureVariance_def] at hzero
  have hae_eq : ∀ᵐ x ∂η, x = m :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero).mono fun x hx ↦
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hx : ‖x - m‖ ^ 2 = 0)))
  have hcompl_zero : η ({m}ᶜ) = 0 := by
    rwa [ae_iff, show {x : E | ¬ x = m} = {m}ᶜ from rfl] at hae_eq
  ext s hs
  rw [Measure.dirac_apply' m hs]
  by_cases hms : m ∈ s
  · have hs_compl : η (sᶜ) = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hms)) hcompl_zero
    have huniv : η s + η (sᶜ) = 1 := by rw [measure_add_measure_compl hs, measure_univ]
    rw [hs_compl, add_zero] at huniv
    simp [hms, huniv]
  · have hs_zero : η s = 0 := measure_mono_null
      (fun x hxs ↦ show x ∈ ({m} : Set E)ᶜ from fun hxm ↦ hms (Set.mem_singleton_iff.mp hxm ▸ hxs))
      hcompl_zero
    simp [hms, hs_zero]

/-- For a Borel probability measure $\eta$ on a real Banach space with `MemLp id 2 η`, the standard
deviation `measureStdDev η` vanishes if and only if $\eta$ is the Dirac mass at `measureMean η`. -/
theorem measureStdDev_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {η : Measure E}
    [IsProbabilityMeasure η] (hη : MemLp (id : E → E) 2 η) :
    measureStdDev η = 0 ↔ η = Measure.dirac (measureMean η) := by
  rw [measureStdDev_def, Real.sqrt_eq_zero (measureVariance_nonneg η),
    measureVariance_eq_zero_iff hη]

private lemma convexOn_univ_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq₁ : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq₂ : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  simpa only [smul_eq_mul] using hsq₁.trans hsq₂

/-- On a real Hilbert space, `ConvexOrder μ ν` implies `measureVariance μ ≤ measureVariance ν`
whenever both measures have finite second moments (`MemLp id 2`). -/
theorem measureVariance_le_of_convexOrder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {μ ν : Measure E}
    (h : ConvexOrder μ ν) (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν) :
    measureVariance μ ≤ measureVariance ν := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean : measureMean μ = measureMean ν := by
    rw [measureMean_def, measureMean_def]
    exact h.integral_id_eq
  rw [measureVariance_eq_integral_norm_sq_sub μ hμ, measureVariance_eq_integral_norm_sq_sub ν hν,
    hmean]
  have hle : ∫ x, ‖x‖ ^ 2 ∂μ ≤ ∫ y, ‖y‖ ^ 2 ∂ν :=
    h.integral_le convexOn_univ_norm_sq (by fun_prop)
      (hμ.integrable_norm_pow two_ne_zero) (hν.integrable_norm_pow two_ne_zero)
  linarith

/-- On a real Hilbert space, `ConvexOrder μ ν` implies `measureStdDev μ ≤ measureStdDev ν`
whenever both measures have finite second moments (`MemLp id 2`). -/
theorem measureStdDev_le_of_convexOrder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {μ ν : Measure E}
    (h : ConvexOrder μ ν) (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν) :
    measureStdDev μ ≤ measureStdDev ν := by
  rw [measureStdDev_def, measureStdDev_def]
  exact Real.sqrt_le_sqrt (measureVariance_le_of_convexOrder h hμ hν)

end VarianceAndConvexOrder

/-! ### Multidimensional Strassen's martingale coupling theorem -/

section StrassenAuxNormed

private noncomputable def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (y : E) : E :=
  (r / max r ‖y‖) • y

private lemma continuous_radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : Continuous (radialRetract r : E → E) := by
  unfold radialRetract
  refine (continuous_const.div (continuous_const.max continuous_norm) ?_).smul continuous_id
  intro y
  exact (hr.trans_le (le_max_left r ‖y‖)).ne'

private lemma norm_radialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (y : E) :
    ‖radialRetract r y‖ ≤ r := by
  rw [radialRetract, norm_smul, Real.norm_of_nonneg
    (div_nonneg hr.le (hr.le.trans (le_max_left r ‖y‖)))]
  rcases le_total ‖y‖ r with hy | hy
  · rw [max_eq_left hy, div_self hr.ne', one_mul]
    exact hy
  · have hy_pos : 0 < ‖y‖ := hr.trans_le hy
    rw [max_eq_right hy, div_mul_cancel₀ r hy_pos.ne']

private lemma norm_sub_radialRetract_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (y : E) :
    ‖y - radialRetract r y‖ = max (‖y‖ - r) 0 := by
  rw [radialRetract]
  rcases le_total ‖y‖ r with hy | hy
  · rw [max_eq_left hy, div_self hr.ne', one_smul, sub_self, norm_zero,
      max_eq_right (sub_nonpos.mpr hy)]
  · have hy_pos : 0 < ‖y‖ := hr.trans_le hy
    have hsub : y - (r / max r ‖y‖) • y = ((‖y‖ - r) / ‖y‖) • y := by
      rw [max_eq_right hy, sub_div, div_self hy_pos.ne', sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hy) hy_pos.le),
      div_mul_cancel₀ _ hy_pos.ne', max_eq_left (sub_nonneg.mpr hy)]

private lemma exists_bound_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Φ : E → E} (hΦ_cont : Continuous Φ)
    (hΦ_cs : HasCompactSupport Φ) :
    ∃ M ≥ 0, ∃ R ≥ 0, (∀ x, ‖Φ x‖ ≤ M) ∧ (∀ x, R < ‖x‖ → Φ x = 0) ∧
      ∀ x, |⟪Φ x, x⟫| ≤ M * R := by
  obtain ⟨M₀, hM₀⟩ := hΦ_cs.exists_bound_of_continuous hΦ_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x, ‖Φ x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  obtain ⟨R₀, hR₀⟩ := hΦ_cs.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hR : ∀ x, R < ‖x‖ → Φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : E) R₀ :=
      hR₀ (subset_tsupport Φ (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R₀ 0]
  refine ⟨M, hM_nn, R, hR_nn, hM, hR, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx
  · calc |⟪Φ x, x⟫| ≤ ‖Φ x‖ * ‖x‖ := abs_real_inner_le_norm (Φ x) x
      _ ≤ M * R := mul_le_mul (hM x) hx (norm_nonneg x) hM_nn
  · rw [hR x hx, inner_zero_left, abs_zero]
    exact mul_nonneg hM_nn hR_nn

private lemma tendsto_integral_norm_tail {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} (hν : Integrable (id : E → E) ν) :
    Tendsto (fun n : ℕ ↦ ∫ y : E, max (‖y‖ - ((n : ℝ) + 1)) 0 ∂ν) atTop (𝓝 0) := by
  have hbound : ∀ (n : ℕ) (y : E), ‖max (‖y‖ - ((n : ℝ) + 1)) 0‖ ≤ ‖y‖ := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg y)
  have hlim : ∀ y : E, Tendsto (fun n : ℕ ↦ max (‖y‖ - ((n : ℝ) + 1)) 0) atTop (𝓝 0) := fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle : ‖y‖ ≤ (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    exact (max_eq_right (sub_nonpos.mpr hle)).symm
  simpa using tendsto_integral_of_dominated_convergence (fun y : E ↦ ‖y‖)
    (fun n ↦
      (by fun_prop : Continuous fun y : E ↦ max (‖y‖ - ((n : ℝ) + 1)) 0).aestronglyMeasurable)
    hν.norm (fun n ↦ ae_of_all ν (hbound n)) (ae_of_all ν hlim)

private noncomputable def radialCutoff {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - ‖x‖))

private lemma continuous_radialCutoff {E : Type*} [NormedAddCommGroup E] (n : ℕ) :
    Continuous (radialCutoff n : E → ℝ) := by
  unfold radialCutoff; fun_prop

private lemma radialCutoff_nonneg {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    0 ≤ radialCutoff n x :=
  le_max_left 0 _

private lemma radialCutoff_le_one {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    radialCutoff n x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma hasCompactSupport_radialCutoff_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) (h : E →ᵇ ℝ) :
    HasCompactSupport (fun x : E ↦ radialCutoff n x * h x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ((n : ℝ) + 1))
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hzero : radialCutoff n x = 0 := by
    unfold radialCutoff
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  exact hx (by rw [hzero, zero_mul])

private lemma tendsto_radialCutoff {E : Type*} [NormedAddCommGroup E] (x : E) :
    Tendsto (fun n : ℕ ↦ radialCutoff n x) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hle : ‖x‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  dsimp only [radialCutoff]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i t hit ih =>
    rw [Finset.forall_mem_cons] at hf
    obtain ⟨ht_int, ht_eq⟩ := ih hf.2
    simp_rw [Finset.sum_cons]
    exact ⟨hf.1.add ht_int, by rw [integral_add hf.1 ht_int, ht_eq]⟩

private lemma dualValue_le_zero_of_convexOrder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    (hcx : ConvexOrder μ ν) {Ψ : E → E} (hΨ_cont : Continuous Ψ) (hΨ_cs : HasCompactSupport Ψ)
    {φ ψ : E → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hfeas : TauCeti.DualFeasible (fun z : E × E ↦ (⟪Ψ z.1, z.2 - z.1⟫ : EReal)) φ ψ) :
    TauCeti.kantorovichDualValue μ ν φ ψ ≤ 0 := by
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ_int : Integrable (id : E → E) μ := hcx.hasFiniteFirstMoment_left.integrable_id
  have hν_int : Integrable (id : E → E) ν := hcx.hasFiniteFirstMoment_right.integrable_id
  obtain ⟨M, hM_nn, R, _, hM, _, hMR⟩ := exists_bound_of_hasCompactSupport hΨ_cont hΨ_cs
  have hfeas_real : ∀ x y : E, φ x + ψ y ≤ ⟪Ψ x, y - x⟫ := fun x y ↦ by
    have hxy := (TauCeti.dualFeasible_iff.mp hfeas) x y
    rw [← EReal.coe_add] at hxy
    exact EReal.coe_le_coe_iff.mp hxy
  have hφ_ub : ∀ x : E, φ x ≤ M * R - ψ 0 := fun x ↦ by
    have hx0 := hfeas_real x 0
    rw [zero_sub, inner_neg_right] at hx0
    linarith [neg_abs_le ⟪Ψ x, x⟫, hMR x]
  have hbdd : ∀ y : E, BddAbove (Set.range fun x : E ↦ φ x - ⟪Ψ x, y - x⟫) := fun y ↦ by
    refine ⟨(2 * (M * R) - ψ 0) + M * ‖y‖, Set.forall_mem_range.mpr fun x ↦ ?_⟩
    rw [inner_sub_right]
    have hxy : |⟪Ψ x, y⟫| ≤ M * ‖y‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg y))
    linarith [hφ_ub x, neg_abs_le ⟪Ψ x, y⟫, le_abs_self ⟪Ψ x, x⟫, hMR x]
  let h : E → ℝ := fun y ↦ ⨆ x : E, (φ x - ⟪Ψ x, y - x⟫)
  have hφ_le_h : ∀ x : E, φ x ≤ h x := fun x ↦ by
    have hxx : φ x = φ x - ⟪Ψ x, x - x⟫ := by rw [sub_self, inner_zero_right, sub_zero]
    exact hxx.trans_le (le_ciSup (hbdd x) x)
  have hh_le_neg_ψ : ∀ y : E, h y ≤ -ψ y := fun y ↦
    ciSup_le fun x ↦ by linarith [hfeas_real x y]
  have h_lip : LipschitzWith ⟨M, hM_nn⟩ h :=
    LipschitzWith.of_le_add_mul ⟨M, hM_nn⟩ fun y₁ y₂ ↦ ciSup_le fun x ↦ by
      have hdiff : φ x - ⟪Ψ x, y₁ - x⟫ = (φ x - ⟪Ψ x, y₂ - x⟫) + (-⟪Ψ x, y₁ - y₂⟫) := by
        rw [inner_sub_right, inner_sub_right, inner_sub_right]; ring
      have hnorm : -⟪Ψ x, y₁ - y₂⟫ ≤ (⟨M, hM_nn⟩ : ℝ≥0) * dist y₁ y₂ := by
        change -⟪Ψ x, y₁ - y₂⟫ ≤ M * dist y₁ y₂
        rw [dist_eq_norm]
        exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)))
      rw [hdiff]
      exact add_le_add (le_ciSup (hbdd y₂) x) hnorm
  have h_conv : ConvexOn ℝ Set.univ h := ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
    rw [smul_eq_mul, smul_eq_mul]
    refine ciSup_le fun x ↦ ?_
    have hvec : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
      calc (a • y₁ + b • y₂) - x = (a • y₁ + b • y₂) - (a + b) • x := by rw [hab, one_smul]
        _ = a • (y₁ - x) + b • (y₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hlin : φ x - ⟪Ψ x, (a • y₁ + b • y₂) - x⟫ =
        a * (φ x - ⟪Ψ x, y₁ - x⟫) + b * (φ x - ⟪Ψ x, y₂ - x⟫) := by
      rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc φ x - (a * ⟪Ψ x, y₁ - x⟫ + b * ⟪Ψ x, y₂ - x⟫)
          = (a + b) * φ x - (a * ⟪Ψ x, y₁ - x⟫ + b * ⟪Ψ x, y₂ - x⟫) := by rw [hab, one_mul]
        _ = a * (φ x - ⟪Ψ x, y₁ - x⟫) + b * (φ x - ⟪Ψ x, y₂ - x⟫) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd y₁) x) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (hbdd y₂) x) hb)⟩
  have hh_μ : Integrable h μ := integrable_of_lipschitzWith_of_integrable_id hμ_int h_lip
  have hh_ν : Integrable h ν := integrable_of_lipschitzWith_of_integrable_id hν_int h_lip
  have hint_φ : ∫ x, φ x ∂μ ≤ ∫ x, h x ∂μ := integral_mono hφ hh_μ hφ_le_h
  have hint_ψ : ∫ y, ψ y ∂ν ≤ -∫ y, h y ∂ν := by
    rw [← integral_neg]
    exact integral_mono hψ hh_ν.neg fun y ↦ by linarith [hh_le_neg_ψ y]
  have hint_cx : ∫ x, h x ∂μ ≤ ∫ y, h y ∂ν := hcx.integral_le h_conv h_lip.continuous hh_μ hh_ν
  rw [TauCeti.kantorovichDualValue_def]
  linarith

private abbrev CompactSupportVecField (E : Type*) [TopologicalSpace E] [Zero E] :=
  {Φ : E → E // Continuous Φ ∧ HasCompactSupport Φ}

end StrassenAuxNormed

section MultidimStrassen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_inner_sub_of_hasCompactSupport {π : Measure (E × E)} {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (hν : Integrable (id : E → E) ν)
    {Φ : E → E} (hΦ_cont : Continuous Φ) (hΦ_cs : HasCompactSupport Φ) :
    Integrable (fun p : E × E ↦ ⟪Φ p.1, p.2 - p.1⟫) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨M, _, R, _, hM, _, hMR⟩ := exists_bound_of_hasCompactSupport hΦ_cont hΦ_cs
  have hcont : Continuous (fun p : E × E ↦ ⟪Φ p.1, p.2 - p.1⟫) :=
    (hΦ_cont.comp continuous_fst).inner (continuous_snd.sub continuous_fst)
  refine (((hπ.integrable_comp_snd hν.norm).const_mul M).add
    (integrable_const (M * R))).mono' hcont.aestronglyMeasurable (ae_of_all π fun p ↦ ?_)
  rw [Real.norm_eq_abs, inner_sub_right]
  exact (abs_sub _ _).trans ((add_le_add (abs_real_inner_le_norm _ _) (hMR p.1)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hM p.1) (norm_nonneg _)) le_rfl))

private lemma continuousOn_integral_inner_sub {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hν : Integrable (id : E → E) ν) {Φ : E → E} (hΦ_cont : Continuous Φ)
    (hΦ_cs : HasCompactSupport Φ) :
    ContinuousOn (fun π : ProbabilityMeasure (E × E) ↦ ∫ p, ⟪Φ p.1, p.2 - p.1⟫ ∂π.toMeasure)
      {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν} := by
  set C : Set (ProbabilityMeasure (E × E)) :=
    {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν}
  set J : ProbabilityMeasure (E × E) → ℝ := fun π ↦ ∫ p, ⟪Φ p.1, p.2 - p.1⟫ ∂π.toMeasure
  obtain ⟨M, hM_nn, R, _, hM, _, hMR⟩ := exists_bound_of_hasCompactSupport hΦ_cont hΦ_cs
  let G_bcf : ℕ → (E × E) →ᵇ ℝ := fun n ↦
    let r : ℝ := (n : ℝ) + 1
    have hr : 0 < r := by positivity
    { toFun := fun p ↦ ⟪Φ p.1, radialRetract r p.2 - p.1⟫
      continuous_toFun := (hΦ_cont.comp continuous_fst).inner
        (((continuous_radialRetract hr).comp continuous_snd).sub continuous_fst)
      map_bounded' := ⟨2 * (M * r + M * R), fun p q ↦ by
        have hbd : ∀ z : E × E, |⟪Φ z.1, radialRetract r z.2 - z.1⟫| ≤ M * r + M * R := fun z ↦ by
          rw [inner_sub_right]
          exact (abs_sub _ _).trans ((add_le_add (abs_real_inner_le_norm _ _) (hMR z.1)).trans
            (add_le_add (mul_le_mul (hM z.1) (norm_radialRetract_le hr z.2) (norm_nonneg _) hM_nn)
              le_rfl))
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith [hbd p, hbd q])⟩ }
  have happrox : ∀ (n : ℕ) (π : ProbabilityMeasure (E × E)), π ∈ C →
      |J π - ∫ p, G_bcf n p ∂π.toMeasure| ≤
        M * ∫ y : E, max (‖y‖ - ((n : ℝ) + 1)) 0 ∂ν := fun n π hπC ↦ by
    let r : ℝ := (n : ℝ) + 1
    have hr : 0 < r := by positivity
    have : IsProbabilityMeasure π.toMeasure := π.prop
    have : IsProbabilityMeasure ν := hπC.isProbabilityMeasure_right
    have hf1 : Integrable (fun p : E × E ↦ ⟪Φ p.1, p.2 - p.1⟫) π.toMeasure :=
      integrable_inner_sub_of_hasCompactSupport hπC hν hΦ_cont hΦ_cs
    have hf2 : Integrable (G_bcf n) π.toMeasure := (G_bcf n).integrable π.toMeasure
    have htail_cont : Continuous (fun y : E ↦ max (‖y‖ - r) 0) := by fun_prop
    have htail_ν : Integrable (fun y : E ↦ max (‖y‖ - r) 0) ν :=
      hν.norm.mono' htail_cont.aestronglyMeasurable (ae_of_all ν fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by dsimp only [id_eq]; linarith) (norm_nonneg y))
    have htail_π : Integrable (fun p : E × E ↦ M * max (‖p.2‖ - r) 0) π.toMeasure :=
      (hπC.integrable_comp_snd htail_ν).const_mul M
    change |∫ p, ⟪Φ p.1, p.2 - p.1⟫ ∂π.toMeasure - ∫ p, G_bcf n p ∂π.toMeasure| ≤ _
    rw [← integral_sub hf1 hf2]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hf1.sub hf2).abs htail_π fun p ↦ ?_
      ).trans_eq ?_)
    · have hdiff : ⟪Φ p.1, p.2 - p.1⟫ - G_bcf n p = ⟪Φ p.1, p.2 - radialRetract r p.2⟫ := by
        change ⟪Φ p.1, p.2 - p.1⟫ - ⟪Φ p.1, radialRetract r p.2 - p.1⟫ = _
        rw [← inner_sub_right, sub_sub_sub_cancel_right]
      dsimp only [Pi.sub_apply]
      rw [hdiff]
      exact (abs_real_inner_le_norm _ _).trans ((by rw [norm_sub_radialRetract_eq hr] :
        ‖Φ p.1‖ * ‖p.2 - radialRetract r p.2‖ = ‖Φ p.1‖ * max (‖p.2‖ - r) 0).trans_le
        (mul_le_mul_of_nonneg_right (hM p.1) (le_max_right _ _)))
    · rw [integral_const_mul, hπC.integral_comp_snd htail_cont.aestronglyMeasurable]
  intro π₀ hπ₀C
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ M * ∫ y : E, max (‖y‖ - ((n : ℝ) + 1)) 0 ∂ν) atTop (𝓝 0) := by
    simpa using (tendsto_integral_norm_tail hν).const_mul M
  obtain ⟨n, hn_ge⟩ := Metric.tendsto_atTop.mp hlim0 (ε / 3) (by positivity)
  have hn := hn_ge n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_nn
    (integral_nonneg fun _ : E ↦ le_max_right _ (0 : ℝ)))] at hn
  have hJn_tend : Tendsto (fun π : ProbabilityMeasure (E × E) ↦ ∫ p, G_bcf n p ∂π.toMeasure)
      (𝓝[C] π₀) (𝓝 (∫ p, G_bcf n p ∂π₀.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral (G_bcf n)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hJn_tend (ε / 3) (by positivity), self_mem_nhdsWithin]
    with π hπ_near hπC
  rw [Real.dist_eq] at hπ_near ⊢
  have htri : |J π - J π₀| ≤ |J π - ∫ p, G_bcf n p ∂π.toMeasure| +
      |(∫ p, G_bcf n p ∂π.toMeasure) - ∫ p, G_bcf n p ∂π₀.toMeasure| +
      |(∫ p, G_bcf n p ∂π₀.toMeasure) - J π₀| := by
    calc |J π - J π₀| = |(J π - ∫ p, G_bcf n p ∂π.toMeasure) +
            ((∫ p, G_bcf n p ∂π.toMeasure) - ∫ p, G_bcf n p ∂π₀.toMeasure) +
            ((∫ p, G_bcf n p ∂π₀.toMeasure) - J π₀)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (∫ p, G_bcf n p ∂π₀.toMeasure) (J π₀)] at htri
  linarith [happrox n π hπC, happrox n π₀ hπ₀C]

private lemma not_forall_coupling_integral_ge_pos {μ ν : Measure E} (hcx : ConvexOrder μ ν)
    {Ψ : E → E} (hΨ_cont : Continuous Ψ) (hΨ_cs : HasCompactSupport Ψ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ π : Measure (E × E), TauCeti.IsCoupling π μ ν →
        δ ≤ ∫ p, ⟪Ψ p.1, p.2 - p.1⟫ ∂π := by
  intro hall
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hν_int : Integrable (id : E → E) ν := hcx.hasFiniteFirstMoment_right.integrable_id
  obtain ⟨M, _, R, _, hM, _, hMR⟩ := exists_bound_of_hasCompactSupport hΨ_cont hΨ_cs
  let c_real : E × E → ℝ := fun z ↦ ⟪Ψ z.1, z.2 - z.1⟫
  let c : E × E → EReal := fun z ↦ (c_real z : EReal)
  have hc_lsc : LowerSemicontinuous c := (continuous_coe_real_ereal.comp
    ((hΨ_cont.comp continuous_fst).inner (continuous_snd.sub continuous_fst))).lowerSemicontinuous
  let lb : TauCeti.IntegrableSplitLowerBound c μ ν :=
    { fst := fun _ ↦ -(M * R)
      snd := fun y ↦ -(M * ‖y‖)
      integrable_fst := integrable_const _
      integrable_snd := (hν_int.norm.const_mul M).neg
      le_cost := fun x y ↦ EReal.coe_le_coe_iff.mpr (by
        change -(M * R) + -(M * ‖y‖) ≤ ⟪Ψ x, y - x⟫
        rw [inner_sub_right]
        have hxy : |⟪Ψ x, y⟫| ≤ M * ‖y‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg y))
        linarith [neg_abs_le ⟪Ψ x, y⟫, le_abs_self ⟪Ψ x, x⟫, hMR x]) }
  have hduality := TauCeti.isLUB_kantorovichDualValue_of_lowerSemicontinuous_bddBelow lb hc_lsc
    continuous_const.upperSemicontinuous ((continuous_norm.const_mul M).neg.upperSemicontinuous)
  have hcost_le_zero : TauCeti.transportCostBddBelow c μ ν lb ≤ (0 : EReal) :=
    hduality.2 fun _ ⟨φ, ψ, hφ, hψ, hfeas, hr⟩ ↦ hr ▸ EReal.coe_le_coe_iff.mpr
      (dualValue_le_zero_of_convexOrder hcx hΨ_cont hΨ_cs hφ hψ hfeas)
  have hδ_le_cost : (δ : EReal) ≤ TauCeti.transportCostBddBelow c μ ν lb := by
    refine TauCeti.le_transportCostBddBelow lb fun π hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hc_int : Integrable c_real π :=
      integrable_inner_sub_of_hasCompactSupport hπ hν_int hΨ_cont hΨ_cs
    have hsplit_int : Integrable (fun z : E × E ↦ lb.fst z.1 + lb.snd z.2) π :=
      hπ.integrable_add_split lb.integrable_fst lb.integrable_snd
    have hdiff_nn : ∀ z : E × E, 0 ≤ c_real z - (lb.fst z.1 + lb.snd z.2) := fun z ↦
      sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (lb.le_cost z.1 z.2))
    have hres_eq : ∀ z : E × E, lb.residual z =
        ENNReal.ofReal (c_real z - (lb.fst z.1 + lb.snd z.2)) := fun z ↦ by
      rw [TauCeti.IntegrableSplitLowerBound.residual_def]
      change ((c_real z : EReal) - ((lb.fst z.1 + lb.snd z.2 : ℝ) : EReal)).toENNReal = _
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    have hlint : (∫⁻ z, lb.residual z ∂π) =
        ENNReal.ofReal (∫ z, (c_real z - (lb.fst z.1 + lb.snd z.2)) ∂π) := by
      simp_rw [hres_eq]
      exact (ofReal_integral_eq_lintegral_ofReal (hc_int.sub hsplit_int)
        (ae_of_all π hdiff_nn)).symm
    rw [TauCeti.planCostBddBelow_def, hlint, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg hdiff_nn), ← EReal.coe_add, ← EReal.coe_add]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hmarg : ∫ z, (lb.fst z.1 + lb.snd z.2) ∂π = ∫ x, lb.fst x ∂μ + ∫ y, lb.snd y ∂ν := by
      rw [integral_add (hπ.integrable_comp_fst lb.integrable_fst)
        (hπ.integrable_comp_snd lb.integrable_snd),
        hπ.integral_comp_fst lb.integrable_fst.aestronglyMeasurable,
        hπ.integral_comp_snd lb.integrable_snd.aestronglyMeasurable]
    rw [integral_sub hc_int hsplit_int, hmarg]
    linarith [hall π hπ]
  linarith [EReal.coe_le_coe_iff.mp (hδ_le_cost.trans hcost_le_zero)]

private lemma exists_coupling_forall_fin_integral_eq_zero {μ ν : Measure E} (hcx : ConvexOrder μ ν)
    {N : ℕ} (Φ : Fin N → CompactSupportVecField E) :
    ∃ π : ProbabilityMeasure (E × E), TauCeti.IsCoupling π.toMeasure μ ν ∧
      ∀ i : Fin N, ∫ p, ⟪(Φ i).val p.1, p.2 - p.1⟫ ∂π.toMeasure = 0 := by
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hν_int : Integrable (id : E → E) ν := hcx.hasFiniteFirstMoment_right.integrable_id
  set C : Set (ProbabilityMeasure (E × E)) :=
    {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν}
  have hC_compact : IsCompact C :=
    TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩
  let ev : ProbabilityMeasure (E × E) → (Fin N → ℝ) :=
    fun π i ↦ ∫ p, ⟪(Φ i).val p.1, p.2 - p.1⟫ ∂π.toMeasure
  have hev_cont : ContinuousOn ev C :=
    continuousOn_pi.mpr fun i ↦ continuousOn_integral_inner_sub hν_int (Φ i).property.1
        (Φ i).property.2
  have hS_compact : IsCompact (ev '' C) := hC_compact.image_of_continuousOn hev_cont
  have hS_conv : Convex ℝ (ev '' C) := by
    rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hcoupl_mix : TauCeti.IsCoupling (a' • π₁.toMeasure + b' • π₂.toMeasure) μ ν :=
      hπ₁.smul_add_smul hπ₂ (NNReal.eq hab)
    refine ⟨⟨a' • π₁.toMeasure + b' • π₂.toMeasure, hcoupl_mix.isProbabilityMeasure⟩,
      hcoupl_mix, funext fun i ↦ ?_⟩
    have hi₁ : Integrable (fun p : E × E ↦ ⟪(Φ i).val p.1, p.2 - p.1⟫) (a' • π₁.toMeasure) :=
      Measure.coe_nnreal_smul a' π₁.toMeasure ▸ (integrable_inner_sub_of_hasCompactSupport hπ₁
        hν_int (Φ i).property.1 (Φ i).property.2).smul_measure ENNReal.coe_ne_top
    have hi₂ : Integrable (fun p : E × E ↦ ⟪(Φ i).val p.1, p.2 - p.1⟫) (b' • π₂.toMeasure) :=
      Measure.coe_nnreal_smul b' π₂.toMeasure ▸ (integrable_inner_sub_of_hasCompactSupport hπ₂
        hν_int (Φ i).property.1 (Φ i).property.2).smul_measure ENNReal.coe_ne_top
    change ∫ p, ⟪(Φ i).val p.1, p.2 - p.1⟫ ∂(a' • π₁.toMeasure + b' • π₂.toMeasure) =
      a * ev π₁ i + b * ev π₂ i
    rw [integral_add_measure hi₁ hi₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
    rfl
  have hzero_mem : (0 : Fin N → ℝ) ∈ ev '' C := by
    by_contra hnot
    obtain ⟨L₀, u₀, hL_lt, hu₀_lt⟩ :=
      geometric_hahn_banach_closed_point hS_conv hS_compact.isClosed hnot
    rw [map_zero] at hu₀_lt
    let L : (Fin N → ℝ) →L[ℝ] ℝ := -L₀
    let α : Fin N → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq : ∀ w : Fin N → ℝ, L w = ∑ i : Fin N, α i * w i := fun w ↦ by
      have hw : w = ∑ i : Fin N, w i • Pi.single i (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let Ψ : E → E := fun x ↦ ∑ i : Fin N, α i • (Φ i).val x
    have hΨ_cont : Continuous Ψ := by
      have : ∀ i : Fin N, Continuous (fun x : E ↦ α i • (Φ i).val x) :=
        fun i ↦ continuous_const.smul (Φ i).property.1
      fun_prop
    have hΨ_cs : HasCompactSupport Ψ := by
      have hΨ_eq : Ψ = ∑ i ∈ (Finset.univ : Finset (Fin N)), fun x : E ↦ α i • (Φ i).val x := by
        ext x; simp [Ψ, Finset.sum_apply]
      rw [hΨ_eq]
      exact HasCompactSupport.finset_sum fun i _ ↦
        (Φ i).property.2.comp_left (g := (α i • ·)) (smul_zero (α i))
    refine not_forall_coupling_integral_ge_pos hcx hΨ_cont hΨ_cs (neg_pos.mpr hu₀_lt) fun π hπ ↦ ?_
    let πp : ProbabilityMeasure (E × E) := ⟨π, hπ.isProbabilityMeasure⟩
    have hstrict : -u₀ < L (ev πp) := by
      have hlt := hL_lt (ev πp) ⟨πp, hπ, rfl⟩
      change -L₀ (ev πp) > -u₀
      linarith
    have hint : ∀ i : Fin N, Integrable (fun p : E × E ↦ α i * ⟪(Φ i).val p.1, p.2 - p.1⟫) π :=
      fun i ↦ (integrable_inner_sub_of_hasCompactSupport hπ hν_int (Φ i).property.1
          (Φ i).property.2).const_mul _
    have hsum_int : L (ev πp) = ∫ p, ⟪Ψ p.1, p.2 - p.1⟫ ∂π := by
      rw [hL_eq]
      calc ∑ i : Fin N, α i * ev πp i
          = ∑ i : Fin N, ∫ p, α i * ⟪(Φ i).val p.1, p.2 - p.1⟫ ∂π :=
            Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
        _ = ∫ p, ∑ i : Fin N, α i * ⟪(Φ i).val p.1, p.2 - p.1⟫ ∂π :=
            (integrable_and_integral_finset_sum π Finset.univ fun i _ ↦ hint i).2.symm
        _ = ∫ p, ⟪Ψ p.1, p.2 - p.1⟫ ∂π := integral_congr_ae (ae_of_all π fun p ↦ by
            simp only [Ψ, sum_inner, real_inner_smul_left])
    linarith
  obtain ⟨π, hπC, hπ0⟩ := hzero_mem
  exact ⟨π, hπC, fun i ↦ congrFun hπ0 i⟩

private lemma integral_bcf_mul_inner_eq_zero_of_compactSupport {π : Measure (E × E)}
    (hfst : Integrable (Prod.fst : E × E → E) π) (hsnd : Integrable (Prod.snd : E × E → E) π)
    (hmart_cs : ∀ Φ : E → E, Continuous Φ → HasCompactSupport Φ →
      ∫ p, ⟪Φ p.1, p.2 - p.1⟫ ∂π = 0)
    (v : E) (h : E →ᵇ ℝ) :
    ∫ p, h p.1 * ⟪v, p.2 - p.1⟫ ∂π = 0 := by
  have hdom : Integrable (fun p : E × E ↦ ‖h‖ * ‖v‖ * ‖p.2 - p.1‖) π :=
    (hsnd.sub hfst).norm.const_mul (‖h‖ * ‖v‖)
  have hseq_eq : ∀ n : ℕ, ∫ p, radialCutoff n p.1 * h p.1 * ⟪v, p.2 - p.1⟫ ∂π = 0 := fun n ↦ by
    let Φn : E → E := fun x ↦ (radialCutoff n x * h x) • v
    simpa only [Φn, real_inner_smul_left] using hmart_cs Φn
      (((continuous_radialCutoff n).mul h.continuous).smul continuous_const)
      ((hasCompactSupport_radialCutoff_mul n h).comp_left (g := (· • v)) (zero_smul ℝ v))
  have htend : Tendsto (fun n : ℕ ↦ ∫ p, radialCutoff n p.1 * h p.1 * ⟪v, p.2 - p.1⟫ ∂π)
      atTop (𝓝 (∫ p, h p.1 * ⟪v, p.2 - p.1⟫ ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖h‖ * ‖v‖ * ‖p.2 - p.1‖)
      (fun n ↦ ((((continuous_radialCutoff n).comp continuous_fst).mul
        (h.continuous.comp continuous_fst)).mul
        (continuous_const.inner (continuous_snd.sub continuous_fst))).aestronglyMeasurable)
      hdom (fun n ↦ ae_of_all π fun p ↦ ?_) (ae_of_all π fun p ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (radialCutoff_nonneg n p.1)]
      calc radialCutoff n p.1 * |h p.1| * |⟪v, p.2 - p.1⟫|
          ≤ 1 * ‖h‖ * (‖v‖ * ‖p.2 - p.1‖) := mul_le_mul
            (mul_le_mul (radialCutoff_le_one n p.1) (h.norm_coe_le_norm p.1) (abs_nonneg _)
              zero_le_one)
            (abs_real_inner_le_norm v (p.2 - p.1)) (abs_nonneg _) (by positivity)
        _ = ‖h‖ * ‖v‖ * ‖p.2 - p.1‖ := by ring
    · simpa only [one_mul] using
        ((tendsto_radialCutoff p.1).mul_const (h p.1)).mul_const ⟪v, p.2 - p.1⟫
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ (hseq_eq n).symm))

private lemma setIntegral_sub_eq_zero_of_compactSupport {π : Measure (E × E)}
    (hfst : Integrable (Prod.fst : E × E → E) π) (hsnd : Integrable (Prod.snd : E × E → E) π)
    (hmart_cs : ∀ Φ : E → E, Continuous Φ → HasCompactSupport Φ →
      ∫ p, ⟪Φ p.1, p.2 - p.1⟫ ∂π = 0)
    {s : Set E} (hs : MeasurableSet s) :
    ∫ p in s ×ˢ Set.univ, (p.2 - p.1) ∂π = 0 := by
  set w : E := ∫ p in s ×ˢ Set.univ, (p.2 - p.1) ∂π
  suffices ⟪w, w⟫ = 0 from inner_self_eq_zero.mp this
  have hsub_on : IntegrableOn (fun p : E × E ↦ p.2 - p.1) (s ×ˢ Set.univ) π :=
    hsnd.integrableOn.sub hfst.integrableOn
  have hcomm : ⟪w, w⟫ = ∫ p in s ×ˢ Set.univ, ⟪w, p.2 - p.1⟫ ∂π := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ w).integral_comp_comm hsub_on).symm
  rw [hcomm]
  let g : E × E → ℝ := fun p ↦ ⟪w, p.2 - p.1⟫
  let posPart : E × E → ℝ := fun p ↦ max (g p) 0
  let negPart : E × E → ℝ := fun p ↦ max (-g p) 0
  have hg_cont : Continuous g := continuous_const.inner (continuous_snd.sub continuous_fst)
  have hg_int : Integrable g π := (innerSL ℝ w).integrable_comp (hsnd.sub hfst)
  have hpos_int : Integrable posPart π := hg_int.pos_part
  have hneg_int : Integrable negPart π := hg_int.neg.pos_part
  let ν₁ : Measure E := (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)).map Prod.fst
  let ν₂ : Measure E := (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)).map Prod.fst
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)) :=
    isFiniteMeasure_withDensity_ofReal hpos_int.hasFiniteIntegral
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)) :=
    isFiniteMeasure_withDensity_ofReal hneg_int.hasFiniteIntegral
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ Prod.fst
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ Prod.fst
  have h_wd_int : ∀ (q : E × E → ℝ) (hq_cont : Continuous q) (hq_nn : ∀ p, 0 ≤ q p)
      (h : E →ᵇ ℝ),
      ∫ x, h x ∂((π.withDensity fun p ↦ ENNReal.ofReal (q p)).map Prod.fst) =
        ∫ p, h p.1 * q p ∂π := fun q hq_cont hq_nn h ↦ by
    rw [integral_map measurable_fst.aemeasurable h.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hq_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hq_nn p), smul_eq_mul, mul_comm])
  have hsplit : g = fun p ↦ posPart p - negPart p := funext fun p ↦ by
    dsimp only [posPart, negPart]
    rcases le_total 0 (g p) with hgp | hgp
    · rw [max_eq_left hgp, max_eq_right (neg_nonpos.mpr hgp), sub_zero]
    · rw [max_eq_right hgp, max_eq_left (neg_nonneg.mpr hgp), zero_sub, neg_neg]
  have hν_eq : ν₁ = ν₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ by
    have hmul_pos : Integrable (fun p : E × E ↦ h p.1 * posPart p) π :=
      (hpos_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    have hmul_neg : Integrable (fun p : E × E ↦ h p.1 * negPart p) π :=
      (hneg_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [h_wd_int posPart (hg_cont.max continuous_const) (fun _ ↦ le_max_right _ _) h,
      h_wd_int negPart (hg_cont.neg.max continuous_const) (fun _ ↦ le_max_right _ _) h,
      ← sub_eq_zero, ← integral_sub hmul_pos hmul_neg,
      ← integral_bcf_mul_inner_eq_zero_of_compactSupport hfst hsnd hmart_cs w h]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      simpa only [mul_sub] using congrArg (h p.1 * ·) (congrFun hsplit p).symm)
  have hset_eq : ν₁ s = ν₂ s := congrArg (fun m : Measure E ↦ m s) hν_eq
  have hlint_eq : ∀ (q : E × E → ℝ) (hq_nn : ∀ p, 0 ≤ q p) (hq_int : Integrable q π),
      ((π.withDensity fun p ↦ ENNReal.ofReal (q p)).map Prod.fst) s =
        ENNReal.ofReal (∫ p in s ×ˢ Set.univ, q p ∂π) := fun q hq_nn hq_int ↦ by
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn (ae_of_all _ fun _ ↦ hq_nn _),
      ← Set.prod_univ]
  rw [hlint_eq posPart (fun _ ↦ le_max_right _ _) hpos_int,
    hlint_eq negPart (fun _ ↦ le_max_right _ _) hneg_int] at hset_eq
  have heq_real := congrArg ENNReal.toReal hset_eq
  have hs_prod : MeasurableSet (s ×ˢ (Set.univ : Set E)) := hs.prod MeasurableSet.univ
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _)] at heq_real
  change ∫ p in s ×ˢ Set.univ, g p ∂π = 0
  rw [hsplit, integral_sub hpos_int.integrableOn hneg_int.integrableOn, heq_real, sub_self]

/-- **Multidimensional Strassen's martingale coupling theorem (existence)**: if two Borel
measures `μ` and `ν` on a finite-dimensional real inner product space `E` satisfy
`ConvexOrder μ ν`, then there exists a transport-plan one-step martingale coupling `π` on
`E × E` between `μ` and `ν`. -/
theorem exists_isMartingaleCouplingMeasure_of_convexOrder {μ ν : Measure E}
    (hcx : ConvexOrder μ ν) :
    ∃ π : Measure (E × E), IsMartingaleCouplingMeasure π μ ν := by
  classical
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ_int : Integrable (id : E → E) μ := hcx.hasFiniteFirstMoment_left.integrable_id
  have hν_int : Integrable (id : E → E) ν := hcx.hasFiniteFirstMoment_right.integrable_id
  set C : Set (ProbabilityMeasure (E × E)) :=
    {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν}
  have hC_compact : IsCompact C :=
    TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_compact
  let Z : CompactSupportVecField E → Set C :=
    fun Φ ↦ {π : C | ∫ p, ⟪Φ.val p.1, p.2 - p.1⟫ ∂π.val.toMeasure = 0}
  have hZ_closed : ∀ Φ : CompactSupportVecField E, IsClosed (Z Φ) := fun Φ ↦
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_integral_inner_sub hν_int Φ.property.1 Φ.property.2)) continuous_const
  let F : Finset (CompactSupportVecField E) → Set C := fun t ↦ ⋂ Φ ∈ t, Z Φ
  have hF_dir : Directed (· ⊇ ·) F := fun t₁ t₂ ↦
    ⟨t₁ ∪ t₂, Set.biInter_subset_biInter_left Finset.subset_union_left,
      Set.biInter_subset_biInter_left Finset.subset_union_right⟩
  have hF_ne : ∀ t : Finset (CompactSupportVecField E), (F t).Nonempty := fun t ↦ by
    let e : Fin t.card ≃ t := t.equivFin.symm
    obtain ⟨π, hπC, hπ0⟩ := exists_coupling_forall_fin_integral_eq_zero hcx (fun i ↦ (e i).val)
    refine ⟨⟨π, hπC⟩, Set.mem_iInter₂.mpr fun Φ hΦ ↦ ?_⟩
    simpa only [Z, Set.mem_ofPred_eq, e, Equiv.apply_symm_apply] using hπ0 (e.symm ⟨Φ, hΦ⟩)
  have hF_closed : ∀ t : Finset (CompactSupportVecField E), IsClosed (F t) :=
    fun t ↦ isClosed_biInter fun Φ _ ↦ hZ_closed Φ
  obtain ⟨⟨π₀, hcoupl⟩, hπ₀_mem⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF_dir hF_ne
      (fun t ↦ (hF_closed t).isCompact) hF_closed
  have hmart_cs : ∀ Φ : E → E, Continuous Φ → HasCompactSupport Φ →
      ∫ p, ⟪Φ p.1, p.2 - p.1⟫ ∂π₀.toMeasure = 0 := fun Φ hΦ_cont hΦ_cs ↦ by
    let Φ_cs : CompactSupportVecField E := ⟨Φ, hΦ_cont, hΦ_cs⟩
    exact Set.mem_iInter₂.mp (Set.mem_iInter.mp hπ₀_mem {Φ_cs}) Φ_cs (Finset.mem_singleton_self _)
  have hfst_int : Integrable (Prod.fst : E × E → E) π₀.toMeasure :=
    hcoupl.integrable_comp_fst hμ_int
  have hsnd_int : Integrable (Prod.snd : E × E → E) π₀.toMeasure :=
    hcoupl.integrable_comp_snd hν_int
  refine ⟨π₀.toMeasure, isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
    ⟨hcoupl, inferInstance, hμ_int, hν_int, fun s hs ↦ ?_⟩⟩
  have hsub0 := setIntegral_sub_eq_zero_of_compactSupport hfst_int hsnd_int hmart_cs hs
  rw [integral_sub hsnd_int.integrableOn hfst_int.integrableOn] at hsub0
  rw [sub_eq_zero.mp hsub0, Set.prod_univ]
  have hμ_aesm : AEStronglyMeasurable (fun x : E ↦ x) (π₀.toMeasure.map Prod.fst) := by
    rw [hcoupl.measurePreserving_fst.map_eq]; exact hμ_int.aestronglyMeasurable
  rw [← setIntegral_map hs hμ_aesm measurable_fst.aemeasurable,
    hcoupl.measurePreserving_fst.map_eq]

/-- **Multidimensional Strassen's martingale coupling theorem**: for a Borel probability measure `μ`
and any Borel measure `ν` on a finite-dimensional real inner product space `E`, there exists a
transport-plan one-step martingale coupling `π` between `μ` and `ν` if and only if
`ConvexOrder μ ν`. -/
theorem exists_isMartingaleCouplingMeasure_iff_convexOrder {μ ν : Measure E}
    [IsProbabilityMeasure μ] :
    (∃ π : Measure (E × E), IsMartingaleCouplingMeasure π μ ν) ↔ ConvexOrder μ ν :=
  ⟨fun ⟨_, hπ⟩ ↦ hπ.convexOrder, exists_isMartingaleCouplingMeasure_of_convexOrder⟩

end MultidimStrassen

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the Dirac mass at the origin and
the symmetric two-point measure at `±(e₀ + e₁)` are distinct probability measures standing in
`ProbabilityTheory.ConvexOrder` and admitting a transport-plan one-step martingale coupling. -/
theorem exists_ne_isMartingaleCouplingMeasure_euclideanSpace_two :
    ∃ (π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (μ ν : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        ConvexOrder μ ν ∧ IsMartingaleCouplingMeasure π μ ν := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hinner : ⟪e₀, v⟫ = 0 := by rw [h0, inner_zero_right]
    rw [inner_add_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left] at hinner
    simp [e₀, e₁] at hinner
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac v + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hν_int : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ν :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hν_mean : measureMean ν = 0 := by
    rw [measureMean_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ← smul_add, add_neg_cancel, smul_zero]
  have hcx : ConvexOrder μ ν := by
    have hcx' := convexOrder_dirac_measureMean (hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_int⟩)
    rwa [hν_mean] at hcx'
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hcx
  have hne : μ ≠ ν := fun heq ↦ by
    have hval := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m {0}) heq
    have hnv0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ -v := fun h ↦ hv_ne (neg_eq_zero.mp h.symm)
    simp [μ, ν, Measure.dirac_apply' _ (measurableSet_singleton _), hv_ne.symm, hnv0] at hval
  exact ⟨π, μ, ν, inferInstance, hν_prob, hne, hcx, hπ⟩

/-- Sharpness / negative witness: if two Borel measures `μ` and `ν` on a real Banach space have
distinct means `measureMean μ ≠ measureMean ν`, then no transport-plan one-step martingale coupling
exists between `μ` and `ν`. -/
theorem not_exists_isMartingaleCouplingMeasure_of_measureMean_ne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    (hmean : measureMean μ ≠ measureMean ν) :
    ¬ ∃ π : Measure (E × E), IsMartingaleCouplingMeasure π μ ν := by
  rintro ⟨π, hπ⟩
  apply hmean
  rw [measureMean_def, measureMean_def]
  exact hπ.integral_id_eq

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)`: `Measure.dirac 0` and
`Measure.dirac (EuclideanSpace.single 0 1)` admit no transport-plan one-step martingale coupling. -/
theorem exists_not_isMartingaleCouplingMeasure_euclideanSpace_two :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ¬ ∃ π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          IsMartingaleCouplingMeasure π μ ν := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨Measure.dirac 0, Measure.dirac e₀, inferInstance, inferInstance,
    not_exists_isMartingaleCouplingMeasure_of_measureMean_ne ?_⟩
  rw [measureMean_dirac, measureMean_dirac]
  intro h0
  have hinner : ⟪e₀, (0 : EuclideanSpace ℝ (Fin 2))⟫ = ⟪e₀, e₀⟫ := congrArg (⟪e₀, ·⟫) h0
  rw [inner_zero_right, EuclideanSpace.inner_single_left] at hinner
  simp [e₀] at hinner

end Witnesses

end ProbabilityTheory
