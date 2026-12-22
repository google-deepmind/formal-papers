module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth Positive Measures on Manifolds and Gaussian Comparison Calculus

Coordinate-chart theory of smooth strictly positive Borel measures on smooth manifolds modeled on
`EuclideanSpace ℝ (Fin n)`, including chart-density uniqueness, rescaling, open positivity, local
finiteness, probability normalization on compact nonempty manifolds, specialization to the
Riemannian volume measure, and the one-dimensional Gaussian cumulative distribution, quantile, and
isoperimetric profile calculus underlying Lévy–Gromov and Finsler concentration estimates, proved
under standard Lean axioms.

## Main declarations

- **Smooth positive measures & chart densities**: `FinslerGeometry.IsSmoothPositiveMeasure`,
  `FinslerGeometry.chartMeasureDensity`,
  `FinslerGeometry.IsSmoothPositiveMeasure.contDiffOn_chartMeasureDensity`,
  `FinslerGeometry.IsSmoothPositiveMeasure.chartMeasureDensity_pos`,
  `FinslerGeometry.eqOn_of_represents_measure`,
  `FinslerGeometry.chartMeasureDensity_eq_of_represents`,
  `FinslerGeometry.IsSmoothPositiveMeasure.smul_ofReal`,
  `FinslerGeometry.IsSmoothPositiveMeasure.chartMeasureDensity_smul_ofReal`.
- **Topological measure properties & compact normalization**:
  `FinslerGeometry.IsSmoothPositiveMeasure.isOpenPosMeasure`,
  `FinslerGeometry.IsSmoothPositiveMeasure.isLocallyFiniteMeasure`,
  `FinslerGeometry.IsSmoothPositiveMeasure.measureReal_univ_pos`,
  `FinslerGeometry.IsSmoothPositiveMeasure.isProbabilityMeasure_inv_univ_smul`,
  `FinslerGeometry.IsSmoothPositiveMeasure.inv_univ_smul`.
- **Riemannian volume specialization**: `FinslerGeometry.finBasisVolumeFactor`,
  `FinslerGeometry.isSmoothPositiveMeasure_riemannianVolume`,
  `FinslerGeometry.chartMeasureDensity_riemannianVolume`,
  `FinslerGeometry.chartMeasureDensity_riemannianVolume_eq_sqrt_det`,
  `FinslerGeometry.normalizedRiemannianVolume`,
  `FinslerGeometry.isProbabilityMeasure_normalizedRiemannianVolume`,
  `FinslerGeometry.isSmoothPositiveMeasure_normalizedRiemannianVolume`.
- **Gaussian CDF, quantile & isoperimetric profile**: `FinslerGeometry.gaussianCDF`,
  `FinslerGeometry.hasDerivAt_gaussianCDF`, `FinslerGeometry.strictMono_gaussianCDF`,
  `FinslerGeometry.range_gaussianCDF`, `FinslerGeometry.gaussianTail_integral_le_half_mul_exp`,
  `FinslerGeometry.one_sub_gaussianCDF_le_half_mul_exp`, `FinslerGeometry.gaussianQuantile`,
  `FinslerGeometry.gaussianIsoperimetricProfile`, `FinslerGeometry.scaledGaussianCDF`.

## Source correspondence

- Z. Shen, *Lectures on Finsler Geometry*, World Scientific, 2001, §2.2, §7.3.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2001, §1.3, §2.1.
- S. Ohta, *Comparison Finsler Geometry*, Springer Monographs in Mathematics, 2021, §7.1, §15.2.

## References

* Xinyue Cheng, Yalu Feng, *Concentration and relevant properties of Finsler metric measure
  manifolds*, arXiv:2512.00703 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle FiberBundle Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

namespace FinslerGeometry

/-! ### 1. Smooth Positive Measures and Chart Volume Densities on Smooth Manifolds -/

section SmoothPositiveMeasure

/-- A measure `𝔪` on a manifold `M` modeled on `EuclideanSpace ℝ (Fin n)` is a **smooth positive
measure** if around every chart center `α : M` there exists a `C^∞` strictly positive coordinate
density `σ : ℝⁿ → ℝ` on `(extChartAt (𝓡 n) α).target` representing `𝔪` with respect to Lebesgue
measure on measurable subsets of `(chartAt ℝⁿ α).source`. -/
def IsSmoothPositiveMeasure (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (𝔪 : MeasureTheory.Measure M) : Prop :=
  ∀ α : M, ∃ σ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ ∞ σ (extChartAt (𝓡 n) α).target ∧
    (∀ u ∈ (extChartAt (𝓡 n) α).target, 0 < σ u) ∧
    ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
      𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ u) ∂MeasureTheory.volume

/-- Definitional formula for `FinslerGeometry.IsSmoothPositiveMeasure`. -/
theorem isSmoothPositiveMeasure_def (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (𝔪 : MeasureTheory.Measure M) :
    IsSmoothPositiveMeasure n 𝔪 =
      ∀ α : M, ∃ σ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ∞ σ (extChartAt (𝓡 n) α).target ∧
        (∀ u ∈ (extChartAt (𝓡 n) α).target, 0 < σ u) ∧
        ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
          𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s,
            ENNReal.ofReal (σ u) ∂MeasureTheory.volume := by rfl

@[simp, grind =]
theorem isSmoothPositiveMeasure_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    {𝔪 : MeasureTheory.Measure M} :
    IsSmoothPositiveMeasure n 𝔪 ↔
      ∀ α : M, ∃ σ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ∞ σ (extChartAt (𝓡 n) α).target ∧
        (∀ u ∈ (extChartAt (𝓡 n) α).target, 0 < σ u) ∧
        ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
          𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s,
            ENNReal.ofReal (σ u) ∂MeasureTheory.volume := by rfl

/-- Coordinate Lebesgue density `σ_α : ℝⁿ → ℝ` of `𝔪` in the preferred chart centered at `α : M`,
returning `0` if no smooth positive chart density exists at `α`. -/
noncomputable def chartMeasureDensity (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (𝔪 : MeasureTheory.Measure M) (α : M) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact if h : ∃ σ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ σ (extChartAt (𝓡 n) α).target ∧
      (∀ u ∈ (extChartAt (𝓡 n) α).target, 0 < σ u) ∧
      ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
        𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ u) ∂MeasureTheory.volume
    then h.choose else 0

/-- Definitional formula for `FinslerGeometry.chartMeasureDensity`. -/
theorem chartMeasureDensity_def (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (𝔪 : MeasureTheory.Measure M) (α : M) :
    chartMeasureDensity n 𝔪 α = by
      classical
      exact if h : ∃ σ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ ∞ σ (extChartAt (𝓡 n) α).target ∧
          (∀ u ∈ (extChartAt (𝓡 n) α).target, 0 < σ u) ∧
          ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
            𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ u) ∂MeasureTheory.volume
        then h.choose else 0 := by rfl

section ChartDensityProps
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

private lemma extChartAt_self_eq (α : M) :
    extChartAt (𝓡 n) α = (chartAt (EuclideanSpace ℝ (Fin n)) α).toPartialEquiv := by
  ext x <;> simp [extChartAt, OpenPartialHomeomorph.extend]

private lemma isOpen_extChartAt_self_target (α : M) : IsOpen (extChartAt (𝓡 n) α).target := by
  rw [extChartAt_self_eq]; exact (chartAt (EuclideanSpace ℝ (Fin n)) α).open_target

private lemma isOpen_symm_image_of_subset_target (α : M) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_open : IsOpen B) (hB_sub : B ⊆ (extChartAt (𝓡 n) α).target) :
    IsOpen ((chartAt (EuclideanSpace ℝ (Fin n)) α).symm '' B) ∧
      (chartAt (EuclideanSpace ℝ (Fin n)) α).symm '' B ⊆
        (chartAt (EuclideanSpace ℝ (Fin n)) α).source ∧
      (extChartAt (𝓡 n) α) '' ((chartAt (EuclideanSpace ℝ (Fin n)) α).symm '' B) = B := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) α
  have hB' : B ⊆ e.target := by simpa only [extChartAt_self_eq] using hB_sub
  have himg_eq : e.symm '' B = e.source ∩ e ⁻¹' B := e.symm_image_eq_source_inter_preimage hB'
  refine ⟨himg_eq ▸ e.continuousOn.isOpen_inter_preimage e.open_source hB_open, ?_, ?_⟩
  · rintro x ⟨u, hu, rfl⟩; exact e.map_target (hB' hu)
  · rw [extChartAt_self_eq]
    refine Subset.antisymm ?_ fun u hu ↦ ⟨e.symm u, ⟨u, hu, rfl⟩, e.right_inv (hB' hu)⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    change e (e.symm u) ∈ B
    rwa [e.right_inv (hB' hu)]

variable [MeasurableSpace M] {𝔪 : MeasureTheory.Measure M}

/-- `chartMeasureDensity n 𝔪 α` is smooth on `(extChartAt (𝓡 n) α).target`. -/
theorem IsSmoothPositiveMeasure.contDiffOn_chartMeasureDensity
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) (α : M) :
    ContDiffOn ℝ ∞ (chartMeasureDensity n 𝔪 α) (extChartAt (𝓡 n) α).target := by
  classical
  rw [chartMeasureDensity_def]
  split_ifs with hex
  · exact hex.choose_spec.1
  · exact False.elim (hex (h𝔪 α))

/-- `chartMeasureDensity n 𝔪 α` is strictly positive on `(extChartAt (𝓡 n) α).target`. -/
theorem IsSmoothPositiveMeasure.chartMeasureDensity_pos
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) (α : M) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    0 < chartMeasureDensity n 𝔪 α u := by
  classical
  rw [chartMeasureDensity_def]
  split_ifs with hex
  · exact hex.choose_spec.2.1 u hu
  · exact False.elim (hex (h𝔪 α))

/-- `chartMeasureDensity n 𝔪 α` represents `𝔪` on measurable subsets of `(chartAt ℝⁿ α).source`.
-/
theorem IsSmoothPositiveMeasure.measure_apply_eq_setLIntegral_chartMeasureDensity
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) (α : M) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source) :
    𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s,
      ENNReal.ofReal (chartMeasureDensity n 𝔪 α u) ∂MeasureTheory.volume := by
  classical
  rw [chartMeasureDensity_def]
  split_ifs with hex
  · exact hex.choose_spec.2.2 hs hsub
  · exact False.elim (hex (h𝔪 α))

private lemma le_of_represents_measure [OpensMeasurableSpace M] {α : M}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1_cont : ContinuousOn σ₁ (extChartAt (𝓡 n) α).target)
    (h2_cont : ContinuousOn σ₂ (extChartAt (𝓡 n) α).target)
    (h2_nn : ∀ u ∈ (extChartAt (𝓡 n) α).target, 0 ≤ σ₂ u)
    (h1_rep : ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
      𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ₁ u) ∂MeasureTheory.volume)
    (h2_rep : ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
      𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ₂ u) ∂MeasureTheory.volume)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ (extChartAt (𝓡 n) α).target) :
    σ₁ u₀ ≤ σ₂ u₀ := by
  by_contra hlt
  push Not at hlt
  let T := (extChartAt (𝓡 n) α).target
  have hT_nhds : T ∈ 𝓝 u₀ := (isOpen_extChartAt_self_target α).mem_nhds hu₀
  set a := (2 * σ₂ u₀ + σ₁ u₀) / 3 with ha_def
  set b := (σ₂ u₀ + 2 * σ₁ u₀) / 3 with hb_def
  have h02 : 0 ≤ σ₂ u₀ := h2_nn u₀ hu₀
  have hab : a < b := by linarith [ha_def, hb_def]
  have hb_pos : 0 < b := by linarith [hb_def]
  have h1_at : ContinuousAt σ₁ u₀ := h1_cont.continuousAt hT_nhds
  have h2_at : ContinuousAt σ₂ u₀ := h2_cont.continuousAt hT_nhds
  have hev : ∀ᶠ u in 𝓝 u₀, u ∈ T ∧ b ≤ σ₁ u ∧ σ₂ u ≤ a := by
    filter_upwards [hT_nhds,
      h1_at.eventually (isOpen_Ioi.mem_nhds (show b < σ₁ u₀ by linarith [hb_def])),
      h2_at.eventually (isOpen_Iio.mem_nhds (show σ₂ u₀ < a by linarith [ha_def]))]
      with u huT h1u h2u
    exact ⟨huT, le_of_lt h1u, le_of_lt h2u⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let B := Metric.ball u₀ r
  obtain ⟨hs_open, hs_sub, hs_img⟩ :=
    isOpen_symm_image_of_subset_target α Metric.isOpen_ball fun u hu ↦ (hr u hu).1
  let s := (chartAt (EuclideanSpace ℝ (Fin n)) α).symm '' B
  have hms1 := h1_rep hs_open.measurableSet hs_sub
  have hms2 := h2_rep hs_open.measurableSet hs_sub
  rw [hs_img] at hms1 hms2
  have hge : ENNReal.ofReal b * MeasureTheory.volume B ≤ 𝔪 s := by
    rw [hms1, ← setLIntegral_const B (ENNReal.ofReal b)]
    exact setLIntegral_mono' measurableSet_ball fun u hu ↦ ENNReal.ofReal_le_ofReal (hr u hu).2.1
  have hle : 𝔪 s ≤ ENNReal.ofReal a * MeasureTheory.volume B := by
    rw [hms2, ← setLIntegral_const B (ENNReal.ofReal a)]
    exact setLIntegral_mono' measurableSet_ball fun u hu ↦ ENNReal.ofReal_le_ofReal (hr u hu).2.2
  have hvol_pos : 0 < MeasureTheory.volume B :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr hr_pos)
  have hlt_ab : ENNReal.ofReal a < ENNReal.ofReal b :=
    (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hab
  have hstrict : ENNReal.ofReal a * MeasureTheory.volume B <
      ENNReal.ofReal b * MeasureTheory.volume B :=
    ENNReal.mul_lt_mul_left hvol_pos.ne' measure_ball_lt_top.ne hlt_ab
  exact (hge.trans hle).not_gt hstrict

/-- **Uniqueness of Continuous Nonnegative Chart Measure Densities.** Any two continuous
nonnegative coordinate densities on `(extChartAt (𝓡 n) α).target` representing the same measure
`𝔪` on measurable subsets of `(chartAt ℝⁿ α).source` coincide on `(extChartAt (𝓡 n) α).target`.
-/
theorem eqOn_of_represents_measure [OpensMeasurableSpace M] {α : M}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1_cont : ContinuousOn σ₁ (extChartAt (𝓡 n) α).target)
    (h2_cont : ContinuousOn σ₂ (extChartAt (𝓡 n) α).target)
    (h1_nn : ∀ u ∈ (extChartAt (𝓡 n) α).target, 0 ≤ σ₁ u)
    (h2_nn : ∀ u ∈ (extChartAt (𝓡 n) α).target, 0 ≤ σ₂ u)
    (h1_rep : ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
      𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ₁ u) ∂MeasureTheory.volume)
    (h2_rep : ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
      𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ₂ u) ∂MeasureTheory.volume) :
    EqOn σ₁ σ₂ (extChartAt (𝓡 n) α).target :=
  fun _ hu ↦ le_antisymm
    (le_of_represents_measure h1_cont h2_cont h2_nn h1_rep h2_rep hu)
    (le_of_represents_measure h2_cont h1_cont h1_nn h2_rep h1_rep hu)

/-- Characterization of `chartMeasureDensity n 𝔪 α` on the chart target from any continuous
nonnegative representing density `σ`. -/
theorem chartMeasureDensity_eq_of_represents [OpensMeasurableSpace M]
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {α : M} {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cont : ContinuousOn σ (extChartAt (𝓡 n) α).target)
    (hσ_nn : ∀ u ∈ (extChartAt (𝓡 n) α).target, 0 ≤ σ u)
    (hσ_rep : ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) α).source →
      𝔪 s = ∫⁻ u in (extChartAt (𝓡 n) α) '' s, ENNReal.ofReal (σ u) ∂MeasureTheory.volume)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    chartMeasureDensity n 𝔪 α u = σ u :=
  eqOn_of_represents_measure (h𝔪.contDiffOn_chartMeasureDensity α).continuousOn hσ_cont
    (fun _ hv ↦ (h𝔪.chartMeasureDensity_pos α hv).le) hσ_nn
    (fun _ hs hsub ↦ h𝔪.measure_apply_eq_setLIntegral_chartMeasureDensity α hs hsub) hσ_rep hu

/-- Scaling a smooth positive measure by `ENNReal.ofReal c` (`c > 0`) preserves
`IsSmoothPositiveMeasure`. -/
theorem IsSmoothPositiveMeasure.smul_ofReal (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {c : ℝ} (hc : 0 < c) : IsSmoothPositiveMeasure n (ENNReal.ofReal c • 𝔪) := by
  intro α
  refine ⟨fun u ↦ c * chartMeasureDensity n 𝔪 α u,
    contDiffOn_const.mul (h𝔪.contDiffOn_chartMeasureDensity α),
    fun u hu ↦ mul_pos hc (h𝔪.chartMeasureDensity_pos α hu), fun s hs hsub ↦ ?_⟩
  rw [smul_apply, smul_eq_mul,
    h𝔪.measure_apply_eq_setLIntegral_chartMeasureDensity α hs hsub,
    ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul hc.le).symm

/-- Chart density of a positively scaled smooth positive measure `ENNReal.ofReal c • 𝔪` (`c > 0`).
-/
theorem IsSmoothPositiveMeasure.chartMeasureDensity_smul_ofReal [OpensMeasurableSpace M]
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c) (α : M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    chartMeasureDensity n (ENNReal.ofReal c • 𝔪) α u = c * chartMeasureDensity n 𝔪 α u := by
  refine chartMeasureDensity_eq_of_represents (h𝔪.smul_ofReal hc)
    (contDiffOn_const.mul (h𝔪.contDiffOn_chartMeasureDensity α)).continuousOn
    (fun _ hv ↦ mul_nonneg hc.le (h𝔪.chartMeasureDensity_pos α hv).le)
    (fun s hs hsub ↦ ?_) hu
  rw [smul_apply, smul_eq_mul,
    h𝔪.measure_apply_eq_setLIntegral_chartMeasureDensity α hs hsub,
    ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul hc.le).symm

/-- Every smooth positive Borel measure assigns strictly positive mass to nonempty open sets. -/
theorem IsSmoothPositiveMeasure.isOpenPosMeasure [OpensMeasurableSpace M]
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) : Measure.IsOpenPosMeasure 𝔪 := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hxU⟩ := hne
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx_src : x ∈ e.source := mem_chart_source _ x
  have hu₀_T : e x ∈ (extChartAt (𝓡 n) x).target := by
    rw [extChartAt_self_eq]; exact e.map_source hx_src
  let V := e.target ∩ e.symm ⁻¹' U
  have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hu₀_V : e x ∈ V := ⟨e.map_source hx_src, by simpa only [mem_preimage, e.left_inv hx_src]⟩
  let σ := chartMeasureDensity n 𝔪 x
  have hσ_pos : 0 < σ (e x) := h𝔪.chartMeasureDensity_pos x hu₀_T
  have hσ_at : ContinuousAt σ (e x) :=
    (h𝔪.contDiffOn_chartMeasureDensity x).continuousOn.continuousAt
      ((isOpen_extChartAt_self_target x).mem_nhds hu₀_T)
  have hev : ∀ᶠ u in 𝓝 (e x),
      u ∈ (extChartAt (𝓡 n) x).target ∧ u ∈ V ∧ σ (e x) / 2 ≤ σ u := by
    filter_upwards [(isOpen_extChartAt_self_target x).mem_nhds hu₀_T, hV_open.mem_nhds hu₀_V,
      hσ_at.eventually (isOpen_Ioi.mem_nhds (half_lt_self hσ_pos))] with u huT huV hσu
    exact ⟨huT, huV, le_of_lt hσu⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let B := Metric.ball (e x) r
  obtain ⟨hs_open, hs_sub, hs_img⟩ :=
    isOpen_symm_image_of_subset_target x Metric.isOpen_ball fun u hu ↦ (hr u hu).1
  let s := e.symm '' B
  have hs_sub_U : s ⊆ U := by rintro _ ⟨u, hu, rfl⟩; exact (hr u hu).2.1.2
  have hvol_pos : 0 < MeasureTheory.volume B :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr hr_pos)
  have hms : 0 < 𝔪 s := by
    rw [h𝔪.measure_apply_eq_setLIntegral_chartMeasureDensity x hs_open.measurableSet hs_sub,
      hs_img]
    have hlow : ENNReal.ofReal (σ (e x) / 2) * MeasureTheory.volume B ≤
        ∫⁻ u in B, ENNReal.ofReal (σ u) ∂MeasureTheory.volume := by
      rw [← setLIntegral_const B (ENNReal.ofReal (σ (e x) / 2))]
      exact setLIntegral_mono' measurableSet_ball fun u hu ↦
        ENNReal.ofReal_le_ofReal (hr u hu).2.2
    have hpos_prod : 0 < ENNReal.ofReal (σ (e x) / 2) * MeasureTheory.volume B :=
      pos_iff_ne_zero.mpr (mul_ne_zero
        (ENNReal.ofReal_pos.mpr (half_pos hσ_pos)).ne' hvol_pos.ne')
    exact hpos_prod.trans_le hlow
  exact (hms.trans_le (measure_mono hs_sub_U)).ne'

/-- Every smooth positive Borel measure is locally finite. -/
theorem IsSmoothPositiveMeasure.isLocallyFiniteMeasure [OpensMeasurableSpace M]
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) : IsLocallyFiniteMeasure 𝔪 := by
  refine ⟨fun x ↦ ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx_src : x ∈ e.source := mem_chart_source _ x
  have hu₀_T : e x ∈ (extChartAt (𝓡 n) x).target := by
    rw [extChartAt_self_eq]; exact e.map_source hx_src
  obtain ⟨r, hr_pos, hr_cb⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_extChartAt_self_target x).mem_nhds hu₀_T)
  let K := Metric.closedBall (e x) r
  let B := Metric.ball (e x) r
  have hB_sub_K : B ⊆ K := Metric.ball_subset_closedBall
  let σ := chartMeasureDensity n 𝔪 x
  obtain ⟨C, hC⟩ := (isCompact_closedBall (e x) r).bddAbove_image
    ((h𝔪.contDiffOn_chartMeasureDensity x).continuousOn.mono hr_cb)
  obtain ⟨hs_open, hs_sub, hs_img⟩ :=
    isOpen_symm_image_of_subset_target x Metric.isOpen_ball (hB_sub_K.trans hr_cb)
  let s := e.symm '' B
  have hx_mem : x ∈ s := ⟨e x, Metric.mem_ball_self hr_pos, e.left_inv hx_src⟩
  refine ⟨s, hs_open.mem_nhds hx_mem, ?_⟩
  rw [h𝔪.measure_apply_eq_setLIntegral_chartMeasureDensity x hs_open.measurableSet hs_sub, hs_img]
  have hle : (∫⁻ u in B, ENNReal.ofReal (σ u) ∂MeasureTheory.volume) ≤
      ENNReal.ofReal C * MeasureTheory.volume B := by
    rw [← setLIntegral_const B (ENNReal.ofReal C)]
    exact setLIntegral_mono' measurableSet_ball fun u hu ↦
      ENNReal.ofReal_le_ofReal (hC ⟨u, hB_sub_K hu, rfl⟩)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

/-- On a compact manifold, every smooth positive Borel measure has finite total mass. -/
theorem IsSmoothPositiveMeasure.measure_univ_lt_top [OpensMeasurableSpace M] [CompactSpace M]
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) : 𝔪 Set.univ < ⊤ := by
  have : IsLocallyFiniteMeasure 𝔪 := h𝔪.isLocallyFiniteMeasure
  exact isCompact_univ.measure_lt_top

/-- On a nonempty manifold, every smooth positive Borel measure assigns positive mass to `univ`.
-/
theorem IsSmoothPositiveMeasure.measure_univ_pos [OpensMeasurableSpace M] [Nonempty M]
    (h𝔪 : IsSmoothPositiveMeasure n 𝔪) : 0 < 𝔪 Set.univ := by
  have : Measure.IsOpenPosMeasure 𝔪 := h𝔪.isOpenPosMeasure
  exact isOpen_univ.measure_pos 𝔪 Set.univ_nonempty

/-- On a compact nonempty manifold, the real total mass `𝔪.real Set.univ` is strictly positive. -/
theorem IsSmoothPositiveMeasure.measureReal_univ_pos [OpensMeasurableSpace M]
    [CompactSpace M] [Nonempty M] (h𝔪 : IsSmoothPositiveMeasure n 𝔪) :
    0 < 𝔪.real Set.univ :=
  ENNReal.toReal_pos (h𝔪.measure_univ_pos).ne' (h𝔪.measure_univ_lt_top).ne

/-- Normalizing a smooth positive measure on a compact nonempty manifold by `(𝔪 Set.univ)⁻¹`
yields a probability measure. -/
theorem IsSmoothPositiveMeasure.isProbabilityMeasure_inv_univ_smul [OpensMeasurableSpace M]
    [CompactSpace M] [Nonempty M] (h𝔪 : IsSmoothPositiveMeasure n 𝔪) :
    IsProbabilityMeasure ((𝔪 Set.univ)⁻¹ • 𝔪) :=
  ⟨by simp [ENNReal.inv_mul_cancel (h𝔪.measure_univ_pos).ne' (h𝔪.measure_univ_lt_top).ne]⟩

/-- Normalizing a smooth positive measure on a compact nonempty manifold preserves
`IsSmoothPositiveMeasure`. -/
theorem IsSmoothPositiveMeasure.inv_univ_smul [OpensMeasurableSpace M]
    [CompactSpace M] [Nonempty M] (h𝔪 : IsSmoothPositiveMeasure n 𝔪) :
    IsSmoothPositiveMeasure n ((𝔪 Set.univ)⁻¹ • 𝔪) := by
  have hpos : 0 < (𝔪.real Set.univ)⁻¹ := inv_pos.mpr h𝔪.measureReal_univ_pos
  have hinv : (𝔪 Set.univ)⁻¹ = ENNReal.ofReal (𝔪.real Set.univ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos h𝔪.measureReal_univ_pos,
      ofReal_measureReal (h𝔪.measure_univ_lt_top).ne]
  rw [hinv]
  exact h𝔪.smul_ofReal hpos

/-- Chart density of the probability normalization `(𝔪 Set.univ)⁻¹ • 𝔪` on a compact nonempty
manifold. -/
theorem IsSmoothPositiveMeasure.chartMeasureDensity_inv_univ_smul [OpensMeasurableSpace M]
    [CompactSpace M] [Nonempty M] (h𝔪 : IsSmoothPositiveMeasure n 𝔪) (α : M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    chartMeasureDensity n ((𝔪 Set.univ)⁻¹ • 𝔪) α u =
      (𝔪.real Set.univ)⁻¹ * chartMeasureDensity n 𝔪 α u := by
  have hpos : 0 < (𝔪.real Set.univ)⁻¹ := inv_pos.mpr h𝔪.measureReal_univ_pos
  have hinv : (𝔪 Set.univ)⁻¹ = ENNReal.ofReal (𝔪.real Set.univ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos h𝔪.measureReal_univ_pos,
      ofReal_measureReal (h𝔪.measure_univ_lt_top).ne]
  rw [hinv]
  exact h𝔪.chartMeasureDensity_smul_ofReal hpos α hu

end ChartDensityProps

/-! ### 2. Specialization to the Riemannian Volume and Normalized Riemannian Volume -/

section RiemannianVolume

/-- Positive Haar conversion factor from `(Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).addHaar`
to Lebesgue `volume` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def finBasisVolumeFactor (n : ℕ) : ℝ :=
  |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
    ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
      (finCongr finrank_euclideanSpace_fin))|⁻¹

/-- Definitional formula for `FinslerGeometry.finBasisVolumeFactor`. -/
theorem finBasisVolumeFactor_def (n : ℕ) :
    finBasisVolumeFactor n =
      |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
          (finCongr finrank_euclideanSpace_fin))|⁻¹ := by rfl

/-- `finBasisVolumeFactor n` is strictly positive for every dimension `n`. -/
theorem finBasisVolumeFactor_pos (n : ℕ) : 0 < finBasisVolumeFactor n := by
  rw [finBasisVolumeFactor_def, inv_pos, abs_pos]
  exact ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.isUnit_det _).ne_zero

private lemma finBasis_addHaar_eq_smul_volume (n : ℕ) :
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).addHaar =
      ENNReal.ofReal (finBasisVolumeFactor n) •
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let b' := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
    (finCongr finrank_euclideanSpace_fin)
  have hd : o.toBasis.det b' ≠ 0 := (o.toBasis.isUnit_det b').ne_zero
  have hb_eq : (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).addHaar = b'.addHaar :=
    (Module.Basis.addHaar_reindex _ _).symm
  have hpar : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) b'.parallelepiped =
      ENNReal.ofReal |o.toBasis.det b'| := by
    rw [Module.Basis.coe_parallelepiped, ← o.addHaar_eq_volume, Measure.addHaar_parallelepiped]
  have hvol : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |o.toBasis.det b'| • b'.addHaar := by
    simpa only [← Module.Basis.addHaar_def, hpar] using
      Measure.addHaarMeasure_unique
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) b'.parallelepiped
  rw [hb_eq, hvol, smul_smul, finBasisVolumeFactor_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
    inv_mul_cancel₀ (abs_ne_zero.mpr hd), ENNReal.ofReal_one, one_smul]

private lemma riemannianVolume_apply_eq_setLIntegral_finBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [mE : MeasurableSpace E] [hB : BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {α : M} {s : Set M} (hs : MeasurableSet s) (hsub : s ⊆ (chartAt H α).source) :
    TauCeti.riemannianVolume I M s =
      ∫⁻ u in (extChartAt I α) '' s,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm u))
          ∂(Module.finBasis ℝ E).addHaar := by
  have hm : mE = TauCeti.extChartAtMeasurableSpaceE := hB.measurable_eq
  subst hm
  simpa only [mul_one, setLIntegral_one] using
    TauCeti.setLIntegral_riemannianVolume_of_subset (I := I) hsub hs (fun _ ↦ 1)

section RiemannianManifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

/-- On any smooth second-countable Riemannian manifold modeled on `EuclideanSpace ℝ (Fin n)`,
`TauCeti.riemannianVolume` is a smooth positive measure. -/
theorem isSmoothPositiveMeasure_riemannianVolume :
    IsSmoothPositiveMeasure n (TauCeti.riemannianVolume (𝓡 n) M) := by
  intro α
  let e := extChartAt (𝓡 n) α
  let σ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
    finBasisVolumeFactor n * TauCeti.chartVolumeDensity (I := 𝓡 n) α (e.symm u)
  have : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hmaps : MapsTo e.symm e.target
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).baseSet := by
    intro u hu
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 n) α]
    exact e.map_target hu
  have hcd_comp : ContDiffOn ℝ ∞ (fun u ↦ TauCeti.chartVolumeDensity (I := 𝓡 n) α (e.symm u))
      e.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡 n) (n := ∞) α).comp
        (contMDiffOn_extChartAt_symm α) hmaps)
  refine ⟨σ, contDiffOn_const.mul hcd_comp, fun u hu ↦ mul_pos (finBasisVolumeFactor_pos n)
    (TauCeti.chartVolumeDensity_pos α (hmaps hu)), fun s hs hsub ↦ ?_⟩
  rw [riemannianVolume_apply_eq_setLIntegral_finBasis hs hsub, finBasis_addHaar_eq_smul_volume n,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul (finBasisVolumeFactor_pos n).le).symm

/-- Coordinate Lebesgue density of `TauCeti.riemannianVolume` in terms of
`TauCeti.chartVolumeDensity` and `finBasisVolumeFactor n`. -/
theorem chartMeasureDensity_riemannianVolume (α : M) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    chartMeasureDensity n (TauCeti.riemannianVolume (𝓡 n) M) α u =
      finBasisVolumeFactor n * TauCeti.chartVolumeDensity (I := 𝓡 n) α
        ((extChartAt (𝓡 n) α).symm u) := by
  let e := extChartAt (𝓡 n) α
  have : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hmaps : MapsTo e.symm e.target
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).baseSet := by
    intro v hv
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 n) α]
    exact e.map_target hv
  have hcd : ContDiffOn ℝ ∞
      (fun v ↦ finBasisVolumeFactor n * TauCeti.chartVolumeDensity (I := 𝓡 n) α (e.symm v))
      e.target :=
    contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp
      ((TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡 n) (n := ∞) α).comp
        (contMDiffOn_extChartAt_symm α) hmaps))
  refine chartMeasureDensity_eq_of_represents isSmoothPositiveMeasure_riemannianVolume
    hcd.continuousOn (fun v _ ↦ mul_nonneg (finBasisVolumeFactor_pos n).le
      (TauCeti.chartVolumeDensity_nonneg α (e.symm v))) (fun s hs hsub ↦ ?_) hu
  rw [riemannianVolume_apply_eq_setLIntegral_finBasis hs hsub, finBasis_addHaar_eq_smul_volume n,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul (finBasisVolumeFactor_pos n).le).symm

/-- **Standard-Basis Gram Determinant Formula for Riemannian Chart Measure Density.**
On `(extChartAt (𝓡 n) α).target`, `chartMeasureDensity` of `TauCeti.riemannianVolume` equals
`√det(g_{ij})` computed in the standard Euclidean frame `EuclideanSpace.single i 1`. -/
theorem chartMeasureDensity_riemannianVolume_eq_sqrt_det (α : M) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    chartMeasureDensity n (TauCeti.riemannianVolume (𝓡 n) M) α u =
      Real.sqrt (Matrix.of fun i j : Fin n ↦
        ⟪(trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symmL ℝ
            ((extChartAt (𝓡 n) α).symm u) (EuclideanSpace.single i 1),
          (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symmL ℝ
            ((extChartAt (𝓡 n) α).symm u) (EuclideanSpace.single j 1)⟫_ℝ).det := by
  let x := (extChartAt (𝓡 n) α).symm u
  let L := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symmL ℝ x
  let G := Matrix.of fun i j : Fin n ↦
    ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫_ℝ
  let o := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b' := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
    (finCongr finrank_euclideanSpace_fin)
  let S := o.toMatrix b'
  have hd : S.det ≠ 0 := by
    rw [← Module.Basis.det_apply]; exact (o.isUnit_det b').ne_zero
  have hb'_eq : ∀ k : Fin n, b' k = ∑ i : Fin n, S i k • EuclideanSpace.single i 1 := fun k ↦ by
    conv_lhs => rw [← o.sum_repr (b' k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [S, o, Module.Basis.toMatrix_apply]
  have hsub : (Riemannian.Tensor.chartGramMatrix (I := 𝓡 n) α x).submatrix
      (finCongr finrank_euclideanSpace_fin).symm
      (finCongr finrank_euclideanSpace_fin).symm = Sᵀ * G * S := by
    ext a b
    simp only [Matrix.submatrix_apply, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, Matrix.mul_apply, Matrix.transpose_apply]
    have hre : ∀ k : Fin n, Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
        ((finCongr finrank_euclideanSpace_fin).symm k) = b' k := fun k ↦ by
      simp [b', Module.Basis.reindex_apply]
    change ⟪L (Module.finBasis ℝ _ _), L (Module.finBasis ℝ _ _)⟫_ℝ = _
    rw [hre a, hre b, hb'_eq a, hb'_eq b, map_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_inner]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, G, Matrix.of_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdet_eq : (Riemannian.Tensor.chartGramMatrix (I := 𝓡 n) α x).det = S.det ^ 2 * G.det := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr finrank_euclideanSpace_fin).symm, hsub,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [chartMeasureDensity_riemannianVolume α hu, TauCeti.chartVolumeDensity_def, hdet_eq,
    Real.sqrt_mul (sq_nonneg S.det), Real.sqrt_sq_eq_abs, finBasisVolumeFactor_def]
  change |S.det|⁻¹ * (|S.det| * Real.sqrt G.det) = Real.sqrt G.det
  exact inv_mul_cancel_left₀ (abs_ne_zero.mpr hd) _

end RiemannianManifold

/-- The **normalized Riemannian volume probability measure** `(vol_g(M))⁻¹ • vol_g` on a
Riemannian manifold `M` modeled on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def normalizedRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M]
    [IsManifold (𝓡 n) 1 M] [MeasurableSpace M] [BorelSpace M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)] : MeasureTheory.Measure M :=
  (TauCeti.riemannianVolume (𝓡 n) M Set.univ)⁻¹ • TauCeti.riemannianVolume (𝓡 n) M

/-- Definitional formula for `FinslerGeometry.normalizedRiemannianVolume`. -/
theorem normalizedRiemannianVolume_def (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M]
    [IsManifold (𝓡 n) 1 M] [MeasurableSpace M] [BorelSpace M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    normalizedRiemannianVolume n M =
      (TauCeti.riemannianVolume (𝓡 n) M Set.univ)⁻¹ • TauCeti.riemannianVolume (𝓡 n) M := by rfl

section CompactNormalizedRiemannian
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

/-- On a compact nonempty smooth Riemannian manifold, `normalizedRiemannianVolume n M` is a
probability measure. -/
theorem isProbabilityMeasure_normalizedRiemannianVolume :
    IsProbabilityMeasure (normalizedRiemannianVolume n M) := by
  rw [normalizedRiemannianVolume_def]
  exact (isSmoothPositiveMeasure_riemannianVolume (n := n)
    (M := M)).isProbabilityMeasure_inv_univ_smul

/-- On a compact nonempty smooth Riemannian manifold, `normalizedRiemannianVolume n M` is a smooth
positive measure. -/
theorem isSmoothPositiveMeasure_normalizedRiemannianVolume :
    IsSmoothPositiveMeasure n (normalizedRiemannianVolume n M) := by
  rw [normalizedRiemannianVolume_def]
  exact (isSmoothPositiveMeasure_riemannianVolume (n := n) (M := M)).inv_univ_smul

/-- Chart density of `normalizedRiemannianVolume n M` as `(vol_g(M))⁻¹` times the unnormalized
Riemannian chart density. -/
theorem chartMeasureDensity_normalizedRiemannianVolume (α : M) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    chartMeasureDensity n (normalizedRiemannianVolume n M) α u =
      ((TauCeti.riemannianVolume (𝓡 n) M).real Set.univ)⁻¹ *
        chartMeasureDensity n (TauCeti.riemannianVolume (𝓡 n) M) α u := by
  rw [normalizedRiemannianVolume_def]
  exact (isSmoothPositiveMeasure_riemannianVolume (n := n)
    (M := M)).chartMeasureDensity_inv_univ_smul α hu

end CompactNormalizedRiemannian
end RiemannianVolume
end SmoothPositiveMeasure

/-! ### 3. Gaussian Cumulative Distribution, Quantile, and Isoperimetric Profile Calculus -/

section GaussianCalculus

/-- The **standard Gaussian cumulative distribution function**
`Φ(t) = (1 / √(2π)) * ∫_{(-∞, t]} exp(-b² / 2) db`. -/
noncomputable def gaussianCDF (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ b in Set.Iic t, Real.exp (-(b ^ 2) / 2)

/-- Definitional formula for `FinslerGeometry.gaussianCDF`. -/
theorem gaussianCDF_def (t : ℝ) :
    gaussianCDF t =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ b in Set.Iic t, Real.exp (-(b ^ 2) / 2) := by
  rfl

private lemma gaussianPDFReal_zero_one_eq' (b : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 b =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(b ^ 2) / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, one_div, neg_div]

/-- `gaussianCDF` agrees with `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`. -/
theorem gaussianCDF_eq_cdf_gaussianReal (t : ℝ) :
    gaussianCDF t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  have hfun : (fun b : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 b) =
      fun b : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(b ^ 2) / 2) :=
    funext gaussianPDFReal_zero_one_eq'
  have hint := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero t
  rw [hfun, integral_const_mul] at hint
  rw [gaussianCDF_def, hint, TauCeti.Probability.cdf_gaussianReal_zero_one]
  simp

/-- `gaussianCDF t` equals `1 - ProbabilityTheory.gaussianQ t`. -/
theorem gaussianCDF_eq_one_sub_gaussianQ (t : ℝ) :
    gaussianCDF t = 1 - ProbabilityTheory.gaussianQ t := by
  rw [gaussianCDF_eq_cdf_gaussianReal, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]; ring

/-- `gaussianCDF` is strictly differentiable at `t` with derivative `(1 / √(2π)) exp(-t² / 2)`. -/
theorem hasStrictDerivAt_gaussianCDF (t : ℝ) :
    HasStrictDerivAt gaussianCDF ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2)) t := by
  rw [funext gaussianCDF_eq_one_sub_gaussianQ, ← gaussianPDFReal_zero_one_eq']
  simpa only [neg_neg] using (ProbabilityTheory.hasStrictDerivAt_gaussianQ t).const_sub 1

/-- `gaussianCDF` has derivative `(1 / √(2π)) exp(-t² / 2)` at every `t : ℝ`. -/
theorem hasDerivAt_gaussianCDF (t : ℝ) :
    HasDerivAt gaussianCDF ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2)) t :=
  (hasStrictDerivAt_gaussianCDF t).hasDerivAt

@[simp, grind =]
theorem deriv_gaussianCDF (t : ℝ) :
    deriv gaussianCDF t = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2) :=
  (hasDerivAt_gaussianCDF t).deriv

/-- `gaussianCDF` is differentiable everywhere on `ℝ`. -/
theorem differentiable_gaussianCDF : Differentiable ℝ gaussianCDF :=
  fun t ↦ (hasDerivAt_gaussianCDF t).differentiableAt

/-- `gaussianCDF` is continuous on `ℝ`. -/
theorem continuous_gaussianCDF : Continuous gaussianCDF :=
  differentiable_gaussianCDF.continuous

/-- `gaussianCDF` is strictly increasing on `ℝ`. -/
theorem strictMono_gaussianCDF : StrictMono gaussianCDF := by
  rw [funext gaussianCDF_eq_cdf_gaussianReal]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

@[simp, grind =]
theorem gaussianCDF_zero : gaussianCDF 0 = 1 / 2 := by
  rw [gaussianCDF_eq_one_sub_gaussianQ, ProbabilityTheory.gaussianQ_zero]; norm_num

/-- Reflection symmetry `Φ(-t) = 1 - Φ(t)` of `gaussianCDF`. -/
theorem gaussianCDF_neg (t : ℝ) : gaussianCDF (-t) = 1 - gaussianCDF t := by
  rw [gaussianCDF_eq_cdf_gaussianReal, gaussianCDF_eq_cdf_gaussianReal]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg t

/-- `gaussianCDF t → 0` as `t → -∞`. -/
theorem tendsto_gaussianCDF_atBot : Tendsto gaussianCDF atBot (𝓝 0) := by
  rw [funext gaussianCDF_eq_one_sub_gaussianQ]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ProbabilityTheory.tendsto_gaussianQ_atBot

/-- `gaussianCDF t → 1` as `t → +∞`. -/
theorem tendsto_gaussianCDF_atTop : Tendsto gaussianCDF atTop (𝓝 1) := by
  rw [funext gaussianCDF_eq_one_sub_gaussianQ]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ProbabilityTheory.tendsto_gaussianQ_atTop

/-- `0 < gaussianCDF t` for every `t : ℝ`. -/
theorem gaussianCDF_pos (t : ℝ) : 0 < gaussianCDF t := by
  rw [gaussianCDF_eq_cdf_gaussianReal]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t

/-- `gaussianCDF t < 1` for every `t : ℝ`. -/
theorem gaussianCDF_lt_one (t : ℝ) : gaussianCDF t < 1 := by
  rw [gaussianCDF_eq_cdf_gaussianReal]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t

/-- `gaussianCDF t ∈ Set.Ioo 0 1` for every `t : ℝ`. -/
theorem gaussianCDF_mem_Ioo (t : ℝ) : gaussianCDF t ∈ Set.Ioo 0 1 :=
  ⟨gaussianCDF_pos t, gaussianCDF_lt_one t⟩

/-- The range of `gaussianCDF` is the open unit interval `(0, 1)`. -/
theorem range_gaussianCDF : Set.range gaussianCDF = Set.Ioo 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact gaussianCDF_mem_Ioo t) fun p hp ↦ ?_
  obtain ⟨a, ha⟩ := (tendsto_gaussianCDF_atBot.eventually (isOpen_Iio.mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_gaussianCDF_atTop.eventually (isOpen_Ioi.mem_nhds hp.2)).exists
  have hab : a ≤ b := le_of_lt (strictMono_gaussianCDF.lt_iff_lt.mp (ha.trans hb))
  obtain ⟨t, -, htp⟩ := intermediate_value_Icc hab continuous_gaussianCDF.continuousOn
    ⟨le_of_lt ha, le_of_lt hb⟩
  exact ⟨t, htp⟩

/-- **Gaussian Upper Tail Bound.** For `0 ≤ t`,
`(1 / √(2π)) * ∫_{b > t} exp(-b² / 2) db ≤ (1 / 2) * exp(-t² / 2)`. -/
theorem gaussianTail_integral_le_half_mul_exp {t : ℝ} (ht : 0 ≤ t) :
    (1 / Real.sqrt (2 * Real.pi)) * ∫ b in Set.Ioi t, Real.exp (-(b ^ 2) / 2) ≤
      (1 / 2) * Real.exp (-(t ^ 2) / 2) := by
  have heq : (1 / Real.sqrt (2 * Real.pi)) * ∫ b in Set.Ioi t, Real.exp (-(b ^ 2) / 2) =
      ProbabilityTheory.gaussianQ t := by
    rw [ProbabilityTheory.gaussianQ_def, one_div]
  rw [heq]
  simpa only [neg_div] using ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two ht

/-- **Complementary Gaussian CDF Exponential Bound.** For `0 ≤ t`,
`1 - gaussianCDF t ≤ (1 / 2) * exp(-t² / 2)`. -/
theorem one_sub_gaussianCDF_le_half_mul_exp {t : ℝ} (ht : 0 ≤ t) :
    1 - gaussianCDF t ≤ (1 / 2) * Real.exp (-(t ^ 2) / 2) := by
  rw [gaussianCDF_eq_one_sub_gaussianQ, sub_sub_cancel]
  simpa only [neg_div] using ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two ht

/-- Every `p ∈ (0, 1)` lies in the image of `gaussianCDF`. -/
theorem exists_gaussianCDF_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : ∃ t : ℝ, gaussianCDF t = p :=
  range_gaussianCDF.symm.subset hp

/-- The **standard Gaussian quantile function** `Φ⁻¹ : ℝ → ℝ`, equal to the unique `t` with
`gaussianCDF t = p` for `p ∈ (0, 1)` and `0` outside `(0, 1)`. -/
noncomputable def gaussianQuantile (p : ℝ) : ℝ :=
  if hp : p ∈ Set.Ioo 0 1 then (exists_gaussianCDF_eq hp).choose else 0

/-- Definitional formula for `FinslerGeometry.gaussianQuantile`. -/
theorem gaussianQuantile_def (p : ℝ) :
    gaussianQuantile p =
      if hp : p ∈ Set.Ioo 0 1 then (exists_gaussianCDF_eq hp).choose else 0 := by rfl

/-- Outside `(0, 1)`, `gaussianQuantile` takes the default value `0`. -/
theorem gaussianQuantile_of_not_mem_Ioo {p : ℝ} (hp : p ∉ Set.Ioo 0 1) :
    gaussianQuantile p = 0 := by
  rw [gaussianQuantile_def]; split_ifs; rfl

/-- Right-inverse identity `gaussianCDF (gaussianQuantile p) = p` on `(0, 1)`. -/
@[simp, grind =]
theorem gaussianCDF_gaussianQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    gaussianCDF (gaussianQuantile p) = p := by
  rw [gaussianQuantile_def]; split_ifs
  exact (exists_gaussianCDF_eq hp).choose_spec

/-- Left-inverse identity `gaussianQuantile (gaussianCDF t) = t` for every `t : ℝ`. -/
@[simp, grind =]
theorem gaussianQuantile_gaussianCDF (t : ℝ) : gaussianQuantile (gaussianCDF t) = t :=
  strictMono_gaussianCDF.injective (gaussianCDF_gaussianQuantile (gaussianCDF_mem_Ioo t))

/-- Value `Φ⁻¹(1 / 2) = 0` of `gaussianQuantile` at the median `1 / 2`. -/
theorem gaussianQuantile_half : gaussianQuantile (1 / 2) = 0 := by
  rw [← gaussianCDF_zero, gaussianQuantile_gaussianCDF]

@[simp, grind =]
theorem gaussianQuantile_inv_two : gaussianQuantile 2⁻¹ = 0 := by
  simpa only [one_div] using gaussianQuantile_half

/-- Reflection antisymmetry `Φ⁻¹(1 - p) = -Φ⁻¹(p)` for `p ∈ (0, 1)`. -/
theorem gaussianQuantile_one_sub {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    gaussianQuantile (1 - p) = -gaussianQuantile p := by
  have hp' : 1 - p ∈ Set.Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  refine strictMono_gaussianCDF.injective ?_
  rw [gaussianCDF_gaussianQuantile hp', gaussianCDF_neg, gaussianCDF_gaussianQuantile hp]

/-- `gaussianQuantile` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_gaussianQuantile : StrictMonoOn gaussianQuantile (Set.Ioo 0 1) := by
  intro p hp q hq hpq
  rw [← strictMono_gaussianCDF.lt_iff_lt, gaussianCDF_gaussianQuantile hp,
    gaussianCDF_gaussianQuantile hq]
  exact hpq

/-- `gaussianQuantile` is continuous at every `p ∈ (0, 1)`. -/
theorem continuousAt_gaussianQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ContinuousAt gaussianQuantile p := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let t := gaussianQuantile p
  let p₁ := gaussianCDF (t - ε)
  let p₂ := gaussianCDF (t + ε)
  have hp₁_lt : p₁ < p := by
    rw [← gaussianCDF_gaussianQuantile hp]
    exact strictMono_gaussianCDF (by linarith)
  have hp_lt₂ : p < p₂ := by
    rw [← gaussianCDF_gaussianQuantile hp]
    exact strictMono_gaussianCDF (by linarith)
  refine ⟨min (p - p₁) (p₂ - p), lt_min (sub_pos.mpr hp₁_lt) (sub_pos.mpr hp_lt₂), fun q hq ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hq ⊢
  have hq₁ : p₁ < q := by linarith [min_le_left (p - p₁) (p₂ - p)]
  have hq₂ : q < p₂ := by linarith [min_le_right (p - p₁) (p₂ - p)]
  have hq_mem : q ∈ Set.Ioo 0 1 :=
    ⟨(gaussianCDF_pos (t - ε)).trans hq₁, hq₂.trans (gaussianCDF_lt_one (t + ε))⟩
  have hlow : t - ε < gaussianQuantile q := by
    have h := strictMonoOn_gaussianQuantile (gaussianCDF_mem_Ioo (t - ε)) hq_mem hq₁
    rwa [gaussianQuantile_gaussianCDF] at h
  have hhigh : gaussianQuantile q < t + ε := by
    have h := strictMonoOn_gaussianQuantile hq_mem (gaussianCDF_mem_Ioo (t + ε)) hq₂
    rwa [gaussianQuantile_gaussianCDF] at h
  exact ⟨by linarith, by linarith⟩

/-- `gaussianQuantile` is continuous on `(0, 1)`. -/
theorem continuousOn_gaussianQuantile : ContinuousOn gaussianQuantile (Set.Ioo 0 1) :=
  fun _ hp ↦ (continuousAt_gaussianQuantile hp).continuousWithinAt

/-- The **Gaussian isoperimetric profile** `I(p) = φ(Φ⁻¹(p))` on `(0, 1)`, extended by `0` outside
`(0, 1)`. -/
noncomputable def gaussianIsoperimetricProfile (p : ℝ) : ℝ :=
  if p ∈ Set.Ioo 0 1 then
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile p) ^ 2 / 2)
  else 0

/-- Definitional formula for `FinslerGeometry.gaussianIsoperimetricProfile`. -/
theorem gaussianIsoperimetricProfile_def (p : ℝ) :
    gaussianIsoperimetricProfile p =
      if p ∈ Set.Ioo 0 1 then
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile p) ^ 2 / 2)
      else 0 := by rfl

/-- Formula for `gaussianIsoperimetricProfile p` when `p ∈ (0, 1)`. -/
theorem gaussianIsoperimetricProfile_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    gaussianIsoperimetricProfile p =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(gaussianQuantile p) ^ 2 / 2) := by
  rw [gaussianIsoperimetricProfile_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hp)]

/-- Strictly positive value of `gaussianIsoperimetricProfile` on `(0, 1)`. -/
theorem gaussianIsoperimetricProfile_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < gaussianIsoperimetricProfile p := by
  rw [gaussianIsoperimetricProfile_of_mem_Ioo hp]
  positivity

/-- `gaussianIsoperimetricProfile p` is nonnegative for all `p : ℝ`. -/
theorem gaussianIsoperimetricProfile_nonneg (p : ℝ) : 0 ≤ gaussianIsoperimetricProfile p := by
  rw [gaussianIsoperimetricProfile_def]
  split_ifs
  · positivity
  · exact le_rfl

@[simp, grind =]
theorem gaussianIsoperimetricProfile_zero : gaussianIsoperimetricProfile 0 = 0 := by
  rw [gaussianIsoperimetricProfile_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (0 : ℝ) h.1).elim]

@[simp, grind =]
theorem gaussianIsoperimetricProfile_one : gaussianIsoperimetricProfile 1 = 0 := by
  rw [gaussianIsoperimetricProfile_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) h.2).elim]

/-- Symmetry `I(1 - p) = I(p)` of `gaussianIsoperimetricProfile` on `(0, 1)`. -/
theorem gaussianIsoperimetricProfile_one_sub {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    gaussianIsoperimetricProfile (1 - p) = gaussianIsoperimetricProfile p := by
  have hp' : 1 - p ∈ Set.Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [gaussianIsoperimetricProfile_of_mem_Ioo hp', gaussianIsoperimetricProfile_of_mem_Ioo hp,
    gaussianQuantile_one_sub hp, neg_sq]

/-- On `(0, 1)`, `gaussianIsoperimetricProfile p = deriv gaussianCDF (gaussianQuantile p)`. -/
theorem gaussianIsoperimetricProfile_eq_deriv_comp {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    gaussianIsoperimetricProfile p = deriv gaussianCDF (gaussianQuantile p) := by
  rw [gaussianIsoperimetricProfile_of_mem_Ioo hp, deriv_gaussianCDF]

/-- `gaussianIsoperimetricProfile` is continuous on `(0, 1)`. -/
theorem continuousOn_gaussianIsoperimetricProfile_Ioo :
    ContinuousOn gaussianIsoperimetricProfile (Set.Ioo 0 1) := by
  refine ContinuousOn.congr ?_ fun p hp ↦ gaussianIsoperimetricProfile_of_mem_Ioo hp
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
    ((continuousOn_gaussianQuantile.pow 2).neg.div_const 2))

/-- Strict derivative of `gaussianQuantile` at `p ∈ (0, 1)`:
`HasStrictDerivAt gaussianQuantile (gaussianIsoperimetricProfile p)⁻¹ p`. -/
theorem hasStrictDerivAt_gaussianQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasStrictDerivAt gaussianQuantile (gaussianIsoperimetricProfile p)⁻¹ p := by
  have hfg : ∀ᶠ q in 𝓝 p, gaussianCDF (gaussianQuantile q) = q := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using gaussianCDF_gaussianQuantile hq
  refine HasStrictDerivAt.of_local_left_inverse (continuousAt_gaussianQuantile hp) ?_
    (gaussianIsoperimetricProfile_pos hp).ne' hfg
  rw [gaussianIsoperimetricProfile_of_mem_Ioo hp]
  exact hasStrictDerivAt_gaussianCDF (gaussianQuantile p)

/-- Derivative of `gaussianQuantile` at `p ∈ (0, 1)`:
`HasDerivAt gaussianQuantile (gaussianIsoperimetricProfile p)⁻¹ p`. -/
theorem hasDerivAt_gaussianQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt gaussianQuantile (gaussianIsoperimetricProfile p)⁻¹ p :=
  (hasStrictDerivAt_gaussianQuantile hp).hasDerivAt

@[simp, grind =]
theorem deriv_gaussianQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    deriv gaussianQuantile p = (gaussianIsoperimetricProfile p)⁻¹ :=
  (hasDerivAt_gaussianQuantile hp).deriv

/-- Curvature-rescaled Gaussian comparison CDF `Φ_K(t) = Φ(√K * t)` for `K > 0`. -/
noncomputable def scaledGaussianCDF (K t : ℝ) : ℝ :=
  gaussianCDF (Real.sqrt K * t)

/-- Definitional formula for `FinslerGeometry.scaledGaussianCDF`. -/
theorem scaledGaussianCDF_def (K : ℝ) :
    scaledGaussianCDF K = fun t ↦ gaussianCDF (Real.sqrt K * t) := by rfl

@[simp, grind =]
theorem scaledGaussianCDF_apply (K t : ℝ) :
    scaledGaussianCDF K t = gaussianCDF (Real.sqrt K * t) := by rfl

/-- Derivative of `scaledGaussianCDF K` (`0 < K`):
`(√(K / (2π))) * exp(-K * t² / 2)`. -/
theorem hasDerivAt_scaledGaussianCDF {K : ℝ} (hK : 0 < K) (t : ℝ) :
    HasDerivAt (scaledGaussianCDF K)
      (Real.sqrt (K / (2 * Real.pi)) * Real.exp (-K * t ^ 2 / 2)) t := by
  have hcomp := (hasDerivAt_gaussianCDF (Real.sqrt K * t)).comp t
    ((hasDerivAt_id t).const_mul (Real.sqrt K))
  refine hcomp.congr_deriv ?_
  have hsq : -((Real.sqrt K * t) ^ 2) / 2 = -K * t ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt hK.le]; ring
  rw [hsq, Real.sqrt_div hK.le]
  ring

@[simp, grind =]
theorem deriv_scaledGaussianCDF {K : ℝ} (hK : 0 < K) (t : ℝ) :
    deriv (scaledGaussianCDF K) t =
      Real.sqrt (K / (2 * Real.pi)) * Real.exp (-K * t ^ 2 / 2) :=
  (hasDerivAt_scaledGaussianCDF hK t).deriv

/-- For `0 < K`, `scaledGaussianCDF K` is strictly increasing on `ℝ`. -/
theorem strictMono_scaledGaussianCDF {K : ℝ} (hK : 0 < K) : StrictMono (scaledGaussianCDF K) :=
  fun _ _ hab ↦ strictMono_gaussianCDF (mul_lt_mul_of_pos_left hab (Real.sqrt_pos.mpr hK))

/-- Complementary tail bound for `scaledGaussianCDF K` (`0 ≤ K`, `0 ≤ t`):
`1 - scaledGaussianCDF K t ≤ (1 / 2) * exp(-K * t² / 2)`. -/
theorem one_sub_scaledGaussianCDF_le_half_mul_exp {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) :
    1 - scaledGaussianCDF K t ≤ (1 / 2) * Real.exp (-K * t ^ 2 / 2) := by
  have hsq : -((Real.sqrt K * t) ^ 2) / 2 = -K * t ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt hK]; ring
  rw [scaledGaussianCDF_apply, ← hsq]
  exact one_sub_gaussianCDF_le_half_mul_exp (mul_nonneg (Real.sqrt_nonneg K) ht)

end GaussianCalculus

end FinslerGeometry
