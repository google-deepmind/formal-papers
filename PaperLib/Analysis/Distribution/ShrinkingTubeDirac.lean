module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.Coarea.Bochner

/-!
# Shrinking-Tube Dirac Limits via Coarea Disintegration and Local Graph Charts

This module develops shrinking-family approximate identities, the Hörmander–Gel'fand–Shilov
hypersurface Dirac measure and pullback functional `δ(F)`, exact coarea disintegration on
sublevel tubes `{x ∈ U | |F x| < ε}`, and an unconditional `C¹` sublevel-tube convergence theorem
without assuming a tubular eikonal parameterization.

## Main declarations

* Shrinking-set averages and unnormalized collapse:
  `Distribution.tendsto_setAverage_of_continuousAt_of_subset_closedBall`,
  `Distribution.tendsto_inv_measureReal_smul_setIntegral_of_continuousAt`,
  `Distribution.tendsto_setIntegral_zero_of_tendsto_measureReal_zero`,
  `Distribution.tendsto_inv_smul_setIntegral_Icc_symm`,
  `Distribution.tendsto_setIntegral_Icc_symm_zero`,
  `Distribution.tendsto_inv_volume_ball_smul_setIntegral`,
  `Distribution.tendsto_setIntegral_ball_zero`.
* Hypersurface Dirac measure, pullback, and sublevel tubes:
  `Distribution.levelSetDiracMeasure`, `Distribution.pullbackDiracEval`,
  `Distribution.pullbackDiracEval_real`,
  `Distribution.pullbackDiracEval_eq_integral_levelSetDiracMeasure`,
  `Distribution.sublevelTube`, `Distribution.weightedSublevelTube`.
* Exact coarea disintegration and unconditional `C¹`/`C²` sublevel-tube limits:
  `Distribution.ae_integrableOn_levelSet_div_norm_gradient`,
  `Distribution.sublevelTube_integral_eq`,
  `Distribution.tendsto_sublevelTube_average_of_continuousAt`,
  `Distribution.tendsto_sublevelTube_average_of_contDiffOn`,
  `Distribution.tendsto_sublevelTube_average_of_contDiffOn_two`,
  `Distribution.tendsto_inv_volume_sublevelTube_integral_of_contDiffOn`,
  `Distribution.tendsto_inv_volume_sublevelTube_integral_of_contDiffOn_two`.
* Curved sphere specialization and critical-point sharpness:
  `Distribution.gradient_norm_sq_sub_sq`, `Distribution.pullbackDiracEval_norm_sq_sub_sq`,
  `Distribution.tendsto_inv_volume_sublevelTube_sphere`, `Distribution.gradient_sq_at_zero`,
  `Distribution.setIntegral_sublevelTube_sq_one`, `Distribution.tendsto_sublevelTube_sq_atTop`,
  `Distribution.not_tendsto_nhds_sublevelTube_sq`.

## References

* Elliott Tammaro, Hunter Angle, Edmund Mbadu, *Considering a superposition of classical
  reference frames*, arXiv:2312.13540 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Distribution

/-! ### 1. Shrinking-Set Averages and Unnormalized Collapse -/

section ShrinkingAverages

/-- **Shrinking-set set-average convergence.** If a family `S ε` shrinks inside closed balls
`Metric.closedBall x₀ (r ε)` with `r ε → 0` and has positive finite `μ`-measure eventually as
`ε → 0⁺`, and `φ` is continuous at `x₀` and integrable on `S ε` eventually, then the set averages
`⨍ x in S ε, φ x ∂μ` converge to `φ x₀`. -/
theorem tendsto_setAverage_of_continuousAt_of_subset_closedBall
    {E G : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {μ : Measure E} {x₀ : E} {S : ℝ → Set E} {r : ℝ → ℝ} {φ : E → G}
    (hS_sub : ∀ᶠ ε in 𝓝[>] 0, S ε ⊆ Metric.closedBall x₀ (r ε)) (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hS_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < μ (S ε)) (hS_fin : ∀ᶠ ε in 𝓝[>] 0, μ (S ε) < ⊤)
    (hφ_cont : ContinuousAt φ x₀) (hφ_int : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn φ (S ε) μ) :
    Tendsto (fun ε ↦ ⨍ x in S ε, φ x ∂μ) (𝓝[>] 0) (𝓝 (φ x₀)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont (η / 2) (half_pos hη)
  filter_upwards [hS_sub, hr.eventually (Iio_mem_nhds hδ_pos), hS_pos, hS_fin, hφ_int] with
    ε hsub hrε hpos hfin hint
  have hmem_pos : 0 < μ.real (S ε) := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hdiff : ⨍ x in S ε, φ x ∂μ - φ x₀ = ⨍ x in S ε, (φ x - φ x₀) ∂μ := by
    symm; rw [show (fun x ↦ φ x - φ x₀) = φ - fun _ ↦ φ x₀ from rfl,
      setAverage_sub hint (integrableOn_const hfin.ne),
      setAverage_const hpos.ne' hfin.ne (φ x₀)]
  rw [dist_eq_norm, hdiff, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hmem_pos.le)]
  have hnorm_le : ‖∫ x in S ε, (φ x - φ x₀) ∂μ‖ ≤ (η / 2) * μ.real (S ε) :=
    norm_setIntegral_le_of_norm_le_const hfin fun x hx ↦
      (dist_eq_norm (φ x) (φ x₀) ▸ hδ ((Metric.mem_closedBall.mp (hsub hx)).trans_lt hrε)).le
  calc (μ.real (S ε))⁻¹ * ‖∫ x in S ε, (φ x - φ x₀) ∂μ‖
      ≤ (μ.real (S ε))⁻¹ * ((η / 2) * μ.real (S ε)) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hmem_pos.le)
    _ = η / 2 := by field_simp [hmem_pos.ne']
    _ < η := half_lt_self hη

/-- Normalized-integral form of `tendsto_setAverage_of_continuousAt_of_subset_closedBall`:
`(μ.real (S ε))⁻¹ • ∫ x in S ε, φ x ∂μ → φ x₀` as `ε → 0⁺`. -/
theorem tendsto_inv_measureReal_smul_setIntegral_of_continuousAt
    {E G : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {μ : Measure E} {x₀ : E} {S : ℝ → Set E} {r : ℝ → ℝ} {φ : E → G}
    (hS_sub : ∀ᶠ ε in 𝓝[>] 0, S ε ⊆ Metric.closedBall x₀ (r ε)) (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hS_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < μ (S ε)) (hS_fin : ∀ᶠ ε in 𝓝[>] 0, μ (S ε) < ⊤)
    (hφ_cont : ContinuousAt φ x₀) (hφ_int : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn φ (S ε) μ) :
    Tendsto (fun ε ↦ (μ.real (S ε))⁻¹ • ∫ x in S ε, φ x ∂μ) (𝓝[>] 0) (𝓝 (φ x₀)) := by
  simpa only [← setAverage_eq] using tendsto_setAverage_of_continuousAt_of_subset_closedBall
    hS_sub hr hS_pos hS_fin hφ_cont hφ_int

/-- **Unnormalized shrinking-set collapse.** Without dividing by `μ.real (S ε)`, if `S ε` shrinks
into small closed balls around `x₀`, `μ.real (S ε) → 0`, and `φ` is continuous at `x₀`, then
`∫ x in S ε, φ x ∂μ → 0` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_zero_of_tendsto_measureReal_zero
    {E G : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure E} {x₀ : E} {S : ℝ → Set E} {r : ℝ → ℝ} {φ : E → G}
    (hS_sub : ∀ᶠ ε in 𝓝[>] 0, S ε ⊆ Metric.closedBall x₀ (r ε)) (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hS_fin : ∀ᶠ ε in 𝓝[>] 0, μ (S ε) < ⊤) (hvol : Tendsto (fun ε ↦ μ.real (S ε)) (𝓝[>] 0) (𝓝 0))
    (hφ_cont : ContinuousAt φ x₀) :
    Tendsto (fun ε ↦ ∫ x in S ε, φ x ∂μ) (𝓝[>] 0) (𝓝 (0 : G)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont 1 zero_lt_one
  have hnorm_ev : ∀ᶠ ε in 𝓝[>] 0, ‖∫ x in S ε, φ x ∂μ‖ ≤ (‖φ x₀‖ + 1) * μ.real (S ε) := by
    filter_upwards [hS_sub, hr.eventually (Iio_mem_nhds hδ_pos), hS_fin] with ε hsub hrε hfin
    refine norm_setIntegral_le_of_norm_le_const hfin fun x hx ↦ ?_
    have h1 : ‖φ x - φ x₀‖ < 1 :=
      dist_eq_norm (φ x) (φ x₀) ▸ hδ ((Metric.mem_closedBall.mp (hsub hx)).trans_lt hrε)
    calc ‖φ x‖ = ‖(φ x - φ x₀) + φ x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖φ x - φ x₀‖ + ‖φ x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖φ x₀‖ := add_le_add h1.le le_rfl
      _ = ‖φ x₀‖ + 1 := add_comm _ _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ev
    (by simpa only [mul_zero] using hvol.const_mul (‖φ x₀‖ + 1))

private lemma eventually_Icc_symm_subset_closedBall (x₀ : ℝ) :
    ∀ᶠ L in 𝓝[>] 0, Set.Icc (x₀ - L / 2) (x₀ + L / 2) ⊆ Metric.closedBall x₀ (L / 2) :=
  eventually_nhdsWithin_of_forall fun _ _ x hx ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]

private lemma tendsto_half_nhdsGT_zero : Tendsto (fun L : ℝ ↦ L / 2) (𝓝[>] 0) (𝓝 0) := by
  simpa only [id_eq, zero_div] using
    (((continuous_id : Continuous fun L : ℝ ↦ L).div_const 2).tendsto 0).mono_left
      nhdsWithin_le_nhds

/-- **1D symmetric interval Dirac average.** For `φ : ℝ → G` continuous at `x₀` and locally
integrable on shrinking symmetric intervals around `x₀`,
`L⁻¹ • ∫ x in Set.Icc (x₀ - L / 2) (x₀ + L / 2), φ x → φ x₀` as `L → 0⁺`. -/
theorem tendsto_inv_smul_setIntegral_Icc_symm
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {x₀ : ℝ} {φ : ℝ → G} (hφ_cont : ContinuousAt φ x₀)
    (hφ_int : ∀ᶠ L in 𝓝[>] 0, IntegrableOn φ (Set.Icc (x₀ - L / 2) (x₀ + L / 2))) :
    Tendsto (fun L : ℝ ↦ L⁻¹ • ∫ x in Set.Icc (x₀ - L / 2) (x₀ + L / 2), φ x)
      (𝓝[>] 0) (𝓝 (φ x₀)) := by
  have hlim := tendsto_inv_measureReal_smul_setIntegral_of_continuousAt
    (eventually_Icc_symm_subset_closedBall x₀) tendsto_half_nhdsGT_zero
    (eventually_nhdsWithin_of_forall fun L (hL : 0 < L) ↦ by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith))
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hφ_cont hφ_int
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
  rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; congr 2; ring

/-- Without normalizing by `L⁻¹`, the symmetric-interval integral tends to `0` as `L → 0⁺`. -/
theorem tendsto_setIntegral_Icc_symm_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x₀ : ℝ} {φ : ℝ → G} (hφ_cont : ContinuousAt φ x₀) :
    Tendsto (fun L : ℝ ↦ ∫ x in Set.Icc (x₀ - L / 2) (x₀ + L / 2), φ x)
      (𝓝[>] 0) (𝓝 (0 : G)) := by
  have hvol : Tendsto (fun L : ℝ ↦ volume.real (Set.Icc (x₀ - L / 2) (x₀ + L / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    dsimp only [id]; ring
  exact tendsto_setIntegral_zero_of_tendsto_measureReal_zero
    (eventually_Icc_symm_subset_closedBall x₀) tendsto_half_nhdsGT_zero
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hvol hφ_cont

/-- **Euclidean ball Dirac average.** In any finite-dimensional real inner product space `E`, if
`φ : E → G` is continuous at `x₀` and integrable on small balls around `x₀`, then
`(volume.real (Metric.ball x₀ r))⁻¹ • ∫ x in Metric.ball x₀ r, φ x → φ x₀` as `r → 0⁺`. -/
theorem tendsto_inv_volume_ball_smul_setIntegral
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {x₀ : E} {φ : E → G} (hφ_cont : ContinuousAt φ x₀)
    (hφ_int : ∀ᶠ r in 𝓝[>] 0, IntegrableOn φ (Metric.ball x₀ r)) :
    Tendsto (fun r : ℝ ↦ (volume.real (Metric.ball x₀ r))⁻¹ • ∫ x in Metric.ball x₀ r, φ x)
      (𝓝[>] 0) (𝓝 (φ x₀)) :=
  tendsto_inv_measureReal_smul_setIntegral_of_continuousAt
    (Eventually.of_forall fun _ ↦ Metric.ball_subset_closedBall)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hr ↦ Metric.measure_ball_pos volume x₀ hr)
    (Eventually.of_forall fun _ ↦ measure_ball_lt_top)
    hφ_cont hφ_int

/-- Without volume normalization, in any nontrivial finite-dimensional real inner product space `E`,
the integral over shrinking Euclidean balls converges to `0`. -/
theorem tendsto_setIntegral_ball_zero
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x₀ : E} {φ : E → G} (hφ_cont : ContinuousAt φ x₀) :
    Tendsto (fun r : ℝ ↦ ∫ x in Metric.ball x₀ r, φ x) (𝓝[>] 0) (𝓝 (0 : G)) := by
  have hvol : Tendsto (fun r : ℝ ↦ volume.real (Metric.ball x₀ r)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦
        r ^ Module.finrank ℝ E *
          (√Real.pi ^ Module.finrank ℝ E / Real.Gamma (Module.finrank ℝ E / 2 + 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ r ^ Module.finrank ℝ E) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne'] using
          ((continuous_pow (Module.finrank ℝ E) : Continuous fun r : ℝ ↦ r ^ _).tendsto
            (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using h0.mul_const _
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Measure.real_def, InnerProductSpace.volume_ball x₀ r, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  exact tendsto_setIntegral_zero_of_tendsto_measureReal_zero
    (Eventually.of_forall fun _ ↦ Metric.ball_subset_closedBall)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ ↦ measure_ball_lt_top)
    hvol hφ_cont

end ShrinkingAverages

/-! ### 2. Hypersurface Dirac Measure, Pullback Evaluation, and Sublevel Tubes -/

section PullbackDefs

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Hörmander–Gel'fand–Shilov hypersurface Dirac measure `δ(F)` on `U ⊆ E`: normalized
`(dim E - 1)`-dimensional Euclidean Hausdorff measure restricted to `U ∩ F ⁻¹' {0}` with density
`‖∇ F x‖⁻¹`. -/
def levelSetDiracMeasure (U : Set E) (F : E → ℝ) : Measure E :=
  (μHE[Module.finrank ℝ E - 1].restrict (U ∩ F ⁻¹' {0})).withDensity
    (fun x ↦ ENNReal.ofReal (‖gradient F x‖⁻¹))

/-- Definitional unfolding of `Distribution.levelSetDiracMeasure`. -/
theorem levelSetDiracMeasure_def :
    levelSetDiracMeasure (E := E) = fun U F ↦
      (μHE[Module.finrank ℝ E - 1].restrict (U ∩ F ⁻¹' {0})).withDensity
        (fun x ↦ ENNReal.ofReal (‖gradient F x‖⁻¹)) := by rfl

/-- Evaluation of `Distribution.levelSetDiracMeasure` on measurable sets. -/
@[simp, grind =]
theorem levelSetDiracMeasure_apply (U : Set E) (F : E → ℝ) {s : Set E} (hs : MeasurableSet s) :
    levelSetDiracMeasure U F s =
      ∫⁻ x in s, ENNReal.ofReal (‖gradient F x‖⁻¹)
        ∂(μHE[Module.finrank ℝ E - 1].restrict (U ∩ F ⁻¹' {0})) :=
  withDensity_apply _ hs

/-- Distributional pullback evaluation `⟨δ(F), φ⟩_U = ∫_{U ∩ F⁻¹{0}} ‖∇ F‖⁻¹ • φ dμHE[n - 1]`. -/
def pullbackDiracEval [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (F : E → ℝ) (φ : E → G) : G :=
  ∫ x in U ∩ F ⁻¹' {0}, (‖gradient F x‖⁻¹) • φ x ∂μHE[Module.finrank ℝ E - 1]

/-- Definitional unfolding of `Distribution.pullbackDiracEval`. -/
theorem pullbackDiracEval_def [NormedAddCommGroup G] [NormedSpace ℝ G] :
    pullbackDiracEval (E := E) (G := G) = fun U F φ ↦
      ∫ x in U ∩ F ⁻¹' {0}, (‖gradient F x‖⁻¹) • φ x ∂μHE[Module.finrank ℝ E - 1] := by rfl

/-- Evaluation formula for `Distribution.pullbackDiracEval`. -/
@[grind =]
theorem pullbackDiracEval_apply [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (F : E → ℝ) (φ : E → G) :
    pullbackDiracEval U F φ =
      ∫ x in U ∩ F ⁻¹' {0}, (‖gradient F x‖⁻¹) • φ x ∂μHE[Module.finrank ℝ E - 1] := by rfl

/-- Scalar form of `Distribution.pullbackDiracEval`. -/
theorem pullbackDiracEval_real (U : Set E) (F : E → ℝ) (φ : E → ℝ) :
    pullbackDiracEval U F φ =
      ∫ x in U ∩ F ⁻¹' {0}, φ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1] := by
  simp only [pullbackDiracEval_apply, smul_eq_mul, inv_mul_eq_div]

/-- `pullbackDiracEval` vanishes on the zero test function. -/
theorem pullbackDiracEval_zero [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (F : E → ℝ) : pullbackDiracEval U F (fun _ ↦ (0 : G)) = 0 := by
  simp [pullbackDiracEval_apply]

/-- `pullbackDiracEval` commutes with negation. -/
theorem pullbackDiracEval_neg [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (F : E → ℝ) (φ : E → G) :
    pullbackDiracEval U F (fun x ↦ -φ x) = -pullbackDiracEval U F φ := by
  simp only [pullbackDiracEval_apply, smul_neg, integral_neg]

/-- `pullbackDiracEval` commutes with scalar multiplication. -/
theorem pullbackDiracEval_smul [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (F : E → ℝ) (c : ℝ) (φ : E → G) :
    pullbackDiracEval U F (fun x ↦ c • φ x) = c • pullbackDiracEval U F φ := by
  simp only [pullbackDiracEval_apply]; rw [← integral_smul]
  congr 1 with x; rw [smul_comm]

/-- `pullbackDiracEval` is additive under integrability of the weighted integrands. -/
theorem pullbackDiracEval_add [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {F : E → ℝ} {φ ψ : E → G}
    (hφ : IntegrableOn (fun x ↦ (‖gradient F x‖⁻¹) • φ x) (U ∩ F ⁻¹' {0})
      μHE[Module.finrank ℝ E - 1])
    (hψ : IntegrableOn (fun x ↦ (‖gradient F x‖⁻¹) • ψ x) (U ∩ F ⁻¹' {0})
      μHE[Module.finrank ℝ E - 1]) :
    pullbackDiracEval U F (fun x ↦ φ x + ψ x) =
      pullbackDiracEval U F φ + pullbackDiracEval U F ψ := by
  simp only [pullbackDiracEval_apply, smul_add]; exact integral_add hφ hψ

/-- `pullbackDiracEval` is subtractive under integrability of the weighted integrands. -/
theorem pullbackDiracEval_sub [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {F : E → ℝ} {φ ψ : E → G}
    (hφ : IntegrableOn (fun x ↦ (‖gradient F x‖⁻¹) • φ x) (U ∩ F ⁻¹' {0})
      μHE[Module.finrank ℝ E - 1])
    (hψ : IntegrableOn (fun x ↦ (‖gradient F x‖⁻¹) • ψ x) (U ∩ F ⁻¹' {0})
      μHE[Module.finrank ℝ E - 1]) :
    pullbackDiracEval U F (fun x ↦ φ x - ψ x) =
      pullbackDiracEval U F φ - pullbackDiracEval U F ψ := by
  simp only [pullbackDiracEval_apply, smul_sub]; exact integral_sub hφ hψ

/-- Integration against `levelSetDiracMeasure U F` equals `pullbackDiracEval U F`. -/
theorem pullbackDiracEval_eq_integral_levelSetDiracMeasure
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : Set E) (F : E → ℝ) (φ : E → G) :
    pullbackDiracEval U F φ = ∫ x, φ x ∂levelSetDiracMeasure U F := by
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (‖gradient F x‖⁻¹) :=
    ENNReal.measurable_ofReal.comp ((TauCeti.measurable_gradient F).norm.inv)
  have hfin : ∀ᵐ x ∂(μHE[Module.finrank ℝ E - 1].restrict (U ∩ F ⁻¹' {0})),
      ENNReal.ofReal (‖gradient F x‖⁻¹) < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [levelSetDiracMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hfin,
    pullbackDiracEval_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _))])

/-- Lebesgue integral representation of `levelSetDiracMeasure U F` for nonnegative measurable
functions `φ`. -/
theorem lintegral_levelSetDiracMeasure_ofReal
    (U : Set E) (F : E → ℝ) {φ : E → ℝ} (hφ : Measurable φ) :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂levelSetDiracMeasure U F =
      ∫⁻ x in U ∩ F ⁻¹' {0}, ENNReal.ofReal (φ x / ‖gradient F x‖)
        ∂μHE[Module.finrank ℝ E - 1] := by
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (‖gradient F x‖⁻¹) :=
    ENNReal.measurable_ofReal.comp ((TauCeti.measurable_gradient F).norm.inv)
  rw [levelSetDiracMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas hφ.ennreal_ofReal]
  exact lintegral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_eq_div])

end PullbackDefs

section TubeDefs

variable {E : Type*}

/-- The symmetric sublevel tube `{x ∈ U | |F x| < ε}` of half-width `ε`. -/
def sublevelTube (U : Set E) (F : E → ℝ) (ε : ℝ) : Set E := {x ∈ U | |F x| < ε}

/-- Definitional unfolding of `Distribution.sublevelTube`. -/
theorem sublevelTube_def :
    sublevelTube (E := E) = fun U F ε ↦ {x ∈ U | |F x| < ε} := by rfl

/-- Membership characterization for `Distribution.sublevelTube`. -/
@[simp, grind =]
theorem mem_sublevelTube_iff {U : Set E} {F : E → ℝ} {ε : ℝ} {x : E} :
    x ∈ sublevelTube U F ε ↔ x ∈ U ∧ |F x| < ε := by rfl

/-- Weighted sublevel tube `{x ∈ U | |F x| < ε * w x}` with positive scaling weight `w`. -/
def weightedSublevelTube (U : Set E) (F w : E → ℝ) (ε : ℝ) : Set E :=
  {x ∈ U | |F x| < ε * w x}

/-- Definitional unfolding of `Distribution.weightedSublevelTube`. -/
theorem weightedSublevelTube_def :
    weightedSublevelTube (E := E) = fun U F w ε ↦ {x ∈ U | |F x| < ε * w x} := by rfl

/-- Membership characterization for `Distribution.weightedSublevelTube`. -/
@[simp, grind =]
theorem mem_weightedSublevelTube_iff {U : Set E} {F w : E → ℝ} {ε : ℝ} {x : E} :
    x ∈ weightedSublevelTube U F w ε ↔ x ∈ U ∧ |F x| < ε * w x := by rfl

end TubeDefs

/-! ### 3. Exact Coarea Disintegration on Sublevel Tubes -/

section CoareaSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isOpen_inter_preimage_compl_of_continuousOn {V : Set E} {F : E → ℝ}
    (hV : IsOpen V) (hF : ContinuousOn F V) (y : ℝ) :
    IsOpen (V ∩ F ⁻¹' ({y}ᶜ)) :=
  hF.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurableSet_inter_preimage_singleton {V : Set E} {F : E → ℝ}
    (hV : IsOpen V) (hF : ContinuousOn F V) (y : ℝ) :
    MeasurableSet (V ∩ F ⁻¹' {y}) := by
  have heq : V ∩ F ⁻¹' {y} = V \ (V ∩ F ⁻¹' ({y}ᶜ)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_compl_iff]
    exact ⟨fun ⟨hxV, hxy⟩ ↦ ⟨hxV, fun ⟨_, h⟩ ↦ h hxy⟩,
      fun ⟨hxV, h⟩ ↦ ⟨hxV, by_contra fun hxy ↦ h ⟨hxV, hxy⟩⟩⟩
  rw [heq]
  exact hV.measurableSet.diff (isOpen_inter_preimage_compl_of_continuousOn hV hF y).measurableSet

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isOpen_sublevelTube_of_continuousOn {U : Set E} {F : E → ℝ}
    (hU : IsOpen U) (hF : ContinuousOn F U) (ε : ℝ) :
    IsOpen (sublevelTube U F ε) := by
  have heq : sublevelTube U F ε = U ∩ F ⁻¹' Ioo (-ε) ε := by
    ext x
    simp only [mem_sublevelTube_iff, mem_inter_iff, mem_preimage, mem_Ioo, abs_lt]
  rw [heq]
  exact hF.isOpen_inter_preimage hU isOpen_Ioo

private lemma coarea_disintegration_sub {U V : Set E} {F : E → ℝ}
    (hV : IsOpen V) (hVU : V ⊆ U)
    (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0)
    {φ : E → ℝ} (_ : Measurable φ) (hφ_int : IntegrableOn φ U volume) :
    (∀ᵐ y ∂volume, IntegrableOn (fun x ↦ φ x / ‖gradient F x‖) (V ∩ F ⁻¹' {y})
      μHE[Module.finrank ℝ E - 1]) ∧
    Integrable (fun y ↦ ∫ x in V ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
      ∂μHE[Module.finrank ℝ E - 1]) volume ∧
    ∫ x in V, φ x =
      ∫ y, ∫ x in V ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1] := by
  have hV_meas : NullMeasurableSet V volume := hV.measurableSet.nullMeasurableSet
  have hdiff : ∀ x ∈ V, DifferentiableAt ℝ F x := fun x hx ↦ hF_diff x (hVU hx)
  have hsurj : ∀ x ∈ V, Function.Surjective (fderiv ℝ F x) := by
    intro x hx
    refine surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ)
      (f := (fderiv ℝ F x).toLinearMap) ?_
    rw [ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero]
    intro h0
    apply hF_grad x (hVU hx)
    rw [← norm_eq_zero, TauCeti.norm_gradient_eq_norm_fderiv, h0, norm_zero]
  have hadj : ∀ x ∈ V, (fderiv ℝ F x).adjoint.normDet = ‖gradient F x‖ := fun x _ ↦ by
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, ← TauCeti.norm_gradient_eq_norm_fderiv]
  have hJ_eq : ∀ x ∈ V, (fderiv ℝ F x).adjoint.normDet • (φ x / ‖gradient F x‖) = φ x := by
    intro x hx
    rw [smul_eq_mul, hadj x hx, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hF_grad x (hVU hx)))]
  have hJ_int : IntegrableOn (fun x ↦ (fderiv ℝ F x).adjoint.normDet • (φ x / ‖gradient F x‖))
      V volume :=
    (hφ_int.mono_set hVU).congr_fun (fun x hx ↦ (hJ_eq x hx).symm) hV.measurableSet
  have hfib := ae_integrableOn_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    hV_meas hdiff hsurj hJ_int
  have hout := integrable_setIntegral_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    hV_meas hdiff hsurj hJ_int
  have heq := integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber
    hV_meas hdiff hsurj hJ_int
  rw [Module.finrank_self] at hfib hout heq
  exact ⟨hfib, hout, by rw [← setIntegral_congr_fun hV.measurableSet hJ_eq, heq]⟩

/-- **Almost-everywhere fiber integrability.** For open `U`, `F` differentiable on `U` with
nonvanishing gradient on `U`, and measurable `φ` integrable on `U`, `φ / ‖∇ F‖` is
`μHE[dim E - 1]`-integrable on `U ∩ F ⁻¹' {y}` for Lebesgue-almost every `y : ℝ`. -/
theorem ae_integrableOn_levelSet_div_norm_gradient {U : Set E} {F : E → ℝ}
    (hU : IsOpen U) (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn φ U volume) :
    ∀ᵐ y ∂volume, IntegrableOn (fun x ↦ φ x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
      μHE[Module.finrank ℝ E - 1] :=
  (coarea_disintegration_sub hU Subset.rfl hF_diff hF_grad hφ_meas hφ_int).1

/-- The level-set integral `y ↦ ∫_{U ∩ F⁻¹{y}} φ / ‖∇ F‖ dμHE[n - 1]` is integrable on `ℝ`. -/
theorem integrable_levelSet_integral_div_norm_gradient {U : Set E} {F : E → ℝ}
    (hU : IsOpen U) (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn φ U volume) :
    Integrable (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
      ∂μHE[Module.finrank ℝ E - 1]) volume :=
  (coarea_disintegration_sub hU Subset.rfl hF_diff hF_grad hφ_meas hφ_int).2.1

/-- **Exact coarea disintegration on a sublevel tube.** For every `ε > 0`,
`∫ x in sublevelTube U F ε, φ x` equals
`∫ y in Set.Ioo (-ε) ε, ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖∇ F x‖ ∂μHE[n - 1]`. -/
theorem sublevelTube_integral_eq {U : Set E} {F : E → ℝ}
    (hU : IsOpen U) (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn φ U volume) {ε : ℝ} (_hε : 0 < ε) :
    ∫ x in sublevelTube U F ε, φ x =
      ∫ y in Set.Ioo (-ε) ε, ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
        ∂μHE[Module.finrank ℝ E - 1] := by
  have hF_cont : ContinuousOn F U := fun x hx ↦ (hF_diff x hx).continuousAt.continuousWithinAt
  have hV_open : IsOpen (sublevelTube U F ε) := isOpen_sublevelTube_of_continuousOn hU hF_cont ε
  have hV_sub : sublevelTube U F ε ⊆ U := sep_subset _ _
  have hco := (coarea_disintegration_sub hV_open hV_sub hF_diff hF_grad hφ_meas hφ_int).2.2
  rw [hco]
  have heq : (fun y : ℝ ↦ ∫ x in sublevelTube U F ε ∩ F ⁻¹' {y},
        φ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1]) =
      (Set.Ioo (-ε) ε).indicator (fun y ↦ ∫ x in U ∩ F ⁻¹' {y},
        φ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1]) := by
    ext y
    by_cases hy : y ∈ Set.Ioo (-ε) ε
    · rw [Set.indicator_of_mem hy]
      congr 2
      ext x
      simp only [mem_inter_iff, mem_sublevelTube_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨⟨hxU, _⟩, hxy⟩ ↦ ⟨hxU, hxy⟩, fun ⟨hxU, hxy⟩ ↦ ⟨⟨hxU, hxy ▸ abs_lt.mpr hy⟩, hxy⟩⟩
    · rw [Set.indicator_of_notMem hy]
      have hempty : sublevelTube U F ε ∩ F ⁻¹' {y} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_sublevelTube_iff, mem_preimage, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]
        intro ⟨_, hxlt⟩ hxy
        exact hy (hxy ▸ abs_lt.mp hxlt)
      rw [hempty, setIntegral_empty]
  rw [heq, integral_indicator measurableSet_Ioo]

/-- **Coarea sublevel-tube Dirac limit from level-set continuity at `0`.** If the level-set
integral agrees on a neighborhood of `0` with a function `hTilde` continuous at `0`, then
`(2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φ x → pullbackDiracEval U F φ` as `ε → 0⁺`. -/
theorem tendsto_sublevelTube_average_of_eventuallyEq_continuousAt {U : Set E} {F : E → ℝ}
    (hU : IsOpen U) (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn φ U volume) {hTilde : ℝ → ℝ}
    (hhTilde_cont : ContinuousAt hTilde 0)
    (hhTilde_ev : (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
      ∂μHE[Module.finrank ℝ E - 1]) =ᶠ[𝓝 0] hTilde) :
    Tendsto (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 (pullbackDiracEval U F φ)) := by
  let H : ℝ → ℝ := fun y ↦
    ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1]
  have hH_int : Integrable H volume :=
    integrable_levelSet_integral_div_norm_gradient hU hF_diff hF_grad hφ_meas hφ_int
  have hH_cont : ContinuousAt H 0 := hhTilde_cont.congr hhTilde_ev.symm
  have hsub : ∀ᶠ ε in 𝓝[>] 0, Set.Ioo (-ε) ε ⊆ Metric.closedBall (0 : ℝ) ε :=
    eventually_nhdsWithin_of_forall fun ε _ y hy ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨hy.1.le, hy.2.le⟩
  have hr : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < volume (Set.Ioo (-ε) ε) :=
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hfin : ∀ᶠ ε : ℝ in 𝓝[>] 0, volume (Set.Ioo (-ε) ε) < ⊤ :=
    eventually_nhdsWithin_of_forall fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hint_ev : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn H (Set.Ioo (-ε) ε) :=
    Eventually.of_forall fun _ ↦ hH_int.integrableOn
  have hlim := tendsto_inv_measureReal_smul_setIntegral_of_continuousAt
    hsub hr hpos hfin hH_cont hint_ev
  rw [pullbackDiracEval_real]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    sub_neg_eq_add, ← two_mul, smul_eq_mul,
    sublevelTube_integral_eq hU hF_diff hF_grad hφ_meas hφ_int hε]

/-- Direct form of `tendsto_sublevelTube_average_of_eventuallyEq_continuousAt` assuming continuity
of the level-set integral itself at `0`. -/
theorem tendsto_sublevelTube_average_of_continuousAt {U : Set E} {F : E → ℝ}
    (hU : IsOpen U) (hF_diff : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn φ U volume)
    (hcont : ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
      ∂μHE[Module.finrank ℝ E - 1]) 0) :
    Tendsto (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 (pullbackDiracEval U F φ)) :=
  tendsto_sublevelTube_average_of_eventuallyEq_continuousAt
    hU hF_diff hF_grad hφ_meas hφ_int hcont EventuallyEq.rfl

end CoareaSublevel

/-! ### 4. Unconditional `C¹` Sublevel-Tube Dirac Limits via Local Graph Charts -/

section UnconditionalSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_cutoff_of_isCompact_subset_isOpen {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Set.Icc 0 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨f, hf_sub, hf_one, hf_rng, hf_supp⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun _ : Fin 1 ↦ hU) hK
      fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hKU hx⟩
  exact ⟨f 0, (f 0).continuous, hf_supp 0, hf_sub 0, hf_rng 0,
    fun x hx ↦ by simpa using hf_one hx⟩

variable [MeasurableSpace E] [BorelSpace E]

private lemma chart_dom_conv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {g : ℝ → V → ℝ} {B C : Set V} {δ₀ δ M : ℝ} {H : ℝ → ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀) (hB_open : IsOpen B)
    (hcomp_cont : ContinuousOn (fun p : ℝ × V ↦ g p.1 p.2) (Set.Ioo (-δ₀) δ₀ ×ˢ B))
    (hbound : ∀ y ∈ Set.Icc (-δ) δ, ∀ v ∈ B, ‖g y v‖ ≤ C.indicator (fun _ ↦ M) v)
    (hbound_int : IntegrableOn (C.indicator fun _ ↦ M) B volume)
    (h_eq : ∀ y ∈ Set.Ioo (-δ) δ, H y = ∫ v in B, g y v) : ContinuousAt H 0 := by
  have hIoo : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos
  have h_tend := tendsto_integral_filter_of_dominated_convergence (F := g)
    (C.indicator fun _ ↦ M)
    (by filter_upwards [hIoo] with y hy
        exact (hcomp_cont.comp ((continuousOn_const (c := y)).prodMk continuousOn_id)
          fun v hv ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hv⟩).aestronglyMeasurable
          hB_open.measurableSet)
    (by filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with y hy
        filter_upwards [ae_restrict_mem hB_open.measurableSet] with v hv
        exact hbound y hy v hv)
    hbound_int
    (by filter_upwards [ae_restrict_mem hB_open.measurableSet] with v hv
        exact (hcomp_cont.continuousAt ((isOpen_Ioo.prod hB_open).mem_nhds
          ⟨⟨neg_lt_zero.mpr (hδ_pos.trans hδ_lt), hδ_pos.trans hδ_lt⟩, hv⟩)).comp
          (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ v) 0)))
  rw [ContinuousAt, h_eq 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩]
  exact h_tend.congr' (by filter_upwards [hIoo] with y hy; exact (h_eq y hy).symm)

private lemma chart_pos_of_pos_at {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {g0 : V → ℝ} {B : Set V} {v₀ : V} (hB_open : IsOpen B) (hv₀ : v₀ ∈ B)
    (hg0_cont : ContinuousOn g0 B) (hg0_int : IntegrableOn g0 B volume)
    (hg0_nonneg : ∀ v ∈ B, 0 ≤ g0 v) (hg0_pos : 0 < g0 v₀) : 0 < ∫ v in B, g0 v := by
  let c : ℝ := g0 v₀ / 2
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hB_open.mem_nhds hv₀) ((hg0_cont.continuousAt
      (hB_open.mem_nhds hv₀)).preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hg0_pos))))
  have hr'_sub_B : Metric.ball v₀ r' ⊆ B := hr'_sub.trans Set.inter_subset_left
  have hmono1 : ∫ v in Metric.ball v₀ r', g0 v ≤ ∫ v in B, g0 v :=
    setIntegral_mono_set hg0_int (by
      filter_upwards [ae_restrict_mem hB_open.measurableSet] with v hv; exact hg0_nonneg v hv)
      hr'_sub_B.eventuallySubset
  have hmono2 : ∫ _ in Metric.ball v₀ r', c ≤ ∫ v in Metric.ball v₀ r', g0 v :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hg0_int.mono_set hr'_sub_B) Metric.isOpen_ball.measurableSet fun v hv ↦ (hr'_sub hv).2.le
  have hball_pos : 0 < volume.real (Metric.ball v₀ r') * c :=
    mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume v₀ hr'_pos).ne'
      measure_ball_lt_top.ne) (half_pos hg0_pos)
  rw [setIntegral_const, smul_eq_mul] at hmono2
  exact hball_pos.trans_le (hmono2.trans hmono1)

omit [MeasurableSpace E] [BorelSpace E] in
private def chartSliceIntegrand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F ψ : E → ℝ) (Φ₀ : WithLp 2 (ℝ × V) ≃ₗᵢ[ℝ] E) (γ : ℝ → V → ℝ) (y : ℝ) (v : V) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ (γ y) v‖ ^ 2) *
    (ψ (Φ₀ (TauCeti.normalGraphEmbedding (γ y) v)) /
      ‖gradient F (Φ₀ (TauCeti.normalGraphEmbedding (γ y) v))‖)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma chartSliceIntegrand_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F ψ : E → ℝ) (Φ₀ : WithLp 2 (ℝ × V) ≃ₗᵢ[ℝ] E) (γ : ℝ → V → ℝ) (y : ℝ) (v : V) :
    chartSliceIntegrand F ψ Φ₀ γ y v =
      Real.sqrt (1 + ‖fderiv ℝ (γ y) v‖ ^ 2) •
        ((fun x ↦ ψ x / ‖gradient F x‖) ∘ Φ₀.toIsometryEquiv)
          (TauCeti.normalGraphEmbedding (γ y) v) := by
  simp only [chartSliceIntegrand, Function.comp_apply, LinearIsometryEquiv.coe_toIsometryEquiv,
    smul_eq_mul]

open TauCeti in
private lemma chart_slice_integral_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {U W : Set E} {F ψ : E → ℝ} {B : Set V} {δ₀ : ℝ}
    (hU : IsOpen U) (hW_open : IsOpen W) (hW_sub_U : W ⊆ U)
    (hF_cont : ContinuousOn F U) (hB_open : IsOpen B)
    (hdimV : Module.finrank ℝ V = Module.finrank ℝ E - 1)
    (Φ₀ : WithLp 2 (ℝ × V) ≃ₗᵢ[ℝ] E) (γ : ℝ → V → ℝ)
    (hγ_fderiv : ∀ y ∈ Set.Ioo (-δ₀) δ₀, ∀ v ∈ B, DifferentiableAt ℝ (γ y) v)
    (hfiber_eq : ∀ y ∈ Set.Ioo (-δ₀) δ₀,
      W ∩ F ⁻¹' {y} = Φ₀ '' (normalGraphEmbedding (γ y) '' B))
    (hψ_sub : tsupport ψ ⊆ W) {y : ℝ} (hy0 : y ∈ Set.Ioo (-δ₀) δ₀)
    (hg_int : IntegrableOn (chartSliceIntegrand F ψ Φ₀ γ y) B volume) :
    IntegrableOn (fun x ↦ ψ x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
      μHE[Module.finrank ℝ E - 1] ∧
    ∫ x in U ∩ F ⁻¹' {y}, ψ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1] =
      ∫ v in B, chartSliceIntegrand F ψ Φ₀ γ y v := by
  let f : E → ℝ := fun x ↦ ψ x / ‖gradient F x‖
  have hcoe : (Φ₀.toIsometryEquiv : WithLp 2 (ℝ × V) → E) = Φ₀ := rfl
  have hmp := Φ₀.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (Module.finrank ℝ V)
  have hemb : MeasurableEmbedding Φ₀.toIsometryEquiv :=
    Φ₀.toIsometryEquiv.toHomeomorph.measurableEmbedding
  have hgraph_int : IntegrableOn (f ∘ Φ₀.toIsometryEquiv)
      (normalGraphEmbedding (γ y) '' B) μHE[Module.finrank ℝ V] := by
    refine
      (integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
        (g := f ∘ Φ₀.toIsometryEquiv) hB_open.measurableSet (hγ_fderiv y hy0)).mpr ?_
    exact hg_int.congr_fun (fun v _ ↦ chartSliceIntegrand_eq F ψ Φ₀ γ y v) hB_open.measurableSet
  have hW_int : IntegrableOn f (W ∩ F ⁻¹' {y}) μHE[Module.finrank ℝ E - 1] := by
    rw [← hdimV, hfiber_eq y hy0, ← hcoe]; exact (hmp.integrableOn_image hemb).mpr hgraph_int
  have hU_meas := measurableSet_inter_preimage_singleton hU hF_cont y
  have hW_meas := measurableSet_inter_preimage_singleton hW_open (hF_cont.mono hW_sub_U) y
  have hsub : W ∩ F ⁻¹' {y} ⊆ U ∩ F ⁻¹' {y} := Set.inter_subset_inter_left _ hW_sub_U
  have hsdiff_zero : ∀ x ∈ (U ∩ F ⁻¹' {y}) \ (W ∩ F ⁻¹' {y}), f x = 0 := by
    rintro x ⟨⟨_, hxy⟩, hxW⟩
    simp [f, image_eq_zero_of_notMem_tsupport fun h ↦ hxW ⟨hψ_sub h, hxy⟩]
  have hU_int : IntegrableOn f (U ∩ F ⁻¹' {y}) μHE[Module.finrank ℝ E - 1] := by
    have hdiff_int : IntegrableOn f ((U ∩ F ⁻¹' {y}) \ (W ∩ F ⁻¹' {y}))
        μHE[Module.finrank ℝ E - 1] :=
      integrableOn_zero.congr_fun (fun x hx ↦ (hsdiff_zero x hx).symm) (hU_meas.diff hW_meas)
    rw [← Set.sdiff_union_of_subset hsub]
    exact hdiff_int.union hW_int
  refine ⟨hU_int, ?_⟩
  have h1 : ∫ x in U ∩ F ⁻¹' {y}, f x ∂μHE[Module.finrank ℝ E - 1] =
      ∫ x in W ∩ F ⁻¹' {y}, f x ∂μHE[Module.finrank ℝ E - 1] :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := μHE[Module.finrank ℝ E - 1])
      hU_meas.nullMeasurableSet hsub (Eventually.of_forall hsdiff_zero)
  rw [h1, ← hdimV, hfiber_eq y hy0, ← hcoe, hmp.setIntegral_image_emb hemb,
    integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      hB_open.measurableSet (hγ_fderiv y hy0)]
  exact setIntegral_congr_fun hB_open.measurableSet
    fun v _ ↦ (chartSliceIntegrand_eq F ψ Φ₀ γ y v).symm

private lemma chart_fiber_eval_and_limit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {U W : Set E} {F : E → ℝ} {x₀ : E} {v₀ : V} {B : Set V} {δ₀ : ℝ}
    (hU : IsOpen U) (hW_open : IsOpen W) (hW_sub_U : W ⊆ U)
    (hF_cont : ContinuousOn F U) (hgradF_cont : ContinuousOn (gradient F) U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) (hB_open : IsOpen B) (hv₀_mem : v₀ ∈ B)
    (hδ₀_pos : 0 < δ₀) (hdimV : Module.finrank ℝ V = Module.finrank ℝ E - 1)
    (Φ₀ : WithLp 2 (ℝ × V) ≃ₗᵢ[ℝ] E) (γ : ℝ → V → ℝ)
    (hγ_fderiv : ∀ y ∈ Set.Ioo (-δ₀) δ₀, ∀ v ∈ B, DifferentiableAt ℝ (γ y) v)
    (hfd_cont : ContinuousOn (fun p : ℝ × V ↦ fderiv ℝ (γ p.1) p.2) (Set.Ioo (-δ₀) δ₀ ×ˢ B))
    (hpt_cont : ContinuousOn (fun p : ℝ × V ↦ Φ₀ (TauCeti.normalGraphEmbedding (γ p.1) p.2))
      (Set.Ioo (-δ₀) δ₀ ×ˢ B))
    (hpt_maps : Set.MapsTo (fun p : ℝ × V ↦ Φ₀ (TauCeti.normalGraphEmbedding (γ p.1) p.2))
      (Set.Ioo (-δ₀) δ₀ ×ˢ B) U)
    (hfiber_eq : ∀ y ∈ Set.Ioo (-δ₀) δ₀,
      W ∩ F ⁻¹' {y} = Φ₀ '' (TauCeti.normalGraphEmbedding (γ y) '' B))
    (hproj_mem : ∀ x ∈ W, (Φ₀.symm x).snd ∈ B)
    (hpt0 : Φ₀ (TauCeti.normalGraphEmbedding (γ 0) v₀) = x₀)
    (hx₀U : x₀ ∈ U) :
    ∀ {ψ : E → ℝ}, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      (∃ δ > 0, ∀ y ∈ Set.Ioo (-δ) δ,
        IntegrableOn (fun x ↦ ψ x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
          μHE[Module.finrank ℝ E - 1]) ∧
      ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, ψ x / ‖gradient F x‖
        ∂μHE[Module.finrank ℝ E - 1]) 0 ∧
      ((∀ x, 0 ≤ ψ x) → 0 < ψ x₀ →
        0 < ∫ x in U ∩ F ⁻¹' {0}, ψ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1]) := by
  intro ψ hψ_cont hψ_supp hψ_sub
  let C : Set V := (fun x ↦ (Φ₀.symm x).snd) '' tsupport ψ
  have hC_compact : IsCompact C :=
    hψ_supp.image ((WithLp.sndL 2 ℝ ℝ V).continuous.comp Φ₀.symm.continuous)
  have hC_sub_B : C ⊆ B := by rintro v ⟨x, hx, rfl⟩; exact hproj_mem x (hψ_sub hx)
  suffices hmain : ∀ (g : ℝ → V → ℝ),
      (∀ y ∈ Set.Ioo (-δ₀) δ₀, ∀ v ∈ B, v ∉ C → g y v = 0) →
      ContinuousOn (fun p : ℝ × V ↦ g p.1 p.2) (Set.Ioo (-δ₀) δ₀ ×ˢ B) →
      (∀ y ∈ Set.Ioo (-δ₀) δ₀, IntegrableOn (g y) B volume →
        IntegrableOn (fun x ↦ ψ x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
          μHE[Module.finrank ℝ E - 1] ∧
        ∫ x in U ∩ F ⁻¹' {y}, ψ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1] =
          ∫ v in B, g y v) →
      ((∀ x, 0 ≤ ψ x) → ∀ v ∈ B, 0 ≤ g 0 v) → (0 < ψ x₀ → 0 < g 0 v₀) →
      (∃ δ > 0, ∀ y ∈ Set.Ioo (-δ) δ,
        IntegrableOn (fun x ↦ ψ x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
          μHE[Module.finrank ℝ E - 1]) ∧
      ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, ψ x / ‖gradient F x‖
        ∂μHE[Module.finrank ℝ E - 1]) 0 ∧
      ((∀ x, 0 ≤ ψ x) → 0 < ψ x₀ →
        0 < ∫ x in U ∩ F ⁻¹' {0}, ψ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1]) by
    refine hmain (chartSliceIntegrand F ψ Φ₀ γ) ?_ ?_
      (fun y hy hg_int ↦ chart_slice_integral_eq hU hW_open hW_sub_U hF_cont hB_open hdimV Φ₀ γ
        hγ_fderiv hfiber_eq hψ_sub hy hg_int) ?_ ?_
    · intro y _ v _ hvC
      have hnot : Φ₀ (TauCeti.normalGraphEmbedding (γ y) v) ∉ tsupport ψ := fun hx ↦
        hvC ⟨_, hx, by dsimp only; rw [Φ₀.symm_apply_apply, TauCeti.normalGraphEmbedding_snd]⟩
      simp [chartSliceIntegrand, image_eq_zero_of_notMem_tsupport hnot]
    · exact ((continuousOn_const.add (hfd_cont.norm.pow 2)).sqrt.mul
        ((hψ_cont.continuousOn.div hgradF_cont.norm fun x hx ↦
          norm_ne_zero_iff.mpr (hF_grad x hx)).comp hpt_cont hpt_maps)).congr fun _ _ ↦ rfl
    · intro hψ_nn v _
      exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (hψ_nn _) (norm_nonneg _))
    · intro hψ_pos
      dsimp only [chartSliceIntegrand]; rw [hpt0]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity))
        (div_pos hψ_pos (norm_pos_iff.mpr (hF_grad x₀ hx₀U)))
  intro g hg_zero_outside hcomp_cont hslice hg0_nn hg0_pos
  let δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hIcc_sub : Set.Icc (-δ) δ ⊆ Set.Ioo (-δ₀) δ₀ := fun _ hy ↦ by
    dsimp only [δ] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hC_compact).bddAbove_image
    (hcomp_cont.mono (Set.prod_mono hIcc_sub hC_sub_B)).norm
  let M : ℝ := max M₀ 0
  have hbound : ∀ y ∈ Set.Icc (-δ) δ, ∀ v ∈ B, ‖g y v‖ ≤ C.indicator (fun _ ↦ M) v := by
    intro y hy v hv
    by_cases hvC : v ∈ C
    · rw [Set.indicator_of_mem hvC]
      exact (hM₀ ⟨(y, v), Set.mk_mem_prod hy hvC, rfl⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hvC, hg_zero_outside y (hIcc_sub hy) v hv hvC, norm_zero]
  have hbound_int : IntegrableOn (C.indicator fun _ ↦ M) B volume :=
    ((integrable_indicator_iff hC_compact.measurableSet).mpr
      (integrableOn_const hC_compact.measure_lt_top.ne)).integrableOn
  have h_eq_and_int : ∀ y ∈ Set.Ioo (-δ) δ,
      IntegrableOn (fun x ↦ ψ x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
        μHE[Module.finrank ℝ E - 1] ∧
      ∫ x in U ∩ F ⁻¹' {y}, ψ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1] =
        ∫ v in B, g y v := fun y hy ↦ by
    have hyIcc : y ∈ Set.Icc (-δ) δ := ⟨hy.1.le, hy.2.le⟩
    have hg_int : IntegrableOn (g y) B volume :=
      hbound_int.mono' ((hcomp_cont.comp ((continuousOn_const (c := y)).prodMk continuousOn_id)
        fun v hv ↦ ⟨hIcc_sub hyIcc, hv⟩).aestronglyMeasurable hB_open.measurableSet)
        (by filter_upwards [ae_restrict_mem hB_open.measurableSet] with v hv
            exact hbound y hyIcc v hv)
    exact hslice y (hIcc_sub hyIcc) hg_int
  refine ⟨⟨δ, hδ_pos, fun y hy ↦ (h_eq_and_int y hy).1⟩,
    chart_dom_conv (g := g)
      (H := fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, ψ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1])
      hδ_pos (half_lt_self hδ₀_pos) hB_open hcomp_cont hbound hbound_int
      (fun y hy ↦ (h_eq_and_int y hy).2), fun hψ_nn hψ_pos ↦ ?_⟩
  rw [(h_eq_and_int 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩).2]
  have hg0_cont : ContinuousOn (g 0) B :=
    hcomp_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      fun v hv ↦ ⟨⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩, hv⟩
  have hg0_int : IntegrableOn (g 0) B volume :=
    hbound_int.mono' (hg0_cont.aestronglyMeasurable hB_open.measurableSet)
      (by filter_upwards [ae_restrict_mem hB_open.measurableSet] with v hv
          exact hbound 0 ⟨neg_nonpos_of_nonneg hδ_pos.le, hδ_pos.le⟩ v hv)
  exact chart_pos_of_pos_at hB_open hv₀_mem hg0_cont hg0_int (hg0_nn hψ_nn) (hg0_pos hψ_pos)

private lemma exists_open_nhds_chart_of_contDiffOn
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {x₀ : E} (hx₀U : x₀ ∈ U) (hx₀F : F x₀ = 0) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ∀ {ψ : E → ℝ}, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        (∃ δ > 0, ∀ y ∈ Set.Ioo (-δ) δ,
          IntegrableOn (fun x ↦ ψ x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
            μHE[Module.finrank ℝ E - 1]) ∧
        ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, ψ x / ‖gradient F x‖
          ∂μHE[Module.finrank ℝ E - 1]) 0 ∧
        ((∀ x, 0 ≤ ψ x) → 0 < ψ x₀ →
          0 < ∫ x in U ∩ F ⁻¹' {0}, ψ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1]) := by
  have hg_ne : gradient F x₀ ≠ 0 := hF_grad x₀ hx₀U
  let α : ℝ := ‖gradient F x₀‖
  have hα : 0 < α := norm_pos_iff.mpr hg_ne
  let e : E := α⁻¹ • gradient F x₀
  have he : ‖e‖ = 1 := norm_smul_inv_norm hg_ne
  let V := (ℝ ∙ e)ᗮ
  have hdimV : Module.finrank ℝ V = Module.finrank ℝ E - 1 := by
    have hadd := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (fun h ↦ by simp [h] at he)] at hadd
    exact Nat.eq_sub_of_add_eq' hadd
  let Φ₀ : WithLp 2 (ℝ × V) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ V).trans (TauCeti.orthogonalLineIsometry e he)
  have hΦ₀_apply : ∀ (t : ℝ) (v : V), Φ₀ (WithLp.toLp 2 (t, v)) = (v : E) + t • e := fun t v ↦ by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.withLpProdComm_apply]
    exact TauCeti.orthogonalLineIsometry_apply e he v t
  let toLpEquiv : (ℝ × V) ≃L[ℝ] WithLp 2 (ℝ × V) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm
  let G : WithLp 2 (ℝ × V) → WithLp 2 (ℝ × V) := fun p ↦ WithLp.toLp 2 (F (Φ₀ p), p.snd)
  have hG_cd : ContDiffOn ℝ 1 G (Φ₀ ⁻¹' U) :=
    toLpEquiv.contDiff.contDiffOn.comp
      ((hF.comp Φ₀.toContinuousLinearEquiv.contDiff.contDiffOn fun _ hx ↦ hx).prodMk
        (WithLp.sndL 2 ℝ ℝ V).contDiff.contDiffOn)
      (Set.mapsTo_univ _ _)
  let p₀ : WithLp 2 (ℝ × V) := Φ₀.symm x₀
  have hp₀_x : Φ₀ p₀ = x₀ := Φ₀.apply_symm_apply x₀
  let L_eq : WithLp 2 (ℝ × V) ≃L[ℝ] WithLp 2 (ℝ × V) :=
    { toFun := fun p ↦ WithLp.toLp 2 (α * p.fst, p.snd)
      invFun := fun p ↦ WithLp.toLp 2 (α⁻¹ * p.fst, p.snd)
      left_inv := fun p ↦ WithLp.ofLp_injective _ (Prod.ext (inv_mul_cancel_left₀ hα.ne' _) rfl)
      right_inv := fun p ↦ WithLp.ofLp_injective _ (Prod.ext (mul_inv_cancel_left₀ hα.ne' _) rfl)
      map_add' := fun p q ↦ WithLp.ofLp_injective _ (Prod.ext (mul_add _ _ _) rfl)
      map_smul' := fun c p ↦ WithLp.ofLp_injective _ (Prod.ext (by simp [mul_left_comm]) rfl)
      continuous_toFun := toLpEquiv.continuous.comp
        ((continuous_const.mul (WithLp.fstL 2 ℝ ℝ V).continuous).prodMk
          (WithLp.sndL 2 ℝ ℝ V).continuous)
      continuous_invFun := toLpEquiv.continuous.comp
        ((continuous_const.mul (WithLp.fstL 2 ℝ ℝ V).continuous).prodMk
          (WithLp.sndL 2 ℝ ℝ V).continuous) }
  have hL_eq : (L_eq : WithLp 2 (ℝ × V) →L[ℝ] WithLp 2 (ℝ × V)) = fderiv ℝ G p₀ := by
    have hfd0 : HasFDerivAt F (fderiv ℝ F x₀) (Φ₀ p₀) :=
      hp₀_x.symm ▸ ((hF.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hx₀U)).hasFDerivAt
    have h1 := hfd0.comp p₀ Φ₀.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hG_fd : fderiv ℝ G p₀ = toLpEquiv.toContinuousLinearMap ∘L
        ((fderiv ℝ F x₀ ∘L Φ₀.toContinuousLinearEquiv.toContinuousLinearMap).prod
          (WithLp.sndL 2 ℝ ℝ V)) :=
      (toLpEquiv.toContinuousLinearMap.hasFDerivAt.comp p₀
        (h1.prodMk (WithLp.sndL 2 ℝ ℝ V).hasFDerivAt)).fderiv
    refine ContinuousLinearMap.ext fun q ↦ WithLp.ofLp_injective _ (by
      rw [hG_fd]; refine Prod.ext ?_ rfl
      have hq_def : WithLp.toLp 2 (q.fst, q.snd) = q := WithLp.ofLp_injective _ rfl
      have hq_eq : Φ₀ q = (q.snd : E) + q.fst • e := hq_def ▸ hΦ₀_apply q.fst q.snd
      have horth : ⟪e, (q.snd : E)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.snd.property
      have hgrad_eq : gradient F x₀ = α • e := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      have hfd : fderiv ℝ F x₀ (Φ₀ q) = α * q.fst := by
        rw [← inner_gradient_left, hq_eq, inner_add_right, hgrad_eq, real_inner_smul_left, horth,
          mul_zero, zero_add, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      change α * q.fst = (fderiv ℝ F x₀) (Φ₀ q); exact hfd.symm)
  obtain ⟨Θ, hΘ_fun, hp₀_src, hΘ_sub, hΘ_inv_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hG_cd (hU.preimage Φ₀.continuous)
      (by simpa [p₀] using hx₀U) le_rfl hL_eq
  let v₀ : V := p₀.snd
  have hGp₀ : Θ p₀ = WithLp.toLp 2 ((0 : ℝ), v₀) :=
    WithLp.ofLp_injective _ (by rw [hΘ_fun]; exact Prod.ext (by simp [G, hp₀_x, hx₀F]) rfl)
  have hnhds : (fun p : ℝ × V ↦ WithLp.toLp 2 (p.1, p.2)) ⁻¹' Θ.target ∈ 𝓝 ((0 : ℝ), v₀) := by
    refine (Θ.open_target.preimage toLpEquiv.continuous).mem_nhds ?_
    change WithLp.toLp 2 ((0 : ℝ), v₀) ∈ Θ.target; rw [← hGp₀]; exact Θ.map_source hp₀_src
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub_box⟩ := hnhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs₂
  let B : Set V := Metric.ball v₀ r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hv₀_mem : v₀ ∈ B := Metric.mem_ball_self hr_pos
  have hbox_tgt : ∀ y ∈ Set.Ioo (-δ₀) δ₀, ∀ v ∈ B, WithLp.toLp 2 (y, v) ∈ Θ.target :=
    fun y hy v hv ↦ hsub_box (Set.mk_mem_prod
      (hδ₀_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hy)) (hr_sub hv))
  let Box : Set (WithLp 2 (ℝ × V)) := {q | q.fst ∈ Set.Ioo (-δ₀) δ₀ ∧ q.snd ∈ B}
  have hBox_open : IsOpen Box :=
    (isOpen_Ioo.preimage (WithLp.fstL 2 ℝ ℝ V).continuous).inter
      (hB_open.preimage (WithLp.sndL 2 ℝ ℝ V).continuous)
  let W : Set E := Φ₀ '' (Θ.source ∩ Θ ⁻¹' Box)
  have hW_open : IsOpen W :=
    Φ₀.toHomeomorph.isOpenMap _ (Θ.continuousOn.isOpen_inter_preimage Θ.open_source hBox_open)
  have hW_sub_U : W ⊆ U := by rintro x ⟨p, hp, rfl⟩; exact hΘ_sub hp.1
  let γ : ℝ → V → ℝ := fun y v ↦ (Θ.symm (WithLp.toLp 2 (y, v))).fst
  have hΘ_symm_eq : ∀ y ∈ Set.Ioo (-δ₀) δ₀, ∀ v ∈ B,
      Θ.symm (WithLp.toLp 2 (y, v)) = TauCeti.normalGraphEmbedding (γ y) v := fun y hy v hv ↦ by
    have h2 := congrArg WithLp.snd (Θ.right_inv (hbox_tgt y hy v hv))
    have hΘ2 : (Θ (Θ.symm (WithLp.toLp 2 (y, v)))).snd =
        (Θ.symm (WithLp.toLp 2 (y, v))).snd := by rw [hΘ_fun]; rfl
    rw [hΘ2] at h2
    exact WithLp.ofLp_injective _ (Prod.ext (TauCeti.normalGraphEmbedding_fst (γ y) v).symm
      (h2.trans (TauCeti.normalGraphEmbedding_snd (γ y) v).symm))
  have hfiber_eq : ∀ y ∈ Set.Ioo (-δ₀) δ₀,
      W ∩ F ⁻¹' {y} = Φ₀ '' (TauCeti.normalGraphEmbedding (γ y) '' B) := fun y hy ↦ by
    ext x; constructor
    · rintro ⟨⟨p, hp, rfl⟩, hFy⟩
      have hqp : Θ p = WithLp.toLp 2 (y, p.snd) :=
        WithLp.ofLp_injective _ (by rw [hΘ_fun]; exact Prod.ext (by simpa [G] using hFy) rfl)
      have hp_box : WithLp.toLp 2 (y, p.snd) ∈ Box := hqp ▸ hp.2
      refine ⟨TauCeti.normalGraphEmbedding (γ y) p.snd, ⟨p.snd, hp_box.2, rfl⟩, ?_⟩
      congr 1; rw [← hΘ_symm_eq y hy p.snd hp_box.2, ← hqp, Θ.left_inv hp.1]
    · rintro ⟨q, ⟨v, hv, rfl⟩, rfl⟩
      have htgt := hbox_tgt y hy v hv; have hrt := Θ.right_inv htgt
      rw [← hΘ_symm_eq y hy v hv]
      refine ⟨⟨Θ.symm (WithLp.toLp 2 (y, v)), ⟨Θ.map_target htgt, ?_⟩, rfl⟩, ?_⟩
      · rw [Set.mem_preimage, hrt]; exact ⟨hy, hv⟩
      · have h1 := congrArg WithLp.fst hrt; rw [hΘ_fun] at h1; simpa [G] using h1
  let J₀ : V →L[ℝ] WithLp 2 (ℝ × V) :=
    toLpEquiv.toContinuousLinearMap ∘L ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V))
  have hγ_fderiv : ∀ y ∈ Set.Ioo (-δ₀) δ₀, ∀ v ∈ B,
      HasFDerivAt (γ y) ((WithLp.fstL 2 ℝ ℝ V) ∘L
        fderiv ℝ Θ.symm (WithLp.toLp 2 (y, v)) ∘L J₀) v := fun y hy v hv ↦
    (WithLp.fstL 2 ℝ ℝ V).hasFDerivAt.comp v
      (((hΘ_inv_cd.differentiableOn one_ne_zero).differentiableAt
        (Θ.open_target.mem_nhds (hbox_tgt y hy v hv))).hasFDerivAt.comp v
        (toLpEquiv.toContinuousLinearMap.hasFDerivAt.comp v
          ((hasFDerivAt_const y v).prodMk (hasFDerivAt_id v))))
  have hmap_target : Set.MapsTo (fun p : ℝ × V ↦ WithLp.toLp 2 (p.1, p.2))
      (Set.Ioo (-δ₀) δ₀ ×ˢ B) Θ.target := fun p hp ↦ hbox_tgt p.1 hp.1 p.2 hp.2
  have hfd_cont : ContinuousOn (fun p : ℝ × V ↦ fderiv ℝ (γ p.1) p.2)
      (Set.Ioo (-δ₀) δ₀ ×ˢ B) :=
    (continuousOn_const.clm_comp (((hΘ_inv_cd.continuousOn_fderiv_of_isOpen
      Θ.open_target le_rfl).comp toLpEquiv.continuous.continuousOn hmap_target).clm_comp
        continuousOn_const)).congr fun p hp ↦ (hγ_fderiv p.1 hp.1 p.2 hp.2).fderiv
  have hpt_cont : ContinuousOn (fun p : ℝ × V ↦ Φ₀ (TauCeti.normalGraphEmbedding (γ p.1) p.2))
      (Set.Ioo (-δ₀) δ₀ ×ˢ B) :=
    (Φ₀.continuous.comp_continuousOn (Θ.continuousOn_symm.comp
      toLpEquiv.continuous.continuousOn hmap_target)).congr fun p hp ↦ by
      dsimp only [Function.comp_apply, toLpEquiv]
      rw [WithLp.prodContinuousLinearEquiv_symm_apply, hΘ_symm_eq p.1 hp.1 p.2 hp.2]
  have hpt_maps : Set.MapsTo (fun p : ℝ × V ↦ Φ₀ (TauCeti.normalGraphEmbedding (γ p.1) p.2))
      (Set.Ioo (-δ₀) δ₀ ×ˢ B) U := fun p hp ↦ by
    dsimp only; rw [← hΘ_symm_eq p.1 hp.1 p.2 hp.2]
    exact hΘ_sub (Θ.map_target (hbox_tgt p.1 hp.1 p.2 hp.2))
  have hproj_mem : ∀ x ∈ W, (Φ₀.symm x).snd ∈ B := by
    rintro x ⟨p, hp, rfl⟩
    have hG_snd : (Θ p).snd = p.snd := by rw [hΘ_fun]; rfl
    simpa [hG_snd] using hp.2.2
  have hpt0 : Φ₀ (TauCeti.normalGraphEmbedding (γ 0) v₀) = x₀ := by
    rw [← hΘ_symm_eq 0 ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩ v₀ hv₀_mem, ← hGp₀,
      Θ.left_inv hp₀_src, hp₀_x]
  refine ⟨W, hW_open, ⟨p₀, ⟨hp₀_src, ?_⟩, hp₀_x⟩, hW_sub_U, ?_⟩
  · rw [Set.mem_preimage, hGp₀]; exact ⟨⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩, hv₀_mem⟩
  · exact chart_fiber_eval_and_limit hU hW_open hW_sub_U hF.continuousOn
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (hF.continuousOn_fderiv_of_isOpen hU le_rfl))
      hF_grad hB_open hv₀_mem hδ₀_pos hdimV Φ₀ γ
      (fun y hy v hv ↦ (hγ_fderiv y hy v hv).differentiableAt)
      hfd_cont hpt_cont hpt_maps hfiber_eq hproj_mem hpt0 hx₀U

private lemma contDiffOn_levelSet_integral_core
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) :
    IntegrableOn (fun x ↦ φ x / ‖gradient F x‖) (U ∩ F ⁻¹' {0}) μHE[Module.finrank ℝ E - 1] ∧
    ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
      ∂μHE[Module.finrank ℝ E - 1]) 0 := by
  classical
  have hF_cont : ContinuousOn F U := hF.continuousOn
  let K : Set E := tsupport φ
  let K₀ : Set E := K ∩ F ⁻¹' {0}
  have hK₀_closed : IsClosed K₀ := closure_subset_iff_isClosed.mp fun x hx ↦ by
    have hxK : x ∈ K := by
      change x ∈ tsupport φ
      rw [← hφ_supp.isClosed.closure_eq]; exact closure_mono Set.inter_subset_left hx
    have _ : (𝓝[K₀] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have ht1 : Tendsto F (𝓝[K₀] x) (𝓝 (F x)) :=
      (hF_cont.continuousAt (hU.mem_nhds (hφ_sub hxK))).tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto F (𝓝[K₀] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦ hy.2.symm)
    exact ⟨hxK, tendsto_nhds_unique ht1 ht0⟩
  have hK₀_compact : IsCompact K₀ := hφ_supp.of_isClosed_subset hK₀_closed Set.inter_subset_left
  choose W hW_open hxW _ hW_prop using fun x : K₀ ↦
    exists_open_nhds_chart_of_contDiffOn hU hF hF_grad (hφ_sub x.property.1) x.property.2
  obtain ⟨t, ht_cov⟩ := hK₀_compact.elim_finite_subcover W hW_open
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  let m : ℕ := t.card
  let e_fin : t ≃ Fin m := t.equivFin
  let chartIdx : Fin m → K₀ := fun i ↦ (e_fin.symm i).val
  let s : Fin (m + 1) → Set E :=
    Fin.snoc (fun i : Fin m ↦ W (chartIdx i)) (U ∩ F ⁻¹' ({0}ᶜ))
  have hs_open : ∀ i : Fin (m + 1), IsOpen (s i) := Fin.lastCases
    (by simpa [s] using isOpen_inter_preimage_compl_of_continuousOn hU hF_cont 0)
    (fun j ↦ by simpa [s] using hW_open (chartIdx j))
  have hK_cov : K ⊆ ⋃ i : Fin (m + 1), s i := fun x hxK ↦ by
    by_cases hxF : F x = 0
    · obtain ⟨u, hu_mem⟩ := Set.mem_iUnion.mp (ht_cov ⟨hxK, hxF⟩)
      obtain ⟨hu_t, hxu⟩ := Set.mem_iUnion.mp hu_mem
      exact Set.mem_iUnion.mpr ⟨(e_fin ⟨u, hu_t⟩).castSucc, by simpa [s, chartIdx] using hxu⟩
    · exact Set.mem_iUnion.mpr ⟨Fin.last m, by simpa [s] using ⟨hφ_sub hxK, hxF⟩⟩
  obtain ⟨ψ, hψ_sub, hψ_sum, _, hψ_supp⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hs_open hφ_supp hK_cov
  let φ_piece : Fin (m + 1) → E → ℝ := fun i ↦ ⇑(ψ i) * φ
  have hφ_piece_sub : ∀ i, tsupport (φ_piece i) ⊆ s i :=
    fun i ↦ (tsupport_mul_subset_left (f := ⇑(ψ i)) (g := φ)).trans (hψ_sub i)
  have h_sum_eq : ∀ x : E, ∑ i : Fin (m + 1), φ_piece i x = φ x := fun x ↦ by
    by_cases hxK : x ∈ K
    · have h1 := hψ_sum hxK
      rw [Finset.sum_apply] at h1
      simp only [φ_piece, Pi.mul_apply, ← Finset.sum_mul, h1, Pi.one_apply, one_mul]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [φ_piece, h0]
  have hpiece : ∀ i : Fin (m + 1),
      (∃ δ > 0, ∀ y ∈ Set.Ioo (-δ) δ,
        IntegrableOn (fun x ↦ φ_piece i x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
          μHE[Module.finrank ℝ E - 1]) ∧
      ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ_piece i x / ‖gradient F x‖
        ∂μHE[Module.finrank ℝ E - 1]) 0 := by
    refine Fin.lastCases ?_ fun j ↦ ?_
    · have hsub_last : tsupport (φ_piece (Fin.last m)) ⊆ U ∩ F ⁻¹' ({0}ᶜ) := by
        simpa [s] using hφ_piece_sub (Fin.last m)
      rcases (tsupport (φ_piece (Fin.last m))).eq_empty_or_nonempty with hemp | hne
      · have hzero : ∀ x, φ_piece (Fin.last m) x = 0 := fun x ↦ by
          by_contra hx; have hm := subset_tsupport _ hx; rw [hemp] at hm; exact hm
        refine ⟨⟨1, zero_lt_one, fun y _ ↦ ?_⟩, ?_⟩
        · simp [hzero]
        · simp_rw [hzero, zero_div, integral_zero]; exact continuousAt_const
      · obtain ⟨x_min, hx_min, hmin⟩ := ((hψ_supp (Fin.last m)).mul_right).exists_isMinOn hne
          (hF_cont.mono (hsub_last.trans Set.inter_subset_left)).abs
        have hδ_pos : 0 < |F x_min| := abs_pos.mpr (hsub_last hx_min).2
        have hzero_on : ∀ y ∈ Set.Ioo (-|F x_min|) |F x_min|,
            ∀ x ∈ U ∩ F ⁻¹' {y}, φ_piece (Fin.last m) x / ‖gradient F x‖ = 0 := by
          intro y hy x hx
          have hx_not : x ∉ tsupport (φ_piece (Fin.last m)) := fun hm ↦ by
            have h1 : |F x_min| ≤ |F x| := hmin hm
            have h2 : |F x| < |F x_min| := by rw [hx.2]; exact abs_lt.mpr hy
            linarith
          simp [image_eq_zero_of_notMem_tsupport hx_not]
        refine ⟨⟨|F x_min|, hδ_pos, fun y hy ↦ integrableOn_zero.congr_fun
          (fun x hx ↦ (hzero_on y hy x hx).symm)
          (measurableSet_inter_preimage_singleton hU hF_cont y)⟩,
          (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0).congr ?_⟩
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with y hy
        exact (setIntegral_eq_zero_of_forall_eq_zero (hzero_on y hy)).symm
    · have hp := hW_prop (chartIdx j) ((ψ j.castSucc).continuous.mul hφ_cont)
        ((hψ_supp j.castSucc).mul_right) (by simpa [s] using hφ_piece_sub j.castSucc)
      exact ⟨hp.1, hp.2.1⟩
  let δ : Fin (m + 1) → ℝ := fun i ↦ (hpiece i).1.choose
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ (hpiece i).1.choose_spec.1
  have hδ_int : ∀ i, ∀ y ∈ Set.Ioo (-δ i) (δ i),
      IntegrableOn (fun x ↦ φ_piece i x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
        μHE[Module.finrank ℝ E - 1] := fun i ↦ (hpiece i).1.choose_spec.2
  have hpiece_cont : ∀ i, ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y},
      φ_piece i x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1]) 0 := fun i ↦ (hpiece i).2
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
  have hint_all : ∀ y ∈ Set.Ioo (-δ_min) δ_min, ∀ i : Fin (m + 1),
      IntegrableOn (fun x ↦ φ_piece i x / ‖gradient F x‖) (U ∩ F ⁻¹' {y})
        μHE[Module.finrank ℝ E - 1] := fun y hy i ↦ by
    have hle : δ_min ≤ δ i := Finset.inf'_le _ (Finset.mem_univ i)
    exact hδ_int i y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsum_fun : ∀ x, φ x / ‖gradient F x‖ =
      ∑ i : Fin (m + 1), (fun x ↦ φ_piece i x / ‖gradient F x‖) x :=
    fun x ↦ by rw [← Finset.sum_div, h_sum_eq x]
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ ↦
      hint_all 0 ⟨neg_lt_zero.mpr hδ_min_pos, hδ_min_pos⟩ i)
      (fun x _ ↦ (hsum_fun x).symm) (measurableSet_inter_preimage_singleton hU hF_cont 0), ?_⟩
  have hev_sum :
      (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖ ∂μHE[Module.finrank ℝ E - 1])
      =ᶠ[𝓝 (0 : ℝ)]
      (fun y ↦ ∑ i : Fin (m + 1), ∫ x in U ∩ F ⁻¹' {y}, φ_piece i x / ‖gradient F x‖
        ∂μHE[Module.finrank ℝ E - 1]) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_min_pos) hδ_min_pos] with y hy
    simp_rw [hsum_fun]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_all y hy i
  exact ContinuousAt.congr (tendsto_finsetSum Finset.univ fun i _ ↦ hpiece_cont i) hev_sum.symm

/-- **Unconditional `C¹` sublevel-tube Dirac limit.** For any open `U ⊆ E`, `F ∈ C¹(U)` with
nonvanishing gradient on `U`, and compactly supported continuous `φ` with `tsupport φ ⊆ U`:
(i) the level-set integral `y ↦ ∫_{U ∩ F⁻¹{y}} φ / ‖∇ F‖ dμHE[dim E - 1]` is continuous at `0`,
and (ii) `(2 * ε)⁻¹ * ∫_{sublevelTube U F ε} φ → pullbackDiracEval U F φ` as `ε → 0⁺`. -/
theorem tendsto_sublevelTube_average_of_contDiffOn
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) :
    ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
      ∂μHE[Module.finrank ℝ E - 1]) 0 ∧
    Tendsto (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 (pullbackDiracEval U F φ)) := by
  have hcore := contDiffOn_levelSet_integral_core hU hF hF_grad hφ_cont hφ_supp hφ_sub
  refine ⟨hcore.2, tendsto_sublevelTube_average_of_continuousAt hU
    (fun x hx ↦ (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx))
    hF_grad hφ_cont.measurable (hφ_cont.integrable_of_hasCompactSupport hφ_supp).integrableOn
    hcore.2⟩

/-- **Unconditional `C²` sublevel-tube Dirac limit:** immediate specialization of
`tendsto_sublevelTube_average_of_contDiffOn` to `ContDiffOn ℝ 2 F U`. -/
theorem tendsto_sublevelTube_average_of_contDiffOn_two
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0) {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) :
    ContinuousAt (fun y ↦ ∫ x in U ∩ F ⁻¹' {y}, φ x / ‖gradient F x‖
      ∂μHE[Module.finrank ℝ E - 1]) 0 ∧
    Tendsto (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 (pullbackDiracEval U F φ)) :=
  tendsto_sublevelTube_average_of_contDiffOn hU (hF.of_le (by norm_num)) hF_grad hφ_cont hφ_supp
    hφ_sub

/-- **Volume-normalized `C¹` sublevel-tube limit.** If `U` is open, `F ∈ C¹(U)` has nonvanishing
gradient on `U`, `{x ∈ U | |F x| ≤ δ₀}` is compact for some `δ₀ > 0`, `U ∩ F ⁻¹' {0}` is
nonempty, and `φ` is continuous on `U`, then `pullbackDiracEval U F (1 : E → ℝ) > 0`,
`volume.real (sublevelTube U F ε) > 0` for small `ε > 0`, and
`(volume.real (sublevelTube U F ε))⁻¹ * ∫_{sublevelTube U F ε} φ` converges to
`(pullbackDiracEval U F (1 : E → ℝ))⁻¹ * pullbackDiracEval U F φ` as `ε → 0⁺`. -/
theorem tendsto_inv_volume_sublevelTube_integral_of_contDiffOn
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0)
    (hK : ∃ δ₀ > 0, IsCompact {x ∈ U | |F x| ≤ δ₀})
    (hne : (U ∩ F ⁻¹' {0}).Nonempty) {φ : E → ℝ} (hφ : ContinuousOn φ U) :
    0 < pullbackDiracEval U F (1 : E → ℝ) ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube U F ε)) ∧
    Tendsto (fun ε ↦ (volume.real (sublevelTube U F ε))⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 ((pullbackDiracEval U F (1 : E → ℝ))⁻¹ * pullbackDiracEval U F φ)) := by
  obtain ⟨δ₀, hδ₀_pos, hKδ₀⟩ := hK
  have hF_cont : ContinuousOn F U := hF.continuousOn
  let K₀ : Set E := {x ∈ U | |F x| ≤ δ₀ / 2}
  have hK₀_sub_K : K₀ ⊆ {x ∈ U | |F x| ≤ δ₀} := fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hK₀_closed : IsClosed K₀ := closure_subset_iff_isClosed.mp fun x hx ↦ by
    have hxK : x ∈ {y ∈ U | |F y| ≤ δ₀} := by
      rw [← hKδ₀.isClosed.closure_eq]; exact closure_mono hK₀_sub_K hx
    have _ : (𝓝[K₀] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have ht : Tendsto (fun y ↦ |F y|) (𝓝[K₀] x) (𝓝 |F x|) :=
      (hF_cont.continuousAt (hU.mem_nhds hxK.1)).abs.tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨hxK.1, le_of_tendsto ht (eventually_nhdsWithin_of_forall fun _ hy ↦ hy.2)⟩
  obtain ⟨χ, hχ_cont, hχ_supp, hχ_tsupp, _, hχ_eq_one⟩ := exists_cutoff_of_isCompact_subset_isOpen
    (hKδ₀.of_isClosed_subset hK₀_closed hK₀_sub_K) hU fun _ hx ↦ hx.1
  let φt : E → ℝ := fun x ↦ χ x * φ x
  have hφt_cont : Continuous φt := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxU : x ∈ U
    · exact hχ_cont.continuousAt.mul (hφ.continuousAt (hU.mem_nhds hxU))
    · have hev : φt =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hxU (hχ_tsupp h)] with y hy
        simp [φt, image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr hev.symm
  have hφt_supp : HasCompactSupport φt := hχ_supp.mul_right
  have hφt_tsupp : tsupport φt ⊆ U := (tsupport_mul_subset_left (f := χ) (g := φ)).trans hχ_tsupp
  have hcore_χ := contDiffOn_levelSet_integral_core hU hF hF_grad hχ_cont hχ_supp hχ_tsupp
  have hlim_χ := (tendsto_sublevelTube_average_of_contDiffOn hU hF hF_grad hχ_cont hχ_supp
    hχ_tsupp).2
  have hlim_φt := (tendsto_sublevelTube_average_of_contDiffOn hU hF hF_grad hφt_cont hφt_supp
    hφt_tsupp).2
  have hU0_meas := measurableSet_inter_preimage_singleton hU hF_cont 0
  have hpb_χ : pullbackDiracEval U F χ = pullbackDiracEval U F (1 : E → ℝ) := by
    rw [pullbackDiracEval_real, pullbackDiracEval_real]
    exact setIntegral_congr_fun hU0_meas fun x hx ↦ by
      rw [hχ_eq_one x ⟨hx.1, by rw [hx.2, abs_zero]; linarith⟩, Pi.one_apply]
  have hpb_φt : pullbackDiracEval U F φt = pullbackDiracEval U F φ := by
    rw [pullbackDiracEval_real, pullbackDiracEval_real]
    exact setIntegral_congr_fun hU0_meas fun x hx ↦ by
      dsimp only [φt]; rw [hχ_eq_one x ⟨hx.1, by rw [hx.2, abs_zero]; linarith⟩, one_mul]
  have hpos_pb : 0 < pullbackDiracEval U F (1 : E → ℝ) := by
    obtain ⟨x₀, hx₀U, hx₀F⟩ := hne
    obtain ⟨W, hW_open, hx₀W, hWU, hW_prop⟩ :=
      exists_open_nhds_chart_of_contDiffOn hU hF hF_grad hx₀U hx₀F
    obtain ⟨η, hη_cont, hη_supp, hη_tsupp, hη_rng, hη_one⟩ :=
      exists_cutoff_of_isCompact_subset_isOpen isCompact_singleton hW_open
        fun _ hx ↦ (Set.mem_singleton_iff.mp hx).symm ▸ hx₀W
    have hη_pos_int := (hW_prop hη_cont hη_supp hη_tsupp).2.2
      (fun x ↦ (hη_rng x).1) (by rw [hη_one x₀ (Set.mem_singleton x₀)]; exact zero_lt_one)
    have hη_int0 := (contDiffOn_levelSet_integral_core hU hF hF_grad hη_cont hη_supp
      (hη_tsupp.trans hWU)).1
    have h1_int0 : IntegrableOn (fun x ↦ (1 : ℝ) / ‖gradient F x‖) (U ∩ F ⁻¹' {0})
        μHE[Module.finrank ℝ E - 1] := hcore_χ.1.congr_fun
      (fun x hx ↦ by dsimp only; rw [hχ_eq_one x ⟨hx.1, by rw [hx.2, abs_zero]; linarith⟩]) hU0_meas
    rw [pullbackDiracEval_real]
    exact hη_pos_int.trans_le (setIntegral_mono_on hη_int0 h1_int0 hU0_meas fun x _ ↦
      div_le_div_of_nonneg_right (hη_rng x).2 (norm_nonneg _))
  have hvol_ev : (fun ε ↦ (2 * ε)⁻¹ * volume.real (sublevelTube U F ε)) =ᶠ[𝓝[>] 0]
      (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, χ x) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with ε hε
    rw [show volume.real (sublevelTube U F ε) = ∫ _ in sublevelTube U F ε, (1 : ℝ) by
      rw [setIntegral_const, smul_eq_mul, mul_one]]; congr 1
    exact setIntegral_congr_fun (isOpen_sublevelTube_of_continuousOn hU hF_cont ε).measurableSet
      fun x hx ↦ (hχ_eq_one x ⟨hx.1, hx.2.le.trans hε.2.le⟩).symm
  have hlim_vol : Tendsto (fun ε ↦ (2 * ε)⁻¹ * volume.real (sublevelTube U F ε))
      (𝓝[>] 0) (𝓝 (pullbackDiracEval U F (1 : E → ℝ))) := (hpb_χ ▸ hlim_χ).congr' hvol_ev.symm
  have hvol_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube U F ε) := by
    filter_upwards [hlim_vol.eventually (lt_mem_nhds hpos_pb), self_mem_nhdsWithin] with ε hε hε0
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (mul_pos two_pos hε0))).mp hε
  have hphi_ev : (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φ x) =ᶠ[𝓝[>] 0]
      (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φt x) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with ε hε; congr 1
    exact setIntegral_congr_fun (isOpen_sublevelTube_of_continuousOn hU hF_cont ε).measurableSet
      fun x hx ↦ by dsimp only [φt]; rw [hχ_eq_one x ⟨hx.1, hx.2.le.trans hε.2.le⟩, one_mul]
  have hlim_num : Tendsto (fun ε ↦ (2 * ε)⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 (pullbackDiracEval U F φ)) := (hpb_φt ▸ hlim_φt).congr' hphi_ev.symm
  refine ⟨hpos_pb, hvol_pos, ?_⟩
  rw [show (pullbackDiracEval U F (1 : E → ℝ))⁻¹ * pullbackDiracEval U F φ =
    pullbackDiracEval U F φ / pullbackDiracEval U F (1 : E → ℝ) by ring]
  refine (hlim_num.div hlim_vol hpos_pb.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.div_apply]; rw [mul_div_mul_left _ _ (inv_ne_zero (by positivity)), div_eq_inv_mul]

/-- **Volume-normalized `C²` sublevel-tube limit:** specialization of
`tendsto_inv_volume_sublevelTube_integral_of_contDiffOn` to `ContDiffOn ℝ 2 F U`. -/
theorem tendsto_inv_volume_sublevelTube_integral_of_contDiffOn_two
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0)
    (hK : ∃ δ₀ > 0, IsCompact {x ∈ U | |F x| ≤ δ₀})
    (hne : (U ∩ F ⁻¹' {0}).Nonempty) {φ : E → ℝ} (hφ : ContinuousOn φ U) :
    0 < pullbackDiracEval U F (1 : E → ℝ) ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube U F ε)) ∧
    Tendsto (fun ε ↦ (volume.real (sublevelTube U F ε))⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 ((pullbackDiracEval U F (1 : E → ℝ))⁻¹ * pullbackDiracEval U F φ)) :=
  tendsto_inv_volume_sublevelTube_integral_of_contDiffOn hU (hF.of_le (by norm_num)) hF_grad hK hne
    hφ

end UnconditionalSublevel

/-! ### 5. Curved Sphere Specialization and Critical-Point Sharpness -/

section SphereAndSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Gradient of `y ↦ ‖y‖ ^ 2 - R ^ 2` at `x`: `gradient (fun y ↦ ‖y‖ ^ 2 - R ^ 2) x = 2 • x`. -/
theorem gradient_norm_sq_sub_sq (R : ℝ) (x : E) :
    gradient (fun y : E ↦ ‖y‖ ^ 2 - R ^ 2) x = (2 : ℝ) • x := by
  have h : (fun y : E ↦ ‖y‖ ^ 2 - R ^ 2) = fun y : E ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + -(R ^ 2) := by
    ext y; ring
  rw [h, TauCeti.gradient_mul_norm_sq_add (2 : ℝ) (-(R ^ 2)) x]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the open annulus `{x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}` (`R > 0`), the zero level set of
`x ↦ ‖x‖ ^ 2 - R ^ 2` is the Euclidean sphere `Metric.sphere 0 R`. -/
theorem annulus_inter_norm_sq_sub_sq_preimage {R : ℝ} (hR : 0 < R) :
    {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R} ∩ (fun x : E ↦ ‖x‖ ^ 2 - R ^ 2) ⁻¹' {0} =
      Metric.sphere (0 : E) R := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
    Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨_, hsq⟩ ↦ by have := sub_eq_zero.mp hsq; nlinarith [norm_nonneg x],
    fun hn ↦ ⟨⟨hn ▸ hR, by linarith⟩, by rw [hn, sub_self]⟩⟩

/-- Distributional pullback `pullbackDiracEval` of `x ↦ ‖x‖ ^ 2 - R ^ 2` on the annulus
`{x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}` equals `(2 * R)⁻¹ * ∫ x in Metric.sphere 0 R, φ x ∂μHE[n - 1]`.
-/
theorem pullbackDiracEval_norm_sq_sub_sq {R : ℝ} (hR : 0 < R) (φ : E → ℝ) :
    pullbackDiracEval {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R} (fun x ↦ ‖x‖ ^ 2 - R ^ 2) φ =
      (2 * R)⁻¹ * ∫ x in Metric.sphere (0 : E) R, φ x ∂μHE[Module.finrank ℝ E - 1] := by
  rw [pullbackDiracEval_real, annulus_inter_norm_sq_sub_sq_preimage hR, ← integral_const_mul]
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right] at hx
  rw [gradient_norm_sq_sub_sq R x, norm_smul, Real.norm_of_nonneg (by positivity), hx]; ring

/-- **Curved sphere sublevel-tube limit.** On any nontrivial finite-dimensional inner product space
`E`, for `R > 0`, `U = {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}`, `F x = ‖x‖ ^ 2 - R ^ 2`, and `φ`
continuous on `U`, the volume-normalized sublevel-tube integrals converge as `ε → 0⁺` to the
normalized Hausdorff sphere average `(μHE[dim E - 1].real (Metric.sphere 0 R))⁻¹ * ∫_{sphere} φ`.
-/
theorem tendsto_inv_volume_sublevelTube_sphere [Nontrivial E] {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hφ : ContinuousOn φ {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}) :
    0 < μHE[Module.finrank ℝ E - 1].real (Metric.sphere (0 : E) R) ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}
      (fun x ↦ ‖x‖ ^ 2 - R ^ 2) ε)) ∧
    Tendsto
      (fun ε ↦ (volume.real (sublevelTube {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}
          (fun x ↦ ‖x‖ ^ 2 - R ^ 2) ε))⁻¹ *
        ∫ x in sublevelTube {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R} (fun x ↦ ‖x‖ ^ 2 - R ^ 2) ε, φ x)
      (𝓝[>] 0)
      (𝓝 ((μHE[Module.finrank ℝ E - 1].real (Metric.sphere (0 : E) R))⁻¹ *
        ∫ x in Metric.sphere (0 : E) R, φ x ∂μHE[Module.finrank ℝ E - 1])) := by
  let U : Set E := {x : E | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}
  let F : E → ℝ := fun x ↦ ‖x‖ ^ 2 - R ^ 2
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hF_grad : ∀ x ∈ U, gradient F x ≠ 0 := fun x hx ↦ by
    rw [gradient_norm_sq_sub_sq R x]; exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp hx.1.ne')
  have hK : ∃ δ₀ > 0, IsCompact {x ∈ U | |F x| ≤ δ₀} := by
    refine ⟨R ^ 2 / 2, by positivity, ?_⟩
    have heq : {x ∈ U | |F x| ≤ R ^ 2 / 2} = {x : E | |F x| ≤ R ^ 2 / 2} := by
      ext x; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]; intro hle
      have hb := abs_le.mp hle
      have hsq : 0 < ‖x‖ ^ 2 := by dsimp only [F] at hb; linarith [sq_pos_of_pos hR]
      exact ⟨norm_pos_iff.mpr fun h0 ↦
        (by rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; exact hsq.false),
        by dsimp only [F] at hb; nlinarith [norm_nonneg x, sq_pos_of_pos hR]⟩
    rw [heq]
    refine (isCompact_closedBall (0 : E) (2 * R)).of_isClosed_subset
      (isClosed_le (continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const))
        continuous_const) fun x hx ↦ ?_
    have hb := abs_le.mp (show |‖x‖ ^ 2 - R ^ 2| ≤ R ^ 2 / 2 from hx)
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x, sq_pos_of_pos hR]
  have hne : (U ∩ F ⁻¹' {0}).Nonempty := by
    obtain ⟨x, hx⟩ := exists_norm_eq E hR.le; rw [annulus_inter_norm_sq_sub_sq_preimage hR]
    exact ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩
  have hmain := tendsto_inv_volume_sublevelTube_integral_of_contDiffOn hU_open
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn hF_grad hK hne hφ
  have hsph_ne : μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) R) ≠ 0 := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hR]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
      (Metric.measure_ball_pos volume 0 zero_lt_one).ne')
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne')
  have hsph_fin : μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) R) < ⊤ := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hR]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hsph_real_pos := ENNReal.toReal_pos hsph_ne hsph_fin.ne
  have hpb1 : pullbackDiracEval U F (1 : E → ℝ) =
      (2 * R)⁻¹ * μHE[Module.finrank ℝ E - 1].real (Metric.sphere (0 : E) R) := by
    rw [pullbackDiracEval_norm_sq_sub_sq hR (1 : E → ℝ)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have hlim_eq : (pullbackDiracEval U F (1 : E → ℝ))⁻¹ * pullbackDiracEval U F φ =
      (μHE[Module.finrank ℝ E - 1].real (Metric.sphere (0 : E) R))⁻¹ *
        ∫ x in Metric.sphere (0 : E) R, φ x ∂μHE[Module.finrank ℝ E - 1] := by
    rw [hpb1, pullbackDiracEval_norm_sq_sub_sq hR φ]
    field_simp [(inv_ne_zero (by positivity) : (2 * R)⁻¹ ≠ 0), hsph_real_pos.ne']
  exact ⟨hsph_real_pos, hmain.2.1, hlim_eq ▸ hmain.2.2⟩

/-- **Critical-point sharpness witness:** `F(x) = x ^ 2` on `ℝ` has vanishing gradient at `0`. -/
theorem gradient_sq_at_zero : gradient (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
  have h : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ (2 : ℝ) / 2 * ‖x‖ ^ 2 + 0 := by ext x; simp
  rw [h, TauCeti.gradient_mul_norm_sq_add (2 : ℝ) 0 (0 : ℝ), smul_zero]

/-- For `ε > 0`, the sublevel tube `{x : ℝ | |x ^ 2| < ε}` equals `Set.Ioo (-√ε) √ε` and has
integral `∫ x in sublevelTube Set.univ (fun x : ℝ ↦ x ^ 2) ε, (1 : ℝ) = 2 * √ε`. -/
theorem setIntegral_sublevelTube_sq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ _ in sublevelTube Set.univ (fun x : ℝ ↦ x ^ 2) ε, (1 : ℝ) = 2 * Real.sqrt ε := by
  have heq : sublevelTube Set.univ (fun x : ℝ ↦ x ^ 2) ε =
      Set.Ioo (-Real.sqrt ε) (Real.sqrt ε) := by
    ext x; simp only [mem_sublevelTube_iff, Set.mem_univ, true_and, Set.mem_Ioo,
      abs_of_nonneg (sq_nonneg x)]
    exact ⟨fun h ↦ by have hs := Real.sqrt_lt_sqrt (sq_nonneg x) h; rwa [Real.sqrt_sq_eq_abs,
      abs_lt] at hs, fun h ↦ by nlinarith [h.1, h.2, Real.sqrt_nonneg ε, Real.sq_sqrt hε.le]⟩
  rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by rw [sub_neg_eq_add]; positivity)]; ring

/-- **Critical-point divergence witness:** for `F(x) = x ^ 2` on `ℝ`, the `1 / (2 * ε)`
sublevel-tube average of `1` equals `(√ε)⁻¹`, hence diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_sublevelTube_sq_atTop :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ _ in sublevelTube Set.univ (fun x : ℝ ↦ x ^ 2) ε, (1 : ℝ))
      (𝓝[>] 0) atTop := by
  have heq : (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ _ in sublevelTube Set.univ (fun x : ℝ ↦ x ^ 2) ε, (1 : ℝ))
      =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ (Real.sqrt ε)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsq : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
    rw [setIntegral_sublevelTube_sq_one hε]
    calc (2 * ε)⁻¹ * (2 * Real.sqrt ε)
        = (2 * (Real.sqrt ε * Real.sqrt ε))⁻¹ * (2 * Real.sqrt ε) := by rw [← hsq]
      _ = (Real.sqrt ε)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hε).ne']
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hsqrt0, eventually_nhdsWithin_of_forall fun _ hε ↦ Real.sqrt_pos.mpr hε⟩
  exact (tendsto_inv_nhdsGT_zero.comp hsqrt).congr' heq.symm

/-- Negative sharpness witness: because `(2 * ε)⁻¹ * ∫_{x^2 < ε} 1 → +∞`, the sublevel-tube
average fails to converge to any finite real limit when the critical-point hypothesis `∇ F ≠ 0`
is violated. -/
theorem not_tendsto_nhds_sublevelTube_sq (L : ℝ) :
    ¬ Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ _ in sublevelTube Set.univ (fun x : ℝ ↦ x ^ 2) ε, (1 : ℝ))
      (𝓝[>] 0) (𝓝 L) :=
  fun h ↦ not_tendsto_atTop_of_tendsto_nhds h tendsto_sublevelTube_sq_atTop

end SphereAndSharpness

end Distribution
