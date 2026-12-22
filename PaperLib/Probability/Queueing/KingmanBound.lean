module

public import PaperLib.Probability.LevyProcess.BallotSpitzer
public import PaperLib.Probability.Queueing.LindleyRecursion
public import PaperLib.Probability.Queueing.StationaryLindley
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Queueing.PollaczekKhinchin
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Convergence in Distribution, Spitzer's Mean Series, and Kingman's Waiting-Time Bounds

This module proves three classical results on single-server $GI/G/1$ and $D/G/1$ Lindley queues
driven by negative-drift i.i.d. increments (under standard Lean axioms):

1. **Convergence in distribution to the stationary Lindley law**: pathwise and distributional
   bridges between `walkPartialSum`, `walkSum`, `lindleyWait`, and `walkMax` on `WalkStepSpace`,
   monotone a.s. convergence to `lindleyAllTimeSup`, finite-time a.s. forgetting of nonnegative
   initial waiting times on arbitrary probability spaces, and `TendstoInDistribution` to the
   Loynes stationary law.
2. **Spitzer's stationary mean waiting-time series**: summability and infinite-series formula
   $\int w\,\pi_L(\mathrm{d}w) = \sum_{k=0}^{\infty} \frac{1}{k+1}\,\mathbb{E}[\max(0, S_{k+1})]$.
3. **Kingman's $GI/G/1$ and $D/G/1$ upper bounds**: finite-horizon and stationary bounds
   $\mathbb{E}[W] \le \mathrm{Var}(Z) / (2(-\mathbb{E}[Z]))$, automatic $L^1$ integrability of
   `lindleyStationaryMeasure`, specializations to $GI/G/1$ product laws and $D/G/1$ deterministic
   interarrivals (`dg1KingmanWaiting`), and $\delta_{-1}$ / $M/M/1$ benchmark witnesses.

## Main declarations

- `ProbabilityTheory.walkPartialSum_eq_walkSum`,
  `ProbabilityTheory.lindleyWait_zero_walkPrefixRev_eq_walkMax`,
  `ProbabilityTheory.identDistrib_lindleyWait_zero_walkMax`,
  `ProbabilityTheory.ae_tendsto_walkMax_lindleyAllTimeSup`.
- `ProbabilityTheory.ae_eventually_lindleyWait_eq_zero_init`,
  `ProbabilityTheory.tendstoInDistribution_lindleyWait_zero_interarrival`,
  `ProbabilityTheory.tendstoInDistribution_lindleyWait`.
- `ProbabilityTheory.hasSum_spitzer_lindleyStationaryMeasure`,
  `ProbabilityTheory.summable_spitzer_lindleyStationaryMeasure`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_eq_tsum_spitzer`.
- `ProbabilityTheory.integral_lindleyWait_zero_le_variance_div`,
  `ProbabilityTheory.integrable_id_lindleyStationaryMeasure`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_le_variance_div`,
  `ProbabilityTheory.integrable_id_lindleyStationaryMeasure_prod_sub`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_prod_sub_le`,
  `ProbabilityTheory.integrable_id_lindleyStationaryMeasure_map_sub`,
  `ProbabilityTheory.dg1KingmanWaiting_eq_variance_div`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_map_sub_le`,
  `ProbabilityTheory.integral_id_lindleyStationaryMeasure_map_sub_le_dg1Kingman`.
- `ProbabilityTheory.dirac_neg_one_kingman_bound_witness`,
  `ProbabilityTheory.mm1_expMeasure_kingman_bound_witness`.

## References

* Filip Lindskog, Mario V. Wüthrich, *Claims processing and costs under capacity constraints*,
  arXiv:2409.09091 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter PaperLib.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Step-Space Bridges and Convergence in Distribution to the Stationary Lindley Law -/

section ConvergenceInDistribution

private lemma measurable_walkMax_coord (n : ℕ) :
    Measurable (walkMax (fun k (ω : WalkStepSpace) ↦ ω k) n) := by
  induction n with
  | zero =>
    rw [funext (walkMax_zero (fun k (ω : WalkStepSpace) ↦ ω k))]
    exact measurable_const
  | succ m ih =>
    have hsucc : walkMax (fun k (ω : WalkStepSpace) ↦ ω k) (m + 1) =
        fun ω ↦ max (walkMax (fun k (ω : WalkStepSpace) ↦ ω k) m ω)
          (walkPartialSum (m + 1) ω) :=
      funext fun ω ↦ by rw [walkMax_succ, walkSum_def, walkPartialSum_def]
    rw [hsucc]
    exact ih.max (measurable_walkPartialSum (m + 1))

/-- Coordinate-process bridge identifying `walkPartialSum` with `walkSum` on `WalkStepSpace`. -/
theorem walkPartialSum_eq_walkSum (n : ℕ) (ω : WalkStepSpace) :
    walkPartialSum n ω = walkSum (fun k (ω : WalkStepSpace) ↦ ω k) n ω := by
  rw [walkPartialSum_def, walkSum_def]

/-- Prefix-reversed zero-started `lindleyWait` equals `walkMax` on `WalkStepSpace`. -/
theorem lindleyWait_zero_walkPrefixRev_eq_walkMax (ω : WalkStepSpace) (n : ℕ) :
    lindleyWait 0 (walkPrefixRev n ω) (fun _ ↦ 0) n =
      walkMax (fun k (ω : WalkStepSpace) ↦ ω k) n ω := by
  rw [lindleyWait_zero_walkPrefixRev, walkMax_def]
  simp_rw [walkPartialSum_eq_walkSum]

/-- Under `walkStepLaw μZ`, `lindleyWait 0 ω 0 n` and `walkMax (fun k ω ↦ ω k) n` are
identically distributed. -/
theorem identDistrib_lindleyWait_zero_walkMax (μZ : Measure ℝ) [IsProbabilityMeasure μZ]
    (n : ℕ) :
    IdentDistrib (fun ω : WalkStepSpace ↦ lindleyWait 0 ω (fun _ ↦ 0) n)
      (walkMax (fun k (ω : WalkStepSpace) ↦ ω k) n) (walkStepLaw μZ) (walkStepLaw μZ) := by
  have hcomp : (fun ω : WalkStepSpace ↦ lindleyWait 0 ω (fun _ ↦ 0) n) =
      walkMax (fun k (ω : WalkStepSpace) ↦ ω k) n ∘ walkPrefixRev n := by
    ext ω
    simp only [Function.comp_apply, ← lindleyWait_zero_walkPrefixRev_eq_walkMax,
      walkPrefixRev_walkPrefixRev]
  rw [hcomp]
  refine ⟨((measurable_walkMax_coord n).comp (measurable_walkPrefixRev n)).aemeasurable,
    (measurable_walkMax_coord n).aemeasurable, ?_⟩
  rw [← Measure.map_map (measurable_walkMax_coord n) (measurable_walkPrefixRev n),
    (measurePreserving_walkPrefixRev μZ n).map_eq]

private lemma walkMax_coord_le_lindleyAllTimeSup {ω : WalkStepSpace}
    (hbdd : BddAbove (Set.range fun m : ℕ ↦ walkPartialSum m ω)) (n : ℕ) :
    walkMax (fun k (ω : WalkStepSpace) ↦ ω k) n ω ≤ lindleyAllTimeSup ω := by
  rw [walkMax_def, lindleyAllTimeSup_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  rw [← walkPartialSum_eq_walkSum]
  exact le_ciSup hbdd k

private lemma walkMax_coord_eq_lindleyAllTimeSup_of_ge {ω : WalkStepSpace}
    (hbdd : BddAbove (Set.range fun m : ℕ ↦ walkPartialSum m ω)) {N n : ℕ}
    (hN : walkPartialSum N ω = lindleyAllTimeSup ω) (hn : N ≤ n) :
    walkMax (fun k (ω : WalkStepSpace) ↦ ω k) n ω = lindleyAllTimeSup ω := by
  refine le_antisymm (walkMax_coord_le_lindleyAllTimeSup hbdd n) ?_
  rw [← hN, walkPartialSum_eq_walkSum]
  exact walkSum_le_walkMax (fun k (ω : WalkStepSpace) ↦ ω k) hn ω

/-- Under negative drift $\int z\,\mu_Z(\mathrm{d}z) < 0$, the finite-horizon running maxima
`walkMax (fun k ω ↦ ω k) n ω` converge almost surely to `lindleyAllTimeSup ω` as $n \to \infty$. -/
theorem ae_tendsto_walkMax_lindleyAllTimeSup {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ ω ∂walkStepLaw μZ,
      Tendsto (fun n : ℕ ↦ walkMax (fun k (ω : WalkStepSpace) ↦ ω k) n ω)
        atTop (𝓝 (lindleyAllTimeSup ω)) := by
  filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg,
    ae_exists_eq_lindleyAllTimeSup hint hneg] with ω hbdd ⟨N, hN⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (walkMax_coord_eq_lindleyAllTimeSup_of_ge hbdd hN hn).symm

/-- Almost-sure finite-time forgetting of any a.e.-nonnegative initial wait `w₀` for negative-drift
i.i.d. increments on an arbitrary measurable space `(Ω, P)`. -/
theorem ae_eventually_lindleyWait_eq_zero_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {w₀ : Ω → ℝ} {Z : ℕ → Ω → ℝ} (hw₀ : 0 ≤ᵐ[P] w₀) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ n, HasLaw (Z n) μZ P) (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      lindleyWait (w₀ ω) (fun j ↦ Z j ω) (fun _ ↦ 0) n =
        lindleyWait 0 (fun j ↦ Z j ω) (fun _ ↦ 0) n := by
  have hlaw_pi : HasLaw (fun ω n ↦ Z n ω) (walkStepLaw μZ) P := by
    rw [walkStepLaw_def]
    exact hZ_indep.hasLaw_infinitePi hZ_law
      (aemeasurable_pi_iff.mpr fun n ↦ (hZ_law n).aemeasurable)
  have hmeas_bot : MeasurableSet
      {z : WalkStepSpace | Tendsto (fun n : ℕ ↦ walkPartialSum n z) atTop atBot} :=
    measurableSet_tendsto atBot (fun n ↦ measurable_walkPartialSum n)
  have hbot_P : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ walkPartialSum n (fun j ↦ Z j ω)) atTop atBot :=
    (ae_map_iff hlaw_pi.aemeasurable hmeas_bot).mp
      (hlaw_pi.map_eq.symm ▸ ae_tendsto_walkPartialSum_atBot hint hneg)
  filter_upwards [hw₀, hbot_P] with ω hw₀_ω hbot
  filter_upwards [hbot.eventually (eventually_le_atBot (-w₀ ω))] with n hn
  rw [lindleyWait_eq_max_sup'_partialSum hw₀_ω]
  have hsum : lindleyPartialSum (fun j ↦ Z j ω) (fun _ ↦ 0) 0 n =
      walkPartialSum n (fun j ↦ Z j ω) := by
    simp [lindleyPartialSum_def, walkPartialSum_def]
  rw [hsum]
  exact max_eq_right ((by linarith : w₀ ω + walkPartialSum n (fun j ↦ Z j ω) ≤ 0).trans
    (lindleyWait_nonneg le_rfl (fun j ↦ Z j ω) (fun _ ↦ 0) n))

/-- **Convergence in distribution to the stationary Lindley law** (zero interarrival form):
for any probability space `(Ω, P)`, measurable `w₀ ≥ 0` a.e., and i.i.d. increments `Z_n ~ μZ`
with $\int z\,\mu_Z(\mathrm{d}z) < 0$, `lindleyWait (w₀ ω) (Z · ω) 0 n` converges in distribution
to `lindleyAllTimeSup` under `walkStepLaw μZ` (whose law is `lindleyStationaryMeasure μZ`). -/
theorem tendstoInDistribution_lindleyWait_zero_interarrival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {w₀ : Ω → ℝ} {Z : ℕ → Ω → ℝ} (hw₀_meas : AEMeasurable w₀ P) (hw₀ : 0 ≤ᵐ[P] w₀)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ n, HasLaw (Z n) μZ P)
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    TendstoInDistribution
      (fun n ω ↦ lindleyWait (w₀ ω) (fun j ↦ Z j ω) (fun _ ↦ 0) n)
      atTop lindleyAllTimeSup (fun _ ↦ P) (walkStepLaw μZ) := by
  let W₀ (n : ℕ) (ω : Ω) : ℝ := lindleyWait 0 (fun j ↦ Z j ω) (fun _ ↦ 0) n
  let W (n : ℕ) (ω : Ω) : ℝ := lindleyWait (w₀ ω) (fun j ↦ Z j ω) (fun _ ↦ 0) n
  have hW₀_meas (n : ℕ) : AEMeasurable (W₀ n) P :=
    aemeasurable_lindleyWait aemeasurable_const (fun k _ ↦ (hZ_law k).aemeasurable)
      (fun _ _ ↦ aemeasurable_const)
  have hW_meas (n : ℕ) : AEMeasurable (W n) P :=
    aemeasurable_lindleyWait hw₀_meas (fun k _ ↦ (hZ_law k).aemeasurable)
      (fun _ _ ↦ aemeasurable_const)
  have hlaw_pi : HasLaw (fun ω n ↦ Z n ω) (walkStepLaw μZ) P := by
    rw [walkStepLaw_def]
    exact hZ_indep.hasLaw_infinitePi hZ_law
      (aemeasurable_pi_iff.mpr fun n ↦ (hZ_law n).aemeasurable)
  have hmax_dist : TendstoInDistribution
      (fun n (ω : WalkStepSpace) ↦ walkMax (fun k (z : WalkStepSpace) ↦ z k) n ω)
      atTop lindleyAllTimeSup (fun _ ↦ walkStepLaw μZ) (walkStepLaw μZ) :=
    tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (measurable_walkMax_coord n).aemeasurable)
      measurable_lindleyAllTimeSup.aemeasurable
      (ae_tendsto_walkMax_lindleyAllTimeSup hint hneg)
  have hW₀_map (n : ℕ) :
      P.map (W₀ n) = (walkStepLaw μZ).map (walkMax (fun k (z : WalkStepSpace) ↦ z k) n) := by
    have hmeas_z : Measurable (fun z : WalkStepSpace ↦ lindleyWait 0 z (fun _ ↦ 0) n) :=
      measurable_lindleyWait measurable_const (fun k _ ↦ measurable_pi_apply k)
        (fun _ _ ↦ measurable_const)
    have hcomp : W₀ n = (fun z : WalkStepSpace ↦ lindleyWait 0 z (fun _ ↦ 0) n) ∘
        fun ω j ↦ Z j ω := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas_z.aemeasurable hlaw_pi.aemeasurable,
      hlaw_pi.map_eq, (identDistrib_lindleyWait_zero_walkMax μZ n).map_eq]
  have hW₀_dist : TendstoInDistribution W₀ atTop lindleyAllTimeSup (fun _ ↦ P) (walkStepLaw μZ) :=
    ⟨hW₀_meas, measurable_lindleyAllTimeSup.aemeasurable,
      hmax_dist.tendsto.congr fun n ↦ Subtype.ext (hW₀_map n).symm⟩
  have hsub_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (W - W₀) n ω) atTop (𝓝 ((0 : Ω → ℝ) ω)) := by
    filter_upwards [ae_eventually_lindleyWait_eq_zero_init hw₀ hZ_indep hZ_law hint hneg]
      with ω hω
    exact tendsto_const_nhds.congr' (by filter_upwards [hω] with n hn; simp [W, W₀, hn])
  have hsub_inm : TendstoInMeasure P (W - W₀) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hW_meas n).aestronglyMeasurable.sub (hW₀_meas n).aestronglyMeasurable) hsub_ae
  exact tendstoInDistribution_of_tendstoInMeasure_sub W lindleyAllTimeSup hW₀_dist hsub_inm hW_meas

/-- **Convergence in distribution for $GI/G/1$ queues**: if the net increments
$Z_j(\omega) = S_j(\omega) - A_j(\omega)$ are i.i.d. with law `μZ` of finite negative mean and
`0 ≤ᵐ[P] w₀`, then `lindleyWait (w₀ ω) (S · ω) (A · ω) n` converges in distribution to
`lindleyAllTimeSup` under `walkStepLaw μZ`. -/
theorem tendstoInDistribution_lindleyWait {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} (hw₀_meas : AEMeasurable w₀ P) (hw₀ : 0 ≤ᵐ[P] w₀)
    (hSA_indep : iIndepFun (fun n ω ↦ S n ω - A n ω) P)
    (hSA_law : ∀ n, HasLaw (fun ω ↦ S n ω - A n ω) μZ P)
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    TendstoInDistribution
      (fun n ω ↦ lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n)
      atTop lindleyAllTimeSup (fun _ ↦ P) (walkStepLaw μZ) := by
  have heq : (fun n ω ↦ lindleyWait (w₀ ω) (fun j ↦ S j ω) (fun j ↦ A j ω) n) =
      fun n ω ↦ lindleyWait (w₀ ω) (fun j ↦ S j ω - A j ω) (fun _ ↦ 0) n := by
    ext n ω
    simpa only [sub_add_cancel, zero_add] using
      lindleyWait_add_const (w₀ ω) (fun j ↦ S j ω - A j ω) (fun _ ↦ 0) (fun j ↦ A j ω) n
  rw [heq]
  exact tendstoInDistribution_lindleyWait_zero_interarrival hw₀_meas hw₀ hSA_indep hSA_law hint hneg

end ConvergenceInDistribution

/-! ### 2. Spitzer's Stationary Mean Waiting-Time Series -/

section SpitzerMeanSeries

/-- **Spitzer's stationary mean waiting-time series (`HasSum` form)**: under negative drift and
integrability of the stationary waiting time, the harmonic series of positive-part random-walk
expectations sums to $\int w\,\pi_L(\mathrm{d}w)$. -/
theorem hasSum_spitzer_lindleyStationaryMeasure {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hint_stat : Integrable id (lindleyStationaryMeasure μZ)) :
    HasSum (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) *
        ∫ ω, max 0 (walkPartialSum (k + 1) ω) ∂(walkStepLaw μZ))
      (∫ w, w ∂(lindleyStationaryMeasure μZ)) := by
  have hlaw0 := hasLaw_eval_walkStepLaw μZ 0
  have hint0 : Integrable (fun ω : WalkStepSpace ↦ ω 0) (walkStepLaw μZ) :=
    (integrable_map_measure aestronglyMeasurable_id hlaw0.aemeasurable).mp (by rwa [hlaw0.map_eq])
  have hint_pos0 : Integrable (fun ω : WalkStepSpace ↦ max (0 : ℝ) (ω 0)) (walkStepLaw μZ) :=
    hint0.norm.mono' ((measurable_const.max (measurable_pi_apply 0)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le (abs_nonneg _) (le_abs_self _))
  have hindep : iIndepFun (fun k (ω : WalkStepSpace) ↦ ω k) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident : ∀ k, IdentDistrib (fun ω : WalkStepSpace ↦ ω k)
      (fun ω : WalkStepSpace ↦ ω 0) (walkStepLaw μZ) (walkStepLaw μZ) :=
    fun k ↦ (hasLaw_eval_walkStepLaw μZ k).identDistrib hlaw0
  have hint_sup : Integrable lindleyAllTimeSup (walkStepLaw μZ) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_lindleyAllTimeSup.aemeasurable).mp
      (by rwa [← lindleyStationaryMeasure_def])
  have hint_eq : ∫ w, w ∂(lindleyStationaryMeasure μZ) =
      ∫ ω, lindleyAllTimeSup ω ∂(walkStepLaw μZ) := by
    rw [lindleyStationaryMeasure_def]
    exact integral_map measurable_lindleyAllTimeSup.aemeasurable aestronglyMeasurable_id
  have hdct : Tendsto (fun n : ℕ ↦ ∫ ω, walkMax (fun k (z : WalkStepSpace) ↦ z k) n ω
      ∂(walkStepLaw μZ)) atTop (𝓝 (∫ ω, lindleyAllTimeSup ω ∂(walkStepLaw μZ))) := by
    refine tendsto_integral_of_dominated_convergence lindleyAllTimeSup
      (fun n ↦ (measurable_walkMax_coord n).aestronglyMeasurable) hint_sup ?_
      (ae_tendsto_walkMax_lindleyAllTimeSup hint hneg)
    intro n
    filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg] with ω hbdd
    rw [Real.norm_eq_abs, abs_of_nonneg (walkMax_nonneg _ n ω)]
    exact walkMax_coord_le_lindleyAllTimeSup hbdd n
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ mul_nonneg (by positivity)
    (integral_nonneg fun ω ↦ le_max_left 0 _)) _).mpr ?_
  rw [hint_eq]
  refine hdct.congr fun n ↦ ?_
  rw [spitzer_expectation_fin hindep hident hint_pos0 n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← walkPartialSum_eq_walkSum]

/-- **Summability of Spitzer's stationary mean waiting-time series** under negative drift and
`Integrable id (lindleyStationaryMeasure μZ)`. -/
theorem summable_spitzer_lindleyStationaryMeasure {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hint_stat : Integrable id (lindleyStationaryMeasure μZ)) :
    Summable (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) *
      ∫ ω, max 0 (walkPartialSum (k + 1) ω) ∂(walkStepLaw μZ)) :=
  (hasSum_spitzer_lindleyStationaryMeasure hint hneg hint_stat).summable

/-- **Spitzer's stationary mean waiting-time formula**:
$\int_{\mathbb{R}} w\,\pi_L(\mathrm{d}w) = \sum_{k=0}^{\infty} \frac{1}{k + 1}
\int \max(0, S_{k+1})\,\mathrm{d}\mathbb{P}_Z$. -/
theorem integral_id_lindleyStationaryMeasure_eq_tsum_spitzer {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hint_stat : Integrable id (lindleyStationaryMeasure μZ)) :
    ∫ w, w ∂(lindleyStationaryMeasure μZ) =
      ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) *
        ∫ ω, max 0 (walkPartialSum (k + 1) ω) ∂(walkStepLaw μZ) :=
  (hasSum_spitzer_lindleyStationaryMeasure hint hneg hint_stat).tsum_eq.symm

end SpitzerMeanSeries

/-! ### 3. Kingman's GI/G/1 and D/G/1 Stationary Mean Waiting-Time Upper Bounds -/

section KingmanUpperBounds

private lemma memLp_max_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : MemLp (fun ω ↦ max (0 : ℝ) (f ω)) 2 μ := by
  refine hf.norm.mono' ((aemeasurable_const.max hf.aemeasurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

private lemma memLp_eval_walkStepLaw {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (h2 : MemLp id 2 μZ) (k : ℕ) :
    MemLp (fun ω : WalkStepSpace ↦ ω k) 2 (walkStepLaw μZ) := by
  have hlaw := hasLaw_eval_walkStepLaw μZ k
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp (by rwa [hlaw.map_eq])

private lemma memLp_lindleyWait_zero_walkStepLaw {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (h2 : MemLp id 2 μZ) (n : ℕ) :
    MemLp (fun ω : WalkStepSpace ↦ lindleyWait 0 ω (fun _ ↦ 0) n) 2 (walkStepLaw μZ) := by
  induction n with
  | zero => simp only [lindleyWait_zero]; exact memLp_const 0
  | succ m ih =>
    simp only [lindleyWait_succ, sub_zero]
    exact memLp_max_zero (ih.add (memLp_eval_walkStepLaw h2 m))

private lemma memLp_lindleyIdle_zero_walkStepLaw {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (h2 : MemLp id 2 μZ) (n : ℕ) :
    MemLp (fun ω : WalkStepSpace ↦ lindleyIdle 0 ω (fun _ ↦ 0) (n + 1)) 2 (walkStepLaw μZ) := by
  simp only [lindleyIdle_succ, zero_sub]
  exact memLp_max_zero (((memLp_lindleyWait_zero_walkStepLaw h2 n).add
    (memLp_eval_walkStepLaw h2 n)).neg)

private lemma indepFun_lindleyWait_eval_walkStepLaw (μZ : Measure ℝ) [IsProbabilityMeasure μZ]
    (n : ℕ) :
    IndepFun (fun ω : WalkStepSpace ↦ lindleyWait 0 ω (fun _ ↦ 0) n)
      (fun ω : WalkStepSpace ↦ ω n) (walkStepLaw μZ) := by
  have hindep : iIndepFun (fun k (ω : WalkStepSpace) ↦ ω k) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  let Φ (u : Fin n → ℝ) : ℝ :=
    lindleyWait 0 (fun j ↦ if h : j < n then u ⟨j, h⟩ else 0) (fun _ ↦ 0) n
  have hΦ_meas : Measurable Φ :=
    measurable_lindleyWait measurable_const
      (fun k _ ↦ by
        by_cases hk : k < n
        · simp only [hk, ↓reduceDIte]; exact measurable_pi_apply (⟨k, hk⟩ : Fin n)
        · simp [hk])
      (fun _ _ ↦ measurable_const)
  have heq : (fun ω : WalkStepSpace ↦ lindleyWait 0 ω (fun _ ↦ 0) n) =
      Φ ∘ fun ω (i : Fin n) ↦ ω i := by
    ext ω; exact lindleyWait_congr_of_lt (fun j hj ↦ by simp [hj]) (fun _ _ ↦ rfl)
  rw [heq]
  exact (hindep.indepFun_prefix measurable_pi_apply n).comp hΦ_meas measurable_id

/-- **Kingman's finite-horizon mean waiting-time upper bound**: for square-integrable increments
`μZ` with strictly negative mean, every finite-horizon expectation satisfies
$\mathbb{E}[W_n(0)] \le \mathrm{Var}_{\mu_Z}(\mathrm{id}) / (2(-\int z\,\mu_Z(\mathrm{d}z)))$. -/
theorem integral_lindleyWait_zero_le_variance_div {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (h2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) (n : ℕ) :
    ∫ ω, lindleyWait 0 ω (fun _ ↦ 0) n ∂(walkStepLaw μZ) ≤
      variance id μZ / (2 * (-(∫ z, z ∂μZ))) := by
  let P : Measure WalkStepSpace := walkStepLaw μZ
  let W (m : ℕ) (ω : WalkStepSpace) : ℝ := lindleyWait 0 ω (fun _ ↦ 0) m
  let I (m : ℕ) (ω : WalkStepSpace) : ℝ := lindleyIdle 0 ω (fun _ ↦ 0) (m + 1)
  let Z (m : ℕ) (ω : WalkStepSpace) : ℝ := ω m
  set d : ℝ := -(∫ z, z ∂μZ)
  have hd_pos : 0 < d := neg_pos.mpr hneg
  have hWn2 : MemLp (W n) 2 P := memLp_lindleyWait_zero_walkStepLaw h2 n
  have hWn1_2 : MemLp (W (n + 1)) 2 P := memLp_lindleyWait_zero_walkStepLaw h2 (n + 1)
  have hIn2 : MemLp (I n) 2 P := memLp_lindleyIdle_zero_walkStepLaw h2 n
  have hZn2 : MemLp (Z n) 2 P := memLp_eval_walkStepLaw h2 n
  have hWn1 : Integrable (W n) P := hWn2.integrable one_le_two
  have hWn1_1 : Integrable (W (n + 1)) P := hWn1_2.integrable one_le_two
  have hZn1 : Integrable (Z n) P := hZn2.integrable one_le_two
  have hlaw_n := hasLaw_eval_walkStepLaw μZ n
  have hmean_Z : ∫ ω, Z n ω ∂P = -d := by
    have hmap : ∫ ω, Z n ω ∂P = ∫ z, z ∂μZ := by
      conv_rhs => rw [← hlaw_n.map_eq]
      exact (integral_map hlaw_n.aemeasurable (f := fun z : ℝ ↦ z) aestronglyMeasurable_id).symm
    linarith [hmap]
  have hsq_Z : ∫ ω, Z n ω ^ 2 ∂P = ∫ z, z ^ 2 ∂μZ := by
    conv_rhs => rw [← hlaw_n.map_eq]
    exact (integral_map hlaw_n.aemeasurable (continuous_id.pow 2).aestronglyMeasurable).symm
  have hindep : IndepFun (W n) (Z n) P := indepFun_lindleyWait_eval_walkStepLaw μZ n
  have hint_WZ : Integrable (fun ω ↦ W n ω * Z n ω) P := hindep.integrable_mul hWn1 hZn1
  have hmean_WZ : ∫ ω, W n ω * Z n ω ∂P = (∫ ω, W n ω ∂P) * (-d) := by
    rw [hindep.integral_fun_mul_eq_mul_integral hWn1.aestronglyMeasurable
      hZn1.aestronglyMeasurable, hmean_Z]
  have hW_mono : ∫ ω, W n ω ∂P ≤ ∫ ω, W (n + 1) ω ∂P := by
    have hid_n := identDistrib_lindleyWait_zero_walkMax μZ n
    have hid_n1 := identDistrib_lindleyWait_zero_walkMax μZ (n + 1)
    change ∫ ω, lindleyWait 0 ω (fun _ ↦ 0) n ∂walkStepLaw μZ ≤
      ∫ ω, lindleyWait 0 ω (fun _ ↦ 0) (n + 1) ∂walkStepLaw μZ
    rw [hid_n.integral_eq, hid_n1.integral_eq]
    exact integral_mono (hid_n.integrable_iff.mp hWn1) (hid_n1.integrable_iff.mp hWn1_1)
      fun ω ↦ walkMax_mono _ (Nat.le_succ n) ω
  have hsq_W : Integrable (fun ω ↦ W n ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hWn2.aestronglyMeasurable).mp hWn2
  have hsq_W1 : Integrable (fun ω ↦ W (n + 1) ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hWn1_2.aestronglyMeasurable).mp hWn1_2
  have hsq_I : Integrable (fun ω ↦ I n ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hIn2.aestronglyMeasurable).mp hIn2
  have hsq_Zn : Integrable (fun ω ↦ Z n ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hZn2.aestronglyMeasurable).mp hZn2
  have hWsq_mono : ∫ ω, W n ω ^ 2 ∂P ≤ ∫ ω, W (n + 1) ω ^ 2 ∂P := by
    have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
    have hid_n := (identDistrib_lindleyWait_zero_walkMax μZ n).comp hsq_meas
    have hid_n1 := (identDistrib_lindleyWait_zero_walkMax μZ (n + 1)).comp hsq_meas
    change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ fun z ↦ lindleyWait 0 z (fun _ ↦ 0) n) ω ∂walkStepLaw μZ ≤
      ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ fun z ↦ lindleyWait 0 z (fun _ ↦ 0) (n + 1)) ω ∂walkStepLaw μZ
    rw [hid_n.integral_eq, hid_n1.integral_eq]
    exact integral_mono (hid_n.integrable_iff.mp hsq_W) (hid_n1.integrable_iff.mp hsq_W1)
      fun ω ↦ pow_le_pow_left₀ (walkMax_nonneg _ n ω) (walkMax_mono _ (Nat.le_succ n) ω) 2
  have hbal_int : ∫ ω, W (n + 1) ω ∂P - ∫ ω, I n ω ∂P = ∫ ω, W n ω ∂P - d := by
    have h := integral_lindleyWait_succ_sub_integral_lindleyIdle_succ
      (μ := P) (w₀ := fun _ ↦ (0 : ℝ)) (S := Z) (A := fun _ _ ↦ (0 : ℝ)) (n := n)
      (integrable_const 0) (fun k _ ↦ (memLp_eval_walkStepLaw h2 k).integrable one_le_two)
      (fun _ _ ↦ integrable_const 0)
    simp only [integral_zero, sub_zero] at h
    linarith [h, hmean_Z]
  have hIsq_ge : d ^ 2 ≤ ∫ ω, I n ω ^ 2 ∂P := by
    have hvar_nn : 0 ≤ variance (I n) P := variance_nonneg (I n) P
    rw [variance_eq_sub hIn2] at hvar_nn
    simp only [Pi.pow_apply] at hvar_nn
    have hd_sq : d ^ 2 ≤ (∫ ω, I n ω ∂P) ^ 2 :=
      pow_le_pow_left₀ hd_pos.le (by linarith [hW_mono, hbal_int]) 2
    linarith [hvar_nn, hd_sq]
  have hpt_sq (ω : WalkStepSpace) :
      W (n + 1) ω ^ 2 + I n ω ^ 2 = W n ω ^ 2 + 2 * (W n ω * Z n ω) + Z n ω ^ 2 := by
    have hsub := lindleyWait_succ_sub_lindleyIdle_succ 0 ω (fun _ ↦ 0) n
    have hmul := lindleyWait_mul_lindleyIdle_eq_zero 0 ω (fun _ ↦ 0) n
    simp only [sub_zero] at hsub
    calc W (n + 1) ω ^ 2 + I n ω ^ 2
        = (W (n + 1) ω - I n ω) ^ 2 + 2 * (W (n + 1) ω * I n ω) := by ring
      _ = (W n ω + Z n ω) ^ 2 := by rw [hsub, hmul]; ring
      _ = W n ω ^ 2 + 2 * (W n ω * Z n ω) + Z n ω ^ 2 := by ring
  have hint_W2Z : Integrable (fun ω ↦ W n ω ^ 2 + 2 * (W n ω * Z n ω)) P :=
    hsq_W.add (hint_WZ.const_mul 2)
  have hint_sq_eq :
      (∫ ω, W (n + 1) ω ^ 2 ∂P) + ∫ ω, I n ω ^ 2 ∂P =
        (∫ ω, W n ω ^ 2 ∂P) + 2 * (∫ ω, W n ω * Z n ω ∂P) + ∫ ω, Z n ω ^ 2 ∂P := by
    rw [← integral_add hsq_W1 hsq_I, funext hpt_sq, integral_add hint_W2Z hsq_Zn,
      integral_add hsq_W (hint_WZ.const_mul 2), integral_const_mul]
  have hvar_Z : variance id μZ = (∫ z, z ^ 2 ∂μZ) - d ^ 2 := by
    have hv := variance_eq_sub h2
    simp only [Pi.pow_apply, id_eq] at hv
    rw [hv]; ring
  rw [le_div_iff₀ (mul_pos two_pos hd_pos)]
  linarith [hWsq_mono, hIsq_ge, hint_sq_eq, hmean_WZ, hsq_Z, hvar_Z]

private lemma lintegral_ofReal_lindleyAllTimeSup_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (h2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∫⁻ ω, ENNReal.ofReal (lindleyAllTimeSup ω) ∂(walkStepLaw μZ) ≤
      ENNReal.ofReal (variance id μZ / (2 * (-(∫ z, z ∂μZ)))) := by
  let ξ (k : ℕ) (ω : WalkStepSpace) : ℝ := ω k
  have hint : Integrable id μZ := h2.integrable one_le_two
  have hae : (fun ω : WalkStepSpace ↦ ENNReal.ofReal (lindleyAllTimeSup ω)) =ᵐ[walkStepLaw μZ]
      fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (walkMax ξ n ω) := by
    filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg,
      ae_exists_eq_lindleyAllTimeSup hint hneg] with ω hbdd ⟨N, hN⟩
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (walkMax_coord_le_lindleyAllTimeSup hbdd n))
    rw [← walkMax_coord_eq_lindleyAllTimeSup_of_ge hbdd hN le_rfl]
    exact le_iSup (fun n : ℕ ↦ ENNReal.ofReal (walkMax ξ n ω)) N
  have hmeas_sup : ∀ n : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (walkMax ξ n ω)) :=
    fun n ↦ ENNReal.measurable_ofReal.comp (measurable_walkMax_coord n)
  rw [lintegral_congr_ae hae,
    lintegral_iSup hmeas_sup (fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (walkMax_mono ξ hmn ω))]
  refine iSup_le fun n ↦ ?_
  have hid := identDistrib_lindleyWait_zero_walkMax μZ n
  have hWn_int : Integrable (walkMax ξ n) (walkStepLaw μZ) :=
    hid.integrable_iff.mp ((memLp_lindleyWait_zero_walkStepLaw h2 n).integrable one_le_two)
  rw [← ofReal_integral_eq_lintegral_ofReal hWn_int
    (Filter.Eventually.of_forall (walkMax_nonneg ξ n)), ← hid.integral_eq]
  exact ENNReal.ofReal_le_ofReal (integral_lindleyWait_zero_le_variance_div h2 hneg n)

/-- **Square-integrable negative-drift increments imply finite stationary mean waiting time**:
if `MemLp id 2 μZ` and $\int z\,\mu_Z(\mathrm{d}z) < 0$, then
`Integrable id (lindleyStationaryMeasure μZ)`. -/
theorem integrable_id_lindleyStationaryMeasure {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (h2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) :
    Integrable id (lindleyStationaryMeasure μZ) := by
  have hsup_int : Integrable lindleyAllTimeSup (walkStepLaw μZ) := by
    refine ⟨measurable_lindleyAllTimeSup.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    simp_rw [fun ω ↦ Real.eNorm_eq_ofReal (lindleyAllTimeSup_nonneg ω)]
    exact (lintegral_ofReal_lindleyAllTimeSup_le h2 hneg).trans_lt ENNReal.ofReal_lt_top
  rw [lindleyStationaryMeasure_def]
  exact (integrable_map_measure aestronglyMeasurable_id
    measurable_lindleyAllTimeSup.aemeasurable).mpr (by simpa using hsup_int)

/-- **Kingman's stationary mean waiting-time upper bound**: for any probability measure `μZ` on `ℝ`
with `MemLp id 2 μZ` and $\int z\,\mu_Z(\mathrm{d}z) < 0$,
$\int w\,\pi_L(\mathrm{d}w) \le \mathrm{Var}_{\mu_Z}(\mathrm{id}) /
(2(-\int z\,\mu_Z(\mathrm{d}z)))$. -/
theorem integral_id_lindleyStationaryMeasure_le_variance_div {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (h2 : MemLp id 2 μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∫ w, w ∂(lindleyStationaryMeasure μZ) ≤
      variance id μZ / (2 * (-(∫ z, z ∂μZ))) := by
  have hB_nn : 0 ≤ variance id μZ / (2 * (-(∫ z, z ∂μZ))) :=
    div_nonneg (variance_nonneg id μZ) (mul_nonneg zero_le_two (neg_nonneg.mpr hneg.le))
  have hstat_int := integrable_id_lindleyStationaryMeasure h2 hneg
  have hsup_int : Integrable lindleyAllTimeSup (walkStepLaw μZ) :=
    (integrable_map_measure aestronglyMeasurable_id
      measurable_lindleyAllTimeSup.aemeasurable).mp (by rwa [← lindleyStationaryMeasure_def])
  have heq : ∫ w, w ∂(lindleyStationaryMeasure μZ) =
      ∫ ω, lindleyAllTimeSup ω ∂(walkStepLaw μZ) := by
    rw [lindleyStationaryMeasure_def]
    exact integral_map measurable_lindleyAllTimeSup.aemeasurable
      (f := fun w : ℝ ↦ w) aestronglyMeasurable_id
  rw [heq, ← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hsup_int
      (Filter.Eventually.of_forall lindleyAllTimeSup_nonneg)]
  exact lintegral_ofReal_lindleyAllTimeSup_le h2 hneg

private lemma memLp_and_moments_prod_sub {μS μA : Measure ℝ} [IsProbabilityMeasure μS]
    [IsProbabilityMeasure μA] (hS2 : MemLp id 2 μS) (hA2 : MemLp id 2 μA) :
    let μZ := (μS.prod μA).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
    MemLp id 2 μZ ∧ (∫ z, z ∂μZ = (∫ s, s ∂μS) - ∫ a, a ∂μA) ∧
      variance id μZ = variance id μS + variance id μA := by
  let diff : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hdiff_meas : Measurable diff := measurable_fst.sub measurable_snd
  have hf2 : MemLp Prod.fst 2 (μS.prod μA) := hS2.comp_measurePreserving measurePreserving_fst
  have hg2 : MemLp Prod.snd 2 (μS.prod μA) := hA2.comp_measurePreserving measurePreserving_snd
  have hμZ2 : MemLp id 2 ((μS.prod μA).map diff) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hdiff_meas.aemeasurable).mpr (hf2.sub hg2)
  have hmean : ∫ z, z ∂((μS.prod μA).map diff) = (∫ s, s ∂μS) - ∫ a, a ∂μA := by
    rw [integral_map hdiff_meas.aemeasurable (f := fun z : ℝ ↦ z) aestronglyMeasurable_id]
    change ∫ p, (p.1 - p.2) ∂(μS.prod μA) = _
    have hp1 : ∫ p : ℝ × ℝ, p.1 ∂(μS.prod μA) = ∫ s, s ∂μS := by
      conv_rhs => rw [← (measurePreserving_fst (μ := μS) (ν := μA)).map_eq]
      exact (integral_map measurable_fst.aemeasurable
        (f := fun s : ℝ ↦ s) aestronglyMeasurable_id).symm
    have hp2 : ∫ p : ℝ × ℝ, p.2 ∂(μS.prod μA) = ∫ a, a ∂μA := by
      conv_rhs => rw [← (measurePreserving_snd (μ := μS) (ν := μA)).map_eq]
      exact (integral_map measurable_snd.aemeasurable
        (f := fun a : ℝ ↦ a) aestronglyMeasurable_id).symm
    rw [integral_sub (hf2.integrable one_le_two) (hg2.integrable one_le_two), hp1, hp2]
  have hvar : variance id ((μS.prod μA).map diff) = variance id μS + variance id μA := by
    rw [variance_id_map hdiff_meas.aemeasurable]
    have hadd : diff = fun p : ℝ × ℝ ↦ p.1 + (-p.2) := funext fun p ↦ sub_eq_add_neg p.1 p.2
    rw [hadd, variance_add_prod (X := fun s : ℝ ↦ s) (Y := fun a : ℝ ↦ -a) hS2 hA2.neg,
      variance_fun_neg]
    rfl
  exact ⟨hμZ2, hmean, hvar⟩

/-- **$L^1$ integrability of the $GI/G/1$ stationary waiting time** for independent
square-integrable service law `μS` and interarrival law `μA` with
$\int s\,\mu_S(\mathrm{d}s) < \int a\,\mu_A(\mathrm{d}a)$. -/
theorem integrable_id_lindleyStationaryMeasure_prod_sub {μS μA : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μA]
    (hS2 : MemLp id 2 μS) (hA2 : MemLp id 2 μA) (hlt : (∫ s, s ∂μS) < ∫ a, a ∂μA) :
    Integrable id (lindleyStationaryMeasure ((μS.prod μA).map (fun p : ℝ × ℝ ↦ p.1 - p.2))) := by
  let μZ := (μS.prod μA).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
  have hprob : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.sub measurable_snd).aemeasurable).mpr
      inferInstance
  obtain ⟨hμZ2, hmean, _⟩ := memLp_and_moments_prod_sub hS2 hA2
  exact integrable_id_lindleyStationaryMeasure hμZ2 (by linarith [hmean])

/-- **Kingman's $GI/G/1$ stationary mean waiting-time upper bound**: for independent service law
`μS` and interarrival law `μA` in $L^2$ with $\mathbb{E}[S] < \mathbb{E}[A]$,
$\mathbb{E}[W] \le (\mathrm{Var}(S) + \mathrm{Var}(A)) / (2(\mathbb{E}[A] - \mathbb{E}[S]))$. -/
theorem integral_id_lindleyStationaryMeasure_prod_sub_le {μS μA : Measure ℝ}
    [IsProbabilityMeasure μS] [IsProbabilityMeasure μA]
    (hS2 : MemLp id 2 μS) (hA2 : MemLp id 2 μA) (hlt : (∫ s, s ∂μS) < ∫ a, a ∂μA) :
    ∫ w, w ∂(lindleyStationaryMeasure ((μS.prod μA).map (fun p : ℝ × ℝ ↦ p.1 - p.2))) ≤
      (variance id μS + variance id μA) / (2 * ((∫ a, a ∂μA) - ∫ s, s ∂μS)) := by
  let μZ := (μS.prod μA).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
  have hprob : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.sub measurable_snd).aemeasurable).mpr
      inferInstance
  obtain ⟨hμZ2, hmean, hvar⟩ := memLp_and_moments_prod_sub hS2 hA2
  have hbound := integral_id_lindleyStationaryMeasure_le_variance_div hμZ2 (by linarith [hmean])
  rwa [hvar, hmean, neg_sub] at hbound

private lemma memLp_and_moments_map_sub {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (c : ℝ) :
    let μZ := μS.map (fun s : ℝ ↦ s - c)
    MemLp id 2 μZ ∧ (∫ z, z ∂μZ = (∫ s, s ∂μS) - c) ∧ variance id μZ = variance id μS := by
  have hmeas : Measurable (fun s : ℝ ↦ s - c) := measurable_id.sub measurable_const
  have hμZ2 : MemLp id 2 (μS.map (fun s : ℝ ↦ s - c)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).mpr
      (hS2.sub (memLp_const c))
  have hmean : ∫ z, z ∂(μS.map (fun s : ℝ ↦ s - c)) = (∫ s, s ∂μS) - c := by
    have hS1 : Integrable (fun s : ℝ ↦ s) μS := hS2.integrable one_le_two
    rw [integral_map hmeas.aemeasurable (f := fun z : ℝ ↦ z) aestronglyMeasurable_id]
    change ∫ s, (s - c) ∂μS = _
    rw [integral_sub hS1 (integrable_const c), integral_const]
    simp
  have hvar : variance id (μS.map (fun s : ℝ ↦ s - c)) = variance id μS := by
    rw [variance_id_map hmeas.aemeasurable,
      variance_sub_const (X := fun s : ℝ ↦ s) aestronglyMeasurable_id c]
    rfl
  exact ⟨hμZ2, hmean, hvar⟩

/-- **$L^1$ integrability of the $D/G/1$ stationary waiting time** for service law `μS` in $L^2$
and deterministic interarrival `c > ∫ s, s ∂μS`. -/
theorem integrable_id_lindleyStationaryMeasure_map_sub {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) {c : ℝ} (hlt : (∫ s, s ∂μS) < c) :
    Integrable id (lindleyStationaryMeasure (μS.map (fun s ↦ s - c))) := by
  let μZ := μS.map (fun s : ℝ ↦ s - c)
  have hprob : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.sub measurable_const).aemeasurable).mpr
      inferInstance
  obtain ⟨hμZ2, hmean, _⟩ := memLp_and_moments_map_sub hS2 c
  exact integrable_id_lindleyStationaryMeasure hμZ2 (by linarith [hmean])

/-- Exact identification of `dg1KingmanWaiting` at `(∫ s, s ∂μS, √Var(S), c)` with
`variance id μS / (2 * (c - ∫ s, s ∂μS))`. -/
theorem dg1KingmanWaiting_eq_variance_div (μS : Measure ℝ) (c : ℝ) :
    dg1KingmanWaiting (∫ s, s ∂μS) (Real.sqrt (variance id μS)) c =
      variance id μS / (2 * (c - ∫ s, s ∂μS)) := by
  rw [dg1KingmanWaiting_def, Real.sq_sqrt (variance_nonneg id μS)]

/-- **Kingman's $D/G/1$ stationary mean waiting-time upper bound** for deterministic interarrival
time `c > ∫ s, s ∂μS`. -/
theorem integral_id_lindleyStationaryMeasure_map_sub_le {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) {c : ℝ} (hlt : (∫ s, s ∂μS) < c) :
    ∫ w, w ∂(lindleyStationaryMeasure (μS.map (fun s ↦ s - c))) ≤
      variance id μS / (2 * (c - ∫ s, s ∂μS)) := by
  let μZ := μS.map (fun s : ℝ ↦ s - c)
  have hprob : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.sub measurable_const).aemeasurable).mpr
      inferInstance
  obtain ⟨hμZ2, hmean, hvar⟩ := memLp_and_moments_map_sub hS2 c
  have hbound := integral_id_lindleyStationaryMeasure_le_variance_div hμZ2 (by linarith [hmean])
  rwa [hvar, hmean, neg_sub] at hbound

/-- **Kingman's $D/G/1$ bound in `dg1KingmanWaiting` form**: the stationary mean waiting time under
deterministic interarrival `c > ∫ s, s ∂μS` is bounded above by
`dg1KingmanWaiting (∫ s, s ∂μS) (Real.sqrt (variance id μS)) c`. -/
theorem integral_id_lindleyStationaryMeasure_map_sub_le_dg1Kingman {μS : Measure ℝ}
    [IsProbabilityMeasure μS] (hS2 : MemLp id 2 μS) {c : ℝ} (hlt : (∫ s, s ∂μS) < c) :
    ∫ w, w ∂(lindleyStationaryMeasure (μS.map (fun s ↦ s - c))) ≤
      dg1KingmanWaiting (∫ s, s ∂μS) (Real.sqrt (variance id μS)) c := by
  rw [dg1KingmanWaiting_eq_variance_div]
  exact integral_id_lindleyStationaryMeasure_map_sub_le hS2 hlt

end KingmanUpperBounds

/-! ### 4. Concrete Sharpness and Gap Benchmark Witnesses -/

section BenchmarkWitnesses

/-- **Deterministic sharpness witness ($\mu_Z = \delta_{-1}$)**: both the exact stationary mean
waiting time and Kingman's upper bound vanish identically, attaining equality $0 = 0$. -/
theorem dirac_neg_one_kingman_bound_witness :
    ∫ w, w ∂(lindleyStationaryMeasure (Measure.dirac (-1 : ℝ))) = 0 ∧
      variance id (Measure.dirac (-1 : ℝ)) /
        (2 * (-(∫ z, z ∂Measure.dirac (-1 : ℝ)))) = 0 := by
  rw [lindleyStationaryMeasure_dirac_neg_one]
  simp [variance_dirac]

/-- **$M/M/1$ Pollaczek–Khinchin vs. Kingman benchmark witness** ($\mu_S = \mathrm{Exp}(2)$,
$\mu_A = \mathrm{Exp}(1)$): the exact stationary mean waiting time equals $1 / 2$, whereas
Kingman's $GI/G/1$ upper bound evaluates to $(1/4 + 1) / (2(1 - 1/2)) = 5 / 4 > 1 / 2$. -/
theorem mm1_expMeasure_kingman_bound_witness :
    let μZ := ((expMeasure 2).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
    ∫ w, w ∂(lindleyStationaryMeasure μZ) = 1 / 2 ∧
      (variance id (expMeasure 2) + variance id (expMeasure 1)) /
        (2 * ((∫ a, a ∂expMeasure 1) - ∫ s, s ∂expMeasure 2)) = 5 / 4 ∧
      ∫ w, w ∂(lindleyStationaryMeasure μZ) <
        (variance id (expMeasure 2) + variance id (expMeasure 1)) /
          (2 * ((∫ a, a ∂expMeasure 1) - ∫ s, s ∂expMeasure 2)) := by
  have hwait : ∫ w, w ∂(lindleyStationaryMeasure
      (((expMeasure 2).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 - p.2))) = 1 / 2 := by
    rw [← mg1IncrementLaw_def, ← mg1StationaryWait_def]
    exact mg1_expMeasure_one_two_witness.2.2.2.1
  have hking : (variance id (expMeasure 2) + variance id (expMeasure 1)) /
      (2 * ((∫ a, a ∂expMeasure 1) - ∫ s, s ∂expMeasure 2)) = 5 / 4 := by
    rw [TauCeti.Probability.variance_id_expMeasure (by norm_num : (0 : ℝ) < 2),
      TauCeti.Probability.variance_id_expMeasure (by norm_num : (0 : ℝ) < 1),
      TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 1),
      TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact ⟨hwait, hking, by linarith⟩

end BenchmarkWitnesses

end ProbabilityTheory

end
