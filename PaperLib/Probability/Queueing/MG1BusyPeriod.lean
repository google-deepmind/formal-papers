module

public import PaperLib.Probability.Queueing.LindleyRegeneration
public import PaperLib.Probability.Queueing.MG1BusyTransform

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Takács's $M/G/1$ Busy-Period Law, Wald Mean, and Stationary Sojourn-Time Transform

This module formalizes the probabilistic $M/G/1$ busy-period distribution, Wald's mean busy-period
formula, Takács's Laplace–Stieltjes transform identity, and the stationary $M/G/1$ sojourn-time
distribution and self-Laplace identity (Takács, *Introduction to the Theory of Queues*, Oxford
University Press, 1962; Asmussen, *Applied Probability and Queues*, 2nd ed., Springer, 2003) under
standard Lean axioms, built on `MG1BusyTransform`, `PollaczekKhinchin`, and `LindleyRegeneration`:

1. **Probabilistic $M/G/1$ busy-period distribution (`mg1BusyPeriodLaw`)**: pathwise construction
   as the service-time sum over the first zero-return cycle of the $M/G/1$ random walk on the
   i.i.d. product sequence space `ℕ → ℝ × ℝ` with step law `μS.prod (expMeasure lam)`, Wald's mean
   busy-period formula `E[B] = E[S] / (1 - ρ)`, Takács's Laplace–Stieltjes transform identity
   `serviceLaplace (mg1BusyPeriodLaw lam μS) s = mg1BusyLaplace lam μS s` via finite-horizon
   exponential-martingale stopping and memoryless exponential overshoot integration, and agreement
   of first and second Laplace–Stieltjes derivatives on `(0, ∞)`.
2. **Stationary $M/G/1$ sojourn-time distribution (`mg1SojournLaw`)**: additive convolution of
   `mg1StationaryWait lam μS` and `μS`, multiplicative Laplace–Stieltjes transform factorization,
   the self-Laplace identity `serviceLaplace (mg1SojournLaw lam μS) lam = 1 - ρ`, and closed-form
   $M/M/1$ and $M/D/1$ specializations and witnesses.

## Main declarations

* `ProbabilityTheory.mg1BusyPeriodLaw`, `ProbabilityTheory.isProbabilityMeasure_mg1BusyPeriodLaw`,
  `ProbabilityTheory.mg1BusyPeriodLaw_Iio_zero`,
  `ProbabilityTheory.integrable_id_mg1BusyPeriodLaw`,
  `ProbabilityTheory.integral_id_mg1BusyPeriodLaw`,
  `ProbabilityTheory.serviceLaplace_mg1BusyPeriodLaw`,
  `ProbabilityTheory.serviceLaplaceDeriv1_mg1BusyPeriodLaw`,
  `ProbabilityTheory.serviceLaplaceDeriv2_mg1BusyPeriodLaw`.
* `ProbabilityTheory.mg1SojournLaw`, `ProbabilityTheory.isProbabilityMeasure_mg1SojournLaw`,
  `ProbabilityTheory.mg1SojournLaw_Iio_zero`, `ProbabilityTheory.serviceLaplace_mg1SojournLaw`,
  `ProbabilityTheory.serviceLaplace_mg1SojournLaw_self`.
* `ProbabilityTheory.mg1_busyPeriod_expMeasure_witness`,
  `ProbabilityTheory.mg1_busyPeriod_dirac_witness`.

## References

* Yoshiaki Inoue, Michel Mandjes, Liron Ravner, *Structure-Aware Online Optimization of the Age
  of Information with Unknown System Statistics*, arXiv:2610.13142 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Probabilistic $M/G/1$ Busy-Period Law, Wald Mean, and Takács Laplace Identity -/

section BusyPeriodLaw

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rw [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]
  exact hsupp

private lemma integrable_exp_neg_mul_of_Iio_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun u ↦ Real.exp (-(θ * u))) μ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_Iio_zero hsupp] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hθ hu)

private abbrev mg1StepSpace := ℕ → ℝ × ℝ

private def mg1StepLaw (lam : ℝ) (μS : Measure ℝ) : Measure mg1StepSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ μS.prod (expMeasure lam))

private def mg1StepToWalk (ω : mg1StepSpace) : WalkStepSpace :=
  fun n ↦ (ω n).1 - (ω n).2

private def mg1BusySum (ω : mg1StepSpace) : ℝ :=
  ∑ k ∈ Finset.range (lindleyWalkCycleLen (mg1StepToWalk ω)), (ω k).1

private lemma measurable_mg1StepToWalk : Measurable mg1StepToWalk :=
  measurable_pi_iff.mpr fun n ↦
    (measurable_fst.comp (measurable_pi_apply n)).sub (measurable_snd.comp (measurable_pi_apply n))

private lemma measurable_mg1BusySum : Measurable mg1BusySum := fun s hs ↦ by
  rw [show mg1BusySum ⁻¹' s = ⋃ m : ℕ,
      (lindleyWalkCycleLen ∘ mg1StepToWalk) ⁻¹' {m} ∩
        (fun ω : mg1StepSpace ↦ ∑ k ∈ Finset.range m, (ω k).1) ⁻¹' s by
    ext ω; simp [mg1BusySum]]
  exact MeasurableSet.iUnion fun m ↦
    ((measurable_lindleyWalkCycleLen.comp measurable_mg1StepToWalk) (.singleton m)).inter
      ((Finset.measurable_sum _ fun k _ ↦ measurable_fst.comp (measurable_pi_apply k)) hs)

/-- The $M/G/1$ busy-period distribution: for `0 < lam`, the pushforward of the i.i.d. service and
interarrival product sequence measure `Measure.infinitePi (fun _ : ℕ ↦ μS.prod (expMeasure lam))`
under `ω ↦ ∑ k ∈ Finset.range (lindleyWalkCycleLen (fun n ↦ (ω n).1 - (ω n).2)), (ω k).1`, and
`μS` for `lam ≤ 0`. -/
def mg1BusyPeriodLaw (lam : ℝ) (μS : Measure ℝ) : Measure ℝ :=
  if 0 < lam then
    (Measure.infinitePi (fun _ : ℕ ↦ μS.prod (expMeasure lam))).map
      (fun ω : ℕ → ℝ × ℝ ↦
        ∑ k ∈ Finset.range (lindleyWalkCycleLen (fun n ↦ (ω n).1 - (ω n).2)), (ω k).1)
  else μS

/-- Definitional unfolding of `ProbabilityTheory.mg1BusyPeriodLaw`. -/
lemma mg1BusyPeriodLaw_def (lam : ℝ) (μS : Measure ℝ) :
    mg1BusyPeriodLaw lam μS =
      if 0 < lam then
        (Measure.infinitePi (fun _ : ℕ ↦ μS.prod (expMeasure lam))).map
          (fun ω : ℕ → ℝ × ℝ ↦
            ∑ k ∈ Finset.range (lindleyWalkCycleLen (fun n ↦ (ω n).1 - (ω n).2)), (ω k).1)
      else μS := by rfl

/-- Reduction of `mg1BusyPeriodLaw lam μS` for `0 < lam`. -/
lemma mg1BusyPeriodLaw_of_pos {lam : ℝ} (hlam : 0 < lam) (μS : Measure ℝ) :
    mg1BusyPeriodLaw lam μS =
      (Measure.infinitePi (fun _ : ℕ ↦ μS.prod (expMeasure lam))).map
        (fun ω : ℕ → ℝ × ℝ ↦
          ∑ k ∈ Finset.range (lindleyWalkCycleLen (fun n ↦ (ω n).1 - (ω n).2)), (ω k).1) := by
  rw [mg1BusyPeriodLaw_def, ite_eq_left_iff.mpr fun h ↦ absurd hlam h]

/-- Reduction of `mg1BusyPeriodLaw lam μS` for `lam ≤ 0`. -/
lemma mg1BusyPeriodLaw_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (μS : Measure ℝ) :
    mg1BusyPeriodLaw lam μS = μS := by
  rw [mg1BusyPeriodLaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)]

/-- At `lam = 0`, `mg1BusyPeriodLaw 0 μS = μS`. -/
@[simp, grind =]
lemma mg1BusyPeriodLaw_zero_left (μS : Measure ℝ) : mg1BusyPeriodLaw 0 μS = μS :=
  mg1BusyPeriodLaw_of_nonpos le_rfl μS

private lemma mg1BusyPeriodLaw_eq_map_mg1BusySum {lam : ℝ} (hlam : 0 < lam) (μS : Measure ℝ) :
    mg1BusyPeriodLaw lam μS = (mg1StepLaw lam μS).map mg1BusySum :=
  mg1BusyPeriodLaw_of_pos hlam μS

private lemma map_mg1StepToWalk {μS : Measure ℝ} [IsProbabilityMeasure μS] {lam : ℝ}
    (hlam : 0 < lam) :
    (mg1StepLaw lam μS).map mg1StepToWalk = walkStepLaw (mg1IncrementLaw lam μS) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hm := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ μS.prod (expMeasure lam))
    (f := fun _ (p : ℝ × ℝ) ↦ p.1 - p.2) (fun _ ↦ measurable_fst.sub measurable_snd)
  rw [mg1StepLaw, show mg1StepToWalk = fun (ω : ℕ → ℝ × ℝ) (n : ℕ) ↦ (ω n).1 - (ω n).2 from rfl,
    hm, walkStepLaw_def]
  simp only [mg1IncrementLaw_def]

/-- For any probability measure `μS` and `lam : ℝ`, `mg1BusyPeriodLaw lam μS` is a probability
measure. -/
theorem isProbabilityMeasure_mg1BusyPeriodLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (lam : ℝ) : IsProbabilityMeasure (mg1BusyPeriodLaw lam μS) := by
  by_cases hlam : 0 < lam
  · have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    rw [mg1BusyPeriodLaw_eq_map_mg1BusySum hlam]
    exact ⟨by rw [Measure.map_apply measurable_mg1BusySum MeasurableSet.univ, mg1StepLaw]; simp⟩
  · rw [mg1BusyPeriodLaw_of_nonpos (not_lt.mp hlam)]; infer_instance

private lemma map_eval_fst_mg1StepLaw {μS : Measure ℝ} [IsProbabilityMeasure μS] {lam : ℝ}
    (hlam : 0 < lam) (k : ℕ) :
    (mg1StepLaw lam μS).map (fun ω ↦ (ω k).1) = μS := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have h1 : (mg1StepLaw lam μS).map (fun ω ↦ ω k) = μS.prod (expMeasure lam) :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μS.prod (expMeasure lam)) k
  have h2 : ((mg1StepLaw lam μS).map (fun ω ↦ ω k)).map Prod.fst =
      (mg1StepLaw lam μS).map (fun ω ↦ (ω k).1) :=
    Measure.map_map measurable_fst (measurable_pi_apply k)
  rw [← h2, h1]
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext p; simp,
    Measure.prod_prod, measure_univ, mul_one]

private lemma ae_service_nonneg_mg1StepLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂mg1StepLaw lam μS, ∀ k : ℕ, 0 ≤ (ω k).1 := by
  rw [ae_all_iff]; intro k
  have hev : ∀ᵐ x ∂((mg1StepLaw lam μS).map (fun ω ↦ (ω k).1)), 0 ≤ x := by
    rw [map_eval_fst_mg1StepLaw hlam k]; exact ae_nonneg_of_Iio_zero hsupp
  exact (ae_map_iff (measurable_fst.comp (measurable_pi_apply k)).aemeasurable
    measurableSet_Ici).mp hev

/-- For a probability measure `μS` supported on `[0, ∞)` and any `lam : ℝ`,
`mg1BusyPeriodLaw lam μS` assigns zero mass to `(-∞, 0)`. -/
theorem mg1BusyPeriodLaw_Iio_zero {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (lam : ℝ) :
    mg1BusyPeriodLaw lam μS (Set.Iio 0) = 0 := by
  by_cases hlam : 0 < lam
  · have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    rw [mg1BusyPeriodLaw_eq_map_mg1BusySum hlam,
      Measure.map_apply measurable_mg1BusySum measurableSet_Iio,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_service_nonneg_mg1StepLaw hsupp hlam] with ω hnn
    simp only [Set.mem_preimage, Set.mem_Iio, not_lt]
    exact Finset.sum_nonneg fun k _ ↦ hnn k
  · rw [mg1BusyPeriodLaw_of_nonpos (not_lt.mp hlam)]; exact hsupp

private lemma measurableSet_lindleyFirstReturnWalk_ne_top :
    MeasurableSet {w : WalkStepSpace | lindleyFirstReturnWalk w ≠ ⊤} := by
  rw [show {w : WalkStepSpace | lindleyFirstReturnWalk w ≠ ⊤} =
      (⋃ n : ℕ, {w : WalkStepSpace | (n : WithTop ℕ) < lindleyFirstReturnWalk w}ᶜ) by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff, not_lt]
    exact ⟨fun h ↦ let ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h; ⟨m, hm ▸ le_rfl⟩,
      fun ⟨m, hm⟩ ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hm⟩]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rw [show {w : WalkStepSpace | (n : WithTop ℕ) < lindleyFirstReturnWalk w} =
      ⋂ j ∈ Finset.Icc 1 n, {w : WalkStepSpace | 0 < walkPartialSum j w} by
    ext w; simp [lt_lindleyFirstReturnWalk_iff]]
  exact (Finset.measurableSet_biInter _ fun j _ ↦
    measurableSet_lt measurable_const (measurable_walkPartialSum j)).compl

private lemma lintegral_mg1BusySum {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    ∫⁻ ω, ENNReal.ofReal (mg1BusySum ω) ∂(mg1StepLaw lam μS) =
      ENNReal.ofReal ((∫ u, u ∂μS) / (1 - mg1TrafficIntensity lam μS)) := by
  let P := mg1StepLaw lam μS
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam
  let Z := mg1StepToWalk
  let τ : mg1StepSpace → WithTop ℕ := lindleyFirstReturnWalk ∘ Z
  have hZ_law : P.map Z = walkStepLaw (mg1IncrementLaw lam μS) := map_mg1StepToWalk hlam
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    have h1 := ae_lindleyFirstReturnWalk_ne_top (integrable_id_mg1IncrementLaw hlam hS)
      (integral_id_mg1IncrementLaw_neg hlam hS hrho)
    rw [← hZ_law] at h1
    exact (ae_map_iff measurable_mg1StepToWalk.aemeasurable
      measurableSet_lindleyFirstReturnWalk_ne_top).mp h1
  have hlt_meas (k : ℕ) : MeasurableSet {ω : mg1StepSpace | (k : WithTop ℕ) < τ ω} := by
    rw [show {ω : mg1StepSpace | (k : WithTop ℕ) < τ ω} =
        ⋂ j ∈ Finset.Icc 1 k, {ω | 0 < walkPartialSum j (Z ω)} by
      ext ω; simp [τ, lt_lindleyFirstReturnWalk_iff]]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt measurable_const
        ((measurable_walkPartialSum j).comp measurable_mg1StepToWalk)
  let fn (k : ℕ) : mg1StepSpace → ℝ≥0∞ :=
    {ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ ENNReal.ofReal ((ω' k).1))
  have hsum_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (mg1BusySum ω) = ∑' k : ℕ, fn k ω := by
    filter_upwards [ae_service_nonneg_mg1StepLaw hsupp hlam, hτ_fin] with ω hnn hfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hlen : lindleyWalkCycleLen (Z ω) = m := by
      rw [lindleyWalkCycleLen_def]; change (τ ω).untopD 0 = m; rw [← hm, WithTop.untopD_coe]
    rw [mg1BusySum, hlen, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnn k),
      tsum_eq_sum (s := Finset.range m) (fun k hk ↦ by
        have hge : ¬ (k : WithTop ℕ) < τ ω :=
          hm ▸ not_lt.mpr (WithTop.coe_le_coe.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)))
        exact Set.indicator_of_notMem hge _)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : (k : WithTop ℕ) < τ ω := hm ▸ WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk)
    exact (Set.indicator_of_mem hlt (fun ω' : mg1StepSpace ↦ ENNReal.ofReal ((ω' k).1))).symm
  have hfn_meas (k : ℕ) : AEMeasurable (fn k) P :=
    ((ENNReal.measurable_ofReal.comp (measurable_fst.comp (measurable_pi_apply k))).indicator
      (hlt_meas k)).aemeasurable
  rw [lintegral_congr_ae hsum_ae, lintegral_tsum hfn_meas]
  let X : ℕ → mg1StepSpace → ℝ × ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hterm (k : ℕ) :
      ∫⁻ ω, fn k ω ∂P =
        P {ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'} * ∫⁻ u, ENNReal.ofReal u ∂μS := by
    have hind : Indep (blockSigma X (Set.Iio k)) (blockSigma X ({k} : Set ℕ)) P :=
      indep_blockSigma_of_disjoint hX_indep hX_meas (Set.disjoint_singleton_right.mpr (lt_irrefl k))
    have hm1 : Measurable[blockSigma X (Set.Iio k)]
        ({ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
      refine Measurable.indicator measurable_const ?_
      rw [show {ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'} =
          ⋂ j ∈ Finset.Icc 1 k, {ω' | 0 < walkPartialSum j (Z ω')} by
        ext ω'; simp [τ, lt_lindleyFirstReturnWalk_iff]]
      refine Finset.measurableSet_biInter _ fun j hj ↦ measurableSet_lt measurable_const ?_
      simp_rw [walkPartialSum_def]
      exact Finset.measurable_sum _ fun i hi ↦ (measurable_fst.sub measurable_snd).comp
        (measurable_blockSigma_of_mem (Z := X) ((Finset.mem_range.mp hi).trans_le
          (Finset.mem_Icc.mp hj).2))
    have hm2 : Measurable[blockSigma X ({k} : Set ℕ)]
        (fun ω' : mg1StepSpace ↦ ENNReal.ofReal ((ω' k).1)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).comp
        (measurable_blockSigma_of_mem (Z := X) (Set.mem_singleton k))
    have hprod_ind : fn k = fun ω' ↦ ({ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω') * ENNReal.ofReal ((ω' k).1) := by
      ext ω'; by_cases hmem : ω' ∈ {ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'} <;> simp [fn, hmem]
    rw [hprod_ind, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (blockSigma_le _ fun _ _ ↦ hX_meas _) (blockSigma_le _ fun _ _ ↦ hX_meas _) hind hm1 hm2,
      lintegral_indicator (hlt_meas k), lintegral_const, Measure.restrict_apply_univ, one_mul]
    congr 1
    rw [← map_eval_fst_mg1StepLaw (μS := μS) hlam k, lintegral_map ENNReal.measurable_ofReal
      (by fun_prop : Measurable fun ω : mg1StepSpace ↦ (ω k).1)]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have htsum_len : (∑' k : ℕ, P {ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'}) =
      ENNReal.ofReal ((1 - mg1TrafficIntensity lam μS)⁻¹) := by
    have _ : IsProbabilityMeasure (mg1StationaryWait lam μS) :=
      isProbabilityMeasure_mg1StationaryWait hlam
    have hmeas_lt (k : ℕ) :
        MeasurableSet {w : WalkStepSpace | (k : WithTop ℕ) < lindleyFirstReturnWalk w} := by
      rw [show {w : WalkStepSpace | (k : WithTop ℕ) < lindleyFirstReturnWalk w} =
          ⋂ j ∈ Finset.Icc 1 k, {w | 0 < walkPartialSum j w} by
        ext w; simp [lt_lindleyFirstReturnWalk_iff]]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_lt measurable_const (measurable_walkPartialSum j)
    have hts := tsum_walkStepLaw_lt_firstReturn_and_mem (integrable_id_mg1IncrementLaw hlam hS)
      (integral_id_mg1IncrementLaw_neg hlam hS hrho) MeasurableSet.univ
    simp only [Set.mem_univ, and_true, ← mg1StationaryWait_def, measure_univ, mul_one] at hts
    have hcongr : (∑' k : ℕ, P {ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'}) =
        ∑' k : ℕ, walkStepLaw (mg1IncrementLaw lam μS)
          {w : WalkStepSpace | (k : WithTop ℕ) < lindleyFirstReturnWalk w} :=
      tsum_congr fun k ↦ by
        rw [← hZ_law, Measure.map_apply measurable_mg1StepToWalk (hmeas_lt k)]; rfl
    have hreal := mg1StationaryWait_real_singleton_zero hsupp hlam hS hrho
    have hm0 : mg1StationaryWait lam μS {0} = ENNReal.ofReal (1 - mg1TrafficIntensity lam μS) := by
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcongr, hts, hm0, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hrho)]
  have hS_lin : ∫⁻ u, ENNReal.ofReal u ∂μS = ENNReal.ofReal (∫ u, u ∂μS) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_nonneg_of_Iio_zero hsupp) hS.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    have hfin := hS.2
    rw [hasFiniteIntegral_def] at hfin
    refine ne_top_of_le_ne_top hfin.ne (lintegral_mono fun u ↦ ?_)
    by_cases hu : 0 ≤ u
    · simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hu]
    · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hu)]
  rw [htsum_len, hS_lin, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hrho.le)),
    inv_mul_eq_div]

/-- **Wald's integrability theorem for the $M/G/1$ busy period**: under nonnegative service times
with `id ∈ L¹(μS)` and subcritical traffic intensity `ρ < 1`, `id ∈ L¹(mg1BusyPeriodLaw lam μS)`. -/
theorem integrable_id_mg1BusyPeriodLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    Integrable id (mg1BusyPeriodLaw lam μS) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simpa using hS
  · have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam_pos
    rw [mg1BusyPeriodLaw_eq_map_mg1BusySum hlam_pos,
      integrable_map_measure aestronglyMeasurable_id measurable_mg1BusySum.aemeasurable]
    refine ⟨measurable_mg1BusySum.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hae : ∀ᵐ ω ∂mg1StepLaw lam μS,
        ‖(id ∘ mg1BusySum) ω‖ₑ = ENNReal.ofReal (mg1BusySum ω) := by
      filter_upwards [ae_service_nonneg_mg1StepLaw hsupp hlam_pos] with ω hnn
      have hsum_nn : 0 ≤ mg1BusySum ω := Finset.sum_nonneg fun k _ ↦ hnn k
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hsum_nn]
    rw [lintegral_congr_ae hae, lintegral_mg1BusySum hsupp hlam_pos hS hrho]
    exact ENNReal.ofReal_lt_top

/-- **Wald's mean busy-period formula**: under nonnegative service times with `id ∈ L¹(μS)` and
subcritical traffic intensity `ρ < 1`,
`∫ b, b ∂(mg1BusyPeriodLaw lam μS) = (∫ u, u ∂μS) / (1 - mg1TrafficIntensity lam μS)`. -/
theorem integral_id_mg1BusyPeriodLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    ∫ b, b ∂(mg1BusyPeriodLaw lam μS) =
      (∫ u, u ∂μS) / (1 - mg1TrafficIntensity lam μS) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp [mg1TrafficIntensity_def]
  · have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam_pos
    have hint := integrable_id_mg1BusyPeriodLaw hsupp hlam_pos.le hS hrho
    have hnn : ∀ᵐ b ∂mg1BusyPeriodLaw lam μS, 0 ≤ b :=
      ae_nonneg_of_Iio_zero (mg1BusyPeriodLaw_Iio_zero hsupp lam)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
      mg1BusyPeriodLaw_eq_map_mg1BusySum hlam_pos,
      lintegral_map ENNReal.measurable_ofReal measurable_mg1BusySum,
      lintegral_mg1BusySum hsupp hlam_pos hS hrho,
      ENNReal.toReal_ofReal (div_nonneg
        (integral_nonneg_of_ae (ae_nonneg_of_Iio_zero hsupp)) (sub_nonneg.mpr hrho.le))]

private lemma setIntegral_Ici_exp_mul_expMeasure {lam t u : ℝ} (hlam : 0 < lam) (ht : t < lam)
    (hu : 0 ≤ u) :
    ∫ a in Set.Ici u, Real.exp (t * a) ∂(expMeasure lam) =
      (lam / (lam - t)) * Real.exp ((t - lam) * u) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hIoi_eq : Measure.restrict (expMeasure lam) (Set.Ici u) =
      Measure.restrict (expMeasure lam) (Set.Ioi u) := by
    ext A hA; rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← Set.Ioi_union_left,
      Set.inter_union_distrib_left]
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono Set.subset_union_left)
    rw [measure_mono_null Set.inter_subset_right (measure_singleton (μ := expMeasure lam) u),
      add_zero]
  have htail_ne : expMeasure lam (Set.Ioi u) ≠ 0 := by
    rw [measure_Ioi_expMeasure hlam u, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcond_eq : Measure.restrict (expMeasure lam) (Set.Ioi u) =
      expMeasure lam (Set.Ioi u) • cond (expMeasure lam) (Set.Ioi u) := by
    ext A hA; rw [smul_apply, smul_eq_mul, cond_apply measurableSet_Ioi, ← mul_assoc,
      ENNReal.mul_inv_cancel htail_ne (measure_ne_top _ _), one_mul,
      Measure.restrict_apply hA, Set.inter_comm]
  have hint_sub : ∫ y, Real.exp (t * (y + u)) ∂((cond (expMeasure lam) (Set.Ioi u)).map
      (fun a ↦ a - u)) = (lam / (lam - t)) * Real.exp (t * u) := by
    rw [map_sub_cond_expMeasure hlam hu, show (fun y : ℝ ↦ Real.exp (t * (y + u))) =
      fun y ↦ Real.exp (t * u) * Real.exp (t * y) by ext y; rw [← Real.exp_add]; congr 1; ring,
      integral_const_mul, show ∫ y, Real.exp (t * y) ∂(expMeasure lam) = lam / (lam - t) by
        simpa [mgf] using mgf_id_expMeasure hlam ht, mul_comm]
  rw [integral_map (by fun_prop) (by fun_prop)] at hint_sub; simp only [sub_add_cancel] at hint_sub
  rw [hIoi_eq, hcond_eq, integral_smul_measure, smul_eq_mul, ← measureReal_def,
    measureReal_Ioi_expMeasure hlam u, ite_eq_left_iff.mpr fun h ↦ absurd hu h, hint_sub]
  calc Real.exp (-(lam * u)) * (lam / (lam - t) * Real.exp (t * u))
      = lam / (lam - t) * (Real.exp (-(lam * u)) * Real.exp (t * u)) := by ring
    _ = (lam / (lam - t)) * Real.exp ((t - lam) * u) := by
        congr 1; rw [← Real.exp_add]; congr 1; ring

private lemma integral_sum_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ) ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

/-- **Takács's Laplace–Stieltjes transform theorem for the $M/G/1$ busy period**: under nonnegative
service times with `id ∈ L¹(μS)`, arrival rate `lam ≥ 0`, and subcritical traffic intensity
`mg1TrafficIntensity lam μS < 1`, for every `s ≥ 0`,
`serviceLaplace (mg1BusyPeriodLaw lam μS) s = mg1BusyLaplace lam μS s`. -/
theorem serviceLaplace_mg1BusyPeriodLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) (hs : 0 ≤ s) :
    serviceLaplace (mg1BusyPeriodLaw lam μS) s = mg1BusyLaplace lam μS s := by
  have _ : IsProbabilityMeasure (mg1BusyPeriodLaw lam μS) :=
    isProbabilityMeasure_mg1BusyPeriodLaw lam
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [mg1BusyPeriodLaw_zero_left, mg1BusyLaplace_zero_left hsupp hs]
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [serviceLaplace_zero, mg1BusyLaplace_zero_right hsupp hlam_pos.le hS hrho]
  let P := mg1StepLaw lam μS
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam_pos
  have _ : IsProbabilityMeasure P := by dsimp [P, mg1StepLaw]; infer_instance
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam_pos
  let x := mg1BusyLaplace lam μS s
  have hx_pos : 0 < x := mg1BusyLaplace_pos hsupp hlam_pos.le hs_pos.le (Or.inr hs_pos)
  have hx_mem := mg1BusyLaplace_mem_Icc lam μS s
  let θ := s + lam * (1 - x); let r := θ - s
  have hθ_pos : 0 < θ :=
    add_pos_of_pos_of_nonneg hs_pos (mul_nonneg hlam_pos.le (by linarith [hx_mem.2]))
  have hr_eq : r = lam * (1 - x) := by dsimp [r, θ]; ring
  have hr_nn : 0 ≤ r := hr_eq ▸ mul_nonneg hlam_pos.le (by linarith [hx_mem.2])
  have hr_lt : r < lam := by rw [hr_eq]; nlinarith [hx_pos]
  have hlam_div : lam / (lam - r) = x⁻¹ := by
    rw [show lam - r = lam * x by rw [hr_eq]; ring, div_mul_eq_div_div, div_self hlam_pos.ne',
      one_div]
  let Z := mg1StepToWalk; let τ : mg1StepSpace → WithTop ℕ := lindleyFirstReturnWalk ∘ Z
  let fStep (p : ℝ × ℝ) : ℝ := Real.exp (-(θ * p.1) + r * p.2)
  have hfStep_meas : Measurable fStep := by fun_prop
  have hfStep_int : Integrable fStep (μS.prod (expMeasure lam)) := by
    rw [show fStep = fun p : ℝ × ℝ ↦ Real.exp (-(θ * p.1)) * Real.exp (r * p.2) by
      ext p; simp [fStep, Real.exp_add]]
    exact (integrable_exp_neg_mul_of_Iio_zero hsupp hθ_pos.le).mul_prod
      ((integrable_exp_mul_expMeasure_iff hlam_pos).mpr hr_lt)
  have hfStep_one : ∫ p, fStep p ∂(μS.prod (expMeasure lam)) = 1 := by
    have hfact : ∫ p, fStep p ∂(μS.prod (expMeasure lam)) =
        (∫ u, Real.exp (-(θ * u)) ∂μS) * ∫ a, Real.exp (r * a) ∂(expMeasure lam) := by
      simpa [fStep, Real.exp_add] using integral_prod_mul (μ := μS) (ν := expMeasure lam)
        (fun u ↦ Real.exp (-(θ * u))) (fun a ↦ Real.exp (r * a))
    have hmgf : ∫ a, Real.exp (r * a) ∂(expMeasure lam) = x⁻¹ := by
      rw [show ∫ a, Real.exp (r * a) ∂(expMeasure lam) = lam / (lam - r) by
        simpa [mgf] using mgf_id_expMeasure hlam_pos hr_lt, hlam_div]
    rw [hfact, ← serviceLaplace_apply,
      (mg1BusyLaplace_fixedPoint hsupp hlam_pos.le hs_pos.le (Or.inr hs_pos)).symm,
      hmgf, mul_inv_cancel₀ hx_pos.ne']
  let M (n : ℕ) (ω : mg1StepSpace) : ℝ := ∏ k ∈ Finset.range n, fStep (ω k)
  let X : ℕ → mg1StepSpace → ℝ × ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hP_eval (k : ℕ) : P.map (fun ω ↦ ω k) = μS.prod (expMeasure lam) :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μS.prod (expMeasure lam)) k
  have hM_eq (n : ℕ) (ω : mg1StepSpace) :
      M n ω = Real.exp (-(s * ∑ k ∈ Finset.range n, (ω k).1) - r * walkPartialSum n (Z ω)) := by
    dsimp [M, fStep]; rw [← Real.exp_sum]; congr 1
    rw [walkPartialSum_def]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [Z, mg1StepToWalk, r]; ring
  have hM_block (n : ℕ) : Measurable[blockSigma X (Set.Iio n)] (M n) :=
    Finset.measurable_prod _ fun k hk ↦ hfStep_meas.comp
      (measurable_blockSigma_of_mem (Z := X) (Finset.mem_range.mp hk))
  have hlt_block (n : ℕ) : MeasurableSet[blockSigma X (Set.Iio n)]
      {ω : mg1StepSpace | (n : WithTop ℕ) < τ ω} := by
    rw [show {ω : mg1StepSpace | (n : WithTop ℕ) < τ ω} =
        ⋂ j ∈ Finset.Icc 1 n, {ω | 0 < walkPartialSum j (Z ω)} by
      ext ω; simp [τ, lt_lindleyFirstReturnWalk_iff]]
    refine Finset.measurableSet_biInter _ fun j hj ↦ measurableSet_lt measurable_const ?_
    simp_rw [walkPartialSum_def]
    exact Finset.measurable_sum _ fun i hi ↦ (measurable_fst.sub measurable_snd).comp
      (measurable_blockSigma_of_mem (Z := X) ((Finset.mem_range.mp hi).trans_le
        (Finset.mem_Icc.mp hj).2))
  have hlt_meas (n : ℕ) : MeasurableSet {ω : mg1StepSpace | (n : WithTop ℕ) < τ ω} :=
    blockSigma_le _ (fun _ _ ↦ hX_meas _) _ (hlt_block n)
  have htau_ge_one (ω : mg1StepSpace) : ((1 : ℕ) : WithTop ℕ) ≤ τ ω := by
    change ((1 : ℕ) : WithTop ℕ) ≤ lindleyFirstReturnWalk (Z ω)
    rw [lindleyFirstReturnWalk_def]
    exact Function.start_le_hittingAfter (fun n ↦ lindleyWait 0 (Z ω) (fun _ ↦ 0) n) {0} 1
  have heq_meas (m : ℕ) : MeasurableSet {ω : mg1StepSpace | τ ω = (m : WithTop ℕ)} := by
    cases m with
    | zero =>
      rw [show {ω : mg1StepSpace | τ ω = ((0 : ℕ) : WithTop ℕ)} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h0; have hge := htau_ge_one ω; rw [h0] at hge
        exact absurd (WithTop.coe_le_coe.mp hge) (by omega)]
      exact MeasurableSet.empty
    | succ k =>
      let m1 : ℕ := k + 1
      rw [show {ω : mg1StepSpace | τ ω = (m1 : WithTop ℕ)} =
          {ω | (k : WithTop ℕ) < τ ω} \ {ω | (m1 : WithTop ℕ) < τ ω} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
        cases τ ω with
        | top => simp
        | coe r_idx =>
          exact ⟨fun h ↦ by
              have hr : r_idx = m1 := WithTop.coe_inj.mp h
              exact ⟨WithTop.coe_lt_coe.mpr (hr ▸ Nat.lt_succ_self k),
                WithTop.coe_le_coe.mpr (hr ▸ le_rfl)⟩,
            fun ⟨h1, h2⟩ ↦ WithTop.coe_inj.mpr (Nat.le_antisymm
              (WithTop.coe_le_coe.mp h2) (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp h1)))⟩]
      exact (hlt_meas k).diff (hlt_meas m1)
  have hM_int (n : ℕ) : Integrable (M n) P := by
    induction n with
    | zero => simp [M]
    | succ k ih =>
      have hind : IndepFun (M k) (fun ω ↦ fStep (ω k)) P :=
        indepFun_of_measurable_blockSigma (hX_indep.precomp Subtype.val_injective)
          (fun i _ ↦ hX_meas i) (Set.disjoint_singleton_right.mpr (lt_irrefl k)) (hM_block k)
          (hfStep_meas.comp (measurable_blockSigma_of_mem (Z := X) (Set.mem_singleton k)))
      have hf_k : Integrable (fun ω : mg1StepSpace ↦ fStep (ω k)) P := by
        have h1 : Integrable fStep (P.map (fun ω ↦ ω k)) := hP_eval k ▸ hfStep_int
        exact (integrable_map_measure hfStep_meas.aestronglyMeasurable
          (measurable_pi_apply k).aemeasurable).mp h1
      rw [show M (k + 1) = fun ω ↦ M k ω * fStep (ω k) by ext ω; simp [M, Finset.prod_range_succ]]
      exact hind.integrable_mul ih hf_k
  have hstop_step (k : ℕ) :
      ∫ ω in {ω' | (k : WithTop ℕ) < τ ω'}, M k ω ∂P =
        (∫ ω in {ω' | τ ω' = ((k + 1 : ℕ) : WithTop ℕ)}, M (k + 1) ω ∂P) +
          ∫ ω in {ω' | ((k + 1 : ℕ) : WithTop ℕ) < τ ω'}, M (k + 1) ω ∂P := by
    have hind : IndepFun ({ω' | (k : WithTop ℕ) < τ ω'}.indicator (M k))
        (fun ω ↦ fStep (ω k)) P :=
      indepFun_of_measurable_blockSigma (hX_indep.precomp Subtype.val_injective)
        (fun i _ ↦ hX_meas i) (Set.disjoint_singleton_right.mpr (lt_irrefl k))
        ((hM_block k).indicator (hlt_block k))
        (hfStep_meas.comp (measurable_blockSigma_of_mem (Z := X) (Set.mem_singleton k)))
    have hf_k_one : ∫ ω, fStep (ω k) ∂P = 1 := by
      rw [← integral_map (measurable_pi_apply k).aemeasurable hfStep_meas.aestronglyMeasurable,
        hP_eval k, hfStep_one]
    have hmul_eq : ∫ ω in {ω' | (k : WithTop ℕ) < τ ω'}, M (k + 1) ω ∂P =
        ∫ ω in {ω' | (k : WithTop ℕ) < τ ω'}, M k ω ∂P := by
      rw [← integral_indicator (hlt_meas k), ← integral_indicator (hlt_meas k),
        show {ω' | (k : WithTop ℕ) < τ ω'}.indicator (M (k + 1)) =
          fun ω ↦ {ω' | (k : WithTop ℕ) < τ ω'}.indicator (M k) ω * fStep (ω k) by
          ext ω; by_cases hω : ω ∈ {ω' | (k : WithTop ℕ) < τ ω'} <;>
            simp [hω, M, Finset.prod_range_succ],
        hind.integral_fun_mul_eq_mul_integral
          (((hM_int k).indicator (hlt_meas k)).aestronglyMeasurable)
          (hfStep_meas.comp (measurable_pi_apply k)).aestronglyMeasurable,
        hf_k_one, mul_one]
    have hpart : {ω' : mg1StepSpace | (k : WithTop ℕ) < τ ω'} =
        {ω' | τ ω' = ((k + 1 : ℕ) : WithTop ℕ)} ∪
          {ω' | ((k + 1 : ℕ) : WithTop ℕ) < τ ω'} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
      cases τ ω with
      | top => simp
      | coe r_idx =>
        exact ⟨fun h ↦ by
            have hr := WithTop.coe_lt_coe.mp h
            rcases (Nat.succ_le_of_lt hr).eq_or_lt with heq | hlt
            · exact Or.inl (WithTop.coe_inj.mpr heq.symm)
            · exact Or.inr (WithTop.coe_lt_coe.mpr hlt),
          fun h ↦ h.elim (fun heq ↦ heq ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
            (fun hlt ↦ (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)).trans hlt)⟩
    have hdisj : Disjoint {ω' : mg1StepSpace | τ ω' = ((k + 1 : ℕ) : WithTop ℕ)}
        {ω' | ((k + 1 : ℕ) : WithTop ℕ) < τ ω'} :=
      Set.disjoint_left.mpr fun ω (h1 : τ ω = ((k + 1 : ℕ) : WithTop ℕ))
        (h2 : ((k + 1 : ℕ) : WithTop ℕ) < τ ω) ↦ (ne_of_lt h2) h1.symm
    rw [← hmul_eq, hpart, setIntegral_union hdisj (hlt_meas (k + 1))
      (hM_int (k + 1)).integrableOn (hM_int (k + 1)).integrableOn]
  have hstop_N (N : ℕ) :
      (1 : ℝ) = (∑ m ∈ Finset.Icc 1 N,
          ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, M m ω ∂P) +
        ∫ ω in {ω' | (N : WithTop ℕ) < τ ω'}, M N ω ∂P := by
    induction N with
    | zero =>
      rw [show {ω' : mg1StepSpace | ((0 : ℕ) : WithTop ℕ) < τ ω'} = Set.univ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (WithTop.coe_lt_coe.mpr Nat.zero_lt_one).trans_le (htau_ge_one ω)]; simp [M]
    | succ k ih =>
      rw [hstop_step k, ← add_assoc,
        ← Finset.sum_Icc_succ_top (f := fun m ↦ ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, M m ω ∂P)
          (Nat.le_add_left 1 k)] at ih
      exact ih
  have hit_m (m : ℕ) (hm : 1 ≤ m) :
      ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, M m ω ∂P =
        x⁻¹ * ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)},
          Real.exp (-(s * mg1BusySum ω)) ∂P := by
    let k : ℕ := m - 1; have hmk : k + 1 = m := Nat.sub_add_cancel hm
    have hset_eq : {ω' : mg1StepSpace | τ ω' = (m : WithTop ℕ)} =
        {ω' | (k : WithTop ℕ) < τ ω' ∧ walkPartialSum k (Z ω') + (ω' k).1 ≤ (ω' k).2} := by
      ext ω; simp only [Set.mem_ofPred_eq, ← hmk]
      have hlt_succ : ((k + 1 : ℕ) : WithTop ℕ) < τ ω ↔
          (k : WithTop ℕ) < τ ω ∧ 0 < walkPartialSum (k + 1) (Z ω) := by
        rw [show τ ω = lindleyFirstReturnWalk (Z ω) from rfl,
          lt_lindleyFirstReturnWalk_iff, lt_lindleyFirstReturnWalk_iff]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩),
          h (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, le_rfl⟩)⟩,
          fun ⟨h1, h2⟩ j hj ↦ (Finset.mem_Icc.mp hj).2.eq_or_lt.elim (· ▸ h2) fun hlt ↦
            h1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.lt_succ_iff.mp hlt⟩)⟩
      have hstep_sum : walkPartialSum (k + 1) (Z ω) =
          walkPartialSum k (Z ω) + ((ω k).1 - (ω k).2) := by
        rw [walkPartialSum_def, walkPartialSum_def, Finset.sum_range_succ]; rfl
      constructor
      · intro heq
        have hlt_k : (k : WithTop ℕ) < τ ω := heq ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)
        have hnot : ¬ ((k + 1 : ℕ) : WithTop ℕ) < τ ω := heq ▸ lt_irrefl _
        rw [hlt_succ, not_and] at hnot
        exact ⟨hlt_k, by linarith [not_lt.mp (hnot hlt_k), hstep_sum]⟩
      · rintro ⟨hlt_k, hle⟩
        have hnot : ¬ ((k + 1 : ℕ) : WithTop ℕ) < τ ω := by
          rw [hlt_succ]; rintro ⟨_, hpos⟩; linarith [hstep_sum]
        cases hτ : τ ω with
        | top => exact absurd (WithTop.coe_lt_top (k + 1)) (hτ ▸ hnot)
        | coe r_idx =>
          rw [hτ] at hlt_k hnot
          have h1 : k < r_idx := WithTop.coe_lt_coe.mp hlt_k
          have h2 : r_idx ≤ k + 1 := not_lt.mp (mt WithTop.coe_lt_coe.mpr hnot)
          exact WithTop.coe_inj.mpr (Nat.le_antisymm h2 (Nat.succ_le_of_lt h1))
    let πk (ω : mg1StepSpace) (i : Fin k) : ℝ × ℝ := ω i
    have hπk_meas : Measurable πk := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    let Pair (ω : mg1StepSpace) : (Fin k → ℝ × ℝ) × (ℝ × ℝ) := (πk ω, ω k)
    have hPair_meas : Measurable Pair := hπk_meas.prodMk (measurable_pi_apply k)
    have hPair_prod : P.map Pair = (P.map πk).prod (μS.prod (expMeasure lam)) := by
      have hp := (indepFun_iff_map_prod_eq_prod_map_map hπk_meas.aemeasurable
        (measurable_pi_apply k).aemeasurable).mp (hX_indep.indepFun_prefix hX_meas k)
      rwa [hP_eval k] at hp
    let E_pre : Set (Fin k → ℝ × ℝ) :=
      {q | ∀ j : Fin k, 0 < ∑ i : Fin k, (if i.val ≤ j.val then (q i).1 - (q i).2 else 0)}
    have hE_meas : MeasurableSet E_pre := by
      rw [show E_pre = ⋂ j : Fin k, {q : Fin k → ℝ × ℝ | 0 < ∑ i : Fin k,
          (if i.val ≤ j.val then (q i).1 - (q i).2 else 0)} by ext q; simp [E_pre]]
      refine MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun i _ ↦ ?_)
      by_cases hij : i.val ≤ j.val <;> simp only [hij, ↓reduceIte]
      · exact (measurable_fst.comp (measurable_pi_apply i)).sub
          (measurable_snd.comp (measurable_pi_apply i))
      · exact measurable_const
    have hE_iff (ω : mg1StepSpace) : πk ω ∈ E_pre ↔ (k : WithTop ℕ) < τ ω := by
      rw [show τ ω = lindleyFirstReturnWalk (Z ω) from rfl, lt_lindleyFirstReturnWalk_iff]
      have hsum_eq (j : Fin k) :
          (∑ i : Fin k, (if i.val ≤ j.val then (ω i).1 - (ω i).2 else 0)) =
            walkPartialSum (j.val + 1) (Z ω) := by
        rw [walkPartialSum_def,
          Fin.sum_univ_eq_sum_range (fun n ↦ if n ≤ j.val then (ω n).1 - (ω n).2 else 0) k,
          ← Finset.sum_filter, show (Finset.range k).filter (fun n ↦ n ≤ j.val) =
            Finset.range (j.val + 1) by
              ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        rfl
      simp only [E_pre, Set.mem_ofPred_eq, πk, hsum_eq]
      exact ⟨fun h j hj ↦ by
        obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
        simpa [Nat.sub_add_cancel hj1] using h ⟨j - 1, by omega⟩,
        fun h j ↦ h (j.val + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j.val, j.isLt⟩)⟩
    let S_pre (q : Fin k → ℝ × ℝ) : ℝ := ∑ i : Fin k, ((q i).1 - (q i).2)
    let H_pre (q : Fin k → ℝ × ℝ) : ℝ := ∑ i : Fin k, (q i).1
    have hS_eq (ω : mg1StepSpace) : S_pre (πk ω) = walkPartialSum k (Z ω) := by
      simp only [S_pre, πk, walkPartialSum_def]
      exact Fin.sum_univ_eq_sum_range (fun n ↦ (ω n).1 - (ω n).2) k
    have hH_eq (ω : mg1StepSpace) : H_pre (πk ω) + (ω k).1 = ∑ j ∈ Finset.range m, (ω j).1 := by
      simp only [H_pre, πk, ← hmk, Finset.sum_range_succ]
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (ω n).1) k]
    let gL (p : (Fin k → ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
      if p.1 ∈ E_pre ∧ S_pre p.1 + p.2.1 ≤ p.2.2 then
        Real.exp (-(s * (H_pre p.1 + p.2.1)) - r * (S_pre p.1 + p.2.1) + r * p.2.2) else 0
    let gR (p : (Fin k → ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
      if p.1 ∈ E_pre ∧ S_pre p.1 + p.2.1 ≤ p.2.2 then
        Real.exp (-(s * (H_pre p.1 + p.2.1))) else 0
    have hmH : Measurable (fun p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) ↦ H_pre p.1 + p.2.1) :=
      ((Finset.measurable_sum _ fun i _ ↦
        measurable_fst.comp (measurable_pi_apply i)).comp measurable_fst).add
        (measurable_fst.comp measurable_snd)
    have hmU : Measurable (fun p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) ↦ S_pre p.1 + p.2.1) :=
      ((Finset.measurable_sum _ fun i _ ↦
        (measurable_fst.comp (measurable_pi_apply i)).sub
          (measurable_snd.comp (measurable_pi_apply i))).comp measurable_fst).add
        (measurable_fst.comp measurable_snd)
    have hmeas_cond : MeasurableSet
        {p : (Fin k → ℝ × ℝ) × (ℝ × ℝ) | p.1 ∈ E_pre ∧ S_pre p.1 + p.2.1 ≤ p.2.2} :=
      (hE_meas.preimage measurable_fst).inter
        (measurableSet_le hmU (measurable_snd.comp measurable_snd))
    have hgL_meas : Measurable gL := by
      rw [show gL = {p | p.1 ∈ E_pre ∧ S_pre p.1 + p.2.1 ≤ p.2.2}.indicator
          (fun p ↦ Real.exp (-(s * (H_pre p.1 + p.2.1)) - r * (S_pre p.1 + p.2.1) + r * p.2.2)) by
        ext p; by_cases hp : p.1 ∈ E_pre ∧ S_pre p.1 + p.2.1 ≤ p.2.2 <;> simp [gL, hp]]
      exact ((((hmH.const_mul s).neg.sub (hmU.const_mul r)).add
        ((measurable_snd.comp measurable_snd).const_mul r)).exp).indicator hmeas_cond
    have hgR_meas : Measurable gR := by
      rw [show gR = {p | p.1 ∈ E_pre ∧ S_pre p.1 + p.2.1 ≤ p.2.2}.indicator
          (fun p ↦ Real.exp (-(s * (H_pre p.1 + p.2.1)))) by
        ext p; by_cases hp : p.1 ∈ E_pre ∧ S_pre p.1 + p.2.1 ≤ p.2.2 <;> simp [gR, hp]]
      exact (((hmH.const_mul s).neg).exp).indicator hmeas_cond
    have hmem_iff (ω : mg1StepSpace) : ω ∈ {ω' | τ ω' = (m : WithTop ℕ)} ↔
        πk ω ∈ E_pre ∧ S_pre (πk ω) + (ω k).1 ≤ (ω k).2 := by
      rw [hset_eq, Set.mem_ofPred_eq, hE_iff, hS_eq]
    have hL_eq : {ω' | τ ω' = (m : WithTop ℕ)}.indicator (M m) = fun ω ↦ gL (Pair ω) := by
      ext ω; by_cases hω : ω ∈ {ω' | τ ω' = (m : WithTop ℕ)}
      · have hp := (hmem_iff ω).mp hω
        rw [Set.indicator_of_mem hω]; dsimp only [gL, Pair]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, hM_eq, hH_eq, hS_eq]; congr 1
        rw [show walkPartialSum m (Z ω) = walkPartialSum k (Z ω) + (ω k).1 - (ω k).2 by
          rw [← hmk, walkPartialSum_def, walkPartialSum_def, Finset.sum_range_succ]
          dsimp [Z, mg1StepToWalk]; ring]; ring
      · rw [Set.indicator_of_notMem hω]; dsimp only [gL, Pair]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_iff ω).mpr h) hω).symm
    have hR_eq : {ω' | τ ω' = (m : WithTop ℕ)}.indicator
        (fun ω ↦ Real.exp (-(s * mg1BusySum ω))) = fun ω ↦ gR (Pair ω) := by
      ext ω; by_cases hω : ω ∈ {ω' | τ ω' = (m : WithTop ℕ)}
      · have hp := (hmem_iff ω).mp hω
        rw [Set.indicator_of_mem hω]; dsimp only [gR, Pair]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, hH_eq]
        have hlen : lindleyWalkCycleLen (Z ω) = m := by
          rw [lindleyWalkCycleLen_def]; change (τ ω).untopD 0 = m
          have hτm : τ ω = (m : WithTop ℕ) := hω; rw [hτm]; rfl
        rw [mg1BusySum, hlen]
      · rw [Set.indicator_of_notMem hω]; dsimp only [gR, Pair]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_iff ω).mpr h) hω).symm
    have hgL_prod : Integrable gL ((P.map πk).prod (μS.prod (expMeasure lam))) := by
      rw [← hPair_prod]
      have hint_ind : Integrable (gL ∘ Pair) P := by
        change Integrable (fun ω ↦ gL (Pair ω)) P
        rw [← hL_eq]; exact (hM_int m).indicator (heq_meas m)
      exact (integrable_map_measure hgL_meas.aestronglyMeasurable hPair_meas.aemeasurable).mpr
        hint_ind
    have hgR_prod : Integrable gR ((P.map πk).prod (μS.prod (expMeasure lam))) := by
      rw [← hPair_prod]
      have hint_ind : Integrable (gR ∘ Pair) P := by
        change Integrable (fun ω ↦ gR (Pair ω)) P
        rw [← hR_eq]
        refine (Integrable.of_bound
          ((measurable_mg1BusySum.const_mul s).neg.exp).aestronglyMeasurable 1 ?_).indicator
          (heq_meas m)
        filter_upwards [ae_service_nonneg_mg1StepLaw hsupp hlam_pos] with ω hnn
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg hs_pos.le (Finset.sum_nonneg fun j _ ↦ hnn j))
      exact (integrable_map_measure hgR_meas.aestronglyMeasurable hPair_meas.aemeasurable).mpr
        hint_ind
    rw [← integral_indicator (heq_meas m), ← integral_indicator (heq_meas m), hL_eq, hR_eq,
      ← integral_map hPair_meas.aemeasurable hgL_meas.aestronglyMeasurable,
      ← integral_map hPair_meas.aemeasurable hgR_meas.aestronglyMeasurable,
      hPair_prod, integral_prod _ hgL_prod, integral_prod _ hgR_prod, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgL_prod.prod_right_ae, hgR_prod.prod_right_ae] with q hqL hqR
    rw [integral_prod _ hqL, integral_prod _ hqR, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with u hu_nn
    by_cases hqE : q ∈ E_pre
    · have hS_nn : 0 ≤ S_pre q := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · exact Finset.sum_nonneg fun i _ ↦ by have hi := i.isLt; omega
        · have hj := hqE ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
          have hsum_eq :
              (∑ i : Fin k, (if i.val ≤ k - 1 then (q i).1 - (q i).2 else 0)) = S_pre q :=
            Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦
              absurd (Nat.le_sub_one_of_lt i.isLt) h
          linarith
      let U := S_pre q + u; have hU_nn : 0 ≤ U := add_nonneg hS_nn hu_nn
      have hintL : (∫ a, gL (q, (u, a)) ∂expMeasure lam) =
          Real.exp (-(s * (H_pre q + u)) - r * U) *
            ∫ a in Set.Ici U, Real.exp (r * a) ∂expMeasure lam := by
        rw [← integral_indicator measurableSet_Ici, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun a ↦ ?_); dsimp only
        by_cases ha : U ≤ a
        · have hm_in : a ∈ Set.Ici U := ha
          simp only [gL, U, hqE, ha, and_self, ↓reduceIte, Set.indicator_of_mem hm_in,
            ← Real.exp_add]
        · have hm_out : a ∉ Set.Ici U := ha
          rw [Set.indicator_of_notMem hm_out, mul_zero]; simp [gL, U, ha]
      have hintR : (∫ a, gR (q, (u, a)) ∂expMeasure lam) =
          Real.exp (-(s * (H_pre q + u))) * (expMeasure lam).real (Set.Ici U) := by
        have heq_fn : (fun a ↦ gR (q, (u, a))) =
            Set.indicator (Set.Ici U) (fun _ ↦ Real.exp (-(s * (H_pre q + u)))) := by
          ext a; by_cases ha : U ≤ a
          · simp [gR, U, hqE, ha]
          · have hm_out : a ∉ Set.Ici U := ha
            rw [Set.indicator_of_notMem hm_out]; simp [gR, U, ha]
        rw [heq_fn, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
      have hmeas_Ici : (expMeasure lam).real (Set.Ici U) = Real.exp (-(lam * U)) := by
        have hIci : expMeasure lam (Set.Ici U) = expMeasure lam (Set.Ioi U) := by
          rw [← Set.Ioi_union_left]
          refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono Set.subset_union_left)
          rw [measure_singleton (μ := expMeasure lam) U, add_zero]
        rw [measureReal_def, hIci, ← measureReal_def, measureReal_Ioi_expMeasure hlam_pos,
          ite_eq_left_iff.mpr fun h ↦ absurd hU_nn h]
      rw [hintL, setIntegral_Ici_exp_mul_expMeasure hlam_pos hr_lt hU_nn, hlam_div, hintR,
        hmeas_Ici]
      calc Real.exp (-(s * (H_pre q + u)) - r * U) * (x⁻¹ * Real.exp ((r - lam) * U))
          = x⁻¹ * Real.exp ((-(s * (H_pre q + u)) - r * U) + (r - lam) * U) := by
            rw [← mul_assoc, mul_comm _ x⁻¹, mul_assoc, ← Real.exp_add]
        _ = x⁻¹ * (Real.exp (-(s * (H_pre q + u))) * Real.exp (-(lam * U))) := by
            rw [← Real.exp_add]; congr 2; ring
    · simp [gL, gR, hqE]
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    have h1 := ae_lindleyFirstReturnWalk_ne_top (integrable_id_mg1IncrementLaw hlam_pos hS)
      (integral_id_mg1IncrementLaw_neg hlam_pos hS hrho)
    rw [← map_mg1StepToWalk hlam_pos] at h1
    exact (ae_map_iff measurable_mg1StepToWalk.aemeasurable
      measurableSet_lindleyFirstReturnWalk_ne_top).mp h1
  have htail_lim : Tendsto (fun N : ℕ ↦ ∫ ω in {ω' | (N : WithTop ℕ) < τ ω'}, M N ω ∂P)
      atTop (𝓝 0) := by
    have hbound (N : ℕ) :
        0 ≤ ∫ ω in {ω' | (N : WithTop ℕ) < τ ω'}, M N ω ∂P ∧
          ∫ ω in {ω' | (N : WithTop ℕ) < τ ω'}, M N ω ∂P ≤
            P.real {ω' | (N : WithTop ℕ) < τ ω'} := by
      rw [← integral_indicator (hlt_meas N)]
      have hnn_ae : 0 ≤ᵐ[P] {ω' | (N : WithTop ℕ) < τ ω'}.indicator (M N) :=
        ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ by rw [hM_eq]; positivity) ω
      have hle_ae : {ω' | (N : WithTop ℕ) < τ ω'}.indicator (M N) ≤ᵐ[P]
          {ω' | (N : WithTop ℕ) < τ ω'}.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [ae_service_nonneg_mg1StepLaw hsupp hlam_pos] with ω hnn
        by_cases hω : ω ∈ {ω' | (N : WithTop ℕ) < τ ω'}
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hM_eq, Real.exp_le_one_iff]
          have hw_nn : 0 ≤ walkPartialSum N (Z ω) := by
            rcases Nat.eq_zero_or_pos N with rfl | hN_pos
            · simp [walkPartialSum_def]
            · exact (lt_lindleyFirstReturnWalk_iff.mp hω N
                (Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩)).le
          linarith [mul_nonneg hs_pos.le (Finset.sum_nonneg (s := Finset.range N) fun k _ ↦ hnn k),
            mul_nonneg hr_nn hw_nn]
        · simp [hω]
      exact ⟨integral_nonneg_of_ae hnn_ae,
        (integral_mono_ae ((hM_int N).indicator (hlt_meas N))
          ((integrable_const 1).indicator (hlt_meas N)) hle_ae).trans_eq
          (by rw [integral_indicator (hlt_meas N), setIntegral_const, smul_eq_mul, mul_one])⟩
    have hprob_zero : Tendsto (fun N : ℕ ↦ P.real {ω' | (N : WithTop ℕ) < τ ω'})
        atTop (𝓝 0) := by
      have hinter : (⋂ N : ℕ, {ω' : mg1StepSpace | (N : WithTop ℕ) < τ ω'}) =
          {ω' | τ ω' = ⊤} := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        cases τ ω with
        | top => simp
        | coe m => simp only [WithTop.coe_ne_top, iff_false, not_forall, not_lt]; exact ⟨m, le_rfl⟩
      have htend_enn := tendsto_measure_iInter_atTop (fun N ↦ (hlt_meas N).nullMeasurableSet)
        (fun N₁ N₂ hle ω hω ↦ (WithTop.coe_le_coe.mpr hle).trans_lt hω) ⟨0, measure_ne_top P _⟩
      rw [hinter, show P {ω' | τ ω' = ⊤} = 0 by simpa [ae_iff] using hτ_fin] at htend_enn
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprob_zero
      (fun N ↦ (hbound N).1) (fun N ↦ (hbound N).2)
  have hsum_lim : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.Icc 1 N, ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)},
        Real.exp (-(s * mg1BusySum ω)) ∂P)
      atTop (𝓝 (serviceLaplace (mg1BusyPeriodLaw lam μS) s)) := by
    let fB (ω : mg1StepSpace) : ℝ := Real.exp (-(s * mg1BusySum ω))
    have hfB_int : Integrable fB P := Integrable.of_bound
      ((measurable_mg1BusySum.const_mul s).neg.exp).aestronglyMeasurable 1 (by
        filter_upwards [ae_service_nonneg_mg1StepLaw hsupp hlam_pos] with ω hnn
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg hs_pos.le (Finset.sum_nonneg fun j _ ↦ hnn j)))
    rw [serviceLaplace_apply, mg1BusyPeriodLaw_eq_map_mg1BusySum hlam_pos,
      integral_map measurable_mg1BusySum.aemeasurable
        (by fun_prop : Continuous fun b ↦ Real.exp (-(s * b))).aestronglyMeasurable]
    have hle_meas (N : ℕ) : MeasurableSet {ω' : mg1StepSpace | τ ω' ≤ (N : WithTop ℕ)} := by
      rw [show {ω' : mg1StepSpace | τ ω' ≤ (N : WithTop ℕ)} =
        {ω' | (N : WithTop ℕ) < τ ω'}ᶜ by ext ω'; simp]
      exact (hlt_meas N).compl
    have hsum_ind : (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N,
        ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, fB ω ∂P) =
        fun N : ℕ ↦ ∫ ω, {ω' | τ ω' ≤ (N : WithTop ℕ)}.indicator fB ω ∂P := by
      ext N
      have hind_sum : (fun ω ↦ ∑ m ∈ Finset.Icc 1 N,
          {ω' : mg1StepSpace | τ ω' = (m : WithTop ℕ)}.indicator fB ω) =
          {ω' | τ ω' ≤ (N : WithTop ℕ)}.indicator fB := by
        ext ω; cases hτ : τ ω with
        | top =>
          rw [Set.indicator_of_notMem (by simp [hτ]), Finset.sum_eq_zero]
          intro m _; exact Set.indicator_of_notMem (by simp [hτ]) _
        | coe r_idx =>
          have hr1 : 1 ≤ r_idx := WithTop.coe_le_coe.mp (hτ ▸ htau_ge_one ω)
          by_cases hrN : r_idx ≤ N
          · have hmem_le : ω ∈ {ω' : mg1StepSpace | τ ω' ≤ (N : WithTop ℕ)} := by simp [hτ, hrN]
            rw [Set.indicator_of_mem hmem_le,
              Finset.sum_eq_single r_idx
                (fun b _ hb ↦ Set.indicator_of_notMem (by simp [hτ, hb.symm]) _)
                (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hr1, hrN⟩) hnot),
              Set.indicator_of_mem (by simp [hτ])]
          · rw [Set.indicator_of_notMem (by simp [hτ, hrN]), Finset.sum_eq_zero]
            intro m hm
            have hne : r_idx ≠ m := by linarith [(Finset.mem_Icc.mp hm).2]
            exact Set.indicator_of_notMem (by simp [hτ, hne]) _
      simp_rw [← integral_indicator (heq_meas _)]
      rw [← (integral_sum_finset (Finset.Icc 1 N)
        (fun m _ ↦ hfB_int.indicator (heq_meas m))).2, hind_sum]
    rw [hsum_ind]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hfB_int.indicator (hle_meas N)).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ by
        filter_upwards [ae_service_nonneg_mg1StepLaw hsupp hlam_pos] with ω hnn
        by_cases hω : ω ∈ {ω' | τ ω' ≤ (N : WithTop ℕ)}
        · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.exp_le_one_iff]
          exact neg_nonpos.mpr (mul_nonneg hs_pos.le (Finset.sum_nonneg fun j _ ↦ hnn j))
        · simp [hω]) ?_
    filter_upwards [hτ_fin] with ω hfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    exact tendsto_atTop_of_eventually_const (i₀ := m) fun N hN ↦
      Set.indicator_of_mem (by simp [← hm, hN]) fB
  have hlim_eq : Tendsto (fun N : ℕ ↦
      (∑ m ∈ Finset.Icc 1 N, ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, M m ω ∂P) +
        ∫ ω in {ω' | (N : WithTop ℕ) < τ ω'}, M N ω ∂P)
      atTop (𝓝 (x⁻¹ * serviceLaplace (mg1BusyPeriodLaw lam μS) s + 0)) := by
    refine Tendsto.add ?_ htail_lim
    rw [show (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, M m ω ∂P) =
        fun N : ℕ ↦ x⁻¹ * ∑ m ∈ Finset.Icc 1 N,
          ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, Real.exp (-(s * mg1BusySum ω)) ∂P by
      ext N; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm ↦ hit_m m (Finset.mem_Icc.mp hm).1]
    exact hsum_lim.const_mul x⁻¹
  have hconst_lim : Tendsto (fun N : ℕ ↦
      (∑ m ∈ Finset.Icc 1 N, ∫ ω in {ω' | τ ω' = (m : WithTop ℕ)}, M m ω ∂P) +
        ∫ ω in {ω' | (N : WithTop ℕ) < τ ω'}, M N ω ∂P)
      atTop (𝓝 (1 : ℝ)) := by simp [← hstop_N]
  have hid := tendsto_nhds_unique hconst_lim hlim_eq
  rw [add_zero] at hid
  exact (eq_of_inv_mul_eq_one hid.symm).symm

/-- Agreement of the first Laplace–Stieltjes derivative `serviceLaplaceDeriv1` of
`mg1BusyPeriodLaw lam μS` with `mg1BusyLaplaceDeriv1 lam μS` on `(0, ∞)`. -/
theorem serviceLaplaceDeriv1_mg1BusyPeriodLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) (hs : 0 < s) :
    serviceLaplaceDeriv1 (mg1BusyPeriodLaw lam μS) s = mg1BusyLaplaceDeriv1 lam μS s := by
  have _ : IsProbabilityMeasure (mg1BusyPeriodLaw lam μS) :=
    isProbabilityMeasure_mg1BusyPeriodLaw lam
  have hev : serviceLaplace (mg1BusyPeriodLaw lam μS) =ᶠ[𝓝 s] mg1BusyLaplace lam μS := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact serviceLaplace_mg1BusyPeriodLaw hsupp hlam hS hrho ht.le
  exact ((hasDerivAt_serviceLaplace (mg1BusyPeriodLaw_Iio_zero hsupp lam)
    hs).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_mg1BusyLaplace hsupp hlam hS hrho hs)

/-- Agreement of the second Laplace–Stieltjes derivative `serviceLaplaceDeriv2` of
`mg1BusyPeriodLaw lam μS` with `mg1BusyLaplaceDeriv2 lam μS` on `(0, ∞)`. -/
theorem serviceLaplaceDeriv2_mg1BusyPeriodLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam s : ℝ} (hlam : 0 ≤ lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) (hs : 0 < s) :
    serviceLaplaceDeriv2 (mg1BusyPeriodLaw lam μS) s = mg1BusyLaplaceDeriv2 lam μS s := by
  have _ : IsProbabilityMeasure (mg1BusyPeriodLaw lam μS) :=
    isProbabilityMeasure_mg1BusyPeriodLaw lam
  have hev : serviceLaplaceDeriv1 (mg1BusyPeriodLaw lam μS) =ᶠ[𝓝 s]
      mg1BusyLaplaceDeriv1 lam μS := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact serviceLaplaceDeriv1_mg1BusyPeriodLaw hsupp hlam hS hrho ht
  exact ((hasDerivAt_serviceLaplaceDeriv1 (mg1BusyPeriodLaw_Iio_zero hsupp lam)
    hs).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_mg1BusyLaplaceDeriv1 hsupp hlam hS hrho hs)

end BusyPeriodLaw

/-! ### 2. Stationary $M/G/1$ Sojourn-Time Law, Self-Laplace Identity, and Witnesses -/

section SojournLaw

/-- The stationary $M/G/1$ sojourn-time (response-time) distribution, defined as the additive
convolution of the stationary waiting-time law `mg1StationaryWait lam μS` and the independent
service-time law `μS`. -/
def mg1SojournLaw (lam : ℝ) (μS : Measure ℝ) : Measure ℝ :=
  ((mg1StationaryWait lam μS).prod μS).map (fun p : ℝ × ℝ ↦ p.1 + p.2)

/-- Definitional unfolding of `ProbabilityTheory.mg1SojournLaw`. -/
lemma mg1SojournLaw_def (lam : ℝ) (μS : Measure ℝ) :
    mg1SojournLaw lam μS =
      ((mg1StationaryWait lam μS).prod μS).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by rfl

/-- Under `0 < lam` and `[IsProbabilityMeasure μS]`, `mg1SojournLaw lam μS` is a probability
measure. -/
theorem isProbabilityMeasure_mg1SojournLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (mg1SojournLaw lam μS) := by
  have _ : IsProbabilityMeasure (mg1StationaryWait lam μS) :=
    isProbabilityMeasure_mg1StationaryWait hlam
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [mg1SojournLaw_def]; exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩

/-- When `μS` is supported on `[0, ∞)` and `0 < lam`, `mg1SojournLaw lam μS` assigns zero mass to
`(-∞, 0)`. -/
theorem mg1SojournLaw_Iio_zero {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    mg1SojournLaw lam μS (Set.Iio 0) = 0 := by
  have _ : IsProbabilityMeasure (mg1StationaryWait lam μS) :=
    isProbabilityMeasure_mg1StationaryWait hlam
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [mg1SojournLaw_def, Measure.map_apply hm measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iio 0 ⊆
      Set.Iio 0 ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Iio 0 := fun p hp ↦ by
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_univ,
      and_true, true_and] at hp ⊢
    by_contra! h; linarith
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, mg1StationaryWait_Iio_zero, zero_mul]
  · rw [Measure.prod_prod, hsupp, mul_zero]

/-- Multiplicative Laplace–Stieltjes factorization of the stationary $M/G/1$ sojourn-time law:
`serviceLaplace (mg1SojournLaw lam μS) θ = mg1WaitLaplace lam μS θ * serviceLaplace μS θ`. -/
theorem serviceLaplace_mg1SojournLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam θ : ℝ} (hlam : 0 < lam) :
    serviceLaplace (mg1SojournLaw lam μS) θ =
      mg1WaitLaplace lam μS θ * serviceLaplace μS θ := by
  have _ : IsProbabilityMeasure (mg1StationaryWait lam μS) :=
    isProbabilityMeasure_mg1StationaryWait hlam
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [serviceLaplace_apply, mg1SojournLaw_def,
    integral_map hm.aemeasurable
      (by fun_prop : Continuous fun v ↦ Real.exp (-(θ * v))).aestronglyMeasurable,
    show (fun p : ℝ × ℝ ↦ Real.exp (-(θ * (p.1 + p.2)))) =
      fun p : ℝ × ℝ ↦ Real.exp (-(θ * p.1)) * Real.exp (-(θ * p.2)) by
      ext p; rw [← Real.exp_add]; congr 1; ring,
    mg1WaitLaplace_apply, serviceLaplace_apply]
  exact integral_prod_mul (μ := mg1StationaryWait lam μS) (ν := μS)
    (fun w ↦ Real.exp (-(θ * w))) (fun s ↦ Real.exp (-(θ * s)))

/-- **Stationary $M/G/1$ sojourn self-Laplace identity**: under nonnegative service times with
`id ∈ L¹(μS)`, arrival rate `0 < lam`, and subcritical traffic intensity `ρ < 1`, evaluating the
stationary sojourn Laplace–Stieltjes transform at the arrival rate `θ = lam` yields the idle
probability `1 - mg1TrafficIntensity lam μS`. -/
theorem serviceLaplace_mg1SojournLaw_self {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    serviceLaplace (mg1SojournLaw lam μS) lam = 1 - mg1TrafficIntensity lam μS := by
  rw [serviceLaplace_mg1SojournLaw hlam, mg1WaitLaplace_eq hsupp hlam hS hrho hlam]
  have hden : lam - lam * (1 - serviceLaplace μS lam) = lam * serviceLaplace μS lam := by ring
  have hs_pos : 0 < serviceLaplace μS lam := serviceLaplace_pos hsupp hlam.le
  rw [hden]; field_simp [hlam.ne', hs_pos.ne']

/-- Concrete non-vacuity witness for $M/M/1$ at `lam = 1`, `μS = expMeasure 2`:
`serviceLaplace (mg1BusyPeriodLaw 1 (expMeasure 2)) (2 / 3) = 2 / 3`,
`∫ b, b ∂(mg1BusyPeriodLaw 1 (expMeasure 2)) = 1`, and
`serviceLaplace (mg1SojournLaw 1 (expMeasure 2)) 1 = 1 / 2`. -/
theorem mg1_busyPeriod_expMeasure_witness :
    serviceLaplace (mg1BusyPeriodLaw 1 (expMeasure 2)) (2 / 3) = 2 / 3 ∧
      ∫ b, b ∂(mg1BusyPeriodLaw 1 (expMeasure 2)) = 1 ∧
      serviceLaplace (mg1SojournLaw 1 (expMeasure 2)) 1 = 1 / 2 := by
  have _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hsupp : expMeasure (2 : ℝ) (Set.Iio 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_pos_expMeasure (2 : ℝ)] with u hu
    simp [hu.le]
  have hS : Integrable id (expMeasure (2 : ℝ)) := by
    change Integrable (fun x : ℝ ↦ x) (expMeasure 2)
    simpa using integrable_pow_expMeasure (by positivity : (0 : ℝ) < 2) 1
  have hrho : mg1TrafficIntensity 1 (expMeasure 2) < 1 := by
    rw [mg1TrafficIntensity_expMeasure (by positivity)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [serviceLaplace_mg1BusyPeriodLaw hsupp zero_le_one hS hrho (by positivity)]
    exact mg1BusyLaplace_expMeasure_witness.1
  · rw [integral_id_mg1BusyPeriodLaw hsupp zero_le_one hS hrho,
      integral_id_expMeasure (by positivity), mg1TrafficIntensity_expMeasure (by positivity)]
    norm_num
  · rw [serviceLaplace_mg1SojournLaw_self hsupp one_pos hS hrho,
      mg1TrafficIntensity_expMeasure (by positivity)]
    norm_num

/-- Concrete non-vacuity witness for $M/D/1$ at `lam = 1`, `μS = Measure.dirac (1 / 2)`:
`∫ b, b ∂(mg1BusyPeriodLaw 1 (Measure.dirac (1 / 2))) = 1` and
`serviceLaplace (mg1SojournLaw 1 (Measure.dirac (1 / 2))) 1 = 1 / 2`. -/
theorem mg1_busyPeriod_dirac_witness :
    ∫ b, b ∂(mg1BusyPeriodLaw 1 (Measure.dirac (1 / 2))) = 1 ∧
      serviceLaplace (mg1SojournLaw 1 (Measure.dirac (1 / 2))) 1 = 1 / 2 := by
  have hsupp : Measure.dirac (1 / 2 : ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]; norm_num
  have hS : Integrable id (Measure.dirac (1 / 2 : ℝ)) := integrable_dirac (by simp)
  have hrho : mg1TrafficIntensity 1 (Measure.dirac (1 / 2)) < 1 := by
    rw [mg1TrafficIntensity_dirac]; norm_num
  refine ⟨?_, ?_⟩
  · rw [integral_id_mg1BusyPeriodLaw hsupp zero_le_one hS hrho, mg1TrafficIntensity_dirac]
    simp only [integral_dirac]; norm_num
  · rw [serviceLaplace_mg1SojournLaw_self hsupp one_pos hS hrho, mg1TrafficIntensity_dirac]
    norm_num

end SojournLaw

end ProbabilityTheory

end
