module

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Probability.BrownianMotion.Vector.Basic

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Harmonic Optional Stopping and Ball Harmonic Measure

This module develops multidimensional Brownian harmonic optional stopping on bounded open domains
and the Poisson-kernel ball harmonic measure together with the Brownian ball exit-law
identification (splitting off Lipschitz-domain exterior-cone exit bounds into
`PaperLib.Probability.BrownianMotion.EuclideanLipschitzExit`):

1. **Harmonic optional stopping on bounded open domains**:
   for `IsBrownianVector W P` on a nonempty finite coordinate set `ι`, a bounded open set
   `V ⊆ EuclideanSpace ℝ ι`, `z ∈ V`, and `u` harmonic on a neighborhood of `closure V`, proves via
   compactly supported smooth extension and dyadic-step third-order Taylor expansion that
   `∫ ω, u (euclideanDisplacedProcess z W ((firstExitTime ... V ω).untopD 0) ω) ∂P = u z`.
2. **Ball harmonic measure (`ProbabilityTheory.ballHarmonicMeasure`) and Brownian ball exit law**:
   defines `ballHarmonicMeasure d x r z` supported on `Metric.sphere x r` via
   `TauCeti.ballPoissonKernel`, establishes `IsProbabilityMeasure`, full measure on the sphere,
   integration identity with scaled/translated `TauCeti.ballPoissonIntegral`, exact Poisson
   reproduction for functions harmonic on `Metric.ball x r` and continuous on
   `Metric.closedBall x r`, affine scaling/translation equivariance, explicit uniform Harnack
   density and measure bounds on `Metric.closedBall x (r / 2)`, harmonicity, continuity and
   compact uniform continuity in `z`, weak continuity on `ProbabilityMeasure`, boundary
   attainment, the exact exit-law identity
   `P.map (fun ω ↦ euclideanDisplacedProcess z W ((firstExitTime ... (Metric.ball x r) ω).untopD 0)
   ω) = ballHarmonicMeasure d x r z`, and the resulting harmonic expectation formula for
   functions continuous on `Metric.closedBall x r` and harmonic on `Metric.ball x r`.

## Main declarations

* `ProbabilityTheory.measurable_stopped_untopD`,
  `TauCeti.Probability.IsBrownianVector.integral_stopped_eq_of_harmonicOnNhd_closure`.
* `ProbabilityTheory.ballHarmonicMeasure`, `ProbabilityTheory.ballHarmonicMeasure_def`,
  `ProbabilityTheory.ballHarmonicMeasure_compl_sphere`,
  `ProbabilityTheory.ballHarmonicMeasure_sphere_eq_one`,
  `ProbabilityTheory.ballHarmonicMeasure_isProbabilityMeasure`,
  `ProbabilityTheory.integral_ballHarmonicMeasure`,
  `ProbabilityTheory.integral_ballHarmonicMeasure_eq_of_harmonicOnNhd`,
  `ProbabilityTheory.ballHarmonicMeasure_map_affine`,
  `ProbabilityTheory.ballPoissonKernel_le_of_mem_closedBall_half`,
  `ProbabilityTheory.le_ballPoissonKernel_of_mem_closedBall_half`,
  `ProbabilityTheory.ballHarmonicMeasure_le_smul_center_of_mem_closedBall_half`,
  `ProbabilityTheory.smul_center_le_ballHarmonicMeasure_of_mem_closedBall_half`,
  `ProbabilityTheory.harmonicOnNhd_integral_ballHarmonicMeasure`,
  `ProbabilityTheory.continuousOn_integral_ballHarmonicMeasure`,
  `ProbabilityTheory.uniformContinuousOn_integral_ballHarmonicMeasure`,
  `ProbabilityTheory.tendsto_integral_ballHarmonicMeasure_sphere`,
  `ProbabilityTheory.ballHarmonicProbabilityMeasure`,
  `ProbabilityTheory.continuous_ballHarmonicProbabilityMeasure`,
  `TauCeti.Probability.IsBrownianVector.map_stopped_firstExitTime_ball_eq_ballHarmonicMeasure`,
  `TauCeti.Probability.IsBrownianVector.integral_stopped_ball_eq_of_harmonicOnNhd`.

## References

* Marcus Michelen, Julian Sahasrabudhe, *Anti-concentration of random variables from zero-free
  regions*, arXiv:2102.07699 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
  TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Harmonic Optional Stopping on Bounded Open Domains -/

/-- Measurability of `ω ↦ X ((τ ω).untopD 0) ω` with respect to the stopped σ-algebra
`hτ.measurableSpace` for an adapted process `X` with continuous paths and stopping time `τ`. -/
theorem measurable_stopped_untopD {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hadp : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (fun ω ↦ X ((τ ω).untopD 0) ω) := by
  have heq : (fun ω ↦ X ((τ ω).untopD 0) ω) =
      fun ω ↦ if τ ω = ⊤ then X 0 ω else stoppedValue X τ ω := by
    ext ω
    by_cases htop : τ ω = ⊤
    · simp [htop]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [ite_eq_right htop, stoppedValue, WithTop.untopA, ← hr,
        WithTop.untopD_coe, WithTop.untopD_coe]
  have h0_le : ℱ 0 ≤ hτ.measurableSpace := fun s hs ↦
    ⟨le_iSup ℱ 0 s hs, fun t ↦ (ℱ.mono bot_le s hs).inter (hτ.measurableSet_le t)⟩
  have hX0 : Measurable[hτ.measurableSpace] (X 0) :=
    (hadp 0).mono h0_le le_rfl
  have htop : MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} :=
    (measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hτ.measurable
  rw [heq]
  exact Measurable.ite htop hX0
    (measurable_stoppedValue (hadp.stronglyAdapted.isStronglyProgressive_of_continuous hcont) hτ)

end ProbabilityTheory

namespace TauCeti.Probability

section HarmonicOptionalStopping

private def hoDyadPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma hoDyadPoint_strictMono (n : ℕ) : StrictMono (hoDyadPoint n) := fun _ _ hab ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma hoDyadPoint_mono (n : ℕ) : Monotone (hoDyadPoint n) :=
  (hoDyadPoint_strictMono n).monotone

private lemma cmlm_apply_one_sum {ι : Type*} [Fintype ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ)
    (v : EuclideanSpace ℝ ι) :
    L (fun _ ↦ v) = ∑ i : ι, v i * L (fun _ ↦ EuclideanSpace.basisFun ι ℝ i) := by
  let b := EuclideanSpace.basisFun ι ℝ
  have hv_sum : v = ∑ i : ι, v i • b i := by
    simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  have hv : (fun _ : Fin 1 ↦ v) = Function.update (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ ι)) 0
      (∑ i : ι, v i • b i) := by
    funext k; rw [Subsingleton.elim k 0, Function.update_self]; exact hv_sum
  rw [hv, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_update_smul, ContinuousMultilinearMap.coe_coe, smul_eq_mul]
  congr 2; funext k; rw [Subsingleton.elim k 0, Function.update_self]

private lemma cmlm_apply_two_sum {ι : Type*} [Fintype ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ)
    (v : EuclideanSpace ℝ ι) :
    L (fun _ ↦ v) = ∑ i : ι, ∑ j : ι, (v i * v j) *
        L ![EuclideanSpace.basisFun ι ℝ i, EuclideanSpace.basisFun ι ℝ j] := by
  let b := EuclideanSpace.basisFun ι ℝ
  have hv_sum : v = ∑ i : ι, v i • b i := by
    simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  have hv0 : (fun _ : Fin 2 ↦ v) = Function.update (fun _ : Fin 2 ↦ v) 0
      (∑ i : ι, v i • b i) := by
    funext k; fin_cases k
    · simp only [Fin.zero_eta, Function.update_self]; exact hv_sum
    · rfl
  rw [hv0, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_update_smul, smul_eq_mul]
  have hv1 : Function.update (fun _ : Fin 2 ↦ v) 0 (b i) =
      Function.update (Function.update (fun _ : Fin 2 ↦ v) 0 (b i)) 1 (∑ j : ι, v j • b j) := by
    funext k; fin_cases k
    · simp
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne one_ne_zero]; exact hv_sum
  rw [hv1, MultilinearMap.map_update_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MultilinearMap.map_update_smul, ContinuousMultilinearMap.coe_coe, smul_eq_mul, ← mul_assoc]
  congr 2; funext k; fin_cases k <;> simp [b]

private lemma norm_pow_three_le_card_sq_mul_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 3 ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, |v i| ^ 3 := by
  let b := EuclideanSpace.basisFun ι ℝ
  have hnorm : ‖v‖ ≤ ∑ i : ι, |v i| := by
    conv_lhs => rw [← b.sum_repr v]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, b.norm_eq_one i, mul_one]; simp [b]
  have hpow : ‖v‖ ^ 3 ≤ (∑ i : ι, |v i|) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnorm 3
  have hexp : (∑ i : ι, |v i|) ^ 3 = ∑ i : ι, ∑ j : ι, ∑ k : ι, |v i| * (|v j| * |v k|) := by
    have hcube : (∑ i : ι, |v i|) ^ 3 = (∑ i : ι, |v i|) * ((∑ j : ι, |v j|) * ∑ k : ι, |v k|) := by
      ring
    have hmul : (∑ i : ι, |v i|) * ((∑ j : ι, |v j|) * ∑ k : ι, |v k|) =
        ∑ i : ι, |v i| * ((∑ j : ι, |v j|) * ∑ k : ι, |v k|) :=
      Finset.sum_mul Finset.univ (fun i ↦ |v i|) ((∑ j : ι, |v j|) * ∑ k : ι, |v k|)
    rw [hcube, hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Finset.mul_sum]
  have hsum3 : (∑ i : ι, ∑ j : ι, ∑ k : ι, (|v i| ^ 3 + |v j| ^ 3 + |v k| ^ 3)) =
      3 * ((Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, |v i| ^ 3) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hle3 : 3 * (∑ i : ι, |v i|) ^ 3 ≤
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (|v i| ^ 3 + |v j| ^ 3 + |v k| ^ 3) := by
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    nlinarith [abs_nonneg (v i), abs_nonneg (v j), abs_nonneg (v k),
      sq_nonneg (|v i| - |v j|), sq_nonneg (|v j| - |v k|), sq_nonneg (|v k| - |v i|)]
  linarith

private lemma taylor_cubic_remainder_bound {ι : Type*} [Fintype ι] {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {C : ℝ} (hC3 : ∀ y, ‖iteratedFDeriv ℝ 3 g y‖ ≤ C)
    (x y : EuclideanSpace ℝ ι) :
    |g (x + y) - g x - iteratedFDeriv ℝ 1 g x (fun _ ↦ y) -
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g x (fun _ ↦ y)| ≤ C * ‖y‖ ^ 3 := by
  have hformula := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := g) (x := x) (y := y)
    (fun _ _ ↦ (hg.contDiffAt).of_le (by simp))
  have hsum : (∑ k ∈ Finset.range 3, ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g x (fun _ ↦ y))) =
      g x + iteratedFDeriv ℝ 1 g x (fun _ ↦ y) +
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g x (fun _ ↦ y) := by
    simp [Finset.sum_range_succ, Nat.factorial, smul_eq_mul, add_assoc]
  have hdiff : g (x + y) - g x - iteratedFDeriv ℝ 1 g x (fun _ ↦ y) -
      (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g x (fun _ ↦ y) =
      (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
        iteratedFDeriv ℝ 3 g (x + t • y) (fun _ ↦ y) := by
    rw [hformula, hsum]; simp only [Nat.factorial, smul_eq_mul]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
  have hInt_bound : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
      iteratedFDeriv ℝ 3 g (x + t • y) (fun _ ↦ y)‖ ≤ C * ‖y‖ ^ 3 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C * ‖y‖ ^ 3)
      (f := fun t ↦ (1 - t) ^ 2 * iteratedFDeriv ℝ 3 g (x + t • y) (fun _ ↦ y)) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_mul, Real.norm_eq_abs ((1 - t) ^ 2), abs_of_nonneg (sq_nonneg _)]
        have ht1 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hop := (iteratedFDeriv ℝ 3 g (x + t • y)).le_opNorm (fun _ : Fin 3 ↦ y)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
        have h3 : ‖iteratedFDeriv ℝ 3 g (x + t • y) (fun _ ↦ y)‖ ≤ C * ‖y‖ ^ 3 :=
          hop.trans (mul_le_mul_of_nonneg_right (hC3 _) (pow_nonneg (norm_nonneg y) 3))
        nlinarith [norm_nonneg (iteratedFDeriv ℝ 3 g (x + t • y) (fun _ ↦ y)),
          pow_nonneg (norm_nonneg y) 3]
    simpa using hb
  rw [Real.norm_eq_abs] at hInt_bound
  have hC : 0 ≤ C := (norm_nonneg _).trans (hC3 0)
  nlinarith [abs_nonneg (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
    iteratedFDeriv ℝ 3 g (x + t • y) (fun _ ↦ y)), pow_nonneg (norm_nonneg y) 3]

/-- **Harmonic optional stopping on bounded open domains**: if `W` is an `IsBrownianVector` on a
nonempty finite coordinate set `ι`, `V ⊆ EuclideanSpace ℝ ι` is bounded and open, `z ∈ V`, and `u`
is harmonic on a neighborhood of `closure V`, then
`∫ ω, u (euclideanDisplacedProcess z W ((firstExitTime ... V ω).untopD 0) ω) ∂P = u z`. -/
theorem IsBrownianVector.integral_stopped_eq_of_harmonicOnNhd_closure
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W P)
    {V : Set (EuclideanSpace ℝ ι)} (hVo : IsOpen V) (hVb : IsBounded V)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ V)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : HarmonicOnNhd u (closure V)) :
    ∫ ω, u (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) V ω).untopD 0) ω) ∂P = u z := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, hW'_meas, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ ι := euclideanDisplacedProcess z W'
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X V
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW'_cont i ω
  have hX_zero : ∀ ω, X 0 ω = z :=
    fun ω ↦ euclideanDisplacedProcess_zero_of_eq_zero z fun i ↦ hW'_zero i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess z fun i ↦ hW'_filt.2.2.1 i
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont hVo
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := hW'_ind.ae_firstExitTime_lt_top_of_isBounded z hVb
  have hae_congr : (fun ω ↦ u (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) V ω).untopD 0) ω)) =ᵐ[P]
      fun ω ↦ u (X ((τ ω).untopD 0) ω) := by
    filter_upwards [hWW'] with ω hω
    have hpath : ∀ t, euclideanDisplacedProcess z W t ω = X t ω :=
      fun t ↦ by ext i; simp [X, hω i t]
    have htime : firstExitTime (euclideanDisplacedProcess z W) V ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    simp only [htime, hpath]
  rw [integral_congr_ae hae_congr]
  let O : Set (EuclideanSpace ℝ ι) := {y | HarmonicAt u y}
  have hO_open : IsOpen O := isOpen_setOfPred_harmonicAt u
  have hO_cd : ContDiffOn ℝ (⊤ : ℕ∞) u O :=
    ((HarmonicOnNhd.analyticOnNhd (s := O) fun _ hy ↦ hy).contDiffOn hO_open.uniqueDiffOn).of_le
      le_top
  obtain ⟨g, hg_cd, hg_cs, -, -, hg_eq⟩ :=
    hO_cd.exists_contDiff_eventuallyEq_on_isCompact hVb.isCompact_closure hO_open
      (fun y hy ↦ hu y hy)
  have hg_val : ∀ y ∈ closure V, g y = u y := fun y hy ↦ (hg_eq y hy).eq_of_nhds
  have hg_lap : ∀ y ∈ closure V, Laplacian.laplacian g y = 0 := fun y hy ↦
    ((InnerProductSpace.laplacian_congr_nhds (hg_eq y hy)).trans (hu y hy).2).eq_of_nhds
  obtain ⟨Cg, hCg_nn, hCg⟩ := hg_cs.exists_bound_iteratedFDeriv hg_cd 3
  have hg_bound : ∀ y, ‖g y‖ ≤ Cg := fun y ↦ by simpa using hCg 0 (Nat.zero_le 3) y
  have hg1_bound : ∀ y, ‖iteratedFDeriv ℝ 1 g y‖ ≤ Cg := fun y ↦ hCg 1 (by decide) y
  have hg2_bound : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ Cg := fun y ↦ hCg 2 (by decide) y
  have hg3_bound : ∀ y, ‖iteratedFDeriv ℝ 3 g y‖ ≤ Cg := fun y ↦ hCg 3 le_rfl y
  have hg_z : g z = u z := hg_val z (subset_closure hz)
  let μ3 : ℝ := ∫ x : ℝ, |x| ^ 3 ∂(gaussianReal 0 1)
  have hstep_H (H : ℕ) :
      ∫ ω, g (X ((min (τ ω) ((H : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω) ∂P = g z := by
    let σm : ℕ → Ω → WithTop ℝ≥0 := fun m ω ↦
      min (dyadicCeilTime m (τ ω)) ((H : ℝ≥0) : WithTop ℝ≥0)
    have hσm_st (m : ℕ) : IsStoppingTime ℱ (σm m) :=
      (hτ_st.dyadicCeilTime m).min (isStoppingTime_const ℱ (H : ℝ≥0))
    have hσm_meas (m : ℕ) : Measurable (fun ω ↦ g (X ((σm m ω).untopD 0) ω)) :=
      hg_cd.continuous.measurable.comp
        ((measurable_stopped_untopD hX_adp hX_cont (hσm_st m)).mono (hσm_st m).measurableSpace_le
          le_rfl)
    have h_approx (m : ℕ) :
        |∫ ω, g (X ((σm m ω).untopD 0) ω) ∂P - g z| ≤
          Cg * (Fintype.card ι : ℝ) ^ 3 * μ3 * (H : ℝ) * ((Real.sqrt 2)⁻¹) ^ m := by
      let N : ℕ := H * 2 ^ m
      let Δt : ℝ≥0 := 1 / 2 ^ m
      let sm : ℝ := ((Real.sqrt 2)⁻¹) ^ m
      have hsm_pos : 0 < sm := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) m
      have hsm_sq : sm ^ 2 = (Δt : ℝ) := by
        dsimp only [sm, Δt]
        rw [← pow_mul, mul_comm m 2, pow_mul, inv_pow, Real.sq_sqrt zero_le_two, one_div,
          NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, inv_pow]
      let A : ℕ → Set Ω := fun k ↦ {ω | (hoDyadPoint m k : WithTop ℝ≥0) < σm m ω}
      have hA_filt (k : ℕ) : MeasurableSet[ℱ (hoDyadPoint m k)] (A k) := by
        have hc : A k = {ω | σm m ω ≤ (hoDyadPoint m k : WithTop ℝ≥0)}ᶜ := by
          ext ω; simp only [A, mem_ofPred_eq, mem_compl_iff, not_le]
        rw [hc]; exact (hσm_st m (hoDyadPoint m k)).compl
      have hA_meas (k : ℕ) : MeasurableSet (A k) := ℱ.le _ _ (hA_filt k)
      have hA_inV (k : ℕ) : ∀ ω ∈ A k, X (hoDyadPoint m k) ω ∈ closure V := fun ω hω ↦ by
        have hlt_ceil : (hoDyadPoint m k : WithTop ℝ≥0) < dyadicCeilTime m (τ ω) :=
          lt_of_lt_of_le hω (min_le_left _ _)
        have hlt_τ : (hoDyadPoint m k : WithTop ℝ≥0) < τ ω := by
          cases hτw : τ ω with
          | top => exact WithTop.coe_lt_top _
          | coe r =>
            rw [hτw, dyadicCeilTime_coe] at hlt_ceil
            have hkn : k < ⌈r * 2 ^ m⌉₊ := by
              exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ≥0) < 2 ^ m)).mp
                (WithTop.coe_lt_coe.mp hlt_ceil)
            exact WithTop.coe_lt_coe.mpr ((div_lt_iff₀ (by positivity)).mpr (Nat.lt_ceil.mp hkn))
        exact subset_closure (mem_of_lt_firstExitTime hlt_τ)
      have htelesc (ω : Ω) :
          g (X ((σm m ω).untopD 0) ω) - g z =
            ∑ k ∈ Finset.range N, (A k).indicator
              (fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) ω := by
        have hH_eq : ((H : ℝ≥0) : WithTop ℝ≥0) = (hoDyadPoint m N : WithTop ℝ≥0) := by
          congr 1; dsimp only [hoDyadPoint, N]; push_cast
          exact (mul_div_cancel_right₀ (H : ℝ≥0) (by positivity)).symm
        obtain ⟨K, hK_le, hσ_eq⟩ : ∃ K ≤ N, σm m ω = (hoDyadPoint m K : WithTop ℝ≥0) := by
          cases hτw : τ ω with
          | top =>
            refine ⟨N, le_rfl, ?_⟩
            simp only [σm, hτw, dyadicCeilTime_top, hH_eq, min_top_left]
          | coe r =>
            refine ⟨min ⌈r * 2 ^ m⌉₊ N, min_le_right _ _, ?_⟩
            have hc : (((⌈r * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m : ℝ≥0) : WithTop ℝ≥0) =
                (hoDyadPoint m ⌈r * 2 ^ m⌉₊ : WithTop ℝ≥0) := rfl
            simp only [σm, hτw, dyadicCeilTime_coe, hc, hH_eq]
            rcases le_total ⌈r * 2 ^ m⌉₊ N with hle | hle
            · rw [min_eq_left hle, min_eq_left (WithTop.coe_le_coe.mpr (hoDyadPoint_mono m hle))]
            · rw [min_eq_right hle, min_eq_right (WithTop.coe_le_coe.mpr (hoDyadPoint_mono m hle))]
        have hsplit : Finset.range N = Finset.range K ∪ Finset.Ico K N := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le K) hK_le).symm
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦
          (Finset.mem_Ico.mp hk2).1.not_gt (Finset.mem_range.mp hk1))]
        have htail : ∑ k ∈ Finset.Ico K N, (A k).indicator
            (fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) ω = 0 :=
          Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (by
            simp only [A, hσ_eq, mem_ofPred_eq, WithTop.coe_lt_coe, not_lt]
            exact hoDyadPoint_mono m (Finset.mem_Ico.mp hk).1) _
        have hhead : ∑ k ∈ Finset.range K, (A k).indicator
            (fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) ω =
            ∑ k ∈ Finset.range K,
              (g (X (hoDyadPoint m (k + 1)) ω) - g (X (hoDyadPoint m k) ω)) :=
          Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (by
            simp only [A, hσ_eq, mem_ofPred_eq, WithTop.coe_lt_coe]
            exact hoDyadPoint_strictMono m (Finset.mem_range.mp hk)) _
        rw [htail, add_zero, hhead, Finset.sum_range_sub (fun k ↦ g (X (hoDyadPoint m k) ω)),
          hσ_eq]
        have huntop : ((hoDyadPoint m K : WithTop ℝ≥0)).untopD 0 = hoDyadPoint m K :=
          WithTop.untopD_coe _ _
        have h0pt : hoDyadPoint m 0 = 0 := by simp [hoDyadPoint]
        rw [huntop, h0pt, hX_zero ω]
      have hstep_int (k : ℕ) : Integrable ((A k).indicator
          fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) P := by
        have hm : Measurable ((A k).indicator
            fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) :=
          Measurable.indicator
            ((hg_cd.continuous.measurable.comp
              (measurable_euclideanDisplacedProcess z hW'_meas (hoDyadPoint m (k + 1)))).sub
              (hg_cd.continuous.measurable.comp
                (measurable_euclideanDisplacedProcess z hW'_meas (hoDyadPoint m k)))) (hA_meas k)
        refine Integrable.of_bound hm.aestronglyMeasurable (2 * Cg)
          (Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ A k
        · rw [Set.indicator_of_mem hω]
          exact (norm_sub_le _ _).trans
            ((add_le_add (hg_bound _) (hg_bound _)).trans_eq (two_mul Cg).symm)
        · simp [Set.indicator_of_notMem hω, hCg_nn]
      have hterm_bound (k : ℕ) :
          |∫ ω, (A k).indicator
              (fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) ω ∂P| ≤
            Cg * (Fintype.card ι : ℝ) ^ 3 * μ3 * sm ^ 3 := by
        let uk := hoDyadPoint m k
        let uk1 := hoDyadPoint m (k + 1)
        have huk_le : uk ≤ uk1 := hoDyadPoint_mono m (Nat.le_succ k)
        have hsub_t : uk1 - uk = Δt := by
          apply NNReal.eq
          have hreal : (uk1 : ℝ) - (uk : ℝ) = (Δt : ℝ) := by
            dsimp only [uk1, uk, hoDyadPoint, Δt]; push_cast; ring
          rwa [NNReal.coe_sub huk_le]
        obtain ⟨hind_c, hind_f⟩ := hW'_filt.2.2.2 huk_le
        let δ : ι → Ω → ℝ := fun i ω ↦ W' i uk1 ω - W' i uk ω
        let Y : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ δ i ω)
        have hδ_meas (i : ι) : Measurable (δ i) := (hW'_meas i uk1).sub (hW'_meas i uk)
        have hX_step (ω : Ω) : X uk1 ω = X uk ω + Y ω := by ext i; simp [X, Y, δ, add_assoc]
        have hδ_law (i : ι) : HasLaw (δ i) (gaussianReal 0 Δt) P := by
          have hl := (hW'_filt.2.1 i).hasLaw_sub_of_le huk_le
          rwa [hsub_t] at hl
        have hδ_int1 (i : ι) : Integrable (δ i) P := by
          have hi : Integrable id (gaussianReal 0 Δt) := (memLp_id_gaussianReal 1).integrable le_rfl
          rwa [← (hδ_law i).map_eq,
            integrable_map_measure aestronglyMeasurable_id (hδ_meas i).aemeasurable] at hi
        have hδ_int2 (i : ι) : Integrable (fun ω ↦ δ i ω ^ 2) P := by
          have hi : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 Δt) :=
            (memLp_id_gaussianReal 2).integrable_sq
          rwa [← (hδ_law i).map_eq,
            integrable_map_measure (by fun_prop) (hδ_meas i).aemeasurable] at hi
        have hδ_int_mul (i j : ι) : Integrable (fun ω ↦ δ i ω * δ j ω) P := by
          refine ((hδ_int2 i).add (hδ_int2 j)).mono'
            ((hδ_meas i).aestronglyMeasurable.mul (hδ_meas j).aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h2 : 2 * |δ i ω| * |δ j ω| ≤ |δ i ω| ^ 2 + |δ j ω| ^ 2 :=
            two_mul_le_add_sq |δ i ω| |δ j ω|
          simp only [sq_abs] at h2
          simp only [Pi.add_apply]
          linarith [sq_nonneg (δ i ω), sq_nonneg (δ j ω)]
        have hδ_int3 (i : ι) : Integrable (fun ω ↦ |δ i ω| ^ 3) P := by
          have hi : Integrable (fun x : ℝ ↦ ‖x‖ ^ 3) (gaussianReal 0 Δt) :=
            (memLp_id_gaussianReal 3).integrable_norm_pow (by norm_num)
          rw [← (hδ_law i).map_eq,
            integrable_map_measure (by fun_prop) (hδ_meas i).aemeasurable] at hi
          simpa only [Function.comp_def, Real.norm_eq_abs] using hi
        have hδ_mean (i : ι) : ∫ ω, δ i ω ∂P = 0 := by
          have h1 : ∫ ω, δ i ω ∂P = ∫ x : ℝ, x ∂(P.map (δ i)) :=
            (integral_map (hδ_meas i).aemeasurable aestronglyMeasurable_id).symm
          rw [h1, (hδ_law i).map_eq, integral_id_gaussianReal]
        have hδ_sq (i : ι) : ∫ ω, δ i ω * δ i ω ∂P = (Δt : ℝ) := by
          have hv : Var[δ i; P] = (Δt : ℝ) := by
            rw [← variance_id_map (hδ_meas i).aemeasurable, (hδ_law i).map_eq,
              variance_id_gaussianReal]
          rw [variance_eq_integral (hδ_meas i).aemeasurable] at hv
          simpa only [hδ_mean i, sub_zero, sq] using hv
        have hδ_cross {i j : ι} (hij : i ≠ j) : ∫ ω, δ i ω * δ j ω ∂P = 0 := by
          rw [(hind_c.indepFun hij).integral_fun_mul_eq_mul_integral
            (hδ_meas i).aestronglyMeasurable (hδ_meas j).aestronglyMeasurable, hδ_mean i, zero_mul]
        have hδ_abs3 (i : ι) : ∫ ω, |δ i ω| ^ 3 ∂P = sm ^ 3 * μ3 := by
          have hmap_g : (gaussianReal 0 1).map (fun x : ℝ ↦ sm * x) = gaussianReal 0 Δt := by
            rw [gaussianReal_map_const_mul]; congr 1; · ring
            · apply NNReal.eq; simp [hsm_sq]
          have hc_pow : Continuous (fun x : ℝ ↦ |x| ^ 3) := continuous_abs.pow 3
          rw [← integral_map (hδ_meas i).aemeasurable hc_pow.aestronglyMeasurable,
            (hδ_law i).map_eq, ← hmap_g,
            integral_map (measurable_const_mul sm).aemeasurable hc_pow.aestronglyMeasurable]
          have hpull : (fun x : ℝ ↦ |sm * x| ^ 3) = fun x : ℝ ↦ sm ^ 3 * |x| ^ 3 := by
            ext x; rw [abs_mul, abs_of_pos hsm_pos, mul_pow]
          simp_rw [hpull]; exact integral_const_mul (sm ^ 3) _
        have hfactor_filt {Φ : Ω → ℝ} (hΦ_m : Measurable[ℱ uk] Φ) (hΦ_b : ∀ ω, ‖Φ ω‖ ≤ Cg)
            {Ψ : (ι → ℝ) → ℝ} (hΨ_m : Measurable Ψ)
            (hΨ_int : Integrable (fun ω ↦ Ψ (fun i ↦ δ i ω)) P) :
            Integrable (fun ω ↦ Φ ω * Ψ (fun i ↦ δ i ω)) P ∧
              ∫ ω, Φ ω * Ψ (fun i ↦ δ i ω) ∂P =
                (∫ ω, Φ ω ∂P) * ∫ ω, Ψ (fun i ↦ δ i ω) ∂P := by
          have hΦ_meas : Measurable Φ := hΦ_m.mono (ℱ.le uk) le_rfl
          have hint : Integrable (fun ω ↦ Φ ω * Ψ (fun i ↦ δ i ω)) P :=
            (hΨ_int.norm.const_mul Cg).mono'
              (hΦ_meas.aestronglyMeasurable.mul hΨ_int.aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hΦ_b ω) (norm_nonneg _))
          have hind_base : IndepFun Φ (fun ω i ↦ δ i ω) P :=
            (IndepFun_iff_Indep _ _ P).mpr (indep_of_indep_of_le_left hind_f.symm hΦ_m.comap_le)
          have hind_Ψ : IndepFun Φ (fun ω ↦ Ψ (fun i ↦ δ i ω)) P :=
            hind_base.comp measurable_id hΨ_m
          exact ⟨hint, hind_Ψ.integral_fun_mul_eq_mul_integral
            hΦ_meas.aestronglyMeasurable hΨ_int.aestronglyMeasurable⟩
        let b := EuclideanSpace.basisFun ι ℝ
        let Φ1 : ι → Ω → ℝ := fun i ↦ (A k).indicator
          fun ω' ↦ iteratedFDeriv ℝ 1 g (X uk ω') (fun _ ↦ b i)
        let Φ2 : ι → ι → Ω → ℝ := fun i j ↦ (A k).indicator
          fun ω' ↦ iteratedFDeriv ℝ 2 g (X uk ω') ![b i, b j]
        have hΦ1_m (i : ι) : Measurable[ℱ uk] (Φ1 i) :=
          Measurable.indicator
            (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ
              (fun _ ↦ b i)).continuous.comp
              (hg_cd.continuous_iteratedFDeriv (by simp))).measurable.comp (hX_adp uk)) (hA_filt k)
        have hΦ1_b (i : ι) (ω : Ω) : ‖Φ1 i ω‖ ≤ Cg := by
          by_cases hω : ω ∈ A k
          · simp only [Φ1, Set.indicator_of_mem hω]
            have hop := (iteratedFDeriv ℝ 1 g (X uk ω)).le_opNorm (fun _ : Fin 1 ↦ b i)
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
              b.norm_eq_one i, mul_one] at hop
            exact hop.trans (hg1_bound _)
          · simp [Φ1, Set.indicator_of_notMem hω, hCg_nn]
        have hΦ2_m (i j : ι) : Measurable[ℱ uk] (Φ2 i j) :=
          Measurable.indicator
            (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ
              ![b i, b j]).continuous.comp
              (hg_cd.continuous_iteratedFDeriv (by simp))).measurable.comp (hX_adp uk)) (hA_filt k)
        have hΦ2_b (i j : ι) (ω : Ω) : ‖Φ2 i j ω‖ ≤ Cg := by
          by_cases hω : ω ∈ A k
          · simp only [Φ2, Set.indicator_of_mem hω]
            have hop := (iteratedFDeriv ℝ 2 g (X uk ω)).le_opNorm ![b i, b j]
            have hprod : ∏ r : Fin 2, ‖![b i, b j] r‖ = 1 := by
              simp [Fin.prod_univ_two, b.norm_eq_one]
            rw [hprod, mul_one] at hop; exact hop.trans (hg2_bound _)
          · simp [Φ2, Set.indicator_of_notMem hω, hCg_nn]
        let L1 : Ω → ℝ := fun ω ↦ ∑ i : ι, Φ1 i ω * δ i ω
        let L2 : Ω → ℝ := fun ω ↦ (2 : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, Φ2 i j ω * (δ i ω * δ j ω)
        let Rem : Ω → ℝ := fun ω ↦ (A k).indicator
          (fun ω' ↦ g (X uk1 ω') - g (X uk ω') -
            iteratedFDeriv ℝ 1 g (X uk ω') (fun _ ↦ Y ω') -
            (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g (X uk ω') (fun _ ↦ Y ω')) ω
        have hL1_fac (i : ι) := hfactor_filt (hΦ1_m i) (hΦ1_b i) (measurable_pi_apply i) (hδ_int1 i)
        have hL2_fac (i j : ι) := hfactor_filt (hΦ2_m i j) (hΦ2_b i j)
          (Ψ := fun f ↦ f i * f j) ((measurable_pi_apply i).mul (measurable_pi_apply j))
          (hδ_int_mul i j)
        have hL1_int : Integrable L1 P := integrable_finsetSum _ fun i _ ↦ (hL1_fac i).1
        have hL2_int : Integrable L2 P :=
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hL2_fac i j).1
            ).const_mul (2 : ℝ)⁻¹
        have hL1_zero : ∫ ω, L1 ω ∂P = 0 := by
          rw [integral_finsetSum _ fun i _ ↦ (hL1_fac i).1]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [(hL1_fac i).2, hδ_mean i, mul_zero]
        have hL2_zero : ∫ ω, L2 ω ∂P = 0 := by
          simp only [L2, integral_const_mul]
          rw [integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ (hL2_fac i j).1]
          have hsum_ij : (∑ i : ι, ∫ ω, ∑ j : ι, Φ2 i j ω * (δ i ω * δ j ω) ∂P) =
              ∑ i : ι, (∫ ω, Φ2 i i ω ∂P) * (Δt : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun j _ ↦ (hL2_fac i j).1, Finset.sum_eq_single i]
            · rw [(hL2_fac i i).2, hδ_sq i]
            · intro j _ hij; rw [(hL2_fac i j).2, hδ_cross hij.symm, mul_zero]
            · intro hi; exact False.elim (hi (Finset.mem_univ i))
          rw [hsum_ij, ← Finset.sum_mul]
          have hΦ2_int (i : ι) : Integrable (Φ2 i i) P :=
            Integrable.of_bound ((hΦ2_m i i).mono (ℱ.le uk) le_rfl).aestronglyMeasurable Cg
              (Eventually.of_forall (hΦ2_b i i))
          rw [← integral_finsetSum _ fun i _ ↦ hΦ2_int i]
          have hpt_zero (ω : Ω) : ∑ i : ι, Φ2 i i ω = 0 := by
            by_cases hω : ω ∈ A k
            · simp only [Φ2, Set.indicator_of_mem hω]
              exact (congrFun
                (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b)
                (X uk ω)).symm.trans (hg_lap (X uk ω) (hA_inV k ω hω))
            · simp [Φ2, Set.indicator_of_notMem hω]
          simp [hpt_zero]
        have hdecomp (ω : Ω) :
            (A k).indicator (fun ω' ↦ g (X uk1 ω') - g (X uk ω')) ω =
              L1 ω + L2 ω + Rem ω := by
          by_cases hω : ω ∈ A k
          · have h1 : L1 ω = iteratedFDeriv ℝ 1 g (X uk ω) (fun _ ↦ Y ω) := by
              simp only [L1, Φ1, Set.indicator_of_mem hω]
              rw [cmlm_apply_one_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by simp [Y, b, mul_comm]
            have h2 : L2 ω = (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g (X uk ω) (fun _ ↦ Y ω) := by
              simp only [L2, Φ2, Set.indicator_of_mem hω]
              rw [cmlm_apply_two_sum]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                simp [Y, b, mul_comm]
            simp only [Rem, Set.indicator_of_mem hω, h1, h2]; ring
          · simp [L1, L2, Φ1, Φ2, Rem, Set.indicator_of_notMem hω]
        have hRem_int : Integrable Rem P := by
          have heq : Rem = fun ω ↦
              (A k).indicator (fun ω' ↦ g (X uk1 ω') - g (X uk ω')) ω - (L1 ω + L2 ω) := by
            ext ω; linarith [hdecomp ω]
          rw [heq]; exact (hstep_int k).sub (hL1_int.add hL2_int)
        have hInt_eq : ∫ ω, (A k).indicator (fun ω' ↦ g (X uk1 ω') - g (X uk ω')) ω ∂P =
            ∫ ω, Rem ω ∂P := by
          simp_rw [hdecomp]
          rw [integral_add (f := fun ω ↦ L1 ω + L2 ω) (g := Rem) (hL1_int.add hL2_int) hRem_int,
            integral_add hL1_int hL2_int, hL1_zero, hL2_zero, add_zero, zero_add]
        have hRem_bound (ω : Ω) : ‖Rem ω‖ ≤
            Cg * (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, |δ i ω| ^ 3 := by
          by_cases hω : ω ∈ A k
          · simp only [Rem, Set.indicator_of_mem hω, Real.norm_eq_abs, hX_step ω]
            refine (taylor_cubic_remainder_bound hg_cd hg3_bound (X uk ω) (Y ω)).trans ?_
            calc Cg * ‖Y ω‖ ^ 3
                ≤ Cg * ((Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, |Y ω i| ^ 3) :=
                  mul_le_mul_of_nonneg_left (norm_pow_three_le_card_sq_mul_sum (Y ω)) hCg_nn
              _ = Cg * (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, |δ i ω| ^ 3 := by simp [Y, mul_assoc]
          · simp only [Rem, Set.indicator_of_notMem hω, norm_zero]
            exact mul_nonneg (mul_nonneg hCg_nn (sq_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ by positivity)
        have hMaj_int : Integrable (fun ω ↦
            Cg * (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, |δ i ω| ^ 3) P :=
          (integrable_finsetSum _ fun i _ ↦ hδ_int3 i).const_mul _
        rw [hInt_eq, ← Real.norm_eq_abs]
        calc ‖∫ ω, Rem ω ∂P‖
            ≤ ∫ ω, Cg * (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, |δ i ω| ^ 3 ∂P :=
              norm_integral_le_of_norm_le hMaj_int (Eventually.of_forall hRem_bound)
          _ = Cg * (Fintype.card ι : ℝ) ^ 2 * ∑ i : ι, ∫ ω, |δ i ω| ^ 3 ∂P := by
              rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hδ_int3 i]
          _ = Cg * (Fintype.card ι : ℝ) ^ 3 * μ3 * sm ^ 3 := by simp [hδ_abs3]; ring
      have hσm_int : Integrable (fun ω ↦ g (X ((σm m ω).untopD 0) ω)) P :=
        Integrable.of_bound (hσm_meas m).aestronglyMeasurable Cg
          (Eventually.of_forall fun _ ↦ hg_bound _)
      have hdiff_int : ∫ ω, g (X ((σm m ω).untopD 0) ω) ∂P - g z =
          ∑ k ∈ Finset.range N, ∫ ω, (A k).indicator
            (fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) ω ∂P := by
        have h1 : ∫ ω, g (X ((σm m ω).untopD 0) ω) ∂P - g z =
            ∫ ω, (g (X ((σm m ω).untopD 0) ω) - g z) ∂P := by
          rw [integral_sub hσm_int (integrable_const (g z)), integral_const, probReal_univ,
            one_smul]
        rw [h1]; simp_rw [htelesc]; exact integral_finsetSum _ fun k _ ↦ hstep_int k
      rw [hdiff_int]
      have h2m_sm : (2 : ℝ) ^ m * sm ^ 3 = sm := by
        have hsq : sm ^ 2 = (2 ^ m : ℝ)⁻¹ := by simpa [Δt] using hsm_sq
        calc (2 : ℝ) ^ m * sm ^ 3 = ((2 : ℝ) ^ m * sm ^ 2) * sm := by ring
          _ = sm := by rw [hsq, mul_inv_cancel₀ (by positivity), one_mul]
      calc |∑ k ∈ Finset.range N, ∫ ω, (A k).indicator
              (fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) ω ∂P|
          ≤ ∑ k ∈ Finset.range N, |∫ ω, (A k).indicator
              (fun ω' ↦ g (X (hoDyadPoint m (k + 1)) ω') - g (X (hoDyadPoint m k) ω')) ω ∂P| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range N, (Cg * (Fintype.card ι : ℝ) ^ 3 * μ3 * sm ^ 3) :=
            Finset.sum_le_sum fun k _ ↦ hterm_bound k
        _ = (H : ℝ) * ((2 : ℝ) ^ m * sm ^ 3) * (Cg * (Fintype.card ι : ℝ) ^ 3 * μ3) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, N, Nat.cast_mul,
              Nat.cast_pow, Nat.cast_ofNat]; ring
        _ = Cg * (Fintype.card ι : ℝ) ^ 3 * μ3 * (H : ℝ) * sm := by rw [h2m_sm]; ring
    have htend_pt (ω : Ω) : Tendsto (fun m ↦ g (X ((σm m ω).untopD 0) ω)) atTop
        (𝓝 (g (X ((min (τ ω) ((H : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω))) := by
      have ht_time : Tendsto (fun m ↦ (σm m ω).untopD 0) atTop
          (𝓝 ((min (τ ω) ((H : ℝ≥0) : WithTop ℝ≥0)).untopD 0)) := by
        cases hτw : τ ω with
        | top => simp [σm, hτw]
        | coe r =>
          have hdyad : Tendsto (fun m ↦ (⌈r * 2 ^ m⌉₊ : ℝ≥0) / (2 ^ m : ℝ≥0)) atTop (𝓝 r) := by
            have hup : Tendsto (fun m : ℕ ↦ r + (1 : ℝ≥0) / (2 : ℝ≥0) ^ m) atTop (𝓝 r) := by
              have hinv : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ m) atTop (𝓝 0) :=
                NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ≥0) / (2 : ℝ≥0) ^ m) atTop (𝓝 0) :=
                hinv.congr fun m ↦ by rw [one_div, inv_pow]
              simpa using (tendsto_const_nhds (x := r)).add hdiv
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
              (fun _ ↦ (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)) fun _ ↦ ?_
            rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
            exact (Nat.ceil_lt_add_one (by positivity)).le
          refine (hdyad.min tendsto_const_nhds).congr fun m ↦ ?_
          simp only [σm, hτw, dyadicCeilTime_coe]
          rcases le_total ((⌈r * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) (H : ℝ≥0) with hle | hle
          · rw [min_eq_left hle, min_eq_left (WithTop.coe_le_coe.mpr hle)]; rfl
          · rw [min_eq_right hle, min_eq_right (WithTop.coe_le_coe.mpr hle)]; rfl
      exact (hg_cd.continuous.comp (hX_cont ω)).continuousAt.tendsto.comp ht_time
    have htend_int : Tendsto (fun m ↦ ∫ ω, g (X ((σm m ω).untopD 0) ω) ∂P) atTop
        (𝓝 (∫ ω, g (X ((min (τ ω) ((H : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ Cg)
        (fun m ↦ (hσm_meas m).aestronglyMeasurable) (integrable_const Cg)
        (fun _ ↦ Eventually.of_forall fun _ ↦ hg_bound _) (Eventually.of_forall htend_pt)
    have hsm_lt_one : (Real.sqrt 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one, one_pow]; norm_num)
    have htend_rhs : Tendsto
        (fun m : ℕ ↦ Cg * (Fintype.card ι : ℝ) ^ 3 * μ3 * (H : ℝ) * ((Real.sqrt 2)⁻¹) ^ m)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsm_lt_one).const_mul
        (Cg * (Fintype.card ι : ℝ) ^ 3 * μ3 * (H : ℝ))
    have hdiff_zero : Tendsto (fun m ↦ ∫ ω, g (X ((σm m ω).untopD 0) ω) ∂P - g z) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall fun m ↦ by rw [Real.norm_eq_abs]; exact h_approx m)
        htend_rhs
    exact sub_eq_zero.mp (tendsto_nhds_unique (htend_int.sub tendsto_const_nhds) hdiff_zero)
  have hH_meas (H : ℕ) : Measurable
      (fun ω ↦ g (X ((min (τ ω) ((H : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω)) := by
    have hst := hτ_st.min (isStoppingTime_const ℱ (H : ℝ≥0))
    exact hg_cd.continuous.measurable.comp
      ((measurable_stopped_untopD hX_adp hX_cont hst).mono hst.measurableSpace_le le_rfl)
  have htend_H_ae : ∀ᵐ ω ∂P, Tendsto
      (fun H : ℕ ↦ g (X ((min (τ ω) ((H : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω))
      atTop (𝓝 (g (X ((τ ω).untopD 0) ω))) := by
    filter_upwards [hτ_fin] with ω hω
    cases hτw : τ ω with
    | top => exact absurd hτw hω.ne
    | coe r =>
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈r⌉₊) fun H hH ↦ ?_
      have hrH : (r : WithTop ℝ≥0) ≤ ((H : ℝ≥0) : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr ((Nat.le_ceil r).trans (Nat.cast_le.mpr hH))
      rw [min_eq_left hrH]
  have htend_int_H : Tendsto
      (fun H : ℕ ↦ ∫ ω, g (X ((min (τ ω) ((H : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω) ∂P)
      atTop (𝓝 (∫ ω, g (X ((τ ω).untopD 0) ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Cg)
      (fun H ↦ (hH_meas H).aestronglyMeasurable) (integrable_const Cg)
      (fun _ ↦ Eventually.of_forall fun _ ↦ hg_bound _) htend_H_ae
  have hg_int_eq : ∫ ω, g (X ((τ ω).untopD 0) ω) ∂P = g z :=
    tendsto_nhds_unique (htend_int_H.congr fun H ↦ hstep_H H) tendsto_const_nhds
  have hae_gu : (fun ω ↦ u (X ((τ ω).untopD 0) ω)) =ᵐ[P] fun ω ↦ g (X ((τ ω).untopD 0) ω) := by
    filter_upwards [hτ_fin] with ω hω
    have hfr : X ((τ ω).untopD 0) ω ∈ frontier V :=
      mem_frontier_of_firstExitTime_lt_top hVo (hX_cont ω) (by rw [hX_zero ω]; exact hz) hω
    exact (hg_val _ (frontier_subset_closure hfr)).symm
  rw [integral_congr_ae hae_gu, hg_int_eq, hg_z]

end HarmonicOptionalStopping

end TauCeti.Probability

/-! ### 2. Ball Harmonic Measure and Brownian Exit Law from a Ball -/

namespace ProbabilityTheory

section BallHarmonicMeasure

private def sphereAffineMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
  x + r • (y : EuclideanSpace ℝ (Fin d))

private lemma continuous_sphereAffineMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      x + r • (y : EuclideanSpace ℝ (Fin d))) := by
  fun_prop

private lemma measurable_sphereAffineMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Measurable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      x + r • (y : EuclideanSpace ℝ (Fin d))) :=
  (continuous_sphereAffineMap d x r).measurable

private lemma sphereAffineMap_mem_sphere {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    x + r • (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.sphere x r := by
  rw [mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr, norm_eq_of_mem_sphere y, mul_one]

/-- **Harmonic measure on the sphere `Metric.sphere x r`** in `EuclideanSpace ℝ (Fin d)` with pole
`z`, defined by pushing forward the unit-sphere surface measure weighted by
`TauCeti.ballPoissonKernel d (r⁻¹ • (z - x))` under the affine homothety `y ↦ x + r • y`. -/
def ballHarmonicMeasure (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).withDensity
    (fun y ↦ ENNReal.ofReal (ballPoissonKernel d (r⁻¹ • (z - x)) y))).map
    (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      x + r • (y : EuclideanSpace ℝ (Fin d)))

/-- Explicit unfolding of `ballHarmonicMeasure`. -/
theorem ballHarmonicMeasure_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ballHarmonicMeasure d x r z =
      ((volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).withDensity
        (fun y ↦ ENNReal.ofReal (ballPoissonKernel d (r⁻¹ • (z - x)) y))).map
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          x + r • (y : EuclideanSpace ℝ (Fin d))) := rfl

/-- For `r ≥ 0`, `ballHarmonicMeasure d x r z` is supported on `Metric.sphere x r` (its complement
has measure zero). -/
@[simp]
theorem ballHarmonicMeasure_compl_sphere (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin d)) :
    ballHarmonicMeasure d x r z (Metric.sphere x r)ᶜ = 0 := by
  rw [ballHarmonicMeasure_def,
    Measure.map_apply (measurable_sphereAffineMap d x r) isClosed_sphere.measurableSet.compl]
  have hempty : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      x + r • (y : EuclideanSpace ℝ (Fin d))) ⁻¹' (Metric.sphere x r)ᶜ = ∅ := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact sphereAffineMap_mem_sphere x hr y
  simp [hempty]

private lemma norm_inv_smul_sub_lt_one {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ Metric.ball x r) :
    ‖r⁻¹ • (z - x)‖ < 1 := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm]
  exact (inv_mul_lt_iff₀ hr).mpr (by simpa using mem_ball.mp hz)

/-- For `d ≠ 0`, `r > 0`, and `z ∈ Metric.ball x r`, `ballHarmonicMeasure d x r z` is a probability
measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem ballHarmonicMeasure_isProbabilityMeasure {d : ℕ} [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball x r) :
    IsProbabilityMeasure (ballHarmonicMeasure d x r z) := by
  constructor
  have hw := norm_inv_smul_sub_lt_one hr hz
  have hK_int : Integrable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ballPoissonKernel d (r⁻¹ • (z - x)) y) volume.toSphere := by
    simpa only [mul_one] using integrable_ballPoissonKernel_mul (integrable_const (1 : ℝ))
  have hK_nn : 0 ≤ᵐ[volume.toSphere] fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ballPoissonKernel d (r⁻¹ • (z - x)) y :=
    Eventually.of_forall fun y ↦ (ballPoissonKernel_pos_on_sphere _ hw y).le
  rw [ballHarmonicMeasure_def, Measure.map_apply (measurable_sphereAffineMap d x r) .univ,
    preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hK_int hK_nn,
    integral_ballPoissonKernel (NeZero.ne d) hw, ENNReal.ofReal_one]

/-- For `r ≥ 0`, `ballHarmonicMeasure d x r` assigns total measure `1` to `Metric.sphere x r` when
`d ≠ 0`, `r > 0`, and `z ∈ Metric.ball x r`. -/
theorem ballHarmonicMeasure_sphere_eq_one {d : ℕ} [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball x r) :
    ballHarmonicMeasure d x r z (Metric.sphere x r) = 1 := by
  have := ballHarmonicMeasure_isProbabilityMeasure hr hz
  have hdisj : (Metric.sphere x r ∪ (Metric.sphere x r)ᶜ) = Set.univ := Set.union_compl_self _
  have huniv : ballHarmonicMeasure d x r z Set.univ = 1 := measure_univ
  rw [← hdisj, measure_union disjoint_compl_right isClosed_sphere.measurableSet.compl,
    ballHarmonicMeasure_compl_sphere d x hr.le z, add_zero] at huniv
  exact huniv

/-- **Poisson integral identity for `ballHarmonicMeasure`**: for `r > 0`, `z ∈ Metric.ball x r`,
and `f` continuous on `Metric.sphere x r`, integrating `f` against `ballHarmonicMeasure d x r z`
equals the unit-ball Poisson integral of `y ↦ f (x + r • y)` evaluated at `r⁻¹ • (z - x)`. -/
theorem integral_ballHarmonicMeasure {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball x r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Metric.sphere x r)) :
    ∫ w, f w ∂ballHarmonicMeasure d x r z =
      ballPoissonIntegral
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          f (x + r • (y : EuclideanSpace ℝ (Fin d))))
        (r⁻¹ • (z - x)) := by
  by_cases hd : d = 0
  · subst hd
    have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun y ↦ zero_ne_one ((by simp [Subsingleton.elim y.val 0] : ‖y.val‖ = 0).symm.trans
        (norm_eq_of_mem_sphere y))⟩
    have hvol0 : (volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)) = 0 :=
      Measure.eq_zero_of_isEmpty _
    simp [ballHarmonicMeasure_def, ballPoissonIntegral_def, hvol0]
  have hw := norm_inv_smul_sub_lt_one hr hz
  let f_ext : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.sphere x r).indicator f
  have hf_ext_aesm : AEStronglyMeasurable f_ext (ballHarmonicMeasure d x r z) :=
    (aestronglyMeasurable_indicator_iff isClosed_sphere.measurableSet).mpr
      (hf.aestronglyMeasurable isClosed_sphere.measurableSet)
  have hf_ae : f =ᵐ[ballHarmonicMeasure d x r z] f_ext := by
    have hcompl : ∀ᵐ w ∂ballHarmonicMeasure d x r z, w ∈ Metric.sphere x r :=
      ae_iff.mpr (ballHarmonicMeasure_compl_sphere d x hr.le z)
    filter_upwards [hcompl] with w hw_sp
    simp [f_ext, Set.indicator_of_mem hw_sp]
  have hK_meas : Measurable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ENNReal.ofReal (ballPoissonKernel d (r⁻¹ • (z - x)) y)) :=
    (continuous_ballPoissonKernel_on_sphere _).measurable.ennreal_ofReal
  rw [integral_congr_ae hf_ae, ballHarmonicMeasure_def,
    integral_map (measurable_sphereAffineMap d x r).aemeasurable hf_ext_aesm,
    integral_withDensity_eq_integral_toReal_smul hK_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ballPoissonIntegral_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [ENNReal.toReal_ofReal (ballPoissonKernel_pos_on_sphere _ hw y).le, smul_eq_mul,
    f_ext, Set.indicator_of_mem (sphereAffineMap_mem_sphere x hr.le y)]

/-- **Poisson reproduction on balls**: for `d ≠ 0`, `r > 0`, `z ∈ Metric.ball x r`, and `h`
harmonic on `Metric.ball x r` and continuous on `Metric.closedBall x r`,
`∫ w, h w ∂ballHarmonicMeasure d x r z = h z`. -/
theorem integral_ballHarmonicMeasure_eq_of_harmonicOnNhd {d : ℕ} [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball x r)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn h (Metric.closedBall x r)) (hh : HarmonicOnNhd h (Metric.ball x r)) :
    ∫ w, h w ∂ballHarmonicMeasure d x r z = h z := by
  rw [integral_ballHarmonicMeasure hr hz (hc.mono sphere_subset_closedBall)]
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ h (x + r • y)
  have hu_aff : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ x + r • y) := by fun_prop
  have hu_cont : ContinuousOn u (Metric.closedBall 0 1) :=
    hc.comp hu_aff.continuousOn fun y hy ↦ by
      rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hy)
  have hu_harm : HarmonicOnNhd u (Metric.ball 0 1) :=
    (harmonicOnNhd_comp_const_add_smul_ball_iff x hr).mpr hh
  have hrep := eqOn_ballPoissonIntegral_of_harmonicOnNhd (NeZero.ne d) hu_cont hu_harm
    (mem_ball_zero_iff.mpr (norm_inv_smul_sub_lt_one hr hz))
  have hz_eq : x + r • (r⁻¹ • (z - x)) = z := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hu_val : u (r⁻¹ • (z - x)) = h z := by dsimp only [u]; rw [hz_eq]
  rw [← hu_val, hrep]

/-- **Affine equivariance of `ballHarmonicMeasure`**: for `s > 0`, pushing forward
`ballHarmonicMeasure d x r z` by `y ↦ a + s • y` gives
`ballHarmonicMeasure d (a + s • x) (s * r) (a + s • z)`. -/
theorem ballHarmonicMeasure_map_affine {d : ℕ} (a x z : EuclideanSpace ℝ (Fin d))
    (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (ballHarmonicMeasure d x r z).map (fun y ↦ a + s • y) =
      ballHarmonicMeasure d (a + s • x) (s * r) (a + s • z) := by
  rw [ballHarmonicMeasure_def, ballHarmonicMeasure_def]
  have hm_aff : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ a + s • y) := by fun_prop
  rw [Measure.map_map hm_aff (measurable_sphereAffineMap d x r)]
  have hcomp : ((fun y : EuclideanSpace ℝ (Fin d) ↦ a + s • y) ∘
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        x + r • (y : EuclideanSpace ℝ (Fin d))) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (a + s • x) + (s * r) • (y : EuclideanSpace ℝ (Fin d)) := by
    ext y; dsimp only [Function.comp_apply]; rw [smul_add, smul_smul, add_assoc]
  have harg : (s * r)⁻¹ • ((a + s • z) - (a + s • x)) = r⁻¹ • (z - x) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one]
  rw [hcomp, harg]

/-- **Upper Harnack bound for the Poisson kernel on `closedBall x (r / 2)`**: for `r > 0` and
`z ∈ Metric.closedBall x (r / 2)`,
`ballPoissonKernel d (r⁻¹ • (z - x)) y ≤ 2 ^ d * ballPoissonKernel d 0 y` for `y ∈ sphere 0 1`. -/
theorem ballPoissonKernel_le_of_mem_closedBall_half {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hz : z ∈ Metric.closedBall x (r / 2))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ballPoissonKernel d (r⁻¹ • (z - x)) y ≤
      (2 : ℝ) ^ d * ballPoissonKernel d 0 y := by
  by_cases hd : d = 0
  · subst hd; simp [ballPoissonKernel_def]
  have hvol := volume_real_unitBall_pos d
  set w := r⁻¹ • (z - x)
  have hw : ‖w‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hr).mpr (by linarith [mem_closedBall.mp hz])
  have hy : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere y
  have hdiff : 1 / 2 ≤ ‖w - (y : EuclideanSpace ℝ (Fin d))‖ := by
    have htri := norm_sub_norm_le (y : EuclideanSpace ℝ (Fin d)) w
    rw [norm_sub_rev] at htri; linarith
  have hpow : (1 / 2 : ℝ) ^ d ≤ ‖w - (y : EuclideanSpace ℝ (Fin d))‖ ^ d :=
    pow_le_pow_left₀ (by positivity) hdiff d
  rw [ballPoissonKernel_def, ballPoissonKernel_def]
  simp only [norm_zero, zero_pow two_ne_zero, sub_zero, zero_sub, norm_neg, hy, one_pow, mul_one]
  rw [show (2 : ℝ) ^ d * (1 / ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) =
      1 / ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (1 / 2 : ℝ) ^ d) by
    rw [one_div_pow]; field_simp]
  exact div_le_div₀ zero_le_one (by nlinarith [sq_nonneg ‖w‖]) (by positivity)
    (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **Lower Harnack bound for the Poisson kernel on `closedBall x (r / 2)`**: for `r > 0` and
`z ∈ Metric.closedBall x (r / 2)`,
`(3 / 4) * (2 / 3) ^ d * ballPoissonKernel d 0 y ≤ ballPoissonKernel d (r⁻¹ • (z - x)) y`
for every `y ∈ Metric.sphere 0 1`. -/
theorem le_ballPoissonKernel_of_mem_closedBall_half {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hz : z ∈ Metric.closedBall x (r / 2))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ d * ballPoissonKernel d 0 y ≤
      ballPoissonKernel d (r⁻¹ • (z - x)) y := by
  by_cases hd : d = 0
  · subst hd; simp [ballPoissonKernel_def]
  have hvol := volume_real_unitBall_pos d
  set w := r⁻¹ • (z - x)
  have hw : ‖w‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hr).mpr (by linarith [mem_closedBall.mp hz])
  have hy : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere y
  have hdiff : ‖w - (y : EuclideanSpace ℝ (Fin d))‖ ≤ 3 / 2 :=
    (norm_sub_le _ _).trans (by linarith)
  have hdiff_pos : 0 < ‖w - (y : EuclideanSpace ℝ (Fin d))‖ := by
    have htri := norm_sub_norm_le (y : EuclideanSpace ℝ (Fin d)) w
    rw [norm_sub_rev] at htri; linarith
  have hpow : ‖w - (y : EuclideanSpace ℝ (Fin d))‖ ^ d ≤ (3 / 2 : ℝ) ^ d :=
    pow_le_pow_left₀ hdiff_pos.le hdiff d
  rw [ballPoissonKernel_def, ballPoissonKernel_def]
  simp only [norm_zero, zero_pow two_ne_zero, sub_zero, zero_sub, norm_neg, hy, one_pow, mul_one]
  rw [show (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ d *
      (1 / ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) =
      (3 / 4 : ℝ) /
        ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (3 / 2 : ℝ) ^ d) by
    have h23 : (2 / 3 : ℝ) ^ d = ((3 / 2 : ℝ) ^ d)⁻¹ := by rw [← inv_pow]; congr 1; norm_num
    rw [h23]; field_simp]
  exact div_le_div₀ (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg w]) (by positivity)
    (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **Upper Harnack measure comparison on `closedBall x (r / 2)`**: for `r > 0` and
`z ∈ Metric.closedBall x (r / 2)`,
`ballHarmonicMeasure d x r z ≤ ENNReal.ofReal (2 ^ d) • ballHarmonicMeasure d x r x`. -/
theorem ballHarmonicMeasure_le_smul_center_of_mem_closedBall_half {d : ℕ}
    {x z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ Metric.closedBall x (r / 2)) :
    ballHarmonicMeasure d x r z ≤ ENNReal.ofReal ((2 : ℝ) ^ d) • ballHarmonicMeasure d x r x := by
  rw [Measure.le_iff]
  intro S hS
  rw [ballHarmonicMeasure_def, ballHarmonicMeasure_def, smul_apply,
    Measure.map_apply (measurable_sphereAffineMap d x r) hS,
    Measure.map_apply (measurable_sphereAffineMap d x r) hS, smul_eq_mul,
    withDensity_apply _ ((measurable_sphereAffineMap d x r) hS),
    withDensity_apply _ ((measurable_sphereAffineMap d x r) hS),
    ← lintegral_const_mul (ENNReal.ofReal ((2 : ℝ) ^ d))
      ((continuous_ballPoissonKernel_on_sphere _).measurable.ennreal_ofReal)]
  refine lintegral_mono fun y ↦ ?_
  simp only [sub_self, smul_zero, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ d)]
  exact ENNReal.ofReal_le_ofReal (ballPoissonKernel_le_of_mem_closedBall_half hr hz y)

/-- **Lower Harnack measure comparison on `closedBall x (r / 2)`**: for `r > 0` and
`z ∈ Metric.closedBall x (r / 2)`,
`ENNReal.ofReal ((3 / 4) * (2 / 3) ^ d) • ballHarmonicMeasure d x r x ≤
ballHarmonicMeasure d x r z`. -/
theorem smul_center_le_ballHarmonicMeasure_of_mem_closedBall_half {d : ℕ}
    {x z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ Metric.closedBall x (r / 2)) :
    ENNReal.ofReal ((3 / 4 : ℝ) * (2 / 3 : ℝ) ^ d) • ballHarmonicMeasure d x r x ≤
      ballHarmonicMeasure d x r z := by
  rw [Measure.le_iff]
  intro S hS
  rw [ballHarmonicMeasure_def, ballHarmonicMeasure_def, smul_apply,
    Measure.map_apply (measurable_sphereAffineMap d x r) hS,
    Measure.map_apply (measurable_sphereAffineMap d x r) hS, smul_eq_mul,
    withDensity_apply _ ((measurable_sphereAffineMap d x r) hS),
    withDensity_apply _ ((measurable_sphereAffineMap d x r) hS),
    ← lintegral_const_mul (ENNReal.ofReal ((3 / 4 : ℝ) * (2 / 3 : ℝ) ^ d))
      ((continuous_ballPoissonKernel_on_sphere _).measurable.ennreal_ofReal)]
  refine lintegral_mono fun y ↦ ?_
  simp only [sub_self, smul_zero,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ d)]
  exact ENNReal.ofReal_le_ofReal (le_ballPoissonKernel_of_mem_closedBall_half hr hz y)

/-- For `r > 0` and `f` continuous on `Metric.sphere x r`,
`z ↦ ∫ w, f w ∂ballHarmonicMeasure d x r z` is harmonic on `Metric.ball x r`. -/
theorem harmonicOnNhd_integral_ballHarmonicMeasure {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (Metric.sphere x r)) :
    HarmonicOnNhd (fun z ↦ ∫ w, f w ∂ballHarmonicMeasure d x r z) (Metric.ball x r) := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun y ↦ f (x + r • (y : EuclideanSpace ℝ (Fin d)))
  have hP : HarmonicOnNhd (ballPoissonIntegral g) (Metric.ball 0 1) :=
    harmonicOnNhd_ballPoissonIntegral.mono fun y hy hs ↦
      (mem_ball_zero_iff.mp hy).ne (mem_sphere_zero_iff_norm.mp hs)
  have hscaled : HarmonicOnNhd (fun z ↦ ballPoissonIntegral g (r⁻¹ • (z - x)))
      (Metric.ball x r) := by
    rw [← harmonicOnNhd_comp_const_add_smul_ball_iff x hr]
    have hcomp : (fun y ↦ ballPoissonIntegral g (r⁻¹ • ((x + r • y) - x))) =
        ballPoissonIntegral g := by ext y; simp [smul_smul, hr.ne']
    rwa [hcomp]
  intro z hz
  have heq : (fun w ↦ ∫ v, f v ∂ballHarmonicMeasure d x r w) =ᶠ[𝓝 z]
      fun w ↦ ballPoissonIntegral g (r⁻¹ • (w - x)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact integral_ballHarmonicMeasure hr hw hf
  exact (harmonicAt_congr_nhds heq).mpr (hscaled z hz)

/-- Continuity in `z ∈ Metric.ball x r` of `∫ w, f w ∂ballHarmonicMeasure d x r z` for continuous
boundary data `f`. -/
theorem continuousOn_integral_ballHarmonicMeasure {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (Metric.sphere x r)) :
    ContinuousOn (fun z ↦ ∫ w, f w ∂ballHarmonicMeasure d x r z) (Metric.ball x r) :=
  (harmonicOnNhd_integral_ballHarmonicMeasure hr hf).contDiffOn.continuousOn

/-- Uniform continuity on compact subsets `K ⊆ Metric.ball x r` of
`z ↦ ∫ w, f w ∂ballHarmonicMeasure d x r z` for continuous boundary data `f`. -/
theorem uniformContinuousOn_integral_ballHarmonicMeasure {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Metric.sphere x r))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : K ⊆ Metric.ball x r) :
    UniformContinuousOn (fun z ↦ ∫ w, f w ∂ballHarmonicMeasure d x r z) K :=
  hKc.uniformContinuousOn_of_continuous ((continuousOn_integral_ballHarmonicMeasure hr hf).mono hK)

/-- **Boundary attainment for `ballHarmonicMeasure`**: for `r > 0`, `f` continuous on
`Metric.sphere x r`, and `ζ ∈ Metric.sphere x r`, `∫ w, f w ∂ballHarmonicMeasure d x r z → f ζ`
as `z → ζ` within `Metric.ball x r`. -/
theorem tendsto_integral_ballHarmonicMeasure_sphere {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Metric.sphere x r))
    {ζ : EuclideanSpace ℝ (Fin d)} (hζ : ζ ∈ Metric.sphere x r) :
    Tendsto (fun z ↦ ∫ w, f w ∂ballHarmonicMeasure d x r z)
      (𝓝[Metric.ball x r] ζ) (𝓝 (f ζ)) := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun y ↦ f (x + r • (y : EuclideanSpace ℝ (Fin d)))
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_sphereAffineMap d x r)
      fun y ↦ sphereAffineMap_mem_sphere x hr.le y
  let ζ₀ : EuclideanSpace ℝ (Fin d) := r⁻¹ • (ζ - x)
  have hζ₀ : ζ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      ← dist_eq_norm, mem_sphere.mp hζ, inv_mul_cancel₀ hr.ne']
  have haff_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • (z - x)) := by fun_prop
  have hmap_tend : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • (z - x))
      (𝓝[Metric.ball x r] ζ) (𝓝[Metric.ball 0 1] ζ₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((haff_cont.tendsto ζ).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          exact mem_ball_zero_iff.mpr (norm_inv_smul_sub_lt_one hr hz))
  have hgζ₀ : g ⟨ζ₀, hζ₀⟩ = f ζ := by
    dsimp only [g, ζ₀]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have htend := (tendsto_ballPoissonIntegral hg_cont ⟨ζ₀, hζ₀⟩).comp hmap_tend
  rw [hgζ₀] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (integral_ballHarmonicMeasure hr hz hf).symm

/-- Bundled `ProbabilityMeasure` family `z ↦ ballHarmonicMeasure d x r z` on `Metric.ball x r`
for `[NeZero d]` and `r > 0`. -/
def ballHarmonicProbabilityMeasure {d : ℕ} [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (z : Metric.ball x r) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨ballHarmonicMeasure d x r z.val, ballHarmonicMeasure_isProbabilityMeasure hr z.property⟩

/-- Weak continuity of `z ↦ ballHarmonicProbabilityMeasure hr z` on `Metric.ball x r`. -/
theorem continuous_ballHarmonicProbabilityMeasure {d : ℕ} [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    Continuous (ballHarmonicProbabilityMeasure (x := x) hr) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hc := continuousOn_integral_ballHarmonicMeasure (x := x) hr f.continuous.continuousOn
  exact hc.comp_continuous continuous_subtypeVal fun z ↦ z.property

end BallHarmonicMeasure

end ProbabilityTheory

namespace TauCeti.Probability

/-- **Brownian exit law from a ball equals `ballHarmonicMeasure`**: for `d ≥ 1` (`[NeZero d]`),
`IsBrownianVector W P`, `r > 0`, and `z ∈ Metric.ball x r`, the law under `P` of the exit position
`euclideanDisplacedProcess z W ((firstExitTime ... (Metric.ball x r) ω).untopD 0) ω` equals
`ballHarmonicMeasure d x r z`. -/
theorem IsBrownianVector.map_stopped_firstExitTime_ball_eq_ballHarmonicMeasure
    {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W P)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball x r) :
    P.map (fun ω ↦ euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω).untopD 0) ω) =
      ballHarmonicMeasure d x r z := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := euclideanDisplacedProcess z W'
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X (Metric.ball x r)
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW'_cont i ω
  have hX_zero : ∀ ω, X 0 ω = z :=
    fun ω ↦ euclideanDisplacedProcess_zero_of_eq_zero z fun i ↦ hW'_zero i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess z fun i ↦ hW'_filt.2.2.1 i
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont isOpen_ball
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := hW'_ind.ae_firstExitTime_lt_top_of_isBounded z isBounded_ball
  let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X ((τ ω).untopD 0) ω
  have hZ_meas : Measurable Z :=
    (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
  have hae_Z : (fun ω ↦ euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω).untopD 0) ω) =ᵐ[P]
      Z := by
    filter_upwards [hWW'] with ω hω
    have hpath : ∀ t, euclideanDisplacedProcess z W t ω = X t ω :=
      fun t ↦ by ext i; simp [X, hω i t]
    have htime : firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    simp only [Z, htime, hpath]
  rw [Measure.map_congr hae_Z]
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ_meas .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ballHarmonicMeasure d x r z) :=
    ballHarmonicMeasure_isProbabilityMeasure hr hz
  let μ₁ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) := ⟨P.map Z, inferInstance⟩
  let μ₂ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) := ⟨ballHarmonicMeasure d x r z, inferInstance⟩
  suffices hμ : μ₁ = μ₂ from congrArg FiniteMeasure.toMeasure hμ
  refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
  change ∫ w, f w ∂P.map Z = ∫ w, f w ∂ballHarmonicMeasure d x r z
  rw [integral_map hZ_meas.aemeasurable f.continuous.aestronglyMeasurable,
    integral_ballHarmonicMeasure hr hz f.continuous.continuousOn]
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun y ↦ f (x + r • (y : EuclideanSpace ℝ (Fin d)))
  have hg_cont : Continuous g := f.continuous.comp (continuous_sphereAffineMap d x r)
  obtain ⟨u₀, hu₀_harm, hu₀_cont, hu₀_sp, hu₀_eqP⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hg_cont
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ u₀ (r⁻¹ • (w - x))
  have hu_harm : HarmonicOnNhd u (Metric.ball x r) := by
    rw [← harmonicOnNhd_comp_const_add_smul_ball_iff x hr]
    have hcomp : (fun y ↦ u (x + r • y)) = u₀ := by ext y; simp [u, smul_smul, hr.ne']
    rwa [hcomp]
  have hu_aff : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • (w - x)) := by fun_prop
  have hu_cont : ContinuousOn u (Metric.closedBall x r) :=
    hu₀_cont.comp hu_aff.continuousOn fun w hw ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
        ← dist_eq_norm]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using mem_closedBall.mp hw)
  have hu_sp : ∀ w ∈ Metric.sphere x r, u w = f w := fun w hw_sp ↦ by
    have hmem : r⁻¹ • (w - x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
        ← dist_eq_norm, mem_sphere.mp hw_sp, inv_mul_cancel₀ hr.ne']
    simpa [u, g, smul_smul, hr.ne', add_sub_cancel] using hu₀_sp ⟨_, hmem⟩
  have hu_z : u z = ballPoissonIntegral g (r⁻¹ • (z - x)) :=
    hu₀_eqP (mem_ball_zero_iff.mpr (norm_inv_smul_sub_lt_one hr hz))
  rw [← hu_z]
  let rk : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * r
  have hrk_lt (k : ℕ) : rk k < r := by
    dsimp only [rk]; have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    nlinarith
  have hrk_tend : Tendsto rk atTop (𝓝 r) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * r) atTop (𝓝 ((1 - 0) * r)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const r
    simpa [rk] using h1
  obtain ⟨K₀, hK₀⟩ :=
    ((tendsto_order.mp hrk_tend).1 (dist z x) (mem_ball.mp hz)).exists_forall_of_atTop
  let τk : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ firstExitTime X (Metric.ball x (rk k))
  have hτk_int (k : ℕ) (hk : K₀ ≤ k) : ∫ ω, u (X ((τk k ω).untopD 0) ω) ∂P = u z :=
    hW'_ind.integral_stopped_eq_of_harmonicOnNhd_closure isOpen_ball isBounded_ball
      (mem_ball.mpr (hK₀ k hk))
      (hu_harm.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball (hrk_lt k))))
  obtain ⟨Cu, hCu⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hu_cont
  have hCu_nn : 0 ≤ Cu := (norm_nonneg _).trans (hCu x (mem_closedBall_self hr.le))
  have hZk_mem (k : ℕ) (hk : K₀ ≤ k) {ω : Ω} (hfin : τ ω < ⊤) :
      X ((τk k ω).untopD 0) ω ∈ Metric.closedBall x r := by
    have hfin_k : τk k ω < ⊤ :=
      lt_of_le_of_lt (firstExitTime_mono (ball_subset_ball (hrk_lt k).le) ω) hfin
    exact (frontier_subset_closure.trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (hrk_lt k).le)))
      (mem_frontier_of_firstExitTime_lt_top isOpen_ball (hX_cont ω)
        (by rw [hX_zero ω]; exact mem_ball.mpr (hK₀ k hk)) hfin_k)
  have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ u (X ((τk (K₀ + n) ω).untopD 0) ω)) atTop
      (𝓝 (f (Z ω))) := by
    filter_upwards [hτ_fin] with ω hfin
    have hZ_sp : Z ω ∈ Metric.sphere x r := by
      have hfr := mem_frontier_of_firstExitTime_lt_top isOpen_ball (hX_cont ω)
        (by rw [hX_zero ω]; exact hz) hfin
      rwa [frontier_ball x hr.ne'] at hfr
    rw [← hu_sp (Z ω) hZ_sp]
    have ht_time : Tendsto (fun n : ℕ ↦ (τk (K₀ + n) ω).untopD 0) atTop (𝓝 ((τ ω).untopD 0)) := by
      rw [tendsto_order]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ Eventually.of_forall fun n ↦ ?_⟩
      · have hs_lt_τ : (s : WithTop ℝ≥0) < τ ω := by
          cases hτw : τ ω with
          | top => exact WithTop.coe_lt_top s
          | coe t₀ =>
            rw [hτw, WithTop.untopD_coe] at hs
            exact WithTop.coe_lt_coe.mpr hs
        obtain ⟨tm, htm_mem, htm_max⟩ := isCompact_Icc.exists_isMaxOn
          ⟨(0 : ℝ≥0), left_mem_Icc.mpr bot_le⟩ ((hX_cont ω).dist continuous_const).continuousOn
        have htm_lt_r : dist (X tm ω) x < r :=
          mem_ball.mp (mem_of_lt_firstExitTime
            (lt_of_le_of_lt (WithTop.coe_le_coe.mpr htm_mem.2) hs_lt_τ))
        filter_upwards [(tendsto_order.mp (hrk_tend.comp (tendsto_add_atTop_nat K₀))).1 _ htm_lt_r]
          with n hn
        have hn' : dist (X tm ω) x < rk (K₀ + n) := by
          simpa [Function.comp_apply, add_comm] using hn
        by_contra hle_s; push Not at hle_s
        have hfin_n : τk (K₀ + n) ω < ⊤ :=
          lt_of_le_of_lt (firstExitTime_mono (ball_subset_ball (hrk_lt _).le) ω) hfin
        exact notMem_of_firstExitTime_lt_top isOpen_ball (hX_cont ω) hfin_n
          (mem_ball.mpr ((htm_max ⟨bot_le, hle_s⟩).trans_lt hn'))
      · have hle : τk (K₀ + n) ω ≤ τ ω := firstExitTime_mono (ball_subset_ball (hrk_lt _).le) ω
        cases hτw : τ ω with
        | top => exact absurd hτw hfin.ne
        | coe t₀ =>
          cases hτkw : τk (K₀ + n) ω with
          | top => rw [hτkw, hτw] at hle; exact absurd hle (WithTop.not_top_le_coe t₀)
          | coe tk =>
            rw [hτkw, hτw] at hle
            rw [hτw, WithTop.untopD_coe] at hs
            exact (WithTop.coe_le_coe.mp hle).trans_lt hs
    exact (hu_cont (Z ω) (sphere_subset_closedBall hZ_sp)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hX_cont ω).continuousAt.tendsto.comp ht_time)
        (Eventually.of_forall fun n ↦ hZk_mem (K₀ + n) (Nat.le_add_right K₀ n) hfin))
  let F_seq : ℕ → Ω → ℝ := fun n ω ↦ (Metric.closedBall x r).indicator u
    (X ((τk (K₀ + n) ω).untopD 0) ω)
  have hu_ind_meas : Measurable ((Metric.closedBall x r).indicator u) := by
    let u_res : Metric.closedBall x r → ℝ := (Metric.closedBall x r).domRestrict u
    have hu_res_cont : Continuous u_res := continuousOn_iff_continuous_domRestrict.mp hu_cont
    classical
    have hm_sub : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (⟨if w ∈ Metric.closedBall x r then w else x,
          by by_cases h : w ∈ Metric.closedBall x r <;> simp [h, mem_closedBall_self hr.le]⟩ :
          Metric.closedBall x r)) :=
      Measurable.subtype_mk (measurable_id.ite isClosed_closedBall.measurableSet measurable_const)
    have heq : (Metric.closedBall x r).indicator u =
        fun w ↦ if w ∈ Metric.closedBall x r then u_res
          ⟨if w ∈ Metric.closedBall x r then w else x,
            by by_cases h : w ∈ Metric.closedBall x r <;> simp [h, mem_closedBall_self hr.le]⟩
          else 0 := by
      ext w
      by_cases h : w ∈ Metric.closedBall x r <;> simp [u_res, h, Set.indicator_of_mem,
        Set.indicator_of_notMem]
    rw [heq]
    exact (hu_res_cont.measurable.comp hm_sub).ite
      isClosed_closedBall.measurableSet measurable_const
  have hF_meas (n : ℕ) : Measurable (F_seq n) := by
    have hst := hX_adp.isStoppingTime_firstExitTime hX_cont
      (isOpen_ball (x := x) (ε := rk (K₀ + n)))
    have hmX : Measurable (fun ω ↦ X ((τk (K₀ + n) ω).untopD 0) ω) :=
      (measurable_stopped_untopD hX_adp hX_cont hst).mono hst.measurableSpace_le le_rfl
    exact hu_ind_meas.comp hmX
  have hF_bound (n : ℕ) (ω : Ω) : ‖F_seq n ω‖ ≤ Cu := by
    by_cases h : X ((τk (K₀ + n) ω).untopD 0) ω ∈ Metric.closedBall x r
    · simp only [F_seq, Set.indicator_of_mem h]; exact hCu _ h
    · simp [F_seq, Set.indicator_of_notMem h, hCu_nn]
  have hF_ae_eq (n : ℕ) : F_seq n =ᵐ[P] fun ω ↦ u (X ((τk (K₀ + n) ω).untopD 0) ω) := by
    filter_upwards [hτ_fin] with ω hfin
    simp [F_seq, Set.indicator_of_mem (hZk_mem (K₀ + n) (Nat.le_add_right K₀ n) hfin)]
  have hF_tend_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F_seq n ω) atTop (𝓝 (f (Z ω))) := by
    filter_upwards [htend_ae, hτ_fin] with ω ht hfin
    exact ht.congr fun n ↦ by
      simp [F_seq, Set.indicator_of_mem (hZk_mem (K₀ + n) (Nat.le_add_right K₀ n) hfin)]
  have htend_int : Tendsto (fun n ↦ ∫ ω, F_seq n ω ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Cu)
      (fun n ↦ (hF_meas n).aestronglyMeasurable) (integrable_const Cu)
      (fun n ↦ Eventually.of_forall (hF_bound n)) hF_tend_ae
  have hconst_int (n : ℕ) : ∫ ω, F_seq n ω ∂P = u z := by
    rw [integral_congr_ae (hF_ae_eq n)]; exact hτk_int (K₀ + n) (Nat.le_add_right K₀ n)
  exact tendsto_nhds_unique (htend_int.congr hconst_int) tendsto_const_nhds

/-- **Brownian harmonic expectation on balls**: for `d ≥ 1` (`[NeZero d]`), `IsBrownianVector W P`,
`r > 0`, `z ∈ Metric.ball x r`, and `h` continuous on `Metric.closedBall x r` and harmonic on
`Metric.ball x r`,
`∫ ω, h (euclideanDisplacedProcess z W ((firstExitTime ... (Metric.ball x r) ω).untopD 0) ω) ∂P =
h z`. -/
theorem IsBrownianVector.integral_stopped_ball_eq_of_harmonicOnNhd
    {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W P)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.ball x r)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn h (Metric.closedBall x r)) (hh : HarmonicOnNhd h (Metric.ball x r)) :
    ∫ ω, h (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω).untopD 0) ω) ∂P =
      h z := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, _, hW'_filt, hW'_cont, _, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := euclideanDisplacedProcess z W'
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X (Metric.ball x r)
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW'_cont i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess z fun i ↦ hW'_filt.2.2.1 i
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont isOpen_ball
  let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X ((τ ω).untopD 0) ω
  have hZ_meas : Measurable Z :=
    (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
  have hae_Z : (fun ω ↦ h (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω).untopD 0) ω)) =ᵐ[P]
      fun ω ↦ h (Z ω) := by
    filter_upwards [hWW'] with ω hω
    have hpath : ∀ t, euclideanDisplacedProcess z W t ω = X t ω :=
      fun t ↦ by ext i; simp [X, hω i t]
    have htime : firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    simp only [Z, htime, hpath]
  have hmap_Z : P.map Z = ballHarmonicMeasure d x r z := by
    have hae_map : (fun ω ↦ euclideanDisplacedProcess z W
        ((firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω).untopD 0) ω) =ᵐ[P]
        Z := by
      filter_upwards [hWW'] with ω hω
      have hpath : ∀ t, euclideanDisplacedProcess z W t ω = X t ω :=
        fun t ↦ by ext i; simp [X, hω i t]
      have htime : firstExitTime (euclideanDisplacedProcess z W) (Metric.ball x r) ω = τ ω := by
        simp only [τ, firstExitTime_apply]; simp_rw [hpath]
      simp only [Z, htime, hpath]
    rw [← Measure.map_congr hae_map]
    exact hW.map_stopped_firstExitTime_ball_eq_ballHarmonicMeasure hr hz
  have hh_ind : (fun w ↦ (Metric.sphere x r).indicator h w) =ᵐ[P.map Z] h := by
    have hcompl : ∀ᵐ w ∂(P.map Z), w ∈ Metric.sphere x r :=
      ae_iff.mpr (by rw [hmap_Z]; exact ballHarmonicMeasure_compl_sphere d x hr.le z)
    filter_upwards [hcompl] with w hw; simp [Set.indicator_of_mem hw]
  have hh_aesm : AEStronglyMeasurable h (P.map Z) :=
    AEStronglyMeasurable.congr
      ((aestronglyMeasurable_indicator_iff isClosed_sphere.measurableSet).mpr
        ((hc.mono sphere_subset_closedBall).aestronglyMeasurable isClosed_sphere.measurableSet))
      hh_ind
  rw [integral_congr_ae hae_Z, ← integral_map hZ_meas.aemeasurable hh_aesm, hmap_Z]
  exact integral_ballHarmonicMeasure_eq_of_harmonicOnNhd hr hz hc hh

end TauCeti.Probability

end
