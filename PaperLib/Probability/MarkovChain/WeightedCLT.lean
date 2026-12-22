module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.WeightedPoisson
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Ergodic.MarkovErgodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Weighted Markov Chain Central Limit Theorem and Drift-Minorization Corollaries

CLT for Markov chains under `weightedTVDist (1 + W)` geometric ergodicity and `W ∈ L²(π)`,
extending bounded-observable Markov CLTs to `|f x| ≤ M * (1 + W x)` from any initial law `μ₀`.

## References

* Emmanouil-Vasileios Vlatakis-Gkaragkounis, Angeliki Giannou, Yudong Chen, Qiaomin Xie,
  *Stochastic Methods in Variational Inequalities: Ergodicity, Bias and Refinements*,
  arXiv:2306.16502 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_of_integrable_sq {π : Measure E} [IsFiniteMeasure π] {W : E → ℝ}
    (hW : Measurable W) (hW2 : Integrable (fun x ↦ W x ^ 2) π) : Integrable W π :=
  ((memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mpr hW2).integrable one_le_two

private lemma integrable_of_abs_le_mul_one_add {μ : Measure E} [IsFiniteMeasure μ]
    {W : E → ℝ} (hWμ : Integrable W μ) {φ : E → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ C * (1 + W x)) : Integrable φ μ :=
  (((integrable_const (1 : ℝ)).add hWμ).const_mul C).mono' hφ.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd x)

private lemma integrable_eval_of_invariant {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    (hπ : κ.Invariant π) {φ : E → ℝ} (hφ : Measurable φ) (hφ_int : Integrable φ π) (k : ℕ) :
    Integrable (fun ω : ℕ → E ↦ φ (ω k)) (markovChainLaw π κ) :=
  (integrable_map_measure hφ.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mp
    (by rwa [Measure.markovChainLaw_map_eval, hπ.pow_comp k])

private lemma integral_eval_of_invariant {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    (hπ : κ.Invariant π) {φ : E → ℝ} (hφ : Measurable φ) (k : ℕ) :
    ∫ ω : ℕ → E, φ (ω k) ∂(markovChainLaw π κ) = ∫ x, φ x ∂π := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable hφ.aestronglyMeasurable,
    Measure.markovChainLaw_map_eval, hπ.pow_comp k]

private lemma tendsto_sqrt_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹).sqrt) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_tvDist_pow_comp_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW1 : Integrable W π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π) atTop (𝓝 0) := by
  let b : ℕ → E → ℝ := fun n x ↦ min 1 (C₀ * (1 + W x) * ρ ^ n)
  have hb_meas (n : ℕ) : AEStronglyMeasurable (b n) μ₀ :=
    (measurable_const.min (((hW.const_add 1).const_mul C₀).mul_const (ρ ^ n))).aestronglyMeasurable
  have hb_nn (n) (x) : 0 ≤ b n x := le_min zero_le_one (by have := hW0 x; positivity)
  have hb_le1 (n) : ∀ᵐ x ∂μ₀, ‖b n x‖ ≤ 1 := .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (hb_nn n x)]; exact min_le_left _ _
  have hb_lim : ∀ᵐ x ∂μ₀, Tendsto (fun n ↦ b n x) atTop (𝓝 0) := .of_forall fun x ↦ by
    simpa only [min_eq_right zero_le_one, mul_zero] using (tendsto_const_nhds (x := (1 : ℝ))).min
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C₀ * (1 + W x)))
  have hb_int := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hb_meas
    (integrable_const 1) hb_le1 hb_lim
  rw [integral_zero] at hb_int
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hb_int.const_mul 2)
  have hetv : etvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤ 2 * ENNReal.ofReal (∫ x, b n x ∂μ₀) := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
    rw [Measure.bind_apply hA (κ ^ n).aemeasurable]
    calc ∫⁻ x, (κ ^ n) x A ∂μ₀
        ≤ ∫⁻ x, (π A + ENNReal.ofReal (b n x)) ∂μ₀ := lintegral_mono fun x ↦ by
          have htv := (tvDist_le_weightedTVDist (fun y ↦ by linarith [hW0 y])
            (show Integrable (fun y ↦ 1 + W y) ((κ ^ n) x) from
              (integrable_const 1).add (hWk n x))
            (show Integrable (fun y ↦ 1 + W y) π from (integrable_const 1).add hW1)).trans
            (hgeom x n)
          have hreal : ((κ ^ n) x).real A ≤ π.real A + b n x := by
            suffices h : ((κ ^ n) x).real A - π.real A ≤ b n x by linarith
            refine le_min ?_ ?_
            · linarith [(measureReal_mono (subset_univ A)).trans_eq
                (probReal_univ (μ := (κ ^ n) x)), measureReal_nonneg (μ := π) (s := A)]
            · linarith [(abs_sub_le_iff.mp (abs_measureReal_sub_le_tvDist
                (μ := (κ ^ n) x) (ν := π) hA)).1]
          have hof := ENNReal.ofReal_le_ofReal hreal
          rwa [ENNReal.ofReal_add measureReal_nonneg (hb_nn n x),
            ofReal_measureReal, ofReal_measureReal] at hof
      _ = π A + ENNReal.ofReal (∫ x, b n x ∂μ₀) := by
          rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ,
            mul_one, ofReal_integral_eq_lintegral_ofReal
              ((integrable_const 1).mono' (hb_meas n) (hb_le1 n)) (.of_forall (hb_nn n))]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (integral_nonneg (hb_nn n)), ← tvDist] at htr

private lemma tendsto_integral_abs_cesaro_l1_stationary {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {W : E → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW1 : Integrable W π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {v : E → ℝ} (hv : Measurable v) (hv_int : Integrable v π) : Tendsto (fun n : ℕ ↦
      ∫ ω, |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, v (ω j)) - ∫ x, v x ∂π| ∂(markovChainLaw π κ))
      atTop (𝓝 0) := by
  have huniq {ν : Measure E} [IsProbabilityMeasure ν] (hν : κ.Invariant ν) : ν = π :=
    tvDist_eq_zero_iff.mp <| le_antisymm (ge_of_tendsto
      (tendsto_tvDist_pow_comp_of_weightedTVDist (μ₀ := ν) hW hW0 hW1 hWk hρ0 hρ1 hC0 hgeom)
      (.of_forall fun n ↦ by rw [hν.pow_comp n])) tvDist_nonneg
  have herg : Ergodic (shift E) (markovChainLaw π κ) :=
    (hπ.ergodic_shift_markovChainLaw_iff_extremal).mpr fun ν₁ ν₂ _ _ hν₁ hν₂ _ _ _ _ ↦
      ⟨huniq hν₁, huniq hν₂⟩
  refine (herg.tendsto_integral_abs_birkhoffAverage_sub_average
    (integrable_eval_of_invariant hπ hv hv_int 0)).congr fun n ↦ ?_
  congr 1; ext ω; rw [average_eq_integral, integral_eval_of_invariant hπ hv 0]
  congr 2; simp [birkhoffAverage, birkhoffSum, shift_iterate_apply]

private lemma tendstoInMeasure_rowPredictableQuadVar_poissonStep {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW2 : Integrable (fun x ↦ W x ^ 2) π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (markovChainLaw π κ).real {ω | ε ≤
      |rowPredictableQuadVar (fun n j (ω : ℕ → E) ↦ ((n : ℝ)⁻¹).sqrt *
        (κ.weightedPoissonSolution π f (ω (j + 1)) -
          κ.markovIntegralOp (κ.weightedPoissonSolution π f) (ω j)))
        (fun _ ↦ Filtration.piLE) id (fun _ ↦ markovChainLaw π κ) n ω -
        ((⟨κ.weightedAsymptoticVariance π f,
          κ.weightedAsymptoticVariance_nonneg π f⟩ : ℝ≥0) : ℝ)|})
      atTop (𝓝 0) := by
  have hW1 := integrable_of_integrable_sq hW hW2
  set g := κ.weightedPoissonSolution π f; set h := κ.markovIntegralOp g
  set D₀ : (ℕ → E) → ℝ := fun ω ↦ g (ω 1) - h (ω 0)
  have hg_meas := measurable_poissonSolution_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom hf hM hf_bdd
  have hD₀_meas : Measurable D₀ := (hg_meas.comp (measurable_pi_apply 1)).sub
    ((κ.measurable_markovIntegralOp hg_meas).comp (measurable_pi_apply 0))
  have hD₀_sq : Integrable (fun ω ↦ D₀ ω ^ 2) (markovChainLaw π κ) :=
    (by simpa only [D₀, g, h, Nat.cast_one, inv_one, Real.sqrt_one, one_mul, zero_add] using
      (isMartingaleDiffArray_poissonStep_of_weightedTVDist hπ hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf
        hM hf_bdd (fun n ↦ ((n : ℝ)⁻¹).sqrt)).memLp 1 zero_lt_one :
      MemLp D₀ 2 (markovChainLaw π κ)).integrable_sq
  set v_fn : E → ℝ := fun x ↦ ∫ w, D₀ w ^ 2 ∂(markovChainLaw (Measure.dirac x) κ)
  have hv_meas : Measurable v_fn := by
    simpa only [v_fn, Kernel.markovChainKernel_apply] using
      ((hD₀_meas.pow_const 2).stronglyMeasurable.integral_kernel
        (κ := κ.markovChainKernel)).measurable
  have hbind : Integrable (fun w : ℕ → E ↦ D₀ w ^ 2) (κ.markovChainKernel ∘ₘ π) := by
    rwa [← Measure.markovChainLaw_eq_comp]
  have hv_int : Integrable v_fn π := by
    simpa only [v_fn, Kernel.markovChainKernel_apply] using
      Measure.integrable_integral_bind κ.markovChainKernel.aemeasurable hbind
  have hv_mean : ∫ x, v_fn x ∂π = κ.weightedAsymptoticVariance π f := by
    rw [asymptoticVariance_eq_integral_sq_of_weightedTVDist hπ hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf
      hM hf_bdd]
    simpa only [v_fn, Kernel.markovChainKernel_apply, Measure.markovChainLaw_eq_comp] using
      (Measure.integral_bind κ.markovChainKernel.aemeasurable hbind).symm
  have hlln := (tendsto_integral_abs_cesaro_l1_stationary hπ hW hW0 hW1 hWk hρ0 hρ1 hC0 hgeom
    hv_meas hv_int).congr fun n ↦ by rw [hv_mean]
  set F_lln : ℕ → (ℕ → E) → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, v_fn (ω j)
  have hF_int (n : ℕ) : Integrable (fun ω ↦ |F_lln n ω - κ.weightedAsymptoticVariance π f|)
      (markovChainLaw π κ) := (((integrable_finsetSum _ fun j _ ↦
    integrable_eval_of_invariant hπ hv_meas hv_int j).const_mul _).sub (integrable_const _)).abs
  have hV_eq (n : ℕ) : rowPredictableQuadVar (fun n j (ω : ℕ → E) ↦
      ((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - h (ω j))) (fun _ ↦ Filtration.piLE) id
      (fun _ ↦ markovChainLaw π κ) n =ᵐ[markovChainLaw π κ] F_lln n := by
    have hterm : ∀ j ∈ Finset.range n, (markovChainLaw π κ)[fun ω' ↦ (((n : ℝ)⁻¹).sqrt *
        (g (ω' (j + 1)) - h (ω' j))) ^ 2 | Filtration.piLE j] =ᵐ[markovChainLaw π κ]
          fun ω ↦ (n : ℝ)⁻¹ * v_fn (ω j) := fun j _ ↦ by
      rw [show (fun ω' : ℕ → E ↦ (((n : ℝ)⁻¹).sqrt * (g (ω' (j + 1)) - h (ω' j))) ^ 2) =
          (n : ℝ)⁻¹ • fun ω' ↦ D₀ ((shift E)^[j] ω') ^ 2 by ext ω'; simp only [D₀, g, h,
        Pi.smul_apply, smul_eq_mul, shift_iterate_apply, Nat.add_comm j 1, zero_add]; rw [mul_pow,
        Real.sq_sqrt (by positivity)]]
      filter_upwards [condExp_smul ((n : ℝ)⁻¹)
          (fun ω' : ℕ → E ↦ D₀ ((shift E)^[j] ω') ^ 2) (Filtration.piLE j),
        Measure.condExp_shift_iterate_markovChainLaw π κ j (by rwa [hπ.pow_comp j])]
        with ω hsmul' hω; rw [hsmul', Pi.smul_apply, smul_eq_mul, hω]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω
    rw [rowPredictableQuadVar_def, id_eq, Finset.sum_congr rfl hω, ← Finset.mul_sum]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hlln.const_mul ε⁻¹)
  rw [measureReal_congr (t := {ω | ε ≤ |F_lln n ω - κ.weightedAsymptoticVariance π f|})
    ((hV_eq n).mono fun ω hω ↦ by dsimp; rw [hω])]
  exact (le_inv_mul_iff₀ hε).mpr (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) (hF_int n) ε)

private lemma tendstoInDistribution_cesaro_stationary {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW2 : Integrable (fun x ↦ W x ^ 2) π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z
      (gaussianReal 0 ⟨κ.weightedAsymptoticVariance π f,
        κ.weightedAsymptoticVariance_nonneg π f⟩) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ markovChainLaw π κ) P' := by
  have hW1 := integrable_of_integrable_sq hW hW2
  have hg_meas := measurable_poissonSolution_of_weightedTVDist hW1 hWk hρ0 hρ1 hgeom hf hM hf_bdd
  have hg_mem := memLp_poissonSolution_of_weightedTVDist hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf hM
    hf_bdd
  have hclt_mart := (isMartingaleDiffArray_poissonStep_of_weightedTVDist hπ hW hW0 hW2 hWk hρ0 hρ1
    hC0 hgeom hf hM hf_bdd (fun n ↦ ((n : ℝ)⁻¹).sqrt)).tendstoInDistribution_sum_of_uncondLindeberg
    (tendstoInMeasure_rowPredictableQuadVar_poissonStep hπ hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf hM
      hf_bdd)
    (isUncondLindebergArray_sub_integralOp hπ hg_meas hg_mem) hZ
  set rem : ℕ → (ℕ → E) → ℝ := fun n ω ↦
    ((n : ℝ)⁻¹).sqrt * (κ.weightedPoissonSolution π f (ω 0) -
      κ.weightedPoissonSolution π f (ω n))
  have hrem_meas (n : ℕ) : AEMeasurable (rem n) (markovChainLaw π κ) :=
    (measurable_const.mul ((hg_meas.comp (measurable_pi_apply 0)).sub
      (hg_meas.comp (measurable_pi_apply n)))).aemeasurable
  have hrem_zero (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (markovChainLaw π κ).real {ω | ε ≤ ‖rem n ω‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero, zero_mul] using
        (tendsto_sqrt_inv.mul_const (2 * ∫ x, |κ.weightedPoissonSolution π f x| ∂π)).const_mul ε⁻¹)
    have hg_int := hg_mem.integrable one_le_two
    have hg0 := integrable_eval_of_invariant hπ hg_meas hg_int 0
    have hgn := integrable_eval_of_invariant hπ hg_meas hg_int n
    refine (le_inv_mul_iff₀ hε).mpr ((mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) ((hg0.sub hgn).const_mul _).norm ε).trans ?_)
    have hg_abs : Measurable (fun x ↦ |κ.weightedPoissonSolution π f x|) :=
      continuous_abs.measurable.comp hg_meas
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_mono (hg0.sub hgn).abs (hg0.abs.add hgn.abs)
      fun _ ↦ abs_sub _ _).trans_eq ?_) (Real.sqrt_nonneg _)
    dsimp only [Pi.add_apply]; rw [integral_add hg0.abs hgn.abs,
      integral_eval_of_invariant hπ hg_abs 0, integral_eval_of_invariant hπ hg_abs n]; ring
  have htele (n : ℕ) (ω : ℕ → E) : ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π) =
      (∑ j ∈ Finset.range n, (κ.weightedPoissonSolution π f (ω (j + 1)) -
        κ.markovIntegralOp (κ.weightedPoissonSolution π f) (ω j))) +
      (κ.weightedPoissonSolution π f (ω 0) - κ.weightedPoissonSolution π f (ω n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      linarith [poissonSolution_sub_integralOp_of_weightedTVDist hW0 hW1 hWk hρ0 hρ1 hgeom hf hM
        hf_bdd (ω n)]
  refine (hclt_mart.add_of_tendstoInMeasure_zero hrem_meas hrem_zero).congr
    (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  change (∑ j ∈ Finset.range n, ((n : ℝ)⁻¹).sqrt * (κ.weightedPoissonSolution π f (ω (j + 1)) -
    κ.markovIntegralOp (κ.weightedPoissonSolution π f) (ω j))) + rem n ω =
    ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π)
  dsimp only [rem]; rw [← Finset.mul_sum, ← mul_add, htele n ω]

private lemma tendstoInMeasure_inv_sqrt_eval_const {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (κ : Kernel E E) [IsMarkovKernel κ] {φ : E → ℝ} (hφ : Measurable φ) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n : ℕ ↦
      (markovChainLaw μ₀ κ).real {ω | ε ≤ ((n : ℝ)⁻¹).sqrt * |φ (ω k)|}) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun ω : ℕ → E ↦ ((n : ℝ)⁻¹).sqrt * |φ (ω k)|)
      (markovChainLaw μ₀ κ) :=
    (measurable_const.mul ((continuous_abs.measurable.comp hφ).comp
      (measurable_pi_apply k))).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂(markovChainLaw μ₀ κ),
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹).sqrt * |φ (ω k)|) atTop (𝓝 0) :=
    .of_forall fun ω ↦ by simpa only [zero_mul] using tendsto_sqrt_inv.mul_const |φ (ω k)|
  refine ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    ((tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_ae hm hae)) ε hε)).congr
    fun n ↦ ?_
  simp only [Measure.real, Real.norm_eq_abs, sub_zero, Function.comp_apply,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]

private lemma tendstoInMeasure_inv_sqrt_eval_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hW1 : Integrable W π)
    (hWk : ∀ n x, Integrable W ((κ ^ n) x)) {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {φ : E → ℝ} (hφ : Measurable φ) (hφ_int : Integrable φ π) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (markovChainLaw μ₀ κ).real {ω | ε ≤ ((n : ℝ)⁻¹).sqrt * |φ (ω (n + r))|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  set R : ℝ := max 1 (4 * (∫ x, |φ x| ∂π) / η)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hπ_tail : π.real {x | R ≤ |φ x|} < η / 2 := by
    have hdiv : (∫ x, |φ x| ∂π) / R ≤ η / 4 := (div_le_iff₀ hR_pos).mpr
      (by linarith [(div_le_iff₀ hη).mp (le_max_right 1 (4 * (∫ x, |φ x| ∂π) / η))])
    exact ((le_inv_mul_iff₀ hR_pos).mpr (mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) hφ_int.abs R)).trans_lt (by rw [inv_mul_eq_div]; linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_tvDist_pow_comp_of_weightedTVDist (μ₀ := μ₀)
    hW hW0 hW1 hWk hρ0 hρ1 hC0 hgeom).eventually (gt_mem_nhds (half_pos hη)))
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹).sqrt * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_sqrt_inv.mul_const R
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsqrt_lim.eventually (gt_mem_nhds hε))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hmeas : MeasurableSet {x : E | R ≤ |φ x|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hφ)
  have hsub : {ω : ℕ → E | ε ≤ ((n : ℝ)⁻¹).sqrt * |φ (ω (n + r))|} ⊆
      (fun ω ↦ ω (n + r)) ⁻¹' {x : E | R ≤ |φ x|} := fun ω hω ↦ by
    simp only [mem_preimage, mem_ofPred_eq] at hω ⊢; by_contra! hlt
    linarith [mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg ((n : ℝ)⁻¹)),
      hN₂ n (le_trans (le_max_right _ _) hn)]
  have hmap : (markovChainLaw μ₀ κ).real ((fun ω ↦ ω (n + r)) ⁻¹' {x : E | R ≤ |φ x|}) =
      ((κ ^ (n + r) : Kernel E E) ∘ₘ μ₀).real {x : E | R ≤ |φ x|} := by
    rw [Measure.real, ← Measure.map_apply (measurable_pi_apply (n + r)) hmeas,
      Measure.markovChainLaw_map_eval]; rfl
  linarith [measureReal_mono (μ := markovChainLaw μ₀ κ) hsub,
    (abs_sub_le_iff.mp (abs_measureReal_sub_le_tvDist (μ := (κ ^ (n + r) : Kernel E E) ∘ₘ μ₀)
      (ν := π) hmeas)).1,
    hN₁ (n + r) (le_trans (le_trans (le_max_left _ _) hn) (Nat.le_add_right n r))]

/-- **Weighted Markov Chain CLT (0-indexed Birkhoff sums)** under `weightedTVDist (1 + W)`
geometric ergodicity and `W ∈ L²(π)`, holding from any initial probability measure `μ₀`. -/
theorem tendstoInDistribution_cesaro_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] (hπ : κ.Invariant π)
    {W : E → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hW2 : Integrable (fun x ↦ W x ^ 2) π) (hWk : ∀ n x, Integrable W ((κ ^ n) x))
    {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z
      (gaussianReal 0 ⟨κ.weightedAsymptoticVariance π f,
        κ.weightedAsymptoticVariance_nonneg π f⟩) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' := by
  set P_μ₀ := markovChainLaw μ₀ κ; set P_π := markovChainLaw π κ
  set f₀ : E → ℝ := fun x ↦ f x - ∫ y, f y ∂π
  set S : ℕ → (ℕ → E) → ℝ := fun n ω ↦ ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, f₀ (ω k)
  have hW1 := integrable_of_integrable_sq hW hW2
  have hf₀_meas : Measurable f₀ := hf.sub measurable_const
  have hf₀_int : Integrable f₀ π :=
    (integrable_of_abs_le_mul_one_add hW1 hf hf_bdd).sub (integrable_const _)
  have hS_meas (n : ℕ) : Measurable (S n) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hf₀_meas.comp (measurable_pi_apply k))
  have hstat := tendstoInDistribution_cesaro_stationary hπ hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom hf hM
    hf_bdd hZ
  have htv_comp := tendsto_tvDist_pow_comp_of_weightedTVDist (μ₀ := μ₀) hW hW0 hW1 hWk hρ0 hρ1
    hC0 hgeom
  refine ⟨fun n ↦ (hS_meas n).aemeasurable, hZ.aemeasurable,
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨B, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  have hB0 : 0 ≤ B := (abs_nonneg (F 0 - F 0)).trans (by simpa [Real.dist_eq] using hF_bdd 0 0)
  have hF_abs (x : ℝ) : |F x| ≤ |F 0| + B := by
    have := hF_bdd x 0; rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub (F x) (F 0)]
  have hstat_int : Tendsto (fun n ↦ ∫ ω, F (S n ω) ∂P_π) atTop (𝓝 (∫ x, F x ∂(P'.map Z))) :=
    ((tendsto_iff_forall_lipschitz_integral_tendsto.mp hstat.tendsto)
      F ⟨B, hF_bdd⟩ ⟨L, hF_lip⟩).congr' (.of_forall fun n ↦
        integral_map (hS_meas n).aemeasurable hF_cont.measurable.aestronglyMeasurable)
  rw [Metric.tendsto_atTop]; intro ε hε
  set K_F : ℝ := |F 0| + B; have hKF_nn : 0 ≤ K_F := add_nonneg (abs_nonneg _) hB0
  have htv_lim : Tendsto (fun n ↦ K_F * tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π) atTop (𝓝 0) := by
    simpa only [mul_zero] using htv_comp.const_mul K_F
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (htv_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  set T : ℕ → (ℕ → E) → ℝ := fun n ω ↦ S n ((shift E)^[m] ω)
  have hT_meas (n : ℕ) : Measurable (T n) := (hS_meas n).comp (measurable_shift_iterate m)
  have hF_int (X : (ℕ → E) → ℝ) (hX : Measurable X) : Integrable (fun ω ↦ F (X ω)) P_μ₀ :=
    Integrable.of_bound (hF_cont.measurable.comp hX).aestronglyMeasurable K_F
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hF_abs (X ω))
  have hcouple (n : ℕ) : |∫ ω, F (T n ω) ∂P_μ₀ - ∫ ω, F (S n ω) ∂P_π| < ε / 4 := by
    rw [show ∫ ω, F (T n ω) ∂P_μ₀ =
        ∫ ω', F (S n ω') ∂(markovChainLaw ((κ ^ m : Kernel E E) ∘ₘ μ₀) κ) by
      rw [show (fun ω : ℕ → E ↦ F (T n ω)) = fun ω ↦ (F ∘ S n) ((shift E)^[m] ω) from rfl,
        ← integral_map (measurable_shift_iterate m).aemeasurable
          (hF_cont.measurable.comp (hS_meas n)).aestronglyMeasurable,
        Measure.markovChainLaw_map_shift_iterate]; rfl]
    refine ((abs_integral_sub_le_weightedTVDist (integrable_const K_F) (integrable_const K_F)
      (hF_cont.measurable.comp (hS_meas n)) fun ω ↦ hF_abs _).trans ?_).trans_lt (hm m le_rfl)
    rw [show (fun _ : ℕ → E ↦ K_F) = fun _ ↦ K_F * (1 : ℝ) from funext fun _ ↦ (mul_one _).symm,
      weightedTVDist_const_mul hKF_nn (integrable_const _) (integrable_const _),
      weightedTVDist_one]
    refine mul_le_mul_of_nonneg_left ?_ hKF_nn
    dsimp only [P_π]; rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
    exact tvDist_comp_le κ.markovChainKernel (by rw [measure_univ, measure_univ])
  have hdiff_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P_μ₀.real {ω | δ ≤ |S n ω - T n ω|}) atTop (𝓝 0) := fun δ hδ ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact tendsto_const_nhds.congr fun n ↦ by simp [T, S, not_le_of_gt hδ]
    · set δ' : ℝ := δ / (2 * (m : ℝ)); have hδ' : 0 < δ' := by positivity
      have hsum_zero : Tendsto (fun n : ℕ ↦
          (∑ k ∈ Finset.range m, P_μ₀.real {ω | δ' ≤ ((n : ℝ)⁻¹).sqrt * |f₀ (ω k)|}) +
          ∑ r ∈ Finset.range m, P_μ₀.real {ω | δ' ≤ ((n : ℝ)⁻¹).sqrt * |f₀ (ω (n + r))|})
          atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero, add_zero] using
          (tendsto_finsetSum (Finset.range m) fun k _ ↦
            tendstoInMeasure_inv_sqrt_eval_const (μ₀ := μ₀) κ hf₀_meas k hδ').add
          (tendsto_finsetSum (Finset.range m) fun r _ ↦
            tendstoInMeasure_inv_sqrt_eval_of_weightedTVDist hW hW0 hW1 hWk hρ0 hρ1 hC0 hgeom
              hf₀_meas hf₀_int r hδ')
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_zero
      refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)))
      intro ω hω; by_contra hnot
      simp only [mem_union, mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_or, not_exists,
        not_le] at hnot
      have hle1 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm0)
        fun k hk ↦ hnot.1 k (Finset.mem_range.mp hk)
      have hle2 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm0)
        fun r hr ↦ hnot.2 r (Finset.mem_range.mp hr)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle1 hle2
      have hST : S n ω - T n ω = ((n : ℝ)⁻¹).sqrt *
          (∑ k ∈ Finset.range m, f₀ (ω k) - ∑ r ∈ Finset.range m, f₀ (ω (n + r))) := by
        have h1 := Finset.sum_range_add (fun k ↦ f₀ (ω k)) m n; rw [Nat.add_comm m n] at h1
        have h2 := Finset.sum_range_add (fun k ↦ f₀ (ω k)) n m
        have hT : ∑ j ∈ Finset.range n, f₀ (((shift E)^[m] ω) j) = ∑ j ∈ Finset.range n,
            f₀ (ω (m + j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [shift_iterate_apply, Nat.add_comm]
        dsimp only [S, T]; rw [hT, ← mul_sub]; congr 1; linarith
      have htri : |S n ω - T n ω| ≤ (∑ k ∈ Finset.range m, ((n : ℝ)⁻¹).sqrt * |f₀ (ω k)|) +
          ∑ r ∈ Finset.range m, ((n : ℝ)⁻¹).sqrt * |f₀ (ω (n + r))| := by
        rw [hST, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.mul_sum, ← Finset.mul_sum,
          ← mul_add]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))) (Real.sqrt_nonneg _)
      linarith [mem_ofPred_eq.mp hω, show (m : ℝ) * δ' + (m : ℝ) * δ' = δ by
        dsimp only [δ']; field_simp [Nat.cast_ne_zero.mpr hm0]; ring]
  set δ : ℝ := ε / (4 * ((L : ℝ) + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hstat_int) (ε / 4) (by positivity)
  have hdiff_lim :
      Tendsto (fun n ↦ B * P_μ₀.real {ω | δ ≤ |S n ω - T n ω|}) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hdiff_prob δ hδ).const_mul B
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hdiff_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : |∫ ω, F (S n ω) ∂P_π - ∫ x, F x ∂(P'.map Z)| < ε / 4 := by
    simpa only [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn)
  have hn2 := hN₂ n (le_trans (le_max_right _ _) hn)
  have hST_int : |∫ ω, F (S n ω) ∂P_μ₀ - ∫ ω, F (T n ω) ∂P_μ₀| < ε / 2 := by
    set A : Set (ℕ → E) := {ω | δ ≤ |S n ω - T n ω|}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hS_meas n).sub (hT_meas n)))
    have hpt (ω : ℕ → E) :
        |F (S n ω) - F (T n ω)| ≤ (L : ℝ) * δ + A.indicator (fun _ ↦ B) ω := by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; have h0 := hF_bdd (S n ω) (T n ω); rw [Real.dist_eq] at h0
        linarith [mul_nonneg (NNReal.coe_nonneg L) hδ.le]
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hL := hF_lip.dist_le_mul (S n ω) (T n ω); simp only [Real.dist_eq] at hL
        exact hL.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hω) L.val_nonneg)
    have hLδ : (L : ℝ) * δ < ε / 4 := by
      rw [show (L : ℝ) * δ = (L : ℝ) / ((L : ℝ) + 1) * (ε / 4) by dsimp only [δ]; field_simp]
      nlinarith [show (L : ℝ) / ((L : ℝ) + 1) < 1 from
        (div_lt_one (by positivity)).mpr (lt_add_one _)]
    rw [← integral_sub (hF_int (S n) (hS_meas n)) (hF_int (T n) (hT_meas n))]
    refine abs_integral_le_integral_abs.trans_lt ((integral_mono
      ((hF_int (S n) (hS_meas n)).sub (hF_int (T n) (hT_meas n))).abs
      ((integrable_const _).add ((integrable_const B).indicator hA_meas)) hpt).trans_lt ?_)
    simp only [Pi.add_apply]; rw [integral_add (integrable_const _)
      ((integrable_const B).indicator hA_meas), integral_const, probReal_univ, one_smul,
      integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm (P_μ₀.real A) B]
    linarith
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    integral_map (hS_meas n).aemeasurable hF_cont.measurable.aestronglyMeasurable, Real.dist_eq]
  change |∫ ω, F (S n ω) ∂P_μ₀ - ∫ x, F x ∂(P'.map Z)| < ε
  linarith [abs_sub_le (∫ ω, F (S n ω) ∂P_μ₀) (∫ ω, F (T n ω) ∂P_μ₀) (∫ x, F x ∂(P'.map Z)),
    abs_sub_le (∫ ω, F (T n ω) ∂P_μ₀) (∫ ω, F (S n ω) ∂P_π) (∫ x, F x ∂(P'.map Z)), hcouple n]

/-- **Weighted Markov Chain CLT (1-indexed Birkhoff sums `Finset.Icc 1 n`)** under
`weightedTVDist (1 + W)` geometric ergodicity and `W ∈ L²(π)`, from any initial law `μ₀`. -/
theorem tendstoInDistribution_Icc_of_weightedTVDist {κ : Kernel E E} [IsMarkovKernel κ]
    {π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] (hπ : κ.Invariant π)
    {W : E → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hW2 : Integrable (fun x ↦ W x ^ 2) π) (hWk : ∀ n x, Integrable W ((κ ^ n) x))
    {ρ C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C₀)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + W y) ((κ ^ n) x) π ≤ C₀ * (1 + W x) * ρ ^ n)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z
      (gaussianReal 0 ⟨κ.weightedAsymptoticVariance π f,
        κ.weightedAsymptoticVariance_nonneg π f⟩) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' := by
  have hW1 := integrable_of_integrable_sq hW hW2
  have hf_int : Integrable f π := integrable_of_abs_le_mul_one_add hW1 hf hf_bdd
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_cesaro_of_weightedTVDist (μ₀ := μ₀) hπ hW hW0 hW2 hWk hρ0 hρ1 hC0 hgeom
      hf hM hf_bdd hZ)
    (fun n ↦ (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (hf.sub measurable_const).comp (measurable_pi_apply k))).aemeasurable) fun δ hδ ↦ ?_
  have hsum_zero : Tendsto (fun n : ℕ ↦
      (markovChainLaw μ₀ κ).real {ω | δ / 2 ≤ ((n : ℝ)⁻¹).sqrt * |f (ω n)|} +
      (markovChainLaw μ₀ κ).real {ω | δ / 2 ≤ ((n : ℝ)⁻¹).sqrt * |f (ω 0)|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendstoInMeasure_inv_sqrt_eval_of_weightedTVDist (μ₀ := μ₀)
      hW hW0 hW1 hWk hρ0 hρ1 hC0 hgeom hf hf_int 0 (half_pos hδ)).add
      (tendstoInMeasure_inv_sqrt_eval_const (μ₀ := μ₀) κ hf 0 (half_pos hδ))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩) hsum_zero
  have hsum_diff (ω : ℕ → E) : (∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π)) -
      ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π) = f (ω n) - f (ω 0) := by
    have h1 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by ext; simp; omega
    have h2 : Finset.range n = insert 0 (Finset.Ico 1 n) := by ext; simp; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω; by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have hdist : dist (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π))
      (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π)) ≤
      ((n : ℝ)⁻¹).sqrt * |f (ω n)| + ((n : ℝ)⁻¹).sqrt * |f (ω 0)| := by
    rw [Real.dist_eq, ← mul_sub, hsum_diff, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.sqrt_nonneg _)).trans_eq (mul_add _ _ _)
  linarith [mem_ofPred_eq.mp hω]

private lemma integrable_pow_of_drift {κ : Kernel E E} [IsMarkovKernel κ] {W : E → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ γ * W x + K) (n : ℕ) (x : E) :
    Integrable W ((κ ^ n) x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    exact integrable_dirac' hW.stronglyMeasurable (by simp)
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one, Kernel.comp_apply]
    refine (Measure.integrable_bind_iff κ.aemeasurable hW.aestronglyMeasurable).mpr
      ⟨.of_forall fun y ↦ (hdrift y).1, (((ih x).const_mul γ).add (integrable_const K)).mono'
      (continuous_norm.measurable.comp hW).stronglyMeasurable.integral_kernel.aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simpa only [Real.norm_of_nonneg (hW0 _), Pi.add_apply] using (hdrift y).2)⟩

/-- **Weighted Markov Chain CLT from Foster–Lyapunov drift and small-set minorization** on
`{x | W x ≤ R}` (`2 * K / (1 - γ) < R`) and `W ∈ L²(π)`, from any initial law `μ₀`. -/
theorem tendstoInDistribution_Icc_of_drift_minorization {κ : Kernel E E} [IsMarkovKernel κ]
    {π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] (hπ : κ.Invariant π)
    {W : E → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hW2 : Integrable (fun x ↦ W x ^ 2) π) {γ K R α : ℝ} {ν : Measure E}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ γ * W x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | W x ≤ R} α ν)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z
      (gaussianReal 0 ⟨κ.weightedAsymptoticVariance π f,
        κ.weightedAsymptoticVariance_nonneg π f⟩) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' := by
  obtain ⟨C₀, hC0, ρ, ⟨hρ0, hρ1⟩, hgeom⟩ :=
    weightedTVDist_pow_invariant_le_of_drift_minorization hW hW0 hγ0 hγ1 hK0 hR hα0 hdrift hmin hπ
  exact tendstoInDistribution_Icc_of_weightedTVDist (μ₀ := μ₀) hπ hW hW0 hW2
    (integrable_pow_of_drift hW hW0 hdrift) hρ0.le hρ1 hC0.le hgeom hf hM hf_bdd hZ

/-- **Quadratic-Lyapunov Markov Chain CLT**: when `W ^ 2` also satisfies a geometric drift
inequality, `W ∈ L²(π)` follows via `integrable_and_integral_le_of_drift_invariant`. -/
theorem tendstoInDistribution_Icc_of_sq_drift_minorization {κ : Kernel E E} [IsMarkovKernel κ]
    {π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀] (hπ : κ.Invariant π)
    {W : E → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {γ K R α γ₂ K₂ : ℝ} {ν : Measure E}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ γ * W x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | W x ≤ R} α ν)
    (hγ₂1 : γ₂ < 1) (hK₂0 : 0 ≤ K₂)
    (hdrift₂ : ∀ x, Integrable (fun y ↦ W y ^ 2) (κ x) ∧ ∫ y, W y ^ 2 ∂(κ x) ≤ γ₂ * W x ^ 2 + K₂)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M * (1 + W x)) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z
      (gaussianReal 0 ⟨κ.weightedAsymptoticVariance π f,
        κ.weightedAsymptoticVariance_nonneg π f⟩) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' :=
  tendstoInDistribution_Icc_of_drift_minorization hπ hW hW0
    (integrable_and_integral_le_of_drift_invariant (hW.pow_const 2) (fun _ ↦ sq_nonneg _)
      hγ₂1 hK₂0 hdrift₂ hπ).1
    hγ0 hγ1 hK0 hR hα0 hdrift hmin hf hM hf_bdd hZ

end Kernel

section WeightedCLTWitnesses

private lemma hasLaw_id_gaussianReal {v : ℝ} (hv : 0 ≤ v) :
    HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨v, hv⟩) (gaussianReal 0 (Real.toNNReal v)) :=
  ⟨aemeasurable_id, by
    rw [Measure.map_id]; exact congrArg (gaussianReal 0) (NNReal.eq (Real.coe_toNNReal _ hv))⟩

/-- **Positive `Bool` weighted CLT witness**: lazy symmetric chain with `W true = 2`,
`W false = 0`, `f = {true}.indicator 1`, and `0 < κ.weightedAsymptoticVariance π₀ f`. -/
theorem witness_weightedCLT_pos_bool :
    let π₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2) π₀
    let W : Bool → ℝ := fun b ↦ if b then 2 else 0
    let f : Bool → ℝ := ({true} : Set Bool).indicator 1
    ∃ (_ : IsMarkovKernel κ) (_ : IsProbabilityMeasure π₀), κ.Invariant π₀ ∧
      W true ≠ W false ∧ (0 < κ.weightedAsymptoticVariance π₀ f) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Bool) ↦
          ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π₀))
        atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw (Measure.dirac true) κ)
        (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π₀ f))) := by
  intro π₀ κ W f
  have hπ₀_sing (b : Bool) : π₀ {b} = (2 : ℝ≥0∞)⁻¹ := by simp [π₀]
  have hπ₀ : IsProbabilityMeasure π₀ := ⟨by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by
      ext b; cases b <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton _), hπ₀_sing, hπ₀_sing,
      ENNReal.inv_two_add_inv_two]⟩
  have hκ : IsMarkovKernel κ := isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) π₀
  have hinv : κ.Invariant π₀ := invariant_resetMixtureKernel (by norm_num) (by norm_num) π₀
  have hD : IsDoeblinMinorized κ (1 / 2) π₀ :=
    isDoeblinMinorized_resetMixtureKernel (by norm_num) π₀
  have hW : Measurable W := measurable_of_countable _
  have hW0 : ∀ b, 0 ≤ W b := fun b ↦ by cases b <;> norm_num [W]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num
  have hκ_apply (x : Bool) :
      κ x = (2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • π₀ := by
    rw [show κ x = resetMixtureKernel (1 / 2) π₀ x from rfl, resetMixtureKernel_apply,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf]
  have hint_π₀ (φ : Bool → ℝ) : ∫ y, φ y ∂π₀ = 2⁻¹ * φ true + 2⁻¹ * φ false := by
    rw [integral_fintype .of_finite, Fintype.sum_bool]
    simp [Measure.real, hπ₀_sing, smul_eq_mul]
  have hint_κ (x : Bool) (φ : Bool → ℝ) :
      ∫ y, φ y ∂(κ x) = 2⁻¹ * φ x + 2⁻¹ * (2⁻¹ * φ true + 2⁻¹ * φ false) := by
    rw [hκ_apply x, integral_add_measure (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul,
      integral_dirac, hint_π₀]
  have hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ (1 / 2 : ℝ) * W x + 1 / 2 :=
    fun x ↦ ⟨Integrable.of_finite, by rw [hint_κ x W]; cases x <;> norm_num [W]⟩
  have hWk := Kernel.integrable_pow_of_drift hW hW0 hdrift
  obtain ⟨C₀, hC₀, ρ, ⟨hρ0, hρ1⟩, hgeom⟩ := weightedTVDist_pow_invariant_le_of_drift_minorization
    hW hW0 (γ := 1 / 2) (K := 1 / 2) (R := 3) (α := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdrift (hD.isSmallSetDoeblinMinorized _) hinv
  have hpos : 0 < κ.weightedAsymptoticVariance π₀ f := by
    refine lt_of_le_of_ne (κ.weightedAsymptoticVariance_nonneg π₀ f) fun h0 ↦ ?_
    set g := κ.weightedPoissonSolution π₀ f
    rw [Kernel.weightedAsymptoticVariance_def] at h0
    change 0 = ∫ x, ∫ y, (g y - κ.markovIntegralOp g x) ^ 2 ∂(κ x) ∂π₀ at h0
    have hae_x := (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) Integrable.of_finite).mp h0.symm
    have hg_eq (x y : Bool) : g y = κ.markovIntegralOp g x := by
      have hx0 : ∫ z, (g z - κ.markovIntegralOp g x) ^ 2 ∂(κ x) = 0 := by
        by_contra hne
        have hnull : π₀ {x} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae_x)
        rw [hπ₀_sing x] at hnull; exact absurd hnull (by norm_num)
      have hae_y :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) Integrable.of_finite).mp hx0
      have hy0 : (g y - κ.markovIntegralOp g x) ^ 2 = 0 := by
        by_contra hne
        have hnull : κ x {y} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae_y)
        rw [hκ_apply x, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          hπ₀_sing y] at hnull
        exact absurd (add_eq_zero.mp hnull).2 (by norm_num)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)
    have hdiff_zero (b : Bool) : f b - ∫ z, f z ∂π₀ = 0 := by
      have hp := Kernel.poissonSolution_sub_integralOp_of_weightedTVDist (f := f) hW0
        Integrable.of_finite hWk hρ0.le hρ1 hgeom (measurable_of_countable _) (M := 1) zero_le_one
        (fun c ↦ by cases c <;> norm_num [f, W]) b
      change g b - κ.markovIntegralOp g b = f b - ∫ z, f z ∂π₀ at hp
      rw [← hp, hg_eq b b, sub_self]
    exact absurd (by linarith [hdiff_zero true, hdiff_zero false] : f true = f false)
      (by norm_num [f])
  exact ⟨hκ, hπ₀, hinv, by norm_num [W], hpos,
    Kernel.tendstoInDistribution_Icc_of_drift_minorization hinv hW hW0 Integrable.of_finite
      (γ := 1 / 2) (K := 1 / 2) (R := 3) (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hdrift (hD.isSmallSetDoeblinMinorized _)
      (measurable_of_countable _) (M := 1) zero_le_one (fun b ↦ by cases b <;> norm_num [f, W])
      (hasLaw_id_gaussianReal (κ.weightedAsymptoticVariance_nonneg π₀ f))⟩

/-- **Unbounded-state `ℕ` weighted CLT witness**: geometric-reset chain with `f n = n`,
`π₀ {n} = 2⁻¹ ^ (n + 1)`, quadratic drift, `0 < κ.weightedAsymptoticVariance π₀ f`, and CLT. -/
theorem witness_weightedCLT_pos_nat :
    let π₀ : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n
    let κ : Kernel ℕ ℕ := Kernel.mk
      (fun n ↦ (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (n + 1))
      (measurable_of_countable _)
    let f : ℕ → ℝ := fun n ↦ (n : ℝ)
    ∃ (_ : IsMarkovKernel κ) (_ : IsProbabilityMeasure π₀), κ.Invariant π₀ ∧
      (∀ B : ℝ, ∃ n : ℕ, B < |f n|) ∧ (0 < κ.weightedAsymptoticVariance π₀ f) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℕ) ↦
          ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π₀))
        atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw (Measure.dirac 0) κ)
        (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π₀ f))) := by
  intro π₀ κ f; set W : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hκ : IsMarkovKernel κ := ⟨fun n ↦ ⟨by simp [κ, ENNReal.inv_two_add_inv_two]⟩⟩
  have hπ₀_apply (s : Set ℕ) : π₀ s = ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) * s.indicator 1 n := by
    rw [Measure.sum_apply _ MeasurableSet.of_discrete]
    exact tsum_congr fun n ↦ by simp [_root_.smul_apply]
  have hsum_geom : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.inv_two_add_inv_two]; exact ENNReal.add_sub_cancel_right (by simp), inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hπ₀ : IsProbabilityMeasure π₀ := ⟨by simpa [hπ₀_apply] using hsum_geom⟩
  have hπ₀_sing (m : ℕ) : π₀ {m} = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
    rw [hπ₀_apply]; exact (tsum_eq_single m fun n hn ↦ by simp [hn]).trans (by simp)
  have hinv : κ.Invariant π₀ := Measure.ext_of_singleton fun m ↦ by
    rw [Measure.bind_apply (measurableSet_singleton m) κ.aemeasurable, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, κ, Kernel.coe_mk, add_apply,
      _root_.smul_apply, smul_eq_mul, Measure.dirac_apply]
    cases m with
    | zero => simp [hπ₀_sing 0, ENNReal.tsum_mul_right, hsum_geom]
    | succ m =>
      simp only [Set.mem_singleton_iff, Nat.zero_ne_add_one, not_false_eq_true,
        Set.indicator_of_notMem, mul_zero, zero_add]
      rw [tsum_eq_single m (fun n hn ↦ by simp [hn]),
        Set.indicator_of_mem (Set.mem_singleton (m + 1)), Pi.one_apply, mul_one,
        hπ₀_sing (m + 1)]; ring
  have hW : Measurable W := measurable_of_countable _; have hW0 : ∀ x, 0 ≤ W x := Nat.cast_nonneg
  have hfin (n : ℕ) (φ : ℕ → ℝ) : Integrable φ (κ n) :=
    ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hint_κ (n : ℕ) (φ : ℕ → ℝ) : ∫ y, φ y ∂(κ n) = 2⁻¹ * φ 0 + 2⁻¹ * φ (n + 1) := by
    rw [show κ n = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (n + 1) from rfl,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul,
      integral_dirac, integral_dirac]
  have hdrift : ∀ n, Integrable W (κ n) ∧ ∫ y, W y ∂(κ n) ≤ (1 / 2 : ℝ) * W n + 1 / 2 :=
    fun n ↦ ⟨hfin n W, by rw [hint_κ]; simp [W]; ring_nf; rfl⟩
  have hdrift₂ : ∀ n, Integrable (fun y ↦ W y ^ 2) (κ n) ∧
      ∫ y, W y ^ 2 ∂(κ n) ≤ (3 / 4 : ℝ) * W n ^ 2 + 2 := fun n ↦ ⟨hfin n _, by
    rw [hint_κ]; simp only [W, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]⟩
  have hmin : IsSmallSetDoeblinMinorized κ {n | W n ≤ 3} (1 / 2) (Measure.dirac 0) :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨by norm_num, inferInstance, fun n _ B _ ↦ by
      rw [show ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ by
        rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num]; exact le_add_right le_rfl⟩
  have hW2 : Integrable (fun x ↦ W x ^ 2) π₀ := (integrable_and_integral_le_of_drift_invariant
    (hW.pow_const 2) (fun _ ↦ sq_nonneg _) (γ := 3 / 4) (K := 2) (by norm_num) (by norm_num)
    hdrift₂ hinv).1
  have hW1 := Kernel.integrable_of_integrable_sq hW hW2
  have hWk := Kernel.integrable_pow_of_drift hW hW0 hdrift
  obtain ⟨C₀, hC₀, ρ, ⟨hρ0, hρ1⟩, hgeom⟩ := weightedTVDist_pow_invariant_le_of_drift_minorization
    hW hW0 (γ := 1 / 2) (K := 1 / 2) (R := 3) (α := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdrift hmin hinv
  have hpos : 0 < κ.weightedAsymptoticVariance π₀ f := by
    refine lt_of_le_of_ne (κ.weightedAsymptoticVariance_nonneg π₀ f) fun h0 ↦ ?_
    set g := κ.weightedPoissonSolution π₀ f
    obtain ⟨C, hC, hg_bdd⟩ := Kernel.exists_abs_poissonSolution_le_of_weightedTVDist (f := f)
      hW0 hW1 hWk hρ0.le hρ1 hC₀.le hgeom hW (M := 1) zero_le_one (fun n ↦ by simp [f, W])
    have hstep (x : ℕ) : ∫ y, (g y - κ.markovIntegralOp g x) ^ 2 ∂(κ x) =
        (4 : ℝ)⁻¹ * (g (x + 1) - g 0) ^ 2 := by
      rw [Kernel.markovIntegralOp_apply, hint_κ x g, hint_κ x]; ring
    have hψ_int : Integrable (fun x ↦ (4 : ℝ)⁻¹ * (g (x + 1) - g 0) ^ 2) π₀ := by
      refine (((integrable_const (1 : ℝ)).add hW2).const_mul (9 / 2 * C ^ 2)).mono'
        (measurable_of_countable _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      have hg1 : |g (x + 1) - g 0| ≤ 3 * C * (1 + W x) := by
        have h1 := hg_bdd (x + 1); have h0' := hg_bdd 0
        simp only [W, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h1 h0'
        exact (abs_sub _ _).trans (by nlinarith [hW0 x, hC])
      rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (W x - 1), sq_le_sq' (abs_le.mp hg1).1 (abs_le.mp hg1).2]
    rw [Kernel.weightedAsymptoticVariance_def] at h0
    change 0 = ∫ x, ∫ y, (g y - κ.markovIntegralOp g x) ^ 2 ∂(κ x) ∂π₀ at h0
    simp_rw [hstep] at h0
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hψ_int).mp h0.symm
    have hg_const (n : ℕ) : g n = g 0 := by
      rcases n with _ | m; · rfl
      have hm0 : (4 : ℝ)⁻¹ * (g (m + 1) - g 0) ^ 2 = 0 := by
        by_contra hne
        have hnull : π₀ {m} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae)
        rw [hπ₀_sing m] at hnull
        exact pow_ne_zero (m + 1) (by norm_num) hnull
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hm0).resolve_left (by norm_num)))
    have hdiff_zero (n : ℕ) : f n - ∫ y, f y ∂π₀ = 0 := by
      have hp := Kernel.poissonSolution_sub_integralOp_of_weightedTVDist (f := f) hW0 hW1 hWk
        hρ0.le hρ1 hgeom hW (M := 1) zero_le_one (fun k ↦ by simp [f, W]) n
      change g n - κ.markovIntegralOp g n = f n - ∫ y, f y ∂π₀ at hp
      rw [← hp, hg_const n, Kernel.markovIntegralOp_apply]
      simp_rw [hg_const, integral_const, probReal_univ, one_smul, sub_self]
    exact absurd (by linarith [hdiff_zero 0, hdiff_zero 1] : f 0 = f 1) (by norm_num [f])
  exact ⟨hκ, hπ₀, hinv, fun B ↦ let ⟨n, hn⟩ := exists_nat_gt B; ⟨n, by simpa [f]⟩, hpos,
    Kernel.tendstoInDistribution_Icc_of_sq_drift_minorization hinv hW hW0 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdrift hmin (by norm_num)
      (by norm_num) hdrift₂ (measurable_of_countable f) (M := 1) zero_le_one
      (fun n ↦ by simp [f, W]) (hasLaw_id_gaussianReal (κ.weightedAsymptoticVariance_nonneg π₀ f))⟩

/-- **Degenerate zero-variance `Bool` witness**: deterministic collapse `κ _ = dirac false`
with non-constant `W`, `f` has `κ.weightedAsymptoticVariance π₀ f = 0` and converges to
`dirac 0`. -/
theorem witness_weightedCLT_const_zero_var :
    let π₀ : Measure Bool := Measure.dirac false
    let κ : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
    let W : Bool → ℝ := fun b ↦ if b then 2 else 0
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    IsMarkovKernel κ ∧ IsProbabilityMeasure π₀ ∧ κ.Invariant π₀ ∧
      W true ≠ W false ∧ f true ≠ f false ∧ κ.weightedAsymptoticVariance π₀ f = 0 ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Bool) ↦
          ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π₀))
        atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw (Measure.dirac true) κ)
        (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π₀ f))) := by
  intro π₀ κ W f
  have hvar : κ.weightedAsymptoticVariance π₀ f = 0 := by
    rw [Kernel.weightedAsymptoticVariance_def]
    simp_rw [Kernel.markovIntegralOp_apply,
      show ∀ x : Bool, κ x = Measure.dirac false from fun _ ↦ rfl, integral_dirac, sub_self,
      zero_pow two_ne_zero, integral_zero]
  have hmean : ∫ y, f y ∂π₀ = 0 := by rw [integral_dirac]; simp [f]
  refine ⟨inferInstance, inferInstance,
    (by rw [Kernel.Invariant]; exact Measure.dirac_bind κ.measurable false),
    by norm_num [W], by norm_num [f], hvar, ?_⟩
  set P_true := markovChainLaw (Measure.dirac true) κ
  set S : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦
    ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π₀)
  have hS_meas (n : ℕ) : Measurable (S n) := measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    ((measurable_of_countable f).sub measurable_const).comp (measurable_pi_apply k))
  have hpow_const (k : ℕ) (hk : 1 ≤ k) (x : Bool) : (κ ^ k) x = Measure.dirac false := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply]
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable]
    simp_rw [show ∀ y : Bool, κ y {b} = Measure.dirac false {b} from fun _ ↦ rfl,
      lintegral_const, measure_univ, mul_one]
  have hS_ae (n : ℕ) : S n =ᵐ[P_true] 0 := by
    have hk_ae : ∀ k ∈ Finset.Icc 1 n, ∀ᵐ ω ∂P_true, ω k = false := fun k hk ↦ by
      have hmap : P_true.map (fun ω : ℕ → Bool ↦ ω k) = Measure.dirac false := by
        rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ k).measurable,
          hpow_const k (Finset.mem_Icc.mp hk).1 true]
      rw [ae_iff, show {ω : ℕ → Bool | ¬ω k = false} = (fun ω ↦ ω k) ⁻¹' ({false}ᶜ) from rfl,
        ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton false).compl, hmap]
      simp
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hk_ae] with ω hω
    simp only [S, hmean, sub_zero, Pi.zero_apply]
    rw [Finset.sum_eq_zero fun k hk ↦ by simp [f, hω k hk], mul_zero]
  refine ⟨fun n ↦ (hS_meas n).aemeasurable, aemeasurable_id, tendsto_const_nhds.congr fun n ↦
    (ProbabilityMeasure.toMeasure_injective ?_).symm⟩
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    Measure.map_congr (hS_ae n)]
  change Measure.map (fun _ : ℕ → Bool ↦ (0 : ℝ)) P_true = _
  rw [Measure.map_const, measure_univ, one_smul, Measure.map_id, hvar, Real.toNNReal_zero,
    gaussianReal_zero_var]

end WeightedCLTWitnesses

end ProbabilityTheory
