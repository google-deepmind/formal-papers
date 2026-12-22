module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Bounded-Increment Trajectory Drift and Slotted Bernoulli Single-Server Queues

Multi-step trajectory drift recursions and global drift bounds for observables with bounded one-step
increments under homogeneous Markov kernels (`Kernel V V` and `TauCeti.Probability.markovChainLaw`),
finite innovation-kernel expectation pushforwards without decidable state equality, and the slotted
Bernoulli single-server queue with its subcritical geometric stationary law.

## Main declarations

- `ProbabilityTheory.Kernel.ae_abs_sub_le_of_step_le`, `integrable_sub_of_step_le`,
  `integral_succ_sub_eq_add_shift`, `integral_succ_sub_eq_add_first_step`,
  `integral_sub_le_mul_of_one_step_le`, `mul_le_integral_sub_of_le_one_step`: bounded-increment
  trajectory bounds, Markov recursions, countable `tsum` specializations, and `HasLaw` transfers.
- `ProbabilityTheory.innovationTransition`, `tsum_innovationTransition_mul`, `innovationKernel`,
  `integral_innovationKernel`: finite innovation transitions and `Kernel.ofPMF` pushforwards.
- `ProbabilityTheory.slottedBernoulliTransition`, `slottedBernoulliKernel`,
  `isIrreducible_slottedBernoulliKernel`, `mul_le_integral_slottedBernoulliKernel_step`,
  `integral_slottedBernoulliKernel_step_eq_of_le`, `slottedBernoulliStationaryMeasure`,
  `isReversible_slottedBernoulliKernel`, `invariant_slottedBernoulliKernel`,
  `integral_slottedBernoulliStationaryMeasure_mean`: slotted Bernoulli drift and stationarity.

## References

* Karim G. Seddik, *On the Stability of Random Multiple Access with Feedback Exploitation and
  Queue Priority*, arXiv:1401.1513 (2014) (source licensed under CC BY 3.0).
-/
@[expose] public section
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal unitInterval
namespace ProbabilityTheory.Kernel
section GeneralMeasurableSpace
variable {V : Type*} [MeasurableSpace V] (κ : Kernel V V) [IsMarkovKernel κ]
private lemma ae_zero_sub_eq_zero {f : V → ℝ} (hf : Measurable f) (x : V) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac x) κ), f (ω 0) - f x = 0 := by
  have hm : MeasurableSet {y : V | f y - f x ≠ 0} :=
    ((measurableSet_singleton (0 : ℝ)).preimage (hf.sub (measurable_const (a := f x)))).compl
  have h0 : ((markovChainLaw (Measure.dirac x) κ).map (fun ω ↦ ω 0)) {y | f y - f x ≠ 0} = 0 := by
    rw [markovChainLaw_map_eval_zero, Measure.dirac_apply' x hm]; simp
  rw [Measure.map_apply (measurable_pi_apply 0) hm] at h0; rwa [ae_iff]

private lemma integral_zero_sub_markovChainLaw {f : V → ℝ} (hf : Measurable f) (x : V) :
    ∫ ω, (f (ω 0) - f x) ∂(markovChainLaw (Measure.dirac x) κ) = 0 := by
  rw [integral_congr_ae (ae_zero_sub_eq_zero κ hf x), integral_zero]

private lemma markovChainLaw_dirac_map_shift_one (x : V) :
    (markovChainLaw (Measure.dirac x) κ).map (shift V)^[1] = κ.markovChainKernel ∘ₘ (κ x) := by
  rw [Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind (Kernel.measurable κ),
    Measure.markovChainLaw_eq_comp]

/-- Almost-sure `k * B` trajectory increment bound under `B`-bounded one-step increments. -/
theorem ae_abs_sub_le_of_step_le {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) :
    ∀ (k : ℕ) (x : V), ∀ᵐ ω ∂(markovChainLaw (Measure.dirac x) κ), |f (ω k) - f x| ≤ (k : ℝ) * B
  | 0, x => by filter_upwards [ae_zero_sub_eq_zero κ hf x] with ω hω; simp [hω]
  | k + 1, x => by
    have hmS : MeasurableSet {ω : ℕ → V | ((k + 1 : ℕ) : ℝ) * B < |f (ω k) - f x|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hf.comp (measurable_pi_apply k)).sub measurable_const))
    have hpre : (shift V)^[1] ⁻¹' {ω : ℕ → V | ((k + 1 : ℕ) : ℝ) * B < |f (ω k) - f x|} =
        {ω : ℕ → V | ¬ |f (ω (k + 1)) - f x| ≤ ((k + 1 : ℕ) : ℝ) * B} := by ext ω; simp [not_le]
    rw [ae_iff, ← hpre, ← Measure.map_apply (measurable_shift_iterate 1) hmS,
      markovChainLaw_dirac_map_shift_one κ x,
      Measure.bind_apply hmS κ.markovChainKernel.aemeasurable,
      lintegral_eq_zero_iff (κ.markovChainKernel.measurable_coe hmS)]
    filter_upwards [hstep x] with y hy; rw [Kernel.markovChainKernel_apply]
    have ih : markovChainLaw (Measure.dirac y) κ {ω | ¬ |f (ω k) - f y| ≤ (k : ℝ) * B} = 0 := by
      simpa [ae_iff] using ae_abs_sub_le_of_step_le hf hB hstep k y
    refine measure_mono_null (fun ω hω ↦ ?_) ih
    simp only [Set.mem_ofPred_eq] at hω ⊢; intro hle
    have htri : |f (ω k) - f x| ≤ |f (ω k) - f y| + |f y - f x| := by
      rw [show f (ω k) - f x = (f (ω k) - f y) + (f y - f x) by ring]; exact abs_add_le _ _
    push_cast at hω; linarith

/-- `L¹` integrability of `ω ↦ f (ω k) - f x` under `B`-bounded one-step increments (`0 ≤ B`). -/
theorem integrable_sub_of_step_le {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (k : ℕ) (x : V) :
    Integrable (fun ω ↦ f (ω k) - f x) (markovChainLaw (Measure.dirac x) κ) := by
  refine Integrable.of_bound
    ((hf.comp (measurable_pi_apply k)).sub measurable_const).aestronglyMeasurable ((k : ℝ) * B) ?_
  filter_upwards [ae_abs_sub_le_of_step_le κ hf hB hstep k x] with ω hω
  simpa [Real.norm_eq_abs] using hω

/-- One-step integrability of `y ↦ f y - f x` under `κ x` when `|f y - f x| ≤ B` a.e. -/
theorem integrable_one_step_of_step_le {f : V → ℝ} (hf : Measurable f) {B : ℝ}
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (x : V) : Integrable (fun y ↦ f y - f x) (κ x) := by
  refine Integrable.of_bound (hf.sub measurable_const).aestronglyMeasurable B ?_
  filter_upwards [hstep x] with y hy; simpa [Real.norm_eq_abs] using hy

/-- Absolute one-step drift bound `|∫ y, (f y - f x) ∂(κ x)| ≤ B` when `|f y - f x| ≤ B` a.e. -/
theorem abs_integral_one_step_le_of_step_le {f : V → ℝ} (hf : Measurable f) {B : ℝ}
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (x : V) : |∫ y, (f y - f x) ∂(κ x)| ≤ B := by
  have h1 : |∫ y, (f y - f x) ∂(κ x)| ≤ ∫ y, |f y - f x| ∂(κ x) := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - f x)
  exact h1.trans ((integral_mono_ae (integrable_one_step_of_step_le κ hf hstep x).abs
    (integrable_const B) (hstep x)).trans_eq (by simp))

/-- Time-`1` path-law expectation `∫ ω, (f (ω 1) - f x) ∂ℙₓ = ∫ y, (f y - f x) ∂(κ x)`. -/
theorem integral_one_step_markovChainLaw {f : V → ℝ} (hf : Measurable f) (x : V) :
    ∫ ω, (f (ω 1) - f x) ∂(markovChainLaw (Measure.dirac x) κ) = ∫ y, (f y - f x) ∂(κ x) := by
  have hlaw : (markovChainLaw (Measure.dirac x) κ).map (fun ω ↦ ω 1) = κ x := by
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable κ)]
  rw [← hlaw, integral_map (measurable_pi_apply 1).aemeasurable
    (hf.sub measurable_const).aestronglyMeasurable]

private lemma integrable_pair_succ_diff {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (k : ℕ) (x : V) :
    Integrable (fun p : V × V ↦ f p.2 - f p.1)
      (((markovChainLaw (Measure.dirac x) κ).map fun ω ↦ ω k) ⊗ₘ κ) := by
  have hm : Measurable (fun p : V × V ↦ f p.2 - f p.1) :=
    (hf.comp measurable_snd).sub (hf.comp measurable_fst)
  have hpair : Measurable (fun ω : ℕ → V ↦ (ω k, ω (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  rw [← markovChainLaw_map_pair_succ, integrable_map_measure hm.aestronglyMeasurable
    hpair.aemeasurable, Function.comp_def, show (fun ω : ℕ → V ↦ f (ω (k + 1)) - f (ω k)) =
      fun ω ↦ (f (ω (k + 1)) - f x) - (f (ω k) - f x) by ext ω; ring]
  exact (integrable_sub_of_step_le κ hf hB hstep (k + 1) x).sub
    (integrable_sub_of_step_le κ hf hB hstep k x)

/-- Integrability of `ω ↦ ∫ y, (f y - f (ω k)) ∂(κ (ω k))` under `markovChainLaw`. -/
theorem integrable_integral_one_step_comp_eval {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (k : ℕ) (x : V) :
    Integrable (fun ω ↦ ∫ y, (f y - f (ω k)) ∂(κ (ω k))) (markovChainLaw (Measure.dirac x) κ) := by
  have hint := (integrable_pair_succ_diff κ hf hB hstep k x).integral_compProd
  exact (integrable_map_measure hint.1 (measurable_pi_apply k).aemeasurable).mp hint

/-- Step-`k` shift-conditioning recursion for bounded-increment observables. -/
theorem integral_succ_sub_eq_add_shift {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (k : ℕ) (x : V) :
    ∫ ω, (f (ω (k + 1)) - f x) ∂(markovChainLaw (Measure.dirac x) κ) =
      (∫ ω, (f (ω k) - f x) ∂(markovChainLaw (Measure.dirac x) κ)) +
        ∫ ω, (∫ y, (f y - f (ω k)) ∂(κ (ω k))) ∂(markovChainLaw (Measure.dirac x) κ) := by
  have hint_k := integrable_sub_of_step_le κ hf hB hstep k x
  have hint_diff : Integrable (fun ω : ℕ → V ↦ f (ω (k + 1)) - f (ω k))
      (markovChainLaw (Measure.dirac x) κ) := by
    rw [show (fun ω : ℕ → V ↦ f (ω (k + 1)) - f (ω k)) =
      fun ω ↦ (f (ω (k + 1)) - f x) - (f (ω k) - f x) by ext ω; ring]
    exact (integrable_sub_of_step_le κ hf hB hstep (k + 1) x).sub hint_k
  rw [show (fun ω : ℕ → V ↦ f (ω (k + 1)) - f x) =
      fun ω ↦ (f (ω k) - f x) + (f (ω (k + 1)) - f (ω k)) by ext ω; ring,
    integral_add hint_k hint_diff]; congr 1
  have hm : Measurable (fun p : V × V ↦ f p.2 - f p.1) :=
    (hf.comp measurable_snd).sub (hf.comp measurable_fst)
  have hpair_meas : Measurable (fun ω : ℕ → V ↦ (ω k, ω (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hint_pair := integrable_pair_succ_diff κ hf hB hstep k x
  calc ∫ ω, (f (ω (k + 1)) - f (ω k)) ∂(markovChainLaw (Measure.dirac x) κ)
      = ∫ p, (f p.2 - f p.1) ∂(((markovChainLaw (Measure.dirac x) κ).map fun ω ↦ ω k) ⊗ₘ κ) := by
        rw [← markovChainLaw_map_pair_succ,
          integral_map hpair_meas.aemeasurable hm.aestronglyMeasurable]
    _ = ∫ ω, (∫ y, (f y - f (ω k)) ∂(κ (ω k))) ∂(markovChainLaw (Measure.dirac x) κ) := by
        rw [Measure.integral_compProd hint_pair,
          integral_map (measurable_pi_apply k).aemeasurable hint_pair.integral_compProd.1]

/-- Integrability of `y ↦ ∫ ω', (f (ω' k) - f y) ∂(markovChainLaw (Measure.dirac y) κ)`. -/
theorem integrable_integral_sub_markovChainLaw {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (k : ℕ) (x : V) :
    Integrable (fun y ↦ ∫ ω', (f (ω' k) - f y) ∂(markovChainLaw (Measure.dirac y) κ)) (κ x) := by
  have hm : Measurable (fun ω' : ℕ → V ↦ f (ω' k) - f x) :=
    (hf.comp (measurable_pi_apply k)).sub measurable_const
  have hint_bind : Integrable (fun ω' : ℕ → V ↦ f (ω' k) - f x) (κ.markovChainKernel ∘ₘ (κ x)) := by
    rw [← markovChainLaw_dirac_map_shift_one κ x,
      integrable_map_measure hm.aestronglyMeasurable (measurable_shift_iterate 1).aemeasurable]
    exact integrable_sub_of_step_le κ hf hB hstep (k + 1) x
  have h_eq_fn : (fun y : V ↦ ∫ ω', (f (ω' k) - f y) ∂(markovChainLaw (Measure.dirac y) κ)) =
      fun y ↦ (∫ ω', (f (ω' k) - f x) ∂(κ.markovChainKernel y)) - (f y - f x) := by
    ext y; rw [Kernel.markovChainKernel_apply]
    have hint_yx : Integrable (fun ω' : ℕ → V ↦ f (ω' k) - f x)
        (markovChainLaw (Measure.dirac y) κ) := by
      rw [show (fun ω' : ℕ → V ↦ f (ω' k) - f x) =
          fun ω' ↦ (f (ω' k) - f y) + (f y - f x) by ext ω'; ring]
      exact (integrable_sub_of_step_le κ hf hB hstep k y).add (integrable_const _)
    rw [show (fun ω' : ℕ → V ↦ f (ω' k) - f y) =
        fun ω' ↦ (f (ω' k) - f x) - (f y - f x) by ext ω'; ring,
      integral_sub hint_yx (integrable_const _)]; simp
  rw [h_eq_fn]
  exact (Measure.integrable_integral_bind κ.markovChainKernel.aemeasurable hint_bind).sub
    (integrable_one_step_of_step_le κ hf hstep x)

/-- First-step Markov disintegration recursion for `(k + 1)`-step increments. -/
theorem integral_succ_sub_eq_add_first_step {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) (k : ℕ) (x : V) :
    ∫ ω, (f (ω (k + 1)) - f x) ∂(markovChainLaw (Measure.dirac x) κ) =
      (∫ y, (f y - f x) ∂(κ x)) +
        ∫ y, (∫ ω', (f (ω' k) - f y) ∂(markovChainLaw (Measure.dirac y) κ)) ∂(κ x) := by
  have hm : Measurable (fun ω' : ℕ → V ↦ f (ω' k) - f x) :=
    (hf.comp (measurable_pi_apply k)).sub measurable_const
  have hshift := markovChainLaw_dirac_map_shift_one κ x
  have hint_bind : Integrable (fun ω' : ℕ → V ↦ f (ω' k) - f x) (κ.markovChainKernel ∘ₘ (κ x)) := by
    rw [← hshift, integrable_map_measure hm.aestronglyMeasurable
      (measurable_shift_iterate 1).aemeasurable]
    exact integrable_sub_of_step_le κ hf hB hstep (k + 1) x
  calc ∫ ω, (f (ω (k + 1)) - f x) ∂(markovChainLaw (Measure.dirac x) κ)
      = ∫ ω', (f (ω' k) - f x) ∂((markovChainLaw (Measure.dirac x) κ).map (shift V)^[1]) :=
        (integral_map (measurable_shift_iterate 1).aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ y, (∫ ω', (f (ω' k) - f x) ∂(κ.markovChainKernel y)) ∂(κ x) := by
        rw [hshift, Measure.integral_bind κ.markovChainKernel.aemeasurable hint_bind]
    _ = (∫ y, (f y - f x) ∂(κ x)) +
          ∫ y, (∫ ω', (f (ω' k) - f y) ∂(markovChainLaw (Measure.dirac y) κ)) ∂(κ x) := by
        rw [← integral_add (integrable_one_step_of_step_le κ hf hstep x)
          (integrable_integral_sub_markovChainLaw κ hf hB hstep k x)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [Kernel.markovChainKernel_apply,
          show (fun ω' : ℕ → V ↦ f (ω' k) - f x) =
            fun ω' ↦ (f y - f x) + (f (ω' k) - f y) by ext ω'; ring,
          integral_add (integrable_const _) (integrable_sub_of_step_le κ hf hB hstep k y)]; simp

/-- Global multi-step drift upper bound `∫ ω, (f (ω k) - f x) ∂ℙₓ ≤ k * c`. -/
theorem integral_sub_le_mul_of_one_step_le {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) {c : ℝ}
    (hdrift : ∀ x, ∫ y, (f y - f x) ∂(κ x) ≤ c) (k : ℕ) (x : V) :
    ∫ ω, (f (ω k) - f x) ∂(markovChainLaw (Measure.dirac x) κ) ≤ (k : ℝ) * c := by
  induction k with
  | zero => simp [integral_zero_sub_markovChainLaw κ hf x]
  | succ k ih =>
    rw [integral_succ_sub_eq_add_shift κ hf hB hstep k x]
    have hcond : ∫ ω, (∫ y, (f y - f (ω k)) ∂(κ (ω k))) ∂(markovChainLaw (Measure.dirac x) κ) ≤
        c :=
      (integral_mono_ae (integrable_integral_one_step_comp_eval κ hf hB hstep k x)
        (integrable_const c) (Filter.Eventually.of_forall fun ω ↦ hdrift (ω k))).trans_eq (by simp)
    push_cast; linarith

/-- Global multi-step drift lower bound `k * c ≤ ∫ ω, (f (ω k) - f x) ∂ℙₓ`. -/
theorem mul_le_integral_sub_of_le_one_step {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x, ∀ᵐ y ∂(κ x), |f y - f x| ≤ B) {c : ℝ}
    (hdrift : ∀ x, c ≤ ∫ y, (f y - f x) ∂(κ x)) (k : ℕ) (x : V) :
    (k : ℝ) * c ≤ ∫ ω, (f (ω k) - f x) ∂(markovChainLaw (Measure.dirac x) κ) := by
  have hneg := integral_sub_le_mul_of_one_step_le κ (f := fun z ↦ -f z) hf.neg hB
    (fun u ↦ by
      filter_upwards [hstep u] with v hv; rwa [show -f v - -f u = -(f v - f u) by ring, abs_neg])
    (c := -c) (fun u ↦ by
      rw [show (fun v ↦ -f v - -f u) = fun v ↦ -(f v - f u) by ext v; ring, integral_neg]
      linarith [hdrift u]) k x
  have hint_eq : ∫ ω, (-f (ω k) - -f x) ∂(markovChainLaw (Measure.dirac x) κ) =
      -∫ ω, (f (ω k) - f x) ∂(markovChainLaw (Measure.dirac x) κ) := by
    rw [show (fun ω : ℕ → V ↦ -f (ω k) - -f x) = fun ω ↦ -(f (ω k) - f x) by ext ω; ring,
      integral_neg]
  linarith

/-- Real-valued singleton transition positivity composes across Chapman–Kolmogorov kernel powers. -/
theorem pow_add_real_singleton_pos {m n : ℕ} {x z y : V}
    (hxz : 0 < ((κ ^ m) x).real {z}) (hzy : 0 < ((κ ^ n) z).real {y}) :
    0 < ((κ ^ (m + n)) x).real {y} := by
  have hxz' : 0 < (κ ^ m) x {z} := pos_iff_ne_zero.mpr fun h0 ↦ by simp [measureReal_def, h0] at hxz
  have hzy' : 0 < (κ ^ n) z {y} := pos_iff_ne_zero.mpr fun h0 ↦ by simp [measureReal_def, h0] at hzy
  exact ENNReal.toReal_pos (pow_add_apply_pos hxz' hzy').ne' (measure_ne_top ((κ ^ (m + n)) x) {y})
end GeneralMeasurableSpace
section CountableStateSpace
variable {V : Type*} [Countable V] [MeasurableSpace V] (κ : Kernel V V) [IsMarkovKernel κ]
/-- Positive-singleton increment bound implies `(κ x)`-almost-everywhere step bound. -/
theorem ae_step_le_of_real_singleton_pos {f : V → ℝ} {B : ℝ}
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) (x : V) : ∀ᵐ y ∂(κ x), |f y - f x| ≤ B :=
  ae_iff_of_countable.mpr fun y hy ↦
    hstep x y (ENNReal.toReal_pos hy (measure_ne_top (κ x) {y}))
variable [MeasurableSingletonClass V]
/-- Countable-state specialization of `ae_abs_sub_le_of_step_le`. -/
theorem ae_abs_sub_le_of_countable_step_le {f : V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) (k : ℕ) (x : V) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac x) κ), |f (ω k) - f x| ≤ (k : ℝ) * B :=
  ae_abs_sub_le_of_step_le κ (measurable_of_countable f) hB
    (ae_step_le_of_real_singleton_pos κ hstep) k x

/-- Countable-state specialization of `integrable_sub_of_step_le`. -/
theorem integrable_sub_of_countable_step_le {f : V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) (k : ℕ) (x : V) :
    Integrable (fun ω ↦ f (ω k) - f x) (markovChainLaw (Measure.dirac x) κ) :=
  integrable_sub_of_step_le κ (measurable_of_countable f) hB
    (ae_step_le_of_real_singleton_pos κ hstep) k x

/-- Summability of `y ↦ (κ x).real {y} * (f y - f x)` under bounded one-step increments. -/
theorem summable_real_singleton_mul_sub {f : V → ℝ} {B : ℝ}
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) (x : V) :
    Summable (fun y ↦ (κ x).real {y} * (f y - f x)) := by
  have hsum_prob : Summable (fun y : V ↦ (κ x).real {y}) := by
    have htsum : (∑' y : V, (κ x).real {y}) = 1 := by
      simpa using (integral_countable (X := V) (E := ℝ) (μ := κ x) (f := fun _ ↦ (1 : ℝ))
        (integrable_const 1)).symm
    by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at htsum; norm_num at htsum
  refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
    (hsum_prob.mul_right (max B 0))).of_abs
  by_cases hy : (κ x).real {y} = 0
  · simp [hy]
  · have hy_pos : 0 < (κ x).real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left ((hstep x y hy_pos).trans (le_max_left B 0)) measureReal_nonneg

/-- Countable one-step series bridge for `∫ y, (f y - f x) ∂(κ x)`. -/
theorem integral_one_step_eq_tsum {f : V → ℝ} {B : ℝ}
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) (x : V) :
    ∫ y, (f y - f x) ∂(κ x) = ∑' y, (κ x).real {y} * (f y - f x) := by
  rw [integral_countable (integrable_one_step_of_step_le κ (measurable_of_countable f)
    (ae_step_le_of_real_singleton_pos κ hstep) x)]; simp [smul_eq_mul]

/-- Countable one-step path-law series identity. -/
theorem integral_one_step_markovChainLaw_eq_tsum {f : V → ℝ} {B : ℝ}
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) (x : V) :
    ∫ ω, (f (ω 1) - f x) ∂(markovChainLaw (Measure.dirac x) κ) =
      ∑' y, (κ x).real {y} * (f y - f x) := by
  rw [integral_one_step_markovChainLaw κ (measurable_of_countable f) x,
    integral_one_step_eq_tsum κ hstep x]

/-- Countable first-step disintegration recursion in `tsum` form. -/
theorem integral_succ_sub_eq_add_tsum {f : V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) (k : ℕ) (x : V) :
    ∫ ω, (f (ω (k + 1)) - f x) ∂(markovChainLaw (Measure.dirac x) κ) = (∑' y, (κ x).real {y} *
      (f y - f x)) + ∑' y, (κ x).real {y} * ∫ ω', (f (ω' k) - f y) ∂(markovChainLaw
      (Measure.dirac y) κ) := by
  have hae := ae_step_le_of_real_singleton_pos κ hstep
  rw [integral_succ_sub_eq_add_first_step κ (measurable_of_countable f) hB hae k x,
    integral_one_step_eq_tsum κ hstep x,
    integral_countable (integrable_integral_sub_markovChainLaw κ (measurable_of_countable f)
      hB hae k x)]; simp [smul_eq_mul]

/-- Countable-state multi-step drift upper bound in `tsum` form. -/
theorem integral_sub_le_mul_of_tsum_le {f : V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) {c : ℝ}
    (hdrift : ∀ x, ∑' y, (κ x).real {y} * (f y - f x) ≤ c) (k : ℕ) (x : V) :
    ∫ ω, (f (ω k) - f x) ∂(markovChainLaw (Measure.dirac x) κ) ≤ (k : ℝ) * c :=
  integral_sub_le_mul_of_one_step_le κ (measurable_of_countable f) hB
    (ae_step_le_of_real_singleton_pos κ hstep)
    (fun u ↦ by rw [integral_one_step_eq_tsum κ hstep u]; exact hdrift u) k x

/-- Countable-state multi-step drift lower bound in `tsum` form. -/
theorem mul_le_integral_sub_of_le_tsum {f : V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ B) {c : ℝ}
    (hdrift : ∀ x, c ≤ ∑' y, (κ x).real {y} * (f y - f x)) (k : ℕ) (x : V) :
    (k : ℝ) * c ≤ ∫ ω, (f (ω k) - f x) ∂(markovChainLaw (Measure.dirac x) κ) :=
  mul_le_integral_sub_of_le_one_step κ (measurable_of_countable f) hB
    (ae_step_le_of_real_singleton_pos κ hstep)
    (fun u ↦ by rw [integral_one_step_eq_tsum κ hstep u]; exact hdrift u) k x
end CountableStateSpace
end ProbabilityTheory.Kernel
namespace ProbabilityTheory.HasLaw
section ProcessTransfer
variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
  {P : Measure Ω} {κ : Kernel V V} [IsMarkovKernel κ] {X : ℕ → Ω → V} {x : V}
/-- Almost-sure `k * B` trajectory increment bound transferred along `HasLaw`. -/
theorem ae_abs_sub_le_of_step_le
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P) {f : V → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ u, ∀ᵐ v ∂(κ u), |f v - f u| ≤ B) (k : ℕ) :
    ∀ᵐ ω ∂P, |f (X k ω) - f x| ≤ (k : ℝ) * B := by
  have hm : MeasurableSet {w : ℕ → V | ¬ |f (w k) - f x| ≤ (k : ℝ) * B} := (measurableSet_le
    (continuous_abs.measurable.comp ((hf.comp (measurable_pi_apply k)).sub measurable_const))
    measurable_const).compl
  have hae := Kernel.ae_abs_sub_le_of_step_le κ hf hB hstep k x; rw [ae_iff] at hae ⊢
  have hmap := congrArg (fun μ : Measure (ℕ → V) ↦ μ {w | ¬ |f (w k) - f x| ≤ (k : ℝ) * B})
    hX.map_eq
  rw [Measure.map_apply_of_aemeasurable hX.aemeasurable hm, hae] at hmap; exact hmap

/-- `L¹` integrability of `ω ↦ f (X k ω) - f x` transferred along `HasLaw`. -/
theorem integrable_sub_of_step_le
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P) {f : V → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ u, ∀ᵐ v ∂(κ u), |f v - f u| ≤ B) (k : ℕ) :
    Integrable (fun ω ↦ f (X k ω) - f x) P :=
  hX.integrable_comp (f := fun w : ℕ → V ↦ f (w k) - f x)
    (Kernel.integrable_sub_of_step_le κ hf hB hstep k x)

/-- Expectation identity between a `HasLaw` process and canonical coordinate trajectories. -/
theorem integral_sub_eq_markovChainLaw
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P) {f : V → ℝ}
    (hf : Measurable f) (k : ℕ) :
    ∫ ω, (f (X k ω) - f x) ∂P = ∫ w, (f (w k) - f x) ∂(markovChainLaw (Measure.dirac x) κ) :=
  hX.integral_comp (f := fun w : ℕ → V ↦ f (w k) - f x)
    (((hf.comp (measurable_pi_apply k)).sub measurable_const).aestronglyMeasurable)

/-- One-step expectation identity transferred along `HasLaw`. -/
theorem integral_one_step_eq (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P)
    {f : V → ℝ} (hf : Measurable f) : ∫ ω, (f (X 1 ω) - f x) ∂P = ∫ y, (f y - f x) ∂(κ x) := by
  rw [hX.integral_sub_eq_markovChainLaw hf 1, Kernel.integral_one_step_markovChainLaw κ hf x]

/-- Step-`k` shift-conditioning recursion transferred along `HasLaw`. -/
theorem integral_succ_sub_eq_add_shift
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P) {f : V → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ u, ∀ᵐ v ∂(κ u), |f v - f u| ≤ B) (k : ℕ) :
    ∫ ω, (f (X (k + 1) ω) - f x) ∂P =
      (∫ ω, (f (X k ω) - f x) ∂P) + ∫ ω, (∫ y, (f y - f (X k ω)) ∂(κ (X k ω))) ∂P := by
  have hint := Kernel.integrable_integral_one_step_comp_eval κ hf hB hstep k x
  have hcond : ∫ ω, (∫ y, (f y - f (X k ω)) ∂(κ (X k ω))) ∂P =
      ∫ w, (∫ y, (f y - f (w k)) ∂(κ (w k))) ∂(markovChainLaw (Measure.dirac x) κ) :=
    hX.integral_comp (f := fun w : ℕ → V ↦ ∫ y, (f y - f (w k)) ∂(κ (w k))) hint.1
  rw [hX.integral_sub_eq_markovChainLaw hf (k + 1), hX.integral_sub_eq_markovChainLaw hf k, hcond,
    Kernel.integral_succ_sub_eq_add_shift κ hf hB hstep k x]

/-- First-step disintegration recursion transferred along `HasLaw`. -/
theorem integral_succ_sub_eq_add_first_step
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P) {f : V → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ u, ∀ᵐ v ∂(κ u), |f v - f u| ≤ B) (k : ℕ) :
    ∫ ω, (f (X (k + 1) ω) - f x) ∂P = (∫ y, (f y - f x) ∂(κ x)) +
      ∫ y, (∫ w, (f (w k) - f y) ∂(markovChainLaw (Measure.dirac y) κ)) ∂(κ x) := by
  rw [hX.integral_sub_eq_markovChainLaw hf (k + 1),
    Kernel.integral_succ_sub_eq_add_first_step κ hf hB hstep k x]

/-- Global multi-step drift upper bound transferred along `HasLaw`. -/
theorem integral_sub_le_mul_of_one_step_le
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P)
    {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ u, ∀ᵐ v ∂(κ u), |f v - f u| ≤ B)
    {c : ℝ} (hdrift : ∀ u, ∫ v, (f v - f u) ∂(κ u) ≤ c) (k : ℕ) :
    ∫ ω, (f (X k ω) - f x) ∂P ≤ (k : ℝ) * c := by
  rw [hX.integral_sub_eq_markovChainLaw hf k]
  exact Kernel.integral_sub_le_mul_of_one_step_le κ hf hB hstep hdrift k x

/-- Global multi-step drift lower bound transferred along `HasLaw`. -/
theorem mul_le_integral_sub_of_le_one_step
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) κ) P)
    {f : V → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ u, ∀ᵐ v ∂(κ u), |f v - f u| ≤ B)
    {c : ℝ} (hdrift : ∀ u, c ≤ ∫ v, (f v - f u) ∂(κ u)) (k : ℕ) :
    (k : ℝ) * c ≤ ∫ ω, (f (X k ω) - f x) ∂P := by
  rw [hX.integral_sub_eq_markovChainLaw hf k]
  exact Kernel.mul_le_integral_sub_of_le_one_step κ hf hB hstep hdrift k x
end ProcessTransfer
end ProbabilityTheory.HasLaw
namespace ProbabilityTheory
section InnovationTransition
variable {X A : Type*} [Fintype A]
/-- Transition weight `P_{Φ, w}(x, x')` via singleton indicators (no `[DecidableEq X]`). -/
noncomputable def innovationTransition (Φ : X → A → X) (w : A → ℝ) (x x' : X) : ℝ :=
  ∑ a : A, ({Φ x a} : Set X).indicator (fun _ ↦ w a) x'

/-- Definitional equation for `ProbabilityTheory.innovationTransition`. -/
lemma innovationTransition_def (Φ : X → A → X) (w : A → ℝ) :
    innovationTransition Φ w =
      fun x x' ↦ ∑ a : A, ({Φ x a} : Set X).indicator (fun _ ↦ w a) x' := rfl

/-- Pointwise evaluation of `ProbabilityTheory.innovationTransition`. -/
@[simp, grind =] lemma innovationTransition_apply (Φ : X → A → X) (w : A → ℝ) (x x' : X) :
    innovationTransition Φ w x x' = ∑ a : A, ({Φ x a} : Set X).indicator (fun _ ↦ w a) x' := rfl

/-- `if`-expression form of `ProbabilityTheory.innovationTransition` under `[DecidableEq X]`. -/
@[grind =] lemma innovationTransition_eq_sum_ite [DecidableEq X] (Φ : X → A → X) (w : A → ℝ)
    (x x' : X) : innovationTransition Φ w x x' = ∑ a : A, if Φ x a = x' then w a else 0 := by
  simp [innovationTransition_apply, Set.indicator_apply, eq_comm]

/-- Nonnegative innovation weights produce nonnegative transition weights. -/
theorem innovationTransition_nonneg {Φ : X → A → X} {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (x x' : X) :
    0 ≤ innovationTransition Φ w x x' :=
  sum_nonneg fun a _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw a) x'

/-- Positive `innovationTransition` (`0 ≤ w`) yields `a : A` with `0 < w a ∧ Φ x a = x'`. -/
theorem exists_eq_of_innovationTransition_pos {Φ : X → A → X} {w : A → ℝ} {x x' : X}
    (hpos : 0 < innovationTransition Φ w x x') (hw : ∀ a, 0 ≤ w a) :
    ∃ a : A, 0 < w a ∧ Φ x a = x' := by
  by_contra hnone; push Not at hnone
  have hle : innovationTransition Φ w x x' ≤ 0 := sum_nonpos fun a _ ↦ by
    by_cases hx : x' ∈ ({Φ x a} : Set X)
    · rw [Set.indicator_of_mem hx]
      exact (lt_or_eq_of_le (hw a)).elim (fun hp ↦ absurd hx.symm (hnone a hp)) fun h0 ↦ by linarith
    · simp [Set.indicator_of_notMem hx]
  linarith

/-- Unconditional `HasSum` pushforward identity for `innovationTransition`. -/
theorem hasSum_innovationTransition_mul (Φ : X → A → X) (w : A → ℝ) (g : X → ℝ) (x : X) :
    HasSum (fun x' : X ↦ innovationTransition Φ w x x' * g x') (∑ a : A, w a * g (Φ x a)) := by
  classical
  let S : Finset X := univ.image (Φ x)
  have hsum : (∑ x' ∈ S, innovationTransition Φ w x x' * g x') = ∑ a : A, w a * g (Φ x a) := by
    simp_rw [innovationTransition_eq_sum_ite, sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    have hmem : Φ x a ∈ S := mem_image.mpr ⟨a, mem_univ a, rfl⟩; simp [ite_mul, hmem]
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun x' hx' ↦ ?_
  have hzero : innovationTransition Φ w x x' = 0 := by
    rw [innovationTransition_eq_sum_ite]
    exact sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hx' (mem_image.mpr ⟨a, mem_univ a, h⟩))
  rw [hzero, zero_mul]

/-- Series expectation pushforward for `innovationTransition`. -/
theorem tsum_innovationTransition_mul (Φ : X → A → X) (w : A → ℝ) (g : X → ℝ) (x : X) :
    (∑' x' : X, innovationTransition Φ w x x' * g x') = ∑ a : A, w a * g (Φ x a) :=
  (hasSum_innovationTransition_mul Φ w g x).tsum_eq

/-- Row-sum `HasSum` identity for `innovationTransition`. -/
theorem hasSum_innovationTransition (Φ : X → A → X) (w : A → ℝ) (x : X) :
    HasSum (innovationTransition Φ w x) (∑ a : A, w a) := by
  simpa only [mul_one] using hasSum_innovationTransition_mul Φ w (fun _ ↦ 1) x

/-- Row-sum `tsum` identity: `∑' x', innovationTransition Φ w x x' = ∑ a, w a`. -/
theorem tsum_innovationTransition (Φ : X → A → X) (w : A → ℝ) (x : X) :
    (∑' x' : X, innovationTransition Φ w x x') = ∑ a : A, w a :=
  (hasSum_innovationTransition Φ w x).tsum_eq

/-- Row `PMF X` induced by `innovationTransition` under `(∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1`. -/
noncomputable def innovationPMF (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (x : X) : PMF X :=
  ⟨fun x' ↦ ENNReal.ofReal (innovationTransition Φ w x x'),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (innovationTransition_nonneg hw.1 x)
        (hasSum_innovationTransition Φ w x).summable,
        tsum_innovationTransition, hw.2, ENNReal.ofReal_one])⟩

/-- Underlying function of `ProbabilityTheory.innovationPMF`. -/
lemma innovationPMF_def (Φ : X → A → X) (w : A → ℝ) (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (x : X) :
    (innovationPMF Φ w hw x : X → ℝ≥0∞) =
      fun x' ↦ ENNReal.ofReal (innovationTransition Φ w x x') := rfl

/-- Pointwise evaluation of `ProbabilityTheory.innovationPMF`. -/
@[simp, grind =] lemma innovationPMF_apply (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (x x' : X) :
    innovationPMF Φ w hw x x' = ENNReal.ofReal (innovationTransition Φ w x x') := rfl
end InnovationTransition
section InnovationKernel
variable {X A : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype A]
/-- Canonical countable-state Markov kernel induced by `Φ` and `w` via `Kernel.ofPMF`. -/
noncomputable def innovationKernel (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) : Kernel X X := Kernel.ofPMF (innovationPMF Φ w hw)

/-- Definitional equation for `ProbabilityTheory.innovationKernel`. -/
lemma innovationKernel_def (Φ : X → A → X) (w : A → ℝ) (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) :
    innovationKernel Φ w hw = Kernel.ofPMF (innovationPMF Φ w hw) := rfl

/-- `innovationKernel Φ w hw` is a Markov kernel. -/
instance instIsMarkovKernelInnovationKernel (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) : IsMarkovKernel (innovationKernel Φ w hw) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton extended-real mass of `ProbabilityTheory.innovationKernel` at `(x, {x'})`. -/
@[simp, grind =] theorem innovationKernel_apply_singleton (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (x x' : X) :
    innovationKernel Φ w hw x {x'} = ENNReal.ofReal (innovationTransition Φ w x x') := by
  rw [innovationKernel, Kernel.ofPMF_apply_singleton, innovationPMF_apply]

/-- Singleton real mass of `ProbabilityTheory.innovationKernel` at `(x, {x'})`. -/
@[simp, grind =] theorem innovationKernel_real_singleton (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (x x' : X) :
    (innovationKernel Φ w hw x).real {x'} = innovationTransition Φ w x x' := by
  rw [measureReal_def, innovationKernel_apply_singleton,
    ENNReal.toReal_ofReal (innovationTransition_nonneg hw.1 x x')]

/-- Every real observable `g : X → ℝ` is Bochner integrable against `innovationKernel Φ w hw x`. -/
theorem integrable_innovationKernel (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (g : X → ℝ) (x : X) :
    Integrable g (innovationKernel Φ w hw x) := by
  let C : ℝ := ∑ a : A, |g (Φ x a)|
  refine Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable C
    (ae_iff_of_countable.mpr fun x' hx' ↦ ?_)
  rw [innovationKernel_apply_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hx'
  obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos hx' hw.1
  simpa [Real.norm_eq_abs] using single_le_sum (fun b _ ↦ abs_nonneg (g (Φ x b))) (mem_univ a)

/-- Expectation pushforward along `innovationKernel Φ w hw`. -/
@[simp] theorem integral_innovationKernel (Φ : X → A → X) (w : A → ℝ)
    (hw : (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1) (g : X → ℝ) (x : X) :
    ∫ x', g x' ∂(innovationKernel Φ w hw x) = ∑ a : A, w a * g (Φ x a) := by
  rw [integral_countable (integrable_innovationKernel Φ w hw g x)]
  simp_rw [innovationKernel_real_singleton, smul_eq_mul]
  exact tsum_innovationTransition_mul Φ w g x
end InnovationKernel
section SlottedBernoulliTransition
/-- Transition weights `P^{\mathrm{SB}}_{p, q} : ℕ → ℕ → ℝ` of the slotted Bernoulli queue. -/
def slottedBernoulliTransition (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => (1 - p) + p * q
  | 0, 1 => p * (1 - q)
  | 0, _ + 2 => 0
  | m + 1, y => if y = m then (1 - p) * q else if y = m + 1 then (1 - p) * (1 - q) + p * q
      else if y = m + 2 then p * (1 - q) else 0

/-- Definitional equation for `ProbabilityTheory.slottedBernoulliTransition`. -/
lemma slottedBernoulliTransition_def (p q : ℝ) (x y : ℕ) :
    slottedBernoulliTransition p q x y = match x with
      | 0 => if y = 0 then (1 - p) + p * q else if y = 1 then p * (1 - q) else 0
      | m + 1 => if y = m then (1 - p) * q else if y = m + 1 then (1 - p) * (1 - q) + p * q
          else if y = m + 2 then p * (1 - q) else 0 := by
  rcases x with _ | m <;> [rcases y with _ | _ | y; skip] <;> rfl

/-- Boundary row $x = 0$ of `ProbabilityTheory.slottedBernoulliTransition`. -/
@[simp, grind =] lemma slottedBernoulliTransition_zero (p q : ℝ) (y : ℕ) :
    slottedBernoulliTransition p q 0 y =
      if y = 0 then (1 - p) + p * q else if y = 1 then p * (1 - q) else 0 := by
  rcases y with _ | _ | y <;> rfl

/-- Interior row $x = m + 1$ of `ProbabilityTheory.slottedBernoulliTransition`. -/
@[simp, grind =] lemma slottedBernoulliTransition_succ (p q : ℝ) (m y : ℕ) :
    slottedBernoulliTransition p q (m + 1) y =
      if y = m then (1 - p) * q else if y = m + 1 then (1 - p) * (1 - q) + p * q
      else if y = m + 2 then p * (1 - q) else 0 := rfl

private lemma slottedBernoulliTransition_zero_eq_zero {p q : ℝ} {y : ℕ}
    (hy : y ∉ ({0, 1} : Finset ℕ)) : slottedBernoulliTransition p q 0 y = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hy; simp [hy.1, hy.2]

private lemma slottedBernoulliTransition_succ_eq_zero {p q : ℝ} {m y : ℕ}
    (hy : y ∉ ({m, m + 1, m + 2} : Finset ℕ)) : slottedBernoulliTransition p q (m + 1) y = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hy; simp [hy.1, hy.2.1, hy.2.2]

/-- Nonnegativity of `slottedBernoulliTransition p q x y` for `p, q ∈ Set.Icc 0 1`. -/
theorem slottedBernoulliTransition_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (x y : ℕ) : 0 ≤ slottedBernoulliTransition p q x y := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1; have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  rcases x with _ | m <;> [rw [slottedBernoulliTransition_zero];
    rw [slottedBernoulliTransition_succ]] <;> split_ifs <;> positivity

/-- Every row `slottedBernoulliTransition p q x` has sum `1`. -/
theorem hasSum_slottedBernoulliTransition (p q : ℝ) (x : ℕ) :
    HasSum (slottedBernoulliTransition p q x) 1 := by
  rcases x with _ | m
  · rw [← (show (∑ y ∈ ({0, 1} : Finset ℕ), slottedBernoulliTransition p q 0 y) = 1 by simp; ring)]
    exact hasSum_sum_of_ne_finset_zero fun y hy ↦ slottedBernoulliTransition_zero_eq_zero hy
  · have hsum : (∑ y ∈ ({m, m + 1, m + 2} : Finset ℕ),
        slottedBernoulliTransition p q (m + 1) y) = 1 := by
      rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
      simp only [slottedBernoulliTransition_succ, ↓reduceIte,
        show m + 1 ≠ m by omega, show m + 2 ≠ m by omega, show m + 2 ≠ m + 1 by omega]; ring
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun y hy ↦ slottedBernoulliTransition_succ_eq_zero hy

/-- Each row of `slottedBernoulliTransition p q` sums to `1`. -/
@[simp] theorem tsum_slottedBernoulliTransition (p q : ℝ) (x : ℕ) :
    (∑' y : ℕ, slottedBernoulliTransition p q x y) = 1 :=
  (hasSum_slottedBernoulliTransition p q x).tsum_eq

/-- For `p, q ∈ Set.Icc 0 1`, every entry `slottedBernoulliTransition p q x y` is at most `1`. -/
theorem slottedBernoulliTransition_le_one {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (x y : ℕ) : slottedBernoulliTransition p q x y ≤ 1 := by
  have hsum := hasSum_slottedBernoulliTransition p q x; rw [← hsum.tsum_eq]
  exact hsum.summable.le_tsum y fun z _ ↦ slottedBernoulliTransition_nonneg hp hq x z

/-- Product measurability of `slottedBernoulliTransition` in the arrival parameter `p : ℝ`. -/
@[fun_prop] theorem measurable_slottedBernoulliTransition (q : ℝ) :
    Measurable (fun p : ℝ ↦ slottedBernoulliTransition p q) := by
  rw [measurable_pi_iff]; intro x; rw [measurable_pi_iff]; intro y
  rcases x with _ | m
  · simp_rw [slottedBernoulliTransition_zero]; split_ifs <;> fun_prop
  · simp_rw [slottedBernoulliTransition_succ]; split_ifs <;> fun_prop

/-- Skip-free increment property: `0 < slottedBernoulliTransition p q x y → |(y : ℝ) - x| ≤ 1`. -/
theorem abs_sub_le_one_of_slottedBernoulliTransition_pos {p q : ℝ} {x y : ℕ}
    (hpos : 0 < slottedBernoulliTransition p q x y) : |(y : ℝ) - (x : ℝ)| ≤ 1 := by
  rcases x with _ | m
  · rw [slottedBernoulliTransition_zero] at hpos
    rcases y with _ | _ | k <;> [norm_num; norm_num; simp at hpos]
  · rw [slottedBernoulliTransition_succ] at hpos
    split_ifs at hpos with h0 h1 h2
    · subst h0; push_cast; rw [abs_le]; constructor <;> linarith
    · subst h1; simp
    · subst h2; push_cast; rw [abs_le]; constructor <;> linarith
    · exact absurd hpos (lt_irrefl 0)

/-- For `p ∈ Set.Icc 0 1` and `0 < q`, `0 < slottedBernoulliTransition p q 0 0`. -/
theorem slottedBernoulliTransition_zero_zero_pos {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q) : 0 < slottedBernoulliTransition p q 0 0 := by
  rcases hp with ⟨hp0, hp1⟩
  rw [slottedBernoulliTransition_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  exact (eq_or_lt_of_le hp0).elim (fun h ↦ by subst h; norm_num) fun hp_pos ↦ by
    linarith [sub_nonneg.mpr hp1, mul_pos hp_pos hq]
end SlottedBernoulliTransition
section SlottedBernoulliKernelAndDrift
/-- Row `PMF ℕ` of the slotted Bernoulli single-server queue at state `x : ℕ`. -/
noncomputable def slottedBernoulliPMF (p q : unitInterval) (x : ℕ) : PMF ℕ :=
  ⟨fun y ↦ ENNReal.ofReal (slottedBernoulliTransition p q x y),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (slottedBernoulliTransition_nonneg p.property q.property x)
        (hasSum_slottedBernoulliTransition p q x).summable,
        tsum_slottedBernoulliTransition, ENNReal.ofReal_one])⟩

/-- Underlying function of `ProbabilityTheory.slottedBernoulliPMF`. -/
lemma slottedBernoulliPMF_def (p q : unitInterval) (x : ℕ) :
    (slottedBernoulliPMF p q x : ℕ → ℝ≥0∞) =
      fun y ↦ ENNReal.ofReal (slottedBernoulliTransition p q x y) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.slottedBernoulliPMF`. -/
@[simp, grind =] lemma slottedBernoulliPMF_apply (p q : unitInterval) (x y : ℕ) :
    slottedBernoulliPMF p q x y = ENNReal.ofReal (slottedBernoulliTransition p q x y) := rfl

/-- Canonical Markov transition kernel `Kernel ℕ ℕ` of the slotted Bernoulli single-server queue. -/
noncomputable def slottedBernoulliKernel (p q : unitInterval) : Kernel ℕ ℕ :=
  Kernel.ofPMF (slottedBernoulliPMF p q)

/-- Definitional equation for `ProbabilityTheory.slottedBernoulliKernel`. -/
lemma slottedBernoulliKernel_def (p q : unitInterval) :
    slottedBernoulliKernel p q = Kernel.ofPMF (slottedBernoulliPMF p q) := rfl

/-- `slottedBernoulliKernel p q` is a Markov kernel. -/
instance instIsMarkovKernelSlottedBernoulliKernel (p q : unitInterval) :
    IsMarkovKernel (slottedBernoulliKernel p q) := inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton extended-real mass of `ProbabilityTheory.slottedBernoulliKernel` at `(x, {y})`. -/
@[simp, grind =] theorem slottedBernoulliKernel_apply_singleton (p q : unitInterval) (x y : ℕ) :
    slottedBernoulliKernel p q x {y} = ENNReal.ofReal (slottedBernoulliTransition p q x y) := by
  rw [slottedBernoulliKernel, Kernel.ofPMF_apply_singleton, slottedBernoulliPMF_apply]

/-- Singleton real mass of `ProbabilityTheory.slottedBernoulliKernel` at `(x, {y})`. -/
@[simp, grind =] theorem slottedBernoulliKernel_real_singleton (p q : unitInterval) (x y : ℕ) :
    (slottedBernoulliKernel p q x).real {y} = slottedBernoulliTransition p q x y := by
  rw [measureReal_def, slottedBernoulliKernel_apply_singleton,
    ENNReal.toReal_ofReal (slottedBernoulliTransition_nonneg p.property q.property x y)]

private lemma reaches_slotted_to_zero {p q : unitInterval}
    (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) : ∀ x : ℕ, (slottedBernoulliKernel p q).Reaches x 0
  | 0 => Kernel.Reaches.refl 0
  | x + 1 => by
    refine (Kernel.reaches_of_pos ?_).trans (reaches_slotted_to_zero hp1 hq0 x)
    rw [slottedBernoulliKernel_apply_singleton, ENNReal.ofReal_pos, slottedBernoulliTransition_succ,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]; exact mul_pos (sub_pos.mpr hp1) hq0

private lemma reaches_slotted_from_zero {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hq1 : (q : ℝ) < 1) : ∀ y : ℕ, (slottedBernoulliKernel p q).Reaches 0 y
  | 0 => Kernel.Reaches.refl 0
  | y + 1 => by
    refine (reaches_slotted_from_zero hp0 hq1 y).trans (Kernel.reaches_of_pos ?_)
    rw [slottedBernoulliKernel_apply_singleton, ENNReal.ofReal_pos]
    rcases y with _ | m
    · rw [slottedBernoulliTransition_zero]; simp only [zero_add, one_ne_zero, ↓reduceIte]
      exact mul_pos hp0 (sub_pos.mpr hq1)
    · rw [slottedBernoulliTransition_succ]
      simp only [show m + 2 ≠ m by omega, show m + 2 ≠ m + 1 by omega, ↓reduceIte]
      exact mul_pos hp0 (sub_pos.mpr hq1)

/-- Counting-measure irreducibility of `slottedBernoulliKernel p q` for `p, q ∈ (0, 1)`. -/
theorem isIrreducible_slottedBernoulliKernel {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Kernel.IsIrreducible Measure.count (slottedBernoulliKernel p q) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  exact fun x y ↦ (reaches_slotted_to_zero hp1 hq0 x).trans (reaches_slotted_from_zero hp0 hq1 y)

/-- Non-vacuity witness for `Kernel.IsIrreducible Measure.count` on `slottedBernoulliKernel`. -/
theorem exists_isIrreducible_and_not_isIrreducible_slottedBernoulliKernel :
    (∃ p q : unitInterval, Kernel.IsIrreducible Measure.count (slottedBernoulliKernel p q)) ∧
      ∃ p q : unitInterval, ¬ Kernel.IsIrreducible Measure.count (slottedBernoulliKernel p q) := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have h0 : 0 < (half : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have h1 : (half : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  refine ⟨⟨half, half, isIrreducible_slottedBernoulliKernel h0 h1 h0 h1⟩, ⟨0, half, fun hirr ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := (Kernel.reaches_def 0 1).mp
    (Kernel.isIrreducible_count_iff_forall_reaches.mp hirr 0 1)
  have hzero : ∀ k : ℕ, (slottedBernoulliKernel 0 half ^ k) 0 {1} = 0 := fun k ↦ by
    induction k with
    | zero =>
      rw [show (slottedBernoulliKernel 0 half ^ 0 : Kernel ℕ ℕ) = Kernel.id from rfl,
        Kernel.id_apply, Measure.dirac_apply' 0 (measurableSet_singleton 1)]; simp
    | succ k ih =>
      rw [Nat.add_comm k 1, Kernel.pow_add_apply_eq_tsum, pow_one]
      have hterm : ∀ z : ℕ,
          slottedBernoulliKernel 0 half 0 {z} * (slottedBernoulliKernel 0 half ^ k) z {1} = 0 := by
        rintro (_ | m)
        · rw [slottedBernoulliKernel_apply_singleton]; simp [ih]
        · rw [slottedBernoulliKernel_apply_singleton, slottedBernoulliTransition_zero]; simp
      simp_rw [hterm, tsum_zero]
  exact hn.ne' (hzero n)

/-- Exact one-step queue-length drift from state `0`. -/
theorem tsum_slottedBernoulliTransition_drift_zero (p q : ℝ) :
    (∑' y : ℕ, slottedBernoulliTransition p q 0 y * (y : ℝ)) = p * (1 - q) := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun y hy ↦ by
    rw [slottedBernoulliTransition_zero_eq_zero hy, zero_mul]]; simp

/-- Exact one-step queue-length drift from `1 ≤ x`. -/
theorem tsum_slottedBernoulliTransition_drift_of_one_le (p q : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    (∑' y : ℕ, slottedBernoulliTransition p q x y * ((y : ℝ) - (x : ℝ))) = p - q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rw [tsum_eq_sum (s := ({m, m + 1, m + 2} : Finset ℕ)) fun y hy ↦ by
    rw [slottedBernoulliTransition_succ_eq_zero hy, zero_mul],
    sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [slottedBernoulliTransition_succ, ↓reduceIte,
    show m + 1 ≠ m by omega, show m + 2 ≠ m by omega, show m + 2 ≠ m + 1 by omega]; push_cast; ring

private lemma abs_sub_le_one_of_kernel_pos (p q : unitInterval) (u v : ℕ)
    (hpos : 0 < (slottedBernoulliKernel p q u).real {v}) : |(v : ℝ) - (u : ℝ)| ≤ 1 := by
  rw [slottedBernoulliKernel_real_singleton] at hpos
  exact abs_sub_le_one_of_slottedBernoulliTransition_pos hpos

/-- Exact one-step trajectory drift under `markovChainLaw` for `1 ≤ x`. -/
theorem integral_slottedBernoulliKernel_one_step_of_one_le (p q : unitInterval) {x : ℕ}
    (hx : 1 ≤ x) :
    ∫ ω, ((ω 1 : ℝ) - (x : ℝ)) ∂(markovChainLaw (Measure.dirac x) (slottedBernoulliKernel p q)) =
      (p : ℝ) - (q : ℝ) := by
  rw [Kernel.integral_one_step_markovChainLaw_eq_tsum (slottedBernoulliKernel p q)
    (abs_sub_le_one_of_kernel_pos p q) x]
  simp_rw [slottedBernoulliKernel_real_singleton]
  exact tsum_slottedBernoulliTransition_drift_of_one_le p q hx

/-- Global `k`-step queue-length drift lower bound: `k * (p - q) ≤ ∫ ω, ((ω k : ℝ) - x) ∂ℙₓ`. -/
theorem mul_le_integral_slottedBernoulliKernel_step (p q : unitInterval) (k x : ℕ) :
    (k : ℝ) * ((p : ℝ) - (q : ℝ)) ≤ ∫ ω, ((ω k : ℝ) - (x : ℝ))
      ∂(markovChainLaw (Measure.dirac x) (slottedBernoulliKernel p q)) := by
  refine Kernel.mul_le_integral_sub_of_le_tsum (slottedBernoulliKernel p q) zero_le_one
    (abs_sub_le_one_of_kernel_pos p q) (fun u ↦ ?_) k x
  simp_rw [slottedBernoulliKernel_real_singleton]
  rcases u with _ | m
  · have h0 : (p : ℝ) - (q : ℝ) ≤ (p : ℝ) * (1 - (q : ℝ)) := by
      nlinarith [p.property.2, q.property.1]
    simpa using h0.trans_eq (tsum_slottedBernoulliTransition_drift_zero (p : ℝ) (q : ℝ)).symm
  · rw [tsum_slottedBernoulliTransition_drift_of_one_le p q (by omega)]

/-- Exact `k`-step trajectory drift whenever `k ≤ x`: `∫ ω, ((ω k : ℝ) - x) ∂ℙₓ = k * (p - q)`. -/
theorem integral_slottedBernoulliKernel_step_eq_of_le (p q : unitInterval) :
    ∀ {k x : ℕ}, k ≤ x → ∫ ω, ((ω k : ℝ) - (x : ℝ))
      ∂(markovChainLaw (Measure.dirac x) (slottedBernoulliKernel p q)) =
      (k : ℝ) * ((p : ℝ) - (q : ℝ))
  | 0, x, _ => by
    simpa using Kernel.integral_zero_sub_markovChainLaw (slottedBernoulliKernel p q)
      (measurable_of_countable (Nat.cast : ℕ → ℝ)) x
  | k + 1, x, hkx => by
    rw [Kernel.integral_succ_sub_eq_add_tsum (slottedBernoulliKernel p q) zero_le_one
      (abs_sub_le_one_of_kernel_pos p q) k x]
    simp_rw [slottedBernoulliKernel_real_singleton]
    rw [tsum_slottedBernoulliTransition_drift_of_one_le p q (by omega)]
    have h_eq : (fun y : ℕ ↦ slottedBernoulliTransition p q x y *
        ∫ ω', ((ω' k : ℝ) - (y : ℝ))
          ∂(markovChainLaw (Measure.dirac y) (slottedBernoulliKernel p q))) =
        fun y : ℕ ↦ slottedBernoulliTransition p q x y * ((k : ℝ) * ((p : ℝ) - (q : ℝ))) := by
      ext y; by_cases hy : slottedBernoulliTransition p q x y = 0
      · simp [hy]
      · have hy_pos :=
        lt_of_le_of_ne (slottedBernoulliTransition_nonneg p.property q.property x y) (Ne.symm hy)
        have hstep := abs_le.mp (abs_sub_le_one_of_slottedBernoulliTransition_pos hy_pos)
        have hkx_r : ((k : ℝ) + 1) ≤ (x : ℝ) := by exact_mod_cast hkx
        rw [integral_slottedBernoulliKernel_step_eq_of_le p q
          (by exact_mod_cast (show (k : ℝ) ≤ (y : ℝ) by linarith [hstep.1]))]
    rw [h_eq, tsum_mul_right, tsum_slottedBernoulliTransition, one_mul]; push_cast; ring
end SlottedBernoulliKernelAndDrift
section SlottedBernoulliStationary
/-- Geometric traffic ratio `ρ(p, q) = p * (1 - q) / ((1 - p) * q)`. -/
noncomputable def slottedBernoulliTrafficRatio (p q : ℝ) : ℝ := p * (1 - q) / ((1 - p) * q)

/-- Definitional evaluation of `ProbabilityTheory.slottedBernoulliTrafficRatio`. -/
@[simp, grind =] lemma slottedBernoulliTrafficRatio_apply (p q : ℝ) :
    slottedBernoulliTrafficRatio p q = p * (1 - q) / ((1 - p) * q) := rfl

/-- Subcritical traffic-ratio bounds: when `0 ≤ p < q ≤ 1`, `0 ≤ ρ(p, q) < 1`. -/
theorem slottedBernoulliTrafficRatio_bounds {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    0 ≤ slottedBernoulliTrafficRatio p q ∧ slottedBernoulliTrafficRatio p q < 1 := by
  have hden : 0 < (1 - p) * q := mul_pos (by linarith) (by linarith)
  rw [slottedBernoulliTrafficRatio_apply]
  exact ⟨div_nonneg (mul_nonneg hp0 (by linarith)) hden.le, (div_lt_one hden).mpr (by nlinarith)⟩

/-- Complementary identity `1 - ρ(p, q) = (q - p) / ((1 - p) * q)` whenever `p < 1` and `0 < q`. -/
theorem one_sub_slottedBernoulliTrafficRatio {p q : ℝ} (hp1 : p < 1) (hq0 : 0 < q) :
    1 - slottedBernoulliTrafficRatio p q = (q - p) / ((1 - p) * q) := by
  have hden : (1 - p) * q ≠ 0 := (mul_pos (sub_pos.mpr hp1) hq0).ne'
  rw [slottedBernoulliTrafficRatio_apply]; field_simp [hden]; ring

/-- Subcritical geometric stationary distribution `π^{\mathrm{SB}}_{p, q}(n) = (1 - ρ) * ρ^n`. -/
noncomputable def slottedBernoulliStationary (p q : ℝ) (n : ℕ) : ℝ :=
  if 0 ≤ p ∧ p < q ∧ q ≤ 1 then
    (1 - slottedBernoulliTrafficRatio p q) * (slottedBernoulliTrafficRatio p q) ^ n else 0

/-- Definitional equation for `ProbabilityTheory.slottedBernoulliStationary`. -/
lemma slottedBernoulliStationary_def (p q : ℝ) :
    slottedBernoulliStationary p q = fun n ↦ if 0 ≤ p ∧ p < q ∧ q ≤ 1 then
      (1 - slottedBernoulliTrafficRatio p q) * (slottedBernoulliTrafficRatio p q) ^ n else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.slottedBernoulliStationary`. -/
@[simp, grind =] lemma slottedBernoulliStationary_apply (p q : ℝ) (n : ℕ) :
    slottedBernoulliStationary p q n = if 0 ≤ p ∧ p < q ∧ q ≤ 1 then
      (1 - slottedBernoulliTrafficRatio p q) * (slottedBernoulliTrafficRatio p q) ^ n else 0 := rfl

/-- Geometric formula for `ProbabilityTheory.slottedBernoulliStationary` when $0 \le p < q \le 1$.
-/
lemma slottedBernoulliStationary_of_subcritical {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (n : ℕ) : slottedBernoulliStationary p q n =
      (1 - slottedBernoulliTrafficRatio p q) * (slottedBernoulliTrafficRatio p q) ^ n := by
  simp [hp0, hpq, hq1]

/-- Pointwise nonnegativity of `slottedBernoulliStationary p q n`. -/
theorem slottedBernoulliStationary_nonneg (p q : ℝ) (n : ℕ) :
    0 ≤ slottedBernoulliStationary p q n := by
  rw [slottedBernoulliStationary_apply]; split_ifs with h
  · obtain ⟨h0, h1⟩ := slottedBernoulliTrafficRatio_bounds h.1 h.2.1 h.2.2
    have hsub : 0 ≤ 1 - slottedBernoulliTrafficRatio p q := sub_nonneg.mpr h1.le; positivity
  · exact le_rfl

/-- In the subcritical regime `0 ≤ p < q ≤ 1`, `slottedBernoulliStationary p q` sums to `1`. -/
theorem hasSum_slottedBernoulliStationary {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) : HasSum (slottedBernoulliStationary p q) 1 := by
  obtain ⟨hρ0, hρ1⟩ := slottedBernoulliTrafficRatio_bounds hp0 hpq hq1
  rw [funext (slottedBernoulliStationary_of_subcritical hp0 hpq hq1)]
  have hgeom := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left
    (1 - slottedBernoulliTrafficRatio p q)
  rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hρ1.ne')] at hgeom

/-- In the subcritical regime `0 ≤ p < q ≤ 1`, `∑' n, slottedBernoulliStationary p q n = 1`. -/
theorem tsum_slottedBernoulliStationary {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    (∑' n : ℕ, slottedBernoulliStationary p q n) = 1 :=
  (hasSum_slottedBernoulliStationary hp0 hpq hq1).tsum_eq

/-- Canonical stationary `PMF ℕ` of the subcritical slotted Bernoulli queue (`0 ≤ p < q ≤ 1`). -/
noncomputable def slottedBernoulliStationaryPMF {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (slottedBernoulliStationary p q n),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (slottedBernoulliStationary_nonneg p q)
        (hasSum_slottedBernoulliStationary hp0 hpq hq1).summable,
        tsum_slottedBernoulliStationary hp0 hpq hq1, ENNReal.ofReal_one])⟩

/-- Underlying function of `ProbabilityTheory.slottedBernoulliStationaryPMF`. -/
lemma slottedBernoulliStationaryPMF_def {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    (slottedBernoulliStationaryPMF hp0 hpq hq1 : ℕ → ℝ≥0∞) =
      fun n ↦ ENNReal.ofReal (slottedBernoulliStationary p q n) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.slottedBernoulliStationaryPMF`. -/
@[simp, grind =] lemma slottedBernoulliStationaryPMF_apply {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (n : ℕ) :
    slottedBernoulliStationaryPMF hp0 hpq hq1 n =
      ENNReal.ofReal (slottedBernoulliStationary p q n) := rfl

/-- Canonical stationary `Measure ℕ` of the subcritical slotted Bernoulli queue. -/
noncomputable def slottedBernoulliStationaryMeasure {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) : Measure ℕ :=
  (slottedBernoulliStationaryPMF hp0 hpq hq1).toMeasure

/-- Definitional equation for `ProbabilityTheory.slottedBernoulliStationaryMeasure`. -/
lemma slottedBernoulliStationaryMeasure_def {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    slottedBernoulliStationaryMeasure hp0 hpq hq1 =
      (slottedBernoulliStationaryPMF hp0 hpq hq1).toMeasure := rfl

/-- `slottedBernoulliStationaryMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureSlottedBernoulliStationaryMeasure {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (slottedBernoulliStationaryMeasure hp0 hpq hq1) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Singleton extended-real mass of `ProbabilityTheory.slottedBernoulliStationaryMeasure`. -/
@[simp, grind =] theorem slottedBernoulliStationaryMeasure_apply_singleton {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (n : ℕ) :
    slottedBernoulliStationaryMeasure hp0 hpq hq1 {n} =
      ENNReal.ofReal (slottedBernoulliStationary p q n) := by
  rw [slottedBernoulliStationaryMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    slottedBernoulliStationaryPMF_apply]

/-- Singleton real mass of `ProbabilityTheory.slottedBernoulliStationaryMeasure`. -/
@[simp, grind =] theorem slottedBernoulliStationaryMeasure_real_singleton {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (n : ℕ) :
    (slottedBernoulliStationaryMeasure hp0 hpq hq1).real {n} =
      slottedBernoulliStationary p q n := by
  rw [measureReal_def, slottedBernoulliStationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (slottedBernoulliStationary_nonneg p q n)]

private lemma slottedBernoulliStationary_reversible_zero {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (y : ℕ) :
    slottedBernoulliStationary p q 0 * slottedBernoulliTransition p q 0 y =
      slottedBernoulliStationary p q y * slottedBernoulliTransition p q y 0 := by
  have hden : (1 - p) * q ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  set ρ := slottedBernoulliTrafficRatio p q
  have h_key : ρ * ((1 - p) * q) = p * (1 - q) := div_mul_cancel₀ _ hden
  rw [slottedBernoulliStationary_of_subcritical hp0 hpq hq1 0,
    slottedBernoulliStationary_of_subcritical hp0 hpq hq1 y]
  rcases y with _ | _ | n <;> [rfl; skip; simp]
  rw [slottedBernoulliTransition_zero, slottedBernoulliTransition_succ]
  simp only [one_ne_zero, ↓reduceIte, zero_add, pow_zero, pow_one]
  linear_combination -(1 - ρ) * h_key

/-- Pointwise detailed balance of `slottedBernoulliTransition` and `slottedBernoulliStationary`. -/
theorem slottedBernoulliStationary_mul_transition_comm {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (x y : ℕ) :
    slottedBernoulliStationary p q x * slottedBernoulliTransition p q x y =
      slottedBernoulliStationary p q y * slottedBernoulliTransition p q y x := by
  have hden : (1 - p) * q ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  set ρ := slottedBernoulliTrafficRatio p q
  have h_key : ρ * ((1 - p) * q) = p * (1 - q) := div_mul_cancel₀ _ hden
  rcases x with _ | m
  · exact slottedBernoulliStationary_reversible_zero hp0 hpq hq1 y
  · rcases y with _ | n
    · exact (slottedBernoulliStationary_reversible_zero hp0 hpq hq1 (m + 1)).symm
    · rw [slottedBernoulliStationary_of_subcritical hp0 hpq hq1 (m + 1),
        slottedBernoulliStationary_of_subcritical hp0 hpq hq1 (n + 1)]
      by_cases h1 : n = m
      · subst h1; rfl
      · by_cases h2 : n = m + 1
        · subst h2; simp only [slottedBernoulliTransition_succ, show m + 2 ≠ m by omega,
            show m + 2 ≠ m + 1 by omega, ↓reduceIte]
          rw [pow_succ ρ (m + 1)]; linear_combination -(1 - ρ) * ρ ^ (m + 1) * h_key
        · by_cases h3 : m = n + 1
          · subst h3; simp only [slottedBernoulliTransition_succ, show n + 2 ≠ n by omega,
              show n + 2 ≠ n + 1 by omega, ↓reduceIte]
            rw [pow_succ ρ (n + 1)]; linear_combination (1 - ρ) * ρ ^ (n + 1) * h_key
          · simp [slottedBernoulliTransition_succ, h1, h2, h3, Ne.symm h1,
              show n + 1 ≠ m by omega, show m + 1 ≠ n by omega]

/-- Reversibility (`Kernel.IsReversible`) of `slottedBernoulliKernel` when `(p : ℝ) < (q : ℝ)`. -/
theorem isReversible_slottedBernoulliKernel {p q : unitInterval} (hpq : (p : ℝ) < (q : ℝ)) :
    (slottedBernoulliKernel p q).IsReversible
      (slottedBernoulliStationaryMeasure p.property.1 hpq q.property.2) := by
  rw [slottedBernoulliKernel, slottedBernoulliStationaryMeasure,
    Kernel.isReversible_ofPMF_toMeasure_iff]; intro x y
  simp only [slottedBernoulliStationaryPMF_apply, slottedBernoulliPMF_apply]
  rw [← ENNReal.ofReal_mul (slottedBernoulliStationary_nonneg p q x),
    ← ENNReal.ofReal_mul (slottedBernoulliStationary_nonneg p q y),
    slottedBernoulliStationary_mul_transition_comm p.property.1 hpq q.property.2 x y]

/-- Stationarity (`Kernel.Invariant`) of `slottedBernoulliStationaryMeasure` for `p < q`. -/
theorem invariant_slottedBernoulliKernel {p q : unitInterval} (hpq : (p : ℝ) < (q : ℝ)) :
    (slottedBernoulliKernel p q).Invariant
      (slottedBernoulliStationaryMeasure p.property.1 hpq q.property.2) :=
  (isReversible_slottedBernoulliKernel hpq).invariant

/-- Non-vacuity witness for `Kernel.Invariant` and `Kernel.IsReversible` on `ℕ`. -/
theorem exists_isReversible_and_not_invariant_slottedBernoulliKernel :
    ∃ p q : unitInterval,
      (∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ (slottedBernoulliKernel p q).IsReversible μ ∧
          (slottedBernoulliKernel p q).Invariant μ) ∧
        ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ ¬ (slottedBernoulliKernel p q).IsReversible ν ∧
          ¬ (slottedBernoulliKernel p q).Invariant ν := by
  let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let q : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  refine ⟨p, q, ?_⟩
  have hpq : (p : ℝ) < (q : ℝ) := by change (1 / 4 : ℝ) < 3 / 4; norm_num
  have hnot_inv : ¬ (slottedBernoulliKernel p q).Invariant (Measure.dirac 0) := fun hinv ↦ by
    have h1 := (Kernel.invariant_iff_singleton.mp hinv) 1
    rw [tsum_eq_single 0 fun x hx ↦ by
      rw [Measure.dirac_apply' 0 (measurableSet_singleton x)]; simp [hx]] at h1
    have hd1 : (Measure.dirac 0 : Measure ℕ) {1} = 0 := by
      rw [Measure.dirac_apply' 0 (measurableSet_singleton 1)]; simp
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton 0), hd1, one_mul,
      slottedBernoulliKernel_apply_singleton, ENNReal.ofReal_eq_zero,
      slottedBernoulliTransition_zero] at h1
    simp only [one_ne_zero, ↓reduceIte] at h1
    change (1 / 4 : ℝ) * (1 - 3 / 4) ≤ 0 at h1; norm_num at h1
  exact ⟨⟨slottedBernoulliStationaryMeasure p.property.1 hpq q.property.2, inferInstance,
    isReversible_slottedBernoulliKernel hpq, invariant_slottedBernoulliKernel hpq⟩,
    ⟨Measure.dirac 0, inferInstance, fun hrev ↦ hnot_inv hrev.invariant, hnot_inv⟩⟩

/-- Pointwise stationarity series identity in the subcritical regime `0 ≤ p < q ≤ 1`. -/
theorem tsum_slottedBernoulliStationary_mul_transition {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (y : ℕ) :
    (∑' x : ℕ, slottedBernoulliStationary p q x * slottedBernoulliTransition p q x y) =
      slottedBernoulliStationary p q y := by
  simp_rw [slottedBernoulliStationary_mul_transition_comm hp0 hpq hq1 _ y]
  rw [tsum_mul_left, tsum_slottedBernoulliTransition, mul_one]

/-- Exact `HasSum` formula for the subcritical stationary mean queue length (`0 ≤ p < q ≤ 1`). -/
theorem hasSum_slottedBernoulliStationary_mean {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * slottedBernoulliStationary p q n) (p * (1 - q) / (q - p)) := by
  obtain ⟨hρ0, hρ1⟩ := slottedBernoulliTrafficRatio_bounds hp0 hpq hq1
  set ρ := slottedBernoulliTrafficRatio p q
  have h1p : p < 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hden : (1 - p) * q ≠ 0 := (mul_pos (sub_pos.mpr h1p) hq0).ne'
  have hqp : q - p ≠ 0 := by linarith
  have hgeom : HasSum (fun n : ℕ ↦ (1 - ρ) * ((n : ℝ) * ρ ^ n)) ((1 - ρ) * (ρ / (1 - ρ) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).mul_left (1 - ρ)
  have h_fn : (fun n : ℕ ↦ (1 - ρ) * ((n : ℝ) * ρ ^ n)) =
      fun n : ℕ ↦ (n : ℝ) * slottedBernoulliStationary p q n := by
    ext n; rw [slottedBernoulliStationary_of_subcritical hp0 hpq hq1 n]; ring
  have h_val : (1 - ρ) * (ρ / (1 - ρ) ^ 2) = p * (1 - q) / (q - p) := by
    rw [one_sub_slottedBernoulliTrafficRatio h1p hq0]
    dsimp [ρ, slottedBernoulliTrafficRatio]; field_simp [hden, hqp]
  rwa [h_fn, h_val] at hgeom

/-- Closed-form stationary mean queue length (`0 ≤ p < q ≤ 1`). -/
theorem tsum_slottedBernoulliStationary_mean {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    (∑' n : ℕ, (n : ℝ) * slottedBernoulliStationary p q n) = p * (1 - q) / (q - p) :=
  (hasSum_slottedBernoulliStationary_mean hp0 hpq hq1).tsum_eq

/-- Bochner integral form of the subcritical stationary mean queue length (`0 ≤ p < q ≤ 1`). -/
theorem integral_slottedBernoulliStationaryMeasure_mean {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    ∫ n : ℕ, (n : ℝ) ∂(slottedBernoulliStationaryMeasure hp0 hpq hq1) =
      p * (1 - q) / (q - p) := by
  set μ := slottedBernoulliStationaryMeasure hp0 hpq hq1
  have hsum := hasSum_slottedBernoulliStationary_mean hp0 hpq hq1
  have hint_dirac : Integrable (fun n : ℕ ↦ (n : ℝ))
      (Measure.sum fun n : ℕ ↦ μ {n} • Measure.dirac n) := by
    refine integrable_sum_dirac (fun n ↦ measure_ne_top μ {n}) ?_
    have heq : (fun n : ℕ ↦ (μ {n}).toReal * ‖(n : ℝ)‖) =
        fun n : ℕ ↦ (n : ℝ) * slottedBernoulliStationary p q n := by
      ext n; rw [← measureReal_def, slottedBernoulliStationaryMeasure_real_singleton,
        Real.norm_of_nonneg (Nat.cast_nonneg n), mul_comm]
    rw [heq]; exact hsum.summable
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) μ := by rwa [Measure.sum_smul_dirac μ] at hint_dirac
  rw [integral_countable hint]
  have heq2 : (fun n : ℕ ↦ μ.real {n} • (n : ℝ)) =
      fun n : ℕ ↦ (n : ℝ) * slottedBernoulliStationary p q n := by
    ext n; rw [slottedBernoulliStationaryMeasure_real_singleton, smul_eq_mul, mul_comm]
  rw [heq2, hsum.tsum_eq]
end SlottedBernoulliStationary
end ProbabilityTheory
