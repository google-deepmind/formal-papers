module

public import PaperLib.Probability.MarkovProcess.JumpLyapunov
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Pure-Jump Markov Chain Realization, Path-Shift Disintegration, and Non-Explosion

Canonical pure-jump CTMC path law over `TauCeti.Probability.markovChainLaw` on a countable
discrete state space `S` with finite channels `ι`, jump maps `Δ : ι → S → S`, and rates
`Φ : ι → S → ℝ`.

## Main declarations

* `totalJumpRate`, `jumpStepKernel`, `waitingKernel`, `jumpChainKernel`, `jumpChainLaw`,
  `jumpChainLaw_waiting_gt_real`, `jumpTime`, `jumpCountAt`, `jumpProcess`, `jumpShift`.
* `jumpChainLaw_map_prefix_jumpShift_eq_compProd`, `setLIntegral_jumpShift_disintegration`,
  `setIntegral_jumpShift_disintegration`.
* `jumpChainLaw_jumpTime_le_bound`, `ae_tendsto_jumpTime_nhds_top`, `ae_jumpCountAt_lt_top`,
  `ae_tendsto_jumpTime_nhds_top_of_finite`, `ae_jumpCountAt_lt_top_of_finite`.
* `natExpJumpMap`, `natExpJumpRate`, `ae_not_tendsto_jumpTime_natExp`.

## References

* Quentin Badolle, Ankit Gupta, Mustafa Khammash, *Unbiased Estimation of Second-Order Parameter
  Sensitivities for Stochastic Reaction Networks*, arXiv:2410.11471 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Total Jump Rate, Step Kernel, Waiting Kernel, and Jump Chain Law -/

section TotalJumpRate
variable {S ι : Type*} [Fintype ι]

/-- Total jump rate $\sum_{i \in \iota} \Phi_i(x)$ out of state $x$. -/
def totalJumpRate (Φ : ι → S → ℝ) (x : S) : ℝ := ∑ i : ι, Φ i x

/-- Definitional expansion of `ProbabilityTheory.totalJumpRate`. -/
lemma totalJumpRate_def (Φ : ι → S → ℝ) : totalJumpRate Φ = fun x ↦ ∑ i : ι, Φ i x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.totalJumpRate`. -/
@[simp, grind =]
lemma totalJumpRate_apply (Φ : ι → S → ℝ) (x : S) : totalJumpRate Φ x = ∑ i : ι, Φ i x := rfl

/-- Nonnegativity of `ProbabilityTheory.totalJumpRate` for nonnegative channel rates at $x$. -/
lemma totalJumpRate_nonneg {Φ : ι → S → ℝ} {x : S} (hΦ : ∀ i, 0 ≤ Φ i x) :
    0 ≤ totalJumpRate Φ x := Finset.sum_nonneg fun i _ ↦ hΦ i

/-- For nonnegative rates at $x$, the total jump rate vanishes iff every channel rate vanishes. -/
lemma totalJumpRate_eq_zero_iff {Φ : ι → S → ℝ} {x : S} (hΦ : ∀ i, 0 ≤ Φ i x) :
    totalJumpRate Φ x = 0 ↔ ∀ i, Φ i x = 0 := by
  rw [totalJumpRate_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hΦ i]; simp
end TotalJumpRate

section JumpKernels
variable {S ι : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

/-- Auxiliary `PMF` choosing $\Delta_i(x)$ proportionally to $\max(\Phi_i(x), 0)$ when positive. -/
def jumpStepPMF (Δ : ι → S → S) (Φ : ι → S → ℝ) (x : S) : PMF S :=
  if hpos : 0 < ∑ i : ι, max (Φ i x) 0 then
    (PMF.ofFintype (fun i : ι ↦ ENNReal.ofReal (max (Φ i x) 0 / ∑ j : ι, max (Φ j x) 0)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (le_max_right _ _) hpos.le),
        ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])).map (fun i ↦ Δ i x)
  else PMF.pure x

/-- Discrete post-jump state Markov kernel choosing $\Delta_i(x)$ with probability
$\Phi_i(x) / \sum_j \Phi_j(x)$ when positive, and $\delta_x$ otherwise. -/
def jumpStepKernel (Δ : ι → S → S) (Φ : ι → S → ℝ) : Kernel S S :=
  Kernel.ofPMF (jumpStepPMF Δ Φ)

/-- Definitional expansion of `ProbabilityTheory.jumpStepKernel`. -/
lemma jumpStepKernel_def (Δ : ι → S → S) (Φ : ι → S → ℝ) :
    jumpStepKernel Δ Φ = Kernel.ofPMF (jumpStepPMF Δ Φ) := rfl

instance instIsMarkovKernelJumpStepKernel (Δ : ι → S → S) (Φ : ι → S → ℝ) :
    IsMarkovKernel (jumpStepKernel Δ Φ) := by rw [jumpStepKernel_def]; infer_instance

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma jumpStepPMF_eq_of_nonneg {Δ : ι → S → S} {Φ : ι → S → ℝ} {x : S}
    (hΦ : ∀ i, 0 ≤ Φ i x) :
    jumpStepPMF Δ Φ x = if hpos : 0 < totalJumpRate Φ x then
        (PMF.ofFintype (fun i : ι ↦ ENNReal.ofReal (Φ i x / totalJumpRate Φ x)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hΦ i) hpos.le),
            ← Finset.sum_div, ← totalJumpRate_apply, div_self hpos.ne', ENNReal.ofReal_one])).map
          (fun i ↦ Δ i x)
      else PMF.pure x := by
  have hmax : ∀ i : ι, max (Φ i x) 0 = Φ i x := fun i ↦ max_eq_left (hΦ i)
  have hsum : (∑ i : ι, max (Φ i x) 0) = totalJumpRate Φ x := by simp [hmax]
  by_cases hpos : 0 < totalJumpRate Φ x
  · rw [jumpStepPMF, dite_eq_left_of_eq_true (eq_true (hsum ▸ hpos)),
      dite_eq_left_of_eq_true (eq_true hpos)]
    ext y; simp [PMF.map_apply, hmax, totalJumpRate_apply]
  · rw [jumpStepPMF, dite_eq_right_of_eq_false (eq_false (hsum ▸ hpos)),
      dite_eq_right_of_eq_false (eq_false hpos)]

/-- Singleton probability mass of `ProbabilityTheory.jumpStepKernel` under nonnegative rates. -/
lemma jumpStepKernel_apply_singleton [DecidableEq S] {Δ : ι → S → S} {Φ : ι → S → ℝ} {x : S}
    (hΦ : ∀ i, 0 ≤ Φ i x) (y : S) :
    jumpStepKernel Δ Φ x {y} = if 0 < totalJumpRate Φ x then
        ∑ i : ι, if Δ i x = y then ENNReal.ofReal (Φ i x / totalJumpRate Φ x) else 0
      else (Measure.dirac x) {y} := by
  rw [jumpStepKernel_def, Kernel.ofPMF_apply_singleton, jumpStepPMF_eq_of_nonneg hΦ]
  by_cases hpos : 0 < totalJumpRate Φ x
  · rw [dite_eq_left hpos, ite_eq_left hpos, PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm]
  · rw [dite_eq_right hpos, ite_eq_right hpos, PMF.pure_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hxy : x = y <;> simp [hxy, eq_comm]

/-- Every function on $S$ is integrable against `ProbabilityTheory.jumpStepKernel`. -/
lemma integrable_jumpStepKernel {E : Type*} [NormedAddCommGroup E]
    (Δ : ι → S → S) (Φ : ι → S → ℝ) (f : S → E) (x : S) :
    Integrable f (jumpStepKernel Δ Φ x) := by
  classical
  let s : Finset S := insert x (Finset.univ.image fun i ↦ Δ i x)
  have hs_ae : ∀ᵐ y ∂jumpStepKernel Δ Φ x, y ∈ (s : Set S) := by
    rw [ae_iff]; change jumpStepKernel Δ Φ x (s : Set S)ᶜ = 0
    rw [jumpStepKernel_def, Kernel.ofPMF_apply,
      PMF.toMeasure_apply_eq_zero_iff _ (s.finite_toSet.measurableSet.compl)]
    refine Set.disjoint_compl_right_iff_subset.mpr fun y hy ↦ ?_
    dsimp only [jumpStepPMF] at hy; split_ifs at hy
    · rw [PMF.support_map] at hy; rcases hy with ⟨i, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
      exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  exact Integrable.mono' (integrable_const (s.sup' (Finset.insert_nonempty _ _) fun y ↦ ‖f y‖))
    AEStronglyMeasurable.of_discrete
    (hs_ae.mono fun _ hy ↦ Finset.le_sup' (fun z ↦ ‖f z‖) (Finset.mem_coe.mp hy))

/-- Integral formula for `ProbabilityTheory.jumpStepKernel` under nonnegative rates at $x$. -/
lemma integral_jumpStepKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Δ : ι → S → S} {Φ : ι → S → ℝ} {x : S} (hΦ : ∀ i, 0 ≤ Φ i x)
    (f : S → E) :
    ∫ y, f y ∂jumpStepKernel Δ Φ x = if 0 < totalJumpRate Φ x then
        ∑ i : ι, (Φ i x / totalJumpRate Φ x) • f (Δ i x) else f x := by
  classical
  rw [MeasureTheory.integral_countable (integrable_jumpStepKernel Δ Φ f x)]
  let s : Finset S := insert x (Finset.univ.image fun i ↦ Δ i x)
  have hreal : ∀ y : S, (jumpStepKernel Δ Φ x).real {y} = if 0 < totalJumpRate Φ x then
      ∑ i : ι, if Δ i x = y then Φ i x / totalJumpRate Φ x else 0
    else if x = y then 1 else 0 := fun y ↦ by
    rw [measureReal_def, jumpStepKernel_apply_singleton hΦ]; split_ifs with hpos hxy
    · rw [ENNReal.toReal_sum fun i _ ↦ by split_ifs <;> simp]
      exact Finset.sum_congr rfl fun i _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_ofReal (div_nonneg (hΦ i) hpos.le); simp]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton y), hxy]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton y), hxy]
  rw [tsum_eq_sum (s := s) fun y hy ↦ by
    rw [hreal]; split_ifs with hpos hxy
    · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun (hiy : Δ i x = y) ↦ hy
        (hiy ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        zero_smul]
    · exact absurd hxy fun h ↦ hy (h ▸ Finset.mem_insert_self _ _)
    · simp]
  simp_rw [hreal]; split_ifs
  · simp_rw [Finset.sum_smul, ite_smul, zero_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [eq_comm (a := Δ i x)]
    rw [Finset.sum_ite_eq' s (Δ i x), ite_eq_left (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  · simp_rw [ite_smul, one_smul, zero_smul, eq_comm (a := x)]
    rw [Finset.sum_ite_eq' s x, ite_eq_left (Finset.mem_insert_self x _)]

/-- Generator identity $\lambda(x) \int (f(y) - f(x))\,\mathrm{d}\kappa_{\mathrm{step}}(x, \cdot)
= (L_{\Delta,\Phi} f)(x)$ under nonnegative rates at $x$. -/
lemma totalJumpRate_mul_integral_jumpStepKernel_sub {Δ : ι → S → S} {Φ : ι → S → ℝ} {x : S}
    (hΦ : ∀ i, 0 ≤ Φ i x) (f : S → ℝ) :
    totalJumpRate Φ x * ∫ y, (f y - f x) ∂jumpStepKernel Δ Φ x = jumpOp Δ Φ f x := by
  rw [integral_jumpStepKernel hΦ]; split_ifs with hpos
  · simp only [smul_eq_mul, Finset.mul_sum, jumpOp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hpos.ne']
  · simp [(totalJumpRate_eq_zero_iff hΦ).mp
      (le_antisymm (not_lt.mp hpos) (totalJumpRate_nonneg hΦ))]

/-- Waiting-time Markov kernel on `ℝ≥0∞`: exponential pushed from `ℝ≥0` when
`0 < totalJumpRate Φ x`, and `Measure.dirac ⊤` otherwise. -/
def waitingKernel (Φ : ι → S → ℝ) : Kernel S ℝ≥0∞ :=
  Kernel.ofFunOfCountable fun x ↦ if 0 < totalJumpRate Φ x then
      (TauCeti.Probability.nnrealExpMeasure (totalJumpRate Φ x)).map ((↑) : ℝ≥0 → ℝ≥0∞)
    else Measure.dirac ⊤

/-- Definitional expansion of `ProbabilityTheory.waitingKernel`. -/
lemma waitingKernel_def (Φ : ι → S → ℝ) (x : S) :
    waitingKernel Φ x = if 0 < totalJumpRate Φ x then
        (TauCeti.Probability.nnrealExpMeasure (totalJumpRate Φ x)).map ((↑) : ℝ≥0 → ℝ≥0∞)
      else Measure.dirac ⊤ := rfl

instance instIsMarkovKernelWaitingKernel (Φ : ι → S → ℝ) : IsMarkovKernel (waitingKernel Φ) := by
  refine ⟨fun x ↦ ?_⟩; rw [waitingKernel_def]; split_ifs with hpos
  · have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hpos; infer_instance
  · infer_instance

/-- Evaluation of `ProbabilityTheory.waitingKernel` at a state with positive total jump rate. -/
lemma waitingKernel_apply_pos {Φ : ι → S → ℝ} {x : S} (hr : 0 < totalJumpRate Φ x) :
    waitingKernel Φ x =
      (TauCeti.Probability.nnrealExpMeasure (totalJumpRate Φ x)).map ((↑) : ℝ≥0 → ℝ≥0∞) := by
  rw [waitingKernel_def, ite_eq_left hr]

/-- Exact tail probability of `ProbabilityTheory.waitingKernel` on `Set.Ioi (ENNReal.ofReal s)`
for `0 ≤ s` whenever `0 ≤ totalJumpRate Φ x`. -/
lemma waitingKernel_Ioi {Φ : ι → S → ℝ} {x : S} (hr : 0 ≤ totalJumpRate Φ x) {s : ℝ} (hs : 0 ≤ s) :
    waitingKernel Φ x (Set.Ioi (ENNReal.ofReal s)) =
      ENNReal.ofReal (Real.exp (-totalJumpRate Φ x * s)) := by
  rcases hr.eq_or_lt with hr0 | hrpos
  · rw [waitingKernel_def, ite_eq_right (not_lt.mpr hr0.symm.le),
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem ENNReal.ofReal_lt_top, ← hr0]
    simp
  · rw [waitingKernel_apply_pos hrpos, Measure.map_apply measurable_coe_nnreal_ennreal
      measurableSet_Ioi, TauCeti.Probability.nnrealExpMeasure_def, Measure.map_apply
      measurable_real_toNNReal (measurableSet_Ioi.preimage measurable_coe_nnreal_ennreal),
      show Real.toNNReal ⁻¹' (((↑) : ℝ≥0 → ℝ≥0∞) ⁻¹' Set.Ioi (ENNReal.ofReal s)) = Set.Ioi s from by
        ext u; simp only [Set.mem_preimage, Set.mem_Ioi]
        exact ⟨fun h ↦ lt_of_not_ge fun hus ↦ h.not_ge (ENNReal.ofReal_le_ofReal hus),
          fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt h)).mpr h⟩,
      TauCeti.Probability.measure_Ioi_expMeasure hrpos s, ite_eq_left hs]
    congr 2; ring

/-- Every waiting time drawn from `ProbabilityTheory.waitingKernel` is almost surely positive. -/
lemma waitingKernel_ae_pos (Φ : ι → S → ℝ) (x : S) : ∀ᵐ w ∂waitingKernel Φ x, 0 < w := by
  by_cases hpos : 0 < totalJumpRate Φ x
  · rw [waitingKernel_apply_pos hpos, TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_map measurable_coe_nnreal_ennreal measurable_real_toNNReal, ae_iff]
    change (Measure.map ((↑) ∘ Real.toNNReal) (expMeasure (totalJumpRate Φ x)))
        (Set.Ioi (0 : ℝ≥0∞))ᶜ = 0
    rw [Measure.map_apply (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal)
      measurableSet_Ioi.compl]
    exact measure_mono_null (fun u hu ↦ by
      change ¬ 0 < u; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioi] at hu
      exact fun hupos ↦ hu (by simpa [ENNReal.ofReal_pos] using hupos))
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure (totalJumpRate Φ x)))
  · rw [waitingKernel_def, ite_eq_right hpos]; simp

/-- Coupled one-step Markov transition kernel on `S × ℝ≥0∞`. -/
def jumpChainKernel (Δ : ι → S → S) (Φ : ι → S → ℝ) : Kernel (S × ℝ≥0∞) (S × ℝ≥0∞) :=
  (jumpStepKernel Δ Φ ×ₖ waitingKernel Φ).comap Prod.fst measurable_fst

/-- Definitional expansion of `ProbabilityTheory.jumpChainKernel`. -/
lemma jumpChainKernel_def (Δ : ι → S → S) (Φ : ι → S → ℝ) :
    jumpChainKernel Δ Φ =
      (jumpStepKernel Δ Φ ×ₖ waitingKernel Φ).comap Prod.fst measurable_fst := rfl

instance instIsMarkovKernelJumpChainKernel (Δ : ι → S → S) (Φ : ι → S → ℝ) :
    IsMarkovKernel (jumpChainKernel Δ Φ) := by rw [jumpChainKernel_def]; infer_instance

/-- Row measure of `ProbabilityTheory.jumpChainKernel` at `(x, w)`. -/
@[simp, grind =]
lemma jumpChainKernel_apply (Δ : ι → S → S) (Φ : ι → S → ℝ) (p : S × ℝ≥0∞) :
    jumpChainKernel Δ Φ p = (jumpStepKernel Δ Φ p.1).prod (waitingKernel Φ p.1) := by
  rw [jumpChainKernel_def, Kernel.comap_apply, Kernel.prod_apply]

/-- Canonical pure-jump Markov chain path law on `ℕ → S × ℝ≥0∞` started at `(x₀, 0)`. -/
def jumpChainLaw (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) : Measure (ℕ → S × ℝ≥0∞) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (x₀, 0)) (jumpChainKernel Δ Φ)

/-- Definitional expansion of `ProbabilityTheory.jumpChainLaw`. -/
lemma jumpChainLaw_def (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    jumpChainLaw Δ Φ x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac (x₀, 0)) (jumpChainKernel Δ Φ) := rfl

instance instIsProbabilityMeasureJumpChainLaw (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    IsProbabilityMeasure (jumpChainLaw Δ Φ x₀) := by rw [jumpChainLaw_def]; infer_instance

/-- Measurability of `x₀ ↦ jumpChainLaw Δ Φ x₀`. -/
lemma measurable_jumpChainLaw (Δ : ι → S → S) (Φ : ι → S → ℝ) : Measurable (jumpChainLaw Δ Φ) :=
  (Kernel.measurable_markovChainLaw_dirac (jumpChainKernel Δ Φ)).comp
    (measurable_id.prodMk measurable_const)

/-- The time-zero marginal of `ProbabilityTheory.jumpChainLaw` is `Measure.dirac (x₀, 0)`. -/
@[simp]
lemma jumpChainLaw_eval_zero (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    (jumpChainLaw Δ Φ x₀).map (fun ω ↦ ω 0) = Measure.dirac (x₀, 0) :=
  TauCeti.Probability.markovChainLaw_map_eval_zero _ _

/-- Almost surely under `ProbabilityTheory.jumpChainLaw`, `ω 0 = (x₀, 0)`. -/
lemma jumpChainLaw_ae_eval_zero (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, ω 0 = (x₀, 0) :=
  TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (jumpChainKernel Δ Φ) (x₀, 0)

/-- Step-one marginal of `ProbabilityTheory.jumpChainLaw`. -/
lemma jumpChainLaw_eval_one (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    (jumpChainLaw Δ Φ x₀).map (fun ω ↦ ω 1) =
      (jumpStepKernel Δ Φ x₀).prod (waitingKernel Φ x₀) := by
  rw [jumpChainLaw_def, Measure.markovChainLaw_map_eval, pow_one,
    Measure.dirac_bind (jumpChainKernel Δ Φ).measurable, jumpChainKernel_apply]

/-- Almost surely under `ProbabilityTheory.jumpChainLaw`, every waiting time is positive. -/
lemma jumpChainLaw_ae_waiting_pos (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, ∀ k : ℕ, 0 < (ω (k + 1)).2 := by
  refine ae_all_iff.mpr fun k ↦ ?_; rw [ae_iff]
  have hU : MeasurableSet ((Set.univ : Set S) ×ˢ (Set.Ioi (0 : ℝ≥0∞))ᶜ) :=
    MeasurableSet.univ.prod measurableSet_Ioi.compl
  rw [show {ω : ℕ → S × ℝ≥0∞ | ¬ 0 < (ω (k + 1)).2} =
      (fun ω : ℕ → S × ℝ≥0∞ ↦ ω (k + 1)) ⁻¹' ((Set.univ : Set S) ×ˢ (Set.Ioi (0 : ℝ≥0∞))ᶜ) from
      by ext; simp,
    ← Measure.map_apply (measurable_pi_apply (k + 1)) hU,
    jumpChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
    Measure.bind_apply hU (jumpChainKernel Δ Φ).aemeasurable]
  refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hU)).mpr (ae_of_all _ fun p ↦ ?_)
  dsimp only; rw [jumpChainKernel_apply, Measure.prod_prod]
  have hw0 : waitingKernel Φ p.1 (Set.Ioi (0 : ℝ≥0∞))ᶜ = 0 := by
    have h0 : (Set.Ioi (0 : ℝ≥0∞))ᶜ = {a : ℝ≥0∞ | ¬ 0 < a} := rfl
    rw [h0]; exact ae_iff.mp (waitingKernel_ae_pos Φ p.1)
  rw [hw0, MeasureTheory.measure_univ, mul_zero]; rfl
end JumpKernels

/-- Tail probability `(jumpChainLaw Δ Φ y).real {ω' | ENNReal.ofReal s < (ω' 1).2}` equals
$\exp(-\lambda_0(y) s)$ for `0 ≤ s` whenever `0 ≤ totalJumpRate Φ y`. -/
lemma jumpChainLaw_waiting_gt_real {S ι : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] [Fintype ι] (Δ : ι → S → S) (Φ : ι → S → ℝ) {y : S}
    (hr : 0 ≤ totalJumpRate Φ y) {s : ℝ} (hs : 0 ≤ s) :
    (jumpChainLaw Δ Φ y).real {ω' : ℕ → S × ℝ≥0∞ | ENNReal.ofReal s < (ω' 1).2} =
      Real.exp (-totalJumpRate Φ y * s) := by
  have hm1 : Measurable fun ω' : ℕ → S × ℝ≥0∞ ↦ ω' 1 := measurable_pi_apply 1
  rw [measureReal_def, show {ω' : ℕ → S × ℝ≥0∞ | ENNReal.ofReal s < (ω' 1).2} =
      (fun ω' : ℕ → S × ℝ≥0∞ ↦ ω' 1) ⁻¹' ((Set.univ : Set S) ×ˢ Set.Ioi (ENNReal.ofReal s)) from
      by ext; simp,
    ← Measure.map_apply hm1 (MeasurableSet.univ.prod measurableSet_Ioi),
    jumpChainLaw_eval_one, Measure.prod_prod, measure_univ, one_mul,
    waitingKernel_Ioi hr hs, ENNReal.toReal_ofReal (Real.exp_pos _).le]

section JumpTimesAndProcess
variable {S : Type*}

/-- Cumulative $l$-th jump time $\sigma_l(\omega) = \sum_{k=0}^{l-1} W_{k+1}(\omega)$ in
`ℝ≥0∞`. -/
def jumpTime (ω : ℕ → S × ℝ≥0∞) (l : ℕ) : ℝ≥0∞ := ∑ k ∈ Finset.range l, (ω (k + 1)).2

/-- Definitional expansion of `ProbabilityTheory.jumpTime`. -/
lemma jumpTime_def (ω : ℕ → S × ℝ≥0∞) (l : ℕ) :
    jumpTime ω l = ∑ k ∈ Finset.range l, (ω (k + 1)).2 := rfl

/-- The $0$-th jump time is `0`. -/
@[simp, grind =]
lemma jumpTime_zero (ω : ℕ → S × ℝ≥0∞) : jumpTime ω 0 = 0 := by simp [jumpTime_def]

/-- Successor recurrence for `ProbabilityTheory.jumpTime`. -/
lemma jumpTime_succ (ω : ℕ → S × ℝ≥0∞) (l : ℕ) :
    jumpTime ω (l + 1) = jumpTime ω l + (ω (l + 1)).2 := by
  simp [jumpTime_def, Finset.sum_range_succ]

/-- `ProbabilityTheory.jumpTime` is monotone in the jump index `l`. -/
lemma monotone_jumpTime (ω : ℕ → S × ℝ≥0∞) : Monotone (jumpTime ω) :=
  monotone_nat_of_le_succ fun l ↦ by simp [jumpTime_succ]

/-- Number of jumps occurring in `(0, t]` along a trajectory `ω`, valued in `ℝ≥0∞`. -/
def jumpCountAt (ω : ℕ → S × ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' n : ℕ, if jumpTime ω (n + 1) ≤ (t : ℝ≥0∞) then 1 else 0

/-- Definitional expansion of `ProbabilityTheory.jumpCountAt`. -/
lemma jumpCountAt_def (ω : ℕ → S × ℝ≥0∞) (t : ℝ≥0) :
    jumpCountAt ω t = ∑' n : ℕ, if jumpTime ω (n + 1) ≤ (t : ℝ≥0∞) then 1 else 0 := rfl

private lemma jumpCountAt_eq_sum_range {ω : ℕ → S × ℝ≥0∞} {t : ℝ≥0} {n : ℕ}
    (h : (t : ℝ≥0∞) < jumpTime ω (n + 1)) :
    jumpCountAt ω t = ∑ k ∈ Finset.range n, if jumpTime ω (k + 1) ≤ (t : ℝ≥0∞) then 1 else 0 :=
  (jumpCountAt_def ω t).symm ▸ tsum_eq_sum fun k hk ↦
    ite_eq_right (not_le.2 (h.trans_le (monotone_jumpTime ω (by simpa using hk))))

/-- At least `n` jumps occur by time `t` iff `jumpTime ω n ≤ t`. -/
@[simp]
lemma natCast_le_jumpCountAt_iff {ω : ℕ → S × ℝ≥0∞} {t : ℝ≥0} {n : ℕ} :
    (n : ℝ≥0∞) ≤ jumpCountAt ω t ↔ jumpTime ω n ≤ (t : ℝ≥0∞) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases n with _ | n; · simp
    by_contra! ht
    have hle : jumpCountAt ω t ≤ (n : ℝ≥0∞) := by
      rw [jumpCountAt_eq_sum_range ht]
      exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> simp).trans (by simp)
    have hlt := h.trans hle; rw [Nat.cast_le] at hlt; omega
  · calc (n : ℝ≥0∞) = ∑ k ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
      _ = ∑ k ∈ Finset.range n, if jumpTime ω (k + 1) ≤ (t : ℝ≥0∞) then 1 else 0 :=
        Finset.sum_congr rfl fun k hk ↦
          (ite_eq_left <| (monotone_jumpTime ω (Finset.mem_range.1 hk)).trans h).symm
      _ ≤ jumpCountAt ω t := sum_le_tsum _

/-- Exact characterization of `jumpCountAt ω t = n` as `jumpTime ω n ≤ t < jumpTime ω (n + 1)`.
-/
lemma jumpCountAt_eq_natCast_iff {ω : ℕ → S × ℝ≥0∞} {t : ℝ≥0} {n : ℕ} :
    jumpCountAt ω t = n ↔ jumpTime ω n ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < jumpTime ω (n + 1) := by
  refine ⟨fun h ↦ ⟨natCast_le_jumpCountAt_iff.1 h.ge, not_le.1 fun h' ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have := natCast_le_jumpCountAt_iff.2 h'; rw [h, Nat.cast_le] at this; omega
  · rw [jumpCountAt_eq_sum_range h₂]
    exact (Finset.sum_congr rfl fun k hk ↦
      ite_eq_left <| (monotone_jumpTime ω (Finset.mem_range.1 hk)).trans h₁).trans (by simp)

/-- The jump count at time `t` is finite iff some jump time exceeds `t`. -/
@[simp]
lemma jumpCountAt_lt_top_iff {ω : ℕ → S × ℝ≥0∞} {t : ℝ≥0} :
    jumpCountAt ω t < ⊤ ↔ ∃ n, (t : ℝ≥0∞) < jumpTime ω n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_contra! hall; obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
    exact (natCast_le_jumpCountAt_iff.2 (hall n)).not_gt hn
  · by_contra! htop
    exact (natCast_le_jumpCountAt_iff.1 ((top_unique htop) ▸ le_top :
      ((n : ℕ) : ℝ≥0∞) ≤ jumpCountAt ω t)).not_gt hn

/-- Every finite jump count is a natural number. -/
lemma exists_jumpCountAt_eq_natCast {ω : ℕ → S × ℝ≥0∞} {t : ℝ≥0} (h : jumpCountAt ω t ≠ ⊤) :
    ∃ n : ℕ, jumpCountAt ω t = n := by
  classical
  have hex := jumpCountAt_lt_top_iff.1 (lt_top_iff_ne_top.2 h)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_add_one.2 <| Nat.pos_of_ne_zero fun h0 ↦ by simpa [h0] using Nat.find_spec hex
  exact ⟨m, jumpCountAt_eq_natCast_iff.2 ⟨not_lt.1 (Nat.find_min hex (by omega)),
    by simpa [hm] using Nat.find_spec hex⟩⟩

/-- Non-explosion of jump times to `∞` is equivalent to finiteness of `jumpCountAt` everywhere. -/
lemma tendsto_jumpTime_nhds_top_iff {ω : ℕ → S × ℝ≥0∞} :
    Tendsto (jumpTime ω) atTop (𝓝 ⊤) ↔ ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  refine forall_congr' fun t ↦ ?_; rw [jumpCountAt_lt_top_iff, eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, hN N le_rfl⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, fun m hm ↦ hn.trans_le (monotone_jumpTime ω hm)⟩⟩

/-- Right-continuous piecewise-constant state process evaluated at time `t : ℝ≥0`. -/
def jumpProcess (ω : ℕ → S × ℝ≥0∞) (t : ℝ≥0) : S := (ω ⌊(jumpCountAt ω t).toNNReal⌋₊).1

/-- Definitional expansion of `ProbabilityTheory.jumpProcess`. -/
lemma jumpProcess_def (ω : ℕ → S × ℝ≥0∞) (t : ℝ≥0) :
    jumpProcess ω t = (ω ⌊(jumpCountAt ω t).toNNReal⌋₊).1 := rfl

/-- Piecewise constancy of `jumpProcess`: on `[jumpTime ω l, jumpTime ω (l + 1))`, it is
`(ω l).1`. -/
lemma jumpProcess_eq_of_mem {ω : ℕ → S × ℝ≥0∞} {l : ℕ} {t : ℝ≥0}
    (h₁ : jumpTime ω l ≤ (t : ℝ≥0∞)) (h₂ : (t : ℝ≥0∞) < jumpTime ω (l + 1)) :
    jumpProcess ω t = (ω l).1 := by
  rw [jumpProcess_def, jumpCountAt_eq_natCast_iff.mpr ⟨h₁, h₂⟩]; simp

section Measurability
variable [MeasurableSpace S]

/-- `jumpTime ω l` is measurable with respect to `Filtration.piLE l`. -/
lemma measurable_piLE_jumpTime (l : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l] (fun ω ↦ jumpTime ω l) := by
  simp only [funext (fun ω ↦ jumpTime_def ω l)]
  exact Finset.measurable_fun_sum _ fun k hk ↦
    (measurable_snd.comp (Filtration.adapted_piLE (k + 1))).mono
      (Filtration.piLE.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl

/-- `jumpTime · l` is measurable on path space. -/
@[fun_prop]
lemma measurable_jumpTime (l : ℕ) : Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦ jumpTime ω l) :=
  (measurable_piLE_jumpTime l).mono (Filtration.le _ l) le_rfl

/-- `{ω | jumpTime ω l < T}` is measurable with respect to `Filtration.piLE l`. -/
lemma measurableSet_piLE_jumpTime_lt (l : ℕ) (T : ℝ≥0∞) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l]
      {ω : ℕ → S × ℝ≥0∞ | jumpTime ω l < T} :=
  @measurableSet_lt _ _ _ _ _ (Filtration.piLE l) _ _ _ _ _
    (measurable_piLE_jumpTime l) measurable_const

/-- Joint measurability of `(t, ω) ↦ jumpCountAt ω t` on `ℝ≥0 × (ℕ → S × ℝ≥0∞)`. -/
lemma measurable_uncurry_jumpCountAt :
    Measurable (Function.uncurry fun (t : ℝ≥0) (ω : ℕ → S × ℝ≥0∞) ↦ jumpCountAt ω t) := by
  simp only [Function.uncurry_def, funext₂ (fun t ω ↦ jumpCountAt_def ω t)]
  exact Measurable.tsum fun n ↦ Measurable.ite
    (measurableSet_le ((measurable_jumpTime (n + 1)).comp measurable_snd)
      (measurable_coe_nnreal_ennreal.comp measurable_fst))
    measurable_const measurable_const

/-- Joint measurability of `(t, ω) ↦ jumpProcess ω t` on `ℝ≥0 × (ℕ → S × ℝ≥0∞)`. -/
lemma measurable_uncurry_jumpProcess :
    Measurable (Function.uncurry fun (t : ℝ≥0) (ω : ℕ → S × ℝ≥0∞) ↦ jumpProcess ω t) := by
  let N : ℝ≥0 × (ℕ → S × ℝ≥0∞) → ℕ := fun p ↦ ⌊(jumpCountAt p.2 p.1).toNNReal⌋₊
  have hN : Measurable N :=
    Nat.measurable_floor.comp measurable_uncurry_jumpCountAt.ennreal_toNNReal
  intro s hs
  rw [show (Function.uncurry fun (t : ℝ≥0) (ω : ℕ → S × ℝ≥0∞) ↦ jumpProcess ω t) ⁻¹' s =
      ⋃ n : ℕ, (N ⁻¹' {n} ∩ (fun p : ℝ≥0 × (ℕ → S × ℝ≥0∞) ↦ (p.2 n).1) ⁻¹' s) from by
    ext p; simp [Function.uncurry_def, jumpProcess_def, N]]
  exact MeasurableSet.iUnion fun n ↦ (hN (measurableSet_singleton n)).inter
    ((measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd)) hs)

/-- Measurability of `ω ↦ jumpProcess ω t` for each fixed `t : ℝ≥0`. -/
@[fun_prop]
lemma measurable_jumpProcess (t : ℝ≥0) :
    Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦ jumpProcess ω t) :=
  measurable_uncurry_jumpProcess.comp (measurable_const.prodMk measurable_id)
end Measurability
end JumpTimesAndProcess

/-! ### 2. Exact Path-Shift and Strong Markov Disintegration at Jump `l` -/

section PathShiftStrongMarkov

/-- Shifted jump-chain path from jump index `l`, resetting slot `n = 0` waiting time to `0`. -/
def jumpShift {S : Type*} (l : ℕ) (ω : ℕ → S × ℝ≥0∞) : ℕ → S × ℝ≥0∞ :=
  fun n ↦ ((ω (l + n)).1, if n = 0 then (0 : ℝ≥0∞) else (ω (l + n)).2)

/-- Definitional expansion of `ProbabilityTheory.jumpShift`. -/
lemma jumpShift_def {S : Type*} (l : ℕ) (ω : ℕ → S × ℝ≥0∞) :
    jumpShift l ω = fun n ↦ ((ω (l + n)).1, if n = 0 then (0 : ℝ≥0∞) else (ω (l + n)).2) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.jumpShift`. -/
@[simp, grind =]
lemma jumpShift_apply {S : Type*} (l n : ℕ) (ω : ℕ → S × ℝ≥0∞) :
    jumpShift l ω n = ((ω (l + n)).1, if n = 0 then (0 : ℝ≥0∞) else (ω (l + n)).2) := rfl

/-- At `n = 0`, `ProbabilityTheory.jumpShift` yields `((ω l).1, 0)`. -/
lemma jumpShift_zero {S : Type*} (l : ℕ) (ω : ℕ → S × ℝ≥0∞) :
    jumpShift l ω 0 = ((ω l).1, 0) := by simp

/-- At `n + 1`, `ProbabilityTheory.jumpShift` equals `ω (l + (n + 1))`. -/
lemma jumpShift_succ {S : Type*} (l n : ℕ) (ω : ℕ → S × ℝ≥0∞) :
    jumpShift l ω (n + 1) = ω (l + (n + 1)) := by ext <;> simp

/-- Additivity of `ProbabilityTheory.jumpTime` under `ProbabilityTheory.jumpShift`. -/
lemma jumpTime_add_jumpShift {S : Type*} (ω : ℕ → S × ℝ≥0∞) (l m : ℕ) :
    jumpTime ω (l + m) = jumpTime ω l + jumpTime (jumpShift l ω) m := by
  simp only [jumpTime_def, Finset.sum_range_add, jumpShift_succ]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring_nf)

/-- Measurability of `ProbabilityTheory.jumpShift`. -/
@[fun_prop]
lemma measurable_jumpShift {S : Type*} [MeasurableSpace S] (l : ℕ) :
    Measurable (jumpShift (S := S) l) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => simpa using (measurable_fst.comp (measurable_pi_apply l)).prodMk measurable_const
    | succ n => simpa [jumpShift_succ] using measurable_pi_apply (l + (n + 1))

section Disintegration
variable {S ι : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

private def zeroWait (ω : ℕ → S × ℝ≥0∞) : ℕ → S × ℝ≥0∞ :=
  fun n ↦ ((ω n).1, if n = 0 then (0 : ℝ≥0∞) else (ω n).2)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_zeroWait : Measurable (zeroWait (S := S)) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => exact (measurable_fst.comp (measurable_pi_apply 0)).prodMk measurable_const
    | succ n => simpa [zeroWait] using measurable_pi_apply (n + 1)

private lemma map_zeroWait_markovChainLaw (Δ : ι → S → S) (Φ : ι → S → ℝ) (x : S) (w : ℝ≥0∞) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac (x, w)) (jumpChainKernel Δ Φ)).map
        zeroWait = jumpChainLaw Δ Φ x := by
  set κ := jumpChainKernel Δ Φ; rw [jumpChainLaw_def]
  refine Measure.eq_markovChainLaw _ κ ?_ fun m ↦ ?_
  · have hm0 : Measurable fun p : S × ℝ≥0∞ ↦ (p.1, (0 : ℝ≥0∞)) :=
      measurable_fst.prodMk measurable_const
    rw [Measure.map_map (measurable_pi_apply 0) measurable_zeroWait,
      show ((fun f : ℕ → S × ℝ≥0∞ ↦ f 0) ∘ zeroWait) =
        (fun p : S × ℝ≥0∞ ↦ (p.1, (0 : ℝ≥0∞))) ∘ (· 0) from by ext y <;> simp [zeroWait],
      ← Measure.map_map hm0 (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.map_dirac' hm0]
  · let zwPref : (Fin (m + 1) → S × ℝ≥0∞) → (Fin (m + 1) → S × ℝ≥0∞) :=
      fun u i ↦ if i.val = 0 then ((u i).1, 0) else u i
    have hzwPref : Measurable zwPref := measurable_pi_iff.mpr fun i ↦ by
      dsimp only [zwPref]; split_ifs
      · exact (measurable_fst.comp (measurable_pi_apply i)).prodMk measurable_const
      · exact measurable_pi_apply i
    have hκ : κ.comap (fun u : Fin (m + 1) → S × ℝ≥0∞ ↦ u (Fin.last m)) (measurable_pi_apply _) =
        (κ.comap (fun u : Fin (m + 1) → S × ℝ≥0∞ ↦ u (Fin.last m))
          (measurable_pi_apply _)).comap zwPref hzwPref := by
      ext1 u; simp only [Kernel.comap_apply, κ, jumpChainKernel_def]; congr 1
      dsimp only [zwPref]; split_ifs <;> rfl
    have hm1 : Measurable fun y : ℕ → S × ℝ≥0∞ ↦ ((fun i : Fin (m + 1) ↦ y i.val), y (m + 1)) := by
      fun_prop
    have hm2 : Measurable fun y : ℕ → S × ℝ≥0∞ ↦ fun i : Fin (m + 1) ↦ y i.val := by fun_prop
    rw [Measure.map_map hm1 measurable_zeroWait, Measure.map_map hm2 measurable_zeroWait,
      show ((fun y : ℕ → S × ℝ≥0∞ ↦ ((fun i : Fin (m + 1) ↦ y i.val), y (m + 1))) ∘ zeroWait) =
        Prod.map zwPref id ∘ fun y ↦ ((fun i : Fin (m + 1) ↦ y i.val), y (m + 1)) from
        funext fun y ↦ Prod.ext (funext fun i ↦ by dsimp [zwPref, zeroWait]; split_ifs <;> rfl)
          (by ext <;> simp [zeroWait]),
      show ((fun y : ℕ → S × ℝ≥0∞ ↦ fun i : Fin (m + 1) ↦ y i.val) ∘ zeroWait) =
        zwPref ∘ fun y (i : Fin (m + 1)) ↦ y i.val from
        funext fun y ↦ funext fun i ↦ by
          dsimp [Function.comp_apply, zwPref, zeroWait]; split_ifs <;> rfl,
      ← Measure.map_map (hzwPref.prodMap measurable_id) hm1, ← Measure.map_map hzwPref hm2,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd]
    conv_lhs => rw [hκ]; exact Measure.map_prodMap_compProd_comap _ _ hzwPref

/-- Exact joint law of the length-`(l + 1)` prefix and `jumpShift l ω` under
`ProbabilityTheory.jumpChainLaw`. -/
theorem jumpChainLaw_map_prefix_jumpShift_eq_compProd (Δ : ι → S → S) (Φ : ι → S → ℝ)
    (x₀ : S) (l : ℕ) :
    (jumpChainLaw Δ Φ x₀).map (fun ω ↦ ((fun i : Fin (l + 1) ↦ ω i.val), jumpShift l ω)) =
      ((jumpChainLaw Δ Φ x₀).map fun ω (i : Fin (l + 1)) ↦ ω i.val) ⊗ₘ
        ((Kernel.ofFunOfCountable (jumpChainLaw Δ Φ)).comap
          (fun w : Fin (l + 1) → S × ℝ≥0∞ ↦ (w (Fin.last l)).1)
          (measurable_fst.comp (measurable_pi_apply (Fin.last l)))) := by
  have hm : Measurable fun ω : ℕ → S × ℝ≥0∞ ↦
      ((fun i : Fin (l + 1) ↦ ω i.val), (TauCeti.Probability.shift (S × ℝ≥0∞))^[l] ω) :=
    Measurable.prodMk (by fun_prop) (TauCeti.Probability.measurable_shift_iterate l)
  rw [show (fun ω : ℕ → S × ℝ≥0∞ ↦ ((fun i : Fin (l + 1) ↦ ω i.val), jumpShift l ω)) =
      Prod.map id zeroWait ∘ fun ω ↦ ((fun i : Fin (l + 1) ↦ ω i.val),
        (TauCeti.Probability.shift (S × ℝ≥0∞))^[l] ω) from funext fun ω ↦ by
      ext <;> simp [zeroWait, TauCeti.Probability.shift_iterate_apply, Nat.add_comm],
    ← Measure.map_map (measurable_id.prodMap measurable_zeroWait) hm, jumpChainLaw_def,
    Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd,
    ← Measure.compProd_map measurable_zeroWait]
  congr 1; ext1 w; rw [Kernel.map_apply _ measurable_zeroWait, Kernel.comap_apply,
    Kernel.comap_apply, Kernel.markovChainKernel_apply]
  exact map_zeroWait_markovChainLaw Δ Φ (w (Fin.last l)).1 (w (Fin.last l)).2

private def extendPrefix (l : ℕ) (w : Fin (l + 1) → S × ℝ≥0∞) : ℕ → S × ℝ≥0∞ :=
  fun n ↦ if h : n ≤ l then w ⟨n, Nat.lt_succ_of_le h⟩ else w (Fin.last l)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma prefix_extendPrefix (l : ℕ) (w : Fin (l + 1) → S × ℝ≥0∞) :
    (fun i : Fin (l + 1) ↦ extendPrefix l w i.val) = w := by
  ext i <;> simp [extendPrefix, Nat.lt_succ_iff.mp i.isLt]

omit [Countable S] [MeasurableSingletonClass S] in
private lemma piLE_prod_eq_comap (l : ℕ) :
    (Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l).prod inferInstance = MeasurableSpace.comap
      (Prod.map (fun ω (i : Fin (l + 1)) ↦ ω i.val) (id : (ℕ → S × ℝ≥0∞) → _)) inferInstance := by
  rw [Filtration.piLE_eq_comap_prefix l]
  change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _ = _
  rw [show (inferInstance : MeasurableSpace ((Fin (l + 1) → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞))) =
      MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance from rfl,
    MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp]; rfl

omit [Countable S] [MeasurableSingletonClass S] in
private lemma eq_comp_extendPrefix_of_measurable {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (l : ℕ) {F : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → β}
    (hF : @Measurable _ _ ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l).prod
      (inferInstance : MeasurableSpace (ℕ → S × ℝ≥0∞))) ‹MeasurableSpace β› F)
    (ω ω' : ℕ → S × ℝ≥0∞) :
    F (ω, ω') = F (extendPrefix l (fun i : Fin (l + 1) ↦ ω i.val), ω') := by
  let mQ : MeasurableSpace ((Fin (l + 1) → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞)) := inferInstance
  let fPref : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → (Fin (l + 1) → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) :=
    Prod.map (fun ω (i : Fin (l + 1)) ↦ ω i.val) (id : (ℕ → S × ℝ≥0∞) → _)
  have hF' : @Measurable _ _ (MeasurableSpace.comap fPref mQ) ‹MeasurableSpace β› F := by
    rw [← piLE_prod_eq_comap l]; exact hF
  obtain ⟨U, _, hU⟩ := hF' (measurableSet_singleton (F (ω, ω')))
  have hmem : (ω, ω') ∈ fPref ⁻¹' U := by rw [hU]; exact Set.mem_singleton _
  have hmem' : (extendPrefix l (fun i : Fin (l + 1) ↦ ω i.val), ω') ∈ fPref ⁻¹' U := by
    simpa [fPref, Set.mem_preimage, Prod.map_apply, prefix_extendPrefix] using hmem
  rw [hU] at hmem'; exact hmem'.symm

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_comp_extendPrefix {β : Type*} [MeasurableSpace β] (l : ℕ)
    {F : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → β}
    (hF : @Measurable _ _ ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l).prod
      (inferInstance : MeasurableSpace (ℕ → S × ℝ≥0∞))) ‹MeasurableSpace β› F) :
    Measurable (fun p : (Fin (l + 1) → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) ↦
      F (extendPrefix l p.1, p.2)) := by
  refine hF.comp ?_; rw [piLE_prod_eq_comap l, measurable_iff_comap_le]
  let mP : MeasurableSpace ((Fin (l + 1) → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞)) := inferInstance
  change MeasurableSpace.comap (Prod.map (extendPrefix l) (id : (ℕ → S × ℝ≥0∞) → _))
    (MeasurableSpace.comap (Prod.map (fun ω (i : Fin (l + 1)) ↦ ω i.val)
      (id : (ℕ → S × ℝ≥0∞) → _)) mP) ≤ mP
  rw [MeasurableSpace.comap_comp,
    show Prod.map (fun ω (i : Fin (l + 1)) ↦ ω i.val) (id : (ℕ → S × ℝ≥0∞) → _) ∘
      Prod.map (extendPrefix l) id = id from
      funext fun ⟨w, ω'⟩ ↦ by simp [Prod.map_apply, prefix_extendPrefix], MeasurableSpace.comap_id]

/-- Strong Markov `lintegral` disintegration at jump index `l`. -/
theorem setLIntegral_jumpShift_disintegration (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) (l : ℕ)
    {A : Set (ℕ → S × ℝ≥0∞)}
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l] A)
    {F : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → ℝ≥0∞}
    (hF : @Measurable _ _
      ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l).prod inferInstance) inferInstance F) :
    ∫⁻ ω in A, F (ω, jumpShift l ω) ∂jumpChainLaw Δ Φ x₀ =
      ∫⁻ ω in A, (∫⁻ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω l).1) ∂jumpChainLaw Δ Φ x₀ := by
  rw [Filtration.piLE_eq_comap_prefix] at hA; obtain ⟨B, hB, rfl⟩ := hA
  let P := jumpChainLaw Δ Φ x₀; let pref : (ℕ → S × ℝ≥0∞) → _ := fun ω (i : Fin (l + 1)) ↦ ω i.val
  have hpref : Measurable pref := by fun_prop
  let G := fun p : (Fin (l + 1) → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) ↦ F (extendPrefix l p.1, p.2)
  have hG : Measurable G := measurable_comp_extendPrefix l hF
  let K₀ := Kernel.ofFunOfCountable (jumpChainLaw Δ Φ)
  have : IsMarkovKernel K₀ := ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (jumpChainLaw Δ Φ x))⟩
  let K := K₀.comap (fun w : Fin (l + 1) → S × ℝ≥0∞ ↦ (w (Fin.last l)).1)
    (measurable_fst.comp (measurable_pi_apply (Fin.last l)))
  have hL : ∫⁻ ω in pref ⁻¹' B, F (ω, jumpShift l ω) ∂P =
      ∫⁻ q in B ×ˢ Set.univ, G q ∂(P.map fun ω ↦ (pref ω, jumpShift l ω)) := by
    rw [setLIntegral_map (hB.prod MeasurableSet.univ) hG (hpref.prodMk (measurable_jumpShift l)),
      show (fun ω ↦ (pref ω, jumpShift l ω)) ⁻¹' (B ×ˢ Set.univ) = pref ⁻¹' B from by ext; simp]
    exact setLIntegral_congr_fun (hB.preimage hpref) fun ω _ ↦
      eq_comp_extendPrefix_of_measurable l hF ω (jumpShift l ω)
  have hR : ∫⁻ ω in pref ⁻¹' B, (∫⁻ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω l).1) ∂P =
      ∫⁻ w in B, (∫⁻ ω', G (w, ω') ∂K w) ∂(P.map pref) := by
    rw [setLIntegral_map hB (hG.lintegral_kernel_prod_right' (κ := K)) hpref]
    exact setLIntegral_congr_fun (hB.preimage hpref) fun ω _ ↦
      lintegral_congr fun ω' ↦ eq_comp_extendPrefix_of_measurable l hF ω ω'
  rw [show ((fun ω (i : Fin (l + 1)) ↦ ω i.val) ⁻¹' B) = pref ⁻¹' B from rfl, hL, hR]
  dsimp only [P, pref, K, K₀]; rw [jumpChainLaw_map_prefix_jumpShift_eq_compProd,
    Measure.setLIntegral_compProd hG hB MeasurableSet.univ]; simp [Kernel.comap_apply]

/-- Strong Markov Bochner integral disintegration at jump index `l`. -/
theorem setIntegral_jumpShift_disintegration (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) (l : ℕ)
    {A : Set (ℕ → S × ℝ≥0∞)}
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l] A)
    {F : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → ℝ}
    (hF : @Measurable _ _
      ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) l).prod inferInstance) inferInstance F)
    {M : ℝ} (hFb : ∀ p, |F p| ≤ M) :
    ∫ ω in A, F (ω, jumpShift l ω) ∂jumpChainLaw Δ Φ x₀ =
      ∫ ω in A, (∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω l).1) ∂jumpChainLaw Δ Φ x₀ := by
  rw [Filtration.piLE_eq_comap_prefix] at hA; obtain ⟨B, hB, rfl⟩ := hA
  let P := jumpChainLaw Δ Φ x₀; let pref : (ℕ → S × ℝ≥0∞) → _ := fun ω (i : Fin (l + 1)) ↦ ω i.val
  have hpref : Measurable pref := by fun_prop
  let G := fun p : (Fin (l + 1) → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) ↦ F (extendPrefix l p.1, p.2)
  have hG : Measurable G := measurable_comp_extendPrefix l hF
  let K₀ := Kernel.ofFunOfCountable (jumpChainLaw Δ Φ)
  have : IsMarkovKernel K₀ := ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (jumpChainLaw Δ Φ x))⟩
  let K := K₀.comap (fun w : Fin (l + 1) → S × ℝ≥0∞ ↦ (w (Fin.last l)).1)
    (measurable_fst.comp (measurable_pi_apply (Fin.last l)))
  have hG_int : Integrable G ((P.map pref) ⊗ₘ K) := Integrable.mono' (integrable_const M)
    hG.aestronglyMeasurable (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hFb _))
  have hL : ∫ ω in pref ⁻¹' B, F (ω, jumpShift l ω) ∂P =
      ∫ q in B ×ˢ Set.univ, G q ∂(P.map fun ω ↦ (pref ω, jumpShift l ω)) := by
    rw [setIntegral_map (hB.prod MeasurableSet.univ)
      (by rw [jumpChainLaw_map_prefix_jumpShift_eq_compProd]; exact hG.aestronglyMeasurable)
      (hpref.prodMk (measurable_jumpShift l)).aemeasurable,
      show (fun ω ↦ (pref ω, jumpShift l ω)) ⁻¹' (B ×ˢ Set.univ) = pref ⁻¹' B from by ext; simp]
    exact setIntegral_congr_fun (hB.preimage hpref) fun ω _ ↦
      eq_comp_extendPrefix_of_measurable l hF ω (jumpShift l ω)
  have hR : ∫ ω in pref ⁻¹' B, (∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω l).1) ∂P =
      ∫ w in B, (∫ ω', G (w, ω') ∂K w) ∂(P.map pref) := by
    rw [setIntegral_map hB
      (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable
      hpref.aemeasurable]
    exact setIntegral_congr_fun (hB.preimage hpref) fun ω _ ↦
      integral_congr_ae (ae_of_all _ fun ω' ↦ eq_comp_extendPrefix_of_measurable l hF ω ω')
  rw [show ((fun ω (i : Fin (l + 1)) ↦ ω i.val) ⁻¹' B) = pref ⁻¹' B from rfl, hL, hR]
  dsimp only [P, pref, K, K₀]; rw [jumpChainLaw_map_prefix_jumpShift_eq_compProd,
    Measure.setIntegral_compProd hB MeasurableSet.univ hG_int.integrableOn]
  simp only [Measure.restrict_univ, Kernel.comap_apply]; rfl
end Disintegration
end PathShiftStrongMarkov
/-! ### 3. Uniform Non-Explosion for Bounded Total Rates -/

section UniformNonExplosion
variable {S ι : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

private def expDecay (θ : ℝ) (x : ℝ≥0∞) : ℝ := if x = ⊤ then 0 else Real.exp (-θ * x.toReal)

private lemma expDecay_nonneg (θ : ℝ) (x : ℝ≥0∞) : 0 ≤ expDecay θ x := by
  dsimp only [expDecay]; split_ifs <;> positivity

private lemma expDecay_le_one {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ≥0∞) : expDecay θ x ≤ 1 := by
  dsimp only [expDecay]; split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) ENNReal.toReal_nonneg)

private lemma expDecay_antitone {θ : ℝ} (hθ : 0 ≤ θ) : Antitone (expDecay θ) := fun x y hxy ↦ by
  by_cases hy : y = ⊤ <;> by_cases hx : x = ⊤
  · simp [expDecay, hx, hy]
  · rw [show expDecay θ y = 0 by simp [expDecay, hy]]; exact expDecay_nonneg θ x
  · exact False.elim (hy (top_le_iff.mp (hx ▸ hxy)))
  · dsimp only [expDecay]; rw [ite_eq_right hy, ite_eq_right hx]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (ENNReal.toReal_mono hy hxy) (neg_nonpos.mpr hθ))

private lemma expDecay_add (θ : ℝ) (x y : ℝ≥0∞) :
    expDecay θ (x + y) = expDecay θ x * expDecay θ y := by
  dsimp only [expDecay]; rcases eq_or_ne x ⊤ with rfl | hx; · simp
  rcases eq_or_ne y ⊤ with rfl | hy; · simp
  simp [hx, hy, ENNReal.add_ne_top.mpr ⟨hx, hy⟩, ENNReal.toReal_add hx hy, mul_add, Real.exp_add]

private lemma measurable_expDecay (θ : ℝ) : Measurable (expDecay θ) :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    ((measurable_const.mul ENNReal.measurable_toReal).exp)

private lemma integral_expDecay_waitingKernel {Φ : ι → S → ℝ} {Λ θ : ℝ}
    (hΛ : 0 ≤ Λ) (hbound : ∀ x, totalJumpRate Φ x ≤ Λ) (hθ : 0 < θ) (x : S) :
    ∫ w, expDecay θ w ∂waitingKernel Φ x ≤ Λ / (Λ + θ) := by
  by_cases hr : 0 < totalJumpRate Φ x
  · rw [waitingKernel_apply_pos hr, TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_map measurable_coe_nnreal_ennreal measurable_real_toNNReal,
      integral_map (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal).aemeasurable
        (measurable_expDecay θ).aestronglyMeasurable,
      show ∫ u : ℝ, expDecay θ ((ENNReal.ofNNReal ∘ Real.toNNReal) u)
          ∂expMeasure (totalJumpRate Φ x) =
        ∫ u : ℝ, Real.exp (-θ * u) ∂expMeasure (totalJumpRate Φ x) from
        integral_congr_ae ((TauCeti.Probability.ae_pos_expMeasure (totalJumpRate Φ x)).mono
          fun u hu ↦ by
            dsimp only [Function.comp_apply, expDecay]
            rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.coe_toReal, Real.coe_toNNReal u hu.le]),
      show ∫ u : ℝ, Real.exp (-θ * u) ∂expMeasure (totalJumpRate Φ x) =
        totalJumpRate Φ x / (totalJumpRate Φ x + θ) from by
        simpa [mgf, sub_neg_eq_add] using
          TauCeti.Probability.mgf_id_expMeasure hr (t := -θ) (by linarith),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hbound x]
  · rw [waitingKernel_def, ite_eq_right hr,
      integral_dirac' _ ⊤ (measurable_expDecay θ).stronglyMeasurable]
    simpa [expDecay] using div_nonneg hΛ (by positivity)

private lemma integral_expDecay_jumpTime_le (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S)
    {Λ θ : ℝ} (hΛ : 0 ≤ Λ) (hbound : ∀ x, totalJumpRate Φ x ≤ Λ) (hθ : 0 < θ) (n : ℕ) :
    ∫ ω, expDecay θ (jumpTime ω n) ∂jumpChainLaw Δ Φ x₀ ≤ (Λ / (Λ + θ)) ^ n := by
  let P := jumpChainLaw Δ Φ x₀
  induction n with
  | zero => simp [expDecay]
  | succ n ih =>
    let F : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) → ℝ :=
      fun p ↦ expDecay θ (jumpTime p.1 n) * expDecay θ (p.2 1).2
    have h1 : Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦ ω 1) := measurable_pi_apply 1
    have hw1 : Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦ expDecay θ (ω 1).2) :=
      (measurable_expDecay θ).comp (measurable_snd.comp h1)
    have hF1 : @Measurable _ _
        ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) n).prod MeasurableSpace.pi) inferInstance
        fun p : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) ↦ expDecay θ (jumpTime p.1 n) :=
      ((measurable_expDecay θ).comp (measurable_piLE_jumpTime n)).comp
        (@measurable_fst (ℕ → S × ℝ≥0∞) (ℕ → S × ℝ≥0∞)
          (Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) n) MeasurableSpace.pi)
    have hF2 : @Measurable _ _
        ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) n).prod MeasurableSpace.pi) inferInstance
        fun p : (ℕ → S × ℝ≥0∞) × (ℕ → S × ℝ≥0∞) ↦ expDecay θ (p.2 1).2 :=
      hw1.comp (@measurable_snd (ℕ → S × ℝ≥0∞) (ℕ → S × ℝ≥0∞)
        (Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) n) MeasurableSpace.pi)
    have hF_meas : @Measurable _ _
        ((Filtration.piLE (X := fun _ : ℕ ↦ S × ℝ≥0∞) n).prod MeasurableSpace.pi) inferInstance F :=
      hF1.mul hF2
    have hF_bdd : ∀ p, |F p| ≤ 1 := fun p ↦ (abs_of_nonneg (mul_nonneg (expDecay_nonneg θ _)
      (expDecay_nonneg θ _))).symm ▸ (mul_le_mul (expDecay_le_one hθ.le _)
      (expDecay_le_one hθ.le _) (expDecay_nonneg θ _) zero_le_one).trans_eq (one_mul 1)
    have hdis := setIntegral_jumpShift_disintegration Δ Φ x₀ n MeasurableSet.univ hF_meas hF_bdd
    simp only [Measure.restrict_univ] at hdis
    have hinner : ∀ ω, ∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω n).1 ≤
        expDecay θ (jumpTime ω n) * (Λ / (Λ + θ)) := fun ω ↦ by
      have hconst : ∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω n).1 =
          expDecay θ (jumpTime ω n) * ∫ ω', expDecay θ (ω' 1).2 ∂jumpChainLaw Δ Φ (ω n).1 := by
        dsimp only [F]; exact integral_const_mul _ _
      have hm_wait : ∫ ω', expDecay θ (ω' 1).2 ∂jumpChainLaw Δ Φ (ω n).1 =
          ∫ w, expDecay θ w ∂waitingKernel Φ (ω n).1 := by
        let mP : MeasurableSpace (ℕ → S × ℝ≥0∞) := MeasurableSpace.pi
        have h1m : @Measurable (ℕ → S × ℝ≥0∞) (S × ℝ≥0∞) mP inferInstance
            fun ω' ↦ ω' 1 := measurable_pi_apply 1
        have hmap := @integral_map (ℕ → S × ℝ≥0∞) ℝ _ _ mP (jumpChainLaw Δ Φ (ω n).1)
          (S × ℝ≥0∞) inferInstance (fun ω' ↦ ω' 1) h1m.aemeasurable
          (fun p : S × ℝ≥0∞ ↦ expDecay θ p.2)
          ((measurable_expDecay θ).comp measurable_snd).aestronglyMeasurable
        rw [← hmap, jumpChainLaw_eval_one, integral_fun_snd (f := expDecay θ),
          probReal_univ, one_smul]
      rw [hconst, hm_wait]
      exact mul_le_mul_of_nonneg_left (integral_expDecay_waitingKernel hΛ hbound hθ (ω n).1)
        (expDecay_nonneg θ _)
    have hLHS_int : Integrable (fun ω ↦ ∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω n).1) P := by
      have hm_inner : Measurable fun ω : ℕ → S × ℝ≥0∞ ↦
          ∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω n).1 := by
        have hF_pi : Measurable F :=
          hF_meas.mono (MeasurableSpace.prod_mono (Filtration.le _ n) le_rfl) le_rfl
        have hk0 : Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦ (ω n).1) :=
          measurable_fst.comp (measurable_pi_apply n)
        let K₀ := Kernel.ofFunOfCountable (jumpChainLaw Δ Φ)
        have : IsMarkovKernel K₀ :=
          ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (jumpChainLaw Δ Φ x))⟩
        exact (hF_pi.stronglyMeasurable.integral_kernel_prod_right'
          (κ := K₀.comap _ hk0)).measurable
      refine Integrable.mono' (integrable_const 1) hm_inner.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (abs_integral_le_integral_abs.trans
          ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
            (ae_of_all _ fun _ ↦ hF_bdd _)).trans (by simp))))
    have hRHS_int : Integrable (fun ω ↦ expDecay θ (jumpTime ω n) * (Λ / (Λ + θ))) P :=
      (Integrable.mono' (integrable_const 1) ((measurable_expDecay θ).comp
        (measurable_jumpTime n)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          change ‖expDecay θ (jumpTime ω n)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (expDecay_nonneg θ _)]
          exact expDecay_le_one hθ.le _)).mul_const _
    calc ∫ ω, expDecay θ (jumpTime ω (n + 1)) ∂P
        = ∫ ω, ∫ ω', F (ω, ω') ∂jumpChainLaw Δ Φ (ω n).1 ∂P :=
          (congrArg (integral P) (funext fun ω ↦ by rw [jumpTime_succ, expDecay_add]; rfl)).trans
            hdis
      _ ≤ ∫ ω, expDecay θ (jumpTime ω n) * (Λ / (Λ + θ)) ∂P :=
          integral_mono hLHS_int hRHS_int hinner
      _ ≤ (Λ / (Λ + θ)) ^ (n + 1) := by
          rw [integral_mul_const, pow_succ]
          exact mul_le_mul_of_nonneg_right ih (div_nonneg hΛ (by positivity))

/-- Quantitative exponential tail bound for the $n$-th jump time under uniformly bounded total
jump rates: $P(\sigma_n \le T) \le e^{\theta T} (\Lambda / (\Lambda + \theta))^n$. -/
theorem jumpChainLaw_jumpTime_le_bound (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S)
    {Λ θ : ℝ} (hΛ : 0 ≤ Λ) (hbound : ∀ x, totalJumpRate Φ x ≤ Λ) (hθ : 0 < θ)
    (n : ℕ) (T : ℝ≥0) :
    (jumpChainLaw Δ Φ x₀).real {ω : ℕ → S × ℝ≥0∞ | jumpTime ω n ≤ (T : ℝ≥0∞)} ≤
      Real.exp (θ * (T : ℝ)) * (Λ / (Λ + θ)) ^ n := by
  let P := jumpChainLaw Δ Φ x₀; let E : Set (ℕ → S × ℝ≥0∞) := {ω | jumpTime ω n ≤ (T : ℝ≥0∞)}
  have hphi_int : Integrable (fun ω ↦ expDecay θ (jumpTime ω n)) P := Integrable.mono'
    (integrable_const 1) ((measurable_expDecay θ).comp (measurable_jumpTime n)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le
      (by rw [abs_of_nonneg (expDecay_nonneg θ _)]; exact expDecay_le_one hθ.le _))
  have hmarkov : Real.exp (-θ * (T : ℝ)) * P.real E ≤ ∫ ω, expDecay θ (jumpTime ω n) ∂P := calc
    Real.exp (-θ * (T : ℝ)) * P.real E = ∫ _ in E, Real.exp (-θ * (T : ℝ)) ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in E, expDecay θ (jumpTime ω n) ∂P := setIntegral_mono_on integrableOn_const
        hphi_int.integrableOn (measurableSet_le (measurable_jumpTime n) measurable_const)
        fun ω hω ↦ by simpa [expDecay] using expDecay_antitone hθ.le hω
    _ ≤ ∫ ω, expDecay θ (jumpTime ω n) ∂P :=
        setIntegral_le_integral hphi_int (ae_of_all _ fun _ ↦ expDecay_nonneg θ _)
  calc P.real E = Real.exp (θ * (T : ℝ)) * (Real.exp (-θ * (T : ℝ)) * P.real E) := by
        rw [← mul_assoc, ← Real.exp_add, show θ * (T : ℝ) + -θ * (T : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (θ * (T : ℝ)) * (Λ / (Λ + θ)) ^ n := mul_le_mul_of_nonneg_left
        (hmarkov.trans (integral_expDecay_jumpTime_le Δ Φ x₀ hΛ hbound hθ n)) (Real.exp_pos _).le

/-- Almost-sure non-explosion of jump times to `∞` when total jump rates are uniformly bounded. -/
theorem ae_tendsto_jumpTime_nhds_top (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S)
    {Λ : ℝ} (hbound : ∀ x, totalJumpRate Φ x ≤ Λ) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, Tendsto (jumpTime ω) atTop (𝓝 ⊤) := by
  let P := jumpChainLaw Δ Φ x₀; let Λ' : ℝ := max Λ 1
  have hΛ' : 0 < Λ' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (M : ℝ≥0∞) < jumpTime ω n := fun M ↦ by
    let E : ℕ → Set (ℕ → S × ℝ≥0∞) := fun n ↦ {ω | jumpTime ω n ≤ ((M : ℝ≥0) : ℝ≥0∞)}
    let g : ℕ → ℝ := fun n ↦ Real.exp (1 * (M : ℝ)) * (Λ' / (Λ' + 1)) ^ n
    have hg_sum : Summable g := (summable_geometric_of_lt_one (div_nonneg hΛ'.le (by positivity))
      ((div_lt_one (by positivity)).mpr (by linarith))).mul_left (Real.exp (1 * (M : ℝ)))
    have hsum_enn : ∑' n : ℕ, P (E n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp [g]; positivity) hg_sum]
        exact ENNReal.ofReal_ne_top) (tsum_le_tsum fun n ↦ ?_)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (jumpChainLaw_jumpTime_le_bound Δ Φ x₀ hΛ'.le
        (fun x ↦ (hbound x).trans (le_max_left _ _)) one_pos n (M : ℝ≥0))
    have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := ae_iff.mpr (by
      simpa using measure_limsup_atTop_eq_zero hsum_enn)
    filter_upwards [hae] with ω hω
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
    exact hω.mono fun n hn ↦ by simpa [E, not_le] using hn
  exact (ae_all_iff.mpr hM).mono fun _ hω ↦ ENNReal.tendsto_nhds_top hω

/-- Almost-sure finiteness of `ProbabilityTheory.jumpCountAt` at all times when rates are bounded.
-/
theorem ae_jumpCountAt_lt_top (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S)
    {Λ : ℝ} (hbound : ∀ x, totalJumpRate Φ x ≤ Λ) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ :=
  (ae_tendsto_jumpTime_nhds_top Δ Φ x₀ hbound).mono fun _ h ↦ tendsto_jumpTime_nhds_top_iff.mp h
end UniformNonExplosion

section FiniteNonExplosion
variable {S ι : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S] [Fintype ι]

/-- On a finite state space, jump times diverge to `∞` almost surely. -/
theorem ae_tendsto_jumpTime_nhds_top_of_finite (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, Tendsto (jumpTime ω) atTop (𝓝 ⊤) := by
  cases nonempty_fintype S
  exact ae_tendsto_jumpTime_nhds_top Δ Φ x₀ (Λ := ∑ x : S, max (totalJumpRate Φ x) 0) fun x ↦
    (le_max_left _ _).trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ x))

/-- On a finite state space, jump counts are finite at all times almost surely. -/
theorem ae_jumpCountAt_lt_top_of_finite (Δ : ι → S → S) (Φ : ι → S → ℝ) (x₀ : S) :
    ∀ᵐ ω ∂jumpChainLaw Δ Φ x₀, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ := by
  cases nonempty_fintype S
  exact ae_jumpCountAt_lt_top Δ Φ x₀ (Λ := ∑ x : S, max (totalJumpRate Φ x) 0) fun x ↦
    (le_max_left _ _).trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ x))
end FiniteNonExplosion

/-! ### 4. Explosion Sharpness Witness -/

section Witnesses
/-- Unbounded-rate shift jump map `n ↦ n + 1` on `ℕ`. -/
def natExpJumpMap (_ : Unit) (n : ℕ) : ℕ := n + 1

/-- Superlinear exponential jump rates `n ↦ 2 ^ n` on `ℕ`. -/
def natExpJumpRate (_ : Unit) (n : ℕ) : ℝ := (2 : ℝ) ^ n

/-- Sharpness witness for uniform non-explosion: when rates grow as `2 ^ n` on `ℕ`, jump times
fail to diverge to `∞` almost surely. -/
theorem ae_not_tendsto_jumpTime_natExp :
    ∀ᵐ ω ∂jumpChainLaw natExpJumpMap natExpJumpRate 0, ¬ Tendsto (jumpTime ω) atTop (𝓝 ⊤) := by
  let P := jumpChainLaw natExpJumpMap natExpJumpRate 0
  have hstate : ∀ n : ℕ, ∀ᵐ ω ∂P, (ω n).1 = n := fun n ↦ by
    induction n with
    | zero =>
      filter_upwards [jumpChainLaw_ae_eval_zero natExpJumpMap natExpJumpRate 0] with ω h0
      simp [h0]
    | succ n ih =>
      rw [ae_iff]
      have hm_set : MeasurableSet {q : (ℕ × ℝ≥0∞) × (ℕ × ℝ≥0∞) | q.2.1 ≠ n + 1} :=
        (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).compl
      rw [show {ω : ℕ → ℕ × ℝ≥0∞ | ¬ (ω (n + 1)).1 = n + 1} =
          (fun ω : ℕ → ℕ × ℝ≥0∞ ↦ (ω n, ω (n + 1))) ⁻¹' {q | q.2.1 ≠ n + 1} from rfl,
        ← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hm_set,
        show P = jumpChainLaw natExpJumpMap natExpJumpRate 0 from rfl,
        jumpChainLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
        Measure.compProd_apply hm_set]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm_set)).mpr ?_
      filter_upwards [(ae_iff.mpr (by
        rw [Measure.map_apply (measurable_pi_apply n)
          (measurableSet_eq_fun measurable_fst measurable_const).compl]
        exact ae_iff.mp ih))] with p hp
      have hdir : jumpStepKernel natExpJumpMap natExpJumpRate n = Measure.dirac (n + 1) := by
        refine Measure.ext_of_singleton fun k ↦ ?_
        have hpos : 0 < totalJumpRate natExpJumpRate n := by
          simp [totalJumpRate_apply, natExpJumpRate]
        rw [jumpStepKernel_apply_singleton (fun _ ↦ by dsimp [natExpJumpRate]; positivity),
          ite_eq_left hpos, Fintype.sum_unique, Measure.dirac_apply' _ (measurableSet_singleton k),
          show totalJumpRate natExpJumpRate n = (2 : ℝ) ^ n from by
            simp [totalJumpRate_apply, natExpJumpRate],
          show natExpJumpRate default n = (2 : ℝ) ^ n from rfl,
          div_self (by positivity), ENNReal.ofReal_one]
        by_cases hk : n + 1 = k <;> simp [natExpJumpMap, hk]
      rw [show Prod.mk p ⁻¹' {q : (ℕ × ℝ≥0∞) × (ℕ × ℝ≥0∞) | q.2.1 ≠ n + 1} =
          ({n + 1}ᶜ : Set ℕ) ×ˢ Set.univ from by ext; simp,
        jumpChainKernel_apply, hp, hdir, Measure.prod_prod]; simp
  have hwait : ∀ n : ℕ, ∫⁻ ω, (ω (n + 1)).2 ∂P = (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    have hmap := lintegral_map (μ := P)
      (f := fun q : (ℕ × ℝ≥0∞) × (ℕ × ℝ≥0∞) ↦ q.2.2)
      (g := fun ω : ℕ → ℕ × ℝ≥0∞ ↦ (ω n, ω (n + 1))) (measurable_snd.comp measurable_snd)
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
    rw [← hmap, show P = jumpChainLaw natExpJumpMap natExpJumpRate 0 from rfl,
      jumpChainLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.lintegral_compProd (f := fun q : (ℕ × ℝ≥0∞) × (ℕ × ℝ≥0∞) ↦ q.2.2)
        (measurable_snd.comp measurable_snd)]
    have hwait_ae : (fun p : ℕ × ℝ≥0∞ ↦ ∫⁻ q : ℕ × ℝ≥0∞, (p, q).2.2
        ∂jumpChainKernel natExpJumpMap natExpJumpRate p) =ᵐ[Measure.map (fun x : ℕ → ℕ × ℝ≥0∞ ↦ x n)
          (TauCeti.Probability.markovChainLaw (Measure.dirac (0, 0))
            (jumpChainKernel natExpJumpMap natExpJumpRate))]
        fun _ ↦ (2⁻¹ : ℝ≥0∞) ^ n := by
      have hmn : ∀ᵐ p ∂Measure.map (fun x : ℕ → ℕ × ℝ≥0∞ ↦ x n)
          (TauCeti.Probability.markovChainLaw (Measure.dirac (0, 0))
            (jumpChainKernel natExpJumpMap natExpJumpRate)), p.1 = n := by
        rw [ae_iff, Measure.map_apply (measurable_pi_apply n)
          (measurableSet_eq_fun measurable_fst measurable_const).compl]
        exact ae_iff.mp (hstate n)
      filter_upwards [hmn] with p hp
      have hr : 0 < totalJumpRate natExpJumpRate n := by simp [totalJumpRate_apply, natExpJumpRate]
      rw [jumpChainKernel_apply, hp, lintegral_prod_symm _ measurable_snd.aemeasurable,
        show (fun y : ℝ≥0∞ ↦ ∫⁻ x : ℕ, (x, y).2 ∂jumpStepKernel natExpJumpMap natExpJumpRate n) =
          fun y : ℝ≥0∞ ↦ y from funext fun y ↦ by simp,
        waitingKernel_apply_pos hr,
        lintegral_map (f := fun y : ℝ≥0∞ ↦ y) measurable_id measurable_coe_nnreal_ennreal,
        TauCeti.Probability.nnrealExpMeasure_def,
        lintegral_map (f := fun u : ℝ≥0 ↦ (u : ℝ≥0∞)) measurable_coe_nnreal_ennreal
          measurable_real_toNNReal,
        show totalJumpRate natExpJumpRate n = (2 : ℝ) ^ n from by
          simp [totalJumpRate_apply, natExpJumpRate],
        show (∫⁻ u : ℝ, ((u.toNNReal : ℝ≥0) : ℝ≥0∞) ∂expMeasure ((2 : ℝ) ^ n)) =
            ∫⁻ u : ℝ, ENNReal.ofReal u ∂expMeasure ((2 : ℝ) ^ n) from
          lintegral_congr_ae ((TauCeti.Probability.ae_pos_expMeasure ((2 : ℝ) ^ n)).mono
            fun u hu ↦ by
              dsimp only; rw [ENNReal.ofReal_eq_coe_nnreal, Real.toNNReal_of_nonneg hu.le])]
      have hid := TauCeti.Probability.integral_id_expMeasure (r := (2 : ℝ) ^ n) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((TauCeti.Probability.integrable_pow_expMeasure (r := (2 : ℝ) ^ n)
            (by positivity) 1).congr (ae_of_all _ fun x ↦ pow_one x))
          ((TauCeti.Probability.ae_pos_expMeasure ((2 : ℝ) ^ n)).mono fun _ h ↦ h.le),
        hid, show ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ)⁻¹) ^ n from (inv_pow (2 : ℝ) n).symm,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [lintegral_congr_ae hwait_ae, lintegral_const,
      Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  have hm_w : ∀ n : ℕ, AEMeasurable (fun ω : ℕ → ℕ × ℝ≥0∞ ↦ (ω (n + 1)).2) P := fun n ↦
    (measurable_snd.comp (measurable_pi_apply (n + 1))).aemeasurable
  have htsum : ∫⁻ ω, (∑' n : ℕ, (ω (n + 1)).2) ∂P < ⊤ := by
    rw [lintegral_tsum hm_w]
    simp_rw [hwait]; rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num)
  filter_upwards [ae_lt_top
    (Measurable.tsum fun n ↦ measurable_snd.comp (measurable_pi_apply (n + 1))) htsum.ne] with
    ω hω htend
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hω.ne
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_top_iff_nat.mp htend M)
  exact (hM.trans (hN N le_rfl)).not_ge (jumpTime_def ω N ▸ sum_le_tsum _)

end Witnesses

end ProbabilityTheory

end
