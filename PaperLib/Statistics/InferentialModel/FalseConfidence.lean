module

public import PaperLib.Statistics.InferentialModel.Calibration
public import PaperLib.Statistics.InferentialModel.Efficiency
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.StochasticOrder.Basic
import TauCeti.Probability.StochasticOrder.Conditional
import TauCeti.Probability.StochasticOrder.Coupling
import TauCeti.Probability.StochasticOrder.Density
import TauCeti.Probability.StochasticOrder.Dispersive
import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Probability.StochasticOrder.Integral
import TauCeti.Probability.StochasticOrder.LikelihoodRatio
import TauCeti.Probability.StochasticOrder.Mixture
import TauCeti.Probability.StochasticOrder.Sequential
import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.StochasticOrder.WeakLimit

/-!
# False Confidence, Strict Stochastic Dominance, and Consonant Contour Immunity

This module develops the frequentist validity and false-confidence theory of general
lower-probability inferential models, precise additive probability inferential models, and maxitive
possibility (consonant contour) inferential models following Balch, Martin, and Ferson:

1. **False confidence and calibrated lower-probability inferential models**:
   `ProbabilityTheory.HasFalseConfidenceAt` and `ProbabilityTheory.HasFalseConfidence` formalize the
   existence of false assertions $H \not\ni \theta$ receiving high post-data lower probability
   $\underline{\Pi}_X(H) \ge 1 - \alpha$ with sampling probability strictly exceeding $\alpha$,
   paired with frequentist calibration `ProbabilityTheory.IsCalibratedLowerProbIM`, its supremum
   characterization over $H^c$, its equivalence with `ProbabilityTheory.IsCalibratedIM` on
   random-set belief functions, and immunity of calibrated models to false confidence.
2. **Strict first-order stochastic dominance and uniform-dominance false confidence**:
   `ProbabilityTheory.StrictStochasticallyLt` strengthens `ProbabilityTheory.StochasticallyLe` by a
   strict upper-tail inequality $\mu([z, \infty)) < \nu([z, \infty))$, characterized on real
   probability laws by both `StochasticallyLe μ ν ∧ μ ≠ ν` and reversed cumulative distribution
   function separation `StochasticallyLe μ ν ∧ ∃ z, cdf ν z < cdf μ z`, and implies false confidence
   whenever the sampling distribution of $\underline{\Pi}_X(H)$ at $\theta \notin H$ strictly
   dominates `TauCeti.Probability.uniformMeasure 0 1`.
3. **False Confidence Theorem for precise probability inferential models**:
   for any family of probability measures $x \mapsto Q_x$ assigning zero mass to $\{\theta\}$
   $P_X(\theta)$-almost everywhere, the singleton complement $\{\theta\}^c$ has sampling exceedance
   probability $1$ at every level $\alpha \in (0, 1)$, and on any metric space (or pseudometric
   space with null zero-radius ball) there exists $r > 0$ such that the closed-ball complement
   $(\overline{B}_r(\theta))^c$ suffers from false confidence at $\theta$, specialized in particular
   to Markov kernels (`ProbabilityTheory.Kernel.exists_pos_hasFalseConfidenceAt_compl_closedBall`).
4. **Maxitive possibility and consonant contour inferential models**:
   `ProbabilityTheory.contourPlausibility` and `ProbabilityTheory.contourBelief` construct
   union-maxitive possibility and intersection-minitive necessity capacities from a plausibility
   contour $\pi$, and `ProbabilityTheory.isCalibratedLowerProbIM_contourBelief` proves frequentist
   calibration and universal immunity to false confidence whenever
   $P_X(\theta)(\{x \mid \pi_x(\theta) \le \alpha\}) \le \alpha$.

## Main declarations

- `ProbabilityTheory.HasFalseConfidenceAt`, `ProbabilityTheory.HasFalseConfidence`,
  `ProbabilityTheory.IsCalibratedLowerProbIM`, `ProbabilityTheory.isCalibratedLowerProbIM_iff_sSup`,
  `ProbabilityTheory.isCalibratedLowerProbIM_belief_iff_isCalibratedIM`: false confidence at a false
  parameter, unqualified false confidence, calibrated lower-probability inferential models, supremum
  characterization, and belief calibration equivalence.
- `ProbabilityTheory.IsCalibratedLowerProbIM.not_hasFalseConfidenceAt`,
  `ProbabilityTheory.IsCalibratedLowerProbIM.not_hasFalseConfidence`,
  `ProbabilityTheory.IsCalibratedIM.not_hasFalseConfidenceAt_belief`,
  `ProbabilityTheory.IsCalibratedIM.not_hasFalseConfidence_belief`: immunity of calibrated
  lower-probability and random-set inferential models to false confidence.
- `ProbabilityTheory.StrictStochasticallyLt`,
  `ProbabilityTheory.strictStochasticallyLt_iff_stochasticallyLe_and_ne`,
  `ProbabilityTheory.strictStochasticallyLt_iff_stochasticallyLe_and_exists_cdf_lt`,
  `ProbabilityTheory.alpha_lt_measureReal_ge_of_cdf_lt`,
  `ProbabilityTheory.hasFalseConfidenceAt_of_strictStochasticallyLt_uniform`: strict first-order
  stochastic dominance and false confidence from strict dominance over $\mathrm{Unif}(0, 1)$.
- `ProbabilityTheory.measureReal_compl_singleton_ge_eq_one_of_ae_singleton_eq_zero`,
  `ProbabilityTheory.hasFalseConfidenceAt_compl_singleton_of_ae_singleton_eq_zero`,
  `ProbabilityTheory.hasFalseConfidenceAt_compl_singleton_of_nullSingletonClass`,
  `ProbabilityTheory.exists_pos_hasFalseConfidenceAt_compl_closedBall`,
  `ProbabilityTheory.Kernel.exists_pos_hasFalseConfidenceAt_compl_closedBall`: singleton-complement
  and positive-radius closed-ball-complement False Confidence Theorems for precise probability
  inferential models and Markov kernels.
- `ProbabilityTheory.contourPlausibility`, `ProbabilityTheory.contourPlausibility_union`,
  `ProbabilityTheory.contourBelief`, `ProbabilityTheory.contourBelief_inter`,
  `ProbabilityTheory.isCalibratedLowerProbIM_contourBelief`,
  `ProbabilityTheory.not_hasFalseConfidence_contourBelief`: maxitive contour plausibility, minitive
  consonant belief, frequentist validity, and false-confidence immunity.

## Source correspondence

- — `ProbabilityTheory.HasFalseConfidenceAt`,
  `ProbabilityTheory.hasFalseConfidenceAt_iff`, `ProbabilityTheory.HasFalseConfidence`,
  `ProbabilityTheory.hasFalseConfidence_iff`, `ProbabilityTheory.IsCalibratedLowerProbIM`,
  `ProbabilityTheory.isCalibratedLowerProbIM_iff`
- —
  `ProbabilityTheory.HasFalseConfidenceAt.mono_lowerProb`,
  `ProbabilityTheory.HasFalseConfidence.mono_lowerProb`,
  `ProbabilityTheory.IsCalibratedLowerProbIM.anti_lowerProb`,
  `ProbabilityTheory.isCalibratedLowerProbIM_iff_sSup`,
  `ProbabilityTheory.isCalibratedLowerProbIM_belief_iff_isCalibratedIM`,
  `ProbabilityTheory.IsCalibratedLowerProbIM.not_hasFalseConfidenceAt`,
  `ProbabilityTheory.IsCalibratedLowerProbIM.not_hasFalseConfidence`,
  `ProbabilityTheory.IsCalibratedIM.not_hasFalseConfidenceAt_belief`,
  `ProbabilityTheory.IsCalibratedIM.not_hasFalseConfidence_belief`
- —
  `ProbabilityTheory.StrictStochasticallyLt`, `ProbabilityTheory.StrictStochasticallyLt.irrefl`,
  `ProbabilityTheory.StrictStochasticallyLt.trans_stochasticallyLe`,
  `ProbabilityTheory.StochasticallyLe.trans_strictStochasticallyLt`,
  `ProbabilityTheory.StrictStochasticallyLt.trans`,
  `ProbabilityTheory.strictStochasticallyLt_iff_stochasticallyLe_and_ne`,
  `ProbabilityTheory.alpha_lt_measureReal_ge_of_cdf_lt`,
  `ProbabilityTheory.hasFalseConfidenceAt_of_strictStochasticallyLt_uniform`
- —
  `ProbabilityTheory.measureReal_compl_singleton_ge_eq_one_of_ae_singleton_eq_zero`,
  `ProbabilityTheory.hasFalseConfidenceAt_compl_singleton_of_ae_singleton_eq_zero`,
  `ProbabilityTheory.measureReal_compl_singleton_ge_eq_one_of_nullSingletonClass`,
  `ProbabilityTheory.hasFalseConfidenceAt_compl_singleton_of_nullSingletonClass`,
  `ProbabilityTheory.exists_pos_measureReal_compl_closedBall_gt_of_ae_closedBall_zero`,
  `ProbabilityTheory.exists_pos_hasFalseConfidenceAt_compl_closedBall_of_ae_closedBall_zero`,
  `ProbabilityTheory.exists_pos_measureReal_compl_closedBall_gt`,
  `ProbabilityTheory.exists_pos_hasFalseConfidenceAt_compl_closedBall`,
  `ProbabilityTheory.Kernel.measurableSet_compl_closedBall_ge`,
  `ProbabilityTheory.Kernel.exists_pos_measureReal_compl_closedBall_gt`,
  `ProbabilityTheory.Kernel.exists_pos_hasFalseConfidenceAt_compl_closedBall`
- — `ProbabilityTheory.contourPlausibility`,
  `ProbabilityTheory.contourBelief`
- — `ProbabilityTheory.contourPlausibility_empty`,
  `ProbabilityTheory.contourPlausibility_singleton`, `ProbabilityTheory.le_contourPlausibility`,
  `ProbabilityTheory.contourPlausibility_mono`, `ProbabilityTheory.contourPlausibility_union`,
  `ProbabilityTheory.contourBelief_univ`, `ProbabilityTheory.contourBelief_mono`,
  `ProbabilityTheory.contourBelief_inter`,
  `ProbabilityTheory.isCalibratedLowerProbIM_contourBelief`,
  `ProbabilityTheory.not_hasFalseConfidence_contourBelief`

## References

* Ryan Martin, *Which statistical hypotheses are afflicted with false confidence?*,
  arXiv:2404.16228 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

section FalseConfidenceAndValidity

open MeasureTheory Set

/-- An assertion $H \subseteq \mathrm{Param}$ has false confidence at a parameter value
$\theta \in \mathrm{Param}$ under a parametric family of sampling measures $P_X$ and a
lower-probability inferential model $\underline{\Pi}$ (`lowerProb`) if $\theta \notin H$ and there
exists $\alpha \in (0, 1)$ such that the sampling probability of
$\{x \mid 1 - \alpha \le \underline{\Pi}_x(H)\}$ under $P_X(\theta)$ strictly exceeds $\alpha$. -/
def HasFalseConfidenceAt {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (lowerProb : Sample → Set Param → ℝ)
    (H : Set Param) (θ : Param) : Prop :=
  θ ∉ H ∧ ∃ α ∈ Ioo (0 : ℝ) 1, α < (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H}

/-- Definitional unfolding of `ProbabilityTheory.HasFalseConfidenceAt`. -/
lemma hasFalseConfidenceAt_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (lowerProb : Sample → Set Param → ℝ)
    (H : Set Param) (θ : Param) :
    HasFalseConfidenceAt P_X lowerProb H θ =
      (θ ∉ H ∧ ∃ α ∈ Ioo (0 : ℝ) 1, α < (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H}) := rfl

/-- Characterization of `ProbabilityTheory.HasFalseConfidenceAt` by non-membership $\theta \notin H$
and existence of a violated error threshold $\alpha \in (0, 1)$. -/
@[simp, grind =] lemma hasFalseConfidenceAt_iff {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ}
    {H : Set Param} {θ : Param} :
    HasFalseConfidenceAt P_X lowerProb H θ ↔
      θ ∉ H ∧ ∃ α ∈ Ioo (0 : ℝ) 1, α < (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H} :=
  Iff.rfl

/-- If $H$ has false confidence at $\theta$, then $\theta \notin H$. -/
lemma HasFalseConfidenceAt.notMem {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ}
    {H : Set Param} {θ : Param} (h : HasFalseConfidenceAt P_X lowerProb H θ) :
    θ ∉ H := h.1

/-- If $H$ has false confidence at $\theta$, there exists $\alpha \in (0, 1)$ with
$\alpha < (P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le \underline{\Pi}_x(H)\})$. -/
lemma HasFalseConfidenceAt.exists_alpha {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ}
    {H : Set Param} {θ : Param} (h : HasFalseConfidenceAt P_X lowerProb H θ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, α < (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H} := h.2

/-- Monotonicity of `HasFalseConfidenceAt` in the lower-probability assignment under a finite
sampling measure $P_X(\theta)$. -/
theorem HasFalseConfidenceAt.mono_lowerProb {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb₁ lowerProb₂ : Sample → Set Param → ℝ}
    {H : Set Param} {θ : Param} [IsFiniteMeasure (P_X θ)]
    (h : HasFalseConfidenceAt P_X lowerProb₁ H θ)
    (hle : ∀ x, lowerProb₁ x H ≤ lowerProb₂ x H) :
    HasFalseConfidenceAt P_X lowerProb₂ H θ := by
  obtain ⟨hθ, α, hα, hgt⟩ := h
  refine ⟨hθ, α, hα, hgt.trans_le (measureReal_mono fun x hx ↦ ?_)⟩
  exact mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (hle x))

/-- An assertion $H \subseteq \mathrm{Param}$ has false confidence under $P_X$ and `lowerProb` if
there exists some parameter $\theta \in \mathrm{Param}$ at which $H$ has false confidence. -/
def HasFalseConfidence {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (lowerProb : Sample → Set Param → ℝ)
    (H : Set Param) : Prop :=
  ∃ θ, HasFalseConfidenceAt P_X lowerProb H θ

/-- Definitional unfolding of `ProbabilityTheory.HasFalseConfidence`. -/
lemma hasFalseConfidence_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (lowerProb : Sample → Set Param → ℝ)
    (H : Set Param) :
    HasFalseConfidence P_X lowerProb H = ∃ θ, HasFalseConfidenceAt P_X lowerProb H θ := rfl

/-- Existential characterization of `ProbabilityTheory.HasFalseConfidence`. -/
@[simp, grind =] lemma hasFalseConfidence_iff {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ} {H : Set Param} :
    HasFalseConfidence P_X lowerProb H ↔ ∃ θ, HasFalseConfidenceAt P_X lowerProb H θ := Iff.rfl

/-- False confidence at a specific parameter $\theta$ witnesses `HasFalseConfidence`. -/
lemma HasFalseConfidenceAt.hasFalseConfidence {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ}
    {H : Set Param} {θ : Param} (h : HasFalseConfidenceAt P_X lowerProb H θ) :
    HasFalseConfidence P_X lowerProb H :=
  ⟨θ, h⟩

/-- Monotonicity of `HasFalseConfidence` in the lower-probability assignment when all sampling
measures $P_X(\theta)$ are finite. -/
theorem HasFalseConfidence.mono_lowerProb {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb₁ lowerProb₂ : Sample → Set Param → ℝ}
    {H : Set Param} [∀ θ, IsFiniteMeasure (P_X θ)]
    (h : HasFalseConfidence P_X lowerProb₁ H) (hle : ∀ x, lowerProb₁ x H ≤ lowerProb₂ x H) :
    HasFalseConfidence P_X lowerProb₂ H :=
  let ⟨θ, hθ⟩ := h
  ⟨θ, hθ.mono_lowerProb hle⟩

/-- A lower-probability inferential model `lowerProb` is frequentist-calibrated (valid) with
respect to a sampling family $P_X$ if for every assertion $H \subseteq \mathrm{Param}$, every
significance level $\alpha \in (0, 1)$, and every false parameter $\theta \notin H$,
$(P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le \underline{\Pi}_x(H)\}) \le \alpha$. -/
def IsCalibratedLowerProbIM {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (lowerProb : Sample → Set Param → ℝ) : Prop :=
  ∀ (H : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1, ∀ θ ∉ H,
    (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H} ≤ α

/-- Definitional unfolding of `ProbabilityTheory.IsCalibratedLowerProbIM`. -/
lemma isCalibratedLowerProbIM_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (lowerProb : Sample → Set Param → ℝ) :
    IsCalibratedLowerProbIM P_X lowerProb =
      ∀ (H : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1, ∀ θ ∉ H,
        (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H} ≤ α := rfl

/-- Characterization of `ProbabilityTheory.IsCalibratedLowerProbIM` by false-assertion tail bounds
across all assertions, significance levels, and false parameters. -/
@[simp, grind =] lemma isCalibratedLowerProbIM_iff {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ} :
    IsCalibratedLowerProbIM P_X lowerProb ↔
      ∀ (H : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1, ∀ θ ∉ H,
        (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H} ≤ α := Iff.rfl

/-- Antitone preservation of `IsCalibratedLowerProbIM` under pointwise dominance of lower
probabilities when all sampling measures are finite. -/
theorem IsCalibratedLowerProbIM.anti_lowerProb {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {lowerProb₁ lowerProb₂ : Sample → Set Param → ℝ}
    [∀ θ, IsFiniteMeasure (P_X θ)]
    (h : IsCalibratedLowerProbIM P_X lowerProb₂)
    (hle : ∀ x H, lowerProb₁ x H ≤ lowerProb₂ x H) :
    IsCalibratedLowerProbIM P_X lowerProb₁ :=
  fun H α hα θ hθ ↦
    (measureReal_mono fun x hx ↦
      mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (hle x H))).trans (h H α hα θ hθ)

/-- Under probability sampling measures $P_X(\theta)$, `IsCalibratedLowerProbIM` is equivalent to
the uniform supremum condition
$\sup_{\theta \in H^c} (P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le \underline{\Pi}_x(H)\})
\le \alpha$ for all $H \subseteq \mathrm{Param}$ and $\alpha \in (0, 1)$. -/
theorem isCalibratedLowerProbIM_iff_sSup {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} [∀ θ, IsProbabilityMeasure (P_X θ)]
    {lowerProb : Sample → Set Param → ℝ} :
    IsCalibratedLowerProbIM P_X lowerProb ↔
      ∀ (H : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1,
        sSup ((fun θ ↦ (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H}) '' Hᶜ) ≤ α := by
  rw [isCalibratedLowerProbIM_iff]
  refine forall_congr' fun H ↦ forall₂_congr fun α hα ↦ ?_
  let f : Param → ℝ := fun θ ↦ (P_X θ).real {x : Sample | 1 - α ≤ lowerProb x H}
  have hbdd : BddAbove (f '' Hᶜ) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  rcases Hᶜ.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, image_empty, Real.sSup_empty, compl_empty_iff.mp hempty]
    simp [hα.1.le]
  · rw [csSup_le_iff hbdd (hne.image f)]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_compl_iff]
    exact Iff.rfl

/-- Equivalence between `IsCalibratedLowerProbIM` applied to the predictive-random-set belief
assignment $(x, H) \mapsto \mathrm{bel}_x(H; \mathcal{S})$ and `IsCalibratedIM`. -/
theorem isCalibratedLowerProbIM_belief_iff_isCalibratedIM {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] {P_X : Param → Measure Sample}
    {P_Ω : Measure Ω} {Θ : Sample → Aux → Set Param} {S : PredictiveRandomSet Ω Aux} :
    IsCalibratedLowerProbIM P_X (fun x H ↦ belief P_Ω Θ S H x) ↔ IsCalibratedIM P_X P_Ω Θ S := by
  simp

/-- **Immunity of Calibrated Lower-Probability IMs to Pointwise False Confidence**: a calibrated
lower-probability inferential model never exhibits false confidence at any parameter $\theta$. -/
theorem IsCalibratedLowerProbIM.not_hasFalseConfidenceAt {Sample Param : Type*}
    [MeasurableSpace Sample] {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ}
    (h : IsCalibratedLowerProbIM P_X lowerProb) (H : Set Param) (θ : Param) :
    ¬ HasFalseConfidenceAt P_X lowerProb H θ := by
  rintro ⟨hθ, α, hα, hgt⟩
  exact not_lt_of_ge (h H α hα θ hθ) hgt

/-- **Immunity of Calibrated Lower-Probability IMs to False Confidence**: no assertion $H$ has
false confidence under a calibrated lower-probability inferential model. -/
theorem IsCalibratedLowerProbIM.not_hasFalseConfidence {Sample Param : Type*}
    [MeasurableSpace Sample] {P_X : Param → Measure Sample} {lowerProb : Sample → Set Param → ℝ}
    (h : IsCalibratedLowerProbIM P_X lowerProb) (H : Set Param) :
    ¬ HasFalseConfidence P_X lowerProb H := by
  rintro ⟨θ, hfc⟩
  exact h.not_hasFalseConfidenceAt H θ hfc

/-- **Immunity of Calibrated Random-Set Belief Functions to Pointwise False Confidence**: the
belief function of a frequentist-calibrated Inferential Model never has false confidence at any
parameter $\theta$. -/
theorem IsCalibratedIM.not_hasFalseConfidenceAt_belief {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] {P_X : Param → Measure Sample}
    {P_Ω : Measure Ω} {Θ : Sample → Aux → Set Param} {S : PredictiveRandomSet Ω Aux}
    [h : IsCalibratedIM P_X P_Ω Θ S] (H : Set Param) (θ : Param) :
    ¬ HasFalseConfidenceAt P_X (fun x A ↦ belief P_Ω Θ S A x) H θ :=
  (isCalibratedLowerProbIM_belief_iff_isCalibratedIM.mpr h).not_hasFalseConfidenceAt H θ

/-- **Immunity of Calibrated Random-Set Belief Functions to False Confidence**: no assertion $H$
has false confidence under the belief function of a frequentist-calibrated Inferential Model. -/
theorem IsCalibratedIM.not_hasFalseConfidence_belief {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] {P_X : Param → Measure Sample}
    {P_Ω : Measure Ω} {Θ : Sample → Aux → Set Param} {S : PredictiveRandomSet Ω Aux}
    [h : IsCalibratedIM P_X P_Ω Θ S] (H : Set Param) :
    ¬ HasFalseConfidence P_X (fun x A ↦ belief P_Ω Θ S A x) H :=
  (isCalibratedLowerProbIM_belief_iff_isCalibratedIM.mpr h).not_hasFalseConfidence H

/-- There exist probability sampling measures, a `[0, 1]`-valued lower-probability assignment, a
nonempty assertion, and a parameter on `Fin 2` exhibiting `HasFalseConfidenceAt`. -/
theorem exists_hasFalseConfidenceAt :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (lowerProb : Fin 2 → Set (Fin 2) → ℝ)
      (H : Set (Fin 2)) (θ : Fin 2),
      (∀ vartheta, IsProbabilityMeasure (P_X vartheta)) ∧
        (∀ x A, lowerProb x A ∈ Icc (0 : ℝ) 1) ∧ H.Nonempty ∧
          HasFalseConfidenceAt P_X lowerProb H θ := by
  refine ⟨fun θ ↦ Measure.dirac θ, fun _ _ ↦ 1, {1}, 0, fun _ ↦ inferInstance,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ⟨1, rfl⟩,
    by decide, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have huniv : {x : Fin 2 | (1 : ℝ) - 1 / 2 ≤ 1} = univ := eq_univ_of_forall fun _ ↦ by norm_num
  rw [huniv, probReal_univ]
  norm_num

/-- There exist probability sampling measures and a `[0, 1]`-valued lower-probability assignment on
`Fin 2` that is frequentist-calibrated (`IsCalibratedLowerProbIM`). -/
theorem exists_isCalibratedLowerProbIM :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (lowerProb : Fin 2 → Set (Fin 2) → ℝ),
      (∀ θ, IsProbabilityMeasure (P_X θ)) ∧ (∀ x A, lowerProb x A ∈ Icc (0 : ℝ) 1) ∧
        IsCalibratedLowerProbIM P_X lowerProb := by
  obtain ⟨P_X, P_Ω, Θ, S, hP, hPΩ, hcal⟩ := exists_isCalibratedIM
  exact ⟨P_X, fun x H ↦ belief P_Ω Θ S H x, hP,
    fun x A ↦ ⟨belief_nonneg P_Ω Θ S A x, belief_le_one P_Ω Θ S A x⟩,
    isCalibratedLowerProbIM_belief_iff_isCalibratedIM.mpr hcal⟩

end FalseConfidenceAndValidity

section StrictStochasticDominance

open MeasureTheory Set

/-- A real measure $\nu$ strictly first-order stochastically dominates $\mu$ if $\nu$ first-order
stochastically dominates $\mu$ (`StochasticallyLe μ ν`) and there exists a threshold
$z \in \mathbb{R}$ at which $\mu([z, \infty)) < \nu([z, \infty))$. -/
def StrictStochasticallyLt (μ ν : Measure ℝ) : Prop :=
  StochasticallyLe μ ν ∧ ∃ z : ℝ, μ (Ici z) < ν (Ici z)

/-- Definitional unfolding of `ProbabilityTheory.StrictStochasticallyLt`. -/
lemma strictStochasticallyLt_def (μ ν : Measure ℝ) :
    StrictStochasticallyLt μ ν = (StochasticallyLe μ ν ∧ ∃ z : ℝ, μ (Ici z) < ν (Ici z)) := rfl

/-- Characterization of `ProbabilityTheory.StrictStochasticallyLt` by `StochasticallyLe` and a
strict upper-tail measure inequality. -/
@[simp, grind =] lemma strictStochasticallyLt_iff {μ ν : Measure ℝ} :
    StrictStochasticallyLt μ ν ↔ StochasticallyLe μ ν ∧ ∃ z : ℝ, μ (Ici z) < ν (Ici z) := Iff.rfl

/-- Weak first-order stochastic dominance extracted from `StrictStochasticallyLt`. -/
lemma StrictStochasticallyLt.stochasticallyLe {μ ν : Measure ℝ}
    (h : StrictStochasticallyLt μ ν) : StochasticallyLe μ ν := h.1

/-- Strict upper-tail separation witness extracted from `StrictStochasticallyLt`. -/
lemma StrictStochasticallyLt.exists_measure_Ici_lt {μ ν : Measure ℝ}
    (h : StrictStochasticallyLt μ ν) : ∃ z : ℝ, μ (Ici z) < ν (Ici z) := h.2

/-- Strict first-order stochastic dominance is irreflexive on all real measures. -/
lemma StrictStochasticallyLt.irrefl (μ : Measure ℝ) : ¬ StrictStochasticallyLt μ μ := by
  rintro ⟨_, z, hz⟩
  exact lt_irrefl _ hz

/-- Mixed right-transitivity of `StrictStochasticallyLt` with `StochasticallyLe` on arbitrary real
measures. -/
theorem StrictStochasticallyLt.trans_stochasticallyLe {μ ν ρ : Measure ℝ}
    (h₁ : StrictStochasticallyLt μ ν) (h₂ : StochasticallyLe ν ρ) :
    StrictStochasticallyLt μ ρ :=
  ⟨h₁.1.trans h₂, let ⟨z, hz⟩ := h₁.2; ⟨z, lt_of_lt_of_le hz (h₂ z)⟩⟩

/-- Mixed left-transitivity of `StochasticallyLe` with `StrictStochasticallyLt` on arbitrary real
measures. -/
theorem StochasticallyLe.trans_strictStochasticallyLt {μ ν ρ : Measure ℝ}
    (h₁ : StochasticallyLe μ ν) (h₂ : StrictStochasticallyLt ν ρ) :
    StrictStochasticallyLt μ ρ :=
  ⟨h₁.trans h₂.1, let ⟨z, hz⟩ := h₂.2; ⟨z, lt_of_le_of_lt (h₁ z) hz⟩⟩

/-- Transitivity of `StrictStochasticallyLt` on arbitrary real measures. -/
theorem StrictStochasticallyLt.trans {μ ν ρ : Measure ℝ}
    (h₁ : StrictStochasticallyLt μ ν) (h₂ : StrictStochasticallyLt ν ρ) :
    StrictStochasticallyLt μ ρ :=
  h₁.trans_stochasticallyLe h₂.1

/-- Asymmetry of `StrictStochasticallyLt` on arbitrary real measures. -/
theorem StrictStochasticallyLt.asymm {μ ν : Measure ℝ}
    (h : StrictStochasticallyLt μ ν) : ¬ StrictStochasticallyLt ν μ :=
  fun h' ↦ StrictStochasticallyLt.irrefl μ (h.trans h')

/-- On real probability measures, `StrictStochasticallyLt μ ν` holds if and only if
`StochasticallyLe μ ν` and $\mu \ne \nu$. -/
theorem strictStochasticallyLt_iff_stochasticallyLe_and_ne {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StrictStochasticallyLt μ ν ↔ StochasticallyLe μ ν ∧ μ ≠ ν := by
  refine ⟨fun ⟨hle, z, hz⟩ ↦ ⟨hle, fun heq ↦ lt_irrefl _ (heq ▸ hz)⟩, fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩⟩
  by_contra hnot
  push Not at hnot
  have hνμ : StochasticallyLe ν μ := hnot
  exact hne (Measure.eq_of_cdf_le_cdf_le μ ν hle.cdf_le hνμ.cdf_le)

/-- On real probability measures, `StrictStochasticallyLt μ ν` holds if and only if
`StochasticallyLe μ ν` and there exists $z \in \mathbb{R}$ with $\mathrm{cdf}\,\nu(z) <
\mathrm{cdf}\,\mu(z)$. -/
theorem strictStochasticallyLt_iff_stochasticallyLe_and_exists_cdf_lt {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StrictStochasticallyLt μ ν ↔ StochasticallyLe μ ν ∧ ∃ z : ℝ, cdf ν z < cdf μ z := by
  rw [strictStochasticallyLt_iff_stochasticallyLe_and_ne]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩, fun ⟨hle, z, hz⟩ ↦ ⟨hle, fun heq ↦ lt_irrefl _ (heq ▸ hz)⟩⟩
  by_contra hnot
  push Not at hnot
  exact hne (Measure.eq_of_cdf_le_cdf_le μ ν hle.cdf_le hnot)

/-- Strict `cdf` separation witness extracted from `StrictStochasticallyLt` on real probability
measures. -/
lemma StrictStochasticallyLt.exists_cdf_lt {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : StrictStochasticallyLt μ ν) : ∃ z : ℝ, cdf ν z < cdf μ z :=
  (strictStochasticallyLt_iff_stochasticallyLe_and_exists_cdf_lt.mp h).2

/-- If the cumulative distribution function of an almost-everywhere measurable random variable $Y$
under a probability measure $P$ satisfies $\mathrm{cdf}(P \circ Y^{-1})(1 - \alpha) < 1 - \alpha$,
then the closed upper-tail probability $P^{\mathrm{r}}(\{\omega \mid 1 - \alpha \le Y(\omega)\})$
strictly exceeds $\alpha$. -/
theorem alpha_lt_measureReal_ge_of_cdf_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {α : ℝ} (hcdf : cdf (P.map Y) (1 - α) < 1 - α) :
    α < P.real {ω : Ω | 1 - α ≤ Y ω} := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hlt : α < (P.map Y).real (Ioi (1 - α)) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    linarith
  rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi] at hlt
  exact hlt.trans_le (measureReal_mono fun _ hω ↦ le_of_lt hω)

/-- **Uniform-Dominance False Confidence Theorem**: if $\theta \notin H$, $P_X(\theta)$ is a
probability measure, $x \mapsto \underline{\Pi}_x(H)$ is $P_X(\theta)$-almost everywhere
measurable, and its pushforward law strictly first-order stochastically dominates
$\mathrm{Unif}(0, 1)$, then $H$ has false confidence at $\theta$. -/
theorem hasFalseConfidenceAt_of_strictStochasticallyLt_uniform {Sample Param : Type*}
    [MeasurableSpace Sample] {P_X : Param → Measure Sample}
    {lowerProb : Sample → Set Param → ℝ} {H : Set Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] (hθ : θ ∉ H)
    (hmeas : AEMeasurable (fun x ↦ lowerProb x H) (P_X θ))
    (hdom : StrictStochasticallyLt (TauCeti.Probability.uniformMeasure 0 1)
      ((P_X θ).map fun x ↦ lowerProb x H)) :
    HasFalseConfidenceAt P_X lowerProb H θ := by
  let ν : Measure ℝ := (P_X θ).map fun x ↦ lowerProb x H
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas).mpr inferInstance
  obtain ⟨z, hz⟩ := hdom.exists_cdf_lt
  have hz_pos : 0 < z := by
    by_contra hle
    have hcdf0 : cdf (TauCeti.Probability.uniformMeasure 0 1) z = 0 := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_left (not_lt.mp hle)]
    exact not_lt_of_ge (cdf_nonneg ν z) (hcdf0 ▸ hz)
  have hw_ex : ∃ w ∈ Ioo (0 : ℝ) 1, cdf ν w < w := by
    rcases lt_or_ge z 1 with hz1 | hz1
    · refine ⟨z, ⟨hz_pos, hz1⟩, ?_⟩
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right (not_le.mpr hz_pos),
        ite_eq_right (not_le.mpr hz1), sub_zero, sub_zero, div_one] at hz
      exact hz
    · have hcdf1_lt : cdf ν 1 < 1 := by
        have hmu1 : cdf (TauCeti.Probability.uniformMeasure 0 1) z = 1 := by
          rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
            ite_eq_right (not_le.mpr hz_pos), ite_eq_left hz1]
        exact (monotone_cdf ν hz1).trans_lt (hmu1 ▸ hz)
      have hcdf1_nonneg : 0 ≤ cdf ν 1 := cdf_nonneg ν 1
      have hw_mem : (cdf ν 1 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
      exact ⟨(cdf ν 1 + 1) / 2, hw_mem, (monotone_cdf ν hw_mem.2.le).trans_lt (by linarith)⟩
  obtain ⟨w, hw, hcdfw⟩ := hw_ex
  refine ⟨hθ, 1 - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, ?_⟩
  have hcdf_eq : cdf ν (1 - (1 - w)) < 1 - (1 - w) := by simpa using hcdfw
  exact alpha_lt_measureReal_ge_of_cdf_lt hmeas hcdf_eq

/-- The Dirac measure at $1$ strictly first-order stochastically dominates
$\mathrm{Unif}(0, 1)$. -/
theorem strictStochasticallyLt_uniformMeasure_dirac_one :
    StrictStochasticallyLt (TauCeti.Probability.uniformMeasure 0 1) (Measure.dirac 1) := by
  rw [strictStochasticallyLt_iff_stochasticallyLe_and_ne]
  refine ⟨fun z ↦ ?_, fun heq ↦ ?_⟩
  · rw [Measure.dirac_apply' 1 measurableSet_Ici]
    rcases le_or_gt z 1 with hz | hz
    · rw [indicator_of_mem (mem_Ici.mpr hz), Pi.one_apply]
      exact prob_le_one
    · rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith),
        ENNReal.ofReal_eq_zero.mpr (by linarith)]
      exact bot_le
  · have h1 : (TauCeti.Probability.uniformMeasure 0 1) {1} = (Measure.dirac (1 : ℝ)) {1} := by
      rw [heq]
    rw [TauCeti.Probability.uniformMeasure_apply, Measure.dirac_apply_of_mem (mem_singleton 1)]
      at h1
    have hvol : volume (({1} : Set ℝ) ∩ Ioc 0 1) = 0 :=
      measure_mono_null inter_subset_left Real.volume_singleton
    rw [hvol, mul_zero] at h1
    exact zero_ne_one h1

end StrictStochasticDominance

section PreciseFalseConfidenceSingleton

open Filter MeasureTheory Set
open scoped ENNReal Topology

private lemma measureReal_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    μ.real s = 1 := by
  have hcompl : μ sᶜ = 0 := ae_iff.mp hs
  have h1 : μ s = 1 := le_antisymm prob_le_one <| by
    calc (1 : ℝ≥0∞) = μ (sᶜ ∪ s) := by rw [compl_union_self, measure_univ]
      _ ≤ μ sᶜ + μ s := measure_union_le sᶜ s
      _ = μ s := by rw [hcompl, zero_add]
  simp [measureReal_def, h1]

/-- **Singleton-Complement False Confidence Probability Identity**: if $P_X(\theta)$ is a
probability measure and $x \mapsto Q_x$ is a family of probability measures satisfying
$Q_x(\{\theta\}) = 0$ for $P_X(\theta)$-almost every $x$, then for every $\alpha \in (0, 1)$,
$(P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le Q_x^{\mathrm{r}}(\{\theta\}^c)\}) = 1$. -/
theorem measureReal_compl_singleton_ge_eq_one_of_ae_singleton_eq_zero
    {Sample Param : Type*} [MeasurableSpace Sample] [MeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    (h0 : ∀ᵐ x ∂(P_X θ), Q x {θ} = 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (P_X θ).real {x : Sample | 1 - α ≤ (Q x).real {θ}ᶜ} = 1 := by
  refine measureReal_eq_one_of_ae_mem ?_
  filter_upwards [h0] with x hx
  have hcompl1 : (Q x).real {θ}ᶜ = 1 :=
    measureReal_eq_one_of_ae_mem (ae_iff.mpr (by simpa using hx))
  change 1 - α ≤ (Q x).real {θ}ᶜ
  rw [hcompl1]
  linarith [hα.1]

/-- **Singleton-Complement False Confidence Theorem**: for any precise probability inferential
model $x \mapsto Q_x$ satisfying $Q_x(\{\theta\}) = 0$ for $P_X(\theta)$-almost every $x$, the
assertion $\{\theta\}^c$ has false confidence at $\theta$. -/
theorem hasFalseConfidenceAt_compl_singleton_of_ae_singleton_eq_zero
    {Sample Param : Type*} [MeasurableSpace Sample] [MeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    (h0 : ∀ᵐ x ∂(P_X θ), Q x {θ} = 0) :
    HasFalseConfidenceAt P_X (fun x H ↦ (Q x).real H) {θ}ᶜ θ := by
  refine ⟨by simp, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [measureReal_compl_singleton_ge_eq_one_of_ae_singleton_eq_zero h0 ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Under `NullSingletonClass (Q x)` for every $x$, the sampling probability that
$Q_x^{\mathrm{r}}(\{\theta\}^c) \ge 1 - \alpha$ equals $1$ at every $\alpha \in (0, 1)$. -/
theorem measureReal_compl_singleton_ge_eq_one_of_nullSingletonClass
    {Sample Param : Type*} [MeasurableSpace Sample] [MeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    [∀ x, NullSingletonClass (Q x)] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (P_X θ).real {x : Sample | 1 - α ≤ (Q x).real {θ}ᶜ} = 1 :=
  measureReal_compl_singleton_ge_eq_one_of_ae_singleton_eq_zero
    (Eventually.of_forall fun _ ↦ measure_singleton θ) hα

/-- Under `NullSingletonClass (Q x)` for every $x$, every singleton complement $\{\theta\}^c$ has
false confidence at $\theta$. -/
theorem hasFalseConfidenceAt_compl_singleton_of_nullSingletonClass
    {Sample Param : Type*} [MeasurableSpace Sample] [MeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    [∀ x, NullSingletonClass (Q x)] :
    HasFalseConfidenceAt P_X (fun x H ↦ (Q x).real H) {θ}ᶜ θ :=
  hasFalseConfidenceAt_compl_singleton_of_ae_singleton_eq_zero
    (Eventually.of_forall fun _ ↦ measure_singleton θ)

end PreciseFalseConfidenceSingleton

section PreciseFalseConfidencePseudoMetric

open Filter MeasureTheory Set
open scoped ENNReal Topology

private lemma iInter_closedBall_inv_succ {Param : Type*} [PseudoMetricSpace Param] (θ : Param) :
    (⋂ n : ℕ, Metric.closedBall θ (1 / ((n : ℝ) + 1))) = Metric.closedBall θ 0 := by
  ext θ'
  simp only [mem_iInter, Metric.mem_closedBall]
  refine ⟨fun h ↦ le_of_not_gt fun hpos ↦ ?_,
    fun h n ↦ h.trans (by positivity)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist θ' θ)
  have hlt : 1 / ((n : ℝ) + 1) < dist θ' θ :=
    (one_div_lt (by positivity) hpos).mpr (hn.trans (lt_add_one (n : ℝ)))
  linarith [h n]

/-- For any Markov kernel $\kappa : \mathrm{Sample} \leadsto \mathrm{Param}$ into a pseudometric
space whose open sets are measurable, the superlevel event
$\{x \mid c \le (\kappa_x)^{\mathrm{r}}((\overline{B}_r(\theta))^c)\}$ is measurable. -/
theorem Kernel.measurableSet_compl_closedBall_ge {Sample Param : Type*}
    [MeasurableSpace Sample] [PseudoMetricSpace Param] [MeasurableSpace Param]
    [OpensMeasurableSpace Param] (κ : Kernel Sample Param) (θ : Param) (r c : ℝ) :
    MeasurableSet {x : Sample | c ≤ (κ x).real (Metric.closedBall θ r)ᶜ} :=
  measurableSet_Ici.preimage
    ((Kernel.measurable_coe κ Metric.isClosed_closedBall.measurableSet.compl).ennreal_toReal)

/-- **Closed-Ball-Complement Exceedance Lemma (Pseudometric Form)**: on a pseudometric parameter
space whose open sets are measurable, if $Q_x(\overline{B}_0(\theta)) = 0$ for
$P_X(\theta)$-almost every $x$, then for every $\alpha \in (0, 1)$ there exists $r > 0$ such that
$\alpha < (P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le
Q_x^{\mathrm{r}}((\overline{B}_r(\theta))^c)\})$. -/
theorem exists_pos_measureReal_compl_closedBall_gt_of_ae_closedBall_zero
    {Sample Param : Type*} [MeasurableSpace Sample]
    [PseudoMetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    (h0 : ∀ᵐ x ∂(P_X θ), Q x (Metric.closedBall θ 0) = 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, α < (P_X θ).real {x : Sample | 1 - α ≤ (Q x).real (Metric.closedBall θ r)ᶜ} := by
  let B : ℕ → Set Param := fun n ↦ Metric.closedBall θ (1 / ((n : ℝ) + 1))
  have hB_anti : Antitone B := fun m n hmn ↦
    Metric.closedBall_subset_closedBall
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isClosed_closedBall.measurableSet
  let E : ℕ → Set Sample := fun n ↦ {x : Sample | 1 - α ≤ (Q x).real (B n)ᶜ}
  have hE_mono : Monotone E := fun m n hmn x hx ↦
    mem_ofPred_eq.mpr <| (mem_ofPred_eq.mp hx).trans <|
      measureReal_mono (compl_subset_compl.mpr (hB_anti hmn))
  have hae_union : ∀ᵐ x ∂(P_X θ), x ∈ ⋃ n : ℕ, E n := by
    filter_upwards [h0] with x hx0
    have hlim_zero : Tendsto (fun n ↦ (Q x).real (B n)) atTop (𝓝 0) := by
      have hlim_enn := tendsto_measure_iInter_atTop
        (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top (Q x) _⟩
      rw [iInter_closedBall_inv_succ, hx0] at hlim_enn
      simp only [measureReal_def]
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
    have hlim_one : Tendsto (fun n ↦ (Q x).real (B n)ᶜ) atTop (𝓝 1) := by
      have heq : (fun n ↦ (Q x).real (B n)ᶜ) = fun n ↦ 1 - (Q x).real (B n) :=
        funext fun n ↦ probReal_compl_eq_one_sub (hB_meas n)
      rw [heq]
      simpa using tendsto_const_nhds.sub hlim_zero
    have hlt1 : 1 - α < 1 := by linarith [hα.1]
    obtain ⟨n, hn⟩ := (hlim_one.eventually (eventually_gt_nhds hlt1)).exists
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hunion1 : (P_X θ).real (⋃ n : ℕ, E n) = 1 := measureReal_eq_one_of_ae_mem hae_union
  have hlim_E : Tendsto (fun n ↦ (P_X θ).real (E n)) atTop (𝓝 1) := by
    rw [← hunion1]
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top (P_X θ) _)).comp
      (tendsto_measure_iUnion_atTop hE_mono)
  obtain ⟨n, hn⟩ := (hlim_E.eventually (eventually_gt_nhds hα.2)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- **Closed-Ball-Complement False Confidence Theorem (Pseudometric Form)**: on a pseudometric
parameter space whose open sets are measurable, if $Q_x(\overline{B}_0(\theta)) = 0$ for
$P_X(\theta)$-almost every $x$, there exists $r > 0$ such that $(\overline{B}_r(\theta))^c$ has
false confidence at $\theta$. -/
theorem exists_pos_hasFalseConfidenceAt_compl_closedBall_of_ae_closedBall_zero
    {Sample Param : Type*} [MeasurableSpace Sample]
    [PseudoMetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    (h0 : ∀ᵐ x ∂(P_X θ), Q x (Metric.closedBall θ 0) = 0) :
    ∃ r > 0, HasFalseConfidenceAt P_X (fun x H ↦ (Q x).real H) (Metric.closedBall θ r)ᶜ θ := by
  obtain ⟨r, hr_pos, hgt⟩ :=
    exists_pos_measureReal_compl_closedBall_gt_of_ae_closedBall_zero h0
      (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨r, hr_pos, fun h ↦ h (Metric.mem_closedBall_self hr_pos.le),
    1 / 2, ⟨by norm_num, by norm_num⟩, hgt⟩

end PreciseFalseConfidencePseudoMetric

section PreciseFalseConfidenceMetric

open Filter MeasureTheory Set

/-- **Balch–Martin–Ferson Closed-Ball-Complement Exceedance Theorem**: on a metric parameter space
whose open sets are measurable, if $P_X(\theta)$ is a probability measure and $x \mapsto Q_x$ is
a family of probability measures satisfying $Q_x(\{\theta\}) = 0$ for $P_X(\theta)$-almost every
$x$, then for every $\alpha \in (0, 1)$ there exists $r > 0$ such that
$\alpha < (P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le
Q_x^{\mathrm{r}}((\overline{B}_r(\theta))^c)\})$. -/
theorem exists_pos_measureReal_compl_closedBall_gt
    {Sample Param : Type*} [MeasurableSpace Sample]
    [MetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    (h0 : ∀ᵐ x ∂(P_X θ), Q x {θ} = 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, α < (P_X θ).real {x : Sample | 1 - α ≤ (Q x).real (Metric.closedBall θ r)ᶜ} :=
  exists_pos_measureReal_compl_closedBall_gt_of_ae_closedBall_zero
    (by simpa [Metric.closedBall_zero] using h0) hα

/-- **Balch–Martin–Ferson False Confidence Theorem for Precise Probability IMs**: on a metric
parameter space whose open sets are measurable, if $P_X(\theta)$ is a probability measure and
$x \mapsto Q_x$ is a family of probability measures satisfying $Q_x(\{\theta\}) = 0$ for
$P_X(\theta)$-almost every $x$, there exists a radius $r > 0$ such that the closed-ball complement
$(\overline{B}_r(\theta))^c$ has false confidence at $\theta$. -/
theorem exists_pos_hasFalseConfidenceAt_compl_closedBall
    {Sample Param : Type*} [MeasurableSpace Sample]
    [MetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    (h0 : ∀ᵐ x ∂(P_X θ), Q x {θ} = 0) :
    ∃ r > 0, HasFalseConfidenceAt P_X (fun x H ↦ (Q x).real H) (Metric.closedBall θ r)ᶜ θ :=
  exists_pos_hasFalseConfidenceAt_compl_closedBall_of_ae_closedBall_zero
    (by simpa [Metric.closedBall_zero] using h0)

/-- Atomless specialization of `exists_pos_hasFalseConfidenceAt_compl_closedBall` when every
posterior $Q_x$ satisfies `NullSingletonClass (Q x)`. -/
theorem exists_pos_hasFalseConfidenceAt_compl_closedBall_of_nullSingletonClass
    {Sample Param : Type*} [MeasurableSpace Sample]
    [MetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    {P_X : Param → Measure Sample} {Q : Sample → Measure Param} {θ : Param}
    [IsProbabilityMeasure (P_X θ)] [∀ x, IsProbabilityMeasure (Q x)]
    [∀ x, NullSingletonClass (Q x)] :
    ∃ r > 0, HasFalseConfidenceAt P_X (fun x H ↦ (Q x).real H) (Metric.closedBall θ r)ᶜ θ :=
  exists_pos_hasFalseConfidenceAt_compl_closedBall
    (Eventually.of_forall fun _ ↦ measure_singleton θ)

/-- **Balch–Martin–Ferson Closed-Ball-Complement Exceedance Theorem (Markov Kernel Form)**: for any
Markov kernel $\kappa : \mathrm{Sample} \leadsto \mathrm{Param}$ into a metric parameter space whose
open sets are measurable, if $\kappa_x(\{\theta\}) = 0$ for $P_X(\theta)$-almost every $x$, then
for every $\alpha \in (0, 1)$ there exists $r > 0$ such that
$\alpha < (P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le
(\kappa_x)^{\mathrm{r}}((\overline{B}_r(\theta))^c)\})$. -/
theorem Kernel.exists_pos_measureReal_compl_closedBall_gt
    {Sample Param : Type*} [MeasurableSpace Sample]
    [MetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    {P_X : Param → Measure Sample} {θ : Param} [IsProbabilityMeasure (P_X θ)]
    (κ : Kernel Sample Param) [IsMarkovKernel κ]
    (h0 : ∀ᵐ x ∂(P_X θ), κ x {θ} = 0) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, α < (P_X θ).real {x : Sample | 1 - α ≤ (κ x).real (Metric.closedBall θ r)ᶜ} :=
  ProbabilityTheory.exists_pos_measureReal_compl_closedBall_gt h0 hα

/-- **Balch–Martin–Ferson False Confidence Theorem (Markov Kernel Form)**: for any Markov kernel
$\kappa : \mathrm{Sample} \leadsto \mathrm{Param}$ into a metric parameter space whose open sets are
measurable, if $\kappa_x(\{\theta\}) = 0$ for $P_X(\theta)$-almost every $x$, there exists a radius
$r > 0$ such that $(\overline{B}_r(\theta))^c$ has false confidence at $\theta$. -/
theorem Kernel.exists_pos_hasFalseConfidenceAt_compl_closedBall
    {Sample Param : Type*} [MeasurableSpace Sample]
    [MetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    {P_X : Param → Measure Sample} {θ : Param} [IsProbabilityMeasure (P_X θ)]
    (κ : Kernel Sample Param) [IsMarkovKernel κ]
    (h0 : ∀ᵐ x ∂(P_X θ), κ x {θ} = 0) :
    ∃ r > 0, HasFalseConfidenceAt P_X (fun x H ↦ (κ x).real H) (Metric.closedBall θ r)ᶜ θ :=
  ProbabilityTheory.exists_pos_hasFalseConfidenceAt_compl_closedBall h0

/-- Continuous location-model witness on $\mathbb{R}$: under $P_X(\theta) = \mathrm{Unif}(\theta,
\theta + 1)$ and the fiducial/uniform posterior $Q_x = \mathrm{Unif}(x - 1, x)$, at every true
parameter $\theta \in \mathbb{R}$ there exists $r > 0$ such that $(\overline{B}_r(\theta))^c$ has
false confidence at $\theta$. -/
theorem exists_pos_hasFalseConfidenceAt_uniform_location (θ : ℝ) :
    ∃ r > 0, HasFalseConfidenceAt
      (fun vartheta : ℝ ↦ TauCeti.Probability.uniformMeasure vartheta (vartheta + 1))
      (fun x H ↦ (TauCeti.Probability.uniformMeasure (x - 1) x).real H)
      (Metric.closedBall θ r)ᶜ θ := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure θ (θ + 1)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (lt_add_one θ)
  have : ∀ x : ℝ, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (x - 1) x) :=
    fun x ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sub_one_lt x)
  refine exists_pos_hasFalseConfidenceAt_compl_closedBall (Eventually.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hvol : volume (({θ} : Set ℝ) ∩ Ioc (x - 1) x) = 0 :=
    measure_mono_null inter_subset_left Real.volume_singleton
  rw [hvol, mul_zero]

private inductive TwoPt : Type
  | a : TwoPt
  | b : TwoPt

/-- **Sharpness of Point Separation (`MetricSpace` vs `PseudoMetricSpace`)**: there exists an
indiscrete two-point pseudometric space on which a Markov kernel satisfies
$\kappa_x(\{\theta\}) = 0$ identically while $(\overline{B}_r(\theta))^c = \emptyset$ has zero
posterior mass for every $r > 0$, so positive-radius closed-ball-complement false confidence fails
without metric point separation or $\kappa_x(\overline{B}_0(\theta)) = 0$. -/
theorem exists_pseudoMetricSpace_not_hasFalseConfidenceAt_compl_closedBall :
    ∃ (Param : Type) (_ : PseudoMetricSpace Param) (_ : MeasurableSpace Param)
      (_ : OpensMeasurableSpace Param) (P_X : Param → Measure Unit)
      (κ : Kernel Unit Param) (θ : Param),
      IsProbabilityMeasure (P_X θ) ∧ IsMarkovKernel κ ∧ (∀ x, κ x {θ} = 0) ∧
        ∀ r > 0, ¬ HasFalseConfidenceAt P_X (fun x H ↦ (κ x).real H)
          (Metric.closedBall θ r)ᶜ θ := by
  let pm : PseudoMetricSpace TwoPt :=
    { dist := fun _ _ ↦ 0
      dist_self := fun _ ↦ rfl
      dist_comm := fun _ _ ↦ rfl
      dist_triangle := fun _ _ _ ↦ by norm_num }
  let ms : MeasurableSpace TwoPt := ⊤
  have oms : @OpensMeasurableSpace TwoPt pm.toUniformSpace.toTopologicalSpace ms :=
    ⟨fun _ _ ↦ trivial⟩
  let κ : @Kernel Unit TwoPt inferInstance ms :=
    @Kernel.const Unit TwoPt inferInstance ms (@Measure.dirac TwoPt ms TwoPt.b)
  have hmk : @IsMarkovKernel Unit TwoPt inferInstance ms κ :=
    ⟨fun _ ↦ @Measure.dirac.isProbabilityMeasure TwoPt ms TwoPt.b⟩
  refine ⟨TwoPt, pm, ms, oms, fun _ ↦ Measure.dirac (), κ, TwoPt.a, inferInstance, hmk,
    fun _ ↦ ?_, fun r hr hfc ↦ ?_⟩
  · let _ : MeasurableSpace TwoPt := ms
    rw [show κ = Kernel.const Unit (Measure.dirac TwoPt.b) from rfl, Kernel.const_apply,
      Measure.dirac_apply' TwoPt.b trivial, indicator_of_notMem (by simp)]
  · obtain ⟨_, α, hα, hgt⟩ := hfc
    have hball : @Metric.closedBall TwoPt pm TwoPt.a r = univ :=
      eq_univ_of_forall fun _ ↦ show (0 : ℝ) ≤ r from hr.le
    have hempty : {x : Unit | 1 - α ≤ (κ x).real (@Metric.closedBall TwoPt pm TwoPt.a r)ᶜ} = ∅ := by
      rw [hball, compl_univ]
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      rw [mem_ofPred_eq, measureReal_empty] at hx
      linarith [hα.2]
    rw [hempty, measureReal_empty] at hgt
    linarith [hα.1]

end PreciseFalseConfidenceMetric

section ConsonantContourIM

open MeasureTheory Set

/-- The contour plausibility (possibility capacity)
$\overline{\Pi}_x(H) = \sup_{\theta \in H} \pi_x(\theta)$ (with $\overline{\Pi}_x(\emptyset) = 0$)
induced by a plausibility contour $\pi : \mathrm{Sample} \to \mathrm{Param} \to \mathbb{R}$. -/
noncomputable def contourPlausibility {Sample Param : Type*} (π : Sample → Param → ℝ)
    (x : Sample) (H : Set Param) : ℝ := by
  classical exact if H.Nonempty then sSup (π x '' H) else 0

/-- Definitional unfolding of `ProbabilityTheory.contourPlausibility`. -/
lemma contourPlausibility_def {Sample Param : Type*} (π : Sample → Param → ℝ)
    (x : Sample) (H : Set Param) :
    contourPlausibility π x H =
      (by classical exact if H.Nonempty then sSup (π x '' H) else 0) := rfl

/-- The contour plausibility of the empty assertion is $0$. -/
@[simp, grind =] lemma contourPlausibility_empty {Sample Param : Type*}
    (π : Sample → Param → ℝ) (x : Sample) :
    contourPlausibility π x ∅ = 0 := by
  classical simp [contourPlausibility_def]

/-- On a nonempty assertion $H$, `contourPlausibility π x H` equals `sSup (π x '' H)`. -/
lemma contourPlausibility_of_nonempty {Sample Param : Type*} (π : Sample → Param → ℝ)
    (x : Sample) {H : Set Param} (hH : H.Nonempty) :
    contourPlausibility π x H = sSup (π x '' H) := by
  classical simp [contourPlausibility_def, hH]

/-- On a singleton assertion $\{\theta\}$, `contourPlausibility π x {θ}` recovers
$\pi_x(\theta)$. -/
@[simp, grind =] lemma contourPlausibility_singleton {Sample Param : Type*}
    (π : Sample → Param → ℝ) (x : Sample) (θ : Param) :
    contourPlausibility π x {θ} = π x θ := by
  rw [contourPlausibility_of_nonempty π x (singleton_nonempty θ), image_singleton, csSup_singleton]

/-- Whenever $\theta \in H$ and $\pi_x(H)$ is bounded above, $\pi_x(\theta) \le
\overline{\Pi}_x(H)$. -/
theorem le_contourPlausibility {Sample Param : Type*} {π : Sample → Param → ℝ}
    {x : Sample} {H : Set Param} {θ : Param} (hθ : θ ∈ H) (hbdd : BddAbove (π x '' H)) :
    π x θ ≤ contourPlausibility π x H := by
  rw [contourPlausibility_of_nonempty π x ⟨θ, hθ⟩]
  exact le_csSup hbdd (mem_image_of_mem (π x) hθ)

/-- Upper bound for `contourPlausibility`: if $0 \le c$ and $\pi_x(\theta) \le c$ for all
$\theta \in H$, then $\overline{\Pi}_x(H) \le c$. -/
theorem contourPlausibility_le_of_forall_le {Sample Param : Type*} {π : Sample → Param → ℝ}
    {x : Sample} {H : Set Param} {c : ℝ} (hc : 0 ≤ c) (hle : ∀ θ ∈ H, π x θ ≤ c) :
    contourPlausibility π x H ≤ c := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp [hc]
  · rw [contourPlausibility_of_nonempty π x hH]
    refine csSup_le (hH.image (π x)) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hle θ hθ

/-- Nonnegativity of `contourPlausibility` when $\pi_x$ is nonnegative and bounded above on $H$. -/
theorem contourPlausibility_nonneg {Sample Param : Type*} {π : Sample → Param → ℝ}
    {x : Sample} {H : Set Param} (h0 : ∀ θ ∈ H, 0 ≤ π x θ) (hbdd : BddAbove (π x '' H)) :
    0 ≤ contourPlausibility π x H := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨θ, hθ⟩
  · simp
  · exact (h0 θ hθ).trans (le_contourPlausibility hθ hbdd)

/-- Inclusion monotonicity of `contourPlausibility` when $\pi_x$ is nonnegative and bounded above on
the larger assertion $H_2$. -/
theorem contourPlausibility_mono {Sample Param : Type*} {π : Sample → Param → ℝ}
    {x : Sample} {H₁ H₂ : Set Param} (h0 : ∀ θ ∈ H₂, 0 ≤ π x θ)
    (hbdd : BddAbove (π x '' H₂)) (hsub : H₁ ⊆ H₂) :
    contourPlausibility π x H₁ ≤ contourPlausibility π x H₂ := by
  rcases H₁.eq_empty_or_nonempty with rfl | hH₁
  · rw [contourPlausibility_empty]
    exact contourPlausibility_nonneg h0 hbdd
  · rw [contourPlausibility_of_nonempty π x hH₁,
      contourPlausibility_of_nonempty π x (hH₁.mono hsub)]
    exact csSup_le_csSup hbdd (hH₁.image (π x)) (image_mono hsub)

/-- **Union Maxitivity of Contour Plausibility**: if $\pi_x$ is pointwise nonnegative and its range
is bounded above, then $\overline{\Pi}_x(H_1 \cup H_2) =
\max(\overline{\Pi}_x(H_1), \overline{\Pi}_x(H_2))$. -/
theorem contourPlausibility_union {Sample Param : Type*} {π : Sample → Param → ℝ}
    {x : Sample} (h0 : ∀ θ, 0 ≤ π x θ) (hbdd : BddAbove (range (π x)))
    (H₁ H₂ : Set Param) :
    contourPlausibility π x (H₁ ∪ H₂) =
      max (contourPlausibility π x H₁) (contourPlausibility π x H₂) := by
  have hbdd_set : ∀ K : Set Param, BddAbove (π x '' K) :=
    fun K ↦ hbdd.mono (image_subset_range (π x) K)
  refine le_antisymm ?_ (max_le
    (contourPlausibility_mono (fun θ _ ↦ h0 θ) (hbdd_set _) subset_union_left)
    (contourPlausibility_mono (fun θ _ ↦ h0 θ) (hbdd_set _) subset_union_right))
  refine contourPlausibility_le_of_forall_le
    (le_max_of_le_left (contourPlausibility_nonneg (fun θ _ ↦ h0 θ) (hbdd_set H₁))) ?_
  rintro θ (hθ₁ | hθ₂)
  · exact (le_contourPlausibility hθ₁ (hbdd_set H₁)).trans (le_max_left _ _)
  · exact (le_contourPlausibility hθ₂ (hbdd_set H₂)).trans (le_max_right _ _)

/-- The dual consonant contour belief (necessity capacity)
$\underline{\Pi}_x(H) = 1 - \overline{\Pi}_x(H^c)$ induced by a plausibility contour $\pi$. -/
noncomputable def contourBelief {Sample Param : Type*} (π : Sample → Param → ℝ)
    (x : Sample) (H : Set Param) : ℝ :=
  1 - contourPlausibility π x Hᶜ

/-- Definitional unfolding of `ProbabilityTheory.contourBelief`. -/
lemma contourBelief_def {Sample Param : Type*} (π : Sample → Param → ℝ)
    (x : Sample) (H : Set Param) :
    contourBelief π x H = 1 - contourPlausibility π x Hᶜ := rfl

/-- The consonant contour belief of the full parameter space `univ` is $1$. -/
@[simp, grind =] lemma contourBelief_univ {Sample Param : Type*}
    (π : Sample → Param → ℝ) (x : Sample) :
    contourBelief π x univ = 1 := by
  simp [contourBelief_def]

/-- Dual recovery of `contourPlausibility` from `contourBelief` on the complementary assertion. -/
lemma contourPlausibility_eq_one_sub_contourBelief_compl {Sample Param : Type*}
    (π : Sample → Param → ℝ) (x : Sample) (H : Set Param) :
    contourPlausibility π x H = 1 - contourBelief π x Hᶜ := by
  rw [contourBelief_def, compl_compl, sub_sub_cancel]

/-- Inclusion monotonicity of `contourBelief` when $\pi_x$ is pointwise nonnegative and its range is
bounded above. -/
theorem contourBelief_mono {Sample Param : Type*} {π : Sample → Param → ℝ}
    {x : Sample} (h0 : ∀ θ, 0 ≤ π x θ) (hbdd : BddAbove (range (π x)))
    {H₁ H₂ : Set Param} (hsub : H₁ ⊆ H₂) :
    contourBelief π x H₁ ≤ contourBelief π x H₂ := by
  rw [contourBelief_def, contourBelief_def]
  exact sub_le_sub_left
    (contourPlausibility_mono (fun θ _ ↦ h0 θ) (hbdd.mono (image_subset_range (π x) H₁ᶜ))
      (compl_subset_compl.mpr hsub)) 1

/-- **Intersection Minitivity of Consonant Contour Belief**: if $\pi_x$ is pointwise nonnegative
and its range is bounded above, then $\underline{\Pi}_x(H_1 \cap H_2) =
\min(\underline{\Pi}_x(H_1), \underline{\Pi}_x(H_2))$. -/
theorem contourBelief_inter {Sample Param : Type*} {π : Sample → Param → ℝ}
    {x : Sample} (h0 : ∀ θ, 0 ≤ π x θ) (hbdd : BddAbove (range (π x)))
    (H₁ H₂ : Set Param) :
    contourBelief π x (H₁ ∩ H₂) = min (contourBelief π x H₁) (contourBelief π x H₂) := by
  rw [contourBelief_def, compl_inter, contourPlausibility_union h0 hbdd,
    contourBelief_def, contourBelief_def]
  rcases le_total (contourPlausibility π x H₁ᶜ) (contourPlausibility π x H₂ᶜ) with hle | hle
  · rw [max_eq_right hle, min_eq_right (sub_le_sub_left hle 1)]
  · rw [max_eq_left hle, min_eq_left (sub_le_sub_left hle 1)]

/-- **Frequentist Validity of Consonant Contour Inferential Models**: if every sampling measure
$P_X(\theta)$ is finite (in particular, a probability measure), $\pi_x(\theta) \le 1$ for all
$x$ and $\theta$, and $(P_X(\theta))^{\mathrm{r}}(\{x \mid \pi_x(\theta) \le \alpha\}) \le \alpha$
for all $\theta$ and $\alpha \in (0, 1)$, then `contourBelief π` is a frequentist-calibrated
lower-probability inferential model. -/
theorem isCalibratedLowerProbIM_contourBelief {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} [∀ θ, IsFiniteMeasure (P_X θ)]
    {π : Sample → Param → ℝ} (hπ_le : ∀ x θ, π x θ ≤ 1)
    (hcal : ∀ θ, ∀ α ∈ Ioo (0 : ℝ) 1, (P_X θ).real {x : Sample | π x θ ≤ α} ≤ α) :
    IsCalibratedLowerProbIM P_X (contourBelief π) := by
  intro H α hα θ hθ
  refine (measureReal_mono fun x hx ↦ ?_).trans (hcal θ α hα)
  have hbdd : BddAbove (π x '' Hᶜ) := ⟨1, by rintro _ ⟨vartheta, -, rfl⟩; exact hπ_le x vartheta⟩
  have hle_pl : π x θ ≤ contourPlausibility π x Hᶜ :=
    le_contourPlausibility (mem_compl hθ) hbdd
  have hbel : 1 - α ≤ 1 - contourPlausibility π x Hᶜ := by
    simpa [contourBelief_def] using mem_ofPred_eq.mp hx
  exact mem_ofPred_eq.mpr (by linarith)

/-- **Universal Immunity of Calibrated Consonant Contour IMs to False Confidence**: under the
hypotheses of `isCalibratedLowerProbIM_contourBelief`, no assertion $H \subseteq \mathrm{Param}$
has false confidence under `contourBelief π`. -/
theorem not_hasFalseConfidence_contourBelief {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} [∀ θ, IsFiniteMeasure (P_X θ)]
    {π : Sample → Param → ℝ} (hπ_le : ∀ x θ, π x θ ≤ 1)
    (hcal : ∀ θ, ∀ α ∈ Ioo (0 : ℝ) 1, (P_X θ).real {x : Sample | π x θ ≤ α} ≤ α)
    (H : Set Param) :
    ¬ HasFalseConfidence P_X (contourBelief π) H :=
  (isCalibratedLowerProbIM_contourBelief hπ_le hcal).not_hasFalseConfidence H

/-- Continuous location-model witness on $\mathbb{R}$: for $P_X(\theta) = \mathrm{Unif}(\theta,
\theta + 1)$, the pivotal contour $\pi_x(\theta) = \min(1, \max(0, x - \theta))$ satisfies
`IsCalibratedLowerProbIM P_X (contourBelief π)` and has zero false confidence across all assertions
$H \subseteq \mathbb{R}$ (contrasting with `exists_pos_hasFalseConfidenceAt_uniform_location`). -/
theorem isCalibratedLowerProbIM_contourBelief_uniform_location :
    let P_X : ℝ → Measure ℝ := fun θ ↦ TauCeti.Probability.uniformMeasure θ (θ + 1)
    let π : ℝ → ℝ → ℝ := fun x θ ↦ min 1 (max 0 (x - θ))
    IsCalibratedLowerProbIM P_X (contourBelief π) ∧
      ∀ H : Set ℝ, ¬ HasFalseConfidence P_X (contourBelief π) H := by
  intro P_X π
  have : ∀ θ : ℝ, IsProbabilityMeasure (P_X θ) :=
    fun θ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (lt_add_one θ)
  have hπ_le : ∀ x θ : ℝ, π x θ ≤ 1 := fun _ _ ↦ min_le_left 1 _
  have hcal : ∀ θ : ℝ, ∀ α ∈ Ioo (0 : ℝ) 1, (P_X θ).real {x : ℝ | π x θ ≤ α} ≤ α := by
    intro θ α hα
    have hsub : {x : ℝ | π x θ ≤ α} ⊆ Iic (θ + α) := fun x hx ↦ by
      have hmin : min 1 (max 0 (x - θ)) ≤ α := mem_ofPred_eq.mp hx
      rcases le_total 1 (max 0 (x - θ)) with h1 | h1
      · rw [min_eq_left h1] at hmin
        exact mem_Iic.mpr (by linarith [hα.2])
      · rw [min_eq_right h1] at hmin
        exact mem_Iic.mpr (by linarith [le_max_right 0 (x - θ)])
    refine (measureReal_mono hsub).trans ?_
    rw [← cdf_eq_real, show P_X θ = TauCeti.Probability.uniformMeasure θ (θ + 1) from rfl,
      TauCeti.Probability.cdf_uniformMeasure (lt_add_one θ)]
    rw [ite_eq_right (by linarith [hα.1]), ite_eq_right (by linarith [hα.2])]
    exact le_of_eq (by ring)
  exact ⟨isCalibratedLowerProbIM_contourBelief hπ_le hcal,
    not_hasFalseConfidence_contourBelief hπ_le hcal⟩

end ConsonantContourIM

end ProbabilityTheory
