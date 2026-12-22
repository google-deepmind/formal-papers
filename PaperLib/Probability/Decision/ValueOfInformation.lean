module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Decision.Risk.RiskIncrease
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Topology.PL.Map

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Kernel.Basic
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Topology.PL.FiniteInf

/-!
# Value of Information, Bayesian Posterior Martingales, and Decision Regions

This module develops the finite Bayesian Value of Information framework on discrete state,
observation, and action spaces:

1. **Observation channels**: finite state-to-observation Markov transition matrices
   `PaperLib.ProbabilityTheory.ObsChannel`, including deterministic channels
   (`PaperLib.ProbabilityTheory.ObsChannel.deterministic`), uninformative constant-output channels
   (`PaperLib.ProbabilityTheory.ObsChannel.uninformative`), conditionally independent product
   channels (`PaperLib.ProbabilityTheory.ObsChannel.prod`,
   `PaperLib.ProbabilityTheory.ObsChannel.IsCondIndep`), coordinate marginals
   (`PaperLib.ProbabilityTheory.ObsChannel.fst`, `PaperLib.ProbabilityTheory.ObsChannel.snd`), and
   realization as Mathlib Markov kernels (`PaperLib.ProbabilityTheory.ObsChannel.toKernel`).
2. **Marginals, Bayesian posteriors, and martingale identity**: prior-induced marginal observation
   probabilities `PaperLib.ProbabilityTheory.marginalProb`, discrete Bayesian posteriors
   `PaperLib.ProbabilityTheory.discretePosterior`, totalized posteriors
   `PaperLib.ProbabilityTheory.totalPosterior` (falling back to the prior on zero-probability
   outcomes), posterior expectation `PaperLib.ProbabilityTheory.expectedPost`, and the Bayesian
   posterior martingale identity
   `PaperLib.ProbabilityTheory.sum_marginalProb_smul_totalPosterior_eq`.
3. **Subgradient Bregman divergence and Jensen gap**: the Euclidean belief pairing
   `PaperLib.ProbabilityTheory.beliefPairing`, subgradient Bregman divergence
   `PaperLib.ProbabilityTheory.bregmanDiv` with nonnegativity from `TauCeti.subdifferential`, the
   Jensen gap `PaperLib.ProbabilityTheory.jensenGap`, the Bregman–Jensen martingale identity
   `PaperLib.ProbabilityTheory.expectedBregmanDiv_eq_jensenGap`, and convex, affine, and strictly
   convex Jensen theorems.
4. **Decision problems, decision regions, regret, and Value of Information**: linear expected reward
   `PaperLib.ProbabilityTheory.expectedReward`, optimal value
   `PaperLib.ProbabilityTheory.optimalValue` (convexity, subdifferentials, and piecewise-affine / PL
   structure via `TauCeti.IsPiecewiseAffineOn` and `TauCeti.IsPLOn`), convex polyhedral and compact
   decision regions `PaperLib.ProbabilityTheory.decisionRegion` and
   `PaperLib.ProbabilityTheory.interiorDecisionRegion`, expected regret
   `PaperLib.ProbabilityTheory.regret` identified with the optimal-value Bregman divergence
   `PaperLib.ProbabilityTheory.bregmanDiv_optimalValue_eq_regret`, Value of Information
   `PaperLib.ProbabilityTheory.valueOfInfo` (nonnegativity, single-region vanishing, marginal data
   processing `PaperLib.ProbabilityTheory.valueOfInfo_comp_fst_le` and
   `PaperLib.ProbabilityTheory.valueOfInfo_comp_snd_le`, and exact equivalence with Mathlib's
   `ProbabilityTheory.riskIncrease`).
5. **Nontrivial `Fin 2` witnesses**: binary symmetric observation channels
   `PaperLib.ProbabilityTheory.binarySignalChannel` and matching rewards
   `PaperLib.ProbabilityTheory.binarySignalReward` with strictly positive Value of Information
   `PaperLib.ProbabilityTheory.valueOfInfo_binarySignal_pos`, contrasted with zero Value of
   Information for uninformative channels
   (`PaperLib.ProbabilityTheory.valueOfInfo_uninformative_eq_zero`).

## Main declarations

- `PaperLib.ProbabilityTheory.ObsChannel`, `PaperLib.ProbabilityTheory.ObsChannel.deterministic`,
  `PaperLib.ProbabilityTheory.ObsChannel.uninformative`,
  `PaperLib.ProbabilityTheory.ObsChannel.prod`, `PaperLib.ProbabilityTheory.ObsChannel.fst`,
  `PaperLib.ProbabilityTheory.ObsChannel.snd`, `PaperLib.ProbabilityTheory.ObsChannel.IsCondIndep`,
  `PaperLib.ProbabilityTheory.ObsChannel.toKernel`,
  `PaperLib.ProbabilityTheory.ObsChannel.isMarkovKernel_toKernel`.
- `PaperLib.ProbabilityTheory.marginalProb`, `PaperLib.ProbabilityTheory.discretePosterior`,
  `PaperLib.ProbabilityTheory.totalPosterior`, `PaperLib.ProbabilityTheory.expectedPost`,
  `PaperLib.ProbabilityTheory.sum_marginalProb_mul_totalPosterior_eq`,
  `PaperLib.ProbabilityTheory.sum_marginalProb_smul_totalPosterior_eq`.
- `PaperLib.ProbabilityTheory.beliefPairing`, `PaperLib.ProbabilityTheory.bregmanDiv`,
  `PaperLib.ProbabilityTheory.bregmanDiv_nonneg_of_mem_subdifferential`,
  `PaperLib.ProbabilityTheory.bregmanDiv_nonneg_of_mem_subdifferential_on`,
  `PaperLib.ProbabilityTheory.jensenGap`, `PaperLib.ProbabilityTheory.expectedBregmanDiv`,
  `PaperLib.ProbabilityTheory.expectedBregmanDiv_eq_jensenGap`,
  `PaperLib.ProbabilityTheory.jensenGap_nonneg_of_convexOn`,
  `PaperLib.ProbabilityTheory.jensenGap_eq_zero_of_affineOn`,
  `PaperLib.ProbabilityTheory.jensenGap_pos_of_strictConvexOn`.
- `PaperLib.ProbabilityTheory.expectedReward`, `PaperLib.ProbabilityTheory.optimalValue`,
  `PaperLib.ProbabilityTheory.decisionRegion`, `PaperLib.ProbabilityTheory.interiorDecisionRegion`,
  `PaperLib.ProbabilityTheory.isConvexPolyhedron_decisionRegion`,
  `PaperLib.ProbabilityTheory.convex_decisionRegion`,
  `PaperLib.ProbabilityTheory.isClosed_decisionRegion`,
  `PaperLib.ProbabilityTheory.isCompact_decisionRegion`,
  `PaperLib.ProbabilityTheory.convexOn_optimalValue`,
  `PaperLib.ProbabilityTheory.expectedReward_mem_subdifferential_optimalValue`,
  `PaperLib.ProbabilityTheory.expectedReward_mem_subdifferential_optimalValue_of_mem`,
  `PaperLib.ProbabilityTheory.nonempty_subdifferential_optimalValue`,
  `PaperLib.ProbabilityTheory.isPiecewiseAffineOn_optimalValue`,
  `PaperLib.ProbabilityTheory.isPLOn_optimalValue`, `PaperLib.ProbabilityTheory.regret`,
  `PaperLib.ProbabilityTheory.bregmanDiv_optimalValue_eq_regret`,
  `PaperLib.ProbabilityTheory.bregmanDiv_optimalValue_eq_regret_of_mem`,
  `PaperLib.ProbabilityTheory.valueOfInfo`,
  `PaperLib.ProbabilityTheory.valueOfInfo_eq_expectedPost_regret`,
  `PaperLib.ProbabilityTheory.valueOfInfo_nonneg`,
  `PaperLib.ProbabilityTheory.valueOfInfo_eq_zero_of_forall_mem_decisionRegion`,
  `PaperLib.ProbabilityTheory.valueOfInfo_comp_fst_le`,
  `PaperLib.ProbabilityTheory.valueOfInfo_comp_snd_le`,
  `PaperLib.ProbabilityTheory.ofReal_valueOfInfo_eq_riskIncrease`.
- `PaperLib.ProbabilityTheory.binarySignalChannel`, `PaperLib.ProbabilityTheory.binarySignalReward`,
  `PaperLib.ProbabilityTheory.valueOfInfo_binarySignal_pos`,
  `PaperLib.ProbabilityTheory.exists_valueOfInfo_pos_fin_two`,
  `PaperLib.ProbabilityTheory.valueOfInfo_uninformative_eq_zero`.

## References

* Nidhish Shah, Shaurjya Mandal, Asfandyar Azhar, *All Substitution Is Local*, arXiv:2604.01443
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology TauCeti

/-! ### Observation channels -/

section ObservationChannels

/-- A finite observation channel (Markov transition matrix) mapping hidden states $s \in S$
to discrete probability distributions over observations $o \in O$. -/
@[ext]
structure ObsChannel (S O : Type*) [Fintype S] [Fintype O] where
  /-- Transition probability $k(o \mid s)$ of observing $o \in O$ given state $s \in S$. -/
  prob : S → O → ℝ
  /-- Every transition probability $k(o \mid s)$ is nonnegative. -/
  nonneg : ∀ s o, 0 ≤ prob s o
  /-- For each state $s \in S$, the transition probabilities sum to $1$ over $o \in O$. -/
  sum_eq_one : ∀ s, ∑ o, prob s o = 1

attribute [simp] ObsChannel.sum_eq_one

namespace ObsChannel

variable {S O O₁ O₂ : Type*} [Fintype S] [Fintype O] [Fintype O₁] [Fintype O₂]

/-- For every state $s \in S$, the row `k.prob s` of an observation channel is a finite
probability distribution on $O$. -/
lemma isProbDist_prob (k : ObsChannel S O) (s : S) : IsProbDist (k.prob s) :=
  ⟨k.nonneg s, k.sum_eq_one s⟩

/-- Every transition probability `k.prob s o` of an observation channel is nonnegative. -/
@[simp]
lemma prob_nonneg (k : ObsChannel S O) (s : S) (o : O) : 0 ≤ k.prob s o :=
  k.nonneg s o

/-- Every transition probability `k.prob s o` of an observation channel is at most $1$. -/
@[simp]
lemma prob_le_one (k : ObsChannel S O) (s : S) (o : O) : k.prob s o ≤ 1 :=
  (k.isProbDist_prob s).le_one o

/-- Every transition probability `k.prob s o` of an observation channel lies in $[0, 1]$. -/
lemma prob_mem_Icc (k : ObsChannel S O) (s : S) (o : O) : k.prob s o ∈ Set.Icc 0 1 :=
  (k.isProbDist_prob s).mem_Icc o

/-- Any observation channel with a nonempty state space $S$ has a nonempty observation space $O$. -/
lemma nonempty_outcome (k : ObsChannel S O) [Nonempty S] : Nonempty O :=
  (k.isProbDist_prob (Classical.arbitrary S)).nonempty

/-- The deterministic observation channel induced by a map $f : S \to O$, assigning unit
mass to $o = f(s)$ and zero elsewhere. -/
def deterministic [DecidableEq O] (f : S → O) : ObsChannel S O where
  prob s o := if o = f s then 1 else 0
  nonneg s o := by split_ifs <;> norm_num
  sum_eq_one s := by simp

/-- Unfolding formula for `ObsChannel.deterministic`. -/
lemma deterministic_def [DecidableEq O] (f : S → O) :
    deterministic f =
      { prob := fun s o ↦ if o = f s then 1 else 0
        nonneg := fun s o ↦ by split_ifs <;> norm_num
        sum_eq_one := fun s ↦ by simp } :=
  (rfl)

/-- Pointwise evaluation of the transition probabilities of `ObsChannel.deterministic`. -/
@[simp, grind =]
lemma deterministic_prob_apply [DecidableEq O] (f : S → O) (s : S) (o : O) :
    (deterministic f).prob s o = if o = f s then 1 else 0 :=
  (rfl)

/-- The uninformative observation channel emitting every observation $o \in O$ with
state-independent probability $\mu(o)$ for a distribution $\mu$ on $O$. -/
def uninformative (μ : O → ℝ) (hμ : IsProbDist μ) : ObsChannel S O where
  prob _ o := μ o
  nonneg _ o := hμ.nonneg o
  sum_eq_one _ := hμ.sum_eq_one

/-- Unfolding formula for `ObsChannel.uninformative`. -/
lemma uninformative_def (μ : O → ℝ) (hμ : IsProbDist μ) :
    uninformative (S := S) μ hμ =
      { prob := fun _ o ↦ μ o
        nonneg := fun _ o ↦ hμ.nonneg o
        sum_eq_one := fun _ ↦ hμ.sum_eq_one } :=
  (rfl)

/-- Pointwise evaluation of the transition probabilities of `ObsChannel.uninformative`. -/
@[simp, grind =]
lemma uninformative_prob_apply (μ : O → ℝ) (hμ : IsProbDist μ) (s : S) (o : O) :
    (uninformative (S := S) μ hμ).prob s o = μ o :=
  (rfl)

/-- The conditionally independent product channel $k_1 \otimes k_2$ on $O_1 \times O_2$ with
probabilities $(k_1 \otimes k_2)((o_1, o_2) \mid s) = k_1(o_1 \mid s) k_2(o_2 \mid s)$. -/
def prod (k₁ : ObsChannel S O₁) (k₂ : ObsChannel S O₂) : ObsChannel S (O₁ × O₂) where
  prob s o := k₁.prob s o.1 * k₂.prob s o.2
  nonneg s o := mul_nonneg (k₁.nonneg s o.1) (k₂.nonneg s o.2)
  sum_eq_one s := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, k₁.sum_eq_one, k₂.sum_eq_one, one_mul]

/-- Unfolding formula for `ObsChannel.prod`. -/
lemma prod_def (k₁ : ObsChannel S O₁) (k₂ : ObsChannel S O₂) :
    k₁.prod k₂ =
      { prob := fun s o ↦ k₁.prob s o.1 * k₂.prob s o.2
        nonneg := fun s o ↦ mul_nonneg (k₁.nonneg s o.1) (k₂.nonneg s o.2)
        sum_eq_one := fun s ↦ by
          rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, k₁.sum_eq_one, k₂.sum_eq_one,
            one_mul] } :=
  (rfl)

/-- Pointwise evaluation of the transition probabilities of `ObsChannel.prod`. -/
@[simp, grind =]
lemma prod_prob_apply (k₁ : ObsChannel S O₁) (k₂ : ObsChannel S O₂) (s : S) (o : O₁ × O₂) :
    (k₁.prod k₂).prob s o = k₁.prob s o.1 * k₂.prob s o.2 :=
  (rfl)

/-- The first marginal observation channel $k_1(o_1 \mid s) = \sum_{o_2} k((o_1, o_2) \mid s)$
of a joint channel $k$ on $O_1 \times O_2$. -/
def fst (k : ObsChannel S (O₁ × O₂)) : ObsChannel S O₁ where
  prob s o₁ := ∑ o₂, k.prob s (o₁, o₂)
  nonneg s o₁ := Finset.sum_nonneg fun o₂ _ ↦ k.nonneg s (o₁, o₂)
  sum_eq_one s := by
    rw [← Fintype.sum_prod_type]
    exact k.sum_eq_one s

/-- Unfolding formula for `ObsChannel.fst`. -/
lemma fst_def (k : ObsChannel S (O₁ × O₂)) :
    k.fst =
      { prob := fun s o₁ ↦ ∑ o₂, k.prob s (o₁, o₂)
        nonneg := fun s o₁ ↦ Finset.sum_nonneg fun o₂ _ ↦ k.nonneg s (o₁, o₂)
        sum_eq_one := fun s ↦ by
          rw [← Fintype.sum_prod_type]
          exact k.sum_eq_one s } :=
  (rfl)

/-- Pointwise evaluation of the transition probabilities of `ObsChannel.fst`. -/
@[simp, grind =]
lemma fst_prob_apply (k : ObsChannel S (O₁ × O₂)) (s : S) (o₁ : O₁) :
    k.fst.prob s o₁ = ∑ o₂, k.prob s (o₁, o₂) :=
  (rfl)

/-- The second marginal observation channel $k_2(o_2 \mid s) = \sum_{o_1} k((o_1, o_2) \mid s)$
of a joint channel $k$ on $O_1 \times O_2$. -/
def snd (k : ObsChannel S (O₁ × O₂)) : ObsChannel S O₂ where
  prob s o₂ := ∑ o₁, k.prob s (o₁, o₂)
  nonneg s o₂ := Finset.sum_nonneg fun o₁ _ ↦ k.nonneg s (o₁, o₂)
  sum_eq_one s := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact k.sum_eq_one s

/-- Unfolding formula for `ObsChannel.snd`. -/
lemma snd_def (k : ObsChannel S (O₁ × O₂)) :
    k.snd =
      { prob := fun s o₂ ↦ ∑ o₁, k.prob s (o₁, o₂)
        nonneg := fun s o₂ ↦ Finset.sum_nonneg fun o₁ _ ↦ k.nonneg s (o₁, o₂)
        sum_eq_one := fun s ↦ by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type]
          exact k.sum_eq_one s } :=
  (rfl)

/-- Pointwise evaluation of the transition probabilities of `ObsChannel.snd`. -/
@[simp, grind =]
lemma snd_prob_apply (k : ObsChannel S (O₁ × O₂)) (s : S) (o₂ : O₂) :
    k.snd.prob s o₂ = ∑ o₁, k.prob s (o₁, o₂) :=
  (rfl)

/-- The first marginal of a product channel $k_1 \otimes k_2$ recovers $k_1$. -/
@[simp, grind =]
lemma fst_prod (k₁ : ObsChannel S O₁) (k₂ : ObsChannel S O₂) :
    (k₁.prod k₂).fst = k₁ := by
  ext s o₁
  simp [← Finset.mul_sum]

/-- The second marginal of a product channel $k_1 \otimes k_2$ recovers $k_2$. -/
@[simp, grind =]
lemma snd_prod (k₁ : ObsChannel S O₁) (k₂ : ObsChannel S O₂) :
    (k₁.prod k₂).snd = k₂ := by
  ext s o₂
  simp [← Finset.sum_mul]

/-- A joint observation channel $k$ on $O_1 \times O_2$ is conditionally independent given the
state $s \in S$ if $k = k.\mathrm{fst}.\mathrm{prod}\, k.\mathrm{snd}$, i.e.,
$k((o_1, o_2) \mid s) = k_1(o_1 \mid s) k_2(o_2 \mid s)$ for all $s, o_1, o_2$. -/
def IsCondIndep (k : ObsChannel S (O₁ × O₂)) : Prop :=
  k = k.fst.prod k.snd

/-- Unfolding formula for `ObsChannel.IsCondIndep`. -/
lemma isCondIndep_def (k : ObsChannel S (O₁ × O₂)) :
    k.IsCondIndep = (k = k.fst.prod k.snd) :=
  (rfl)

/-- Pointwise factorization characterization of conditional independence for joint channels. -/
lemma isCondIndep_iff (k : ObsChannel S (O₁ × O₂)) :
    k.IsCondIndep ↔ ∀ s o₁ o₂, k.prob s (o₁, o₂) = k.fst.prob s o₁ * k.snd.prob s o₂ := by
  rw [isCondIndep_def, ObsChannel.ext_iff, funext_iff]
  simp only [funext_iff, Prod.forall, prod_prob_apply]

/-- Every product channel $k_1 \otimes k_2$ is conditionally independent. -/
@[simp]
lemma isCondIndep_prod (k₁ : ObsChannel S O₁) (k₂ : ObsChannel S O₂) :
    (k₁.prod k₂).IsCondIndep := by
  rw [isCondIndep_def, fst_prod, snd_prod]

/-- The Markov kernel $S \rightsquigarrow O$ associated to a finite observation channel
$k : \mathrm{ObsChannel}\, S\, O$ on discrete measurable spaces. -/
noncomputable def toKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace O]
    (k : ObsChannel S O) : Kernel S O where
  toFun s := (k.isProbDist_prob s).toPMF.toMeasure
  measurable' := Measurable.of_discrete

/-- Unfolding formula for `ObsChannel.toKernel`. -/
lemma toKernel_def [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace O]
    (k : ObsChannel S O) :
    k.toKernel =
      { toFun := fun s ↦ (k.isProbDist_prob s).toPMF.toMeasure
        measurable' := Measurable.of_discrete } :=
  (rfl)

/-- Evaluation of `ObsChannel.toKernel` at a state $s \in S$. -/
lemma toKernel_apply [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace O]
    (k : ObsChannel S O) (s : S) :
    k.toKernel s = (k.isProbDist_prob s).toPMF.toMeasure :=
  (rfl)

/-- Singleton measure evaluation for `ObsChannel.toKernel`. -/
@[simp, grind =]
lemma toKernel_apply_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (k : ObsChannel S O) (s : S) (o : O) :
    k.toKernel s {o} = ENNReal.ofReal (k.prob s o) := by
  rw [toKernel_apply, PMF.toMeasure_apply_singleton _ o (measurableSet_singleton o),
    IsProbDist.toPMF_apply]

/-- Lebesgue integration against `ObsChannel.toKernel k s` reduces to a finite sum over $O$. -/
lemma lintegral_toKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (k : ObsChannel S O) (s : S) (f : O → ℝ≥0∞) :
    ∫⁻ o, f o ∂(k.toKernel s) = ∑ o, ENNReal.ofReal (k.prob s o) * f o := by
  rw [lintegral_fintype]
  simp_rw [toKernel_apply_singleton, mul_comm]

/-- The kernel `ObsChannel.toKernel k` associated to any finite observation channel $k$ is a
Markov kernel. -/
instance isMarkovKernel_toKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace O]
    (k : ObsChannel S O) : IsMarkovKernel k.toKernel :=
  ⟨fun s ↦ PMF.toMeasure.isProbabilityMeasure (k.isProbDist_prob s).toPMF⟩

end ObsChannel

end ObservationChannels

/-! ### Marginals, Bayesian posteriors, and martingale identity -/

section PosteriorMartingale

variable {S O : Type*} [Fintype S] [Fintype O]

/-- The marginal observation probability $m_{b, k}(o) = \sum_{s \in S} k(o \mid s) b(s)$
induced by a belief vector $b : S \to \mathbb{R}$ and observation channel $k$. -/
def marginalProb (b : S → ℝ) (k : ObsChannel S O) (o : O) : ℝ :=
  ∑ s, k.prob s o * b s

/-- Unfolding formula for `PaperLib.ProbabilityTheory.marginalProb`. -/
lemma marginalProb_def (b : S → ℝ) (k : ObsChannel S O) (o : O) :
    marginalProb b k o = ∑ s, k.prob s o * b s :=
  (rfl)

/-- Marginal observation probabilities are nonnegative whenever $b$ is pointwise nonnegative. -/
lemma marginalProb_nonneg {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (k : ObsChannel S O) (o : O) :
    0 ≤ marginalProb b k o :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (k.nonneg s o) (hb s)

/-- The total marginal probability mass over $O$ equals the total mass of $b$ over $S$. -/
lemma sum_marginalProb_eq (b : S → ℝ) (k : ObsChannel S O) :
    ∑ o, marginalProb b k o = ∑ s, b s := by
  simp_rw [marginalProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, k.sum_eq_one, one_mul]

/-- The marginal observation distribution induced by a probability distribution $b$ and an
observation channel $k$ is a probability distribution on $O$. -/
lemma isProbDist_marginalProb {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O) :
    IsProbDist (marginalProb b k) :=
  ⟨marginalProb_nonneg hb.nonneg k, (sum_marginalProb_eq b k).trans hb.sum_eq_one⟩

/-- For every prior probability distribution $b$ and observation channel $k$, there exists an
observation $o \in O$ with strictly positive marginal probability. -/
lemma exists_marginalProb_pos {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O) :
    ∃ o, 0 < marginalProb b k o :=
  (isProbDist_marginalProb hb k).exists_pos

/-- The Bayesian posterior distribution $b(\cdot \mid o)$ given observation $o \in O$ with
nonzero marginal probability $m_{b, k}(o) \ne 0$. -/
noncomputable def discretePosterior (b : S → ℝ) (k : ObsChannel S O) (o : O)
    (_hmarg : marginalProb b k o ≠ 0) : S → ℝ :=
  fun s ↦ k.prob s o * b s / marginalProb b k o

/-- Unfolding formula for `PaperLib.ProbabilityTheory.discretePosterior`. -/
lemma discretePosterior_def (b : S → ℝ) (k : ObsChannel S O) (o : O)
    (hmarg : marginalProb b k o ≠ 0) :
    discretePosterior b k o hmarg = fun s ↦ k.prob s o * b s / marginalProb b k o :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.discretePosterior`. -/
@[simp, grind =]
lemma discretePosterior_apply (b : S → ℝ) (k : ObsChannel S O) (o : O)
    (hmarg : marginalProb b k o ≠ 0) (s : S) :
    discretePosterior b k o hmarg s = k.prob s o * b s / marginalProb b k o :=
  (rfl)

/-- Whenever $b$ is pointwise nonnegative and $m_{b, k}(o) \ne 0$, the Bayesian posterior
`discretePosterior b k o hmarg` is a probability distribution on $S$. -/
lemma isProbDist_discretePosterior {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (k : ObsChannel S O) (o : O)
    (hmarg : marginalProb b k o ≠ 0) :
    IsProbDist (discretePosterior b k o hmarg) := by
  refine ⟨fun s ↦ div_nonneg (mul_nonneg (k.nonneg s o) (hb s))
    (marginalProb_nonneg hb k o), ?_⟩
  simp_rw [discretePosterior_apply, ← Finset.sum_div, ← marginalProb_def, div_self hmarg]

/-- The totalized Bayesian posterior $B'(o) \in \mathbb{R}^S$, equal to `discretePosterior b k o h`
when $m_{b, k}(o) \ne 0$ and falling back to the prior $b$ when $m_{b, k}(o) = 0$. -/
noncomputable def totalPosterior (b : S → ℝ) (k : ObsChannel S O) (o : O) : S → ℝ :=
  @dite (S → ℝ) (marginalProb b k o = 0) (Classical.propDecidable _)
    (fun _ ↦ b) (fun h ↦ discretePosterior b k o h)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.totalPosterior`. -/
lemma totalPosterior_def (b : S → ℝ) (k : ObsChannel S O) (o : O) :
    totalPosterior b k o =
      @dite (S → ℝ) (marginalProb b k o = 0) (Classical.propDecidable _)
        (fun _ ↦ b) (fun h ↦ discretePosterior b k o h) :=
  (rfl)

/-- When $m_{b, k}(o) \ne 0$, `totalPosterior` agrees with `discretePosterior`. -/
@[simp]
lemma totalPosterior_of_ne_zero {b : S → ℝ} {k : ObsChannel S O} {o : O}
    (h : marginalProb b k o ≠ 0) :
    totalPosterior b k o = discretePosterior b k o h := by
  classical
  exact dite_eq_right h

/-- On outcomes $o$ with zero marginal probability, `totalPosterior` falls back to the prior $b$. -/
@[simp]
lemma totalPosterior_of_eq_zero {b : S → ℝ} {k : ObsChannel S O} {o : O}
    (h : marginalProb b k o = 0) :
    totalPosterior b k o = b := by
  classical
  exact dite_eq_left h

/-- For any prior probability distribution $b$, the totalized posterior `totalPosterior b k o`
is a probability distribution on $S$ for every outcome $o \in O$. -/
lemma isProbDist_totalPosterior {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O) (o : O) :
    IsProbDist (totalPosterior b k o) := by
  classical
  by_cases h : marginalProb b k o = 0
  · rw [totalPosterior_of_eq_zero h]
    exact hb
  · rw [totalPosterior_of_ne_zero h]
    exact isProbDist_discretePosterior hb.nonneg k o h

/-- The prior expectation $\mathbb{E}_{o \sim m_{b, k}}[f(B'(o))]$ of a function $f$ evaluated at
the totalized posterior belief. -/
noncomputable def expectedPost (f : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) : ℝ :=
  ∑ o, marginalProb b k o * f (totalPosterior b k o)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.expectedPost`. -/
lemma expectedPost_def (f : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) :
    expectedPost f b k = ∑ o, marginalProb b k o * f (totalPosterior b k o) :=
  (rfl)

/-- Dependent-conditional expansion of `PaperLib.ProbabilityTheory.expectedPost` omitting
zero-probability outcomes. -/
lemma expectedPost_eq_sum_dite (f : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) :
    expectedPost f b k =
      ∑ o, @dite ℝ (marginalProb b k o = 0) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h ↦ marginalProb b k o * f (discretePosterior b k o h)) := by
  classical
  rw [expectedPost_def]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  by_cases h : marginalProb b k o = 0
  · rw [totalPosterior_of_eq_zero h, dite_eq_left h, h, zero_mul]
  · rw [totalPosterior_of_ne_zero h, dite_eq_right h]

/-- Posterior expectation of a constant function equals that constant whenever $b$ is a probability
distribution. -/
lemma expectedPost_const (c : ℝ) {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O) :
    expectedPost (fun _ ↦ c) b k = c := by
  rw [expectedPost_def, ← Finset.sum_mul, sum_marginalProb_eq, hb.sum_eq_one, one_mul]

/-- Posterior expectation is additive in the integrand. -/
lemma expectedPost_add (f g : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) :
    expectedPost (fun p ↦ f p + g p) b k = expectedPost f b k + expectedPost g b k := by
  simp_rw [expectedPost_def, mul_add, Finset.sum_add_distrib]

/-- Posterior expectation commutes with subtraction. -/
lemma expectedPost_sub (f g : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) :
    expectedPost (fun p ↦ f p - g p) b k = expectedPost f b k - expectedPost g b k := by
  simp_rw [expectedPost_def, mul_sub, Finset.sum_sub_distrib]

private lemma marginalProb_mul_totalPosterior_eq {b : S → ℝ} (hb : ∀ s, 0 ≤ b s)
    (k : ObsChannel S O) (o : O) (s : S) :
    marginalProb b k o * totalPosterior b k o s = k.prob s o * b s := by
  classical
  by_cases h : marginalProb b k o = 0
  · rw [totalPosterior_of_eq_zero h, h, zero_mul]
    have hsum : ∑ s', k.prob s' o * b s' = 0 := h
    have hterm : k.prob s o * b s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ mul_nonneg (k.nonneg s' o) (hb s')).mp hsum
        s (Finset.mem_univ s)
    exact hterm.symm
  · rw [totalPosterior_of_ne_zero h, discretePosterior_apply, mul_div_cancel₀ _ h]

/-- **Bayesian posterior martingale identity** (coordinatewise): for any nonnegative belief vector
$b$, the prior expectation of the posterior coordinate $B'(o)(s)$ equals $b(s)$. -/
theorem sum_marginalProb_mul_totalPosterior_eq {b : S → ℝ} (hb : ∀ s, 0 ≤ b s)
    (k : ObsChannel S O) (s : S) :
    ∑ o, marginalProb b k o * totalPosterior b k o s = b s := by
  simp_rw [marginalProb_mul_totalPosterior_eq hb k _ s, ← Finset.sum_mul, k.sum_eq_one, one_mul]

/-- **Bayesian posterior martingale identity** (vector form): the prior expectation of the
posterior belief vector $B'(o)$ recovers the prior $b$. -/
theorem sum_marginalProb_smul_totalPosterior_eq {b : S → ℝ} (hb : ∀ s, 0 ≤ b s)
    (k : ObsChannel S O) :
    ∑ o, marginalProb b k o • totalPosterior b k o = b := by
  ext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_marginalProb_mul_totalPosterior_eq hb k s

end PosteriorMartingale

/-! ### Subgradient Bregman divergence and Jensen gap -/

section BregmanJensen

/-- The canonical Euclidean inner-product pairing $\langle x, y \rangle = \sum_{s \in S} x(s) y(s)$
on $\mathbb{R}^S$. -/
def beliefPairing (S : Type*) [Fintype S] : (S → ℝ) →ₗ[ℝ] (S → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : S → ℝ ↦ ∑ s, x s * y s)
    (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [Finset.mul_sum, mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [Finset.mul_sum, mul_left_comm])

/-- Unfolding formula for `PaperLib.ProbabilityTheory.beliefPairing`. -/
lemma beliefPairing_def (S : Type*) [Fintype S] :
    beliefPairing S =
      LinearMap.mk₂ ℝ (fun x y : S → ℝ ↦ ∑ s, x s * y s)
        (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
        (fun c x y ↦ by simp [Finset.mul_sum, mul_assoc])
        (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
        (fun c x y ↦ by simp [Finset.mul_sum, mul_left_comm]) :=
  (rfl)

variable {S O : Type*} [Fintype S] [Fintype O]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.beliefPairing`. -/
@[simp, grind =]
lemma beliefPairing_apply (x y : S → ℝ) :
    beliefPairing S x y = ∑ s, x s * y s :=
  (rfl)

/-- The subgradient Bregman divergence
$D_\varphi^\xi(p \| q) = \varphi(p) - \varphi(q) - \sum_{s \in S} \xi(s) (p(s) - q(s))$
of $\varphi : \mathbb{R}^S \to \mathbb{R}$ from $p$ to $q$ with subgradient $\xi$. -/
def bregmanDiv (φ : (S → ℝ) → ℝ) (ξ p q : S → ℝ) : ℝ :=
  φ p - φ q - ∑ s, ξ s * (p s - q s)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.bregmanDiv`. -/
lemma bregmanDiv_def (φ : (S → ℝ) → ℝ) (ξ p q : S → ℝ) :
    bregmanDiv φ ξ p q = φ p - φ q - ∑ s, ξ s * (p s - q s) :=
  (rfl)

/-- The Bregman divergence from $p$ to itself vanishes identically. -/
@[simp, grind =]
lemma bregmanDiv_self (φ : (S → ℝ) → ℝ) (ξ p : S → ℝ) :
    bregmanDiv φ ξ p p = 0 := by
  simp [bregmanDiv_def]

/-- Adding a constant to $\varphi$ leaves the Bregman divergence unchanged. -/
lemma bregmanDiv_add_const (φ : (S → ℝ) → ℝ) (c : ℝ) (ξ p q : S → ℝ) :
    bregmanDiv (fun x ↦ φ x + c) ξ p q = bregmanDiv φ ξ p q := by
  simp only [bregmanDiv_def]
  ring

private lemma beliefPairing_sub_comm (p q ξ : S → ℝ) :
    beliefPairing S (p - q) ξ = ∑ s, ξ s * (p s - q s) := by
  simp only [beliefPairing_apply, Pi.sub_apply]
  refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- If $\xi$ belongs to the global subdifferential of $\varphi$ at $q$, then the Bregman
divergence $D_\varphi^\xi(p \| q)$ is nonnegative for every $p$. -/
lemma bregmanDiv_nonneg_of_mem_subdifferential {φ : (S → ℝ) → ℝ} {ξ p q : S → ℝ}
    (hξ : ξ ∈ TauCeti.subdifferential (beliefPairing S) (fun x ↦ (φ x : EReal)) q) :
    0 ≤ bregmanDiv φ ξ p q := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (beliefPairing S) φ).mp hξ p
  rw [bregmanDiv_def, ← beliefPairing_sub_comm]
  linarith

/-- If $\xi$ belongs to the restricted subdifferential of $\varphi$ on $\Omega$ at $q \in \Omega$,
then the Bregman divergence $D_\varphi^\xi(p \| q)$ is nonnegative for every $p \in \Omega$. -/
lemma bregmanDiv_nonneg_of_mem_subdifferential_on {Ω : Set (S → ℝ)}
    [DecidablePred (· ∈ Ω)] {φ : (S → ℝ) → ℝ} {ξ p q : S → ℝ}
    (hp : p ∈ Ω) (hq : q ∈ Ω)
    (hξ : ξ ∈ TauCeti.subdifferential (beliefPairing S)
      (fun x ↦ if x ∈ Ω then (φ x : EReal) else ⊤) q) :
    0 ≤ bregmanDiv φ ξ p q := by
  have hsub := (TauCeti.mem_subdifferential_ite_iff (beliefPairing S) hq).mp hξ p hp
  rw [bregmanDiv_def, ← beliefPairing_sub_comm]
  linarith

/-- The Jensen gap $\mathrm{JensenGap}(\varphi, b, k) = \mathbb{E}[\varphi(B')] - \varphi(b)$
of a function $\varphi : \mathbb{R}^S \to \mathbb{R}$ under prior $b$ and channel $k$. -/
noncomputable def jensenGap (φ : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) : ℝ :=
  expectedPost φ b k - φ b

/-- Unfolding formula for `PaperLib.ProbabilityTheory.jensenGap`. -/
lemma jensenGap_def (φ : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) :
    jensenGap φ b k = expectedPost φ b k - φ b :=
  (rfl)

/-- Adding a constant to $\varphi$ leaves the Jensen gap unchanged on probability distributions. -/
lemma jensenGap_add_const (φ : (S → ℝ) → ℝ) (c : ℝ) {b : S → ℝ} (hb : IsProbDist b)
    (k : ObsChannel S O) :
    jensenGap (fun p ↦ φ p + c) b k = jensenGap φ b k := by
  rw [jensenGap_def, jensenGap_def, expectedPost_add, expectedPost_const c hb k]
  ring

/-- The Jensen gap is linear under subtraction of functions. -/
lemma jensenGap_sub (φ ψ : (S → ℝ) → ℝ) (b : S → ℝ) (k : ObsChannel S O) :
    jensenGap (fun p ↦ φ p - ψ p) b k = jensenGap φ b k - jensenGap ψ b k := by
  rw [jensenGap_def, jensenGap_def, jensenGap_def, expectedPost_sub]
  ring

/-- The expected Bregman divergence $\mathbb{E}_{o \sim m_{b, k}}[D_\varphi^\xi(B'(o) \| b)]$
from the totalized posterior belief to the prior belief $b$. -/
noncomputable def expectedBregmanDiv (φ : (S → ℝ) → ℝ) (ξ : S → ℝ) (b : S → ℝ)
    (k : ObsChannel S O) : ℝ :=
  expectedPost (fun p ↦ bregmanDiv φ ξ p b) b k

/-- Unfolding formula for `PaperLib.ProbabilityTheory.expectedBregmanDiv`. -/
lemma expectedBregmanDiv_def (φ : (S → ℝ) → ℝ) (ξ : S → ℝ) (b : S → ℝ)
    (k : ObsChannel S O) :
    expectedBregmanDiv φ ξ b k = expectedPost (fun p ↦ bregmanDiv φ ξ p b) b k :=
  (rfl)

/-- **Bregman–Jensen martingale identity**: for any function $\varphi$, vector $\xi$, and prior
probability distribution $b$, the expected Bregman divergence $\mathbb{E}[D_\varphi^\xi(B' \| b)]$
equals the Jensen gap $\mathbb{E}[\varphi(B')] - \varphi(b)$. -/
theorem expectedBregmanDiv_eq_jensenGap (φ : (S → ℝ) → ℝ) (ξ : S → ℝ) {b : S → ℝ}
    (hb : IsProbDist b) (k : ObsChannel S O) :
    expectedBregmanDiv φ ξ b k = jensenGap φ b k := by
  rw [expectedBregmanDiv_def, expectedPost_def, jensenGap_def, expectedPost_def]
  have hmarg : ∑ o, marginalProb b k o = 1 :=
    (sum_marginalProb_eq b k).trans hb.sum_eq_one
  have hlin : ∑ o, marginalProb b k o * ∑ s, ξ s * (totalPosterior b k o s - b s) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hterm : ∑ o, marginalProb b k o * (ξ s * (totalPosterior b k o s - b s)) =
        ξ s * ((∑ o, marginalProb b k o * totalPosterior b k o s) -
          (∑ o, marginalProb b k o) * b s) := by
      rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      ring
    rw [hterm, sum_marginalProb_mul_totalPosterior_eq hb.nonneg k s, hmarg, one_mul, sub_self,
      mul_zero]
  calc ∑ o, marginalProb b k o * bregmanDiv φ ξ (totalPosterior b k o) b
      = ∑ o, (marginalProb b k o * φ (totalPosterior b k o) - marginalProb b k o * φ b -
          marginalProb b k o * ∑ s, ξ s * (totalPosterior b k o s - b s)) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [bregmanDiv_def]
        ring
    _ = (∑ o, marginalProb b k o * φ (totalPosterior b k o)) -
          (∑ o, marginalProb b k o) * φ b -
          ∑ o, marginalProb b k o * ∑ s, ξ s * (totalPosterior b k o s - b s) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = (∑ o, marginalProb b k o * φ (totalPosterior b k o)) - φ b := by
        rw [hmarg, one_mul, hlin, sub_zero]

/-- **Convex Jensen inequality for posteriors**: if $\varphi$ is convex on $\Omega$ and every
totalized posterior lies in $\Omega$, then the Jensen gap of $\varphi$ is nonnegative. -/
theorem jensenGap_nonneg_of_convexOn {Ω : Set (S → ℝ)} {φ : (S → ℝ) → ℝ}
    (hφ : ConvexOn ℝ Ω φ) {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O)
    (hpost : ∀ o, totalPosterior b k o ∈ Ω) :
    0 ≤ jensenGap φ b k := by
  have hle := hφ.map_sum_le (t := Finset.univ)
    (fun o _ ↦ marginalProb_nonneg hb.nonneg k o)
    ((sum_marginalProb_eq b k).trans hb.sum_eq_one)
    (fun o _ ↦ hpost o)
  rw [sum_marginalProb_smul_totalPosterior_eq hb.nonneg k] at hle
  simp_rw [smul_eq_mul] at hle
  rw [jensenGap_def, expectedPost_def]
  exact sub_nonneg.mpr hle

private theorem jensenGap_nonpos_of_concaveOn {Ω : Set (S → ℝ)} {φ : (S → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ Ω φ) {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O)
    (hpost : ∀ o, totalPosterior b k o ∈ Ω) :
    jensenGap φ b k ≤ 0 := by
  have hle := hφ.le_map_sum (t := Finset.univ)
    (fun o _ ↦ marginalProb_nonneg hb.nonneg k o)
    ((sum_marginalProb_eq b k).trans hb.sum_eq_one)
    (fun o _ ↦ hpost o)
  rw [sum_marginalProb_smul_totalPosterior_eq hb.nonneg k] at hle
  simp_rw [smul_eq_mul] at hle
  rw [jensenGap_def, expectedPost_def]
  exact sub_nonpos.mpr hle

/-- **Affine Jensen equality for posteriors**: if $\varphi$ preserves convex combinations on a
convex set $\Omega$ containing all totalized posteriors, then the Jensen gap of $\varphi$ is
zero. -/
theorem jensenGap_eq_zero_of_affineOn {Ω : Set (S → ℝ)} {φ : (S → ℝ) → ℝ}
    (hΩ : Convex ℝ Ω)
    (haff : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      φ (a • x + b • y) = a • φ x + b • φ y)
    {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O)
    (hpost : ∀ o, totalPosterior b k o ∈ Ω) :
    jensenGap φ b k = 0 := by
  obtain ⟨hconv, hconc⟩ := (hΩ.convexOn_and_concaveOn_iff).mpr haff
  exact le_antisymm
    (jensenGap_nonpos_of_concaveOn hconc hb k hpost)
    (jensenGap_nonneg_of_convexOn hconv hb k hpost)

/-- **Strict convex Jensen inequality for posteriors**: if $\varphi$ is strictly convex on
$\Omega$, all totalized posteriors lie in $\Omega$, and two positive-probability outcomes induce
distinct posteriors, then the Jensen gap of $\varphi$ is strictly positive. -/
theorem jensenGap_pos_of_strictConvexOn {Ω : Set (S → ℝ)} {φ : (S → ℝ) → ℝ}
    (hφ : StrictConvexOn ℝ Ω φ) {b : S → ℝ} (hb : IsProbDist b) (k : ObsChannel S O)
    (hpost : ∀ o, totalPosterior b k o ∈ Ω)
    (hne : ∃ o₁ o₂, marginalProb b k o₁ ≠ 0 ∧ marginalProb b k o₂ ≠ 0 ∧
      totalPosterior b k o₁ ≠ totalPosterior b k o₂) :
    0 < jensenGap φ b k := by
  obtain ⟨o₁, o₂, ho₁, ho₂, hne12⟩ := hne
  have hlt := (hφ.map_sum_lt_iff_of_nonneg (t := Finset.univ)
    (fun o _ ↦ marginalProb_nonneg hb.nonneg k o)
    ((sum_marginalProb_eq b k).trans hb.sum_eq_one)
    (fun o _ ↦ hpost o)).mpr ⟨o₁, Finset.mem_univ o₁, o₂, Finset.mem_univ o₂, ho₁, ho₂, hne12⟩
  rw [sum_marginalProb_smul_totalPosterior_eq hb.nonneg k] at hlt
  simp_rw [smul_eq_mul] at hlt
  rw [jensenGap_def, expectedPost_def]
  exact sub_pos.mpr hlt

end BregmanJensen

/-! ### Finite-action decision problems, decision regions, regret, and Value of Information -/

section DecisionRegions

variable {S A : Type*} [Fintype S]

/-- The expected reward $\langle R(a, \cdot), b \rangle = \sum_{s \in S} R(a, s) b(s)$
of taking action $a \in A$ under belief vector $b : S \to \mathbb{R}$. -/
def expectedReward (R : A → S → ℝ) (a : A) (b : S → ℝ) : ℝ :=
  ∑ s, R a s * b s

/-- Unfolding formula for `PaperLib.ProbabilityTheory.expectedReward`. -/
lemma expectedReward_def (R : A → S → ℝ) (a : A) (b : S → ℝ) :
    expectedReward R a b = ∑ s, R a s * b s :=
  (rfl)

private def expectedRewardCLM (R : A → S → ℝ) (a : A) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ s, R a s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s

private lemma expectedRewardCLM_apply (R : A → S → ℝ) (a : A) (b : S → ℝ) :
    expectedRewardCLM R a b = expectedReward R a b := by
  simp [expectedRewardCLM, expectedReward_def]

private lemma expectedReward_le_of_isProbDist {R : A → S → ℝ} {b : S → ℝ} (hb : IsProbDist b)
    {M : ℝ} (hM : ∀ a s, R a s ≤ M) (a : A) :
    expectedReward R a b ≤ M := by
  calc expectedReward R a b
      = ∑ s, R a s * b s := rfl
    _ ≤ ∑ s, M * b s :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hM a s) (hb.nonneg s)
    _ = M := by rw [← Finset.mul_sum, hb.sum_eq_one, mul_one]

/-- The decision region $\mathcal{D}_a \subseteq \Delta(S)$ of probability distributions $b$
on which action $a \in A$ achieves the maximal expected reward. -/
def decisionRegion (R : A → S → ℝ) (a : A) : Set (S → ℝ) :=
  {b | IsProbDist b ∧ ∀ a', expectedReward R a' b ≤ expectedReward R a b}

/-- Unfolding formula for `PaperLib.ProbabilityTheory.decisionRegion`. -/
lemma decisionRegion_def (R : A → S → ℝ) (a : A) :
    decisionRegion R a = {b | IsProbDist b ∧ ∀ a', expectedReward R a' b ≤ expectedReward R a b} :=
  (rfl)

/-- Membership characterization for `PaperLib.ProbabilityTheory.decisionRegion`. -/
@[grind =]
lemma mem_decisionRegion_iff (R : A → S → ℝ) (a : A) (b : S → ℝ) :
    b ∈ decisionRegion R a ↔ IsProbDist b ∧ ∀ a', expectedReward R a' b ≤ expectedReward R a b :=
  Iff.rfl

/-- The strict interior decision region $\mathcal{D}_a^\circ \subseteq \Delta(S)$ of probability
distributions on which action $a \in A$ is uniquely optimal. -/
def interiorDecisionRegion (R : A → S → ℝ) (a : A) : Set (S → ℝ) :=
  {b | IsProbDist b ∧ ∀ a', a' ≠ a → expectedReward R a' b < expectedReward R a b}

/-- Unfolding formula for `PaperLib.ProbabilityTheory.interiorDecisionRegion`. -/
lemma interiorDecisionRegion_def (R : A → S → ℝ) (a : A) :
    interiorDecisionRegion R a =
      {b | IsProbDist b ∧ ∀ a', a' ≠ a → expectedReward R a' b < expectedReward R a b} :=
  (rfl)

/-- Membership characterization for `PaperLib.ProbabilityTheory.interiorDecisionRegion`. -/
@[grind =]
lemma mem_interiorDecisionRegion_iff (R : A → S → ℝ) (a : A) (b : S → ℝ) :
    b ∈ interiorDecisionRegion R a ↔
      IsProbDist b ∧ ∀ a', a' ≠ a → expectedReward R a' b < expectedReward R a b :=
  Iff.rfl

/-- Every strict interior decision region is contained in the corresponding decision region. -/
lemma interiorDecisionRegion_subset_decisionRegion (R : A → S → ℝ) (a : A) :
    interiorDecisionRegion R a ⊆ decisionRegion R a := by
  intro b hb
  refine ⟨hb.1, fun a' ↦ ?_⟩
  rcases eq_or_ne a' a with rfl | hne
  · exact le_rfl
  · exact (hb.2 a' hne).le

/-- The decision regions $\{\mathcal{D}_a\}_{a \in A}$ cover the probability simplex $\Delta(S)$. -/
lemma exists_mem_decisionRegion_of_isProbDist [Finite A] [Nonempty A] (R : A → S → ℝ)
    {b : S → ℝ} (hb : IsProbDist b) :
    ∃ a, b ∈ decisionRegion R a := by
  have := Fintype.ofFinite A
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun a ↦ expectedReward R a b) Finset.univ_nonempty
  exact ⟨a, hb, fun a' ↦ ha a' (Finset.mem_univ a')⟩

/-- Every decision region $\mathcal{D}_a$ is a convex polyhedron in $\mathbb{R}^S$. -/
theorem isConvexPolyhedron_decisionRegion [Finite A] (R : A → S → ℝ) (a : A) :
    TauCeti.IsConvexPolyhedron (decisionRegion R a) := by
  let projCLM : S → (S → ℝ) →L[ℝ] ℝ := fun s ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s
  let sumCLM : (S → ℝ) →L[ℝ] ℝ := ∑ s, projCLM s
  let oneCAM : (S → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (S → ℝ) 1
  let ineq : S ⊕ Bool ⊕ A → (S → ℝ) →ᴬ[ℝ] ℝ
    | Sum.inl s => (-projCLM s).toContinuousAffineMap
    | Sum.inr (Sum.inl true) => sumCLM.toContinuousAffineMap - oneCAM
    | Sum.inr (Sum.inl false) => oneCAM - sumCLM.toContinuousAffineMap
    | Sum.inr (Sum.inr a') =>
      (expectedRewardCLM R a' - expectedRewardCLM R a).toContinuousAffineMap
  have hset : decisionRegion R a = {b | ∀ i, ineq i b ≤ 0} := by
    ext b
    simp only [mem_decisionRegion_iff, isProbDist_iff, Set.mem_ofPred_eq, Sum.forall,
      Bool.forall_bool]
    have hsum : sumCLM b = ∑ s, b s := by simp [sumCLM, projCLM]
    constructor
    · rintro ⟨⟨hnonneg, htot⟩, hopt⟩
      refine ⟨fun s ↦ ?_, ⟨?_, ?_⟩, fun a' ↦ ?_⟩
      · simp [ineq, projCLM, hnonneg s]
      · simp [ineq, oneCAM, hsum, htot]
      · simp [ineq, oneCAM, hsum, htot]
      · simp [ineq, expectedRewardCLM_apply, hopt a']
    · rintro ⟨h1, ⟨h2f, h2t⟩, h3⟩
      refine ⟨⟨fun s ↦ ?_, ?_⟩, fun a' ↦ ?_⟩
      · simpa [ineq, projCLM] using h1 s
      · have hf : 1 ≤ sumCLM b := by simpa [ineq, oneCAM] using h2f
        have ht : sumCLM b ≤ 1 := by simpa [ineq, oneCAM] using h2t
        linarith [hsum]
      · simpa [ineq, expectedRewardCLM_apply] using h3 a'
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall ineq

/-- Every decision region $\mathcal{D}_a$ is a convex subset of $\mathbb{R}^S$. -/
lemma convex_decisionRegion [Finite A] (R : A → S → ℝ) (a : A) :
    Convex ℝ (decisionRegion R a) :=
  (isConvexPolyhedron_decisionRegion R a).convex

/-- Every decision region $\mathcal{D}_a$ is a closed subset of $\mathbb{R}^S$. -/
lemma isClosed_decisionRegion [Finite A] (R : A → S → ℝ) (a : A) :
    IsClosed (decisionRegion R a) :=
  (isConvexPolyhedron_decisionRegion R a).isClosed

/-- Every decision region $\mathcal{D}_a$ is a compact subset of $\mathbb{R}^S$. -/
lemma isCompact_decisionRegion [Finite A] (R : A → S → ℝ) (a : A) :
    IsCompact (decisionRegion R a) :=
  (isCompact_univ_pi fun _ : S ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_decisionRegion R a) fun _ hb s _ ↦ hb.1.mem_Icc s

end DecisionRegions

section DecisionProblems

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A] [Nonempty A]

/-- The Bayes-optimal expected reward $V^*(b) = \max_{a \in A} \langle R(a, \cdot), b \rangle$
at belief vector $b : S \to \mathbb{R}$. -/
def optimalValue (R : A → S → ℝ) (b : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ expectedReward R a b

/-- Unfolding formula for `PaperLib.ProbabilityTheory.optimalValue`. -/
lemma optimalValue_def (R : A → S → ℝ) (b : S → ℝ) :
    optimalValue R b = Finset.univ.sup' Finset.univ_nonempty fun a ↦ expectedReward R a b :=
  (rfl)

/-- The expected reward of every action $a \in A$ is bounded above by `optimalValue R b`. -/
lemma expectedReward_le_optimalValue (R : A → S → ℝ) (a : A) (b : S → ℝ) :
    expectedReward R a b ≤ optimalValue R b :=
  Finset.le_sup' (fun a' ↦ expectedReward R a' b) (Finset.mem_univ a)

/-- Characterization of upper bounds on `optimalValue R b`. -/
lemma optimalValue_le_iff {R : A → S → ℝ} {b : S → ℝ} {c : ℝ} :
    optimalValue R b ≤ c ↔ ∀ a, expectedReward R a b ≤ c := by
  simp [optimalValue_def]

/-- At every belief vector $b$, there exists an action $a \in A$ attaining `optimalValue R b`. -/
lemma exists_eq_optimalValue (R : A → S → ℝ) (b : S → ℝ) :
    ∃ a, optimalValue R b = expectedReward R a b := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun a ↦ expectedReward R a b
  exact ⟨a, ha⟩

/-- On the decision region $\mathcal{D}_a$, `optimalValue R` agrees with `expectedReward R a`. -/
lemma optimalValue_eq_expectedReward_of_mem_decisionRegion {R : A → S → ℝ}
    {a : A} {b : S → ℝ} (hb : b ∈ decisionRegion R a) :
    optimalValue R b = expectedReward R a b :=
  le_antisymm (Finset.sup'_le _ _ fun a' _ ↦ hb.2 a') (expectedReward_le_optimalValue R a b)

/-- The Bayes-optimal value function $b \mapsto V^*(b)$ is convex on $\mathbb{R}^S$. -/
theorem convexOn_optimalValue (R : A → S → ℝ) :
    ConvexOn ℝ Set.univ (optimalValue R) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ t₁ t₂ ht₁ ht₂ _ ↦ ?_⟩
  rw [optimalValue_def, Finset.sup'_le_iff]
  intro a _
  have hlin : expectedReward R a (t₁ • b₁ + t₂ • b₂) =
      t₁ * expectedReward R a b₁ + t₂ * expectedReward R a b₂ := by
    simp [expectedReward_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (expectedReward_le_optimalValue R a b₁) ht₁)
    (mul_le_mul_of_nonneg_left (expectedReward_le_optimalValue R a b₂) ht₂)

/-- If action $a$ achieves the optimal value at belief $b$, then the reward vector $R(a, \cdot)$
belongs to the subdifferential of `optimalValue R` at $b$. -/
lemma expectedReward_mem_subdifferential_optimalValue {R : A → S → ℝ}
    {a : A} {b : S → ℝ} (hb : optimalValue R b = expectedReward R a b) :
    R a ∈ TauCeti.subdifferential (beliefPairing S) (fun x ↦ (optimalValue R x : EReal)) b := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro b'
  have hpair : beliefPairing S (b' - b) (R a) = expectedReward R a b' - expectedReward R a b := by
    simp [expectedReward_def, mul_comm]
  rw [hb, hpair, add_sub_cancel]
  exact expectedReward_le_optimalValue R a b'

/-- If belief $b$ lies in the decision region $\mathcal{D}_a$, then the reward vector
$R(a, \cdot)$ belongs to the subdifferential of `optimalValue R` at $b$. -/
lemma expectedReward_mem_subdifferential_optimalValue_of_mem {R : A → S → ℝ}
    {a : A} {b : S → ℝ} (hb : b ∈ decisionRegion R a) :
    R a ∈ TauCeti.subdifferential (beliefPairing S) (fun x ↦ (optimalValue R x : EReal)) b :=
  expectedReward_mem_subdifferential_optimalValue
    (optimalValue_eq_expectedReward_of_mem_decisionRegion hb)

/-- At every belief $b \in \mathbb{R}^S$, the subdifferential of `optimalValue R` is nonempty. -/
lemma nonempty_subdifferential_optimalValue (R : A → S → ℝ) (b : S → ℝ) :
    (TauCeti.subdifferential (beliefPairing S)
      (fun x ↦ (optimalValue R x : EReal)) b).Nonempty := by
  obtain ⟨a, ha⟩ := exists_eq_optimalValue R b
  exact ⟨R a, expectedReward_mem_subdifferential_optimalValue ha⟩

/-- The Bayes-optimal value function $b \mapsto V^*(b)$ is piecewise affine on $\mathbb{R}^S$
in the sense of `TauCeti.IsPiecewiseAffineOn`. -/
theorem isPiecewiseAffineOn_optimalValue (R : A → S → ℝ) :
    TauCeti.IsPiecewiseAffineOn (optimalValue R) (Set.univ : Set (S → ℝ)) := by
  let f : A → (S → ℝ) →ᴬ[ℝ] ℝ := fun a ↦ (expectedRewardCLM R a).toContinuousAffineMap
  let C : A → Set (S → ℝ) := fun a ↦ {b | ∀ a', f a' b ≤ f a b}
  have hC : ∀ a, TauCeti.IsConvexPolyhedron (C a) := by
    intro a
    have heq : C a = {b | ∀ a', (f a' - f a) b ≤ 0} := by
      ext b
      simp [C]
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall _
  have hcov : (Set.univ : Set (S → ℝ)) ⊆ ⋃ a, C a := by
    intro b _
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a ↦ f a b) Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨a, fun a' ↦ ha a' (Finset.mem_univ a')⟩
  refine TauCeti.isPiecewiseAffineOn_of_finite (C := C) (A := f) hC hcov fun a b hb ↦ ?_
  have hb' : ∀ a', expectedReward R a' b ≤ expectedReward R a b := by
    intro a'
    simpa [f, expectedRewardCLM_apply] using hb.2 a'
  rw [optimalValue_def]
  simpa [f, expectedRewardCLM_apply] using
    le_antisymm (Finset.sup'_le _ _ fun a' _ ↦ hb' a') (expectedReward_le_optimalValue R a b)

/-- The Bayes-optimal value function $b \mapsto V^*(b)$ is piecewise linear on $\mathbb{R}^S$
in the sense of `TauCeti.IsPLOn`. -/
theorem isPLOn_optimalValue (R : A → S → ℝ) :
    TauCeti.IsPLOn (optimalValue R) (Set.univ : Set (S → ℝ)) :=
  (isPiecewiseAffineOn_optimalValue R).isPLOn

/-- The expected regret $\mathrm{Regret}(a, b) = V^*(b) - \langle R(a, \cdot), b \rangle$
of choosing action $a \in A$ at belief $b \in \mathbb{R}^S$. -/
def regret (R : A → S → ℝ) (a : A) (b : S → ℝ) : ℝ :=
  optimalValue R b - expectedReward R a b

/-- Unfolding formula for `PaperLib.ProbabilityTheory.regret`. -/
lemma regret_def (R : A → S → ℝ) (a : A) (b : S → ℝ) :
    regret R a b = optimalValue R b - expectedReward R a b :=
  (rfl)

/-- Expected regret is always nonnegative. -/
lemma regret_nonneg (R : A → S → ℝ) (a : A) (b : S → ℝ) :
    0 ≤ regret R a b :=
  sub_nonneg.mpr (expectedReward_le_optimalValue R a b)

/-- Expected regret vanishes on the decision region $\mathcal{D}_a$. -/
lemma regret_eq_zero_of_mem_decisionRegion {R : A → S → ℝ} {a : A}
    {b : S → ℝ} (hb : b ∈ decisionRegion R a) :
    regret R a b = 0 := by
  rw [regret_def, optimalValue_eq_expectedReward_of_mem_decisionRegion hb, sub_self]

/-- **Bregman–regret identity**: when action $a$ is Bayes-optimal at belief $b$ (in particular,
for $b \in \mathcal{D}_a$), the Bregman divergence of `optimalValue R` with subgradient
$R(a, \cdot)$ from $b'$ to $b$ equals the expected regret `regret R a b'`. -/
theorem bregmanDiv_optimalValue_eq_regret {R : A → S → ℝ} {a : A}
    {b b' : S → ℝ} (hb : optimalValue R b = expectedReward R a b) :
    bregmanDiv (optimalValue R) (R a) b' b = regret R a b' := by
  rw [bregmanDiv_def, regret_def, hb]
  have hsum : ∑ s, R a s * (b' s - b s) = expectedReward R a b' - expectedReward R a b := by
    simp [expectedReward_def, mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  ring

/-- On the decision region $\mathcal{D}_a$, the Bregman divergence of `optimalValue R` with
subgradient $R(a, \cdot)$ from $b'$ to $b$ equals `regret R a b'`. -/
lemma bregmanDiv_optimalValue_eq_regret_of_mem {R : A → S → ℝ} {a : A}
    {b b' : S → ℝ} (hb : b ∈ decisionRegion R a) :
    bregmanDiv (optimalValue R) (R a) b' b = regret R a b' :=
  bregmanDiv_optimalValue_eq_regret (optimalValue_eq_expectedReward_of_mem_decisionRegion hb)

/-- The Value of Information $\mathrm{VoI}(R, k, b) = \mathbb{E}[V^*(B')] - V^*(b)$ of
observing channel $k$ under prior belief $b$. -/
noncomputable def valueOfInfo (R : A → S → ℝ) (k : ObsChannel S O) (b : S → ℝ) : ℝ :=
  expectedPost (optimalValue R) b k - optimalValue R b

/-- Unfolding formula for `PaperLib.ProbabilityTheory.valueOfInfo`. -/
lemma valueOfInfo_def (R : A → S → ℝ) (k : ObsChannel S O) (b : S → ℝ) :
    valueOfInfo R k b = expectedPost (optimalValue R) b k - optimalValue R b :=
  (rfl)

/-- `valueOfInfo R k b` is definitionally the Jensen gap of `optimalValue R`. -/
lemma valueOfInfo_eq_jensenGap (R : A → S → ℝ) (k : ObsChannel S O) (b : S → ℝ) :
    valueOfInfo R k b = jensenGap (optimalValue R) b k :=
  (rfl)

/-- **Expected-regret representation of Value of Information**: whenever $a$ is Bayes-optimal at
prior $b \in \mathcal{D}_a$, $\mathrm{VoI}(R, k, b) = \mathbb{E}[\mathrm{Regret}(a, B')]$. -/
theorem valueOfInfo_eq_expectedPost_regret {R : A → S → ℝ} {a : A} {b : S → ℝ}
    (hb : b ∈ decisionRegion R a) (k : ObsChannel S O) :
    valueOfInfo R k b = expectedPost (regret R a) b k := by
  rw [valueOfInfo_eq_jensenGap, ← expectedBregmanDiv_eq_jensenGap (optimalValue R) (R a) hb.1 k,
    expectedBregmanDiv_def, expectedPost_def, expectedPost_def]
  exact Finset.sum_congr rfl fun o _ ↦ by rw [bregmanDiv_optimalValue_eq_regret_of_mem hb]

/-- **Nonnegativity of Value of Information**: for any prior probability distribution $b$ and
observation channel $k$, $\mathrm{VoI}(R, k, b) \ge 0$. -/
theorem valueOfInfo_nonneg (R : A → S → ℝ) (k : ObsChannel S O)
    {b : S → ℝ} (hb : IsProbDist b) :
    0 ≤ valueOfInfo R k b := by
  rw [valueOfInfo_eq_jensenGap]
  exact jensenGap_nonneg_of_convexOn (convexOn_optimalValue R) hb k fun _ ↦ Set.mem_univ _

/-- If every totalized posterior belief $B'(o)$ lies in the same decision region $\mathcal{D}_a$,
then the Value of Information is zero. -/
theorem valueOfInfo_eq_zero_of_forall_mem_decisionRegion (R : A → S → ℝ)
    (k : ObsChannel S O) {b : S → ℝ} (hb : IsProbDist b) (a : A)
    (hmem : ∀ o, totalPosterior b k o ∈ decisionRegion R a) :
    valueOfInfo R k b = 0 := by
  rw [valueOfInfo_eq_jensenGap]
  refine jensenGap_eq_zero_of_affineOn (convex_decisionRegion R a)
    (fun x hx y hy t₁ t₂ ht₁ ht₂ ht ↦ ?_) hb k hmem
  have hxy : t₁ • x + t₂ • y ∈ decisionRegion R a :=
    convex_decisionRegion R a hx hy ht₁ ht₂ ht
  rw [optimalValue_eq_expectedReward_of_mem_decisionRegion hxy,
    optimalValue_eq_expectedReward_of_mem_decisionRegion hx,
    optimalValue_eq_expectedReward_of_mem_decisionRegion hy]
  simp only [expectedReward_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ by ring

private lemma sup'_add_const (f : A → ℝ) (d : ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun a ↦ f a + d) =
      Finset.univ.sup' Finset.univ_nonempty f + d := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine le_antisymm
    (Finset.sup'_le _ _ fun a _ ↦ add_le_add (Finset.le_sup' f (Finset.mem_univ a)) le_rfl) ?_
  calc Finset.univ.sup' Finset.univ_nonempty f + d
      = f a₀ + d := by rw [ha₀]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun a ↦ f a + d :=
      Finset.le_sup' (fun a ↦ f a + d) (Finset.mem_univ a₀)

/-- Adding a constant $c \in \mathbb{R}$ to all rewards leaves the Value of Information unchanged
on probability distributions. -/
lemma valueOfInfo_add_const (R : A → S → ℝ) (c : ℝ) (k : ObsChannel S O)
    {b : S → ℝ} (hb : IsProbDist b) :
    valueOfInfo (fun a s ↦ R a s + c) k b = valueOfInfo R k b := by
  have hopt : ∀ {p : S → ℝ}, IsProbDist p →
      optimalValue (fun a s ↦ R a s + c) p = optimalValue R p + c := by
    intro p hp
    simp only [optimalValue_def]
    have hexp : ∀ a, expectedReward (fun a s ↦ R a s + c) a p = expectedReward R a p + c := by
      intro a
      simp [expectedReward_def, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one]
    simp_rw [hexp, sup'_add_const]
  rw [valueOfInfo_def, valueOfInfo_def, expectedPost_def, expectedPost_def, hopt hb]
  have hpost : ∑ o, marginalProb b k o *
      optimalValue (fun a s ↦ R a s + c) (totalPosterior b k o) =
      ∑ o, marginalProb b k o * (optimalValue R (totalPosterior b k o) + c) :=
    Finset.sum_congr rfl fun o _ ↦ by rw [hopt (isProbDist_totalPosterior hb k o)]
  rw [hpost]
  have hmarg : ∑ o, marginalProb b k o = 1 := (sum_marginalProb_eq b k).trans hb.sum_eq_one
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmarg, one_mul]
  ring

/-- **Marginal data-processing inequality (first coordinate)**: observing only the first
coordinate $k.\mathrm{fst}$ of a joint channel $k : \mathrm{ObsChannel}\, S\, (O_1 \times O_2)$
never exceeds the Value of Information of the full joint channel $k$. -/
theorem valueOfInfo_comp_fst_le {O₁ O₂ : Type*} [Fintype O₁] [Fintype O₂]
    (R : A → S → ℝ) (k : ObsChannel S (O₁ × O₂)) {b : S → ℝ} (hb : IsProbDist b) :
    valueOfInfo R k.fst b ≤ valueOfInfo R k b := by
  rw [valueOfInfo_def, valueOfInfo_def]
  refine sub_le_sub_right ?_ (optimalValue R b)
  rw [expectedPost_def, expectedPost_def, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun o₁ _ ↦ ?_
  have hmarg_fst : marginalProb b k.fst o₁ = ∑ o₂, marginalProb b k (o₁, o₂) := by
    simp_rw [marginalProb_def, ObsChannel.fst_prob_apply, Finset.sum_mul]
    exact Finset.sum_comm
  set m₁ := marginalProb b k.fst o₁
  have hm₁_nonneg : 0 ≤ m₁ := marginalProb_nonneg hb.nonneg k.fst o₁
  by_cases hm₁ : m₁ = 0
  · rw [hm₁, zero_mul]
    have hzero : ∀ o₂, marginalProb b k (o₁, o₂) = 0 := fun o₂ ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun o₂' _ ↦
        marginalProb_nonneg hb.nonneg k (o₁, o₂')).mp (hmarg_fst.symm.trans hm₁)
        o₂ (Finset.mem_univ o₂)
    simp [hzero]
  · let w : O₂ → ℝ := fun o₂ ↦ marginalProb b k (o₁, o₂) / m₁
    have hw_nonneg : ∀ o₂ ∈ Finset.univ, 0 ≤ w o₂ := fun o₂ _ ↦
      div_nonneg (marginalProb_nonneg hb.nonneg k (o₁, o₂)) hm₁_nonneg
    have hw_sum : ∑ o₂ ∈ Finset.univ, w o₂ = 1 := by
      rw [← Finset.sum_div, ← hmarg_fst, div_self hm₁]
    have hw_bary :
        ∑ o₂ ∈ Finset.univ, w o₂ • totalPosterior b k (o₁, o₂) = totalPosterior b k.fst o₁ := by
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, div_mul_eq_mul_div,
        ← Finset.sum_div]
      simp_rw [marginalProb_mul_totalPosterior_eq hb.nonneg k _ s, ← Finset.sum_mul]
      rw [← ObsChannel.fst_prob_apply, totalPosterior_of_ne_zero hm₁, discretePosterior_apply]
    have hjensen := (convexOn_optimalValue R).map_sum_le
      (p := fun o₂ ↦ totalPosterior b k (o₁, o₂)) hw_nonneg hw_sum fun _ _ ↦ Set.mem_univ _
    rw [hw_bary] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hm₁_nonneg
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun o₂ _ ↦ ?_)
    simp only [smul_eq_mul, w, ← mul_assoc, mul_div_cancel₀ _ hm₁]

private def swapChannel {O₁ O₂ : Type*} [Fintype O₁] [Fintype O₂]
    (k : ObsChannel S (O₁ × O₂)) : ObsChannel S (O₂ × O₁) where
  prob s o := k.prob s (o.2, o.1)
  nonneg s o := k.nonneg s (o.2, o.1)
  sum_eq_one s := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fintype.sum_prod_type]
    exact k.sum_eq_one s

private lemma fst_swapChannel {O₁ O₂ : Type*} [Fintype O₁] [Fintype O₂]
    (k : ObsChannel S (O₁ × O₂)) : (swapChannel k).fst = k.snd := by
  ext s o₂
  rfl

private lemma valueOfInfo_swapChannel {O₁ O₂ : Type*} [Fintype O₁] [Fintype O₂]
    (R : A → S → ℝ) (k : ObsChannel S (O₁ × O₂)) (b : S → ℝ) :
    valueOfInfo R (swapChannel k) b = valueOfInfo R k b := by
  classical
  rw [valueOfInfo_def, valueOfInfo_def, expectedPost_def, expectedPost_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm O₂ O₁) _ _ fun ⟨o₂, o₁⟩ ↦ ?_
  have hmarg : marginalProb b (swapChannel k) (o₂, o₁) = marginalProb b k (o₁, o₂) := rfl
  have hpost : totalPosterior b (swapChannel k) (o₂, o₁) = totalPosterior b k (o₁, o₂) := by
    by_cases h : marginalProb b k (o₁, o₂) = 0
    · have h' : marginalProb b (swapChannel k) (o₂, o₁) = 0 := h
      rw [totalPosterior_of_eq_zero h', totalPosterior_of_eq_zero h]
    · have h' : marginalProb b (swapChannel k) (o₂, o₁) ≠ 0 := h
      rw [totalPosterior_of_ne_zero h', totalPosterior_of_ne_zero h]
      ext s
      rfl
  rw [Equiv.prodComm_apply, Prod.swap_prod_mk, hmarg, hpost]

/-- **Marginal data-processing inequality (second coordinate)**: observing only the second
coordinate $k.\mathrm{snd}$ of a joint channel $k : \mathrm{ObsChannel}\, S\, (O_1 \times O_2)$
never exceeds the Value of Information of the full joint channel $k$. -/
theorem valueOfInfo_comp_snd_le {O₁ O₂ : Type*} [Fintype O₁] [Fintype O₂]
    (R : A → S → ℝ) (k : ObsChannel S (O₁ × O₂)) {b : S → ℝ} (hb : IsProbDist b) :
    valueOfInfo R k.snd b ≤ valueOfInfo R k b := by
  rw [← fst_swapChannel k, ← valueOfInfo_swapChannel R k b]
  exact valueOfInfo_comp_fst_le R (swapChannel k) hb

private lemma optimalValue_le_of_isProbDist {R : A → S → ℝ} {b : S → ℝ}
    (hb : IsProbDist b) {M : ℝ} (hM : ∀ a s, R a s ≤ M) :
    optimalValue R b ≤ M :=
  optimalValue_le_iff.mpr fun a ↦ expectedReward_le_of_isProbDist hb hM a

private lemma ofReal_sum_prob_mul_sub {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw : IsProbDist w) {M : ℝ} (hf : ∀ i, f i ≤ M) :
    (∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (M - f i)) =
      ENNReal.ofReal (M - ∑ i, w i * f i) := by
  simp_rw [← ENNReal.ofReal_mul (hw.nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw.nonneg i) (sub_nonneg.mpr (hf i))]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- **Bridge to Mathlib's DeGroot risk increase**: for any uniform upper bound $M$ on the
reward matrix $R$ and prior probability distribution $b$, `ENNReal.ofReal (valueOfInfo R k b)`
equals `ProbabilityTheory.riskIncrease` for the shifted nonnegative loss
$\ell(s, a) = \mathrm{ofReal}(M - R(a, s))$, the kernel `k.toKernel`, and the prior measure
`hb.toPMF.toMeasure`. -/
theorem ofReal_valueOfInfo_eq_riskIncrease
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (R : A → S → ℝ) (k : ObsChannel S O) {b : S → ℝ} (hb : IsProbDist b)
    (M : ℝ) (hM : ∀ a s, R a s ≤ M) :
    ENNReal.ofReal (valueOfInfo R k b) =
      riskIncrease (fun s a ↦ ENNReal.ofReal (M - R a s))
        k.toKernel hb.toPMF.toMeasure := by
  let ℓ : S → A → ℝ≥0∞ := fun s a ↦ ENNReal.ofReal (M - R a s)
  let π : Measure S := hb.toPMF.toMeasure
  have hπ : IsProbabilityMeasure π := PMF.toMeasure.isProbabilityMeasure hb.toPMF
  have hℓ : Measurable (Function.uncurry ℓ) := Measurable.of_discrete
  rw [riskIncrease_eq_iInf_sub hℓ k.toKernel π]
  have hπ_lintegral : ∀ f : S → ℝ≥0∞, ∫⁻ s, f s ∂π = ∑ s, ENNReal.ofReal (b s) * f s := by
    intro f
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s), IsProbDist.toPMF_apply,
      mul_comm]
  have hprior_int : ∀ a, ∫⁻ s, ℓ s a ∂π = ENNReal.ofReal (M - expectedReward R a b) := by
    intro a
    rw [hπ_lintegral, ofReal_sum_prob_mul_sub hb (fun s ↦ hM a s)]
    congr 2
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hprior_inf : (⨅ a : A, ∫⁻ s, ℓ s a ∂π) = ENNReal.ofReal (M - optimalValue R b) := by
    simp_rw [hprior_int]
    refine le_antisymm ?_ (le_iInf fun a ↦ ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (expectedReward_le_optimalValue R a b) M))
    obtain ⟨a₀, ha₀⟩ := exists_eq_optimalValue R b
    exact iInf_le_of_le a₀ (by rw [ha₀])
  have havg : ∀ (κ : Kernel O A) [IsMarkovKernel κ],
      avgRisk ℓ k.toKernel κ π =
        ∑ o, ENNReal.ofReal (marginalProb b k o) *
          ∫⁻ a, ENNReal.ofReal (M - expectedReward R a (totalPosterior b k o)) ∂(κ o) := by
    intro κ _
    rw [avgRisk]
    simp_rw [Kernel.lintegral_comp κ k.toKernel _ Measurable.of_discrete, k.lintegral_toKernel,
      hπ_lintegral, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have hinner : ∑ s, ENNReal.ofReal (b s) * (ENNReal.ofReal (k.prob s o) *
        ∫⁻ a, ℓ s a ∂(κ o)) =
        ∫⁻ a, ∑ s, ENNReal.ofReal (k.prob s o * b s) * ℓ s a ∂(κ o) := by
      calc ∑ s, ENNReal.ofReal (b s) * (ENNReal.ofReal (k.prob s o) * ∫⁻ a, ℓ s a ∂(κ o))
          = ∑ s, ENNReal.ofReal (k.prob s o * b s) * ∑ a, ℓ s a * κ o {a} := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (hb.nonneg s), mul_comm (b s) (k.prob s o),
              lintegral_fintype]
        _ = ∑ s, ∑ a, ENNReal.ofReal (k.prob s o * b s) * ℓ s a * κ o {a} := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [Finset.mul_sum, mul_assoc]
        _ = ∑ a, (∑ s, ENNReal.ofReal (k.prob s o * b s) * ℓ s a) * κ o {a} := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_mul]
        _ = ∫⁻ a, ∑ s, ENNReal.ofReal (k.prob s o * b s) * ℓ s a ∂(κ o) :=
            (lintegral_fintype _).symm
    rw [hinner]
    have hintegrand : ∀ a, (∑ s, ENNReal.ofReal (k.prob s o * b s) * ℓ s a) =
        ENNReal.ofReal (marginalProb b k o) *
          ENNReal.ofReal (M - expectedReward R a (totalPosterior b k o)) := by
      intro a
      have hpost := isProbDist_totalPosterior hb k o
      rw [← ENNReal.ofReal_mul (marginalProb_nonneg hb.nonneg k o)]
      simp_rw [ℓ, ← ENNReal.ofReal_mul (mul_nonneg (k.nonneg _ o) (hb.nonneg _))]
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦
        mul_nonneg (mul_nonneg (k.nonneg s o) (hb.nonneg s)) (sub_nonneg.mpr (hM a s))]
      congr 1
      simp_rw [← marginalProb_mul_totalPosterior_eq hb.nonneg k o _, mul_assoc, ← Finset.mul_sum,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpost.sum_eq_one, one_mul,
        expectedReward_def]
      rw [mul_sub]
      congr 2
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    simp_rw [hintegrand]
    exact lintegral_const_mul _ Measurable.of_discrete
  have hpost_eq : ∑ o, ENNReal.ofReal (marginalProb b k o) *
      ENNReal.ofReal (M - optimalValue R (totalPosterior b k o)) =
      ENNReal.ofReal (M - expectedPost (optimalValue R) b k) :=
    ofReal_sum_prob_mul_sub (isProbDist_marginalProb hb k)
      (fun o ↦ optimalValue_le_of_isProbDist (isProbDist_totalPosterior hb k o) hM)
  have hbayes : bayesRisk ℓ k.toKernel π =
      ENNReal.ofReal (M - expectedPost (optimalValue R) b k) := by
    refine le_antisymm ?_ (le_iInf₂ fun κ hκ ↦ ?_)
    · choose aOpt haOpt using fun o ↦ exists_eq_optimalValue R (totalPosterior b k o)
      refine (bayesRisk_le_avgRisk ℓ k.toKernel
        (Kernel.deterministic aOpt Measurable.of_discrete) π).trans_eq ?_
      rw [havg (Kernel.deterministic aOpt Measurable.of_discrete)]
      simp_rw [Kernel.lintegral_deterministic Measurable.of_discrete, ← haOpt]
      exact hpost_eq
    · rw [havg κ, ← hpost_eq]
      refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
      have hconst : ENNReal.ofReal (M - optimalValue R (totalPosterior b k o)) =
          ∫⁻ _ : A, ENNReal.ofReal (M - optimalValue R (totalPosterior b k o)) ∂(κ o) := by
        simp [lintegral_const, measure_univ]
      rw [hconst]
      exact lintegral_mono fun a ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (expectedReward_le_optimalValue R a (totalPosterior b k o)) M)
  have hexp_nonneg : 0 ≤ M - expectedPost (optimalValue R) b k := by
    have hsum_le : expectedPost (optimalValue R) b k ≤ M := by
      calc expectedPost (optimalValue R) b k
          = ∑ o, marginalProb b k o * optimalValue R (totalPosterior b k o) := rfl
        _ ≤ ∑ o, marginalProb b k o * M := Finset.sum_le_sum fun o _ ↦
          mul_le_mul_of_nonneg_left
            (optimalValue_le_of_isProbDist (isProbDist_totalPosterior hb k o) hM)
            (marginalProb_nonneg hb.nonneg k o)
        _ = M := by
          rw [← Finset.sum_mul, (sum_marginalProb_eq b k).trans hb.sum_eq_one, one_mul]
    exact sub_nonneg.mpr hsum_le
  rw [hprior_inf, hbayes, ← ENNReal.ofReal_sub _ hexp_nonneg]
  congr 1
  rw [valueOfInfo_def]
  ring

end DecisionProblems

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- An uninformative observation channel yields zero Value of Information on any prior
probability distribution. -/
theorem valueOfInfo_uninformative_eq_zero {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]
    [Nonempty A] (R : A → S → ℝ) (μ : O → ℝ) (hμ : IsProbDist μ) {b : S → ℝ}
    (hb : IsProbDist b) :
    valueOfInfo R (ObsChannel.uninformative μ hμ) b = 0 := by
  classical
  have hmarg : ∀ o, marginalProb b (ObsChannel.uninformative μ hμ) o = μ o := by
    intro o
    rw [marginalProb_def]
    simp_rw [ObsChannel.uninformative_prob_apply, ← Finset.mul_sum, hb.sum_eq_one, mul_one]
  have hpost : ∀ o, totalPosterior b (ObsChannel.uninformative μ hμ) o = b := by
    intro o
    by_cases ho : marginalProb b (ObsChannel.uninformative μ hμ) o = 0
    · exact totalPosterior_of_eq_zero ho
    · rw [totalPosterior_of_ne_zero ho]
      ext s
      rw [discretePosterior_apply, ObsChannel.uninformative_prob_apply, hmarg o]
      have hμo : μ o ≠ 0 := by simpa [hmarg o] using ho
      exact mul_div_cancel_left₀ (b s) hμo
  rw [valueOfInfo_def, expectedPost_def]
  simp_rw [hmarg, hpost, ← Finset.sum_mul, hμ.sum_eq_one, one_mul, sub_self]

/-- The binary symmetric observation channel on $\mathrm{Fin}\,2$ with fidelity $q \in [0, 1]$,
transmitting $o = s$ with probability $q$ and $o \ne s$ with probability $1 - q$. -/
def binarySignalChannel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ObsChannel (Fin 2) (Fin 2) where
  prob s o := if o = s then q else 1 - q
  nonneg s o := by split_ifs <;> linarith
  sum_eq_one s := by fin_cases s <;> simp [Fin.sum_univ_two]

/-- Unfolding formula for `PaperLib.ProbabilityTheory.binarySignalChannel`. -/
lemma binarySignalChannel_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binarySignalChannel q hq0 hq1 =
      { prob := fun s o ↦ if o = s then q else 1 - q
        nonneg := fun s o ↦ by split_ifs <;> linarith
        sum_eq_one := fun s ↦ by fin_cases s <;> simp [Fin.sum_univ_two] } :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.binarySignalChannel`. -/
@[simp, grind =]
lemma binarySignalChannel_prob_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s o : Fin 2) :
    (binarySignalChannel q hq0 hq1).prob s o = if o = s then q else 1 - q :=
  (rfl)

/-- The binary matching reward on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$, awarding $1$ when the
chosen action $a$ matches the hidden state $s$ and $0$ otherwise. -/
def binarySignalReward (a s : Fin 2) : ℝ :=
  if a = s then 1 else 0

/-- Unfolding formula for `PaperLib.ProbabilityTheory.binarySignalReward`. -/
lemma binarySignalReward_def :
    binarySignalReward = fun a s : Fin 2 ↦ if a = s then 1 else 0 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.binarySignalReward`. -/
@[simp, grind =]
lemma binarySignalReward_apply (a s : Fin 2) :
    binarySignalReward a s = if a = s then 1 else 0 :=
  (rfl)

private lemma optimalValue_binarySignalReward (p : Fin 2 → ℝ) :
    optimalValue binarySignalReward p = max (p 0) (p 1) := by
  rw [optimalValue_def]
  have h0 : expectedReward binarySignalReward 0 p = p 0 := by
    simp [expectedReward_def]
  have h1 : expectedReward binarySignalReward 1 p = p 1 := by
    simp [expectedReward_def]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases a <;> simp [expectedReward_def]
  · rw [← h0]
    exact Finset.le_sup' (fun a ↦ expectedReward binarySignalReward a p) (Finset.mem_univ 0)
  · rw [← h1]
    exact Finset.le_sup' (fun a ↦ expectedReward binarySignalReward a p) (Finset.mem_univ 1)

/-- For the binary matching reward and a binary symmetric channel of fidelity $q > 1/2$ under
the uniform prior $\theta^{(1/2)}$, the Value of Information is strictly positive and equals
$q - 1/2$. -/
theorem valueOfInfo_binarySignal_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : 1 / 2 < q) :
    0 < valueOfInfo binarySignalReward (binarySignalChannel q hq0 hq1) (binaryPrior (1 / 2)) := by
  classical
  let k := binarySignalChannel q hq0 hq1
  let b := binaryPrior (1 / 2)
  have hmarg0 : marginalProb b k 0 = 1 / 2 := by
    simp [marginalProb_def, k, b, Fin.sum_univ_two]
    ring
  have hmarg1 : marginalProb b k 1 = 1 / 2 := by
    simp [marginalProb_def, k, b, Fin.sum_univ_two]
    ring
  have hne0 : marginalProb b k 0 ≠ 0 := by rw [hmarg0]; norm_num
  have hne1 : marginalProb b k 1 ≠ 0 := by rw [hmarg1]; norm_num
  have hpost00 : totalPosterior b k 0 0 = q := by
    rw [totalPosterior_of_ne_zero hne0, discretePosterior_apply, hmarg0]
    simp [k, b]
  have hpost01 : totalPosterior b k 0 1 = 1 - q := by
    rw [totalPosterior_of_ne_zero hne0, discretePosterior_apply, hmarg0]
    simp [k, b]
    ring
  have hpost10 : totalPosterior b k 1 0 = 1 - q := by
    rw [totalPosterior_of_ne_zero hne1, discretePosterior_apply, hmarg1]
    simp [k, b]
  have hpost11 : totalPosterior b k 1 1 = q := by
    rw [totalPosterior_of_ne_zero hne1, discretePosterior_apply, hmarg1]
    simp [k, b]
    ring
  have hval_b : optimalValue binarySignalReward b = 1 / 2 := by
    rw [optimalValue_binarySignalReward]
    simp [b]
    norm_num
  have hval_0 : optimalValue binarySignalReward (totalPosterior b k 0) = q := by
    rw [optimalValue_binarySignalReward, hpost00, hpost01]
    exact max_eq_left (by linarith)
  have hval_1 : optimalValue binarySignalReward (totalPosterior b k 1) = q := by
    rw [optimalValue_binarySignalReward, hpost10, hpost11]
    exact max_eq_right (by linarith)
  rw [valueOfInfo_def, expectedPost_def, Fin.sum_univ_two, hmarg0, hmarg1, hval_0, hval_1, hval_b]
  linarith

/-- Nontrivial witness on $\mathrm{Fin}\,2$: there exist a reward matrix, an observation channel,
and a prior probability distribution on $\mathrm{Fin}\,2$ with strictly positive Value of
Information. -/
theorem exists_valueOfInfo_pos_fin_two :
    ∃ (R : Fin 2 → Fin 2 → ℝ) (k : ObsChannel (Fin 2) (Fin 2)) (b : Fin 2 → ℝ),
      IsProbDist b ∧ 0 < valueOfInfo R k b :=
  ⟨binarySignalReward, binarySignalChannel (3 / 4) (by norm_num) (by norm_num),
    binaryPrior (1 / 2), isProbDist_binaryPrior (by norm_num) (by norm_num),
    valueOfInfo_binarySignal_pos (by norm_num) (by norm_num) (by norm_num)⟩

end Witnesses

end PaperLib.ProbabilityTheory
