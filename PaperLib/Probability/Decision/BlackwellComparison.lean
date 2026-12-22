module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Decision.Risk.RiskIncrease

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Decision.Risk.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Blackwell Sufficiency, Garbling Kernels, and Comparison of Statistical Experiments

This module develops David Blackwell's comparison of statistical experiments via parameter-free
Markov garbling kernels, decision-theoretic risk dominance, divergence data-processing
inequalities, and the Blackwell–Sherman–Stein equivalence theorem on finite discrete spaces:

1. **Blackwell sufficiency, equivalence, and risk dominance**:
   `ProbabilityTheory.IsBlackwellSufficient`, `ProbabilityTheory.IsBlackwellEquivalent`,
   `ProbabilityTheory.BayesRiskDominatesOn`, and `ProbabilityTheory.MinimaxRiskDominatesOn`,
   paired with Mathlib's DeGroot statistical information `ProbabilityTheory.riskIncrease`.
2. **Structural garbling calculus**: preorder and equivalence-relation laws, pushforward
   garbling along measurable statistics `T : X → Y` (`ProbabilityTheory.isBlackwellSufficient_map`,
   `ProbabilityTheory.isBlackwellEquivalent_map_iff`), composition-product enrichment
   (`ProbabilityTheory.isBlackwellSufficient_compProd`), and extremal experiments (`Kernel.id`,
   `Kernel.const`, and `Kernel.discard`).
3. **Decision and divergence data processing**: universal Bayes-risk, minimax-risk, and
   `ProbabilityTheory.riskIncrease` monotonicity under `ProbabilityTheory.IsBlackwellSufficient`
   (and invariance under `ProbabilityTheory.IsBlackwellEquivalent`), together with contraction of
   `MeasureTheory.etvDist`, `MeasureTheory.tvDist`, and `InformationTheory.klDiv` on finite
   kernels.
4. **Blackwell–Sherman–Stein theorem on finite spaces**: four-way `List.TFAE` characterization
   (`ProbabilityTheory.tfae_isBlackwellSufficient_finite`) equating Markov garbling, universal
   Bayes-risk dominance, bounded-loss Bayes-risk dominance on the target action space, and
   universal DeGroot statistical information dominance via geometric Hahn–Banach separation.
5. **Non-vacuity and non-tautology witnesses**: explicit strict separation on `Bool` between the
   noiseless experiment `Kernel.id` and the uninformative Dirac experiment
   `Kernel.const Bool (Measure.dirac false)`.

## Main declarations

* `ProbabilityTheory.IsBlackwellSufficient`: Markov-garbling sufficiency
  `∃ M, IsMarkovKernel M ∧ Q = M ∘ₖ P`.
* `ProbabilityTheory.IsBlackwellEquivalent`: mutual Blackwell sufficiency of experiments.
* `ProbabilityTheory.BayesRiskDominatesOn`: universal Bayes-risk dominance on a decision space `Z`.
* `ProbabilityTheory.MinimaxRiskDominatesOn`: universal minimax-risk dominance on a decision
  space `Z`.
* `ProbabilityTheory.IsBlackwellSufficient.bayesRiskDominatesOn`,
  `ProbabilityTheory.IsBlackwellSufficient.minimaxRiskDominatesOn`,
  `ProbabilityTheory.IsBlackwellSufficient.riskIncrease_le`: universal decision-theoretic data
  processing under Blackwell sufficiency.
* `ProbabilityTheory.IsBlackwellSufficient.etvDist_le`,
  `ProbabilityTheory.IsBlackwellSufficient.tvDist_le`,
  `ProbabilityTheory.IsBlackwellSufficient.klDiv_le`: total-variation and Kullback–Leibler
  data-processing inequalities under Blackwell sufficiency.
* `ProbabilityTheory.tfae_isBlackwellSufficient_finite`,
  `ProbabilityTheory.isBlackwellSufficient_iff_bayesRisk_le_finite`,
  `ProbabilityTheory.isBlackwellSufficient_iff_forall_bayesRiskDominatesOn_finite`,
  `ProbabilityTheory.isBlackwellSufficient_iff_forall_riskIncrease_le_finite`:
  the Blackwell–Sherman–Stein equivalence theorem and explicit `iff` corollaries on finite spaces.

## References

* Tobias Mages, Christian Rohner, *Quantifying redundancies and synergies with measures of
  inequality*, arXiv:2407.04415 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Definitions of Blackwell sufficiency, equivalence, and risk dominance -/

section Defs

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

/-- Experiment `P : Kernel Θ X` is **Blackwell sufficient** for `Q : Kernel Θ Y` (or `Q` is a
Markov garbling of `P`) if there exists a parameter-free Markov kernel `M : Kernel X Y` such that
`Q = M ∘ₖ P`. -/
def IsBlackwellSufficient (P : Kernel Θ X) (Q : Kernel Θ Y) : Prop :=
  ∃ M : Kernel X Y, IsMarkovKernel M ∧ Q = M ∘ₖ P

/-- Definitional unfolding of `ProbabilityTheory.IsBlackwellSufficient`. -/
lemma isBlackwellSufficient_def (P : Kernel Θ X) (Q : Kernel Θ Y) :
    IsBlackwellSufficient P Q = (∃ M : Kernel X Y, IsMarkovKernel M ∧ Q = M ∘ₖ P) := by rfl

/-- Characterization of `ProbabilityTheory.IsBlackwellSufficient` via existence of a Markov
garbling kernel `M : Kernel X Y` with `Q = M ∘ₖ P`. -/
@[simp, grind =]
lemma isBlackwellSufficient_iff {P : Kernel Θ X} {Q : Kernel Θ Y} :
    IsBlackwellSufficient P Q ↔ ∃ M : Kernel X Y, IsMarkovKernel M ∧ Q = M ∘ₖ P := by rfl

/-- Experiments `P : Kernel Θ X` and `Q : Kernel Θ Y` are **Blackwell equivalent** if each is
Blackwell sufficient for the other. -/
def IsBlackwellEquivalent (P : Kernel Θ X) (Q : Kernel Θ Y) : Prop :=
  IsBlackwellSufficient P Q ∧ IsBlackwellSufficient Q P

/-- Definitional unfolding of `ProbabilityTheory.IsBlackwellEquivalent`. -/
lemma isBlackwellEquivalent_def (P : Kernel Θ X) (Q : Kernel Θ Y) :
    IsBlackwellEquivalent P Q = (IsBlackwellSufficient P Q ∧ IsBlackwellSufficient Q P) := by rfl

/-- Characterization of `ProbabilityTheory.IsBlackwellEquivalent` as mutual Blackwell
sufficiency. -/
@[simp, grind =]
lemma isBlackwellEquivalent_iff {P : Kernel Θ X} {Q : Kernel Θ Y} :
    IsBlackwellEquivalent P Q ↔ IsBlackwellSufficient P Q ∧ IsBlackwellSufficient Q P := by rfl

/-- Forward Blackwell sufficiency extracted from `IsBlackwellEquivalent P Q`. -/
lemma IsBlackwellEquivalent.sufficient_left {P : Kernel Θ X} {Q : Kernel Θ Y}
    (h : IsBlackwellEquivalent P Q) : IsBlackwellSufficient P Q := h.1

/-- Reverse Blackwell sufficiency extracted from `IsBlackwellEquivalent P Q`. -/
lemma IsBlackwellEquivalent.sufficient_right {P : Kernel Θ X} {Q : Kernel Θ Y}
    (h : IsBlackwellEquivalent P Q) : IsBlackwellSufficient Q P := h.2

/-- Experiment `P : Kernel Θ X` **Bayes-risk dominates** `Q : Kernel Θ Y` on a measurable decision
space `Z` if `bayesRisk ℓ P π ≤ bayesRisk ℓ Q π` for every loss `ℓ : Θ → Z → ℝ≥0∞` and prior
measure `π` on `Θ`. -/
def BayesRiskDominatesOn (Z : Type*) [MeasurableSpace Z]
    (P : Kernel Θ X) (Q : Kernel Θ Y) : Prop :=
  ∀ (ℓ : Θ → Z → ℝ≥0∞) (π : Measure Θ), bayesRisk ℓ P π ≤ bayesRisk ℓ Q π

/-- Definitional unfolding of `ProbabilityTheory.BayesRiskDominatesOn`. -/
lemma bayesRiskDominatesOn_def (Z : Type*) [MeasurableSpace Z]
    (P : Kernel Θ X) (Q : Kernel Θ Y) :
    BayesRiskDominatesOn Z P Q =
      ∀ (ℓ : Θ → Z → ℝ≥0∞) (π : Measure Θ), bayesRisk ℓ P π ≤ bayesRisk ℓ Q π := by rfl

/-- Characterization of `ProbabilityTheory.BayesRiskDominatesOn` via uniform Bayes-risk
inequality over losses and priors. -/
@[simp, grind =]
lemma bayesRiskDominatesOn_iff {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Θ X} {Q : Kernel Θ Y} :
    BayesRiskDominatesOn Z P Q ↔
      ∀ (ℓ : Θ → Z → ℝ≥0∞) (π : Measure Θ), bayesRisk ℓ P π ≤ bayesRisk ℓ Q π := by rfl

/-- Experiment `P : Kernel Θ X` **minimax-risk dominates** `Q : Kernel Θ Y` on a measurable
decision space `Z` if `minimaxRisk ℓ P ≤ minimaxRisk ℓ Q` for every loss `ℓ : Θ → Z → ℝ≥0∞`. -/
def MinimaxRiskDominatesOn (Z : Type*) [MeasurableSpace Z]
    (P : Kernel Θ X) (Q : Kernel Θ Y) : Prop :=
  ∀ ℓ : Θ → Z → ℝ≥0∞, minimaxRisk ℓ P ≤ minimaxRisk ℓ Q

/-- Definitional unfolding of `ProbabilityTheory.MinimaxRiskDominatesOn`. -/
lemma minimaxRiskDominatesOn_def (Z : Type*) [MeasurableSpace Z]
    (P : Kernel Θ X) (Q : Kernel Θ Y) :
    MinimaxRiskDominatesOn Z P Q = ∀ ℓ : Θ → Z → ℝ≥0∞, minimaxRisk ℓ P ≤ minimaxRisk ℓ Q := by rfl

/-- Characterization of `ProbabilityTheory.MinimaxRiskDominatesOn` via uniform minimax-risk
inequality over losses. -/
@[simp, grind =]
lemma minimaxRiskDominatesOn_iff {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Θ X} {Q : Kernel Θ Y} :
    MinimaxRiskDominatesOn Z P Q ↔ ∀ ℓ : Θ → Z → ℝ≥0∞, minimaxRisk ℓ P ≤ minimaxRisk ℓ Q := by
  rfl

/-- Bayes-risk dominance on a decision space `Z` is reflexive. -/
@[grind .]
lemma bayesRiskDominatesOn_refl (Z : Type*) [MeasurableSpace Z] (P : Kernel Θ X) :
    BayesRiskDominatesOn Z P P :=
  fun _ _ ↦ le_rfl

/-- Bayes-risk dominance on a decision space `Z` is transitive. -/
lemma BayesRiskDominatesOn.trans {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    {P : Kernel Θ X} {Q : Kernel Θ Y} {R : Kernel Θ W}
    (hPQ : BayesRiskDominatesOn Z P Q) (hQR : BayesRiskDominatesOn Z Q R) :
    BayesRiskDominatesOn Z P R :=
  fun ℓ π ↦ (hPQ ℓ π).trans (hQR ℓ π)

/-- Minimax-risk dominance on a decision space `Z` is reflexive. -/
@[grind .]
lemma minimaxRiskDominatesOn_refl (Z : Type*) [MeasurableSpace Z] (P : Kernel Θ X) :
    MinimaxRiskDominatesOn Z P P :=
  fun _ ↦ le_rfl

/-- Minimax-risk dominance on a decision space `Z` is transitive. -/
lemma MinimaxRiskDominatesOn.trans {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    {P : Kernel Θ X} {Q : Kernel Θ Y} {R : Kernel Θ W}
    (hPQ : MinimaxRiskDominatesOn Z P Q) (hQR : MinimaxRiskDominatesOn Z Q R) :
    MinimaxRiskDominatesOn Z P R :=
  fun ℓ ↦ (hPQ ℓ).trans (hQR ℓ)

end Defs

/-! ### Structural calculus of Blackwell sufficiency and sufficient statistics -/

section Calculus

/-- Blackwell sufficiency is reflexive on every statistical experiment via `Kernel.id`. -/
@[grind .]
theorem isBlackwellSufficient_refl {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (P : Kernel Θ X) : IsBlackwellSufficient P P :=
  ⟨Kernel.id, inferInstance, (Kernel.id_comp P).symm⟩

/-- Dot-notation reflexivity for `ProbabilityTheory.IsBlackwellSufficient`. -/
protected lemma IsBlackwellSufficient.rfl {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Kernel Θ X} : IsBlackwellSufficient P P :=
  isBlackwellSufficient_refl P

/-- Composing a statistical experiment on the left with a Markov kernel yields a garbled
experiment for which the original experiment is Blackwell sufficient. -/
lemma isBlackwellSufficient_comp_left {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Kernel Θ X) (M : Kernel X Y) [IsMarkovKernel M] :
    IsBlackwellSufficient P (M ∘ₖ P) :=
  ⟨M, inferInstance, rfl⟩

/-- Blackwell sufficiency is transitive via composition of Markov garbling kernels. -/
theorem IsBlackwellSufficient.trans {Θ X Y W : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace W] {P : Kernel Θ X} {Q : Kernel Θ Y} {R : Kernel Θ W}
    (hPQ : IsBlackwellSufficient P Q) (hQR : IsBlackwellSufficient Q R) :
    IsBlackwellSufficient P R := by
  rcases hPQ with ⟨M₁, hM₁, rfl⟩
  rcases hQR with ⟨M₂, hM₂, rfl⟩
  exact ⟨M₂ ∘ₖ M₁, inferInstance, (Kernel.comp_assoc M₂ M₁ P).symm⟩

/-- Blackwell equivalence is reflexive. -/
@[grind .]
theorem isBlackwellEquivalent_refl {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (P : Kernel Θ X) : IsBlackwellEquivalent P P :=
  ⟨isBlackwellSufficient_refl P, isBlackwellSufficient_refl P⟩

/-- Blackwell equivalence is symmetric. -/
@[symm]
theorem IsBlackwellEquivalent.symm {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Kernel Θ X} {Q : Kernel Θ Y} (h : IsBlackwellEquivalent P Q) :
    IsBlackwellEquivalent Q P :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `ProbabilityTheory.IsBlackwellEquivalent`. -/
lemma isBlackwellEquivalent_comm {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Kernel Θ X} {Q : Kernel Θ Y} :
    IsBlackwellEquivalent P Q ↔ IsBlackwellEquivalent Q P :=
  ⟨IsBlackwellEquivalent.symm, IsBlackwellEquivalent.symm⟩

/-- Blackwell equivalence is transitive. -/
theorem IsBlackwellEquivalent.trans {Θ X Y W : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace W] {P : Kernel Θ X} {Q : Kernel Θ Y} {R : Kernel Θ W}
    (hPQ : IsBlackwellEquivalent P Q) (hQR : IsBlackwellEquivalent Q R) :
    IsBlackwellEquivalent P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- Every experiment `P : Kernel Θ X` is Blackwell sufficient for its pushforward `P.map T` along
any measurable statistic `T : X → Y`. -/
theorem isBlackwellSufficient_map {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Kernel Θ X) {T : X → Y} (hT : Measurable T) :
    IsBlackwellSufficient P (P.map T) :=
  ⟨Kernel.deterministic T hT, inferInstance, (Kernel.deterministic_comp_eq_map hT (κ := P)).symm⟩

/-- An experiment `P : Kernel Θ X` and its pushforward `P.map T` along a measurable statistic
`T : X → Y` are Blackwell equivalent if and only if `P.map T` is Blackwell sufficient for `P`. -/
theorem isBlackwellEquivalent_map_iff {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Kernel Θ X) {T : X → Y} (hT : Measurable T) :
    IsBlackwellEquivalent P (P.map T) ↔ IsBlackwellSufficient (P.map T) P :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨isBlackwellSufficient_map P hT, h⟩⟩

/-- For any s-finite kernel `P : Kernel Θ X` and Markov kernel `η : Kernel (Θ × X) Y`, the
enriched composition-product experiment `P ⊗ₖ η` is Blackwell sufficient for `P`. -/
theorem isBlackwellSufficient_compProd {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Kernel Θ X) [IsSFiniteKernel P]
    (η : Kernel (Θ × X) Y) [IsMarkovKernel η] :
    IsBlackwellSufficient (P ⊗ₖ η) P := by
  refine ⟨Kernel.deterministic Prod.fst measurable_fst, inferInstance, ?_⟩
  rw [Kernel.deterministic_comp_eq_map, ← Kernel.fst_eq, Kernel.fst_compProd]

/-- The noiseless identity experiment `Kernel.id : Kernel Θ Θ` is Blackwell sufficient for every
Markov experiment `P : Kernel Θ X`. -/
@[grind .]
theorem isBlackwellSufficient_id_left {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (P : Kernel Θ X) [IsMarkovKernel P] :
    IsBlackwellSufficient (Kernel.id : Kernel Θ Θ) P :=
  ⟨P, inferInstance, (Kernel.comp_id P).symm⟩

/-- Every Markov experiment `P : Kernel Θ X` is Blackwell sufficient for any constant experiment
`Kernel.const Θ μ` given by a probability measure `μ` on `Y`. -/
@[grind .]
theorem isBlackwellSufficient_const_right {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Kernel Θ X) [IsMarkovKernel P]
    (μ : Measure Y) [IsProbabilityMeasure μ] :
    IsBlackwellSufficient P (Kernel.const Θ μ) :=
  ⟨Kernel.const X μ, inferInstance, by simp⟩

/-- Every Markov experiment `P : Kernel Θ X` is Blackwell sufficient for the uninformative discard
experiment `Kernel.discard Θ`. -/
@[grind .]
theorem isBlackwellSufficient_discard_right {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (P : Kernel Θ X) [IsMarkovKernel P] :
    IsBlackwellSufficient P (Kernel.discard Θ) := by
  rw [Kernel.discard_eq_const]
  exact isBlackwellSufficient_const_right P (Measure.dirac PUnit.unit)

end Calculus

/-! ### Universal decision and divergence data processing under Blackwell sufficiency -/

section DataProcessing

private lemma etvDist_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M : Kernel X Y) [IsMarkovKernel M] :
    etvDist (M ∘ₘ μ) (M ∘ₘ ν) ≤ etvDist μ ν := by
  have hle_part : ∀ (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      μ₁ ≤ μ₂ + (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart := by
    intro μ₁ μ₂ _ _
    rw [Measure.le_iff]
    intro A hA
    let s := μ₁.toSignedMeasure - μ₂.toSignedMeasure
    have hs : μ₁.real A - μ₂.real A =
        s.toJordanDecomposition.posPart.real A - s.toJordanDecomposition.negPart.real A := by
      rw [← Measure.toSignedMeasure_sub_apply hA, ← s.apply_eq_posPart_real_sub_negPart_real hA]
    have hreal : μ₁.real A ≤ μ₂.real A + s.toJordanDecomposition.posPart.real A := by
      linarith [@measureReal_nonneg _ _ s.toJordanDecomposition.negPart A]
    calc μ₁ A = ENNReal.ofReal (μ₁.real A) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (μ₂.real A + s.toJordanDecomposition.posPart.real A) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (μ₂.real A) + ENNReal.ofReal (s.toJordanDecomposition.posPart.real A) :=
        ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg
      _ = (μ₂ + s.toJordanDecomposition.posPart) A := by simp [ofReal_measureReal]
  have hbound : ∀ (μ₁ μ₂ τ : Measure X), μ₁ ≤ μ₂ + τ →
      ∀ B, MeasurableSet B → (M ∘ₘ μ₁) B ≤ (M ∘ₘ μ₂) B + τ univ := by
    intro μ₁ μ₂ τ hle B hB
    calc (M ∘ₘ μ₁) B = ∫⁻ x, M x B ∂μ₁ := Measure.bind_apply hB M.aemeasurable
      _ ≤ ∫⁻ x, M x B ∂(μ₂ + τ) := lintegral_mono' hle le_rfl
      _ = (∫⁻ x, M x B ∂μ₂) + ∫⁻ x, M x B ∂τ := lintegral_add_measure (fun x ↦ M x B) μ₂ τ
      _ ≤ (M ∘ₘ μ₂) B + ∫⁻ _, (1 : ℝ≥0∞) ∂τ := by
        rw [← Measure.bind_apply hB M.aemeasurable]
        gcongr with x
        exact prob_le_one
      _ = (M ∘ₘ μ₂) B + τ univ := by simp
  let j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  have hμ := hle_part μ ν
  have hν : ν ≤ μ + j.negPart := by
    have h := hle_part ν μ
    rwa [← neg_sub, SignedMeasure.toJordanDecomposition_neg,
      JordanDecomposition.neg_posPart] at h
  refine (etvDist_le_of_forall_le_add (hbound μ ν j.posPart hμ)
    (hbound ν μ j.negPart hν)).trans_eq ?_
  exact etvDist_eq_posPart_univ_add_negPart_univ.symm

section DecisionMonotonicity

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Kernel Θ X} {Q : Kernel Θ Y}

/-- **Bayes-risk data-processing inequality**: if `P` is Blackwell sufficient for `Q`, then `P`
Bayes-risk dominates `Q` on every measurable decision space `Z`. -/
theorem IsBlackwellSufficient.bayesRiskDominatesOn (h : IsBlackwellSufficient P Q) (Z : Type*)
    [MeasurableSpace Z] : BayesRiskDominatesOn Z P Q := by
  rcases h with ⟨M, hM, rfl⟩
  intro ℓ π
  exact bayesRisk_le_bayesRisk_comp ℓ P π M

/-- **Minimax-risk data-processing inequality**: if `P` is Blackwell sufficient for `Q`, then `P`
minimax-risk dominates `Q` on every measurable decision space `Z`. -/
theorem IsBlackwellSufficient.minimaxRiskDominatesOn (h : IsBlackwellSufficient P Q) (Z : Type*)
    [MeasurableSpace Z] : MinimaxRiskDominatesOn Z P Q := by
  rcases h with ⟨M, hM, rfl⟩
  intro ℓ
  exact minimaxRisk_le_minimaxRisk_comp ℓ P M

variable {Z : Type*} [MeasurableSpace Z]

/-- Pointwise Bayes-risk monotonicity under Blackwell sufficiency. -/
theorem IsBlackwellSufficient.bayesRisk_le (h : IsBlackwellSufficient P Q) (ℓ : Θ → Z → ℝ≥0∞)
    (π : Measure Θ) : bayesRisk ℓ P π ≤ bayesRisk ℓ Q π :=
  h.bayesRiskDominatesOn Z ℓ π

/-- Pointwise minimax-risk monotonicity under Blackwell sufficiency. -/
theorem IsBlackwellSufficient.minimaxRisk_le (h : IsBlackwellSufficient P Q) (ℓ : Θ → Z → ℝ≥0∞) :
    minimaxRisk ℓ P ≤ minimaxRisk ℓ Q :=
  h.minimaxRiskDominatesOn Z ℓ

/-- **DeGroot statistical information inequality**: if `P` is Blackwell sufficient for `Q`, then
`riskIncrease ℓ Q π ≤ riskIncrease ℓ P π` for every loss `ℓ` and prior `π`. -/
theorem IsBlackwellSufficient.riskIncrease_le (h : IsBlackwellSufficient P Q) (ℓ : Θ → Z → ℝ≥0∞)
    (π : Measure Θ) : riskIncrease ℓ Q π ≤ riskIncrease ℓ P π := by
  rcases h with ⟨M, hM, rfl⟩
  exact riskIncrease_comp_le ℓ P π M

/-- Blackwell equivalent experiments have identical Bayes risk across all losses and priors. -/
theorem IsBlackwellEquivalent.bayesRisk_eq (h : IsBlackwellEquivalent P Q) (ℓ : Θ → Z → ℝ≥0∞)
    (π : Measure Θ) : bayesRisk ℓ P π = bayesRisk ℓ Q π :=
  le_antisymm (h.1.bayesRisk_le ℓ π) (h.2.bayesRisk_le ℓ π)

/-- Blackwell equivalent experiments have identical minimax risk across all losses. -/
theorem IsBlackwellEquivalent.minimaxRisk_eq (h : IsBlackwellEquivalent P Q) (ℓ : Θ → Z → ℝ≥0∞) :
    minimaxRisk ℓ P = minimaxRisk ℓ Q :=
  le_antisymm (h.1.minimaxRisk_le ℓ) (h.2.minimaxRisk_le ℓ)

/-- Blackwell equivalent experiments have identical DeGroot statistical information across all
losses and priors. -/
theorem IsBlackwellEquivalent.riskIncrease_eq (h : IsBlackwellEquivalent P Q) (ℓ : Θ → Z → ℝ≥0∞)
    (π : Measure Θ) : riskIncrease ℓ P π = riskIncrease ℓ Q π :=
  le_antisymm (h.2.riskIncrease_le ℓ π) (h.1.riskIncrease_le ℓ π)

end DecisionMonotonicity

section DivergenceContraction

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Kernel Θ X} {Q : Kernel Θ Y}

/-- **Extended total-variation contraction** under Blackwell sufficiency for finite kernels. -/
theorem IsBlackwellSufficient.etvDist_le [IsFiniteKernel P] (h : IsBlackwellSufficient P Q)
    (θ₀ θ₁ : Θ) : etvDist (Q θ₀) (Q θ₁) ≤ etvDist (P θ₀) (P θ₁) := by
  rcases h with ⟨M, hM, rfl⟩
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact etvDist_comp_right_le (P θ₀) (P θ₁) M

/-- **Real total-variation contraction** under Blackwell sufficiency for finite kernels. -/
theorem IsBlackwellSufficient.tvDist_le [IsFiniteKernel P] (h : IsBlackwellSufficient P Q)
    (θ₀ θ₁ : Θ) : tvDist (Q θ₀) (Q θ₁) ≤ tvDist (P θ₀) (P θ₁) := by
  have hetv := h.etvDist_le θ₀ θ₁
  rcases h with ⟨M, hM, rfl⟩
  exact ENNReal.toReal_mono (etvDist_ne_top (P θ₀) (P θ₁)) hetv

/-- **Kullback–Leibler data-processing inequality** under Blackwell sufficiency for finite
kernels. -/
theorem IsBlackwellSufficient.klDiv_le [IsFiniteKernel P] (h : IsBlackwellSufficient P Q)
    (θ₀ θ₁ : Θ) :
    InformationTheory.klDiv (Q θ₀) (Q θ₁) ≤ InformationTheory.klDiv (P θ₀) (P θ₁) := by
  rcases h with ⟨M, hM, rfl⟩
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact InformationTheory.klDiv_comp_right_le (P θ₀) (P θ₁) M

/-- Blackwell equivalent finite kernels preserve extended total-variation distances between
parameter laws. -/
theorem IsBlackwellEquivalent.etvDist_eq [IsFiniteKernel P] [IsFiniteKernel Q]
    (h : IsBlackwellEquivalent P Q) (θ₀ θ₁ : Θ) :
    etvDist (P θ₀) (P θ₁) = etvDist (Q θ₀) (Q θ₁) :=
  le_antisymm (h.2.etvDist_le θ₀ θ₁) (h.1.etvDist_le θ₀ θ₁)

/-- Blackwell equivalent finite kernels preserve real total-variation distances between parameter
laws. -/
theorem IsBlackwellEquivalent.tvDist_eq [IsFiniteKernel P] [IsFiniteKernel Q]
    (h : IsBlackwellEquivalent P Q) (θ₀ θ₁ : Θ) :
    tvDist (P θ₀) (P θ₁) = tvDist (Q θ₀) (Q θ₁) :=
  le_antisymm (h.2.tvDist_le θ₀ θ₁) (h.1.tvDist_le θ₀ θ₁)

/-- Blackwell equivalent finite kernels preserve Kullback–Leibler divergences between parameter
laws. -/
theorem IsBlackwellEquivalent.klDiv_eq [IsFiniteKernel P] [IsFiniteKernel Q]
    (h : IsBlackwellEquivalent P Q) (θ₀ θ₁ : Θ) :
    InformationTheory.klDiv (P θ₀) (P θ₁) = InformationTheory.klDiv (Q θ₀) (Q θ₁) :=
  le_antisymm (h.2.klDiv_le θ₀ θ₁) (h.1.klDiv_le θ₀ θ₁)

end DivergenceContraction

end DataProcessing

/-! ### Blackwell–Sherman–Stein equivalence theorem on finite discrete spaces -/

section BlackwellShermanStein

private def transitionSimplex (X Y : Type*) [Fintype Y] : Set (X × Y → ℝ) :=
  {m | (∀ p, 0 ≤ m p) ∧ ∀ x, ∑ y, m (x, y) = 1}

private lemma convex_transitionSimplex {X Y : Type*} [Fintype Y] :
    Convex ℝ (transitionSimplex X Y) := by
  rintro m₁ ⟨hm₁_nonneg, hm₁_sum⟩ m₂ ⟨hm₂_nonneg, hm₂_sum⟩ a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hm₁_nonneg p)) (mul_nonneg hb (hm₂_nonneg p)),
    fun x ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hm₁_sum x, hm₂_sum x, mul_one, hab]

private lemma isClosed_transitionSimplex {X Y : Type*} [Fintype Y] :
    IsClosed (transitionSimplex X Y) := by
  have h1 : IsClosed {m : X × Y → ℝ | ∀ p, 0 ≤ m p} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
  have h2 : IsClosed {m : X × Y → ℝ | ∀ x, ∑ y, m (x, y) = 1} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

private lemma isCompact_transitionSimplex {X Y : Type*} [Fintype Y] :
    IsCompact (transitionSimplex X Y) := by
  have hsub : transitionSimplex X Y ⊆ Set.pi Set.univ (fun _ : X × Y ↦ Set.Icc (0 : ℝ) 1) := by
    rintro m ⟨hm_nonneg, hm_sum⟩ ⟨x, y⟩ _
    refine ⟨hm_nonneg (x, y), ?_⟩
    rw [← hm_sum x]
    exact Finset.single_le_sum (fun y' _ ↦ hm_nonneg (x, y')) (Finset.mem_univ y)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_transitionSimplex hsub

private noncomputable def kernelMatrixMap {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [Fintype X] [Fintype Y]
    (P : Kernel Θ X) : (X × Y → ℝ) →L[ℝ] (Θ × Y → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m p ↦ ∑ x : X, (P p.1).real {x} * m (x, p.2)
      map_add' := fun m₁ m₂ ↦ by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c m ↦ by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring }

private lemma kernelMatrixMap_apply {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [Fintype X] [Fintype Y]
    (P : Kernel Θ X) (m : X × Y → ℝ) (p : Θ × Y) :
    kernelMatrixMap P m p = ∑ x : X, (P p.1).real {x} * m (x, p.2) := rfl

private lemma sum_measureReal_univ {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

private lemma sum_kernelMatrixMap_snd {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [Fintype Y] (P : Kernel Θ X) [IsMarkovKernel P]
    {m : X × Y → ℝ} (hm : m ∈ transitionSimplex X Y) (θ : Θ) :
    ∑ y : Y, kernelMatrixMap P m (θ, y) = 1 := by
  simp_rw [kernelMatrixMap_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hm.2, mul_one]
  exact sum_measureReal_univ (P θ)

private noncomputable def kernelOfSimplex {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [Fintype Y] (m : X × Y → ℝ) : Kernel X Y where
  toFun x := ∑ y : Y, ENNReal.ofReal (m (x, y)) • Measure.dirac y
  measurable' := Measurable.of_discrete

private lemma isMarkovKernel_kernelOfSimplex {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    {m : X × Y → ℝ} (hm : m ∈ transitionSimplex X Y) :
    IsMarkovKernel (kernelOfSimplex m) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  calc (kernelOfSimplex m x) univ
      = ∑ y : Y, ENNReal.ofReal (m (x, y)) * Measure.dirac y univ := by
        simp [kernelOfSimplex]
    _ = ∑ y : Y, ENNReal.ofReal (m (x, y)) := by simp
    _ = ENNReal.ofReal (∑ y : Y, m (x, y)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hm.1 (x, y))).symm
    _ = 1 := by rw [hm.2 x, ENNReal.ofReal_one]

private lemma kernelOfSimplex_apply_singleton {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    {m : X × Y → ℝ} (x : X) (y : Y) :
    (kernelOfSimplex m x) {y} = ENNReal.ofReal (m (x, y)) := by
  classical
  have h1 : (kernelOfSimplex m x) {y} =
      ∑ y' : Y, ENNReal.ofReal (m (x, y')) * Measure.dirac y' {y} := by
    simp [kernelOfSimplex]
  rw [h1, Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'
    have hdirac : Measure.dirac y' ({y} : Set Y) = 0 := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton y), hy']
    rw [hdirac, mul_zero]
  · simp

private lemma comp_kernelOfSimplex_eq_of_kernelMatrixMap_eq {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype X] [Fintype Y]
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    {m : X × Y → ℝ} (hm : m ∈ transitionSimplex X Y)
    (hPhi : kernelMatrixMap P m = fun p : Θ × Y ↦ (Q p.1).real {p.2}) :
    kernelOfSimplex m ∘ₖ P = Q := by
  ext θ : 1
  rw [Measure.ext_iff_singleton]
  intro y
  have hpy := congr_fun hPhi (θ, y)
  rw [kernelMatrixMap_apply] at hpy
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype]
  have hterm : ∀ x : X, (kernelOfSimplex m x) {y} * (P θ) {x} =
      ENNReal.ofReal ((P θ).real {x} * m (x, y)) := by
    intro x
    rw [kernelOfSimplex_apply_singleton x y, mul_comm,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg measureReal_nonneg (hm.1 (x, y))),
    hpy, ofReal_measureReal]

private lemma transitionSimplex_of_isMarkovKernel {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    (fun p : X × Y ↦ (κ p.1).real {p.2}) ∈ transitionSimplex X Y :=
  ⟨fun _ ↦ measureReal_nonneg, fun x ↦ sum_measureReal_univ (κ x)⟩

private lemma comp_real_singleton_eq_kernelMatrixMap {Θ X Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (P : Kernel Θ X) [IsMarkovKernel P] (κ : Kernel X Y) [IsMarkovKernel κ] (θ : Θ) (y : Y) :
    ((κ ∘ₖ P) θ).real {y} =
      kernelMatrixMap P (fun p : X × Y ↦ (κ p.1).real {p.2}) (θ, y) := by
  rw [Measure.real_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    kernelMatrixMap_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, mul_comm]

private noncomputable def uniformPrior (Θ : Type*) [MeasurableSpace Θ] [Fintype Θ] : Measure Θ :=
  (Fintype.card Θ : ℝ≥0∞)⁻¹ • ∑ θ : Θ, Measure.dirac θ

private lemma uniformPrior_apply_singleton {Θ : Type*} [MeasurableSpace Θ]
    [DiscreteMeasurableSpace Θ] [Fintype Θ] (θ : Θ) :
    uniformPrior Θ {θ} = (Fintype.card Θ : ℝ≥0∞)⁻¹ := by
  classical
  have h1 : (∑ θ' : Θ, Measure.dirac θ') ({θ} : Set Θ) =
      ∑ θ' : Θ, Measure.dirac θ' ({θ} : Set Θ) := by simp
  rw [uniformPrior, smul_apply, smul_eq_mul, h1, Finset.sum_eq_single θ]
  · simp
  · intro θ' _ hθ'
    simp [Measure.dirac_apply' _ (measurableSet_singleton θ), hθ']
  · simp

private instance isProbabilityMeasure_uniformPrior (Θ : Type*) [MeasurableSpace Θ]
    [Fintype Θ] [Nonempty Θ] :
    IsProbabilityMeasure (uniformPrior Θ) := by
  refine ⟨?_⟩
  rw [uniformPrior, smul_apply, smul_eq_mul]
  have hsum : (∑ θ : Θ, Measure.dirac θ) univ = Fintype.card Θ := by
    simp [Finset.card_univ]
  rw [hsum, ENNReal.inv_mul_cancel]
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  · exact ENNReal.natCast_ne_top (Fintype.card Θ)

private lemma avgRisk_uniformPrior_eq {Θ X Y : Type*}
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [Fintype Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (P : Kernel Θ X) [IsMarkovKernel P] (κ : Kernel X Y) [IsMarkovKernel κ]
    {w : Θ × Y → ℝ} (hw : ∀ p, 0 ≤ w p) :
    avgRisk (fun θ y ↦ ENNReal.ofReal (w (θ, y))) P κ (uniformPrior Θ) =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (∑ p : Θ × Y, w p *
          kernelMatrixMap P (fun q : X × Y ↦ (κ q.1).real {q.2}) p) := by
  rw [avgRisk, lintegral_fintype]
  simp_rw [lintegral_fintype, uniformPrior_apply_singleton, ← Finset.sum_mul,
    mul_comm _ (Fintype.card Θ : ℝ≥0∞)⁻¹]
  congr 1
  rw [Fintype.sum_prod_type]
  have hinner : ∀ θ : Θ, ∑ y : Y, ENNReal.ofReal (w (θ, y)) * ((κ ∘ₖ P) θ) {y} =
      ENNReal.ofReal (∑ y : Y, w (θ, y) *
        kernelMatrixMap P (fun q : X × Y ↦ (κ q.1).real {q.2}) (θ, y)) := by
    intro θ
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← comp_real_singleton_eq_kernelMatrixMap P κ θ y,
        ENNReal.ofReal_mul (hw (θ, y)), ofReal_measureReal]
    · intro y _
      rw [← comp_real_singleton_eq_kernelMatrixMap P κ θ y]
      exact mul_nonneg (hw (θ, y)) measureReal_nonneg
  simp_rw [hinner]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  intro θ _
  refine Finset.sum_nonneg fun y _ ↦ ?_
  rw [← comp_real_singleton_eq_kernelMatrixMap P κ θ y]
  exact mul_nonneg (hw (θ, y)) measureReal_nonneg

private lemma isBlackwellSufficient_of_bayesRisk_le_finite_aux {Θ X Y : Type*}
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [Finite Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    (hdom : ∀ (ℓ : Θ → Y → ℝ≥0∞), (∃ C : ℝ≥0, ∀ θ y, ℓ θ y ≤ C) →
      ∀ (π : Measure Θ), IsProbabilityMeasure π → bayesRisk ℓ P π ≤ bayesRisk ℓ Q π) :
    IsBlackwellSufficient P Q := by
  classical
  cases nonempty_fintype Θ
  cases nonempty_fintype X
  cases nonempty_fintype Y
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨Kernel.const X (Measure.dirac y₀), inferInstance, ?_⟩
    ext θ
    exact hΘ.elim θ
  let q : Θ × Y → ℝ := fun p ↦ (Q p.1).real {p.2}
  let K : Set (Θ × Y → ℝ) := kernelMatrixMap P '' transitionSimplex X Y
  by_cases hqK : q ∈ K
  · rcases hqK with ⟨m, hm, hqm⟩
    exact ⟨kernelOfSimplex m, isMarkovKernel_kernelOfSimplex hm,
      (comp_kernelOfSimplex_eq_of_kernelMatrixMap_eq P Q hm hqm).symm⟩
  exfalso
  have hK_conv : Convex ℝ K := convex_transitionSimplex.linear_image (kernelMatrixMap P).toLinearMap
  have hK_comp : IsCompact K := isCompact_transitionSimplex.image (kernelMatrixMap P).continuous
  obtain ⟨f, u, v, hq_lt, huv, hv_lt⟩ :=
    geometric_hahn_banach_compact_closed (convex_singleton q) isCompact_singleton
      hK_conv hK_comp.isClosed (Set.disjoint_singleton_left.mpr hqK)
  have hfq : f q < u := hq_lt q (Set.mem_singleton q)
  have hf_decomp : ∀ z : Θ × Y → ℝ, f z = ∑ p : Θ × Y, f (Pi.single p 1) * z p := by
    intro z
    have hz : z = ∑ p : Θ × Y, z p • Pi.single p (1 : ℝ) := by
      ext p'
      simp [Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [f.map_smul, smul_eq_mul, mul_comm]
  let c : ℝ := ∑ p : Θ × Y, |f (Pi.single p 1)| + 1
  let w : Θ × Y → ℝ := fun p ↦ f (Pi.single p 1) + c
  have hw_pos : ∀ p : Θ × Y, 1 ≤ w p := by
    intro p
    have hle : |f (Pi.single p 1)| ≤ ∑ p' : Θ × Y, |f (Pi.single p' 1)| :=
      Finset.single_le_sum (fun p' _ ↦ abs_nonneg (f (Pi.single p' 1))) (Finset.mem_univ p)
    linarith [neg_abs_le (f (Pi.single p 1))]
  have hw_nonneg : ∀ p : Θ × Y, 0 ≤ w p := fun p ↦ by linarith [hw_pos p]
  have hshift : ∀ z : Θ × Y → ℝ, (∀ θ : Θ, ∑ y : Y, z (θ, y) = 1) →
      ∑ p : Θ × Y, w p * z p = f z + c * Fintype.card Θ := by
    intro z hz
    rw [hf_decomp z]
    simp only [w, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    have hcz : ∀ θ : Θ, ∑ y : Y, c * z (θ, y) = c := fun θ ↦ by
      rw [← Finset.mul_sum, hz θ, mul_one]
    simp_rw [hcz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hq_sum : ∀ θ : Θ, ∑ y : Y, q (θ, y) = 1 := fun θ ↦ sum_measureReal_univ (Q θ)
  let C_bound : ℝ≥0 := ⟨∑ p : Θ × Y, w p, Finset.sum_nonneg fun p _ ↦ hw_nonneg p⟩
  let ℓ : Θ → Y → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (w (θ, y))
  have hℓ_bound : ∃ C : ℝ≥0, ∀ θ y, ℓ θ y ≤ C := by
    refine ⟨C_bound, fun θ y ↦ ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun p _ ↦ hw_nonneg p) (Finset.mem_univ (θ, y)))
  have hdom_inst := hdom ℓ hℓ_bound (uniformPrior Θ) inferInstance
  have hQ_le : bayesRisk ℓ Q (uniformPrior Θ) ≤
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (f q + c * Fintype.card Θ) := by
    have hid := bayesRisk_le_avgRisk ℓ Q Kernel.id (uniformPrior Θ)
    rw [avgRisk_uniformPrior_eq Q Kernel.id hw_nonneg] at hid
    have hkid : kernelMatrixMap Q (fun p : Y × Y ↦ (Kernel.id p.1 : Measure Y).real {p.2}) = q := by
      ext ⟨θ, y⟩
      have h := (comp_real_singleton_eq_kernelMatrixMap Q Kernel.id θ y).symm
      rwa [Kernel.id_comp] at h
    rw [hkid, hshift q hq_sum] at hid
    exact hid
  have hP_ge : (Fintype.card Θ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (u + c * Fintype.card Θ) ≤
      bayesRisk ℓ P (uniformPrior Θ) := by
    simp only [bayesRisk, le_iInf_iff]
    intro κ hκ
    rw [avgRisk_uniformPrior_eq P κ hw_nonneg]
    gcongr
    let mκ : X × Y → ℝ := fun p ↦ (κ p.1).real {p.2}
    have hmκ : mκ ∈ transitionSimplex X Y := transitionSimplex_of_isMarkovKernel κ
    have hK_mem : kernelMatrixMap P mκ ∈ K := ⟨mκ, hmκ, rfl⟩
    have hfv : v < f (kernelMatrixMap P mκ) := hv_lt _ hK_mem
    rw [hshift (kernelMatrixMap P mκ) (sum_kernelMatrixMap_snd P hmκ)]
    linarith
  have hfq_nonneg : 0 ≤ f q + c * Fintype.card Θ := by
    rw [← hshift q hq_sum]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw_nonneg p) measureReal_nonneg
  have hlt_real : f q + c * Fintype.card Θ < u + c * Fintype.card Θ := by linarith
  have hpos_u : 0 < u + c * Fintype.card Θ := by linarith
  have hstrict : (Fintype.card Θ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (f q + c * Fintype.card Θ) <
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (u + c * Fintype.card Θ) := by
    refine ENNReal.mul_lt_mul_right ?_ ?_ ((ENNReal.ofReal_lt_ofReal_iff hpos_u).mpr hlt_real)
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card Θ))
    · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact ((hQ_le.trans_lt hstrict).trans_le hP_ge).not_ge hdom_inst

private lemma bayesRisk_le_of_riskIncrease_le_finite_aux {Θ X Y : Type*}
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [Finite Θ]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    (hinfo : ∀ (ℓ : Θ → Y → ℝ≥0∞), Measurable (uncurry ℓ) →
      ∀ (π : Measure Θ), SigmaFinite π → riskIncrease ℓ Q π ≤ riskIncrease ℓ P π)
    (ℓ : Θ → Y → ℝ≥0∞) (hC : ∃ C : ℝ≥0, ∀ θ y, ℓ θ y ≤ C)
    (π : Measure Θ) [IsProbabilityMeasure π] :
    bayesRisk ℓ P π ≤ bayesRisk ℓ Q π := by
  rcases hC with ⟨C, hℓC⟩
  have hℓ_meas : Measurable (uncurry ℓ) := Measurable.of_discrete
  have hineq := hinfo ℓ hℓ_meas π inferInstance
  rw [riskIncrease_eq_iInf_sub hℓ_meas Q π, riskIncrease_eq_iInf_sub hℓ_meas P π] at hineq
  set A : ℝ≥0∞ := ⨅ z : Y, ∫⁻ θ, ℓ θ z ∂π
  have hP_le : bayesRisk ℓ P π ≤ A := bayesRisk_le_iInf hℓ_meas P π
  have hQ_le : bayesRisk ℓ Q π ≤ A := bayesRisk_le_iInf hℓ_meas Q π
  have hA_lt_top : A < ∞ := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine iInf_lt_top.mpr ⟨y₀, ?_⟩
    calc ∫⁻ θ, ℓ θ y₀ ∂π ≤ ∫⁻ _, (C : ℝ≥0∞) ∂π := lintegral_mono fun θ ↦ hℓC θ y₀
      _ = C := by simp
      _ < ∞ := ENNReal.coe_lt_top
  have hadd : A - bayesRisk ℓ P π + bayesRisk ℓ P π ≤ A - bayesRisk ℓ P π + bayesRisk ℓ Q π :=
    calc A - bayesRisk ℓ P π + bayesRisk ℓ P π = A := tsub_add_cancel_of_le hP_le
      _ = A - bayesRisk ℓ Q π + bayesRisk ℓ Q π := (tsub_add_cancel_of_le hQ_le).symm
      _ ≤ A - bayesRisk ℓ P π + bayesRisk ℓ Q π := by gcongr
  have hsub_ne_top : A - bayesRisk ℓ P π ≠ ∞ := (tsub_le_self.trans_lt hA_lt_top).ne
  exact (ENNReal.add_le_add_iff_left hsub_ne_top).mp hadd

section FiniteEquivalences

universe u

variable {Θ X : Type*} {Y : Type u}
  [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [Finite Θ]
  [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
  [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] [Nonempty Y]

/-- **Blackwell–Sherman–Stein equivalence theorem** for finite discrete experiments: for Markov
kernels `P : Kernel Θ X` and `Q : Kernel Θ Y` on finite discrete spaces with `Y` nonempty, the
following four statements are equivalent:
1. `P` is Blackwell sufficient for `Q` (`Q = M ∘ₖ P` for a Markov kernel `M : Kernel X Y`);
2. `P` Bayes-risk dominates `Q` on every measurable decision space `Z : Type u`;
3. on the decision space `Y`, `bayesRisk ℓ P π ≤ bayesRisk ℓ Q π` for every bounded loss
   `ℓ : Θ → Y → ℝ≥0∞` and every probability prior `π` on `Θ`;
4. for every measurable decision space `Z : Type u`, measurable loss `ℓ : Θ → Z → ℝ≥0∞`, and
   `σ`-finite prior `π` on `Θ`, `riskIncrease ℓ Q π ≤ riskIncrease ℓ P π`. -/
theorem tfae_isBlackwellSufficient_finite
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q] :
    List.TFAE
      [IsBlackwellSufficient P Q,
       ∀ (Z : Type u) [MeasurableSpace Z], BayesRiskDominatesOn Z P Q,
       ∀ (ℓ : Θ → Y → ℝ≥0∞), (∃ C : ℝ≥0, ∀ θ y, ℓ θ y ≤ C) →
         ∀ (π : Measure Θ) [IsProbabilityMeasure π], bayesRisk ℓ P π ≤ bayesRisk ℓ Q π,
       ∀ (Z : Type u) [MeasurableSpace Z] (ℓ : Θ → Z → ℝ≥0∞), Measurable (uncurry ℓ) →
         ∀ (π : Measure Θ) [SigmaFinite π], riskIncrease ℓ Q π ≤ riskIncrease ℓ P π] := by
  tfae_have 1 → 2 := fun h Z _ ↦ h.bayesRiskDominatesOn Z
  tfae_have 2 → 3 := fun h ℓ _ π _ ↦ h Y ℓ π
  tfae_have 3 → 1 := fun h ↦
    isBlackwellSufficient_of_bayesRisk_le_finite_aux P Q (fun ℓ hC π hπ ↦ @h ℓ hC π hπ)
  tfae_have 1 → 4 := fun h Z _ ℓ _ π _ ↦ h.riskIncrease_le ℓ π
  tfae_have 4 → 3 := fun h ℓ hC π hπ ↦
    bayesRisk_le_of_riskIncrease_le_finite_aux P Q
      (fun ℓ' hℓ' π' hπ' ↦ @h Y _ ℓ' hℓ' π' hπ') ℓ hC π
  tfae_finish

/-- Explicit `iff` form of the **Blackwell–Sherman–Stein theorem** characterizing Blackwell
sufficiency via bounded-loss Bayes-risk dominance on the target space `Y`. -/
theorem isBlackwellSufficient_iff_bayesRisk_le_finite
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q] :
    IsBlackwellSufficient P Q ↔
      ∀ (ℓ : Θ → Y → ℝ≥0∞), (∃ C : ℝ≥0, ∀ θ y, ℓ θ y ≤ C) →
        ∀ (π : Measure Θ) [IsProbabilityMeasure π], bayesRisk ℓ P π ≤ bayesRisk ℓ Q π :=
  (tfae_isBlackwellSufficient_finite P Q).out 1 3

/-- Explicit `iff` form of the **Blackwell–Sherman–Stein theorem** characterizing Blackwell
sufficiency via universal Bayes-risk dominance across measurable decision spaces `Z : Type u`. -/
theorem isBlackwellSufficient_iff_forall_bayesRiskDominatesOn_finite
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q] :
    IsBlackwellSufficient P Q ↔
      ∀ (Z : Type u) [MeasurableSpace Z], BayesRiskDominatesOn Z P Q :=
  (tfae_isBlackwellSufficient_finite P Q).out 1 2

/-- Explicit `iff` form of the **Blackwell–Sherman–Stein theorem** characterizing Blackwell
sufficiency via DeGroot's statistical information (`ProbabilityTheory.riskIncrease`) across all
measurable decision spaces `Z : Type u`, measurable losses, and `σ`-finite priors. -/
theorem isBlackwellSufficient_iff_forall_riskIncrease_le_finite
    (P : Kernel Θ X) [IsMarkovKernel P] (Q : Kernel Θ Y) [IsMarkovKernel Q] :
    IsBlackwellSufficient P Q ↔
      ∀ (Z : Type u) [MeasurableSpace Z] (ℓ : Θ → Z → ℝ≥0∞), Measurable (uncurry ℓ) →
        ∀ (π : Measure Θ) [SigmaFinite π], riskIncrease ℓ Q π ≤ riskIncrease ℓ P π :=
  (tfae_isBlackwellSufficient_finite P Q).out 1 4

end FiniteEquivalences

end BlackwellShermanStein

/-! ### Non-vacuity and non-tautology witnesses on `Bool` -/

section Witnesses

/-- Positive witness on `Bool`: the noiseless experiment `Kernel.id : Kernel Bool Bool` is
Blackwell sufficient for the uninformative Dirac experiment
`Kernel.const Bool (Measure.dirac false)`. -/
theorem isBlackwellSufficient_id_const_bool :
    IsBlackwellSufficient (Kernel.id : Kernel Bool Bool)
      (Kernel.const Bool (Measure.dirac false)) :=
  isBlackwellSufficient_id_left (Kernel.const Bool (Measure.dirac false))

/-- Non-tautology witness on `Bool`: the uninformative constant experiment
`Kernel.const Bool (Measure.dirac false)` is not Blackwell sufficient for the noiseless experiment
`Kernel.id : Kernel Bool Bool`. -/
theorem not_isBlackwellSufficient_const_id_bool :
    ¬ IsBlackwellSufficient (Kernel.const Bool (Measure.dirac false))
      (Kernel.id : Kernel Bool Bool) := by
  rintro ⟨M, hM, heq⟩
  have hf := congr_arg (fun K : Kernel Bool Bool ↦ (K false) {true}) heq
  have ht := congr_arg (fun K : Kernel Bool Bool ↦ (K true) {true}) heq
  simp only [Kernel.id_apply, Kernel.comp_const, Kernel.const_apply] at hf ht
  have hfalse_true : (Measure.dirac false : Measure Bool) {true} =
      (Measure.dirac true : Measure Bool) {true} := hf.trans ht.symm
  simp at hfalse_true

/-- Non-trivial positive witness for `ProbabilityTheory.IsBlackwellEquivalent` on `Bool`:
`Kernel.id` is Blackwell equivalent to its pushforward along logical negation `Bool.not`. -/
theorem isBlackwellEquivalent_id_map_not_bool :
    IsBlackwellEquivalent (Kernel.id : Kernel Bool Bool)
      ((Kernel.id : Kernel Bool Bool).map Bool.not) := by
  rw [isBlackwellEquivalent_map_iff _ Measurable.of_discrete]
  refine ⟨Kernel.deterministic Bool.not Measurable.of_discrete, inferInstance, ?_⟩
  rw [Kernel.deterministic_comp_eq_map,
    ← Kernel.map_comp_right _ Measurable.of_discrete Measurable.of_discrete]
  have hnot : Bool.not ∘ Bool.not = id := by ext b; cases b <;> rfl
  simp [hnot]

/-- Non-tautology witness for `ProbabilityTheory.IsBlackwellEquivalent` on `Bool`: `Kernel.id` and
`Kernel.const Bool (Measure.dirac false)` are not Blackwell equivalent. -/
theorem not_isBlackwellEquivalent_id_const_bool :
    ¬ IsBlackwellEquivalent (Kernel.id : Kernel Bool Bool)
      (Kernel.const Bool (Measure.dirac false)) :=
  fun h ↦ not_isBlackwellSufficient_const_id_bool h.2

/-- Positive witness for `ProbabilityTheory.BayesRiskDominatesOn` on `Bool`. -/
theorem bayesRiskDominatesOn_id_const_bool :
    BayesRiskDominatesOn Bool (Kernel.id : Kernel Bool Bool)
      (Kernel.const Bool (Measure.dirac false)) :=
  isBlackwellSufficient_id_const_bool.bayesRiskDominatesOn Bool

/-- Non-tautology witness for `ProbabilityTheory.BayesRiskDominatesOn` on `Bool`: the uninformative
Dirac experiment does not Bayes-risk dominate `Kernel.id` on `Bool`. -/
theorem not_bayesRiskDominatesOn_const_id_bool :
    ¬ BayesRiskDominatesOn Bool (Kernel.const Bool (Measure.dirac false))
      (Kernel.id : Kernel Bool Bool) := by
  intro hdom
  apply not_isBlackwellSufficient_const_id_bool
  rw [isBlackwellSufficient_iff_bayesRisk_le_finite]
  intro ℓ _ π _
  exact hdom ℓ π

/-- Positive witness for `ProbabilityTheory.MinimaxRiskDominatesOn` on `Bool`. -/
theorem minimaxRiskDominatesOn_id_const_bool :
    MinimaxRiskDominatesOn Bool (Kernel.id : Kernel Bool Bool)
      (Kernel.const Bool (Measure.dirac false)) :=
  isBlackwellSufficient_id_const_bool.minimaxRiskDominatesOn Bool

/-- Non-tautology witness for `ProbabilityTheory.MinimaxRiskDominatesOn` on `Bool`: the
uninformative Dirac experiment does not minimax-risk dominate `Kernel.id` on `Bool`. -/
theorem not_minimaxRiskDominatesOn_const_id_bool :
    ¬ MinimaxRiskDominatesOn Bool (Kernel.const Bool (Measure.dirac false))
      (Kernel.id : Kernel Bool Bool) := by
  intro hdom
  let ℓ : Bool → Bool → ℝ≥0∞ := fun θ z ↦ if θ = z then 0 else 1
  have hid : minimaxRisk ℓ (Kernel.id : Kernel Bool Bool) = 0 := by
    refine le_bot_iff.mp ?_
    refine (iInf₂_le (f := fun (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) ↦
        ⨆ θ, ∫⁻ y, ℓ θ y ∂((κ ∘ₖ Kernel.id) θ)) Kernel.id inferInstance).trans ?_
    rw [Kernel.id_comp]
    refine iSup_le fun θ ↦ ?_
    rw [Kernel.id_apply, lintegral_dirac' _ Measurable.of_discrete]
    simp [ℓ]
  have hconst : (2 : ℝ≥0∞)⁻¹ ≤ minimaxRisk ℓ (Kernel.const Bool (Measure.dirac false)) := by
    let π : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    have hπ : IsProbabilityMeasure π := by
      refine ⟨?_⟩
      simp only [π, smul_apply, FunLike.coe_add, Pi.add_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
      rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    have hle : bayesRisk ℓ (Kernel.const Bool (Measure.dirac false)) π ≤
        minimaxRisk ℓ (Kernel.const Bool (Measure.dirac false)) :=
      @bayesRisk_le_minimaxRisk Bool Bool Bool inferInstance inferInstance inferInstance ℓ
        (Kernel.const Bool (Measure.dirac false)) π hπ
    have hb : (2 : ℝ≥0∞)⁻¹ ≤ bayesRisk ℓ (Kernel.const Bool (Measure.dirac false)) π := by
      rw [bayesRisk_const Measurable.of_discrete]
      refine le_iInf fun z ↦ ?_
      cases z <;> simp [π, ℓ, lintegral_add_measure]
    exact hb.trans hle
  have h0 : (2 : ℝ≥0∞)⁻¹ ≤ 0 := hconst.trans (hid ▸ hdom ℓ)
  exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (le_bot_iff.mp h0)

end Witnesses

end ProbabilityTheory
