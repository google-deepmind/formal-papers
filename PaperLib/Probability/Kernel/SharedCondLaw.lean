module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Independence.Conditional
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Shared Conditional Distribution Laws, Post-Processing, and Tilted Density Transfer

This module develops general, domain-agnostic Layer 3 infrastructure for **shared regular
conditional distribution laws** across two measure or probability spaces, formalizing the relation
$\mathcal{L}_\mu(A \mid B) = \mathcal{L}_{\mu'}(A' \mid B')$ via joint disintegration through a
common Markov transition kernel $\kappa : \mathrm{Kernel}\,\beta\,\alpha$.

## Main declarations

- `ProbabilityTheory.SharedCondLaw`, `ProbabilityTheory.sharedCondLaw_def`,
  `ProbabilityTheory.sharedCondLaw_zero`,
  `ProbabilityTheory.SharedCondLaw.symm`, `ProbabilityTheory.sharedCondLaw_comm`,
  `ProbabilityTheory.SharedCondLaw.congr`, `ProbabilityTheory.sharedCondLaw_congr`,
  `ProbabilityTheory.SharedCondLaw.refl`: definition of shared conditional distribution laws via a
  common Markov disintegration kernel, zero-measure base case, symmetry, almost-everywhere
  congruence, and reflexivity on nonempty standard Borel spaces.
- `ProbabilityTheory.SharedCondLaw.map_prod_eq_of_map_eq`,
  `ProbabilityTheory.SharedCondLaw.map_eq_of_map_eq`,
  `ProbabilityTheory.sharedCondLaw_and_map_eq_iff_map_prod_eq`,
  `ProbabilityTheory.sharedCondLaw_iff_exists_ae_eq_condDistrib`,
  `ProbabilityTheory.SharedCondLaw.of_condDistrib_ae_eq`,
  `ProbabilityTheory.sharedCondLaw_iff_condDistrib_ae_eq_of_absolutelyContinuous`,
  `ProbabilityTheory.sharedCondLaw_iff_condDistrib_ae_eq_of_map_eq`: joint and marginal pushforward
  transfer under matching conditioning laws, and `condDistrib` characterizations under dominated
  or equal conditioning marginals.
- `ProbabilityTheory.SharedCondLaw.trans_left_of_absolutelyContinuous`,
  `ProbabilityTheory.SharedCondLaw.trans_right_of_absolutelyContinuous`,
  `ProbabilityTheory.SharedCondLaw.trans_of_absolutelyContinuous`,
  `ProbabilityTheory.SharedCondLaw.trans_of_map_prod_eq_of_absolutelyContinuous`,
  `ProbabilityTheory.SharedCondLaw.map_prod_eq_of_trans_absolutelyContinuous`,
  `ProbabilityTheory.SharedCondLaw.map_eq_of_trans_absolutelyContinuous`: two-step and three-way
  transitivity of `SharedCondLaw` along dominated conditioning marginals together with joint and
  marginal law transfer.
- `ProbabilityTheory.SharedCondLaw.postprocess`, `ProbabilityTheory.SharedCondLaw.comp_left`,
  `ProbabilityTheory.SharedCondLaw.equiv_left`, `ProbabilityTheory.SharedCondLaw.equiv_right`,
  `ProbabilityTheory.SharedCondLaw.prod_indep`, `ProbabilityTheory.SharedCondLaw.postprocess_indep`,
  `ProbabilityTheory.SharedCondLaw.comp_prod_indep`,
  `ProbabilityTheory.SharedCondLaw.prod_of_stagewise`: closure calculus under measurable
  post-processing, measurable equivalences, independent augmentation, and stagewise composition.
- `ProbabilityTheory.map_prod_withDensity_comp_right_eq_compProd`,
  `ProbabilityTheory.SharedCondLaw.withDensity_right`,
  `ProbabilityTheory.sharedCondLaw_withDensity_self`,
  `ProbabilityTheory.CondIndep.withDensity_of_measurable_sup`,
  `ProbabilityTheory.CondIndepFun.withDensity_comp_prod`,
  `ProbabilityTheory.CondIndepFun.withDensity_left`,
  `ProbabilityTheory.CondIndepFun.withDensity_right`,
  `ProbabilityTheory.CondIndepFun.withDensity_fst_left`,
  `ProbabilityTheory.CondIndepFun.sharedCondLaw_withDensity_comp_prod`,
  `ProbabilityTheory.CondIndepFun.sharedCondLaw_withDensity_fst_left`: preservation of `compProd`
  disintegrations, `SharedCondLaw`, and conditional independence under Radon–Nikodym tilts.
- `ProbabilityTheory.exists_sharedCondLaw_nontrivial_witness`,
  `ProbabilityTheory.exists_not_sharedCondLaw_witness`,
  `ProbabilityTheory.exists_not_sharedCondLaw_trans_without_absolutelyContinuous`: nontrivial
  positive, negative, and absolute-continuity sharpness witnesses.

## References

* Spyridon M. Tzaninis, Nikolaos D. Macheras, *A characterization of equivalent martingale
  probability measures in a mixed renewal risk model with applications in Risk Theory*,
  arXiv:2007.09051 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

section DefinitionAndBasicAPI

open MeasureTheory Filter
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace α] [MeasurableSpace β]

/-- Two pairs of random elements `(A, B)` on `(Ω, μ)` and `(A', B')` on `(Ω', μ')` have a
**shared conditional distribution law** (`SharedCondLaw A B μ A' B' μ'`), corresponding to
$\mathcal{L}_\mu(A \mid B) = \mathcal{L}_{\mu'}(A' \mid B')$, if there exists a common Markov
kernel `κ : Kernel β α` disintegrating both joint pushforward laws `(B, A)_* μ = (B_* μ) ⊗ₘ κ`
and `(B', A')_* μ' = (B'_* μ') ⊗ₘ κ`. -/
def SharedCondLaw (A : Ω → α) (B : Ω → β) (μ : Measure Ω)
    (A' : Ω' → α) (B' : Ω' → β) (μ' : Measure Ω') : Prop :=
  ∃ κ : Kernel β α, IsMarkovKernel κ ∧
    μ.map (fun ω ↦ (B ω, A ω)) = (μ.map B) ⊗ₘ κ ∧
      μ'.map (fun ω' ↦ (B' ω', A' ω')) = (μ'.map B') ⊗ₘ κ

/-- Definitional characterization of `ProbabilityTheory.SharedCondLaw` via existence of a common
Markov disintegration kernel. -/
theorem sharedCondLaw_def (A : Ω → α) (B : Ω → β) (μ : Measure Ω)
    (A' : Ω' → α) (B' : Ω' → β) (μ' : Measure Ω') :
    SharedCondLaw A B μ A' B' μ' ↔
      ∃ κ : Kernel β α, IsMarkovKernel κ ∧
        μ.map (fun ω ↦ (B ω, A ω)) = (μ.map B) ⊗ₘ κ ∧
          μ'.map (fun ω' ↦ (B' ω', A' ω')) = (μ'.map B') ⊗ₘ κ :=
  Iff.rfl

/-- On a nonempty target space `α`, zero measures trivially satisfy
`ProbabilityTheory.SharedCondLaw`. -/
@[simp]
theorem sharedCondLaw_zero [Nonempty α] (A : Ω → α) (B : Ω → β)
    (A' : Ω' → α) (B' : Ω' → β) :
    SharedCondLaw A B (0 : Measure Ω) A' B' (0 : Measure Ω') := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact ⟨Kernel.const β (Measure.dirac a₀), inferInstance, by simp, by simp⟩

/-- Symmetry of `ProbabilityTheory.SharedCondLaw`. -/
@[symm]
theorem SharedCondLaw.symm {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (h : SharedCondLaw A B μ A' B' μ') :
    SharedCondLaw A' B' μ' A B μ := by
  rcases h with ⟨κ, hκ, h₁, h₂⟩
  exact ⟨κ, hκ, h₂, h₁⟩

/-- Commutativity equivalence for `ProbabilityTheory.SharedCondLaw`. -/
theorem sharedCondLaw_comm {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'} :
    SharedCondLaw A B μ A' B' μ' ↔ SharedCondLaw A' B' μ' A B μ :=
  ⟨SharedCondLaw.symm, SharedCondLaw.symm⟩

/-- Almost-everywhere congruence of `ProbabilityTheory.SharedCondLaw` across `μ`-a.e. and
`μ'`-a.e. equal random elements. -/
theorem SharedCondLaw.congr {A₁ A₂ : Ω → α} {B₁ B₂ : Ω → β} {μ : Measure Ω}
    {A₁' A₂' : Ω' → α} {B₁' B₂' : Ω' → β} {μ' : Measure Ω'}
    (h : SharedCondLaw A₁ B₁ μ A₁' B₁' μ')
    (hA : A₁ =ᵐ[μ] A₂) (hB : B₁ =ᵐ[μ] B₂) (hA' : A₁' =ᵐ[μ'] A₂') (hB' : B₁' =ᵐ[μ'] B₂') :
    SharedCondLaw A₂ B₂ μ A₂' B₂' μ' := by
  rcases h with ⟨κ, hκ, h₁, h₂⟩
  have hBA : (fun ω ↦ (B₁ ω, A₁ ω)) =ᵐ[μ] (fun ω ↦ (B₂ ω, A₂ ω)) := by
    filter_upwards [hB, hA] with ω hb ha using Prod.ext hb ha
  have hBA' : (fun ω' ↦ (B₁' ω', A₁' ω')) =ᵐ[μ'] (fun ω' ↦ (B₂' ω', A₂' ω')) := by
    filter_upwards [hB', hA'] with ω' hb' ha' using Prod.ext hb' ha'
  refine ⟨κ, hκ, ?_, ?_⟩
  · rwa [← Measure.map_congr hBA, ← Measure.map_congr hB]
  · rwa [← Measure.map_congr hBA', ← Measure.map_congr hB']

/-- Bidirectional almost-everywhere congruence for `ProbabilityTheory.SharedCondLaw`. -/
theorem sharedCondLaw_congr {A₁ A₂ : Ω → α} {B₁ B₂ : Ω → β} {μ : Measure Ω}
    {A₁' A₂' : Ω' → α} {B₁' B₂' : Ω' → β} {μ' : Measure Ω'}
    (hA : A₁ =ᵐ[μ] A₂) (hB : B₁ =ᵐ[μ] B₂) (hA' : A₁' =ᵐ[μ'] A₂') (hB' : B₁' =ᵐ[μ'] B₂') :
    SharedCondLaw A₁ B₁ μ A₁' B₁' μ' ↔ SharedCondLaw A₂ B₂ μ A₂' B₂' μ' :=
  ⟨fun h ↦ h.congr hA hB hA' hB', fun h ↦ h.congr hA.symm hB.symm hA'.symm hB'.symm⟩

/-- If `(A, B)` under `μ` and `(A', B')` under `μ'` share a conditional law and have identical
conditioning marginals `μ.map B = μ'.map B'`, then their joint laws `(B, A)_* μ` and
`(B', A')_* μ'` coincide. -/
theorem SharedCondLaw.map_prod_eq_of_map_eq {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (h : SharedCondLaw A B μ A' B' μ') (hB : μ.map B = μ'.map B') :
    μ.map (fun ω ↦ (B ω, A ω)) = μ'.map (fun ω' ↦ (B' ω', A' ω')) := by
  rcases h with ⟨κ, _, h₁, h₂⟩
  rw [h₁, hB, h₂]

/-- If `(A, B)` under `μ` and `(A', B')` under `μ'` share a conditional law and have identical
conditioning marginals `μ.map B = μ'.map B'`, then `μ.map A = μ'.map A'` for almost everywhere
measurable maps. -/
theorem SharedCondLaw.map_eq_of_map_eq {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (h : SharedCondLaw A B μ A' B' μ')
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ')
    (hmap : μ.map B = μ'.map B') :
    μ.map A = μ'.map A' := by
  rw [← Measure.snd_map_prodMk₀ hB hA, h.map_prod_eq_of_map_eq hmap,
    Measure.snd_map_prodMk₀ hB' hA']

end ProbabilityTheory

end DefinitionAndBasicAPI

section CondDistribAndTransitivity

open MeasureTheory Filter
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

section StandardBorelTarget

variable {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]

/-- Reflexivity of `ProbabilityTheory.SharedCondLaw` on a nonempty standard Borel target space
under a finite measure, witnessed by `ProbabilityTheory.condDistrib A B μ`. -/
theorem SharedCondLaw.refl {A : Ω → α} {B : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) :
    SharedCondLaw A B μ A B μ :=
  ⟨condDistrib A B μ, inferInstance, (compProd_map_condDistrib hB hA).symm,
    (compProd_map_condDistrib hB hA).symm⟩

/-- On a nonempty standard Borel target space with finite source measure `μ`, shared conditional
law plus equal conditioning marginals `μ.map B = μ'.map B'` is equivalent to equality of the joint
pushforward laws `(B, A)_* μ = (B', A')_* μ'`. -/
theorem sharedCondLaw_and_map_eq_iff_map_prod_eq
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') :
    SharedCondLaw A B μ A' B' μ' ∧ μ.map B = μ'.map B' ↔
      μ.map (fun ω ↦ (B ω, A ω)) = μ'.map (fun ω' ↦ (B' ω', A' ω')) := by
  refine ⟨fun h ↦ h.1.map_prod_eq_of_map_eq h.2, fun hp ↦ ?_⟩
  have hmapB : μ.map B = μ'.map B' := by
    rw [← Measure.fst_map_prodMk₀ hB hA, hp, Measure.fst_map_prodMk₀ hB' hA']
  refine ⟨⟨condDistrib A B μ, inferInstance, (compProd_map_condDistrib hB hA).symm, ?_⟩, hmapB⟩
  rw [← hp, ← hmapB, compProd_map_condDistrib hB hA]

/-- Characterization of `ProbabilityTheory.SharedCondLaw` via existence of a Markov kernel `κ`
agreeing with `condDistrib A B μ` `μ.map B`-almost everywhere and with `condDistrib A' B' μ'`
`μ'.map B'`-almost everywhere. -/
theorem sharedCondLaw_iff_exists_ae_eq_condDistrib
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'} [IsFiniteMeasure μ']
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') :
    SharedCondLaw A B μ A' B' μ' ↔
      ∃ κ : Kernel β α, IsMarkovKernel κ ∧
        condDistrib A B μ =ᵐ[μ.map B] κ ∧ condDistrib A' B' μ' =ᵐ[μ'.map B'] κ := by
  rw [sharedCondLaw_def]
  refine exists_congr fun κ ↦ and_congr_right fun hκ ↦ ?_
  exact and_congr (condDistrib_ae_eq_iff_measure_eq_compProd hB hA κ).symm
    (condDistrib_ae_eq_iff_measure_eq_compProd hB' hA' κ).symm

/-- If `condDistrib A B μ` agrees `μ'.map B'`-almost everywhere with `condDistrib A' B' μ'`, then
`(A, B)` under `μ` and `(A', B')` under `μ'` satisfy `ProbabilityTheory.SharedCondLaw`. -/
theorem SharedCondLaw.of_condDistrib_ae_eq
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'} [IsFiniteMeasure μ']
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ')
    (h : condDistrib A B μ =ᵐ[μ'.map B'] condDistrib A' B' μ') :
    SharedCondLaw A B μ A' B' μ' :=
  (sharedCondLaw_iff_exists_ae_eq_condDistrib hA hB hA' hB').mpr
    ⟨condDistrib A B μ, inferInstance, EventuallyEq.rfl, h.symm⟩

/-- When `μ'.map B' ≪ μ.map B`, `ProbabilityTheory.SharedCondLaw A B μ A' B' μ'` holds if and only
if `condDistrib A B μ` and `condDistrib A' B' μ'` agree `μ'.map B'`-almost everywhere. -/
theorem sharedCondLaw_iff_condDistrib_ae_eq_of_absolutelyContinuous
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'} [IsFiniteMeasure μ']
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ')
    (hac : μ'.map B' ≪ μ.map B) :
    SharedCondLaw A B μ A' B' μ' ↔
      condDistrib A B μ =ᵐ[μ'.map B'] condDistrib A' B' μ' := by
  refine ⟨fun h ↦ ?_, SharedCondLaw.of_condDistrib_ae_eq hA hB hA' hB'⟩
  obtain ⟨κ, _, h₁, h₂⟩ := (sharedCondLaw_iff_exists_ae_eq_condDistrib hA hB hA' hB').mp h
  exact (hac.ae_eq h₁).trans h₂.symm

/-- When `μ.map B = μ'.map B'`, `ProbabilityTheory.SharedCondLaw A B μ A' B' μ'` holds if and only
if `condDistrib A B μ =ᵐ[μ.map B] condDistrib A' B' μ'`. -/
theorem sharedCondLaw_iff_condDistrib_ae_eq_of_map_eq
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'} [IsFiniteMeasure μ']
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ')
    (hmap : μ.map B = μ'.map B') :
    SharedCondLaw A B μ A' B' μ' ↔
      condDistrib A B μ =ᵐ[μ.map B] condDistrib A' B' μ' := by
  have hac : μ'.map B' ≪ μ.map B := hmap ▸ Measure.AbsolutelyContinuous.rfl
  rw [sharedCondLaw_iff_condDistrib_ae_eq_of_absolutelyContinuous hA hB hA' hB' hac, hmap]

end StandardBorelTarget

section DominatedTransitivity

variable {Ω₁ Ω₁' Ω₂ Ω₂' α β : Type*}
  [MeasurableSpace Ω₁] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂] [MeasurableSpace Ω₂']
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace.CountableOrCountablyGenerated β α]

/-- Two-step left-dominated transitivity for `ProbabilityTheory.SharedCondLaw`: if `(A, B)` under
`ν` shares a conditional law with `(A', B')` under a finite measure `μ`, `(A', B')` under `μ`
shares a conditional law with `(A'', B'')` under `μ''`, and `ν.map B ≪ μ.map B'`, then `(A, B)`
under `ν` shares a conditional law with `(A'', B'')` under `μ''`. -/
theorem SharedCondLaw.trans_left_of_absolutelyContinuous
    {A : Ω₁ → α} {B : Ω₁ → β} {ν : Measure Ω₁}
    {A' : Ω₁' → α} {B' : Ω₁' → β} {μ : Measure Ω₁'} [IsFiniteMeasure μ]
    {A'' : Ω₂ → α} {B'' : Ω₂ → β} {μ'' : Measure Ω₂}
    (h₁ : SharedCondLaw A B ν A' B' μ)
    (h₂ : SharedCondLaw A' B' μ A'' B'' μ'')
    (hac : ν.map B ≪ μ.map B') :
    SharedCondLaw A B ν A'' B'' μ'' := by
  rcases h₁ with ⟨κ₁, hκ₁, hν, hμ₁⟩
  rcases h₂ with ⟨κ₂, hκ₂, hμ₂, hμ''⟩
  have hκ_eq : κ₁ =ᵐ[μ.map B'] κ₂ := Kernel.ae_eq_of_compProd_eq (hμ₁.symm.trans hμ₂)
  refine ⟨κ₂, hκ₂, ?_, hμ''⟩
  rw [hν, Measure.compProd_congr (hac.ae_eq hκ_eq)]

/-- Two-step right-dominated transitivity for `ProbabilityTheory.SharedCondLaw`: if `(A, B)` under
`μ` shares a conditional law with `(A', B')` under a finite measure `μ'`, `(A', B')` under `μ'`
shares a conditional law with `(A'', B'')` under `ν`, and `ν.map B'' ≪ μ'.map B'`, then `(A, B)`
under `μ` shares a conditional law with `(A'', B'')` under `ν`. -/
theorem SharedCondLaw.trans_right_of_absolutelyContinuous
    {A : Ω₁ → α} {B : Ω₁ → β} {μ : Measure Ω₁}
    {A' : Ω₁' → α} {B' : Ω₁' → β} {μ' : Measure Ω₁'} [IsFiniteMeasure μ']
    {A'' : Ω₂ → α} {B'' : Ω₂ → β} {ν : Measure Ω₂}
    (h₁ : SharedCondLaw A B μ A' B' μ')
    (h₂ : SharedCondLaw A' B' μ' A'' B'' ν)
    (hac : ν.map B'' ≪ μ'.map B') :
    SharedCondLaw A B μ A'' B'' ν :=
  (h₂.symm.trans_left_of_absolutelyContinuous h₁.symm hac).symm

/-- Three-way dominated transitivity for `ProbabilityTheory.SharedCondLaw`: if `(A₁, B₁)` under
`ν₁` shares a conditional law with `(A₁', B₁')` under finite `μ₁`, `(A₂, B₂)` under `ν₂` shares a
conditional law with `(A₂', B₂')` under finite `μ₂`, `(A₁', B₁')` under `μ₁` shares a conditional
law with `(A₂', B₂')` under `μ₂`, and `ν₁.map B₁ ≪ μ₁.map B₁'` and `ν₂.map B₂ ≪ μ₂.map B₂'`,
then `SharedCondLaw A₁ B₁ ν₁ A₂ B₂ ν₂`. -/
theorem SharedCondLaw.trans_of_absolutelyContinuous
    {A₁ : Ω₁ → α} {B₁ : Ω₁ → β} {ν₁ : Measure Ω₁}
    {A₁' : Ω₁' → α} {B₁' : Ω₁' → β} {μ₁ : Measure Ω₁'} [IsFiniteMeasure μ₁]
    {A₂ : Ω₂ → α} {B₂ : Ω₂ → β} {ν₂ : Measure Ω₂}
    {A₂' : Ω₂' → α} {B₂' : Ω₂' → β} {μ₂ : Measure Ω₂'} [IsFiniteMeasure μ₂]
    (h₁ : SharedCondLaw A₁ B₁ ν₁ A₁' B₁' μ₁)
    (h₂ : SharedCondLaw A₂ B₂ ν₂ A₂' B₂' μ₂)
    (h₁₂ : SharedCondLaw A₁' B₁' μ₁ A₂' B₂' μ₂)
    (hac₁ : ν₁.map B₁ ≪ μ₁.map B₁') (hac₂ : ν₂.map B₂ ≪ μ₂.map B₂') :
    SharedCondLaw A₁ B₁ ν₁ A₂ B₂ ν₂ :=
  (h₁.trans_left_of_absolutelyContinuous h₁₂ hac₁).trans_right_of_absolutelyContinuous h₂.symm hac₂

/-- Three-way dominated transitivity for `ProbabilityTheory.SharedCondLaw` when the two reference
pairs have identical joint laws `(B₁', A₁')_* μ₁ = (B₂', A₂')_* μ₂`. -/
theorem SharedCondLaw.trans_of_map_prod_eq_of_absolutelyContinuous
    {A₁ : Ω₁ → α} {B₁ : Ω₁ → β} {ν₁ : Measure Ω₁}
    {A₁' : Ω₁' → α} {B₁' : Ω₁' → β} {μ₁ : Measure Ω₁'} [IsFiniteMeasure μ₁]
    {A₂ : Ω₂ → α} {B₂ : Ω₂ → β} {ν₂ : Measure Ω₂}
    {A₂' : Ω₂' → α} {B₂' : Ω₂' → β} {μ₂ : Measure Ω₂'} [IsFiniteMeasure μ₂]
    (h₁ : SharedCondLaw A₁ B₁ ν₁ A₁' B₁' μ₁)
    (h₂ : SharedCondLaw A₂ B₂ ν₂ A₂' B₂' μ₂)
    (hprod : μ₁.map (fun ω ↦ (B₁' ω, A₁' ω)) = μ₂.map (fun ω ↦ (B₂' ω, A₂' ω)))
    (hac₁ : ν₁.map B₁ ≪ μ₁.map B₁') (hac₂ : ν₂.map B₂ ≪ μ₂.map B₂') :
    SharedCondLaw A₁ B₁ ν₁ A₂ B₂ ν₂ := by
  have h₁₂ : SharedCondLaw A₁' B₁' μ₁ A₂' B₂' μ₂ := by
    rcases h₁ with ⟨κ₁, hκ₁, _, hμ₁⟩
    rcases h₂ with ⟨κ₂, hκ₂, _, hμ₂⟩
    have hmapB : μ₁.map B₁' = μ₂.map B₂' := by
      have hf₁ : (μ₁.map (fun ω ↦ (B₁' ω, A₁' ω))).fst = μ₁.map B₁' := by
        rw [hμ₁, Measure.fst_compProd]
      have hf₂ : (μ₂.map (fun ω ↦ (B₂' ω, A₂' ω))).fst = μ₂.map B₂' := by
        rw [hμ₂, Measure.fst_compProd]
      rw [← hf₁, hprod, hf₂]
    exact ⟨κ₁, hκ₁, hμ₁, hprod.symm.trans (hμ₁.trans (congrArg (· ⊗ₘ κ₁) hmapB))⟩
  exact h₁.trans_of_absolutelyContinuous h₂ h₁₂ hac₁ hac₂

/-- Joint pushforward equality `(B₁, A₁)_* ν₁ = (B₂, A₂)_* ν₂` transferred via three-way dominated
`SharedCondLaw` transitivity when `ν₁.map B₁ = ν₂.map B₂`. -/
theorem SharedCondLaw.map_prod_eq_of_trans_absolutelyContinuous
    {A₁ : Ω₁ → α} {B₁ : Ω₁ → β} {ν₁ : Measure Ω₁}
    {A₁' : Ω₁' → α} {B₁' : Ω₁' → β} {μ₁ : Measure Ω₁'} [IsFiniteMeasure μ₁]
    {A₂ : Ω₂ → α} {B₂ : Ω₂ → β} {ν₂ : Measure Ω₂}
    {A₂' : Ω₂' → α} {B₂' : Ω₂' → β} {μ₂ : Measure Ω₂'} [IsFiniteMeasure μ₂]
    (h₁ : SharedCondLaw A₁ B₁ ν₁ A₁' B₁' μ₁)
    (h₂ : SharedCondLaw A₂ B₂ ν₂ A₂' B₂' μ₂)
    (h₁₂ : SharedCondLaw A₁' B₁' μ₁ A₂' B₂' μ₂)
    (hac₁ : ν₁.map B₁ ≪ μ₁.map B₁') (hac₂ : ν₂.map B₂ ≪ μ₂.map B₂')
    (hB : ν₁.map B₁ = ν₂.map B₂) :
    ν₁.map (fun ω ↦ (B₁ ω, A₁ ω)) = ν₂.map (fun ω ↦ (B₂ ω, A₂ ω)) :=
  (h₁.trans_of_absolutelyContinuous h₂ h₁₂ hac₁ hac₂).map_prod_eq_of_map_eq hB

/-- Marginal pushforward equality `ν₁.map A₁ = ν₂.map A₂` transferred via three-way dominated
`SharedCondLaw` transitivity when `ν₁.map B₁ = ν₂.map B₂`. -/
theorem SharedCondLaw.map_eq_of_trans_absolutelyContinuous
    {A₁ : Ω₁ → α} {B₁ : Ω₁ → β} {ν₁ : Measure Ω₁}
    {A₁' : Ω₁' → α} {B₁' : Ω₁' → β} {μ₁ : Measure Ω₁'} [IsFiniteMeasure μ₁]
    {A₂ : Ω₂ → α} {B₂ : Ω₂ → β} {ν₂ : Measure Ω₂}
    {A₂' : Ω₂' → α} {B₂' : Ω₂' → β} {μ₂ : Measure Ω₂'} [IsFiniteMeasure μ₂]
    (h₁ : SharedCondLaw A₁ B₁ ν₁ A₁' B₁' μ₁)
    (h₂ : SharedCondLaw A₂ B₂ ν₂ A₂' B₂' μ₂)
    (h₁₂ : SharedCondLaw A₁' B₁' μ₁ A₂' B₂' μ₂)
    (hac₁ : ν₁.map B₁ ≪ μ₁.map B₁') (hac₂ : ν₂.map B₂ ≪ μ₂.map B₂')
    (hA₁ : AEMeasurable A₁ ν₁) (hB₁ : AEMeasurable B₁ ν₁)
    (hA₂ : AEMeasurable A₂ ν₂) (hB₂ : AEMeasurable B₂ ν₂)
    (hB : ν₁.map B₁ = ν₂.map B₂) :
    ν₁.map A₁ = ν₂.map A₂ :=
  (h₁.trans_of_absolutelyContinuous h₂ h₁₂ hac₁ hac₂).map_eq_of_map_eq hA₁ hB₁ hA₂ hB₂ hB

end DominatedTransitivity

end ProbabilityTheory

end CondDistribAndTransitivity

section ClosureCalculus

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma sfinite_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} [SFinite ν] (e : X ≃ᵐ Y) :
    SFinite (ν.map e) :=
  ⟨⟨fun n ↦ (sfiniteSeq ν n).map e, inferInstance, by
    rw [← Measure.map_sum e.measurable.aemeasurable, sum_sfiniteSeq]⟩⟩

private lemma compProd_map_id_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure β) (κ : Kernel β α) [IsSFiniteKernel κ]
    {φ : β × α → γ} (hφ : Measurable φ) :
    ν ⊗ₘ ((Kernel.id ×ₖ κ).map φ) = (ν ⊗ₘ κ).map (fun p ↦ (p.1, φ p)) := by
  by_cases hν : SFinite ν
  · have hpair : Measurable (fun p : β × α ↦ (p.1, φ p)) := measurable_fst.prodMk hφ
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hpair hs,
      Measure.compProd_apply (hs.preimage hpair)]
    refine lintegral_congr fun b ↦ ?_
    have ht : MeasurableSet (Prod.mk b ⁻¹' s) := measurable_prodMk_left hs
    rw [Kernel.map_apply' _ hφ b ht, Kernel.id_prod_apply' κ b (hφ ht)]
    rfl
  · rw [Measure.compProd_of_not_sfinite _ _ hν, Measure.compProd_of_not_sfinite _ _ hν,
      Measure.map_zero]

private lemma compProd_const_eq_prod_const {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel β α) [IsSFiniteKernel κ] (ρ : Measure γ) [SFinite ρ] :
    κ ⊗ₖ Kernel.const (β × α) ρ = κ ×ₖ Kernel.const β ρ := by
  ext b : 1
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.prod_apply, Kernel.const_apply]
  have hsect : (Kernel.const (β × α) ρ).sectR b = Kernel.const α ρ := by
    ext a : 1
    rfl
  rw [hsect, Measure.compProd_const]

/-- **Post-processing rule for `SharedCondLaw`**: if `(A, B)` under `μ` and `(A', B')` under `μ'`
share a conditional law and `φ : β × α → γ` is measurable, then `ω ↦ φ (B ω, A ω)` given `B` under
`μ` and `ω' ↦ φ (B' ω', A' ω')` given `B'` under `μ'` also share a conditional law. -/
theorem SharedCondLaw.postprocess {Ω Ω' α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (h : SharedCondLaw A B μ A' B' μ')
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ')
    {φ : β × α → γ} (hφ : Measurable φ) :
    SharedCondLaw (fun ω ↦ φ (B ω, A ω)) B μ (fun ω' ↦ φ (B' ω', A' ω')) B' μ' := by
  rcases h with ⟨κ, hκ, hμ, hμ'⟩
  have hpair : Measurable (fun p : β × α ↦ (p.1, φ p)) := measurable_fst.prodMk hφ
  refine ⟨(Kernel.id ×ₖ κ).map φ, Kernel.IsMarkovKernel.map _ hφ, ?_, ?_⟩
  · rw [compProd_map_id_prod _ _ hφ, ← hμ,
      AEMeasurable.map_map_of_aemeasurable hpair.aemeasurable (hB.prodMk hA)]
    rfl
  · rw [compProd_map_id_prod _ _ hφ, ← hμ',
      AEMeasurable.map_map_of_aemeasurable hpair.aemeasurable (hB'.prodMk hA')]
    rfl

/-- **Left composition rule for `SharedCondLaw`**: composing `A` and `A'` with a measurable map
`g : α → γ` preserves `ProbabilityTheory.SharedCondLaw`. -/
theorem SharedCondLaw.comp_left {Ω Ω' α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (h : SharedCondLaw A B μ A' B' μ')
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ')
    {g : α → γ} (hg : Measurable g) :
    SharedCondLaw (g ∘ A) B μ (g ∘ A') B' μ' :=
  h.postprocess hA hB hA' hB' (hg.comp measurable_snd)

/-- Invariance of `ProbabilityTheory.SharedCondLaw` under a measurable equivalence `e : α ≃ᵐ α'`
of the target space. -/
theorem SharedCondLaw.equiv_left {Ω Ω' α α' β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β]
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') (e : α ≃ᵐ α') :
    SharedCondLaw (e ∘ A) B μ (e ∘ A') B' μ' ↔ SharedCondLaw A B μ A' B' μ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_left hA hB hA' hB' e.measurable⟩
  have h' := h.comp_left (e.measurable.comp_aemeasurable hA) hB
    (e.measurable.comp_aemeasurable hA') hB' e.symm.measurable
  have hAe : (e.symm ∘ (e ∘ A)) = A := by ext ω; simp
  have hAe' : (e.symm ∘ (e ∘ A')) = A' := by ext ω'; simp
  rwa [hAe, hAe'] at h'

private lemma sharedCondLaw_comp_measurableEquiv_right {Ω Ω' α β β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β']
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') (e : β ≃ᵐ β')
    (h : SharedCondLaw A B μ A' B' μ') :
    SharedCondLaw A (e ∘ B) μ A' (e ∘ B') μ' := by
  rcases h with ⟨κ, hκ, hμ, hμ'⟩
  let κ' : Kernel β' α := κ.comap e.symm e.symm.measurable
  let E : β × α ≃ᵐ β' × α := e.prodCongr (MeasurableEquiv.refl α)
  have hcomap : κ'.comap e e.measurable = κ := by
    ext b s _
    simp [κ']
  have hcomp : ∀ ν : Measure β, (ν.map e) ⊗ₘ κ' = (ν ⊗ₘ κ).map E := fun ν ↦ by
    by_cases hν : SFinite ν
    · rw [← hcomap, ← Measure.map_prodMap_compProd_comap ν κ' e.measurable]
      rfl
    · have hν' : ¬ SFinite (ν.map e) := fun hsf ↦ hν <| by
        have := sfinite_map_measurableEquiv (ν := ν.map e) e.symm
        rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
          Measure.map_id] at this
      rw [Measure.compProd_of_not_sfinite _ _ hν', Measure.compProd_of_not_sfinite _ _ hν,
        Measure.map_zero]
  refine ⟨κ', inferInstance, ?_, ?_⟩
  · calc μ.map (fun ω ↦ ((e ∘ B) ω, A ω))
        = (μ.map (fun ω ↦ (B ω, A ω))).map E :=
            (AEMeasurable.map_map_of_aemeasurable E.measurable.aemeasurable (hB.prodMk hA)).symm
      _ = ((μ.map B) ⊗ₘ κ).map E := by rw [hμ]
      _ = ((μ.map B).map e) ⊗ₘ κ' := (hcomp _).symm
      _ = (μ.map (e ∘ B)) ⊗ₘ κ' := by
            rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hB]
  · calc μ'.map (fun ω' ↦ ((e ∘ B') ω', A' ω'))
        = (μ'.map (fun ω' ↦ (B' ω', A' ω'))).map E :=
            (AEMeasurable.map_map_of_aemeasurable E.measurable.aemeasurable (hB'.prodMk hA')).symm
      _ = ((μ'.map B') ⊗ₘ κ).map E := by rw [hμ']
      _ = ((μ'.map B').map e) ⊗ₘ κ' := (hcomp _).symm
      _ = (μ'.map (e ∘ B')) ⊗ₘ κ' := by
            rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hB']

/-- Invariance of `ProbabilityTheory.SharedCondLaw` under a measurable equivalence `e : β ≃ᵐ β'`
of the conditioning space. -/
theorem SharedCondLaw.equiv_right {Ω Ω' α β β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β']
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') (e : β ≃ᵐ β') :
    SharedCondLaw A (e ∘ B) μ A' (e ∘ B') μ' ↔ SharedCondLaw A B μ A' B' μ' := by
  refine ⟨fun h ↦ ?_, sharedCondLaw_comp_measurableEquiv_right hA hB hA' hB' e⟩
  have h' := sharedCondLaw_comp_measurableEquiv_right hA (e.measurable.comp_aemeasurable hB)
    hA' (e.measurable.comp_aemeasurable hB') e.symm h
  have hBe : (e.symm ∘ (e ∘ B)) = B := by ext ω; simp
  have hBe' : (e.symm ∘ (e ∘ B')) = B' := by ext ω'; simp
  rwa [hBe, hBe'] at h'

/-- **Independent augmentation rule for `SharedCondLaw`**: if `(A, B)` under `μ` and `(A', B')`
under `μ'` share a conditional law on probability spaces, and `C` (independent of `(B, A)` under
`μ`) has the same marginal law as `C'` (independent of `(B', A')` under `μ'`), then `(A, C)` given
`B` under `μ` and `(A', C')` given `B'` under `μ'` share a conditional law. -/
theorem SharedCondLaw.prod_indep {Ω Ω' α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {C' : Ω' → γ} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : SharedCondLaw A B μ A' B' μ')
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hC : AEMeasurable C μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') (hC' : AEMeasurable C' μ')
    (hC_law : μ.map C = μ'.map C')
    (hind : IndepFun (fun ω ↦ (B ω, A ω)) C μ)
    (hind' : IndepFun (fun ω' ↦ (B' ω', A' ω')) C' μ') :
    SharedCondLaw (fun ω ↦ (A ω, C ω)) B μ (fun ω' ↦ (A' ω', C' ω')) B' μ' := by
  rcases h with ⟨κ, hκ, hμ, hμ'⟩
  refine ⟨κ ×ₖ Kernel.const β (μ.map C), inferInstance, ?_, ?_⟩
  · calc μ.map (fun ω ↦ (B ω, (A ω, C ω)))
        = (μ.map (fun ω ↦ ((B ω, A ω), C ω))).map MeasurableEquiv.prodAssoc := by
            rw [AEMeasurable.map_map_of_aemeasurable
              MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hB.prodMk hA).prodMk hC)]
            rfl
      _ = (((μ.map B) ⊗ₘ κ) ⊗ₘ Kernel.const (β × α) (μ.map C)).map MeasurableEquiv.prodAssoc := by
            rw [hind.map_prod_eq_prod_map_map (hB.prodMk hA) hC, hμ, Measure.compProd_const]
      _ = (μ.map B) ⊗ₘ (κ ×ₖ Kernel.const β (μ.map C)) := by
            rw [Measure.compProd_assoc', compProd_const_eq_prod_const]
  · calc μ'.map (fun ω' ↦ (B' ω', (A' ω', C' ω')))
        = (μ'.map (fun ω' ↦ ((B' ω', A' ω'), C' ω'))).map MeasurableEquiv.prodAssoc := by
            rw [AEMeasurable.map_map_of_aemeasurable
              MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hB'.prodMk hA').prodMk hC')]
            rfl
      _ = (((μ'.map B') ⊗ₘ κ) ⊗ₘ Kernel.const (β × α) (μ.map C)).map MeasurableEquiv.prodAssoc := by
            rw [hind'.map_prod_eq_prod_map_map (hB'.prodMk hA') hC', hμ', ← hC_law,
              Measure.compProd_const]
      _ = (μ'.map B') ⊗ₘ (κ ×ₖ Kernel.const β (μ.map C)) := by
            rw [Measure.compProd_assoc', compProd_const_eq_prod_const]

/-- **General independent-innovation bridge for `SharedCondLaw`**: combining independent
augmentation `(A, C)` with measurable post-processing `Φ : β × (α × γ) → δ` preserves
`ProbabilityTheory.SharedCondLaw`. -/
theorem SharedCondLaw.postprocess_indep {Ω Ω' α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {C' : Ω' → γ} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : SharedCondLaw A B μ A' B' μ')
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hC : AEMeasurable C μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') (hC' : AEMeasurable C' μ')
    (hC_law : μ.map C = μ'.map C')
    (hind : IndepFun (fun ω ↦ (B ω, A ω)) C μ)
    (hind' : IndepFun (fun ω' ↦ (B' ω', A' ω')) C' μ')
    {Φ : β × (α × γ) → δ} (hΦ : Measurable Φ) :
    SharedCondLaw (fun ω ↦ Φ (B ω, (A ω, C ω))) B μ
      (fun ω' ↦ Φ (B' ω', (A' ω', C' ω'))) B' μ' :=
  (h.prod_indep hA hB hC hA' hB' hC' hC_law hind hind').postprocess
    (hA.prodMk hC) hB (hA'.prodMk hC') hB' hΦ

/-- **Two-argument independent-innovation bridge for `SharedCondLaw`**: if
`SharedCondLaw A B μ A' B' μ'` holds on probability spaces and identically distributed `C` and `C'`
are independent of `(B, A)` and `(B', A')`, then `ω ↦ Φ (A ω, C ω)` given `B` under `μ` and
`ω' ↦ Φ (A' ω', C' ω')` given `B'` under `μ'` share a conditional law for any measurable
`Φ : α × γ → δ`. -/
theorem SharedCondLaw.comp_prod_indep {Ω Ω' α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A' : Ω' → α} {B' : Ω' → β} {C' : Ω' → γ} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : SharedCondLaw A B μ A' B' μ')
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hC : AEMeasurable C μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ') (hC' : AEMeasurable C' μ')
    (hC_law : μ.map C = μ'.map C')
    (hind : IndepFun (fun ω ↦ (B ω, A ω)) C μ)
    (hind' : IndepFun (fun ω' ↦ (B' ω', A' ω')) C' μ')
    {Φ : α × γ → δ} (hΦ : Measurable Φ) :
    SharedCondLaw (fun ω ↦ Φ (A ω, C ω)) B μ (fun ω' ↦ Φ (A' ω', C' ω')) B' μ' :=
  (h.prod_indep hA hB hC hA' hB' hC' hC_law hind hind').comp_left
    (hA.prodMk hC) hB (hA'.prodMk hC') hB' hΦ

/-- **Stagewise composition rule for `SharedCondLaw`**: if `A₁` given `B` shares a conditional law
with `A₁'` given `B'`, and `A₂` given `(B, A₁)` shares a conditional law with `A₂'` given
`(B', A₁')`, then `(A₁, A₂)` given `B` shares a conditional law with `(A₁', A₂')` given `B'`. -/
theorem SharedCondLaw.prod_of_stagewise {Ω Ω' α₁ α₂ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B : Ω → β} {μ : Measure Ω}
    {A₁' : Ω' → α₁} {A₂' : Ω' → α₂} {B' : Ω' → β} {μ' : Measure Ω'}
    (h₁ : SharedCondLaw A₁ B μ A₁' B' μ')
    (h₂ : SharedCondLaw A₂ (fun ω ↦ (B ω, A₁ ω)) μ A₂' (fun ω' ↦ (B' ω', A₁' ω')) μ')
    (hA₁ : AEMeasurable A₁ μ) (hA₂ : AEMeasurable A₂ μ) (hB : AEMeasurable B μ)
    (hA₁' : AEMeasurable A₁' μ') (hA₂' : AEMeasurable A₂' μ') (hB' : AEMeasurable B' μ') :
    SharedCondLaw (fun ω ↦ (A₁ ω, A₂ ω)) B μ (fun ω' ↦ (A₁' ω', A₂' ω')) B' μ' := by
  rcases h₁ with ⟨κ₁, hκ₁, hμ₁, hμ₁'⟩
  rcases h₂ with ⟨κ₂, hκ₂, hμ₂, hμ₂'⟩
  refine ⟨κ₁ ⊗ₖ κ₂, inferInstance, ?_, ?_⟩
  · calc μ.map (fun ω ↦ (B ω, (A₁ ω, A₂ ω)))
        = (μ.map (fun ω ↦ ((B ω, A₁ ω), A₂ ω))).map MeasurableEquiv.prodAssoc := by
            rw [AEMeasurable.map_map_of_aemeasurable
              MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hB.prodMk hA₁).prodMk hA₂)]
            rfl
      _ = (((μ.map B) ⊗ₘ κ₁) ⊗ₘ κ₂).map MeasurableEquiv.prodAssoc := by rw [hμ₂, hμ₁]
      _ = (μ.map B) ⊗ₘ (κ₁ ⊗ₖ κ₂) := Measure.compProd_assoc'
  · calc μ'.map (fun ω' ↦ (B' ω', (A₁' ω', A₂' ω')))
        = (μ'.map (fun ω' ↦ ((B' ω', A₁' ω'), A₂' ω'))).map MeasurableEquiv.prodAssoc := by
            rw [AEMeasurable.map_map_of_aemeasurable
              MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hB'.prodMk hA₁').prodMk hA₂')]
            rfl
      _ = (((μ'.map B') ⊗ₘ κ₁) ⊗ₘ κ₂).map MeasurableEquiv.prodAssoc := by rw [hμ₂', hμ₁']
      _ = (μ'.map B') ⊗ₘ (κ₁ ⊗ₖ κ₂) := Measure.compProd_assoc'

end ProbabilityTheory

end ClosureCalculus

section TiltedDensityAndConditionalIndependence

open MeasureTheory Filter
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma sfinite_map_of_map_prod_eq_compProd {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω} {κ : Kernel β α}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (h : μ.map (fun ω ↦ (B ω, A ω)) = (μ.map B) ⊗ₘ κ) :
    SFinite (μ.map B) := by
  by_contra h_not_sf
  have h0 : μ.map (fun ω ↦ (B ω, A ω)) = 0 :=
    h.trans (Measure.compProd_of_not_sfinite _ _ h_not_sf)
  have hB0 : μ.map B = 0 := by
    rw [← Measure.fst_map_prodMk₀ hB hA, h0, Measure.fst_zero]
  exact h_not_sf (hB0 ▸ inferInstance)

/-- **Tilted `compProd` disintegration identity**: if `κ` disintegrates `(B, A)_* μ = (B_* μ) ⊗ₘ κ`,
then weighting `μ` by any measurable density `g ∘ B` on the conditioning coordinate preserves the
exact same disintegration kernel `κ`:
`((μ.withDensity (g ∘ B)).map (fun ω ↦ (B ω, A ω))) = ((μ.withDensity (g ∘ B)).map B) ⊗ₘ κ`. -/
theorem map_prod_withDensity_comp_right_eq_compProd {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω} {κ : Kernel β α} [IsSFiniteKernel κ]
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    {g : β → ℝ≥0∞} (hg : Measurable g)
    (h : μ.map (fun ω ↦ (B ω, A ω)) = (μ.map B) ⊗ₘ κ) :
    (μ.withDensity (g ∘ B)).map (fun ω ↦ (B ω, A ω)) =
      ((μ.withDensity (g ∘ B)).map B) ⊗ₘ κ := by
  have hsf : SFinite (μ.map B) := sfinite_map_of_map_prod_eq_compProd hA hB h
  have hcomp : g ∘ B = (fun p : β × α ↦ g p.1) ∘ (fun ω ↦ (B ω, A ω)) := rfl
  rw [Measure.map_withDensity_comp hB hg.aemeasurable, Measure.withDensity_compProd hg, ← h, hcomp]
  exact Measure.map_withDensity_comp (g := fun ab : β × α ↦ g ab.1)
    (hB.prodMk hA) (hg.comp measurable_fst).aemeasurable

/-- **Tilted conditioning-marginal invariance for `SharedCondLaw`**: if
`SharedCondLaw A B μ A' B' μ'` holds, then weighting `μ` by `g ∘ B` and `μ'` by `g' ∘ B'` for
any measurable `g, g' : β → ℝ≥0∞` preserves `SharedCondLaw` via the exact same Markov kernel. -/
theorem SharedCondLaw.withDensity_right {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {A : Ω → α} {B : Ω → β} {μ : Measure Ω}
    {A' : Ω' → α} {B' : Ω' → β} {μ' : Measure Ω'}
    (h : SharedCondLaw A B μ A' B' μ')
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hA' : AEMeasurable A' μ') (hB' : AEMeasurable B' μ')
    {g g' : β → ℝ≥0∞} (hg : Measurable g) (hg' : Measurable g') :
    SharedCondLaw A B (μ.withDensity (g ∘ B)) A' B' (μ'.withDensity (g' ∘ B')) := by
  rcases h with ⟨κ, hκ, hμ, hμ'⟩
  exact ⟨κ, hκ, map_prod_withDensity_comp_right_eq_compProd hA hB hg hμ,
    map_prod_withDensity_comp_right_eq_compProd hA' hB' hg' hμ'⟩

/-- On a nonempty standard Borel target space with finite source measure `μ`, tilting `μ` by any
measurable weight `g ∘ B` on the conditioning coordinate preserves the conditional law of `A`
given `B` (`SharedCondLaw A B μ A B (μ.withDensity (g ∘ B))`). -/
theorem sharedCondLaw_withDensity_self {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] {A : Ω → α} {B : Ω → β} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) {g : β → ℝ≥0∞} (hg : Measurable g) :
    SharedCondLaw A B μ A B (μ.withDensity (g ∘ B)) := by
  have h := (SharedCondLaw.refl hA hB).withDensity_right hA hB hA hB
    (measurable_const : Measurable (fun _ : β ↦ (1 : ℝ≥0∞))) hg
  have h1 : μ.withDensity ((fun _ : β ↦ (1 : ℝ≥0∞)) ∘ B) = μ := by
    simp [Function.comp_def]
  rwa [h1] at h

private lemma condExp_indicator_withDensity_of_condIndep {Ω : Type*}
    {mF mG mH : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG P)
    {f : Ω → ℝ≥0∞} (hf : Measurable[mF ⊔ mG] f) [IsFiniteMeasure (P.withDensity f)]
    {H : Set Ω} (hH : MeasurableSet[mH] H) :
    (P.withDensity f)[H.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] =ᵐ[P.withDensity f]
      P[H.indicator (fun _ ↦ (1 : ℝ)) | mG] ∧
    (P.withDensity f)[H.indicator (fun _ ↦ (1 : ℝ)) | mG] =ᵐ[P.withDensity f]
      P[H.indicator (fun _ ↦ (1 : ℝ)) | mG] := by
  let Q := P.withDensity f
  have hmFG : mF ⊔ mG ≤ mΩ := sup_le hmF hmG
  have hf_mΩ : Measurable[mΩ] f := hf.mono hmFG le_rfl
  have h_lint : ∫⁻ ω, f ω ∂P ≠ ⊤ := by
    have hlt : Q Set.univ < ⊤ := measure_lt_top Q Set.univ
    rw [show Q Set.univ = ∫⁻ ω, f ω ∂P by
      rw [withDensity_apply f MeasurableSet.univ, Measure.restrict_univ]] at hlt
    exact hlt.ne
  have hf_lt_top : ∀ᵐ ω ∂P, f ω < ⊤ := ae_lt_top hf_mΩ h_lint
  let w : Ω → ℝ := fun ω ↦ (f ω).toReal
  have hw_int : Integrable w P := integrable_toReal_of_lintegral_ne_top hf_mΩ.aemeasurable h_lint
  have hw_sm : StronglyMeasurable[mF ⊔ mG] w := hf.ennreal_toReal.stronglyMeasurable
  let φ : Ω → ℝ := H.indicator (fun _ ↦ (1 : ℝ))
  let ψ : Ω → ℝ := P[φ | mG]
  have hφ_mΩ : MeasurableSet H := hmH _ hH
  have hφ_bdd : ∀ ω, ‖φ ω‖ ≤ 1 := fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hψ_bdd_P : ∀ᵐ ω ∂P, ‖ψ ω‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (Eventually.of_forall hφ_bdd)
  have hac : Q ≪ P := withDensity_absolutelyContinuous P f
  have hψ_sm_mG : StronglyMeasurable[mG] ψ := stronglyMeasurable_condExp
  have hψ_sm_mΩ : StronglyMeasurable ψ := hψ_sm_mG.mono hmG
  have hψ_int_Q : Integrable ψ Q :=
    (integrable_const (1 : ℝ)).mono' hψ_sm_mΩ.aestronglyMeasurable (hac hψ_bdd_P)
  have hφ_int_Q : Integrable φ Q := (integrable_const (1 : ℝ)).indicator hφ_mΩ
  have hφ_int_P : Integrable φ P := (integrable_const (1 : ℝ)).indicator hφ_mΩ
  have h_drop : P[φ | mF ⊔ mG] =ᵐ[P] ψ :=
    TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmF hmG hmH hCI hH
  have hwφ_int : Integrable (w * φ) P :=
    (hw_int.bdd_mul (stronglyMeasurable_const.indicator hφ_mΩ).aestronglyMeasurable
      (Eventually.of_forall hφ_bdd)).congr
      (Eventually.of_forall fun ω ↦ by rw [Pi.mul_apply]; exact mul_comm (φ ω) (w ω))
  have h_pull : P[w * φ | mF ⊔ mG] =ᵐ[P] w * P[φ | mF ⊔ mG] :=
    condExp_mul_of_aestronglyMeasurable_left hw_sm.aestronglyMeasurable hwφ_int hφ_int_P
  have hQ_FG : Q[φ | mF ⊔ mG] =ᵐ[Q] ψ := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmFG hφ_int_Q
      (fun _ _ _ ↦ hψ_int_Q.integrableOn) (fun s hs _ ↦ ?_)
      (hψ_sm_mG.mono (le_sup_right : mG ≤ mF ⊔ mG)).aestronglyMeasurable).symm
    have hs_mΩ : MeasurableSet s := hmFG _ hs
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hf_mΩ (ae_restrict_of_ae hf_lt_top) ψ
        hs_mΩ,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hf_mΩ (ae_restrict_of_ae hf_lt_top) φ
        hs_mΩ]
    simp_rw [smul_eq_mul]
    calc ∫ ω in s, w ω * ψ ω ∂P
        = ∫ ω in s, P[w * φ | mF ⊔ mG] ω ∂P := by
            refine setIntegral_congr_ae hs_mΩ ?_
            filter_upwards [h_pull, h_drop] with ω hp hd _
            rw [hp, Pi.mul_apply, hd]
      _ = ∫ ω in s, (w * φ) ω ∂P := setIntegral_condExp hmFG hwφ_int hs
      _ = ∫ ω in s, w ω * φ ω ∂P := rfl
  have hQ_G : Q[φ | mG] =ᵐ[Q] ψ := by
    have htower : Q[Q[φ | mF ⊔ mG] | mG] =ᵐ[Q] Q[φ | mG] :=
      condExp_condExp_of_le (le_sup_right : mG ≤ mF ⊔ mG) hmFG
    exact htower.symm.trans ((condExp_congr_ae hQ_FG).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmG hψ_sm_mG hψ_int_Q)))
  exact ⟨hQ_FG, hQ_G⟩

/-- **Preservation of σ-algebra conditional independence under a one-sided Radon–Nikodym tilt**:
if `mF` and `mH` are conditionally independent given `mG` under `P`, and `f : Ω → ℝ≥0∞` is
`(mF ⊔ mG)`-measurable with `P.withDensity f` finite, then `mF` and `mH` remain conditionally
independent given `mG` under `P.withDensity f`. -/
theorem CondIndep.withDensity_of_measurable_sup {Ω : Type*}
    {mF mG mH : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG P)
    {f : Ω → ℝ≥0∞} (hf : Measurable[mF ⊔ mG] f) [IsFiniteMeasure (P.withDensity f)] :
    CondIndep mG mF mH hmG (P.withDensity f) := by
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmF hmG hmH fun H hH ↦ ?_
  obtain ⟨hFG, hG⟩ := condExp_indicator_withDensity_of_condIndep hmF hmG hmH hCI hf hH
  exact hFG.trans hG.symm

/-- **Preservation of `CondIndepFun` under a Radon–Nikodym tilt on `(Y, Z)`**: if `Z` and `W` are
conditionally independent given `Y` under `P` and `g : β × α → ℝ≥0∞` is measurable such that
`P.withDensity (fun ω ↦ g (Y ω, Z ω))` is a finite measure, then `Z` and `W` remain conditionally
independent given `Y` under `P.withDensity (fun ω ↦ g (Y ω, Z ω))`. -/
theorem CondIndepFun.withDensity_comp_prod {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → α} {Y : Ω → β} {W : Ω → γ}
    (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (h : Z ⟂ᵢ[Y, hY; P] W) {g : β × α → ℝ≥0∞} (hg : Measurable g)
    [IsFiniteMeasure (P.withDensity (fun ω ↦ g (Y ω, Z ω)))] :
    Z ⟂ᵢ[Y, hY; P.withDensity (fun ω ↦ g (Y ω, Z ω))] W := by
  rw [condIndepFun_iff_condIndep] at h ⊢
  have hYZ : Measurable[mα.comap Z ⊔ mβ.comap Y] (fun ω ↦ g (Y ω, Z ω)) :=
    hg.comp (((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl).prodMk
      ((Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl))
  exact h.withDensity_of_measurable_sup hZ.comap_le hY.comap_le hW.comap_le hYZ

/-- **Preservation of `CondIndepFun` under a left-side Radon–Nikodym tilt `ρ ∘ Z`**: if `Z` and `W`
are conditionally independent given `Y` under `P` and `ρ : α → ℝ≥0∞` is measurable with
`P.withDensity (ρ ∘ Z)` finite, then `Z` and `W` remain conditionally independent given `Y` under
`P.withDensity (ρ ∘ Z)`. -/
theorem CondIndepFun.withDensity_left {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → α} {Y : Ω → β} {W : Ω → γ}
    (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (h : Z ⟂ᵢ[Y, hY; P] W) {ρ : α → ℝ≥0∞} (hρ : Measurable ρ)
    [hfin : IsFiniteMeasure (P.withDensity (ρ ∘ Z))] :
    Z ⟂ᵢ[Y, hY; P.withDensity (ρ ∘ Z)] W := by
  have : IsFiniteMeasure (P.withDensity (fun ω ↦ ρ (Y ω, Z ω).2)) := hfin
  exact h.withDensity_comp_prod hZ hY hW (g := fun p ↦ ρ p.2) (hρ.comp measurable_snd)

/-- **Preservation of `CondIndepFun` under a right-side Radon–Nikodym tilt `ρ ∘ W`**: if `Z` and
`W` are conditionally independent given `Y` under `P` and `ρ : γ → ℝ≥0∞` is measurable with
`P.withDensity (ρ ∘ W)` finite, then `Z` and `W` remain conditionally independent given `Y` under
`P.withDensity (ρ ∘ W)`. -/
theorem CondIndepFun.withDensity_right {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → α} {Y : Ω → β} {W : Ω → γ}
    (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (h : Z ⟂ᵢ[Y, hY; P] W) {ρ : γ → ℝ≥0∞} (hρ : Measurable ρ)
    [IsFiniteMeasure (P.withDensity (ρ ∘ W))] :
    Z ⟂ᵢ[Y, hY; P.withDensity (ρ ∘ W)] W :=
  (h.symm.withDensity_left hW hY hZ hρ).symm

/-- **Preservation of pair conditional independence `(V, X) ⟂ᵢ[Y] W` under tilting by `ρ ∘ V`**:
if `(V, X)` and `W` are conditionally independent given `Y` under `P` and `ρ : E₀ → ℝ≥0∞` is
measurable such that `P.withDensity (ρ ∘ V)` is a finite measure, then `(V, X)` and `W` remain
conditionally independent given `Y` under `P.withDensity (ρ ∘ V)`. -/
theorem CondIndepFun.withDensity_fst_left {Ω E₀ E₁ E₂ E₃ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace E₀] [MeasurableSpace E₁]
    [MeasurableSpace E₂] [MeasurableSpace E₃]
    {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → E₀} {X : Ω → E₁} {Y : Ω → E₂} {W : Ω → E₃}
    (hV : Measurable V) (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (h : (fun ω ↦ (V ω, X ω)) ⟂ᵢ[Y, hY; P] W)
    {ρ : E₀ → ℝ≥0∞} (hρ : Measurable ρ) [hfin : IsFiniteMeasure (P.withDensity (ρ ∘ V))] :
    (fun ω ↦ (V ω, X ω)) ⟂ᵢ[Y, hY; P.withDensity (ρ ∘ V)] W := by
  have : IsFiniteMeasure (P.withDensity ((fun vx : E₀ × E₁ ↦ ρ vx.1) ∘ fun ω ↦ (V ω, X ω))) := hfin
  exact h.withDensity_left (hV.prodMk hX) hY hW (ρ := fun vx ↦ ρ vx.1) (hρ.comp measurable_fst)

/-- **Conditional-law invariance of `W` given `Y` under a conditionally independent tilt**: if
`Z` and `W` are conditionally independent given `Y` under `P` (with `W` valued in a nonempty
standard Borel space) and `g : β × α → ℝ≥0∞` is measurable with
`P.withDensity (fun ω ↦ g (Y ω, Z ω))` finite, then `W` given `Y` shares the exact same regular
conditional distribution law under `P` and under `P.withDensity (fun ω ↦ g (Y ω, Z ω))`. -/
theorem CondIndepFun.sharedCondLaw_withDensity_comp_prod {Ω α β γ : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → α} {Y : Ω → β} {W : Ω → γ}
    (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (h : Z ⟂ᵢ[Y, hY; P] W) {g : β × α → ℝ≥0∞} (hg : Measurable g)
    [IsFiniteMeasure (P.withDensity (fun ω ↦ g (Y ω, Z ω)))] :
    SharedCondLaw W Y P W Y (P.withDensity (fun ω ↦ g (Y ω, Z ω))) := by
  let Q := P.withDensity (fun ω ↦ g (Y ω, Z ω))
  rw [condIndepFun_iff_condIndep] at h
  have hYZ : Measurable[mα.comap Z ⊔ mβ.comap Y] (fun ω ↦ g (Y ω, Z ω)) :=
    hg.comp (((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl).prodMk
      ((Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl))
  refine SharedCondLaw.of_condDistrib_ae_eq hW.aemeasurable hY.aemeasurable
    hW.aemeasurable hY.aemeasurable ?_
  apply Kernel.ae_eq_of_compProd_eq
  rw [compProd_map_condDistrib hY.aemeasurable hW.aemeasurable]
  refine Measure.ext_prod_iff.mpr fun {B s} hB hs ↦ ?_
  rw [Measure.compProd_apply_prod hB hs, Measure.map_apply (hY.prodMk hW) (hB.prod hs),
    Set.mk_preimage_prod]
  have hac : Q ≪ P := withDensity_absolutelyContinuous P _
  have hcd_P : (fun ω ↦ (condDistrib W Y P (Y ω)).real s) =ᵐ[P] P⟦W ⁻¹' s | mβ.comap Y⟧ :=
    condDistrib_ae_eq_condExp hY hW hs
  have hQ_G : Q⟦W ⁻¹' s | mβ.comap Y⟧ =ᵐ[Q] P⟦W ⁻¹' s | mβ.comap Y⟧ :=
    (condExp_indicator_withDensity_of_condIndep hZ.comap_le hY.comap_le hW.comap_le h hYZ
      ⟨s, hs, rfl⟩).2
  have hcd_Q : (fun ω ↦ (condDistrib W Y P (Y ω)).real s) =ᵐ[Q] Q⟦W ⁻¹' s | mβ.comap Y⟧ :=
    (hac.ae_eq hcd_P).trans hQ_G.symm
  have h_real : ∫ ω in Y ⁻¹' B, (condDistrib W Y P (Y ω)).real s ∂Q =
      Q.real (Y ⁻¹' B ∩ W ⁻¹' s) := by
    calc ∫ ω in Y ⁻¹' B, (condDistrib W Y P (Y ω)).real s ∂Q
        = ∫ ω in Y ⁻¹' B, (Q⟦W ⁻¹' s | mβ.comap Y⟧) ω ∂Q :=
            setIntegral_congr_ae (hY hB) (hcd_Q.mono fun _ hω _ ↦ hω)
      _ = ∫ ω in Y ⁻¹' B, (W ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂Q :=
            setIntegral_condExp hY.comap_le ((integrable_const 1).indicator (hW hs)) ⟨B, hB, rfl⟩
      _ = Q.real (Y ⁻¹' B ∩ W ⁻¹' s) := by
            rw [setIntegral_indicator (hW hs), setIntegral_const, smul_eq_mul, mul_one]
  rw [setLIntegral_map hB (Kernel.measurable_coe _ hs) hY]
  have hlt : ∫⁻ ω in Y ⁻¹' B, condDistrib W Y P (Y ω) s ∂Q ≠ ⊤ := by
    refine ne_of_lt ?_
    calc ∫⁻ ω in Y ⁻¹' B, condDistrib W Y P (Y ω) s ∂Q
        ≤ ∫⁻ _ in Y ⁻¹' B, 1 ∂Q := lintegral_mono fun _ ↦ prob_le_one
      _ = Q (Y ⁻¹' B) := by simp
      _ < ⊤ := measure_lt_top Q _
  have h_int_toReal : ∫ ω in Y ⁻¹' B, (condDistrib W Y P (Y ω)).real s ∂Q =
      (∫⁻ ω in Y ⁻¹' B, condDistrib W Y P (Y ω) s ∂Q).toReal := by
    simp_rw [measureReal_def]
    exact integral_toReal (f := fun ω ↦ condDistrib W Y P (Y ω) s)
      ((Kernel.measurable_coe _ hs).comp hY).aemeasurable.restrict
      (Eventually.of_forall fun ω ↦ measure_lt_top (condDistrib W Y P (Y ω)) s)
  rw [← ENNReal.ofReal_toReal hlt, ← h_int_toReal, h_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top Q _)]

/-- **Conditional-law invariance of `W` given `Y` under tilting by `ρ ∘ V`**: if `(V, X)` and `W`
are conditionally independent given `Y` under `P` (with `W` valued in a nonempty standard Borel
space) and `ρ : E₀ → ℝ≥0∞` is measurable with `P.withDensity (ρ ∘ V)` finite, then `W` given `Y`
shares the exact same regular conditional distribution law under `P` and `P.withDensity (ρ ∘ V)`. -/
theorem CondIndepFun.sharedCondLaw_withDensity_fst_left {Ω E₀ E₁ E₂ E₃ : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace E₀] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [MeasurableSpace E₃] [StandardBorelSpace E₃] [Nonempty E₃]
    {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → E₀} {X : Ω → E₁} {Y : Ω → E₂} {W : Ω → E₃}
    (hV : Measurable V) (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (h : (fun ω ↦ (V ω, X ω)) ⟂ᵢ[Y, hY; P] W)
    {ρ : E₀ → ℝ≥0∞} (hρ : Measurable ρ) [hfin : IsFiniteMeasure (P.withDensity (ρ ∘ V))] :
    SharedCondLaw W Y P W Y (P.withDensity (ρ ∘ V)) := by
  have : IsFiniteMeasure (P.withDensity (fun ω ↦ ρ (Y ω, (V ω, X ω)).2.1)) := hfin
  exact h.sharedCondLaw_withDensity_comp_prod (hV.prodMk hX) hY hW
    (g := fun p ↦ ρ p.2.1) (hρ.comp (measurable_fst.comp measurable_snd))

end ProbabilityTheory

end TiltedDensityAndConditionalIndependence

section NonVacuityWitnesses

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-- **Positive non-vacuity witness for `SharedCondLaw`**: on any nontrivial measurable spaces `α`
and `β` with measurable singletons, there exist probability measures `μ, μ'` on `β` and maps
`A, A' : β → α` and `B, B' : β → β` with distinct conditioning marginals (`μ.map B ≠ μ'.map B'`)
and distinct value marginals (`μ.map A ≠ μ'.map A'`) that satisfy `SharedCondLaw A B μ A' B' μ'`. -/
theorem exists_sharedCondLaw_nontrivial_witness {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nontrivial α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Nontrivial β] :
    ∃ (μ μ' : Measure β) (A A' : β → α) (B B' : β → β),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μ' ∧
        μ.map B ≠ μ'.map B' ∧ μ.map A ≠ μ'.map A' ∧
        SharedCondLaw A B μ A' B' μ' := by
  classical
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
  obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne β
  let f : β → α := Set.piecewise {b₀} (fun _ ↦ a₀) (fun _ ↦ a₁)
  have hf : Measurable f :=
    Measurable.piecewise (measurableSet_singleton b₀) measurable_const measurable_const
  have hfb₀ : f b₀ = a₀ := by simp [f]
  have hfb₁ : f b₁ = a₁ := by simp [f, hb.symm]
  refine ⟨Measure.dirac b₀, Measure.dirac b₁, f, f, id, id, inferInstance, inferInstance,
    ?_, ?_, ?_⟩
  · intro heq
    rw [Measure.map_id, Measure.map_id] at heq
    have happ := congrArg (fun ν : Measure β ↦ ν {b₀}) heq
    simp [hb.symm] at happ
  · intro heq
    rw [Measure.map_dirac' hf, Measure.map_dirac' hf, hfb₀, hfb₁] at heq
    have happ := congrArg (fun ν : Measure α ↦ ν {a₀}) heq
    simp [ha.symm] at happ
  · refine ⟨Kernel.deterministic f hf, inferInstance, ?_, ?_⟩
    · rw [Measure.map_id, Measure.compProd_deterministic, Measure.map_dirac' (by fun_prop),
        Measure.map_dirac' (by fun_prop)]
      rfl
    · rw [Measure.map_id, Measure.compProd_deterministic, Measure.map_dirac' (by fun_prop),
        Measure.map_dirac' (by fun_prop)]
      rfl

/-- **Negative non-vacuity witness for `SharedCondLaw`**: on any nonempty measurable space `β` and
nontrivial measurable space `α` with measurable singletons, there exist probability measures
`μ, μ'` on `β` and maps `A, A' : β → α` and `B, B' : β → β` with identical conditioning marginals
(`μ.map B = μ'.map B'`) that do **not** satisfy `SharedCondLaw A B μ A' B' μ'`. -/
theorem exists_not_sharedCondLaw_witness {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nontrivial α]
    [MeasurableSpace β] [Nonempty β] :
    ∃ (μ μ' : Measure β) (A A' : β → α) (B B' : β → β),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μ' ∧
        μ.map B = μ'.map B' ∧ ¬ SharedCondLaw A B μ A' B' μ' := by
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
  obtain ⟨b₀⟩ := ‹Nonempty β›
  refine ⟨Measure.dirac b₀, Measure.dirac b₀, fun _ ↦ a₀, fun _ ↦ a₁, id, id,
    inferInstance, inferInstance, rfl, fun h ↦ ?_⟩
  have hmap := h.map_eq_of_map_eq aemeasurable_const aemeasurable_id
    aemeasurable_const aemeasurable_id rfl
  rw [Measure.map_dirac' measurable_const, Measure.map_dirac' measurable_const] at hmap
  have happ := congrArg (fun ν : Measure α ↦ ν {a₀}) hmap
  simp [ha.symm] at happ

/-- **Sharpness witness for `SharedCondLaw.trans_of_absolutelyContinuous`**: without absolute
continuity of the conditioning marginals (`ν₁.map B₁ ≪ μ₁.map B₁'`), three-way transitivity of
`SharedCondLaw` fails on `ℝ` even when `μ₁ = μ₂`, `ν₁ = ν₂`, and all four measures are probability
measures. -/
theorem exists_not_sharedCondLaw_trans_without_absolutelyContinuous :
    ∃ (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) (A₁ A₁' A₂ A₂' B₁ B₁' B₂ B₂' : ℝ → ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
        SharedCondLaw A₁ B₁ ν₁ A₁' B₁' μ₁ ∧
        SharedCondLaw A₂ B₂ ν₂ A₂' B₂' μ₂ ∧
        SharedCondLaw A₁' B₁' μ₁ A₂' B₂' μ₂ ∧
        μ₁.map B₁' = μ₂.map B₂' ∧ ν₁.map B₁ = ν₂.map B₂ ∧
        ¬ SharedCondLaw A₁ B₁ ν₁ A₂ B₂ ν₂ := by
  classical
  let f : ℝ → ℝ := Set.piecewise {(0 : ℝ)} (fun _ ↦ 0) (fun _ ↦ 1)
  have hf : Measurable f :=
    Measurable.piecewise (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  let c0 : ℝ → ℝ := fun _ ↦ 0
  refine ⟨Measure.dirac 0, Measure.dirac 0, Measure.dirac 1, Measure.dirac 1,
    f, c0, c0, c0, id, id, id, id,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine ⟨Kernel.deterministic f hf, inferInstance, ?_, ?_⟩
    · rw [Measure.map_id, Measure.compProd_deterministic, Measure.map_dirac' (by fun_prop),
        Measure.map_dirac' (by fun_prop)]
      rfl
    · rw [Measure.map_id, Measure.compProd_deterministic, Measure.map_dirac' (by fun_prop),
        Measure.map_dirac' (by fun_prop)]
      simp [hf0, c0]
  · refine ⟨Kernel.deterministic c0 measurable_const, inferInstance, ?_, ?_⟩ <;>
    · rw [Measure.map_id, Measure.compProd_deterministic, Measure.map_dirac' (by fun_prop),
        Measure.map_dirac' (by fun_prop)]
      rfl
  · refine ⟨Kernel.deterministic c0 measurable_const, inferInstance, ?_, ?_⟩ <;>
    · rw [Measure.map_id, Measure.compProd_deterministic, Measure.map_dirac' (by fun_prop),
        Measure.map_dirac' (by fun_prop)]
      rfl
  · intro h
    have hmap := h.map_eq_of_map_eq hf.aemeasurable aemeasurable_id
      aemeasurable_const aemeasurable_id rfl
    rw [Measure.map_dirac' hf, Measure.map_dirac' measurable_const, hf1] at hmap
    have happ := congrArg (fun ν : Measure ℝ ↦ ν {1}) hmap
    simp at happ

end ProbabilityTheory

end NonVacuityWitnesses
