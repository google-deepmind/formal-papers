module

public import PaperLib.Probability.SublinearExpectation.Duality

/-!
# Credal Upper Expectations, Peng Capacities, and Bounded Continuous Function Envelopes

This module develops Choquet–Peng credal upper and lower probabilities (`upperProb`, `lowerProb`)
and credal upper and lower expectations (`upperExpectation`, `lowerExpectationMeasure`) generated
by families of countably additive probability measures `𝓟 : Set (Measure Ω)`, bridging measure-
theoretic envelopes with Peng's axiomatic sublinear expectations (`IsSublinearExpectation`) on
bounded continuous observables `Ω →ᵇ ℝ`.

We establish the Peng capacity calculus (boundary values, monotonicity, complement duality,
outer-measure finite subadditivity, disjoint superadditivity, mixed disjoint bounds, indicator
expectations, `Ω →ᵇ ℝ` sublinear expectation and `1`-Lipschitz continuity, and `Bool` Knightian
separation). Countable subadditivity, the monotone continuity dichotomy, escaping-Dirac
non-tightness counterexamples, and sublinear Markov, Chebyshev, Chernoff–Cramér, and First
Borel–Cantelli theorems are developed in `PaperLib.Probability.SublinearExpectation.TailBound`.

## Main declarations

* `ProbabilityTheory.upperProb`, `ProbabilityTheory.lowerProb`,
  `ProbabilityTheory.upperExpectation`, `ProbabilityTheory.lowerExpectationMeasure`,
  `ProbabilityTheory.bcfUpperExpectation`, `ProbabilityTheory.bcfLowerExpectation`: credal
  capacities and expectations on `Ω` and `Ω →ᵇ ℝ`.
* `ProbabilityTheory.lowerProb_eq_one_sub_upperProb_compl`, `ProbabilityTheory.upperProb_union_le`,
  `ProbabilityTheory.upperProb_biUnion_finset_le`,
  `ProbabilityTheory.add_lowerProb_le_lowerProb_union`,
  `ProbabilityTheory.upperExpectation_indicator_one`,
  `ProbabilityTheory.isSublinearExpectation_bcfUpperExpectation`,
  `ProbabilityTheory.lowerExpectation_bcfUpperExpectation`: Peng capacity calculus and `Ω →ᵇ ℝ`
  sublinear expectation bridge.
* `ProbabilityTheory.boolDiracCredal`, `ProbabilityTheory.mem_boolDiracCredal_iff`,
  `ProbabilityTheory.lowerProb_lt_upperProb_boolDiracCredal`,
  `ProbabilityTheory.exists_credal_lowerProb_lt_upperProb_bool`: two-Dirac Knightian separation
  witness on `Bool`.

## References

* Ryan Martin, *Valid and efficient imprecise-probabilistic inference with partial priors, II.
  General framework*, arXiv:2211.14567 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Credal upper and lower probabilities and expectations -/

section CredalDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Credal upper probability** (upper Peng capacity) `V_𝓟(A) := sup_{P ∈ 𝓟} P.real A`. -/
noncomputable def upperProb (𝓟 : Set (Measure Ω)) (A : Set Ω) : ℝ :=
  sSup ((fun P : Measure Ω ↦ P.real A) '' 𝓟)

/-- Function-level unfolding of `upperProb 𝓟`. -/
theorem upperProb_def (𝓟 : Set (Measure Ω)) :
    upperProb 𝓟 = fun A ↦ sSup ((fun P : Measure Ω ↦ P.real A) '' 𝓟) := by rfl

/-- Pointwise evaluation `upperProb 𝓟 A = sSup ((fun P ↦ P.real A) '' 𝓟)`. -/
@[simp, grind =] theorem upperProb_apply (𝓟 : Set (Measure Ω)) (A : Set Ω) :
    upperProb 𝓟 A = sSup ((fun P : Measure Ω ↦ P.real A) '' 𝓟) := by rfl

/-- On a singleton credal set `{P}`, `upperProb {P} A` reduces to `P.real A`. -/
theorem upperProb_singleton (P : Measure Ω) (A : Set Ω) :
    upperProb {P} A = P.real A := by simp [upperProb_apply]

/-- **Credal lower probability** (lower Peng capacity) `v_𝓟(A) := inf_{P ∈ 𝓟} P.real A`. -/
noncomputable def lowerProb (𝓟 : Set (Measure Ω)) (A : Set Ω) : ℝ :=
  sInf ((fun P : Measure Ω ↦ P.real A) '' 𝓟)

/-- Function-level unfolding of `lowerProb 𝓟`. -/
theorem lowerProb_def (𝓟 : Set (Measure Ω)) :
    lowerProb 𝓟 = fun A ↦ sInf ((fun P : Measure Ω ↦ P.real A) '' 𝓟) := by rfl

/-- Pointwise evaluation `lowerProb 𝓟 A = sInf ((fun P ↦ P.real A) '' 𝓟)`. -/
@[simp, grind =] theorem lowerProb_apply (𝓟 : Set (Measure Ω)) (A : Set Ω) :
    lowerProb 𝓟 A = sInf ((fun P : Measure Ω ↦ P.real A) '' 𝓟) := by rfl

/-- On a singleton credal set `{P}`, `lowerProb {P} A` reduces to `P.real A`. -/
theorem lowerProb_singleton (P : Measure Ω) (A : Set Ω) :
    lowerProb {P} A = P.real A := by simp [lowerProb_apply]

/-- **Credal upper expectation** `sup_{P ∈ 𝓟} ∫ ω, X ω ∂P` of `X : Ω → ℝ` across `𝓟`. -/
noncomputable def upperExpectation (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  sSup ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)

/-- Function-level unfolding of `upperExpectation 𝓟`. -/
theorem upperExpectation_def (𝓟 : Set (Measure Ω)) :
    upperExpectation 𝓟 = fun X ↦ sSup ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) := by rfl

/-- Pointwise evaluation `upperExpectation 𝓟 X = sSup ((fun P ↦ ∫ ω, X ω ∂P) '' 𝓟)`. -/
@[simp, grind =] theorem upperExpectation_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    upperExpectation 𝓟 X = sSup ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) := by rfl

/-- On a singleton credal set `{P}`, `upperExpectation {P} X` reduces to `∫ ω, X ω ∂P`. -/
theorem upperExpectation_singleton (P : Measure Ω) (X : Ω → ℝ) :
    upperExpectation {P} X = ∫ ω, X ω ∂P := by simp [upperExpectation_apply]

/-- **Credal lower expectation** `inf_{P ∈ 𝓟} ∫ ω, X ω ∂P` of `X : Ω → ℝ` across `𝓟`. -/
noncomputable def lowerExpectationMeasure (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  sInf ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)

/-- Function-level unfolding of `lowerExpectationMeasure 𝓟`. -/
theorem lowerExpectationMeasure_def (𝓟 : Set (Measure Ω)) :
    lowerExpectationMeasure 𝓟 = fun X ↦ sInf ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) := by rfl

/-- Pointwise evaluation `lowerExpectationMeasure 𝓟 X = sInf ((fun P ↦ ∫ ω, X ω ∂P) '' 𝓟)`. -/
@[simp, grind =] theorem lowerExpectationMeasure_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    lowerExpectationMeasure 𝓟 X = sInf ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) := by rfl

/-- On a singleton credal set `{P}`, `lowerExpectationMeasure {P} X` reduces to `∫ ω, X ω ∂P`. -/
theorem lowerExpectationMeasure_singleton (P : Measure Ω) (X : Ω → ℝ) :
    lowerExpectationMeasure {P} X = ∫ ω, X ω ∂P := by simp [lowerExpectationMeasure_apply]

end CredalDefs

section BoundedContinuousDefs
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]

/-- **Credal upper expectation on bounded continuous functions** `Ω →ᵇ ℝ`. -/
noncomputable def bcfUpperExpectation (𝓟 : Set (Measure Ω)) (f : Ω →ᵇ ℝ) : ℝ :=
  upperExpectation 𝓟 f

/-- Function-level unfolding of `bcfUpperExpectation 𝓟`. -/
theorem bcfUpperExpectation_def (𝓟 : Set (Measure Ω)) :
    bcfUpperExpectation 𝓟 = fun f : Ω →ᵇ ℝ ↦ upperExpectation 𝓟 f := by rfl

/-- Pointwise evaluation `bcfUpperExpectation 𝓟 f = upperExpectation 𝓟 f`. -/
@[simp, grind =] theorem bcfUpperExpectation_apply (𝓟 : Set (Measure Ω)) (f : Ω →ᵇ ℝ) :
    bcfUpperExpectation 𝓟 f = upperExpectation 𝓟 f := by rfl

/-- On a singleton credal set `{P}`, `bcfUpperExpectation {P} f` reduces to `∫ ω, f ω ∂P`. -/
theorem bcfUpperExpectation_singleton (P : Measure Ω) (f : Ω →ᵇ ℝ) :
    bcfUpperExpectation {P} f = ∫ ω, f ω ∂P := by simp [bcfUpperExpectation_apply]

/-- **Credal lower expectation on bounded continuous functions** `Ω →ᵇ ℝ`. -/
noncomputable def bcfLowerExpectation (𝓟 : Set (Measure Ω)) (f : Ω →ᵇ ℝ) : ℝ :=
  lowerExpectationMeasure 𝓟 f

/-- Function-level unfolding of `bcfLowerExpectation 𝓟`. -/
theorem bcfLowerExpectation_def (𝓟 : Set (Measure Ω)) :
    bcfLowerExpectation 𝓟 = fun f : Ω →ᵇ ℝ ↦ lowerExpectationMeasure 𝓟 f := by rfl

/-- Pointwise evaluation `bcfLowerExpectation 𝓟 f = lowerExpectationMeasure 𝓟 f`. -/
@[simp, grind =] theorem bcfLowerExpectation_apply (𝓟 : Set (Measure Ω)) (f : Ω →ᵇ ℝ) :
    bcfLowerExpectation 𝓟 f = lowerExpectationMeasure 𝓟 f := by rfl

/-- On a singleton credal set `{P}`, `bcfLowerExpectation {P} f` reduces to `∫ ω, f ω ∂P`. -/
theorem bcfLowerExpectation_singleton (P : Measure Ω) (f : Ω →ᵇ ℝ) :
    bcfLowerExpectation {P} f = ∫ ω, f ω ∂P := by simp [bcfLowerExpectation_apply]

end BoundedContinuousDefs

/-! ### 2. Peng capacity calculus and `Ω →ᵇ ℝ` sublinear expectation -/

section PengCapacityCalculus
variable {Ω : Type*} [MeasurableSpace Ω] {𝓟 : Set (Measure Ω)}

/-- For any probability credal family `𝓟`, `{P.real A | P ∈ 𝓟}` is bounded above by `1`. -/
theorem bddAbove_image_measureReal (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (A : Set Ω) :
    BddAbove ((fun P : Measure Ω ↦ P.real A) '' 𝓟) := by
  refine ⟨1, fun _ ⟨P, hP, hPr⟩ ↦ ?_⟩; subst hPr; have := hprob P hP
  exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ

/-- For any family of measures `𝓟` and `A : Set Ω`, `{P.real A | P ∈ 𝓟}` is bounded below by `0`. -/
theorem bddBelow_image_measureReal (𝓟 : Set (Measure Ω)) (A : Set Ω) :
    BddBelow ((fun P : Measure Ω ↦ P.real A) '' 𝓟) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩

/-- Every probability measure `P ∈ 𝓟` satisfies `P.real A ≤ upperProb 𝓟 A`. -/
theorem le_upperProb_of_mem (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {P : Measure Ω} (hP : P ∈ 𝓟) (A : Set Ω) : P.real A ≤ upperProb 𝓟 A :=
  le_csSup (bddAbove_image_measureReal hprob A) ⟨P, hP, rfl⟩

/-- Every measure `P ∈ 𝓟` satisfies `lowerProb 𝓟 A ≤ P.real A`. -/
theorem lowerProb_le_of_mem {P : Measure Ω} (hP : P ∈ 𝓟) (A : Set Ω) :
    lowerProb 𝓟 A ≤ P.real A :=
  csInf_le (bddBelow_image_measureReal 𝓟 A) ⟨P, hP, rfl⟩

/-- The credal upper probability of `∅` vanishes for any `𝓟 : Set (Measure Ω)`. -/
theorem upperProb_empty (𝓟 : Set (Measure Ω)) : upperProb 𝓟 ∅ = 0 := by
  rcases 𝓟.eq_empty_or_nonempty with rfl | hne
  · simp [upperProb_apply]
  · apply le_antisymm
    · rw [upperProb_apply]; refine csSup_le (hne.image _) ?_; rintro _ ⟨P, _, rfl⟩; simp
    · obtain ⟨P, hP⟩ := hne
      simpa using (le_csSup ⟨0, by rintro _ ⟨Q, _, rfl⟩; simp⟩ ⟨P, hP, rfl⟩ :
        P.real ∅ ≤ upperProb 𝓟 ∅)

/-- The credal lower probability of `∅` vanishes for any `𝓟 : Set (Measure Ω)`. -/
theorem lowerProb_empty (𝓟 : Set (Measure Ω)) : lowerProb 𝓟 ∅ = 0 := by
  rcases 𝓟.eq_empty_or_nonempty with rfl | hne
  · simp [lowerProb_apply]
  · apply le_antisymm
    · obtain ⟨P, hP⟩ := hne; simpa using lowerProb_le_of_mem hP (∅ : Set Ω)
    · rw [lowerProb_apply]; refine le_csInf (hne.image _) ?_; rintro _ ⟨P, _, rfl⟩; simp

/-- For a nonempty credal set of probability measures, `upperProb 𝓟 Set.univ = 1`. -/
theorem upperProb_univ (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    upperProb 𝓟 Set.univ = 1 := by
  apply le_antisymm
  · rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; have := hprob P hP; exact probReal_univ.le
  · obtain ⟨P, hP⟩ := hne; have := hprob P hP
    simpa [probReal_univ] using le_upperProb_of_mem hprob hP Set.univ

/-- For a nonempty credal set of probability measures, `lowerProb 𝓟 Set.univ = 1`. -/
theorem lowerProb_univ (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    lowerProb 𝓟 Set.univ = 1 := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := hne; have := hprob P hP
    simpa [probReal_univ] using lowerProb_le_of_mem hP (Set.univ : Set Ω)
  · rw [lowerProb_apply]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; have := hprob P hP; exact probReal_univ.ge

/-- Credal lower probability is nonnegative for any `𝓟` and `A : Set Ω`. -/
theorem lowerProb_nonneg (𝓟 : Set (Measure Ω)) (A : Set Ω) : 0 ≤ lowerProb 𝓟 A := by
  rcases 𝓟.eq_empty_or_nonempty with rfl | hne
  · simp [lowerProb_apply]
  · rw [lowerProb_apply]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg

/-- Sandwich `lowerProb 𝓟 A ≤ upperProb 𝓟 A` for a nonempty family of probability measures. -/
theorem lowerProb_le_upperProb (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (A : Set Ω) : lowerProb 𝓟 A ≤ upperProb 𝓟 A :=
  let ⟨_, hP⟩ := hne; (lowerProb_le_of_mem hP A).trans (le_upperProb_of_mem hprob hP A)

/-- Credal upper probability is nonnegative for a nonempty family of probability measures. -/
theorem upperProb_nonneg (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (A : Set Ω) : 0 ≤ upperProb 𝓟 A :=
  (lowerProb_nonneg 𝓟 A).trans (lowerProb_le_upperProb hne hprob A)

/-- Credal upper probability is at most `1` for a nonempty family of probability measures. -/
theorem upperProb_le_one (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (A : Set Ω) : upperProb 𝓟 A ≤ 1 := by
  rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
  exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ

/-- Credal lower probability is at most `1` for a nonempty family of probability measures. -/
theorem lowerProb_le_one (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (A : Set Ω) : lowerProb 𝓟 A ≤ 1 :=
  (lowerProb_le_upperProb hne hprob A).trans (upperProb_le_one hne hprob A)

/-- **Credal monotonicity of `upperProb`**: enlarging `𝓟₁ ⊆ 𝓟₂` increases upper probability. -/
theorem upperProb_mono_credal {𝓟₁ 𝓟₂ : Set (Measure Ω)} (hne₁ : 𝓟₁.Nonempty)
    (hprob₂ : ∀ P ∈ 𝓟₂, IsProbabilityMeasure P) (hsub : 𝓟₁ ⊆ 𝓟₂) (A : Set Ω) :
    upperProb 𝓟₁ A ≤ upperProb 𝓟₂ A :=
  csSup_le_csSup (bddAbove_image_measureReal hprob₂ A) (hne₁.image _) (image_mono hsub)

/-- **Credal antitonicity of `lowerProb`**: enlarging `𝓟₁ ⊆ 𝓟₂` decreases lower probability. -/
theorem lowerProb_anti_credal {𝓟₁ 𝓟₂ : Set (Measure Ω)} (hne₁ : 𝓟₁.Nonempty)
    (hsub : 𝓟₁ ⊆ 𝓟₂) (A : Set Ω) :
    lowerProb 𝓟₂ A ≤ lowerProb 𝓟₁ A :=
  csInf_le_csInf (bddBelow_image_measureReal 𝓟₂ A) (hne₁.image _) (image_mono hsub)

/-- **Set monotonicity of `upperProb`**: `A ⊆ B` implies `upperProb 𝓟 A ≤ upperProb 𝓟 B`. -/
theorem upperProb_mono_set (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {A B : Set Ω} (hAB : A ⊆ B) : upperProb 𝓟 A ≤ upperProb 𝓟 B := by
  rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
  exact (measureReal_mono hAB).trans (le_upperProb_of_mem hprob hP B)

/-- **Set monotonicity of `lowerProb`**: `A ⊆ B` implies `lowerProb 𝓟 A ≤ lowerProb 𝓟 B`. -/
theorem lowerProb_mono_set (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {A B : Set Ω} (hAB : A ⊆ B) : lowerProb 𝓟 A ≤ lowerProb 𝓟 B := by
  rw [lowerProb_apply]; refine le_csInf (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
  exact (lowerProb_le_of_mem hP A).trans (measureReal_mono hAB)

/-- **Complement duality (`lowerProb` from `upperProb`)**: for any measurable event `A`,
`lowerProb 𝓟 A = 1 - upperProb 𝓟 Aᶜ`. -/
theorem lowerProb_eq_one_sub_upperProb_compl (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : Set Ω} (hA : MeasurableSet A) :
    lowerProb 𝓟 A = 1 - upperProb 𝓟 Aᶜ := by
  apply le_antisymm
  · have hsup : upperProb 𝓟 Aᶜ ≤ 1 - lowerProb 𝓟 A := by
      rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
      have hcompl : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hA
      linarith [lowerProb_le_of_mem hP A]
    linarith
  · rw [lowerProb_apply]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
    have hcompl : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hA
    linarith [le_upperProb_of_mem hprob hP Aᶜ]

/-- **Complement duality (`upperProb` from `lowerProb`)**: for any measurable event `A`,
`upperProb 𝓟 A = 1 - lowerProb 𝓟 Aᶜ`. -/
theorem upperProb_eq_one_sub_lowerProb_compl (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : Set Ω} (hA : MeasurableSet A) :
    upperProb 𝓟 A = 1 - lowerProb 𝓟 Aᶜ := by
  have h := lowerProb_eq_one_sub_upperProb_compl hne hprob hA.compl
  rw [compl_compl] at h; linarith

/-- **Binary outer-measure subadditivity of `upperProb`** across arbitrary `A, B : Set Ω`. -/
theorem upperProb_union_le (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (A B : Set Ω) : upperProb 𝓟 (A ∪ B) ≤ upperProb 𝓟 A + upperProb 𝓟 B := by
  rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (measureReal_union_le A B).trans
    (add_le_add (le_upperProb_of_mem hprob hP A) (le_upperProb_of_mem hprob hP B))

/-- **Finite subadditivity of `upperProb`** across any `Finset`-indexed union of subsets. -/
theorem upperProb_biUnion_finset_le {ι : Type*} (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (s : Finset ι) (A : ι → Set Ω) :
    upperProb 𝓟 (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, upperProb 𝓟 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, upperProb_empty,
      Finset.sum_empty, le_refl]
  | insert i t hi ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert hi]
    exact (upperProb_union_le hne hprob (A i) (⋃ j ∈ t, A j)).trans (add_le_add le_rfl ih)

/-- Finite subadditivity of `upperProb` across a `[Fintype ι]`-indexed union of subsets. -/
theorem upperProb_iUnion_fintype_le {ι : Type*} [Fintype ι] (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (A : ι → Set Ω) :
    upperProb 𝓟 (⋃ i, A i) ≤ ∑ i, upperProb 𝓟 (A i) := by
  simpa using upperProb_biUnion_finset_le hne hprob Finset.univ A

/-- **Disjoint superadditivity of `lowerProb`** for disjoint measurable events. -/
theorem add_lowerProb_le_lowerProb_union (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A B : Set Ω}
    (hd : Disjoint A B) (hB : MeasurableSet B) :
    lowerProb 𝓟 A + lowerProb 𝓟 B ≤ lowerProb 𝓟 (A ∪ B) := by
  rw [lowerProb_apply]; refine le_csInf (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; dsimp only; have := hprob P hP; rw [measureReal_union hd hB]
  exact add_le_add (lowerProb_le_of_mem hP A) (lowerProb_le_of_mem hP B)

/-- **Mixed disjoint inequality (`lowerProb (A ∪ B) ≤ upperProb A + lowerProb B`)**. -/
theorem lowerProb_union_le_upperProb_add_lowerProb (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A B : Set Ω}
    (hd : Disjoint A B) (hB : MeasurableSet B) :
    lowerProb 𝓟 (A ∪ B) ≤ upperProb 𝓟 A + lowerProb 𝓟 B := by
  have hsub : lowerProb 𝓟 (A ∪ B) - upperProb 𝓟 A ≤ lowerProb 𝓟 B := by
    refine le_csInf (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only; have := hprob P hP
    have hunion : P.real (A ∪ B) = P.real A + P.real B := measureReal_union hd hB
    linarith [lowerProb_le_of_mem hP (A ∪ B), le_upperProb_of_mem hprob hP A]
  linarith

/-- **Mixed disjoint inequality (`upperProb A + lowerProb B ≤ upperProb (A ∪ B)`)**. -/
theorem upperProb_add_lowerProb_le_upperProb_union (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A B : Set Ω}
    (hd : Disjoint A B) (hB : MeasurableSet B) :
    upperProb 𝓟 A + lowerProb 𝓟 B ≤ upperProb 𝓟 (A ∪ B) := by
  have hle : upperProb 𝓟 A ≤ upperProb 𝓟 (A ∪ B) - lowerProb 𝓟 B := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only; have := hprob P hP
    have hunion : P.real (A ∪ B) = P.real A + P.real B := measureReal_union hd hB
    linarith [le_upperProb_of_mem hprob hP (A ∪ B), lowerProb_le_of_mem hP B]
  linarith

/-- Symmetric mixed disjoint bound `lowerProb 𝓟 (A ∪ B) ≤ lowerProb 𝓟 A + upperProb 𝓟 B`. -/
theorem lowerProb_union_le_lowerProb_add_upperProb (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A B : Set Ω}
    (hd : Disjoint A B) (hA : MeasurableSet A) :
    lowerProb 𝓟 (A ∪ B) ≤ lowerProb 𝓟 A + upperProb 𝓟 B := by
  rw [union_comm, add_comm]
  exact lowerProb_union_le_upperProb_add_lowerProb hne hprob hd.symm hA

end PengCapacityCalculus

/-! ### 3. Observable expectations, indicator duality, and `Ω →ᵇ ℝ` bridge -/

section ObservableExpectations
variable {Ω : Type*} [MeasurableSpace Ω] {𝓟 : Set (Measure Ω)}

/-- **Indicator identity for `upperExpectation`** on measurable events `A`. -/
theorem upperExpectation_indicator_one (𝓟 : Set (Measure Ω)) {A : Set Ω} (hA : MeasurableSet A) :
    upperExpectation 𝓟 (A.indicator 1) = upperProb 𝓟 A := by
  rw [upperExpectation_apply, upperProb_apply]
  congr 1; ext r; simp only [mem_image, integral_indicator_one hA]

/-- **Indicator identity for `lowerExpectationMeasure`** on measurable events `A`. -/
theorem lowerExpectationMeasure_indicator_one (𝓟 : Set (Measure Ω)) {A : Set Ω}
    (hA : MeasurableSet A) :
    lowerExpectationMeasure 𝓟 (A.indicator 1) = lowerProb 𝓟 A := by
  rw [lowerExpectationMeasure_apply, lowerProb_apply]
  congr 1; ext r; simp only [mem_image, integral_indicator_one hA]

/-- Upper boundedness of `{∫ (-X) ∂P | P ∈ 𝓟}` implies lower boundedness of `{∫ X ∂P | P ∈ 𝓟}`. -/
theorem bddBelow_image_integral_of_bddAbove_neg {X : Ω → ℝ}
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, -X ω ∂P) '' 𝓟)) :
    BddBelow ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) := by
  obtain ⟨B, hB⟩ := hbdd; refine ⟨-B, ?_⟩; rintro _ ⟨P, hP, rfl⟩
  have hneg : ∫ ω, -X ω ∂P ≤ B := hB ⟨P, hP, rfl⟩
  rw [integral_neg] at hneg; linarith

/-- Under `BddAbove`, every `P ∈ 𝓟` satisfies `∫ ω, X ω ∂P ≤ upperExpectation 𝓟 X`. -/
theorem le_upperExpectation_of_mem {X : Ω → ℝ}
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)) {P : Measure Ω} (hP : P ∈ 𝓟) :
    ∫ ω, X ω ∂P ≤ upperExpectation 𝓟 X :=
  le_csSup hbdd ⟨P, hP, rfl⟩

/-- Under `BddBelow`, every `P ∈ 𝓟` satisfies `lowerExpectationMeasure 𝓟 X ≤ ∫ ω, X ω ∂P`. -/
theorem lowerExpectationMeasure_le_of_mem {X : Ω → ℝ}
    (hbdd : BddBelow ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)) {P : Measure Ω} (hP : P ∈ 𝓟) :
    lowerExpectationMeasure 𝓟 X ≤ ∫ ω, X ω ∂P :=
  csInf_le hbdd ⟨P, hP, rfl⟩

/-- Sandwich `lowerExpectationMeasure 𝓟 X ≤ upperExpectation 𝓟 X` under boundedness. -/
theorem lowerExpectationMeasure_le_upperExpectation (hne : 𝓟.Nonempty) {X : Ω → ℝ}
    (hbddLow : BddBelow ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟))
    (hbddUp : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)) :
    lowerExpectationMeasure 𝓟 X ≤ upperExpectation 𝓟 X :=
  let ⟨_, hP⟩ := hne
  (lowerExpectationMeasure_le_of_mem hbddLow hP).trans (le_upperExpectation_of_mem hbddUp hP)

/-- **Conjugate duality of credal expectations**:
`lowerExpectationMeasure 𝓟 X = -upperExpectation 𝓟 (-X)` under nonemptiness and `BddAbove`. -/
theorem lowerExpectationMeasure_eq_neg_upperExpectation_neg (hne : 𝓟.Nonempty) {X : Ω → ℝ}
    (hbddNeg : BddAbove ((fun P : Measure Ω ↦ ∫ ω, -X ω ∂P) '' 𝓟)) :
    lowerExpectationMeasure 𝓟 X = -upperExpectation 𝓟 (-X) := by
  have hbddLow := bddBelow_image_integral_of_bddAbove_neg hbddNeg
  apply le_antisymm
  · have hsup : upperExpectation 𝓟 (-X) ≤ -lowerExpectationMeasure 𝓟 X := by
      refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only
      have hle := lowerExpectationMeasure_le_of_mem hbddLow hP
      have hneg : ∫ ω, (-X) ω ∂P = -∫ ω, X ω ∂P := integral_neg X
      linarith
    linarith
  · refine le_csInf (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only
    have hle : ∫ ω, (-X) ω ∂P ≤ upperExpectation 𝓟 (-X) := le_csSup hbddNeg ⟨P, hP, rfl⟩
    have hneg : ∫ ω, (-X) ω ∂P = -∫ ω, X ω ∂P := integral_neg X
    linarith

/-- Nonnegativity of `upperExpectation 𝓟 X` when `0 ≤ X` pointwise and `𝓟` is nonempty. -/
theorem upperExpectation_nonneg (hne : 𝓟.Nonempty) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)) :
    0 ≤ upperExpectation 𝓟 X :=
  let ⟨_, hP⟩ := hne; (integral_nonneg hX).trans (le_upperExpectation_of_mem hbdd hP)

/-- Pointwise monotonicity of `upperExpectation 𝓟` under integrability and upper boundedness. -/
theorem upperExpectation_mono (hne : 𝓟.Nonempty) {X Y : Ω → ℝ} (hXY : X ≤ Y)
    (hXint : ∀ P ∈ 𝓟, Integrable X P) (hYint : ∀ P ∈ 𝓟, Integrable Y P)
    (hbddY : BddAbove ((fun P : Measure Ω ↦ ∫ ω, Y ω ∂P) '' 𝓟)) :
    upperExpectation 𝓟 X ≤ upperExpectation 𝓟 Y := by
  rw [upperExpectation_apply]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (integral_mono (hXint P hP) (hYint P hP) hXY).trans (le_upperExpectation_of_mem hbddY hP)

end ObservableExpectations

section BoundedContinuousBridge
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  {𝓟 : Set (Measure Ω)}

/-- Every `f : Ω →ᵇ ℝ` is integrable against every probability measure `P ∈ 𝓟`. -/
theorem integrable_bcf_of_mem (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {P : Measure Ω} (hP : P ∈ 𝓟) (f : Ω →ᵇ ℝ) : Integrable f P := by
  have := hprob P hP; exact f.integrable P

/-- For every probability measure `P` and `f : Ω →ᵇ ℝ`, `|∫ ω, f ω ∂P| ≤ ‖f‖`. -/
theorem abs_integral_bcf_le_norm (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω →ᵇ ℝ) :
    |∫ ω, f ω ∂P| ≤ ‖f‖ :=
  (Real.norm_eq_abs _).symm.trans_le (f.norm_integral_le_norm P)

/-- `{∫ ω, f ω ∂P | P ∈ 𝓟}` is bounded above by `‖f‖` for every `f : Ω →ᵇ ℝ`. -/
theorem bddAbove_image_integral_bcf (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (f : Ω →ᵇ ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, f ω ∂P) '' 𝓟) := by
  refine ⟨‖f‖, ?_⟩; rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
  exact (le_abs_self _).trans (abs_integral_bcf_le_norm P f)

/-- `{∫ ω, f ω ∂P | P ∈ 𝓟}` is bounded below by `-‖f‖` for every `f : Ω →ᵇ ℝ`. -/
theorem bddBelow_image_integral_bcf (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (f : Ω →ᵇ ℝ) :
    BddBelow ((fun P : Measure Ω ↦ ∫ ω, f ω ∂P) '' 𝓟) := by
  refine ⟨-‖f‖, ?_⟩; rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
  exact neg_le_of_abs_le (abs_integral_bcf_le_norm P f)

/-- Positive linear expectation `(Ω →ᵇ ℝ) →ₚ[ℝ] ℝ` induced by integrating against `P`. -/
noncomputable def bcfIntegralPositiveLinearMap (P : Measure Ω) [IsFiniteMeasure P] :
    (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ ∫ ω, f ω ∂P
      map_add' := fun f g ↦ integral_add (f.integrable P) (g.integrable P)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; exact integral_const_mul c f }
    fun _ hf ↦ integral_nonneg hf

/-- Underlying function unfolding of `bcfIntegralPositiveLinearMap P`. -/
theorem bcfIntegralPositiveLinearMap_def (P : Measure Ω) [IsFiniteMeasure P] :
    (bcfIntegralPositiveLinearMap P : (Ω →ᵇ ℝ) → ℝ) = fun f ↦ ∫ ω, f ω ∂P := by rfl

/-- Pointwise evaluation `bcfIntegralPositiveLinearMap P f = ∫ ω, f ω ∂P`. -/
@[simp, grind =] theorem bcfIntegralPositiveLinearMap_apply (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω →ᵇ ℝ) : bcfIntegralPositiveLinearMap P f = ∫ ω, f ω ∂P := by rfl

/-- On a probability space, `bcfIntegralPositiveLinearMap P` normalizes `(1 : Ω →ᵇ ℝ)` to `1`. -/
theorem bcfIntegralPositiveLinearMap_one (P : Measure Ω) [IsProbabilityMeasure P] :
    bcfIntegralPositiveLinearMap P 1 = 1 := by
  rw [bcfIntegralPositiveLinearMap_apply]
  change ∫ _ : Ω, (1 : ℝ) ∂P = 1; simp [probReal_univ]

private noncomputable def bcfCredalLinearSet
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) : Set ((Ω →ᵇ ℝ) →ₚ[ℝ] ℝ) :=
  Set.range fun P : 𝓟 ↦
    @bcfIntegralPositiveLinearMap Ω _ _ _ P.val (by have := hprob P.val P.property; infer_instance)

private lemma image_bcfCredalLinearSet_eq (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (f : Ω →ᵇ ℝ) :
    ((fun φ : (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ ↦ φ f) '' bcfCredalLinearSet hprob) =
      (fun P : Measure Ω ↦ ∫ ω, f ω ∂P) '' 𝓟 := by
  ext r; simp only [bcfCredalLinearSet, mem_image, mem_range, Subtype.exists]
  exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, hr⟩ ↦ ⟨P, hP, hr⟩, fun ⟨P, hP, hr⟩ ↦ ⟨_, ⟨P, hP, rfl⟩, hr⟩⟩

private lemma image_credalLinearMaps_eq (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (f : Ω →ᵇ ℝ) :
    (fun P : Measure Ω ↦ ∫ ω, f ω ∂P) '' 𝓟 =
      (fun φ : (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ ↦ φ f) ''
        {φ : (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ | ∃ P ∈ 𝓟, ∀ g : Ω →ᵇ ℝ, φ g = ∫ ω, g ω ∂P} := by
  ext r; simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, hr⟩; have := hprob P hP
    exact ⟨bcfIntegralPositiveLinearMap P, ⟨P, hP, fun _ ↦ rfl⟩, hr⟩
  · rintro ⟨φ, ⟨P, hP, hφ⟩, hr⟩; exact ⟨P, hP, (hφ f).symm.trans hr⟩

/-- `bcfUpperExpectation 𝓟` equals `upperLinearEnvelope` on the linear expectation set of `𝓟`. -/
theorem bcfUpperExpectation_eq_upperLinearEnvelope (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (f : Ω →ᵇ ℝ) :
    bcfUpperExpectation 𝓟 f =
      upperLinearEnvelope
        {φ : (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ | ∃ P ∈ 𝓟, ∀ g : Ω →ᵇ ℝ, φ g = ∫ ω, g ω ∂P} f := by
  rw [bcfUpperExpectation_apply, upperExpectation_apply, upperLinearEnvelope_apply,
    image_credalLinearMaps_eq hprob f]

/-- `bcfLowerExpectation 𝓟` equals `lowerLinearEnvelope` on the linear expectation set of `𝓟`. -/
theorem bcfLowerExpectation_eq_lowerLinearEnvelope (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (f : Ω →ᵇ ℝ) :
    bcfLowerExpectation 𝓟 f =
      lowerLinearEnvelope
        {φ : (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ | ∃ P ∈ 𝓟, ∀ g : Ω →ᵇ ℝ, φ g = ∫ ω, g ω ∂P} f := by
  rw [bcfLowerExpectation_apply, lowerExpectationMeasure_apply, lowerLinearEnvelope_apply,
    image_credalLinearMaps_eq hprob f]

/-- **Sublinearity of `bcfUpperExpectation` on `Ω →ᵇ ℝ`** relative to `(1 : Ω →ᵇ ℝ)`. -/
theorem isSublinearExpectation_bcfUpperExpectation (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    IsSublinearExpectation (1 : Ω →ᵇ ℝ) (bcfUpperExpectation 𝓟) := by
  have hne : (bcfCredalLinearSet hprob).Nonempty :=
    let ⟨P, hP⟩ := hne; ⟨_, ⟨⟨P, hP⟩, rfl⟩⟩
  have hunit : ∀ φ ∈ bcfCredalLinearSet hprob, φ 1 = 1 := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩; have := hprob P hP; exact bcfIntegralPositiveLinearMap_one P
  have hbdd : ∀ f : Ω →ᵇ ℝ,
      BddAbove ((fun φ : (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ ↦ φ f) '' bcfCredalLinearSet hprob) := fun f ↦ by
    rw [image_bcfCredalLinearSet_eq hprob f]; exact bddAbove_image_integral_bcf hprob f
  have heq : bcfUpperExpectation 𝓟 = upperLinearEnvelope (bcfCredalLinearSet hprob) :=
    funext fun f ↦ by simp [bcfUpperExpectation_apply, image_bcfCredalLinearSet_eq hprob f]
  rw [heq]; exact isSublinearExpectation_upperLinearEnvelope hne hunit hbdd

/-- Pointwise conjugacy `lowerExpectation (bcfUpperExpectation 𝓟) f = bcfLowerExpectation 𝓟 f`. -/
theorem lowerExpectation_bcfUpperExpectation_apply (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (f : Ω →ᵇ ℝ) :
    lowerExpectation (bcfUpperExpectation 𝓟) f = bcfLowerExpectation 𝓟 f := by
  rw [lowerExpectation_apply, bcfUpperExpectation_apply, bcfLowerExpectation_apply]
  have hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, -f ω ∂P) '' 𝓟) :=
    bddAbove_image_integral_bcf hprob (-f)
  exact (lowerExpectationMeasure_eq_neg_upperExpectation_neg hne hbdd).symm

/-- **Conjugate lower expectation on `Ω →ᵇ ℝ`**: `lowerExpectation ... = bcfLowerExpectation 𝓟`. -/
theorem lowerExpectation_bcfUpperExpectation (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    lowerExpectation (bcfUpperExpectation 𝓟) = bcfLowerExpectation 𝓟 :=
  funext (lowerExpectation_bcfUpperExpectation_apply hne hprob)

/-- **Sup-norm `1`-Lipschitz bound** for `bcfUpperExpectation 𝓟`. -/
theorem abs_bcfUpperExpectation_sub_le_norm (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (f g : Ω →ᵇ ℝ) :
    |bcfUpperExpectation 𝓟 f - bcfUpperExpectation 𝓟 g| ≤ ‖f - g‖ :=
  (isSublinearExpectation_bcfUpperExpectation hne hprob).abs_sub_le_norm
    (fun z ω ↦ by simpa using z.apply_le_norm ω) f g

/-- **Sup-norm `1`-Lipschitz bound** for `bcfLowerExpectation 𝓟`. -/
theorem abs_bcfLowerExpectation_sub_le_norm (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (f g : Ω →ᵇ ℝ) :
    |bcfLowerExpectation 𝓟 f - bcfLowerExpectation 𝓟 g| ≤ ‖f - g‖ := by
  rw [← lowerExpectation_bcfUpperExpectation_apply hne hprob f,
    ← lowerExpectation_bcfUpperExpectation_apply hne hprob g]
  exact (isSublinearExpectation_bcfUpperExpectation hne hprob).abs_lowerExpectation_sub_le_norm
    (fun z ω ↦ by simpa using z.apply_le_norm ω) f g

/-- `bcfUpperExpectation 𝓟` is `1`-Lipschitz on `Ω →ᵇ ℝ`. -/
theorem lipschitzWith_bcfUpperExpectation (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    LipschitzWith 1 (bcfUpperExpectation 𝓟) :=
  (isSublinearExpectation_bcfUpperExpectation hne hprob).lipschitzWith
    fun z ω ↦ by simpa using z.apply_le_norm ω

/-- `bcfLowerExpectation 𝓟` is `1`-Lipschitz on `Ω →ᵇ ℝ`. -/
theorem lipschitzWith_bcfLowerExpectation (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    LipschitzWith 1 (bcfLowerExpectation 𝓟) := by
  rw [← lowerExpectation_bcfUpperExpectation hne hprob]
  exact (isSublinearExpectation_bcfUpperExpectation hne hprob).lipschitzWith_lowerExpectation
    fun z ω ↦ by simpa using z.apply_le_norm ω

/-- Continuity of `bcfUpperExpectation 𝓟` with respect to the supremum norm on `Ω →ᵇ ℝ`. -/
theorem continuous_bcfUpperExpectation (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    Continuous (bcfUpperExpectation 𝓟) :=
  (lipschitzWith_bcfUpperExpectation hne hprob).continuous

/-- Continuity of `bcfLowerExpectation 𝓟` with respect to the supremum norm on `Ω →ᵇ ℝ`. -/
theorem continuous_bcfLowerExpectation (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    Continuous (bcfLowerExpectation 𝓟) :=
  (lipschitzWith_bcfLowerExpectation hne hprob).continuous

end BoundedContinuousBridge

/-! ### 4. Two-Dirac Knightian separation witness on `Bool` -/

section BoolSeparationWitness

/-- Two-Dirac credal set `{Measure.dirac false, Measure.dirac true}` on `Bool`. -/
noncomputable def boolDiracCredal : Set (Measure Bool) :=
  {Measure.dirac false, Measure.dirac true}

/-- Definitional unfolding of `boolDiracCredal`. -/
theorem boolDiracCredal_def :
    boolDiracCredal = {Measure.dirac false, Measure.dirac true} := by rfl

/-- Membership characterization for `boolDiracCredal`. -/
@[simp, grind =] theorem mem_boolDiracCredal_iff {P : Measure Bool} :
    P ∈ boolDiracCredal ↔ P = Measure.dirac false ∨ P = Measure.dirac true := by
  simp [boolDiracCredal_def]

/-- `boolDiracCredal` is nonempty. -/
theorem nonempty_boolDiracCredal : boolDiracCredal.Nonempty :=
  ⟨Measure.dirac false, mem_boolDiracCredal_iff.mpr (Or.inl rfl)⟩

/-- Every measure in `boolDiracCredal` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_of_mem_boolDiracCredal {P : Measure Bool}
    (hP : P ∈ boolDiracCredal) : IsProbabilityMeasure P := by
  rcases mem_boolDiracCredal_iff.mp hP with rfl | rfl <;> infer_instance

/-- Under `boolDiracCredal`, `lowerProb boolDiracCredal {true} = 0`. -/
theorem lowerProb_boolDiracCredal_singleton_true :
    lowerProb boolDiracCredal ({true} : Set Bool) = 0 := by
  apply le_antisymm _ (lowerProb_nonneg boolDiracCredal ({true} : Set Bool))
  have hle := lowerProb_le_of_mem (𝓟 := boolDiracCredal) (P := Measure.dirac false)
    (mem_boolDiracCredal_iff.mpr (Or.inl rfl)) ({true} : Set Bool)
  have h0 : (Measure.dirac false).real ({true} : Set Bool) = 0 := by simp [Measure.real]
  linarith

/-- Under `boolDiracCredal`, `upperProb boolDiracCredal {true} = 1`. -/
theorem upperProb_boolDiracCredal_singleton_true :
    upperProb boolDiracCredal ({true} : Set Bool) = 1 := by
  apply le_antisymm (upperProb_le_one nonempty_boolDiracCredal
    (fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP) ({true} : Set Bool))
  have hge := le_upperProb_of_mem (𝓟 := boolDiracCredal)
    (fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP)
    (P := Measure.dirac true) (mem_boolDiracCredal_iff.mpr (Or.inr rfl)) ({true} : Set Bool)
  have h1 : (Measure.dirac true).real ({true} : Set Bool) = 1 := by simp [Measure.real]
  linarith

/-- Strict Knightian capacity gap `0 = lowerProb < upperProb = 1` for `{true}` on `Bool`. -/
theorem lowerProb_lt_upperProb_boolDiracCredal :
    lowerProb boolDiracCredal ({true} : Set Bool) <
      upperProb boolDiracCredal ({true} : Set Bool) := by
  rw [lowerProb_boolDiracCredal_singleton_true, upperProb_boolDiracCredal_singleton_true]
  exact zero_lt_one

/-- **Non-vacuity witness on `Bool`** with strict Knightian capacity gap `lowerProb < upperProb`. -/
theorem exists_credal_lowerProb_lt_upperProb_bool :
    ∃ (𝓟 : Set (Measure Bool)) (A : Set Bool),
      𝓟.Nonempty ∧ (∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧ MeasurableSet A ∧
        lowerProb 𝓟 A < upperProb 𝓟 A :=
  ⟨boolDiracCredal, {true}, nonempty_boolDiracCredal,
    fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP, trivial,
    lowerProb_lt_upperProb_boolDiracCredal⟩

end BoolSeparationWitness

end ProbabilityTheory
