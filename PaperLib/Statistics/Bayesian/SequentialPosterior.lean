module

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.StrongLaw

/-!
# Sequential Bayesian Posterior Martingales and Asymptotic Identifiability

This module develops measure-theoretic sequential Bayesian posterior processes on filtered
probability spaces, Lévy upward martingale convergence, asymptotic posterior consistency under
identifiability and conditionally i.i.d. observations, discrete likelihood-product posterior
recursions, and Bayesian threshold stopping times:

1. **Sequential Bayesian posterior process** (`ProbabilityTheory.posteriorProb`): for any
   measurable event `A` on a probability space `(Ω, mΩ, P)` equipped with a filtration
   `ℱ : Filtration ℕ mΩ`, the conditional expectation process `n ↦ P[1_A | ℱ n]` is a
   `[0, 1]`-bounded `ℱ`-martingale converging `P`-almost surely to `P[1_A | ⨆ n, ℱ n]` by Lévy's
   upward theorem.
2. **Asymptotic identifiability and posterior consistency**
   (`ProbabilityTheory.IsAsymptoticallyIdentifiable`): when `1_A` agrees `P`-almost everywhere with
   a `(⨆ n, ℱ n)`-measurable random variable—for instance when an empirical observable separates
   `A` and `Aᶜ` almost surely under `P[|A]` and `P[|Aᶜ]`, or when finite-alphabet observations are
   conditionally i.i.d. given `A` with distinct conditional laws via the Strong Law of Large
   Numbers—the Bayesian posterior `posteriorProb P ℱ A n` converges `P`-almost surely to `1_A`.
3. **Discrete Bayes update recursion** (`ProbabilityTheory.discretePosteriorProb`): closed-form
   likelihood-product formula and one-step Bayes recursion for binary hypotheses with conditionally
   i.i.d. observations, together with almost-sure coincidence with `posteriorProb`.
4. **Sequential Bayesian threshold stopping times** (`ProbabilityTheory.bayesThresholdTime`): first
   hitting time `n ≥ 1` at which `min (π n ω) (1 - π n ω) ≤ β`, proved to be an `ℱ`-stopping
   time and `P`-almost surely finite for every `β > 0` under asymptotic identifiability.

## Main declarations

- `ProbabilityTheory.posteriorProb`, `ProbabilityTheory.posteriorProb_def`,
  `ProbabilityTheory.stronglyMeasurable_posteriorProb`,
  `ProbabilityTheory.integrable_posteriorProb`, `ProbabilityTheory.martingale_posteriorProb`,
  `ProbabilityTheory.ae_nonneg_posteriorProb`, `ProbabilityTheory.ae_le_one_posteriorProb`,
  `ProbabilityTheory.posteriorProb_compl_ae_eq`, `ProbabilityTheory.tendsto_ae_posteriorProb`.
- `ProbabilityTheory.IsAsymptoticallyIdentifiable`,
  `ProbabilityTheory.isAsymptoticallyIdentifiable_def`,
  `ProbabilityTheory.isAsymptoticallyIdentifiable_iff`,
  `ProbabilityTheory.IsAsymptoticallyIdentifiable.compl`,
  `ProbabilityTheory.IsAsymptoticallyIdentifiable.tendsto_ae_posteriorProb`,
  `ProbabilityTheory.IsAsymptoticallyIdentifiable.eventually_posteriorProb_lt_or`,
  `ProbabilityTheory.IsAsymptoticallyIdentifiable.of_tendsto_ae_cond`,
  `ProbabilityTheory.isAsymptoticallyIdentifiable_of_condIID`.
- `ProbabilityTheory.discretePosteriorProb`, `ProbabilityTheory.discretePosteriorProb_def`,
  `ProbabilityTheory.discretePosteriorProb_zero`,
  `ProbabilityTheory.discretePosteriorProb_nonneg`,
  `ProbabilityTheory.discretePosteriorProb_le_one`,
  `ProbabilityTheory.one_sub_discretePosteriorProb`,
  `ProbabilityTheory.discretePosteriorProb_succ`,
  `ProbabilityTheory.posteriorProb_ae_eq_discretePosteriorProb`.
- `ProbabilityTheory.bayesThresholdTime`, `ProbabilityTheory.bayesThresholdTime_def`,
  `ProbabilityTheory.isStoppingTime_bayesThresholdTime`,
  `ProbabilityTheory.one_le_bayesThresholdTime`,
  `ProbabilityTheory.lt_of_lt_bayesThresholdTime`,
  `ProbabilityTheory.ae_ne_top_bayesThresholdTime`,
  `ProbabilityTheory.stoppedValue_bayesThresholdTime_le`.

## References

* Aneesh Raghavan, M. Umar B. Niazi, Karl H. Johansson, *Sequential Binary Hypothesis Testing
  with Competing Agents under Information Asymmetry*, arXiv:2504.02743 (2025) (source licensed
  under CC BY 4.0).
-/

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Sequential Bayesian posterior martingale and Lévy convergence -/

section PosteriorMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Sequential Bayesian posterior probability `P(A | ℱ n)` of a measurable event `A` along a
discrete-time filtration `ℱ : Filtration ℕ mΩ`. -/
@[expose]
public noncomputable def posteriorProb (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (A : Set Ω)
    (n : ℕ) : Ω → ℝ :=
  P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n]

/-- Definitional unfolding of `ProbabilityTheory.posteriorProb`. -/
public theorem posteriorProb_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (A : Set Ω) (n : ℕ) :
    posteriorProb P ℱ A n = P[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] :=
  rfl

/-- `posteriorProb P ℱ A n` is strongly `ℱ n`-measurable. -/
public theorem stronglyMeasurable_posteriorProb (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (A : Set Ω)
    (n : ℕ) : StronglyMeasurable[ℱ n] (posteriorProb P ℱ A n) :=
  stronglyMeasurable_condExp

/-- `posteriorProb P ℱ A n` is `P`-integrable. -/
public theorem integrable_posteriorProb (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (A : Set Ω) (n : ℕ) : Integrable (posteriorProb P ℱ A n) P :=
  integrable_condExp

/-- On a finite measure space, `n ↦ posteriorProb P ℱ A n` is an `ℱ`-martingale. -/
public theorem martingale_posteriorProb (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    (A : Set Ω) : Martingale (posteriorProb P ℱ A) ℱ P :=
  martingale_condExp (A.indicator (fun _ ↦ (1 : ℝ))) ℱ P

/-- `posteriorProb P ℱ A n` is `P`-almost everywhere nonnegative. -/
public theorem ae_nonneg_posteriorProb (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (A : Set Ω) (n : ℕ) :
    0 ≤ᵐ[P] posteriorProb P ℱ A n :=
  condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- `posteriorProb P ℱ A n` is `P`-almost everywhere at most `1`. -/
public theorem ae_le_one_posteriorProb (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    (A : Set Ω) (hA : MeasurableSet A) (n : ℕ) :
    posteriorProb P ℱ A n ≤ᵐ[P] (1 : Ω → ℝ) := by
  have hind_le : A.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] (1 : Ω → ℝ) :=
    Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [hω]
  have hmono := condExp_mono (integrable_const (1 : ℝ) |>.indicator hA) (integrable_const (1 : ℝ))
    hind_le (m := ℱ n)
  exact hmono.trans_eq (EventuallyEq.of_eq (condExp_const (ℱ.le n) (1 : ℝ)))

/-- Complementarity of sequential Bayesian posteriors: `P(Aᶜ | ℱ n) = 1 - P(A | ℱ n)` `P`-a.e. -/
public theorem posteriorProb_compl_ae_eq (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    (A : Set Ω) (hA : MeasurableSet A) (n : ℕ) :
    posteriorProb P ℱ Aᶜ n =ᵐ[P] fun ω ↦ 1 - posteriorProb P ℱ A n ω := by
  have hint1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have hintA : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P := hint1.indicator hA
  have hfn :
      Aᶜ.indicator (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [posteriorProb_def, hfn]
  refine (condExp_sub hint1 hintA (ℱ n)).trans ?_
  rw [condExp_const (ℱ.le n) (1 : ℝ)]
  rfl

/-- **Lévy's upward theorem for Bayesian posteriors**: on a finite measure space,
`posteriorProb P ℱ A n` converges `P`-almost surely as `n → ∞` to `P[1_A | ⨆ n, ℱ n]`. -/
public theorem tendsto_ae_posteriorProb (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    (A : Set Ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ posteriorProb P ℱ A n ω) atTop
      (𝓝 (P[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n, ℱ n] ω)) :=
  MeasureTheory.tendsto_ae_condExp (A.indicator (fun _ ↦ (1 : ℝ)))

end PosteriorMartingale

/-! ### Asymptotic identifiability and Bayesian posterior consistency -/

section AsymptoticIdentifiability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An event `A` is **asymptotically identifiable** with respect to a filtration `ℱ` under `P` if
its indicator agrees `P`-almost everywhere with a `(⨆ n, ℱ n)`-strongly measurable function. -/
@[expose]
public def IsAsymptoticallyIdentifiable (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (A : Set Ω) :
    Prop :=
  ∃ g : Ω → ℝ, StronglyMeasurable[⨆ n, ℱ n] g ∧ A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] g

/-- Definitional unfolding of `ProbabilityTheory.IsAsymptoticallyIdentifiable`. -/
public theorem isAsymptoticallyIdentifiable_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (A : Set Ω) :
    IsAsymptoticallyIdentifiable P ℱ A =
      (∃ g : Ω → ℝ, StronglyMeasurable[⨆ n, ℱ n] g ∧ A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] g) :=
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsAsymptoticallyIdentifiable`. -/
public theorem isAsymptoticallyIdentifiable_iff (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (A : Set Ω) :
    IsAsymptoticallyIdentifiable P ℱ A ↔
      ∃ g : Ω → ℝ, StronglyMeasurable[⨆ n, ℱ n] g ∧ A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] g :=
  Iff.rfl

/-- Asymptotic identifiability is preserved under set complementation. -/
public theorem IsAsymptoticallyIdentifiable.compl {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {A : Set Ω} (hA : IsAsymptoticallyIdentifiable P ℱ A) :
    IsAsymptoticallyIdentifiable P ℱ Aᶜ := by
  obtain ⟨g, hg_sm, hg_ae⟩ := hA
  refine ⟨fun ω ↦ 1 - g ω, stronglyMeasurable_const.sub hg_sm, ?_⟩
  filter_upwards [hg_ae] with ω hω
  by_cases hmem : ω ∈ A <;> simp [hmem, ← hω]

/-- **Posterior consistency under asymptotic identifiability**: if `A` is measurable and
asymptotically identifiable w.r.t. `ℱ`, then `posteriorProb P ℱ A n` converges `P`-almost surely
to the indicator `A.indicator 1` (i.e. to `1` on `A` and to `0` on `Aᶜ`). -/
public theorem IsAsymptoticallyIdentifiable.tendsto_ae_posteriorProb {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {A : Set Ω} (hA_meas : MeasurableSet A)
    (hA_id : IsAsymptoticallyIdentifiable P ℱ A) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ posteriorProb P ℱ A n ω) atTop
      (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
  obtain ⟨g, hg_sm, hg_ae⟩ := hA_id
  have hint : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hle : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  have hcond_eq : P[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n, ℱ n] =ᵐ[P]
      A.indicator (fun _ ↦ (1 : ℝ)) := by
    refine (condExp_congr_ae hg_ae).trans ?_
    rw [condExp_of_stronglyMeasurable hle hg_sm (hint.congr hg_ae)]
    exact hg_ae.symm
  filter_upwards [ProbabilityTheory.tendsto_ae_posteriorProb P ℱ A, hcond_eq] with ω hlim heq
  exact heq ▸ hlim

/-- For any positive confidence threshold `β > 0`, under asymptotic identifiability, for
`P`-almost every `ω`, there exists `N` such that for all `n > N`, either
`posteriorProb P ℱ A n ω < β` or `1 - posteriorProb P ℱ A n ω < β`. -/
public theorem IsAsymptoticallyIdentifiable.eventually_posteriorProb_lt_or {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {A : Set Ω} (hA_meas : MeasurableSet A)
    (hA_id : IsAsymptoticallyIdentifiable P ℱ A) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N,
      posteriorProb P ℱ A n ω < β ∨ 1 - posteriorProb P ℱ A n ω < β := by
  filter_upwards [hA_id.tendsto_ae_posteriorProb hA_meas] with ω hlim
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω] at hlim
    have hev : ∀ᶠ n in atTop, 1 - posteriorProb P ℱ A n ω < β := by
      have hsub : Tendsto (fun n ↦ 1 - posteriorProb P ℱ A n ω) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub hlim
      rw [sub_self] at hsub
      exact hsub (Iio_mem_nhds hβ)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun n hn ↦ Or.inr (hN n hn.le)⟩
  · simp only [Set.indicator_of_notMem hω] at hlim
    have hev : ∀ᶠ n in atTop, posteriorProb P ℱ A n ω < β := hlim (Iio_mem_nhds hβ)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun n hn ↦ Or.inl (hN n hn.le)⟩

/-- **Separating-observable criterion for asymptotic identifiability**: if a sequence of
`(⨆ k, ℱ k)`-measurable real observables `X n` converges `P[|A]`-a.e. to `c₀` and `P[|Aᶜ]`-a.e. to
`c₁` with `c₀ ≠ c₁`, then `A` is asymptotically identifiable with respect to `ℱ`. -/
public theorem IsAsymptoticallyIdentifiable.of_tendsto_ae_cond {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A : Set Ω} (hA : MeasurableSet A)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable[⨆ k, ℱ k] (X n))
    {c₀ c₁ : ℝ} (hc : c₀ ≠ c₁)
    (hlim₀ : ∀ᵐ ω ∂P[|A], Tendsto (fun n ↦ X n ω) atTop (𝓝 c₀))
    (hlim₁ : ∀ᵐ ω ∂P[|Aᶜ], Tendsto (fun n ↦ X n ω) atTop (𝓝 c₁)) :
    IsAsymptoticallyIdentifiable P ℱ A := by
  let S : Set Ω := {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 c₀)}
  have hS_meas : MeasurableSet[⨆ k, ℱ k] S := measurableSet_tendsto (𝓝 c₀) hX
  refine ⟨S.indicator (fun _ ↦ (1 : ℝ)), stronglyMeasurable_const.indicator hS_meas, ?_⟩
  have hP_top : P A ≠ ⊤ := measure_ne_top P A
  have hPc_top : P Aᶜ ≠ ⊤ := measure_ne_top P Aᶜ
  have hASc : P (A ∩ Sᶜ) = 0 := by
    have hcond : (P[|A]) Sᶜ = 0 := ae_iff.mp hlim₀
    rw [cond_apply hA] at hcond
    rcases eq_or_ne (P A) 0 with h0 | hpos
    · exact measure_mono_null Set.inter_subset_left h0
    · rw [mul_eq_zero] at hcond
      rcases hcond with hinv | hinter
      · exact absurd hinv (ENNReal.inv_ne_zero.mpr hP_top)
      · exact hinter
  have hAcS : P (Aᶜ ∩ S) = 0 := by
    have hsub : Aᶜ ∩ S ⊆ Aᶜ ∩ {ω | ¬ Tendsto (fun n ↦ X n ω) atTop (𝓝 c₁)} := by
      intro ω ⟨hωAc, hωS⟩
      refine ⟨hωAc, fun h1 ↦ hc (tendsto_nhds_unique hωS h1)⟩
    refine measure_mono_null hsub ?_
    have hcond : (P[|Aᶜ]) {ω | ¬ Tendsto (fun n ↦ X n ω) atTop (𝓝 c₁)} = 0 := ae_iff.mp hlim₁
    rw [cond_apply hA.compl] at hcond
    rcases eq_or_ne (P Aᶜ) 0 with h0 | hpos
    · exact measure_mono_null Set.inter_subset_left h0
    · rw [mul_eq_zero] at hcond
      rcases hcond with hinv | hinter
      · exact absurd hinv (ENNReal.inv_ne_zero.mpr hPc_top)
      · exact hinter
  rw [EventuallyEq, ae_iff]
  have hdiff : {ω | ¬ A.indicator (fun _ ↦ (1 : ℝ)) ω = S.indicator (fun _ ↦ (1 : ℝ)) ω} ⊆
      (A ∩ Sᶜ) ∪ (Aᶜ ∩ S) := by
    intro ω hω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ S <;> simp_all
  exact measure_mono_null hdiff (measure_union_null hASc hAcS)

/-- **Strong Law of Large Numbers criterion for conditionally i.i.d. observations**: if `Y n`
takes values in a finite measurable space `S` and is conditionally i.i.d. given `A` and given `Aᶜ`
with distinct conditional distributions `(P[|A]).map (Y 0) ≠ (P[|Aᶜ]).map (Y 0)`, then `A` is
asymptotically identifiable with respect to `prefixFiltration Y hY`. -/
public theorem isAsymptoticallyIdentifiable_of_condIID {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Y : ℕ → Ω → S} (hY : ∀ n, Measurable (Y n))
    {A : Set Ω} (hA : MeasurableSet A) (hA0 : P A ≠ 0) (hAc0 : P Aᶜ ≠ 0)
    (hind₀ : Pairwise ((· ⟂ᵢ[P[|A]] ·) on Y))
    (hident₀ : ∀ n, IdentDistrib (Y n) (Y 0) (P[|A]) (P[|A]))
    (hind₁ : Pairwise ((· ⟂ᵢ[P[|Aᶜ]] ·) on Y))
    (hident₁ : ∀ n, IdentDistrib (Y n) (Y 0) (P[|Aᶜ]) (P[|Aᶜ]))
    (hdist : (P[|A]).map (Y 0) ≠ (P[|Aᶜ]).map (Y 0)) :
    IsAsymptoticallyIdentifiable P (prefixFiltration Y hY) A := by
  let _ := Fintype.ofFinite S
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hA0
  have : IsProbabilityMeasure (P[|Aᶜ]) := cond_isProbabilityMeasure hAc0
  have hex : ∃ y₀ : S, (P[|A]).real (Y 0 ⁻¹' {y₀}) ≠ (P[|Aᶜ]).real (Y 0 ⁻¹' {y₀}) := by
    by_contra! hall
    apply hdist
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hy := hall y
    rw [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hy
    rw [Measure.map_apply (hY 0) (measurableSet_singleton y),
      Measure.map_apply (hY 0) (measurableSet_singleton y)]
    exact hy
  obtain ⟨y₀, hy₀⟩ := hex
  let φ : S → ℝ := ({y₀} : Set S).indicator (fun _ ↦ 1)
  have hφ_meas : Measurable φ := measurable_const.indicator (measurableSet_singleton y₀)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ φ (Y k ω)
  let X : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Z k ω
  have hX_meas : ∀ n, Measurable[⨆ m, prefixFiltration Y hY m] (X n) := fun n ↦ by
    refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_)
    exact hφ_meas.comp ((measurable_prefixFiltration_succ Y hY k).mono
      (le_iSup (prefixFiltration Y hY) (k + 1)) le_rfl)
  have hint₀ : Integrable (Z 0) (P[|A]) :=
    Integrable.of_bound (hφ_meas.comp (hY 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        by_cases h : Y 0 ω = y₀ <;> simp [Z, φ, h])
  have hint₁ : Integrable (Z 0) (P[|Aᶜ]) :=
    Integrable.of_bound (hφ_meas.comp (hY 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        by_cases h : Y 0 ω = y₀ <;> simp [Z, φ, h])
  have hslln₀ := ProbabilityTheory.strong_law_ae Z hint₀
    (fun i j hij ↦ (hind₀ hij).comp hφ_meas hφ_meas) (fun k ↦ (hident₀ k).comp hφ_meas)
  have hslln₁ := ProbabilityTheory.strong_law_ae Z hint₁
    (fun i j hij ↦ (hind₁ hij).comp hφ_meas hφ_meas) (fun k ↦ (hident₁ k).comp hφ_meas)
  have hev₀ : (P[|A])[Z 0] = (P[|A]).real (Y 0 ⁻¹' {y₀}) := by
    have hcomp : Z 0 = (Y 0 ⁻¹' {y₀}).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : Y 0 ω = y₀ <;> simp [Z, φ, h]
    rw [hcomp, integral_indicator_one ((hY 0) (measurableSet_singleton y₀))]
  have hev₁ : (P[|Aᶜ])[Z 0] = (P[|Aᶜ]).real (Y 0 ⁻¹' {y₀}) := by
    have hcomp : Z 0 = (Y 0 ⁻¹' {y₀}).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : Y 0 ω = y₀ <;> simp [Z, φ, h]
    rw [hcomp, integral_indicator_one ((hY 0) (measurableSet_singleton y₀))]
  rw [hev₀] at hslln₀
  rw [hev₁] at hslln₁
  refine IsAsymptoticallyIdentifiable.of_tendsto_ae_cond hA X hX_meas hy₀ ?_ ?_
  · simpa [X, smul_eq_mul] using hslln₀
  · simpa [X, smul_eq_mul] using hslln₁

end AsymptoticIdentifiability

/-! ### Discrete Bayesian posterior update recursion -/

section DiscreteBayesUpdate

variable {S : Type*}

/-- Closed-form binary Bayesian posterior probability after observing `(ySeq 0, ..., ySeq (n - 1))`
under prior `(p₀, p₁)` and state-conditional likelihoods `(f₀, f₁)`. -/
@[expose]
public noncomputable def discretePosteriorProb (p₀ p₁ : ℝ) (f₀ f₁ : S → ℝ) (ySeq : ℕ → S)
    (n : ℕ) : ℝ :=
  (p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t)) /
    (p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t) + p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t))

/-- Definitional unfolding of `ProbabilityTheory.discretePosteriorProb`. -/
public theorem discretePosteriorProb_def (p₀ p₁ : ℝ) (f₀ f₁ : S → ℝ) (ySeq : ℕ → S) (n : ℕ) :
    discretePosteriorProb p₀ p₁ f₀ f₁ ySeq n =
      (p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t)) /
        (p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t) + p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t)) :=
  rfl

/-- At horizon `n = 0`, `discretePosteriorProb` equals the prior `p₁` when `p₀ + p₁ = 1`. -/
@[simp, grind =]
public theorem discretePosteriorProb_zero {p₀ p₁ : ℝ} (hsum : p₀ + p₁ = 1) (f₀ f₁ : S → ℝ)
    (ySeq : ℕ → S) :
    discretePosteriorProb p₀ p₁ f₀ f₁ ySeq 0 = p₁ := by
  simp [discretePosteriorProb_def, hsum]

/-- `discretePosteriorProb` is nonnegative whenever priors and likelihoods are nonnegative. -/
public theorem discretePosteriorProb_nonneg {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    {f₀ f₁ : S → ℝ} (hf₀ : ∀ y, 0 ≤ f₀ y) (hf₁ : ∀ y, 0 ≤ f₁ y) (ySeq : ℕ → S) (n : ℕ) :
    0 ≤ discretePosteriorProb p₀ p₁ f₀ f₁ ySeq n := by
  rw [discretePosteriorProb_def]
  have hprod₀ : 0 ≤ ∏ t ∈ Finset.range n, f₀ (ySeq t) :=
    Finset.prod_nonneg fun t _ ↦ hf₀ (ySeq t)
  have hprod₁ : 0 ≤ ∏ t ∈ Finset.range n, f₁ (ySeq t) :=
    Finset.prod_nonneg fun t _ ↦ hf₁ (ySeq t)
  positivity

/-- `discretePosteriorProb` is at most `1` whenever priors and likelihoods are nonnegative. -/
public theorem discretePosteriorProb_le_one {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    {f₀ f₁ : S → ℝ} (hf₀ : ∀ y, 0 ≤ f₀ y) (hf₁ : ∀ y, 0 ≤ f₁ y) (ySeq : ℕ → S) (n : ℕ) :
    discretePosteriorProb p₀ p₁ f₀ f₁ ySeq n ≤ 1 := by
  rw [discretePosteriorProb_def]
  have hprod₀ : 0 ≤ ∏ t ∈ Finset.range n, f₀ (ySeq t) :=
    Finset.prod_nonneg fun t _ ↦ hf₀ (ySeq t)
  have hprod₁ : 0 ≤ ∏ t ∈ Finset.range n, f₁ (ySeq t) :=
    Finset.prod_nonneg fun t _ ↦ hf₁ (ySeq t)
  have hnum_nn : 0 ≤ p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t) := mul_nonneg hp₁ hprod₁
  have hother_nn : 0 ≤ p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t) := mul_nonneg hp₀ hprod₀
  have hden_nn : 0 ≤ p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t) +
      p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t) := add_nonneg hother_nn hnum_nn
  exact div_le_one_of_le₀ (le_add_of_nonneg_left hother_nn) hden_nn

/-- Complement of `discretePosteriorProb` when the marginal likelihood denominator is nonzero. -/
public theorem one_sub_discretePosteriorProb {p₀ p₁ : ℝ} {f₀ f₁ : S → ℝ} {ySeq : ℕ → S} {n : ℕ}
    (hden : p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t) +
      p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t) ≠ 0) :
    1 - discretePosteriorProb p₀ p₁ f₀ f₁ ySeq n =
      (p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t)) /
        (p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t) + p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t)) := by
  rw [discretePosteriorProb_def, one_sub_div hden]
  ring

/-- One-step Bayesian update recursion for `discretePosteriorProb`. -/
public theorem discretePosteriorProb_succ {p₀ p₁ : ℝ} {f₀ f₁ : S → ℝ} {ySeq : ℕ → S} {n : ℕ}
    (hden : p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t) +
      p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t) ≠ 0) :
    discretePosteriorProb p₀ p₁ f₀ f₁ ySeq (n + 1) =
      (discretePosteriorProb p₀ p₁ f₀ f₁ ySeq n * f₁ (ySeq n)) /
        ((1 - discretePosteriorProb p₀ p₁ f₀ f₁ ySeq n) * f₀ (ySeq n) +
          discretePosteriorProb p₀ p₁ f₀ f₁ ySeq n * f₁ (ySeq n)) := by
  rw [discretePosteriorProb_def, one_sub_discretePosteriorProb hden, discretePosteriorProb_def]
  set L₀ := p₀ * ∏ t ∈ Finset.range n, f₀ (ySeq t)
  set L₁ := p₁ * ∏ t ∈ Finset.range n, f₁ (ySeq t)
  have hprod₀ : p₀ * ∏ t ∈ Finset.range (n + 1), f₀ (ySeq t) = L₀ * f₀ (ySeq n) := by
    rw [Finset.prod_range_succ]; ring
  have hprod₁ : p₁ * ∏ t ∈ Finset.range (n + 1), f₁ (ySeq t) = L₁ * f₁ (ySeq n) := by
    rw [Finset.prod_range_succ]; ring
  rw [hprod₀, hprod₁]
  field_simp [hden]

/-- Coincidence between measure-theoretic `posteriorProb` and `discretePosteriorProb` for a binary
mixture `P = ENNReal.ofReal p₀ • Q₀ + ENNReal.ofReal p₁ • Q₁` of conditionally i.i.d. laws. -/
public theorem posteriorProb_ae_eq_discretePosteriorProb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Q₀ Q₁ : Measure Ω} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hsum : p₀ + p₁ = 1)
    {A : Set Ω} (hA : MeasurableSet A) (hQ₀ : Q₀ A = 0) (hQ₁ : Q₁ Aᶜ = 0)
    {Y : ℕ → Ω → S} (hY : ∀ n, Measurable (Y n))
    {f₀ f₁ : PMF S}
    (hind₀ : iIndepFun Y Q₀) (hlaw₀ : ∀ n, Q₀.map (Y n) = f₀.toMeasure)
    (hind₁ : iIndepFun Y Q₁) (hlaw₁ : ∀ n, Q₁.map (Y n) = f₁.toMeasure)
    (n : ℕ) :
    let P : Measure Ω := ENNReal.ofReal p₀ • Q₀ + ENNReal.ofReal p₁ • Q₁
    posteriorProb P (prefixFiltration Y hY) A n =ᵐ[P]
      fun ω ↦ discretePosteriorProb p₀ p₁ (fun y ↦ (f₀ y).toReal) (fun y ↦ (f₁ y).toReal)
        (fun k ↦ Y k ω) n := by
  intro P
  let _ := Fintype.ofFinite S
  have : DiscreteMeasurableSpace S := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, ← ENNReal.ofReal_add hp₀ hp₁, hsum]
  let post : Ω → ℝ := fun ω ↦
    discretePosteriorProb p₀ p₁ (fun y ↦ (f₀ y).toReal) (fun y ↦ (f₁ y).toReal)
      (fun k ↦ Y k ω) n
  have hpost_meas : Measurable[prefixFiltration Y hY n] post := by
    have hcoord : ∀ k ∈ Finset.range n, Measurable[prefixFiltration Y hY n] (Y k) :=
      fun k hk ↦ measurable_prefixFiltration_of_lt Y hY (Finset.mem_range.mp hk)
    have hprod₀ : Measurable[prefixFiltration Y hY n]
        (fun ω ↦ p₀ * ∏ k ∈ Finset.range n, (f₀ (Y k ω)).toReal) :=
      measurable_const.mul (Finset.measurable_prod (Finset.range n) fun k hk ↦
        (Measurable.of_discrete (f := fun y : S ↦ (f₀ y).toReal)).comp (hcoord k hk))
    have hprod₁ : Measurable[prefixFiltration Y hY n]
        (fun ω ↦ p₁ * ∏ k ∈ Finset.range n, (f₁ (Y k ω)).toReal) :=
      measurable_const.mul (Finset.measurable_prod (Finset.range n) fun k hk ↦
        (Measurable.of_discrete (f := fun y : S ↦ (f₁ y).toReal)).comp (hcoord k hk))
    exact hprod₁.div (hprod₀.add hprod₁)
  have hpost_int : Integrable post P := by
    refine Integrable.of_bound
      (hpost_meas.mono ((prefixFiltration Y hY).le n) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [post]
    rw [Real.norm_eq_abs, abs_of_nonneg (discretePosteriorProb_nonneg hp₀ hp₁
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) _ n)]
    exact discretePosteriorProb_le_one hp₀ hp₁
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) _ n
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration Y hY).le n)
    ((integrable_const (1 : ℝ)).indicator hA) (fun _ _ _ ↦ hpost_int.integrableOn)
    (fun F hF _ ↦ ?_) hpost_meas.aestronglyMeasurable).symm
  let π : Ω → (Fin n → S) := fun ω i ↦ Y i.val ω
  have hπ_meas : Measurable π := measurable_pi_iff.mpr fun i ↦ hY i.val
  have hle_comap : prefixFiltration Y hY n ≤ MeasurableSpace.comap π inferInstance := by
    rw [prefixFiltration_def]
    refine iSup₂_le fun k hk ↦ Measurable.comap_le ?_
    change Measurable[MeasurableSpace.comap π inferInstance] ((fun u : Fin n → S ↦ u ⟨k, hk⟩) ∘ π)
    exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp (comap_measurable π)
  obtain ⟨E, hE_meas, rfl⟩ := hle_comap F hF
  have hmap₀ : Q₀.map π = Measure.pi (fun _ : Fin n ↦ f₀.toMeasure) := by
    have hind' : iIndepFun (fun (i : Fin n) ω ↦ Y i.val ω) Q₀ := hind₀.precomp Fin.val_injective
    dsimp only [π]
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun (i : Fin n) ↦ (hY i.val).aemeasurable)).mp hind']
    exact congrArg Measure.pi (funext fun i ↦ hlaw₀ i.val)
  have hmap₁ : Q₁.map π = Measure.pi (fun _ : Fin n ↦ f₁.toMeasure) := by
    have hind' : iIndepFun (fun (i : Fin n) ω ↦ Y i.val ω) Q₁ := hind₁.precomp Fin.val_injective
    dsimp only [π]
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun (i : Fin n) ↦ (hY i.val).aemeasurable)).mp hind']
    exact congrArg Measure.pi (funext fun i ↦ hlaw₁ i.val)
  let w₀ : (Fin n → S) → ℝ := fun u ↦ p₀ * ∏ i : Fin n, (f₀ (u i)).toReal
  let w₁ : (Fin n → S) → ℝ := fun u ↦ p₁ * ∏ i : Fin n, (f₁ (u i)).toReal
  let g : (Fin n → S) → ℝ := fun u ↦ w₁ u / (w₀ u + w₁ u)
  have hpost_eq : post = fun ω ↦ g (π ω) := by
    ext ω
    simp only [post, discretePosteriorProb_def, g, w₀, w₁, π]
    rw [Fin.prod_univ_eq_prod_range (fun t ↦ (f₀ (Y t ω)).toReal) n,
      Fin.prod_univ_eq_prod_range (fun t ↦ (f₁ (Y t ω)).toReal) n]
  have hsingle₀ : ∀ u : Fin n → S, (Q₀.map π).real {u} = ∏ i : Fin n, (f₀ (u i)).toReal := by
    intro u
    rw [hmap₀, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [f₀.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hsingle₁ : ∀ u : Fin n → S, (Q₁.map π).real {u} = ∏ i : Fin n, (f₁ (u i)).toReal := by
    intro u
    rw [hmap₁, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [f₁.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hset_int_fin (ν : Measure (Fin n → S)) [IsFiniteMeasure ν] (h : (Fin n → S) → ℝ) :
      ∫ u in E, h u ∂ν = ∑ u : Fin n → S, E.indicator (fun u ↦ ν.real {u} * h u) u := by
    rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ E <;> simp [hu]
  have hF_meas : MeasurableSet (π ⁻¹' E) := hπ_meas hE_meas
  have h_lhs : ∫ ω in π ⁻¹' E, post ω ∂P =
      ∑ u : Fin n → S, E.indicator (fun u ↦ (w₀ u + w₁ u) * g u) u := by
    rw [hpost_eq, ← setIntegral_map hE_meas Measurable.of_discrete.aestronglyMeasurable
      hπ_meas.aemeasurable]
    have hmapP : P.map π = ENNReal.ofReal p₀ • Q₀.map π + ENNReal.ofReal p₁ • Q₁.map π := by
      ext s hs; simp [P, Measure.map_apply hπ_meas hs]
    rw [← integral_indicator hE_meas, hmapP,
      integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
        (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_indicator hE_meas,
      integral_indicator hE_meas, hset_int_fin (Q₀.map π) g, hset_int_fin (Q₁.map π) g]
    simp_rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ E
    · simp only [Set.indicator_of_mem hu, ENNReal.toReal_ofReal hp₀,
        ENNReal.toReal_ofReal hp₁, hsingle₀ u, hsingle₁ u, w₀, w₁]
      ring
    · simp [hu]
  have h_rhs : ∫ ω in π ⁻¹' E, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∑ u : Fin n → S, E.indicator w₁ u := by
    rw [← integral_indicator hF_meas, Set.indicator_indicator,
      show (π ⁻¹' E ∩ A).indicator (fun _ ↦ (1 : ℝ)) = (π ⁻¹' E ∩ A).indicator 1 from rfl,
      integral_indicator_one (hF_meas.inter hA)]
    have hP_inter : P (π ⁻¹' E ∩ A) = ENNReal.ofReal p₁ * Q₁ (π ⁻¹' E) := by
      have h0 : Q₀ (π ⁻¹' E ∩ A) = 0 := measure_mono_null Set.inter_subset_right hQ₀
      have h1 : Q₁ (π ⁻¹' E ∩ A) = Q₁ (π ⁻¹' E) := by
        have hunion : π ⁻¹' E ⊆ (π ⁻¹' E ∩ A) ∪ (π ⁻¹' E \ A) := by
          intro ω hω; by_cases h : ω ∈ A <;> simp [hω]
        have hle_u : Q₁ (π ⁻¹' E) ≤ Q₁ (π ⁻¹' E ∩ A) + Q₁ (π ⁻¹' E \ A) :=
          (measure_mono hunion).trans (measure_union_le _ _)
        have hdiff0 : Q₁ (π ⁻¹' E \ A) = 0 := measure_mono_null (fun _ h ↦ h.2) hQ₁
        exact le_antisymm (measure_mono Set.inter_subset_left) (by simpa [hdiff0] using hle_u)
      simp [P, h0, h1]
    rw [measureReal_def, hP_inter, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₁,
      ← Measure.map_apply hπ_meas hE_meas, ← measureReal_def]
    have hsum1 := hset_int_fin (Q₁.map π) (fun _ ↦ 1)
    rw [setIntegral_const, smul_eq_mul, mul_one] at hsum1
    rw [hsum1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ E
    · simp [hu, hsingle₁ u, w₁]
    · simp [hu]
  rw [h_lhs, h_rhs]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ E
  · simp only [Set.indicator_of_mem hu, g]
    have hw₀ : 0 ≤ w₀ u := mul_nonneg hp₀ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    have hw₁ : 0 ≤ w₁ u := mul_nonneg hp₁ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    rcases eq_or_lt_of_le (add_nonneg hw₀ hw₁) with hzero | hpos
    · have hw₁0 : w₁ u = 0 := by linarith
      simp [hw₁0]
    · exact mul_div_cancel₀ (w₁ u) hpos.ne'
  · simp [hu]

end DiscreteBayesUpdate

/-! ### Sequential Bayesian threshold stopping times -/

section StoppingTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- First iteration `n ≥ 1` at which `min (π n ω) (1 - π n ω) ≤ β` (or `⊤` if never). -/
@[expose]
public noncomputable def bayesThresholdTime (π : ℕ → Ω → ℝ) (β : ℝ) (ω : Ω) : WithTop ℕ :=
  Function.hittingAfter (fun n ↦ min (π n ω) (1 - π n ω)) (Set.Iic β) 1

/-- Definitional unfolding of `ProbabilityTheory.bayesThresholdTime`. -/
public theorem bayesThresholdTime_def (π : ℕ → Ω → ℝ) (β : ℝ) (ω : Ω) :
    bayesThresholdTime π β ω =
      Function.hittingAfter (fun n ↦ min (π n ω) (1 - π n ω)) (Set.Iic β) 1 :=
  rfl

/-- `bayesThresholdTime π β` is an `ℱ`-stopping time whenever `π` is `ℱ`-strongly adapted. -/
public theorem isStoppingTime_bayesThresholdTime {ℱ : Filtration ℕ mΩ} {π : ℕ → Ω → ℝ}
    (hπ : StronglyAdapted ℱ π) (β : ℝ) :
    IsStoppingTime ℱ (bayesThresholdTime π β) := by
  have hadapt : Adapted ℱ (fun n ω ↦ min (π n ω) (1 - π n ω)) := fun n ↦
    (hπ n).measurable.min (measurable_const.sub (hπ n).measurable)
  exact hadapt.isStoppingTime_hittingAfter measurableSet_Iic

/-- `bayesThresholdTime π β ω` is always at least `1`. -/
public theorem one_le_bayesThresholdTime (π : ℕ → Ω → ℝ) (β : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ bayesThresholdTime π β ω := by
  rw [bayesThresholdTime_def]
  exact Function.start_le_hittingAfter _ _ _

/-- Strictly before `bayesThresholdTime π β ω` (for `1 ≤ k`), both `π k ω` and `1 - π k ω`
exceed `β`. -/
public theorem lt_of_lt_bayesThresholdTime {π : ℕ → Ω → ℝ} {β : ℝ} {k : ℕ} {ω : Ω} (hk1 : 1 ≤ k)
    (hk : (k : WithTop ℕ) < bayesThresholdTime π β ω) :
    β < π k ω ∧ β < 1 - π k ω := by
  rw [bayesThresholdTime_def] at hk
  have hnot := Function.notMem_of_lt_hittingAfter hk1 hk
  simp only [Set.mem_Iic, not_le, lt_min_iff] at hnot
  exact hnot

/-- Under asymptotic identifiability, for any `β > 0`, `bayesThresholdTime (posteriorProb P ℱ A) β`
is `P`-almost surely finite (`< ⊤`). -/
public theorem ae_ne_top_bayesThresholdTime {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {A : Set Ω} (hA_meas : MeasurableSet A)
    (hA_id : IsAsymptoticallyIdentifiable P ℱ A) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, bayesThresholdTime (posteriorProb P ℱ A) β ω ≠ ⊤ := by
  filter_upwards [hA_id.eventually_posteriorProb_lt_or hA_meas hβ] with ω ⟨N, hN⟩
  rw [bayesThresholdTime_def, ne_eq, Function.hittingAfter_eq_top_iff]
  push Not
  refine ⟨max N 1 + 1, by omega, ?_⟩
  rcases hN (max N 1 + 1) (by omega) with hlt | hlt
  · exact (min_le_left _ _).trans hlt.le
  · exact (min_le_right _ _).trans hlt.le

/-- When `bayesThresholdTime π β ω ≠ ⊤`, the stopped value satisfies
`min (π τ ω) (1 - π τ ω) ≤ β`. -/
public theorem stoppedValue_bayesThresholdTime_le {π : ℕ → Ω → ℝ} {β : ℝ} {ω : Ω}
    (hfin : bayesThresholdTime π β ω ≠ ⊤) :
    min (stoppedValue π (bayesThresholdTime π β) ω)
      (1 - stoppedValue π (bayesThresholdTime π β) ω) ≤ β := by
  simp_rw [bayesThresholdTime_def] at hfin ⊢
  exact Function.hittingAfter_mem_of_ne_top hfin

end StoppingTime

end ProbabilityTheory
