module

public import PaperLib.Probability.RandomMeasure.CompletelyRandom
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import TauCeti.Probability.Distributions.Gamma.Poisson

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Directed Cox Processes, Mixed-Poisson Overdispersion, and Poisson–Gamma Marginals

This module formalizes directed Cox processes (doubly stochastic Poisson random measures) on
arbitrary measurable spaces: Markov-kernel realization, transform and Campbell calculus,
mixed-Poisson marginals, overdispersion rigidity, spatial covariance, and Poisson–Gamma laws.

## Main declarations

- `MeasureTheory.Measure.measurable_finitePoissonLawOf`, `ProbabilityTheory.Kernel.finitePoisson`,
  `ProbabilityTheory.Kernel.instIsMarkovKernelFinitePoisson`: Giry measurability of normalized
  finite-intensity Poisson sampling and the Markov kernel `Kernel.finitePoisson X`.
- `ProbabilityTheory.IsCoxProcess`, `ProbabilityTheory.isCoxProcess_compProd_finitePoisson`,
  `ProbabilityTheory.isCoxProcess_const_iff`, `ProbabilityTheory.IsCoxProcess.laplaceFunctional_eq`,
  `ProbabilityTheory.IsCoxProcess.map_eq_of_map_eq`: directed Cox predicate, canonical kernel
  realization, deterministic Poisson bridge, Laplace functional, and law uniqueness.
- `ProbabilityTheory.IsCoxProcess.bind_eq`, `ProbabilityTheory.IsCoxProcess.integral_integral_eq`,
  `ProbabilityTheory.IndepFun.isCoxProcess_add`: Campbell formulas and permanence properties.
- `ProbabilityTheory.IsCoxProcess.voidProb_eq`, `ProbabilityTheory.IsCoxProcess.hasLaw_natFloor`,
  `ProbabilityTheory.IsCoxProcess.variance_toReal_apply_eq_integral_iff`,
  `ProbabilityTheory.IsCoxProcess.covariance_toReal_apply`: void clustering, mixed-Poisson count
  marginals, overdispersion rigidity, and spatial covariance decomposition.
- `ProbabilityTheory.IsCoxProcess.laplaceFunctional_eq_of_gammaMeasure`,
  `ProbabilityTheory.IsCoxProcess.hasLaw_natFloor_of_gammaMeasure`,
  `ProbabilityTheory.exists_isCoxProcess_not_poisson_not_indepFun_real`,
  `ProbabilityTheory.exists_isCoxProcess_not_poisson_not_completelyRandom_real`,
  `ProbabilityTheory.exists_not_isCoxProcess_real`: Poisson–Gamma negative-binomial specializations
  and domain-authentic positive and negative witnesses on `ℝ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory.Measure

section FinitePoissonLawOf

variable {X : Type*} [MeasurableSpace X]

/-- On an infinite-mass intensity measure `μ` (`μ univ = ∞`), the totalized law
`μ.finitePoissonLawOf` evaluates to the point mass `Measure.dirac 0`. -/
@[simp, grind =]
theorem finitePoissonLawOf_of_univ_eq_top {μ : Measure X} (hμ : μ univ = ∞) :
    μ.finitePoissonLawOf = Measure.dirac 0 := by
  rw [Measure.finitePoissonLawOf_def, hμ, ENNReal.toNNReal_top,
    TauCeti.Probability.finitePoissonLaw_zero]

/-- For every measure `μ`, `μ.finitePoissonLawOf` is a probability measure on `Measure X`. -/
instance instIsProbabilityMeasureFinitePoissonLawOf (μ : Measure X) :
    IsProbabilityMeasure μ.finitePoissonLawOf := by
  by_cases hfin : μ univ < ∞
  · let : IsFiniteMeasure μ := ⟨hfin⟩; infer_instance
  · rw [finitePoissonLawOf_of_univ_eq_top (top_unique (not_lt.mp hfin))]; infer_instance

/-- Normalized finite-intensity Poisson sampling `μ ↦ μ.finitePoissonLawOf` is Giry-measurable. -/
@[fun_prop]
theorem measurable_finitePoissonLawOf : Measurable (Measure.finitePoissonLawOf (X := X)) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have heq : (Measure.finitePoissonLawOf (X := X)) = fun _ ↦ Measure.dirac 0 := by
      funext μ; rw [Subsingleton.elim μ (0 : Measure X), Measure.finitePoissonLawOf_zero]
    exact heq ▸ measurable_const
  · let D : Set (Measure X) := {μ | μ univ = 0 ∨ μ univ = ∞}
    have hD : MeasurableSet D :=
      (measurableSet_eq_fun (Measure.measurable_coe .univ) measurable_const).union
        (measurableSet_eq_fun (Measure.measurable_coe .univ) measurable_const)
    let rate : Measure X → ℝ≥0 := fun μ ↦ if μ ∈ D then 0 else (μ univ).toNNReal
    have hrate : Measurable rate := Measurable.ite hD measurable_const
      (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe .univ))
    have hnorm : ∀ μ ∉ D, IsProbabilityMeasure ((μ univ)⁻¹ • μ) := fun μ hμ ↦
      ⟨by simp [ENNReal.inv_mul_cancel (fun h ↦ hμ (.inl h)) (fun h ↦ hμ (.inr h))]⟩
    let loc : Measure X → ProbabilityMeasure X := fun μ ↦
      if hμ : μ ∈ D then ⟨Measure.dirac x₀, inferInstance⟩ else ⟨(μ univ)⁻¹ • μ, hnorm μ hμ⟩
    have hsmul : Measurable fun μ : Measure X ↦ (μ univ)⁻¹ • μ :=
      Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp_rw [smul_apply, smul_eq_mul]
        exact ((Measure.measurable_coe .univ).inv).mul (Measure.measurable_coe hs)
    have hloc : Measurable fun μ : Measure X ↦ (loc μ : Measure X) :=
      (show (fun μ ↦ (loc μ : Measure X)) = fun μ ↦ if μ ∈ D then Measure.dirac x₀ else
        (μ univ)⁻¹ • μ by funext μ; by_cases hμ : μ ∈ D <;> simp [loc, hμ]) ▸
        Measurable.ite hD measurable_const hsmul
    have heq_law : (Measure.finitePoissonLawOf (X := X)) =
        fun μ ↦ TauCeti.Probability.finitePoissonLaw (rate μ) (loc μ : Measure X) := by
      funext μ; by_cases hμ : μ ∈ D
      · rcases hμ with h0 | htop
        · simp [rate, D, h0, Measure.finitePoissonLawOf_def]
        · simp [rate, D, htop]
      · simp [rate, loc, hμ, Measure.finitePoissonLawOf_def]
    exact heq_law ▸
      TauCeti.Probability.measurable_finitePoissonLaw.comp (hrate.prodMk hloc.subtype_mk)

end FinitePoissonLawOf

end MeasureTheory.Measure

namespace ProbabilityTheory

namespace Kernel

section FinitePoisson

/-- The normalized finite-intensity Poisson Markov kernel `μ ↦ μ.finitePoissonLawOf`. -/
def finitePoisson (X : Type*) [MeasurableSpace X] : Kernel (Measure X) (Measure X) :=
  ⟨Measure.finitePoissonLawOf, Measure.measurable_finitePoissonLawOf⟩

/-- Defining coercion equation for `ProbabilityTheory.Kernel.finitePoisson`. -/
theorem finitePoisson_def (X : Type*) [MeasurableSpace X] :
    (finitePoisson X : Measure X → Measure (Measure X)) = Measure.finitePoissonLawOf := (rfl)

/-- Evaluation of `ProbabilityTheory.Kernel.finitePoisson` at `μ`. -/
@[simp, grind =]
theorem finitePoisson_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    finitePoisson X μ = μ.finitePoissonLawOf := (rfl)

/-- `ProbabilityTheory.Kernel.finitePoisson` is a Markov kernel on `Measure X`. -/
instance instIsMarkovKernelFinitePoisson (X : Type*) [MeasurableSpace X] :
    IsMarkovKernel (finitePoisson X) := ⟨Measure.instIsProbabilityMeasureFinitePoissonLawOf⟩

end FinitePoisson

end Kernel

section Defs

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N Λ : Ω → Measure X}

/-- A pair `(N, Λ)` is a **directed Cox process** under `P` if `P` is a probability measure, `N, Λ`
are measurable, and `Λ`-weighted Laplace expectations match conditional Poisson transforms. -/
def IsCoxProcess (P : Measure Ω) (N Λ : Ω → Measure X) : Prop :=
  IsProbabilityMeasure P ∧ Measurable N ∧ Measurable Λ ∧
    ∀ (h : Measure X → ℝ≥0∞), Measurable h → ∀ (f : X → ℝ≥0∞), Measurable f →
      ∫⁻ ω, h (Λ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω, h (Λ ω) * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ ω) : ℝ≥0∞) ∂P

/-- Defining equation for `ProbabilityTheory.IsCoxProcess`. -/
theorem isCoxProcess_def (P : Measure Ω) (N Λ : Ω → Measure X) :
    IsCoxProcess P N Λ = (IsProbabilityMeasure P ∧ Measurable N ∧ Measurable Λ ∧
      ∀ (h : Measure X → ℝ≥0∞), Measurable h → ∀ (f : X → ℝ≥0∞), Measurable f →
        ∫⁻ ω, h (Λ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P = ∫⁻ ω, h (Λ ω) *
            (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ ω) : ℝ≥0∞) ∂P) := (rfl)

/-- Logical characterization of `ProbabilityTheory.IsCoxProcess`. -/
@[simp, grind =]
theorem isCoxProcess_iff :
    IsCoxProcess P N Λ ↔ IsProbabilityMeasure P ∧ Measurable N ∧ Measurable Λ ∧
      ∀ (h : Measure X → ℝ≥0∞), Measurable h → ∀ (f : X → ℝ≥0∞), Measurable f →
        ∫⁻ ω, h (Λ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P = ∫⁻ ω, h (Λ ω) *
            (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ ω) : ℝ≥0∞) ∂P := Iff.rfl

/-- The sample-space measure of a directed Cox process is a probability measure. -/
theorem IsCoxProcess.isProbabilityMeasure (h : IsCoxProcess P N Λ) : IsProbabilityMeasure P := h.1

/-- The point-process component `N` of a directed Cox process `(N, Λ)` is measurable. -/
@[fun_prop] theorem IsCoxProcess.measurable_left (h : IsCoxProcess P N Λ) : Measurable N := h.2.1

/-- The directing intensity `Λ` of a directed Cox process `(N, Λ)` is measurable. -/
@[fun_prop] theorem IsCoxProcess.measurable_right (h : IsCoxProcess P N Λ) : Measurable Λ := h.2.2.1

/-- Joint `Λ`-weighted Laplace functional identity of a directed Cox process. -/
theorem IsCoxProcess.lintegral_mul_expNeg (hCox : IsCoxProcess P N Λ)
    {h : Measure X → ℝ≥0∞} (hh : Measurable h) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, h (Λ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, h (Λ ω) * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ ω) : ℝ≥0∞) ∂P :=
  hCox.2.2.2 h hh f hf

end Defs

section RealizationAndBridge

variable {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  {P : Measure Ω} {P' : Measure Ω'} {N Λ : Ω → Measure X} {N' Λ' : Ω' → Measure X}

/-- **Canonical Markov-kernel realization:** when `Λ ω Set.univ < ∞` almost surely under `P`,
`(Prod.snd, Λ ∘ Prod.fst)` is Cox under `P.compProd ((Kernel.finitePoisson X).comap Λ hΛ)`. -/
theorem isCoxProcess_compProd_finitePoisson [IsProbabilityMeasure P] (hΛ : Measurable Λ)
    (hfin : ∀ᵐ ω ∂P, Λ ω univ < ∞) :
    IsCoxProcess (P.compProd ((Kernel.finitePoisson X).comap Λ hΛ)) Prod.snd (Λ ∘ Prod.fst) := by
  refine isCoxProcess_iff.mpr ⟨inferInstance, measurable_snd, hΛ.comp measurable_fst, ?_⟩
  intro h hh f hf
  have hmL : Measurable fun p : Ω × Measure X ↦
      h (Λ p.1) * (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) := by fun_prop
  have hmR : Measurable fun p : Ω × Measure X ↦
      h (Λ p.1) * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ p.1) : ℝ≥0∞) := by
    fun_prop
  dsimp only [Function.comp_apply]
  rw [Measure.lintegral_compProd hmL, Measure.lintegral_compProd hmR]
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  let : IsFiniteMeasure (Λ ω) := ⟨hω⟩
  have hlap := Measure.laplaceFunctional_finitePoissonLawOf (Λ ω) hf
  rw [Measure.laplaceFunctional_def] at hlap; simp only [id_eq] at hlap; dsimp only
  rw [lintegral_const_mul _ (Measure.measurable_expNeg_lintegral (N := fun ξ ↦ ξ) measurable_id hf),
    Kernel.comap_apply, Kernel.finitePoisson_apply, hlap, lintegral_const, measure_univ, mul_one]

/-- **Unconditional Laplace functional** of a directed Cox process `(N, Λ)` at measurable `f`. -/
theorem IsCoxProcess.laplaceFunctional_eq (hCox : IsCoxProcess P N Λ) {f : X → ℝ≥0∞}
    (hf : Measurable f) : P.laplaceFunctional N f =
      ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ ω) : ℝ≥0∞) ∂P := by
  simpa only [Measure.laplaceFunctional_def, one_mul] using
    hCox.lintegral_mul_expNeg (h := fun _ ↦ 1) measurable_const hf

/-- **Deterministic reduction.** `(N, fun _ ↦ μ)` is a directed Cox process under `P` if and only
if `N` is a Poisson random measure under `P` with intensity `μ`. -/
theorem isCoxProcess_const_iff {μ : Measure X} :
    IsCoxProcess P N (fun _ ↦ μ) ↔ TauCeti.Probability.IsPoissonRandomMeasure P N μ := by
  constructor
  · intro hCox; let := hCox.isProbabilityMeasure
    exact TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional hCox.measurable_left
      fun f hf ↦ by simpa using hCox.laplaceFunctional_eq hf
  · intro hPois; let := hPois.isProbabilityMeasure
    refine isCoxProcess_iff.mpr ⟨hPois.isProbabilityMeasure, hPois.measurable, measurable_const,
      fun h _ f hf ↦ ?_⟩
    rw [lintegral_const_mul _ (Measure.measurable_expNeg_lintegral hPois.measurable hf),
      ← Measure.laplaceFunctional_def, hPois.laplaceFunctional_eq_expNeg hf, lintegral_const,
      measure_univ, mul_one]

/-- **Uniqueness in law.** Two directed Cox processes with equally distributed directing
intensities have equally distributed point-process components. -/
theorem IsCoxProcess.map_eq_of_map_eq (h : IsCoxProcess P N Λ) (h' : IsCoxProcess P' N' Λ')
    (hmap : P.map Λ = P'.map Λ') : P.map N = P'.map N' := by
  let := h.isProbabilityMeasure
  refine Measure.map_eq_of_laplaceFunctional_eq h.measurable_left.aemeasurable
    h'.measurable_left.aemeasurable fun f hf ↦ ?_
  have hm := Measure.measurable_expNeg_lintegral (N := fun μ : Measure X ↦ μ) measurable_id
    (f := fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) (by fun_prop)
  rw [h.laplaceFunctional_eq hf, h'.laplaceFunctional_eq hf,
    ← lintegral_map hm h.measurable_right, ← lintegral_map hm h'.measurable_right, hmap]

end RealizationAndBridge

section Permanence

variable {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω} {P' : Measure Ω'} {N Λ : Ω → Measure X} {N' Λ' : Ω' → Measure X}

/-- **Invariance under joint equality in distribution** for measurable `(N', Λ')`. -/
theorem IsCoxProcess.of_identDistrib (hCox : IsCoxProcess P N Λ) (hN' : Measurable N')
    (hΛ' : Measurable Λ') (hid : IdentDistrib (fun ω ↦ (N ω, Λ ω)) (fun ω ↦ (N' ω, Λ' ω)) P P') :
    IsCoxProcess P' N' Λ' := by
  let := hCox.isProbabilityMeasure
  let := (hid.hasLaw (hasLaw_map
    (hCox.measurable_left.prodMk hCox.measurable_right).aemeasurable)).isProbabilityMeasure
  refine isCoxProcess_iff.mpr ⟨inferInstance, hN', hΛ', fun h hh f hf ↦ ?_⟩
  have hmL : Measurable fun p : Measure X × Measure X ↦
      h p.2 * (ENNReal.expNeg (∫⁻ x, f x ∂p.1) : ℝ≥0∞) := by fun_prop
  have hmR : Measurable fun p : Measure X × Measure X ↦
      h p.2 * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂p.2) : ℝ≥0∞) := by
    fun_prop
  simpa only [Function.comp_def] using (hid.comp hmL).lintegral_eq.symm.trans
    ((hCox.lintegral_mul_expNeg hh hf).trans (hid.comp hmR).lintegral_eq)

/-- **Invariance under almost-sure modification** of measurable random measures `(M, Γ)`. -/
theorem IsCoxProcess.congr (hCox : IsCoxProcess P N Λ) {M Γ : Ω → Measure X} (hM : Measurable M)
    (hΓ : Measurable Γ) (hNM : N =ᵐ[P] M) (hΛΓ : Λ =ᵐ[P] Γ) : IsCoxProcess P M Γ :=
  hCox.of_identDistrib hM hΓ (.of_ae_eq
    (hCox.measurable_left.prodMk hCox.measurable_right).aemeasurable
    (hNM.mp (hΛΓ.mono fun _ h2 h1 ↦ Prod.ext h1 h2)))

/-- **Pushforward permanence** along a measurable map `q : X → Y`. -/
theorem IsCoxProcess.map (hCox : IsCoxProcess P N Λ) {q : X → Y} (hq : Measurable q) :
    IsCoxProcess P (fun ω ↦ (N ω).map q) (fun ω ↦ (Λ ω).map q) := by
  refine isCoxProcess_iff.mpr ⟨hCox.isProbabilityMeasure,
    (Measure.measurable_map q hq).comp hCox.measurable_left,
    (Measure.measurable_map q hq).comp hCox.measurable_right, fun h hh f hf ↦ ?_⟩
  simp_rw [lintegral_map hf hq,
    lintegral_map (by fun_prop : Measurable fun y ↦ 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)) hq]
  exact hCox.lintegral_mul_expNeg (hh.comp (Measure.measurable_map q hq)) (hf.comp hq)

/-- **Restriction permanence** to a measurable set `S`. -/
theorem IsCoxProcess.restrict (hCox : IsCoxProcess P N Λ) {S : Set X} (hS : MeasurableSet S) :
    IsCoxProcess P (fun ω ↦ (N ω).restrict S) (fun ω ↦ (Λ ω).restrict S) := by
  have hm_res := Measure.measurable_restrict_const hS
  refine isCoxProcess_iff.mpr ⟨hCox.isProbabilityMeasure,
    hm_res.comp hCox.measurable_left, hm_res.comp hCox.measurable_right, fun h hh f hf ↦ ?_⟩
  have hind (x : X) : 1 - (ENNReal.expNeg (S.indicator f x) : ℝ≥0∞) =
      S.indicator (fun y ↦ 1 - (ENNReal.expNeg (f y) : ℝ≥0∞)) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  have h1 := hCox.lintegral_mul_expNeg (hh.comp hm_res) (hf.indicator hS)
  simp_rw [lintegral_indicator hS, hind, lintegral_indicator hS] at h1; exact h1

/-- **Independent superposition.** Coordinatewise addition preserves the directed Cox property
whenever `(N₁, Λ₁)` and `(N₂, Λ₂)` are independent under `P`. -/
theorem IndepFun.isCoxProcess_add {N₁ Λ₁ N₂ Λ₂ : Ω → Measure X}
    (hind : IndepFun (fun ω ↦ (N₁ ω, Λ₁ ω)) (fun ω ↦ (N₂ ω, Λ₂ ω)) P)
    (h₁ : IsCoxProcess P N₁ Λ₁) (h₂ : IsCoxProcess P N₂ Λ₂) :
    IsCoxProcess P (fun ω ↦ N₁ ω + N₂ ω) (fun ω ↦ Λ₁ ω + Λ₂ ω) := by
  let := h₁.isProbabilityMeasure
  refine isCoxProcess_iff.mpr ⟨h₁.isProbabilityMeasure,
    h₁.measurable_left.add h₂.measurable_left, h₁.measurable_right.add h₂.measurable_right,
    fun h hh f hf ↦ ?_⟩
  let Z₁ : Ω → Measure X × Measure X := fun ω ↦ (N₁ ω, Λ₁ ω)
  let Z₂ : Ω → Measure X × Measure X := fun ω ↦ (N₂ ω, Λ₂ ω)
  have hZ₁ : Measurable Z₁ := h₁.measurable_left.prodMk h₁.measurable_right
  have hZ₂ : Measurable Z₂ := h₂.measurable_left.prodMk h₂.measurable_right
  let gf : X → ℝ≥0∞ := fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞); have hgf : Measurable gf := by
    fun_prop
  let Φ (g₁ g₂ : X → ℝ≥0∞) (a b : Measure X × Measure X → Measure X)
      (p : (Measure X × Measure X) × (Measure X × Measure X)) : ℝ≥0∞ :=
    h (p.1.2 + p.2.2) * (ENNReal.expNeg (∫⁻ x, g₁ x ∂a p.1) : ℝ≥0∞) *
      (ENNReal.expNeg (∫⁻ x, g₂ x ∂b p.2) : ℝ≥0∞)
  have hΦL : Measurable (Φ f f Prod.fst Prod.fst) := by dsimp [Φ]; fun_prop
  have hΦM : Measurable (Φ gf f Prod.snd Prod.fst) := by dsimp [Φ]; fun_prop
  have hΦR : Measurable (Φ gf gf Prod.snd Prod.snd) := by dsimp [Φ]; fun_prop
  change _ = ∫⁻ ω, h (Λ₁ ω + Λ₂ ω) * (ENNReal.expNeg (∫⁻ x, gf x ∂(Λ₁ ω + Λ₂ ω)) : ℝ≥0∞) ∂P
  have hlhs : (fun ω ↦ h (Λ₁ ω + Λ₂ ω) * (ENNReal.expNeg (∫⁻ x, f x ∂(N₁ ω + N₂ ω)) : ℝ≥0∞)) =
      fun ω ↦ Φ f f Prod.fst Prod.fst (Z₁ ω, Z₂ ω) := by
    ext ω; simp [Φ, Z₁, Z₂, lintegral_add_measure, mul_assoc]
  have hrhs : (fun ω ↦ h (Λ₁ ω + Λ₂ ω) * (ENNReal.expNeg (∫⁻ x, gf x ∂(Λ₁ ω + Λ₂ ω)) : ℝ≥0∞)) =
      fun ω ↦ Φ gf gf Prod.snd Prod.snd (Z₁ ω, Z₂ ω) := by
    ext ω; simp [Φ, Z₁, Z₂, lintegral_add_measure, mul_assoc]
  rw [hlhs, hrhs, ← lintegral_map hΦL (hZ₁.prodMk hZ₂), ← lintegral_map hΦR (hZ₁.prodMk hZ₂),
    hind.map_prod_eq_prod_map_map hZ₁.aemeasurable hZ₂.aemeasurable,
    lintegral_prod_symm _ hΦL.aemeasurable, lintegral_prod _ hΦR.aemeasurable]
  have hstep1 (q : Measure X × Measure X) : ∫⁻ p, Φ f f Prod.fst Prod.fst (p, q) ∂P.map Z₁ =
        ∫⁻ p, Φ gf f Prod.snd Prod.fst (p, q) ∂P.map Z₁ := by
    rw [lintegral_map (f := fun p ↦ Φ f f Prod.fst Prod.fst (p, q)) (by fun_prop) hZ₁,
      lintegral_map (f := fun p ↦ Φ gf f Prod.snd Prod.fst (p, q)) (by fun_prop) hZ₁]
    have hc1 : (fun a ↦ Φ f f Prod.fst Prod.fst (Z₁ a, q)) = fun a ↦
        (h (Λ₁ a + q.2) * (ENNReal.expNeg (∫⁻ x, f x ∂q.1) : ℝ≥0∞)) *
          (ENNReal.expNeg (∫⁻ x, f x ∂N₁ a) : ℝ≥0∞) := by ext a; simp [Φ, Z₁, mul_right_comm]
    have hc2 : (fun a ↦ Φ gf f Prod.snd Prod.fst (Z₁ a, q)) = fun a ↦
        (h (Λ₁ a + q.2) * (ENNReal.expNeg (∫⁻ x, f x ∂q.1) : ℝ≥0∞)) *
          (ENNReal.expNeg (∫⁻ x, gf x ∂Λ₁ a) : ℝ≥0∞) := by ext a; simp [Φ, Z₁, mul_right_comm]
    rw [hc1, hc2]; exact h₁.lintegral_mul_expNeg
      ((hh.comp (measurable_id.add measurable_const)).mul measurable_const) hf
  simp_rw [hstep1]; rw [← lintegral_prod_symm _ hΦM.aemeasurable, lintegral_prod _ hΦM.aemeasurable]
  refine lintegral_congr fun p ↦ ?_
  rw [lintegral_map (f := fun q ↦ Φ gf f Prod.snd Prod.fst (p, q)) (by fun_prop) hZ₂,
    lintegral_map (f := fun q ↦ Φ gf gf Prod.snd Prod.snd (p, q)) (by fun_prop) hZ₂]
  dsimp only [Φ, Z₂, gf]; exact h₂.lintegral_mul_expNeg
    ((hh.comp (measurable_const.add measurable_id)).mul measurable_const) hf

end Permanence

section MarginalsAndCampbell

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N Λ : Ω → Measure X}

private lemma measure_ext_ennreal_of_forall_lintegral_expNeg_natCast_mul_eq
    {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c : ℕ, ∫⁻ x, (ENNReal.expNeg ((c : ℝ≥0∞) * x) : ℝ≥0∞) ∂μ =
      ∫⁻ x, (ENNReal.expNeg ((c : ℝ≥0∞) * x) : ℝ≥0∞) ∂ν) : μ = ν := by
  let emb : ℝ≥0∞ → (Fin 1 → ℝ≥0∞) := fun x _ ↦ x
  have hemb : Measurable emb := Measurable.of_eval fun _ ↦ measurable_id
  have hmap := TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq
    (μ := μ.map emb) (ν := ν.map emb) fun n ↦ by
      rw [lintegral_map (by fun_prop) hemb, lintegral_map (by fun_prop) hemb]
      have hpt (x : ℝ≥0∞) : (∏ i : Fin 1, EReal.exp (-(emb x i : EReal)) ^ n i) =
          (ENNReal.expNeg ((n 0 : ℝ≥0∞) * x) : ℝ≥0∞) := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, emb]
        rw [ENNReal.coe_expNeg, EReal.coe_ennreal_mul, ENNReal.toEReal_natCast, ← mul_neg,
          EReal.exp_nmul]
      simp_rw [hpt]; exact h (n 0)
  have hproj (η : Measure ℝ≥0∞) : (η.map emb).map (fun f : Fin 1 → ℝ≥0∞ ↦ f 0) = η := by
    rw [Measure.map_map (measurable_pi_apply 0) hemb]; exact Measure.map_id
  rw [← hproj μ, ← hproj ν, hmap]

private lemma measurable_toNNReal_apply (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) : Measurable fun ω ↦ (Λ ω A).toNNReal :=
  ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hA).comp hCox.measurable_right)

/-- **Mixed-Poisson marginal count law (in `ℝ≥0∞`)** on measurable `A` when `Λ ω A < ∞` almost
surely. -/
theorem IsCoxProcess.hasLaw_apply (hCox : IsCoxProcess P N Λ) {A : Set X} (hA : MeasurableSet A)
    (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) : HasLaw (fun ω ↦ N ω A) ((TauCeti.Probability.mixedPoissonMeasure
      (P.map fun ω ↦ (Λ ω A).toNNReal)).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  let := hCox.isProbabilityMeasure
  have hmN : Measurable fun ω ↦ N ω A := (Measure.measurable_coe hA).comp hCox.measurable_left
  refine ⟨hmN.aemeasurable,
    measure_ext_ennreal_of_forall_lintegral_expNeg_natCast_mul_eq fun c ↦ ?_⟩
  rw [lintegral_map (by fun_prop) hmN, lintegral_map (by fun_prop) Measurable.of_discrete,
    ← Measure.laplaceFunctional_indicator_const P N hA (c : ℝ≥0∞),
    hCox.laplaceFunctional_eq (measurable_const.indicator hA),
    TauCeti.Probability.lintegral_mixedPoissonMeasure]
  simp_rw [TauCeti.Probability.lintegral_expNeg_mul_natCast_poissonMeasure]
  rw [lintegral_map (by fun_prop) (measurable_toNNReal_apply hCox hA)]
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  have hind : (fun x : X ↦ 1 - (ENNReal.expNeg (A.indicator (fun _ ↦ (c : ℝ≥0∞)) x) : ℝ≥0∞)) =
      A.indicator (fun _ ↦ 1 - (ENNReal.expNeg (c : ℝ≥0∞) : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  simp only [hind, lintegral_indicator_const hA, ENNReal.coe_toNNReal hω.ne, mul_comm]

private lemma ae_apply_eq_top_of_eq_top (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) : ∀ᵐ ω ∂P, Λ ω A = ∞ → N ω A = ∞ := by
  have hs : MeasurableSet {μ : Measure X | μ A = ∞} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  have hid := hCox.lintegral_mul_expNeg (measurable_one.indicator hs) (measurable_one.indicator hA)
  have hc : (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) ≠ 0 :=
    (tsub_pos_iff_lt.mpr (ENNReal.expNeg_lt_one one_ne_zero)).ne'
  have hrhs : ∫⁻ ω, {μ : Measure X | μ A = ∞}.indicator 1 (Λ ω) *
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (A.indicator 1 x) : ℝ≥0∞) ∂Λ ω) : ℝ≥0∞) ∂P =
      0 := lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω ↦ by
    by_cases hω : Λ ω A = ∞
    · have hf : (fun x ↦ 1 - (ENNReal.expNeg (A.indicator 1 x) : ℝ≥0∞)) =
          A.indicator (fun _ ↦ 1 - (ENNReal.expNeg 1 : ℝ≥0∞)) := by
        ext x; by_cases hx : x ∈ A <;> simp [hx]
      simp [hf, lintegral_indicator_const hA, hω, ENNReal.mul_top hc]
    · simp [hω])
  rw [hrhs] at hid
  have hm : Measurable fun ω ↦ {μ : Measure X | μ A = ∞}.indicator 1 (Λ ω) *
      (ENNReal.expNeg (∫⁻ x, A.indicator 1 x ∂N ω) : ℝ≥0∞) :=
    ((measurable_one.indicator hs).comp hCox.measurable_right).mul (by fun_prop)
  filter_upwards [(lintegral_eq_zero_iff' hm.aemeasurable).mp hid] with ω hω hΛtop
  simpa [hΛtop, lintegral_indicator_one hA] using hω

/-- On any measurable set `A`, `∫⁻ ω, N ω A ∂P = ∫⁻ ω, Λ ω A ∂P` without finiteness assumptions. -/
theorem IsCoxProcess.lintegral_apply_eq (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) : ∫⁻ ω, N ω A ∂P = ∫⁻ ω, Λ ω A ∂P := by
  by_cases hfin : ∀ᵐ ω ∂P, Λ ω A < ∞
  · have hcomp := (hCox.hasLaw_apply hA hfin).lintegral_comp
      (f := fun y : ℝ≥0∞ ↦ y) measurable_id.aemeasurable
    have hdesc := TauCeti.Probability.lintegral_descFactorial_mixedPoissonMeasure
      (P.map fun ω ↦ (Λ ω A).toNNReal) 1
    simp only [Nat.descFactorial_one, pow_one] at hdesc
    rw [hcomp, lintegral_map (f := fun x : ℝ≥0∞ ↦ x) measurable_id Measurable.of_discrete, hdesc,
      lintegral_map measurable_coe_nnreal_ennreal (measurable_toNNReal_apply hCox hA)]
    exact lintegral_congr_ae (hfin.mono fun ω hω ↦ ENNReal.coe_toNNReal hω.ne)
  · have hposΛ : P {ω | Λ ω A = ∞} ≠ 0 := fun h0 ↦ hfin (ae_iff.mpr (by
      convert h0 using 2; ext ω; simp [lt_top_iff_ne_top]))
    have hposN : P {ω | N ω A = ∞} ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hposΛ)
      (measure_mono_ae ((ae_apply_eq_top_of_eq_top hCox hA).mono fun _ h h1 ↦ h h1)))
    have htop {M : Ω → Measure X} (hM : Measurable M) (hp : P {ω | M ω A = ∞} ≠ 0) :
        ∫⁻ ω, M ω A ∂P = ∞ := by
      have hb := mul_meas_ge_le_lintegral (μ := P) ((Measure.measurable_coe hA).comp hM) ∞
      simpa only [Function.comp_apply, top_le_iff, ENNReal.top_mul hp] using hb
    rw [htop hCox.measurable_left hposN, htop hCox.measurable_right hposΛ]

/-- **Equality of unconditional intensity measures:** `P.bind N = P.bind Λ`. -/
theorem IsCoxProcess.bind_eq (hCox : IsCoxProcess P N Λ) : P.bind N = P.bind Λ := by
  ext A hA
  rw [Measure.bind_apply hA hCox.measurable_left.aemeasurable,
    Measure.bind_apply hA hCox.measurable_right.aemeasurable, hCox.lintegral_apply_eq hA]

/-- **Lebesgue Campbell formula** for any measurable `g : X → ℝ≥0∞`. -/
theorem IsCoxProcess.lintegral_lintegral_eq (hCox : IsCoxProcess P N Λ) {g : X → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ ω, ∫⁻ x, g x ∂N ω ∂P = ∫⁻ ω, ∫⁻ x, g x ∂Λ ω ∂P := by
  rw [← Measure.lintegral_bind hCox.measurable_left.aemeasurable hg.aemeasurable,
    ← Measure.lintegral_bind hCox.measurable_right.aemeasurable hg.aemeasurable, hCox.bind_eq]

/-- If `g : X → E` is integrable with respect to `P.bind Λ`, then `g` is almost surely integrable
against `N ω`. -/
theorem IsCoxProcess.ae_integrable {E : Type*} [NormedAddCommGroup E] (hCox : IsCoxProcess P N Λ)
    {g : X → E} (hint : Integrable g (P.bind Λ)) : ∀ᵐ ω ∂P, Integrable g (N ω) := by
  have hintN : Integrable g (P.bind N) := hCox.bind_eq.symm ▸ hint
  exact ((Measure.integrable_bind_iff hCox.measurable_left.aemeasurable
    hintN.aestronglyMeasurable).mp hintN).1

/-- If `g : X → E` is integrable with respect to `P.bind Λ`, then `ω ↦ ∫ x, g x ∂N ω` is
`P`-integrable. -/
theorem IsCoxProcess.integrable_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hCox : IsCoxProcess P N Λ) {g : X → E} (hint : Integrable g (P.bind Λ)) :
    Integrable (fun ω ↦ ∫ x, g x ∂N ω) P :=
  Measure.integrable_integral_bind hCox.measurable_left.aemeasurable (hCox.bind_eq.symm ▸ hint)

/-- **Bochner Campbell formula** for `g : X → E` integrable against `P.bind Λ`. -/
theorem IsCoxProcess.integral_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hCox : IsCoxProcess P N Λ) {g : X → E} (hint : Integrable g (P.bind Λ)) :
    ∫ ω, (∫ x, g x ∂N ω) ∂P = ∫ x, g x ∂(P.bind Λ) := by
  have hN := Measure.integral_bind hCox.measurable_left.aemeasurable (hCox.bind_eq.symm ▸ hint)
  rwa [hCox.bind_eq, eq_comm] at hN

/-- **Bochner Campbell equality** between point-process and directing integrals for `P.bind Λ`-
integrable `g : X → E`. -/
theorem IsCoxProcess.integral_integral_eq_integral_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hCox : IsCoxProcess P N Λ) {g : X → E} (hint : Integrable g (P.bind Λ)) :
    ∫ ω, (∫ x, g x ∂N ω) ∂P = ∫ ω, (∫ x, g x ∂Λ ω) ∂P := by
  rw [hCox.integral_integral_eq hint, Measure.integral_bind hCox.measurable_right.aemeasurable hint]

/-- **Void probability** on a measurable set `A`: `P.voidProb N A = ∫⁻ ω, exp(-Λ ω A) ∂P`. -/
theorem IsCoxProcess.voidProb_eq (hCox : IsCoxProcess P N Λ) {A : Set X} (hA : MeasurableSet A) :
    P.voidProb N A = ∫⁻ ω, (ENNReal.expNeg (Λ ω A) : ℝ≥0∞) ∂P := by
  rw [Measure.voidProb_eq_laplaceFunctional_indicator_top hCox.measurable_left hA,
    hCox.laplaceFunctional_eq (measurable_const.indicator hA)]
  have hfun : (fun x ↦ 1 - (ENNReal.expNeg (A.indicator (fun _ ↦ (∞ : ℝ≥0∞)) x) : ℝ≥0∞)) =
      A.indicator 1 := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [hfun, lintegral_indicator_one hA]

/-- **Void-probability Jensen clustering inequality** on measurable `A` when `Λ ω A < ∞` almost
surely and `(Λ · A).toReal` is `P`-integrable. -/
theorem IsCoxProcess.exp_neg_integral_le_voidProb_real (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞)
    (hint : Integrable (fun ω ↦ (Λ ω A).toReal) P) :
    Real.exp (-∫ ω, (Λ ω A).toReal ∂P) ≤ (P.voidProb N A).toReal := by
  let := hCox.isProbabilityMeasure
  let g : Ω → ℝ := fun ω ↦ (Λ ω A).toReal; let m : ℝ := ∫ ω, g ω ∂P
  have hexp_int : Integrable (fun ω ↦ Real.exp (-g ω)) P := (integrable_const (1 : ℝ)).mono'
    ((Real.continuous_exp.comp continuous_neg).comp_aestronglyMeasurable hint.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hae : (fun ω ↦ (ENNReal.expNeg (Λ ω A) : ℝ≥0∞)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (Real.exp (-g ω)) :=
    hfin.mono fun ω hω ↦ by dsimp only; rw [← ENNReal.coe_toNNReal hω.ne, ENNReal.expNeg_coe]; rfl
  rw [hCox.voidProb_eq hA, lintegral_congr_ae hae,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hexp_int.aestronglyMeasurable]
  have hrew : (fun ω ↦ Real.exp (-m) * (1 - g ω + m)) =
      fun ω ↦ Real.exp (-m) * (1 + m) - Real.exp (-m) * g ω := by ext ω; ring
  have hle : (fun ω ↦ Real.exp (-m) * (1 - g ω + m)) ≤ᵐ[P] fun ω ↦ Real.exp (-g ω) :=
    ae_of_all _ fun ω ↦ calc
      Real.exp (-m) * (1 - g ω + m) = Real.exp (-m) * (-g ω + m + 1) := by ring
      _ ≤ Real.exp (-m) * Real.exp (-g ω + m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (-g ω) := by rw [← Real.exp_add]; ring_nf
  calc Real.exp (-m) = ∫ ω, Real.exp (-m) * (1 - g ω + m) ∂P := by
        rw [hrew, integral_sub (integrable_const _) (hint.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]; dsimp only [m]; ring
    _ ≤ ∫ ω, Real.exp (-g ω) ∂P :=
        integral_mono_ae (hrew ▸ (integrable_const _).sub (hint.const_mul _)) hexp_int hle

/-- Whenever `Λ ω A < ∞` almost surely on measurable `A`, `N ω A` is almost surely in `ℕ`. -/
theorem IsCoxProcess.ae_exists_eq_natCast (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) : ∀ᵐ ω ∂P, ∃ k : ℕ, N ω A = k := by
  have hm : MeasurableSet (Set.range (Nat.cast : ℕ → ℝ≥0∞)) := (Set.countable_range _).measurableSet
  have hlaw := hCox.hasLaw_apply hA hfin
  simpa only [Set.mem_range, eq_comm] using (ae_map_iff hlaw.aemeasurable hm).1
    (hlaw.map_eq ▸ ae_map_mem_range hm Measurable.of_discrete.aemeasurable)

/-- Whenever `Λ ω A < ∞` almost surely on measurable `A`, `N ω A < ∞` almost surely. -/
theorem IsCoxProcess.ae_lt_top (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) : ∀ᵐ ω ∂P, N ω A < ∞ := by
  filter_upwards [hCox.ae_exists_eq_natCast hA hfin] with ω ⟨k, hk⟩; simp [hk]

/-- **Mixed-Poisson marginal law** for `⌊(N · A).toNNReal⌋₊` when `Λ ω A < ∞` almost surely on
measurable `A`. -/
theorem IsCoxProcess.hasLaw_natFloor (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) : HasLaw (fun ω ↦ ⌊(N ω A).toNNReal⌋₊)
      (TauCeti.Probability.mixedPoissonMeasure (P.map fun ω ↦ (Λ ω A).toNNReal)) P := by
  have hm : Measurable fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊ := by fun_prop
  have hp := (hasLaw_map hm.aemeasurable).comp (hCox.hasLaw_apply hA hfin)
  have hmap : ((TauCeti.Probability.mixedPoissonMeasure (P.map fun ω ↦ (Λ ω A).toNNReal)).map
      (Nat.cast : ℕ → ℝ≥0∞)).map (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) =
      TauCeti.Probability.mixedPoissonMeasure (P.map fun ω ↦ (Λ ω A).toNNReal) := by
    rw [Measure.map_map hm Measurable.of_discrete]; simp [Function.comp_def]
  simpa only [hmap, Function.comp_def] using hp

private lemma ae_natCast_floor_eq_toReal (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) :
    (fun ω ↦ ((⌊(N ω A).toNNReal⌋₊ : ℕ) : ℝ)) =ᵐ[P] fun ω ↦ (N ω A).toReal := by
  filter_upwards [hCox.ae_exists_eq_natCast hA hfin] with ω ⟨k, hk⟩; simp [hk]

/-- **`L¹(P)` integrability equivalence** between `(N · A).toReal` and `(Λ · A).toReal` when
`Λ ω A < ∞` almost surely on measurable `A`. -/
theorem IsCoxProcess.integrable_toReal_apply_iff (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) :
    Integrable (fun ω ↦ (N ω A).toReal) P ↔ Integrable (fun ω ↦ (Λ ω A).toReal) P := by
  have hlaw := hCox.hasLaw_natFloor hA hfin
  rw [← integrable_congr (ae_natCast_floor_eq_toReal hCox hA hfin)]
  change Integrable ((fun k : ℕ ↦ (k : ℝ)) ∘ fun ω ↦ ⌊(N ω A).toNNReal⌋₊) P ↔ _
  rw [← integrable_map_measure AEStronglyMeasurable.of_discrete hlaw.aemeasurable, hlaw.map_eq,
    TauCeti.Probability.integrable_natCast_mixedPoissonMeasure_iff,
    integrable_map_measure (by fun_prop) (measurable_toNNReal_apply hCox hA).aemeasurable]; rfl

/-- **`L²(P)` membership of Cox counts** when `Λ ω A < ∞` almost surely and `(Λ · A).toReal` lies
in `L²(P)` on measurable `A`. -/
theorem IsCoxProcess.memLp_two_toReal_apply (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞)
    (hLp : MemLp (fun ω ↦ (Λ ω A).toReal) 2 P) : MemLp (fun ω ↦ (N ω A).toReal) 2 P := by
  let := hCox.isProbabilityMeasure
  have hmix_Lp := TauCeti.Probability.memLp_two_natCast_mixedPoissonMeasure_iff.mpr
    ((memLp_map_measure_iff (by fun_prop) (measurable_toNNReal_apply hCox hA).aemeasurable).mpr hLp)
  have hlaw := hCox.hasLaw_natFloor hA hfin
  exact ((memLp_map_measure_iff AEStronglyMeasurable.of_discrete hlaw.aemeasurable).mp
    (hlaw.map_eq.symm ▸ hmix_Lp)).ae_eq (ae_natCast_floor_eq_toReal hCox hA hfin)

/-- **Real-valued mean identity** `E[(N · A).toReal] = E[(Λ · A).toReal]` on measurable `A` with
almost surely finite directing mass. -/
theorem IsCoxProcess.integral_toReal_apply (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) :
    ∫ ω, (N ω A).toReal ∂P = ∫ ω, (Λ ω A).toReal ∂P := by
  have hlaw := hCox.hasLaw_natFloor hA hfin
  rw [← integral_congr_ae (ae_natCast_floor_eq_toReal hCox hA hfin),
    ← integral_map hlaw.aemeasurable AEStronglyMeasurable.of_discrete, hlaw.map_eq,
    TauCeti.Probability.integral_natCast_mixedPoissonMeasure,
    integral_map (measurable_toNNReal_apply hCox hA).aemeasurable (by fun_prop)]; rfl

/-- **Variance–overdispersion identity** `Var(N(A)) = E[Λ(A)] + Var(Λ(A))` when `Λ ω A < ∞` almost
surely and `(Λ · A).toReal` lies in `L²(P)` on measurable `A`. -/
theorem IsCoxProcess.variance_toReal_apply (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞)
    (hLp : MemLp (fun ω ↦ (Λ ω A).toReal) 2 P) : Var[fun ω ↦ (N ω A).toReal; P] =
      (∫ ω, (Λ ω A).toReal ∂P) + Var[fun ω ↦ (Λ ω A).toReal; P] := by
  let := hCox.isProbabilityMeasure
  have hmΛ := measurable_toNNReal_apply hCox hA
  let ρ : Measure ℝ≥0 := P.map fun ω ↦ (Λ ω A).toNNReal
  have hlaw := hCox.hasLaw_natFloor hA hfin
  have hv1 : Var[(fun k : ℕ ↦ (k : ℝ)) ∘ fun ω ↦ ⌊(N ω A).toNNReal⌋₊; P] =
      Var[fun k : ℕ ↦ (k : ℝ); TauCeti.Probability.mixedPoissonMeasure ρ] := by
    rw [← hlaw.map_eq, variance_map Measurable.of_discrete.aemeasurable hlaw.aemeasurable]
  rw [← variance_congr (ae_natCast_floor_eq_toReal hCox hA hfin)]
  change Var[(fun k : ℕ ↦ (k : ℝ)) ∘ fun ω ↦ ⌊(N ω A).toNNReal⌋₊; P] = _
  rw [hv1, TauCeti.Probability.variance_mixedPoissonMeasure ρ
      ((memLp_map_measure_iff (by fun_prop) hmΛ.aemeasurable).mpr hLp),
    integral_map hmΛ.aemeasurable (by fun_prop), variance_map (by fun_prop) hmΛ.aemeasurable]; rfl

/-- **Overdispersion inequality** `E[N(A)] ≤ Var(N(A))` when `Λ ω A < ∞` almost surely and
`(Λ · A).toReal` lies in `L²(P)` on measurable `A`. -/
theorem IsCoxProcess.integral_le_variance_toReal_apply (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) (hLp : MemLp (fun ω ↦ (Λ ω A).toReal) 2 P) :
    ∫ ω, (N ω A).toReal ∂P ≤ Var[fun ω ↦ (N ω A).toReal; P] := by
  rw [hCox.integral_toReal_apply hA hfin, hCox.variance_toReal_apply hA hfin hLp]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

/-- **Overdispersion rigidity:** for measurable `A` with almost surely finite `L²(P)` directing
mass, `Var(N(A)) = E[N(A)]` holds if and only if `(Λ · A).toReal` is `P`-almost surely constant. -/
theorem IsCoxProcess.variance_toReal_apply_eq_integral_iff (hCox : IsCoxProcess P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : ∀ᵐ ω ∂P, Λ ω A < ∞) (hLp : MemLp (fun ω ↦ (Λ ω A).toReal) 2 P) :
    Var[fun ω ↦ (N ω A).toReal; P] = ∫ ω, (N ω A).toReal ∂P ↔
      (fun ω ↦ (Λ ω A).toReal) =ᵐ[P] fun _ ↦ ∫ ω, (Λ ω A).toReal ∂P := by
  let := hCox.isProbabilityMeasure
  rw [hCox.variance_toReal_apply hA hfin hLp, hCox.integral_toReal_apply hA hfin, add_eq_left]
  refine ⟨ae_eq_integral_of_variance_eq_zero hLp, fun hae ↦ ?_⟩
  rw [variance_congr hae, variance_eq_integral aemeasurable_const]; simp

/-- **Disjoint spatial covariance identity** `cov(N(A), N(B)) = cov(Λ(A), Λ(B))` on disjoint
measurable sets `A, B` with almost surely finite `L²(P)` directing masses. -/
theorem IsCoxProcess.covariance_toReal_apply_of_disjoint (hCox : IsCoxProcess P N Λ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (hfinA : ∀ᵐ ω ∂P, Λ ω A < ∞) (hfinB : ∀ᵐ ω ∂P, Λ ω B < ∞)
    (hLpA : MemLp (fun ω ↦ (Λ ω A).toReal) 2 P) (hLpB : MemLp (fun ω ↦ (Λ ω B).toReal) 2 P) :
    cov[fun ω ↦ (N ω A).toReal, fun ω ↦ (N ω B).toReal; P] =
      cov[fun ω ↦ (Λ ω A).toReal, fun ω ↦ (Λ ω B).toReal; P] := by
  let := hCox.isProbabilityMeasure
  have hfinAB : ∀ᵐ ω ∂P, Λ ω (A ∪ B) < ∞ := hfinA.mp (hfinB.mono fun ω hωB hωA ↦ by
    rw [measure_union hAB hB]; exact ENNReal.add_lt_top.mpr ⟨hωA, hωB⟩)
  have haeΛ : (fun ω ↦ (Λ ω (A ∪ B)).toReal) =ᵐ[P] fun ω ↦ (Λ ω A).toReal + (Λ ω B).toReal :=
    hfinA.mp (hfinB.mono fun ω hωB hωA ↦ by
      dsimp only; rw [measure_union hAB hB, ENNReal.toReal_add hωA.ne hωB.ne])
  have haeN : (fun ω ↦ (N ω (A ∪ B)).toReal) =ᵐ[P] fun ω ↦ (N ω A).toReal + (N ω B).toReal :=
    (hCox.ae_lt_top hA hfinA).mp ((hCox.ae_lt_top hB hfinB).mono fun ω hωB hωA ↦ by
      dsimp only; rw [measure_union hAB hB, ENNReal.toReal_add hωA.ne hωB.ne])
  have hvN : Var[fun ω ↦ (N ω (A ∪ B)).toReal; P] = Var[fun ω ↦ (N ω A).toReal; P] +
      2 * cov[fun ω ↦ (N ω A).toReal, fun ω ↦ (N ω B).toReal; P] +
      Var[fun ω ↦ (N ω B).toReal; P] := by
    rw [variance_congr haeN, variance_fun_add (hCox.memLp_two_toReal_apply hA hfinA hLpA)
      (hCox.memLp_two_toReal_apply hB hfinB hLpB)]
  have hvΛ : Var[fun ω ↦ (Λ ω (A ∪ B)).toReal; P] = Var[fun ω ↦ (Λ ω A).toReal; P] +
      2 * cov[fun ω ↦ (Λ ω A).toReal, fun ω ↦ (Λ ω B).toReal; P] +
      Var[fun ω ↦ (Λ ω B).toReal; P] := by rw [variance_congr haeΛ, variance_fun_add hLpA hLpB]
  have hmΛ : ∫ ω, (Λ ω (A ∪ B)).toReal ∂P = (∫ ω, (Λ ω A).toReal ∂P) + ∫ ω, (Λ ω B).toReal ∂P := by
    rw [integral_congr_ae haeΛ,
      integral_add (hLpA.integrable one_le_two) (hLpB.integrable one_le_two)]
  have hU := hCox.variance_toReal_apply (hA.union hB) hfinAB ((hLpA.add hLpB).ae_eq haeΛ.symm)
  have hVA := hCox.variance_toReal_apply hA hfinA hLpA
  have hVB := hCox.variance_toReal_apply hB hfinB hLpB
  linarith

/-- **General spatial covariance decomposition** on measurable sets `A, B` with almost surely
finite `L²(P)` directing masses. -/
theorem IsCoxProcess.covariance_toReal_apply (hCox : IsCoxProcess P N Λ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfinA : ∀ᵐ ω ∂P, Λ ω A < ∞) (hfinB : ∀ᵐ ω ∂P, Λ ω B < ∞)
    (hLpA : MemLp (fun ω ↦ (Λ ω A).toReal) 2 P) (hLpB : MemLp (fun ω ↦ (Λ ω B).toReal) 2 P) :
    cov[fun ω ↦ (N ω A).toReal, fun ω ↦ (N ω B).toReal; P] =
      (∫ ω, (Λ ω (A ∩ B)).toReal ∂P) + cov[fun ω ↦ (Λ ω A).toReal, fun ω ↦ (Λ ω B).toReal; P] := by
  let := hCox.isProbabilityMeasure
  let U : Set X := A \ B; let V : Set X := B \ A; let W : Set X := A ∩ B
  have hU : MeasurableSet U := hA.diff hB; have hV : MeasurableSet V := hB.diff hA
  have hW : MeasurableSet W := hA.inter hB
  have hdUW : Disjoint U W := disjoint_sdiff_left.mono_right inter_subset_right
  have hdVW : Disjoint V W := disjoint_sdiff_left.mono_right inter_subset_left
  have hfin_sub (S T : Set X) (hST : S ⊆ T) (hfT : ∀ᵐ ω ∂P, Λ ω T < ∞) : ∀ᵐ ω ∂P, Λ ω S < ∞ :=
    hfT.mono fun _ hω ↦ (measure_mono hST).trans_lt hω
  have hLp_sub (S T : Set X) (hSm : MeasurableSet S) (hST : S ⊆ T)
      (hfT : ∀ᵐ ω ∂P, Λ ω T < ∞) (hLpT : MemLp (fun ω ↦ (Λ ω T).toReal) 2 P) :
      MemLp (fun ω ↦ (Λ ω S).toReal) 2 P :=
    hLpT.mono' (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe hSm).comp hCox.measurable_right)).aestronglyMeasurable
      (hfT.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hω.ne (measure_mono hST))
  have hfU := hfin_sub U A sdiff_subset hfinA; have hfV := hfin_sub V B sdiff_subset hfinB
  have hfW := hfin_sub W A inter_subset_left hfinA
  have hLpU := hLp_sub U A hU sdiff_subset hfinA hLpA
  have hLpV := hLp_sub V B hV sdiff_subset hfinB hLpB
  have hLpW := hLp_sub W A hW inter_subset_left hfinA hLpA
  have hLpNU := hCox.memLp_two_toReal_apply hU hfU hLpU
  have hLpNV := hCox.memLp_two_toReal_apply hV hfV hLpV
  have hLpNW := hCox.memLp_two_toReal_apply hW hfW hLpW
  have hVW_eq : V ∪ W = B := by rw [show W = B ∩ A from inter_comm A B]; exact sdiff_union_inter B A
  have hae_split {M : Ω → Measure X} (S T : Set X) (hd : Disjoint S W) (heq : S ∪ W = T)
      (hfS : ∀ᵐ ω ∂P, M ω S < ∞) (hfW' : ∀ᵐ ω ∂P, M ω W < ∞) :
      (fun ω ↦ (M ω T).toReal) =ᵐ[P] (fun ω ↦ (M ω S).toReal) + fun ω ↦ (M ω W).toReal :=
    hfS.mp (hfW'.mono fun ω h2 h1 ↦ by
      dsimp only; rw [← heq, measure_union hd hW, ENNReal.toReal_add h1.ne h2.ne]; rfl)
  rw [TauCeti.covariance_congr_ae
        (hae_split U A hdUW (sdiff_union_inter A B) (hCox.ae_lt_top hU hfU) (hCox.ae_lt_top hW hfW))
        (hae_split V B hdVW hVW_eq (hCox.ae_lt_top hV hfV) (hCox.ae_lt_top hW hfW)),
      TauCeti.covariance_congr_ae (hae_split U A hdUW (sdiff_union_inter A B) hfU hfW)
        (hae_split V B hdVW hVW_eq hfV hfW),
      covariance_add_left hLpNU hLpNW (hLpNV.add hLpNW), covariance_add_right hLpNU hLpNV hLpNW,
      covariance_add_right hLpNW hLpNV hLpNW, covariance_add_left hLpU hLpW (hLpV.add hLpW),
      covariance_add_right hLpU hLpV hLpW, covariance_add_right hLpW hLpV hLpW,
      hCox.covariance_toReal_apply_of_disjoint hU hV disjoint_sdiff_sdiff hfU hfV hLpU hLpV,
      hCox.covariance_toReal_apply_of_disjoint hU hW hdUW hfU hfW hLpU hLpW,
      hCox.covariance_toReal_apply_of_disjoint hW hV hdVW.symm hfW hfV hLpW hLpV,
      covariance_self hLpNW.aemeasurable, covariance_self hLpW.aemeasurable,
      hCox.variance_toReal_apply hW hfW hLpW]
  dsimp only [W]; ring

end MarginalsAndCampbell

section PoissonGamma

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Θ : Ω → ℝ} {a r : ℝ} {μ : Measure X}

private lemma ae_pos_of_hasLaw_gammaMeasure (hΘ : HasLaw Θ (gammaMeasure a r) P) :
    ∀ᵐ ω ∂P, 0 < Θ ω := (ae_map_iff hΘ.aemeasurable measurableSet_Ioi).mp
  (hΘ.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure a r)

private lemma ae_directing_toReal_of_gammaMeasure (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (μ : Measure X) (A : Set X) :
    (fun ω ↦ (((Real.toNNReal (Θ ω) : ℝ≥0∞) • μ) A).toReal) =ᵐ[P] fun ω ↦ Θ ω * (μ A).toReal := by
  filter_upwards [ae_pos_of_hasLaw_gammaMeasure hΘ] with ω hω
  simp [smul_apply, ENNReal.toReal_mul, Real.coe_toNNReal (Θ ω) hω.le]

private lemma ae_directing_lt_top_of_lt_top (Θ : Ω → ℝ) {A : Set X} (hμA : μ A < ∞) :
    ∀ᵐ ω ∂P, ((Real.toNNReal (Θ ω) : ℝ≥0∞) • μ) A < ∞ := ae_of_all _ fun _ ↦ by
  rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hμA

/-- **Laplace functional of a Poisson–Gamma Cox process** `(N, (Θ ·).toNNReal • μ)` with
`Θ ~ Gamma(a, r)` (`0 < a`, `0 < r`) at any measurable `f : X → ℝ≥0∞`. -/
theorem IsCoxProcess.laplaceFunctional_eq_of_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hCox : IsCoxProcess P N (fun ω ↦ (Real.toNNReal (Θ ω) : ℝ≥0∞) • μ)) {f : X → ℝ≥0∞}
    (hf : Measurable f) : P.laplaceFunctional N f =
      if ∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂μ = ∞ then 0 else ENNReal.ofReal
        ((r / (r + (∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂μ).toReal)) ^ a) := by
  let I : ℝ≥0∞ := ∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂μ
  change _ = if I = ∞ then 0 else ENNReal.ofReal ((r / (r + I.toReal)) ^ a)
  rw [hCox.laplaceFunctional_eq hf]; split_ifs with htop
  · refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hΘ] with ω hω
    have hpos : (Real.toNNReal (Θ ω) : ℝ≥0∞) ≠ 0 := mod_cast (Real.toNNReal_pos.mpr hω).ne'
    dsimp only [I] at htop
    rw [Pi.zero_apply, lintegral_smul_measure, htop, smul_eq_mul, ENNReal.mul_top hpos,
      ENNReal.expNeg_top, ENNReal.coe_zero]
  · let u : ℝ := I.toReal
    have hu : 0 ≤ u := ENNReal.toReal_nonneg; have hlt_r : -u < r := by linarith
    have hae : (fun ω ↦ (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂((Real.toNNReal (Θ ω) : ℝ≥0∞) • μ)) : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Real.exp ((-u) * Θ ω)) := by
      filter_upwards [ae_pos_of_hasLaw_gammaMeasure hΘ] with ω hω
      rw [lintegral_smul_measure, smul_eq_mul]
      change (ENNReal.expNeg ((Real.toNNReal (Θ ω) : ℝ≥0∞) * I) : ℝ≥0∞) = _
      rw [← ENNReal.coe_toNNReal htop, ← ENNReal.coe_mul, ENNReal.expNeg_coe]
      simp only [NNReal.coe_mul, Real.coe_toNNReal (Θ ω) hω.le]
      have hexp : -(Θ ω * (I.toNNReal : ℝ)) = (-u) * Θ ω := by change -(Θ ω * u) = _; ring
      rw [hexp]; rfl
    rw [lintegral_congr_ae hae, show ∫⁻ ω, ENNReal.ofReal (Real.exp ((-u) * Θ ω)) ∂P =
        ∫⁻ x, ENNReal.ofReal (Real.exp ((-u) * x)) ∂gammaMeasure a r from
        hΘ.lintegral_comp (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((-u) * x))) (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal
        (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr hlt_r)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hr hlt_r
    rw [ProbabilityTheory.mgf] at hmgf; simp only [id_eq] at hmgf; rw [hmgf]; congr 1
    have hpos : 0 < r + u := by linarith
    rw [show 1 - (-u) / r = (r + u) / r by field_simp; ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-- **Negative-binomial marginal count law** for `⌊(N · A).toNNReal⌋₊` on measurable `A` with
`μ A < ∞` when `Θ ~ Gamma(a, r)` (`0 < a`, `0 < r`). -/
theorem IsCoxProcess.hasLaw_natFloor_of_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hCox : IsCoxProcess P N (fun ω ↦ (Real.toNNReal (Θ ω) : ℝ≥0∞) • μ)) {A : Set X}
    (hA : MeasurableSet A) (hμA : μ A < ∞) : HasLaw (fun ω ↦ ⌊(N ω A).toNNReal⌋₊)
      (TauCeti.Probability.negativeBinomialMeasure a (r / (r + (μ A).toReal))) P := by
  have hlaw := hCox.hasLaw_natFloor hA (ae_directing_lt_top_of_lt_top Θ hμA)
  have hfun : (fun ω ↦ (((Real.toNNReal (Θ ω) : ℝ≥0∞) • μ) A).toNNReal) =
      (fun x : ℝ ↦ (μ A).toNNReal * Real.toNNReal x) ∘ Θ := by
    ext ω; simp [smul_apply, ENNReal.toNNReal_mul, mul_comm]
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hΘ.aemeasurable, hΘ.map_eq,
    TauCeti.Probability.mixedPoissonMeasure_def, Measure.bind_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal ha hr (μ A).toNNReal] at hlaw
  exact hlaw

private lemma memLp_two_directing_of_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    (hΘ : HasLaw Θ (gammaMeasure a r) P) (μ : Measure X) (A : Set X) :
    MemLp (fun ω ↦ (((Real.toNNReal (Θ ω) : ℝ≥0∞) • μ) A).toReal) 2 P :=
  (((memLp_map_measure_iff measurable_id.aestronglyMeasurable hΘ.aemeasurable).mp
    (hΘ.map_eq.symm ▸ TauCeti.Probability.memLp_id_gammaMeasure ha hr)).mul_const
      (μ A).toReal).ae_eq (ae_directing_toReal_of_gammaMeasure hΘ μ A).symm

/-- **`L²(P)` membership of Poisson–Gamma Cox counts** on measurable `A` with `μ A < ∞` (`0 < a`,
`0 < r`). -/
theorem IsCoxProcess.memLp_two_toReal_apply_of_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hCox : IsCoxProcess P N (fun ω ↦ (Real.toNNReal (Θ ω) : ℝ≥0∞) • μ)) {A : Set X}
    (hA : MeasurableSet A) (hμA : μ A < ∞) : MemLp (fun ω ↦ (N ω A).toReal) 2 P :=
  hCox.memLp_two_toReal_apply hA (ae_directing_lt_top_of_lt_top Θ hμA)
    (memLp_two_directing_of_gammaMeasure ha hr hΘ μ A)

/-- **Mean count** `E[(N · A).toReal] = a * (μ A).toReal / r` on measurable `A` with `μ A < ∞`
(`0 < a`, `0 < r`). -/
theorem IsCoxProcess.integral_toReal_apply_of_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hCox : IsCoxProcess P N (fun ω ↦ (Real.toNNReal (Θ ω) : ℝ≥0∞) • μ)) {A : Set X}
    (hA : MeasurableSet A) (hμA : μ A < ∞) : ∫ ω, (N ω A).toReal ∂P = a * (μ A).toReal / r := by
  rw [hCox.integral_toReal_apply hA (ae_directing_lt_top_of_lt_top Θ hμA),
    integral_congr_ae (ae_directing_toReal_of_gammaMeasure hΘ μ A), integral_mul_const]
  have hmap := integral_map hΘ.aemeasurable (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
  rw [hΘ.map_eq, TauCeti.Probability.integral_id_gammaMeasure ha hr] at hmap; rw [← hmap]; ring

/-- **Variance** `Var((N · A).toReal) = a * (μ A).toReal / r + a * (μ A).toReal ^ 2 / r ^ 2` on
measurable `A` with `μ A < ∞` (`0 < a`, `0 < r`). -/
theorem IsCoxProcess.variance_toReal_apply_of_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    (hΘ : HasLaw Θ (gammaMeasure a r) P)
    (hCox : IsCoxProcess P N (fun ω ↦ (Real.toNNReal (Θ ω) : ℝ≥0∞) • μ)) {A : Set X}
    (hA : MeasurableSet A) (hμA : μ A < ∞) :
    Var[fun ω ↦ (N ω A).toReal; P] = a * (μ A).toReal / r + a * (μ A).toReal ^ 2 / r ^ 2 := by
  have hfin := ae_directing_lt_top_of_lt_top (P := P) Θ hμA
  rw [hCox.variance_toReal_apply hA hfin (memLp_two_directing_of_gammaMeasure ha hr hΘ μ A),
    ← hCox.integral_toReal_apply hA hfin,
    hCox.integral_toReal_apply_of_gammaMeasure ha hr hΘ hA hμA,
    variance_congr (ae_directing_toReal_of_gammaMeasure hΘ μ A), variance_mul_const,
    ← variance_id_map hΘ.aemeasurable, hΘ.map_eq,
    TauCeti.Probability.variance_id_gammaMeasure ha hr]; ring

end PoissonGamma

section Witnesses

private lemma measurable_toNNReal_smul_measure {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measurable fun θ : ℝ ↦ (Real.toNNReal θ : ℝ≥0∞) • μ :=
  Measure.measurable_of_measurable_coe _ fun s _ ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal).mul measurable_const

/-- **Domain-authentic separation witness on `ℝ`:** a `Gamma(1, 1)`-mixed Cox process `(N, Λ)` on
`[0, 2]` that is neither Poisson for any intensity `η` nor independent across `[0, 1]` and
`(1, 2]`. -/
theorem exists_isCoxProcess_not_poisson_not_indepFun_real :
    ∃ (Q : Measure (ℝ × Measure ℝ)) (N Λ : ℝ × Measure ℝ → Measure ℝ), IsCoxProcess Q N Λ ∧
      (∀ η : Measure ℝ, ¬ TauCeti.Probability.IsPoissonRandomMeasure Q N η) ∧
      ¬ IndepFun (fun ω ↦ N ω (Icc (0 : ℝ) 1)) (fun ω ↦ N ω (Ioc (1 : ℝ) 2)) Q := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 2)
  let Λ₀ : ℝ → Measure ℝ := fun θ ↦ (Real.toNNReal θ : ℝ≥0∞) • μ
  have hΛ₀ : Measurable Λ₀ := measurable_toNNReal_smul_measure μ
  let P₀ : Measure ℝ := gammaMeasure 1 1
  let : IsProbabilityMeasure P₀ := isProbabilityMeasure_gammaMeasure one_pos one_pos
  let Q : Measure (ℝ × Measure ℝ) := P₀.compProd ((Kernel.finitePoisson ℝ).comap Λ₀ hΛ₀)
  let N : ℝ × Measure ℝ → Measure ℝ := Prod.snd; let Λ : ℝ × Measure ℝ → Measure ℝ := Λ₀ ∘ Prod.fst
  have hμ_univ : μ univ = 2 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hCox : IsCoxProcess Q N Λ := isCoxProcess_compProd_finitePoisson hΛ₀ (ae_of_all _ fun θ ↦ by
    dsimp only [Λ₀]; rw [smul_apply, smul_eq_mul, hμ_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofNat_lt_top)
  have hΘ : HasLaw Prod.fst (gammaMeasure 1 1) Q :=
    ⟨measurable_fst.aemeasurable, Measure.fst_compProd P₀ _⟩
  let A : Set ℝ := Icc (0 : ℝ) 1; let B : Set ℝ := Ioc (1 : ℝ) 2
  have hA : MeasurableSet A := measurableSet_Icc; have hB : MeasurableSet B := measurableSet_Ioc
  have hμA : μ A = 1 := by
    rw [Measure.restrict_apply hA, inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Real.volume_Icc]; norm_num
  have hμB : μ B = 1 := by
    rw [Measure.restrict_apply hB, inter_eq_left.mpr (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_left (by norm_num))), Real.volume_Ioc]; norm_num
  have hμA_lt : μ A < ∞ := hμA ▸ ENNReal.one_lt_top
  have hμB_lt : μ B < ∞ := hμB ▸ ENNReal.one_lt_top
  have hmeanA : ∫ ω, (N ω A).toReal ∂Q = 1 := by
    simpa [hμA] using hCox.integral_toReal_apply_of_gammaMeasure one_pos one_pos hΘ hA hμA_lt
  have hvarA : Var[fun ω ↦ (N ω A).toReal; Q] = 2 := by
    linarith [show Var[fun ω ↦ (N ω A).toReal; Q] = 1 * 1 / 1 + 1 * 1 ^ 2 / 1 ^ 2 by
      simpa [hμA] using hCox.variance_toReal_apply_of_gammaMeasure one_pos one_pos hΘ hA hμA_lt]
  refine ⟨Q, N, Λ, hCox, ?_, ?_⟩
  · intro η hPois
    by_cases hηA : η A < ∞
    · have hCox_c := isCoxProcess_const_iff.mpr hPois
      have hvar_eq := hCox_c.variance_toReal_apply hA (ae_of_all _ fun _ ↦ hηA) (memLp_const _)
      have hvar_c : Var[fun _ : ℝ × Measure ℝ ↦ (η A).toReal; Q] = 0 := by
        rw [variance_eq_integral aemeasurable_const]; simp
      rw [← hCox_c.integral_toReal_apply hA (ae_of_all _ fun _ ↦ hηA), hmeanA, hvar_c, add_zero,
        hvarA] at hvar_eq; norm_num at hvar_eq
    · have hae_false : ∀ᵐ _ ∂Q, False := (hPois.ae_eq_top hA (top_unique (not_lt.mp hηA))).mp
          ((hCox.ae_lt_top hA (ae_directing_lt_top_of_lt_top Prod.fst hμA_lt)).mono
            fun _ h2 h1 ↦ (h1 ▸ h2).false)
      let := hCox.isProbabilityMeasure; exact absurd (ae_iff.mp hae_false) (by simp)
  · intro hind
    have hcov0 := (hind.comp ENNReal.measurable_toReal ENNReal.measurable_toReal).covariance_eq_zero
      (hCox.memLp_two_toReal_apply_of_gammaMeasure one_pos one_pos hΘ hA hμA_lt)
      (hCox.memLp_two_toReal_apply_of_gammaMeasure one_pos one_pos hΘ hB hμB_lt)
    change cov[fun ω ↦ (N ω A).toReal, fun ω ↦ (N ω B).toReal; Q] = 0 at hcov0
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hxA hxB ↦ not_le.mpr hxB.1 hxA.2
    have hΘ_Lp : MemLp Prod.fst 2 Q :=
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hΘ.aemeasurable).mp
        (hΘ.map_eq.symm ▸ TauCeti.Probability.memLp_id_gammaMeasure one_pos one_pos)
    have hae_one {S : Set ℝ} (hS : μ S = 1) : (fun ω ↦ (Λ ω S).toReal) =ᵐ[Q] Prod.fst := by
      have h1 := ae_directing_toReal_of_gammaMeasure hΘ μ S; rw [hS, ENNReal.toReal_one] at h1
      exact h1.mono fun _ hω ↦ by simpa only [Λ, Function.comp_apply, Λ₀, mul_one] using hω
    have hcov1 : cov[fun ω ↦ (N ω A).toReal, fun ω ↦ (N ω B).toReal; Q] = 1 := by
      rw [hCox.covariance_toReal_apply_of_disjoint hA hB hdisj
          (ae_directing_lt_top_of_lt_top _ hμA_lt) (ae_directing_lt_top_of_lt_top _ hμB_lt)
          (hΘ_Lp.ae_eq (hae_one hμA).symm) (hΘ_Lp.ae_eq (hae_one hμB).symm),
        TauCeti.covariance_congr_ae (hae_one hμA) (hae_one hμB), covariance_self hΘ_Lp.aemeasurable,
        ← variance_id_map hΘ.aemeasurable, hΘ.map_eq,
        TauCeti.Probability.variance_id_gammaMeasure one_pos one_pos]; norm_num
    linarith

/-- **Domain-authentic non-Poisson, non-completely-random Cox witness on `ℝ`:** a `Gamma(1, 1)`
Cox process `(N, Λ)` on `ℝ` such that `N` is neither a Poisson random measure for any intensity nor
a completely random measure. -/
theorem exists_isCoxProcess_not_poisson_not_completelyRandom_real :
    ∃ (Q : Measure (ℝ × Measure ℝ)) (N Λ : ℝ × Measure ℝ → Measure ℝ), IsCoxProcess Q N Λ ∧
      (∀ η : Measure ℝ, ¬ TauCeti.Probability.IsPoissonRandomMeasure Q N η) ∧
      ¬ IsCompletelyRandomMeasure Q N := by
  obtain ⟨Q, N, Λ, hCox, hnotPois, hnotIndep⟩ := exists_isCoxProcess_not_poisson_not_indepFun_real
  refine ⟨Q, N, Λ, hCox, hnotPois, fun hcrm ↦ hnotIndep ?_⟩
  exact hcrm.indepFun measurableSet_Icc measurableSet_Ioc
    (Set.disjoint_left.mpr fun _ hxA hxB ↦ not_le.mpr hxB.1 hxA.2)

/-- **Domain-authentic negative witness on `ℝ`:** a probability space and measurable random
measures `N, Λ'` on `ℝ` such that `¬ IsCoxProcess Q N Λ'`. -/
theorem exists_not_isCoxProcess_real :
    ∃ (Q : Measure (ℝ × Measure ℝ)) (N Λ' : ℝ × Measure ℝ → Measure ℝ),
      IsProbabilityMeasure Q ∧ Measurable N ∧ Measurable Λ' ∧ ¬ IsCoxProcess Q N Λ' := by
  obtain ⟨Q, N, _, hCox, hnotPois, _⟩ := exists_isCoxProcess_not_poisson_not_indepFun_real
  exact ⟨Q, N, fun _ ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 2),
    hCox.isProbabilityMeasure, hCox.measurable_left, measurable_const,
    fun h ↦ hnotPois _ (isCoxProcess_const_iff.mp h)⟩

end Witnesses

end ProbabilityTheory
