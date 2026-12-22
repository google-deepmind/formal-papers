module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteLowerBound
import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import PaperLib.Probability.Ergodic.ErgodicDecomposition

/-!
# Variational Principle for Topological Pressure and Equilibrium State Calculus

This module establishes the full discrete-time Walters variational principle for Bowen–Walters
topological pressure on compact nonempty Borel metric spaces (handling both finite and infinite
topological entropy), its ergodic restriction via Jacobs' ergodic disintegration, the calculus of
equilibrium states (`Dynamics.IsEquilibriumState`), and explicit separation witnesses on `Bool`,
under standard Lean axioms.

## Main declarations

- **Extended-real free energy**: `Dynamics.freeEnergy`, `Dynamics.freeEnergy_def`,
  `Dynamics.freeEnergy_ne_bot`, `Dynamics.freeEnergy_zero`, `Dynamics.freeEnergy_const`,
  `Dynamics.freeEnergy_add_const`, `Dynamics.freeEnergy_eq_coe_measureFreeEnergy`,
  `Dynamics.freeEnergy_of_kolmogorovSinaiEntropy_eq_top`, `Dynamics.freeEnergy_add_coboundary`,
  `Dynamics.freeEnergy_add_coboundary_of_bounded`.
- **Unconditional Goodwyn–Walters variational inequality and Walters variational principle**:
  `Dynamics.topologicalPressure_eq_top_of_coverEntropy_eq_top`,
  `Dynamics.freeEnergy_le_topologicalPressure`, `Dynamics.variationalPrinciple_topologicalPressure`,
  `Dynamics.variationalPrinciple_topologicalPressure_ergodic`.
- **Equilibrium state characterizations**:
  `Dynamics.isEquilibriumState_iff_freeEnergy_eq_topologicalPressure`,
  `Dynamics.isEquilibriumState_iff_freeEnergy_eq_iSup`,
  `Dynamics.isEquilibriumState_iff_forall_freeEnergy_le`,
  `Dynamics.isEquilibriumState_zero_iff`, `Dynamics.isEquilibriumState_add_const_iff`,
  `Dynamics.isEquilibriumState_add_coboundary_iff_of_bounded`,
  `Dynamics.isEquilibriumState_add_coboundary_iff`.
- **Witnesses**: `Dynamics.isEquilibriumState_id_bool_dirac_true`,
  `Dynamics.not_isEquilibriumState_id_bool_dirac_false`,
  `Dynamics.isEquilibriumState_id_bool_zero_dirac`.

## References

* Maria Carvalho, Sebastián A. Pérez, *A formula for the local metric pressure*,
  arXiv:1901.07198 (2019) (source licensed under CC BY 4.0).
-/

public section

open ENNReal EReal Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section Helpers

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ α : ℝ, (α : EReal) < a → (α : EReal) ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases b with
    | top => exact le_rfl
    | bot => exact absurd (h 0 (EReal.coe_lt_top 0)) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe s =>
      have h1 := h (s + 1) (EReal.coe_lt_top _)
      rw [EReal.coe_le_coe_iff] at h1
      linarith
  | coe r =>
    cases b with
    | top => exact le_top
    | bot =>
      exact False.elim ((not_le_of_gt (EReal.bot_lt_coe _))
        (h (r - 1) (EReal.coe_lt_coe_iff.mpr (by linarith))))
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := h (r - ε) (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [EReal.coe_le_coe_iff] at h1
      linarith

private lemma ereal_add_const_eq_add_const_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) = b + (c : EReal) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 := congrArg (· + ((-c : ℝ) : EReal)) h
  have hcancel : ∀ x : EReal, (x + (c : EReal)) + ((-c : ℝ) : EReal) = x := by
    intro x; induction x <;> [simp; (norm_cast; ring); simp]
  rwa [hcancel a, hcancel b] at h1

private lemma ereal_coe_sub_lt_of_coe_lt_add {r a : ℝ} {x : EReal}
    (h : (r : EReal) < x + (a : EReal)) : ((r - a : ℝ) : EReal) < x := by
  cases x with
  | bot =>
    rw [EReal.bot_add] at h
    exact absurd h (not_lt_of_gt (EReal.bot_lt_coe r))
  | top => exact EReal.coe_lt_top _
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
    exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma coe_le_coe_ennreal_ofReal (α : ℝ) :
    (α : EReal) ≤ ((ENNReal.ofReal α : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]
  exact le_max_left α 0

private lemma exists_abs_le_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {φ : X → ℝ} (hφ : Continuous φ) : ∃ M : ℝ, ∀ x : X, |φ x| ≤ M := by
  rcases isEmpty_or_nonempty X with hX | _
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hφ).isBounded
    exact ⟨M, fun x ↦ by
      simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (Set.mem_univ x))⟩

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : X → ℝ} (hφ : Continuous φ)
    {μ : Measure X} [IsFiniteMeasure μ] : Integrable φ μ := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuous hφ
  exact Integrable.of_bound hφ.measurable.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

end Helpers

/-! ### 1. Extended-Real Measure-Theoretic Free Energy -/

section FreeEnergy

/-- Extended-real measure-theoretic free energy
$F_\mu(f, \varphi) = h_\mu(f) + \int_X \varphi \, d\mu \in (-\infty, \infty]$
of a self-map $f : X \to X$ and potential $\varphi : X \to \mathbb{R}$ with respect to a
measure $\mu$. -/
@[expose] noncomputable def freeEnergy {X : Type*} [MeasurableSpace X]
    (f : X → X) (φ : X → ℝ) (μ : Measure X) : EReal :=
  (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal) + ((∫ x, φ x ∂μ : ℝ) : EReal)

/-- Definitional unfolding of `Dynamics.freeEnergy`. -/
lemma freeEnergy_def {X : Type*} [MeasurableSpace X]
    (f : X → X) (φ : X → ℝ) (μ : Measure X) :
    freeEnergy f φ μ =
      (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal) + ((∫ x, φ x ∂μ : ℝ) : EReal) := rfl

/-- `Dynamics.freeEnergy` never takes the value `⊥`. -/
theorem freeEnergy_ne_bot {X : Type*} [MeasurableSpace X]
    (f : X → X) (φ : X → ℝ) (μ : Measure X) :
    freeEnergy f φ μ ≠ ⊥ := by
  rw [freeEnergy_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨((EReal.bot_lt_coe 0).trans_le (EReal.coe_ennreal_nonneg _)).ne', EReal.coe_ne_bot _⟩

/-- At the zero potential, `Dynamics.freeEnergy` reduces to Kolmogorov–Sinai metric entropy. -/
@[simp, grind =]
theorem freeEnergy_zero {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X) :
    freeEnergy f 0 μ = (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal) := by
  simp [freeEnergy_def]

/-- On a probability space, `Dynamics.freeEnergy` of a constant potential `c` equals
`h_μ(f) + c`. -/
theorem freeEnergy_const {X : Type*} [MeasurableSpace X] (f : X → X) (c : ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    freeEnergy f (fun _ ↦ c) μ =
      (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal) + (c : EReal) := by
  rw [freeEnergy_def, integral_const, probReal_univ, one_smul]

/-- On a probability space, adding a constant `c` to an integrable potential shifts
`Dynamics.freeEnergy` by `c`. -/
theorem freeEnergy_add_const {X : Type*} [MeasurableSpace X] {f : X → X} {φ : X → ℝ}
    (c : ℝ) {μ : Measure X} [IsProbabilityMeasure μ] (hφ : Integrable φ μ) :
    freeEnergy f (fun x ↦ φ x + c) μ = freeEnergy f φ μ + (c : EReal) := by
  rw [freeEnergy_def, freeEnergy_def, integral_add hφ (integrable_const c), integral_const,
    probReal_univ, one_smul, EReal.coe_add, add_assoc]

/-- When `kolmogorovSinaiEntropy f μ ≠ ⊤`, `Dynamics.freeEnergy` agrees with the coercion of
`Dynamics.measureFreeEnergy` into `EReal`. -/
theorem freeEnergy_eq_coe_measureFreeEnergy {X : Type*} [MeasurableSpace X]
    {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (hfin : MeasureTheory.kolmogorovSinaiEntropy f μ ≠ ⊤) :
    freeEnergy f φ μ = (measureFreeEnergy f φ μ : EReal) := by
  have hks : (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal) =
      ((MeasureTheory.kolmogorovSinaiEntropy f μ).toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [freeEnergy_def, measureFreeEnergy_def, EReal.coe_add, hks]

/-- When `kolmogorovSinaiEntropy f μ = ⊤`, `Dynamics.freeEnergy` equals `⊤`. -/
theorem freeEnergy_of_kolmogorovSinaiEntropy_eq_top {X : Type*} [MeasurableSpace X]
    {f : X → X} {φ : X → ℝ} {μ : Measure X}
    (htop : MeasureTheory.kolmogorovSinaiEntropy f μ = ⊤) :
    freeEnergy f φ μ = ⊤ := by
  rw [freeEnergy_def, htop, EReal.coe_ennreal_top, EReal.top_add_coe]

/-- Adding an integrable coboundary `u ∘ f - u` preserves `Dynamics.freeEnergy` under a
measure-preserving map `f`. -/
theorem freeEnergy_add_coboundary {X : Type*} [MeasurableSpace X]
    {f : X → X} {φ u : X → ℝ} {μ : Measure X}
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) (hu : Integrable u μ) :
    freeEnergy f (fun x ↦ φ x + u (f x) - u x) μ = freeEnergy f φ μ := by
  have hu' : Integrable u (μ.map f) := by rwa [hf.map_eq]
  have huf : Integrable (fun x ↦ u (f x)) μ :=
    (integrable_map_measure hu'.aestronglyMeasurable hf.aemeasurable).mp hu'
  have hdiff : Integrable (fun x ↦ u (f x) - u x) μ := huf.sub hu
  have hint_eq : ∫ x, u (f x) ∂μ = ∫ x, u x ∂μ := by
    have h := integral_map hf.aemeasurable hu'.aestronglyMeasurable
    rw [hf.map_eq] at h
    exact h.symm
  have hint_sub : ∫ x, (u (f x) - u x) ∂μ = 0 := by
    rw [integral_sub huf hu, hint_eq]; exact sub_self _
  have hfun : (fun x ↦ φ x + u (f x) - u x) = fun x ↦ φ x + (u (f x) - u x) :=
    funext fun x ↦ add_sub_assoc _ _ _
  rw [freeEnergy_def, freeEnergy_def, hfun, integral_add hφ hdiff, hint_sub, add_zero]

/-- Adding a bounded measurable coboundary `u ∘ f - u` preserves `Dynamics.freeEnergy` under a
measure-preserving map `f` on a finite measure space. -/
theorem freeEnergy_add_coboundary_of_bounded {X : Type*} [MeasurableSpace X]
    {f : X → X} {φ u : X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) (hu : Measurable u)
    (hbdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    freeEnergy f (fun x ↦ φ x + u (f x) - u x) μ = freeEnergy f φ μ := by
  obtain ⟨C, hC⟩ := hbdd
  exact freeEnergy_add_coboundary hf hφ
    (Integrable.of_bound hu.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x))

private lemma freeEnergy_le_iSup_measurePreserving {X : Type*} [MeasurableSpace X]
    (f : X → X) (φ : X → ℝ) {ν : Measure X} (hprob : IsProbabilityMeasure ν)
    (hmp : MeasurePreserving f ν ν) :
    freeEnergy f φ ν ≤
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : MeasurePreserving f μ μ),
        freeEnergy f φ μ :=
  (le_iSup (fun _ : MeasurePreserving f ν ν ↦ freeEnergy f φ ν) hmp).trans
    ((le_iSup (fun _ : IsProbabilityMeasure ν ↦
      ⨆ (_ : MeasurePreserving f ν ν), freeEnergy f φ ν) hprob).trans
      (le_iSup (fun μ : Measure X ↦
        ⨆ (_ : IsProbabilityMeasure μ) (_ : MeasurePreserving f μ μ), freeEnergy f φ μ) ν))

private lemma freeEnergy_le_iSup_ergodic {X : Type*} [MeasurableSpace X]
    (f : X → X) (φ : X → ℝ) {ν : Measure X} (hprob : IsProbabilityMeasure ν)
    (herg : Ergodic f ν) :
    freeEnergy f φ ν ≤
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : Ergodic f μ),
        freeEnergy f φ μ :=
  (le_iSup (fun _ : Ergodic f ν ↦ freeEnergy f φ ν) herg).trans
    ((le_iSup (fun _ : IsProbabilityMeasure ν ↦
      ⨆ (_ : Ergodic f ν), freeEnergy f φ ν) hprob).trans
      (le_iSup (fun μ : Measure X ↦
        ⨆ (_ : IsProbabilityMeasure μ) (_ : Ergodic f μ), freeEnergy f φ μ) ν))

end FreeEnergy

/-! ### 2. Unconditional Goodwyn–Walters Inequality and Full Variational Principle -/

section VariationalPrinciple

/-- On a compact uniform space, if Bowen–Dinaburg topological entropy is `⊤`, then topological
pressure is `⊤` for every continuous potential `φ`. -/
theorem topologicalPressure_eq_top_of_coverEntropy_eq_top
    {X : Type*} [UniformSpace X] [CompactSpace X] {f : X → X} {φ : X → ℝ}
    (hφ : Continuous φ) (hent : coverEntropy f (Set.univ : Set X) = ⊤) :
    topologicalPressure f φ (Set.univ : Set X) = ⊤ := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuous hφ
  have hle := coverEntropy_sub_le_topologicalPressure (mapsTo_univ f _) (fun x _ ↦ hM x)
  rw [hent, EReal.top_sub_coe] at hle
  exact top_le_iff.mp hle

/-- **Goodwyn–Walters Dynamical Variational Inequality (Unconditional)**: for any continuous map
`f : X → X` and continuous potential `φ : X → ℝ` on a compact nonempty Borel metric space `X`,
every `f`-invariant Borel probability measure `μ` satisfies
`freeEnergy f φ μ ≤ topologicalPressure f φ Set.univ` (without assuming finite topological
entropy). -/
theorem freeEnergy_le_topologicalPressure
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ) :
    freeEnergy f φ μ ≤ topologicalPressure f φ (Set.univ : Set X) := by
  rcases eq_top_or_lt_top (coverEntropy f (Set.univ : Set X)) with hent_top | hent_lt
  · rw [topologicalPressure_eq_top_of_coverEntropy_eq_top hφ hent_top]
    exact le_top
  · have hupper := kolmogorovSinaiEntropy_add_integral_le_topologicalPressure hf hφ hent_lt hμ
    rw [freeEnergy_eq_coe_measureFreeEnergy hupper.1.ne]
    obtain ⟨M, hM⟩ := exists_abs_le_of_continuous hφ
    have hP_ne_bot := topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ f _)
      (fun x _ ↦ hM x)
    have hP_ne_top := topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _)
      hent_lt (fun x _ ↦ hM x)
    rw [← EReal.coe_toReal hP_ne_top hP_ne_bot, EReal.coe_le_coe_iff]
    exact hupper.2

/-- **Walters Variational Principle**: for any continuous self-map `f : X → X` and continuous
potential `φ : X → ℝ` on a compact nonempty Borel metric space `X`,
`topologicalPressure f φ Set.univ = ⨆ ν, freeEnergy f φ ν` over all `f`-invariant Borel
probability measures `ν` on `X` (without assuming finite topological entropy). -/
theorem variationalPrinciple_topologicalPressure
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ) :
    topologicalPressure f φ (Set.univ : Set X) =
      ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : MeasurePreserving f ν ν),
        freeEnergy f φ ν := by
  refine le_antisymm ?_
    (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hν ↦ freeEnergy_le_topologicalPressure hf hφ hν)
  rcases eq_top_or_lt_top (coverEntropy f (Set.univ : Set X)) with hent_top | hent_lt
  · rw [topologicalPressure_eq_top_of_coverEntropy_eq_top hφ hent_top]
    refine ereal_le_of_forall_coe_lt fun α _ ↦ ?_
    obtain ⟨M, hM⟩ := exists_abs_le_of_continuous hφ
    have hα_lt : ((α + M : ℝ) : EReal) < coverEntropy f (Set.univ : Set X) := by
      rw [hent_top]
      exact EReal.coe_lt_top _
    obtain ⟨ν, hprob, hmp, hent_ge⟩ :=
      exists_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy_metric hf hα_lt
    have hks_ge : ((α + M : ℝ) : EReal) ≤ (kolmogorovSinaiEntropy f ν : EReal) :=
      (coe_le_coe_ennreal_ofReal (α + M)).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hent_ge)
    have hint_ge : -M ≤ ∫ x, φ x ∂ν := by
      have hφ_int : Integrable φ ν := integrable_of_continuous_compact hφ
      have hle := integral_mono (integrable_const (-M)) hφ_int fun x ↦ (abs_le.mp (hM x)).1
      simpa using hle
    have hfe_ge : (α : EReal) ≤ freeEnergy f φ ν := by
      calc (α : EReal) = ((α + M + -M : ℝ) : EReal) := by ring_nf
        _ = ((α + M : ℝ) : EReal) + ((-M : ℝ) : EReal) := EReal.coe_add _ _
        _ ≤ (kolmogorovSinaiEntropy f ν : EReal) + ((∫ x, φ x ∂ν : ℝ) : EReal) :=
            add_le_add hks_ge (EReal.coe_le_coe_iff.mpr hint_ge)
        _ = freeEnergy f φ ν := rfl
    exact hfe_ge.trans (freeEnergy_le_iSup_measurePreserving f φ hprob hmp)
  · obtain ⟨M, hM⟩ := exists_abs_le_of_continuous hφ
    have hP_ne_bot := topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ f _)
      (fun x _ ↦ hM x)
    have hP_ne_top := topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _)
      hent_lt (fun x _ ↦ hM x)
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨ν, hprob, hmp, hfe_ge⟩ := exists_measurePreserving_freeEnergy_ge_sub hf hφ hent_lt hε
    have hks_lt : kolmogorovSinaiEntropy f ν < ⊤ :=
      (kolmogorovSinaiEntropy_add_integral_le_topologicalPressure hf hφ hent_lt hmp).1
    have hle : ((topologicalPressure f φ (Set.univ : Set X)).toReal - ε : ℝ) ≤
        measureFreeEnergy f φ ν := hfe_ge
    have hP_eq : topologicalPressure f φ (Set.univ : Set X) =
        (((topologicalPressure f φ (Set.univ : Set X)).toReal - ε : ℝ) : EReal) + (ε : EReal) := by
      rw [← EReal.coe_add, _root_.sub_add_cancel, EReal.coe_toReal hP_ne_top hP_ne_bot]
    calc topologicalPressure f φ (Set.univ : Set X)
        = (((topologicalPressure f φ (Set.univ : Set X)).toReal - ε : ℝ) : EReal) +
            (ε : EReal) := hP_eq
      _ ≤ freeEnergy f φ ν + (ε : EReal) := by
          refine add_le_add_left ?_ _
          simpa [freeEnergy_eq_coe_measureFreeEnergy hks_lt.ne] using EReal.coe_le_coe_iff.mpr hle
      _ ≤ (⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : MeasurePreserving f ν ν),
            freeEnergy f φ ν) + (ε : EReal) :=
          add_le_add_left (freeEnergy_le_iSup_measurePreserving f φ hprob hmp) _

private lemma exists_ergodic_freeEnergy_ge_of_measurePreserving
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} {φ : X → ℝ} (hφ : Continuous φ)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ)
    {r : ℝ} (hr : (r : EReal) < freeEnergy f φ μ) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ Ergodic f ν ∧ (r : EReal) ≤ freeEnergy f φ ν := by
  let I : ℝ := ∫ x, φ x ∂μ
  have hsub_lt : ((r - I : ℝ) : EReal) < (kolmogorovSinaiEntropy f μ : EReal) :=
    ereal_coe_sub_lt_of_coe_lt_add (by simpa [freeEnergy_def, I] using hr)
  have hex_part : ∃ P : Finpartition (Set.univ : Set X),
      (∀ A ∈ P.parts, MeasurableSet A) ∧ r - I < dynamicalPartitionEntropy f μ P := by
    by_cases hneg : r - I < 0
    · refine ⟨⊤, fun _ hA ↦ (Finset.mem_singleton.mp
          (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ, ?_⟩
      exact hneg.trans_le (dynamicalPartitionEntropy_nonneg f ⊤)
    · have hnn : 0 ≤ r - I := le_of_not_gt hneg
      have hof_lt : ENNReal.ofReal (r - I) < kolmogorovSinaiEntropy f μ := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hnn]
        exact hsub_lt
      rw [kolmogorovSinaiEntropy_def] at hof_lt
      obtain ⟨P, hP_lt⟩ := lt_iSup_iff.mp hof_lt
      obtain ⟨hP, hP_val⟩ := lt_iSup_iff.mp hP_lt
      refine ⟨P, hP, ?_⟩
      by_contra hle
      exact not_le_of_gt hP_val (ENNReal.ofReal_le_ofReal (not_lt.mp hle))
  obtain ⟨P, hP_meas, hP_gt⟩ := hex_part
  have hφ_int : Integrable φ μ := integrable_of_continuous_compact hφ
  have hce : μ[φ | MeasurableSpace.invariants f] =ᵐ[μ]
      fun ω ↦ ∫ y, φ y ∂(ProbabilityTheory.ergodicComponentKernel μ f ω) :=
    ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel f hφ_int
  have hφ_erg_int : Integrable
      (fun ω ↦ ∫ y, φ y ∂(ProbabilityTheory.ergodicComponentKernel μ f ω)) μ :=
    integrable_condExp.congr hce
  have hφ_erg_integral :
      ∫ ω, (∫ y, φ y ∂(ProbabilityTheory.ergodicComponentKernel μ f ω)) ∂μ = I := by
    rw [← integral_congr_ae hce, integral_condExp (MeasurableSpace.invariants_le f)]
  have hent_int : Integrable
      (fun ω ↦ dynamicalPartitionEntropy f (ProbabilityTheory.ergodicComponentKernel μ f ω) P)
      μ := integrable_dynamicalPartitionEntropy_ergodicComponent hμ hP_meas
  have hent_integral :
      ∫ ω, dynamicalPartitionEntropy f (ProbabilityTheory.ergodicComponentKernel μ f ω) P ∂μ =
        dynamicalPartitionEntropy f μ P :=
    (hμ.dynamicalPartitionEntropy_eq_integral_ergodicComponent hP_meas).symm
  let g : X → ℝ := fun ω ↦
    dynamicalPartitionEntropy f (ProbabilityTheory.ergodicComponentKernel μ f ω) P +
      ∫ y, φ y ∂(ProbabilityTheory.ergodicComponentKernel μ f ω)
  have hg_int : Integrable g μ := hent_int.add hφ_erg_int
  have hg_integral : r < ∫ ω, g ω ∂μ := by
    dsimp [g]
    rw [integral_add hent_int hφ_erg_int, hent_integral, hφ_erg_integral]
    linarith
  have hex_ω : ∃ ω : X,
      Ergodic f (ProbabilityTheory.ergodicComponentKernel μ f ω) ∧ r < g ω := by
    by_contra hnone
    push Not at hnone
    have hae : ∀ᵐ ω ∂μ, g ω ≤ r :=
      (ProbabilityTheory.ae_ergodic_ergodicComponentKernel hμ).mono fun ω hω ↦ hnone ω hω
    have hle := integral_mono_ae hg_int (integrable_const r) hae
    rw [integral_const, probReal_univ, one_smul] at hle
    exact not_le_of_gt hg_integral hle
  obtain ⟨ω₀, hω₀_erg, hω₀_gt⟩ := hex_ω
  let ν : Measure X := ProbabilityTheory.ergodicComponentKernel μ f ω₀
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hdyn_le : ((dynamicalPartitionEntropy f ν P : ℝ) : EReal) ≤
      (kolmogorovSinaiEntropy f ν : EReal) := by
    have h1 : ENNReal.ofReal (dynamicalPartitionEntropy f ν P) ≤ kolmogorovSinaiEntropy f ν := by
      rw [kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
        (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
        ENNReal.ofReal (dynamicalPartitionEntropy f ν P₁)) P hP_meas
    exact (coe_le_coe_ennreal_ofReal _).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1)
  refine ⟨ν, hν_prob, hω₀_erg, ?_⟩
  calc (r : EReal)
      ≤ ((g ω₀ : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hω₀_gt.le
    _ = ((dynamicalPartitionEntropy f ν P : ℝ) : EReal) + ((∫ y, φ y ∂ν : ℝ) : EReal) := by
        dsimp [g, ν]
    _ ≤ (kolmogorovSinaiEntropy f ν : EReal) + ((∫ y, φ y ∂ν : ℝ) : EReal) :=
        add_le_add_left hdyn_le _
    _ = freeEnergy f φ ν := rfl

/-- **Ergodic Walters Variational Principle**: for any continuous self-map `f : X → X` and
continuous potential `φ : X → ℝ` on a compact nonempty Borel metric space `X`,
`topologicalPressure f φ Set.univ = ⨆ ν, freeEnergy f φ ν` over all `f`-ergodic Borel
probability measures `ν` on `X` (without assuming finite topological entropy). -/
theorem variationalPrinciple_topologicalPressure_ergodic
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ) :
    topologicalPressure f φ (Set.univ : Set X) =
      ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : Ergodic f ν),
        freeEnergy f φ ν := by
  refine le_antisymm ?_
    (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hν ↦
      freeEnergy_le_topologicalPressure hf hφ hν.toMeasurePreserving)
  refine ereal_le_of_forall_coe_lt fun r hr ↦ ?_
  rw [variationalPrinciple_topologicalPressure hf hφ] at hr
  obtain ⟨μ, hlt1⟩ := lt_iSup_iff.mp hr
  obtain ⟨hprob, hlt2⟩ := lt_iSup_iff.mp hlt1
  obtain ⟨hmp, hlt3⟩ := lt_iSup_iff.mp hlt2
  obtain ⟨ν, hν_prob, hν_erg, hle⟩ :=
    exists_ergodic_freeEnergy_ge_of_measurePreserving hφ hmp hlt3
  exact hle.trans (freeEnergy_le_iSup_ergodic f φ hν_prob hν_erg)

end VariationalPrinciple

/-! ### 3. Equilibrium State Characterizations and Invariance Calculus -/

section EquilibriumStates

/-- On a compact nonempty Borel metric space with finite topological entropy, a measure `μ` is an
equilibrium state for continuous `(f, φ)` iff `μ` is an `f`-invariant probability measure achieving
`freeEnergy f φ μ = topologicalPressure f φ Set.univ`. -/
theorem isEquilibriumState_iff_freeEnergy_eq_topologicalPressure
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (hent : coverEntropy f (Set.univ : Set X) < ⊤) (μ : Measure X) :
    IsEquilibriumState f φ μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        freeEnergy f φ μ = topologicalPressure f φ (Set.univ : Set X) := by
  rw [isEquilibriumState_iff]
  constructor
  · rintro ⟨hprob, hmp, _, hfin, heq⟩
    exact ⟨hprob, hmp, (freeEnergy_eq_coe_measureFreeEnergy hfin).trans heq⟩
  · rintro ⟨hprob, hmp, heq⟩
    have hks_lt : kolmogorovSinaiEntropy f μ < ⊤ :=
      (kolmogorovSinaiEntropy_add_integral_le_topologicalPressure hf hφ hent hmp).1
    have hint : Integrable φ μ := integrable_of_continuous_compact hφ
    refine ⟨hprob, hmp, hint, hks_lt.ne, ?_⟩
    rw [← freeEnergy_eq_coe_measureFreeEnergy hks_lt.ne]
    exact heq

/-- On a compact nonempty Borel metric space with finite topological entropy, a measure `μ` is an
equilibrium state for continuous `(f, φ)` iff `μ` is an `f`-invariant probability measure maximizing
`freeEnergy f φ` over all `f`-invariant Borel probability measures. -/
theorem isEquilibriumState_iff_freeEnergy_eq_iSup
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (hent : coverEntropy f (Set.univ : Set X) < ⊤) (μ : Measure X) :
    IsEquilibriumState f φ μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        freeEnergy f φ μ =
          ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : MeasurePreserving f ν ν),
            freeEnergy f φ ν := by
  rw [isEquilibriumState_iff_freeEnergy_eq_topologicalPressure hf hφ hent μ,
    variationalPrinciple_topologicalPressure hf hφ]

/-- On a compact nonempty Borel metric space with finite topological entropy, a measure `μ` is an
equilibrium state for continuous `(f, φ)` iff `μ` is an `f`-invariant probability measure whose
free energy dominates `freeEnergy f φ ν` for every `f`-invariant Borel probability measure `ν`. -/
theorem isEquilibriumState_iff_forall_freeEnergy_le
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (hent : coverEntropy f (Set.univ : Set X) < ⊤) (μ : Measure X) :
    IsEquilibriumState f φ μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        ∀ (ν : Measure X), IsProbabilityMeasure ν → MeasurePreserving f ν ν →
          freeEnergy f φ ν ≤ freeEnergy f φ μ := by
  rw [isEquilibriumState_iff_freeEnergy_eq_iSup hf hφ hent μ]
  constructor
  · rintro ⟨hprob, hmp, heq⟩
    refine ⟨hprob, hmp, fun ν hν_prob hν_mp ↦ ?_⟩
    rw [heq]
    exact freeEnergy_le_iSup_measurePreserving f φ hν_prob hν_mp
  · rintro ⟨hprob, hmp, hmax⟩
    refine ⟨hprob, hmp, le_antisymm ?_ ?_⟩
    · exact freeEnergy_le_iSup_measurePreserving f φ hprob hmp
    · exact iSup_le fun ν ↦ iSup_le fun hν_prob ↦ iSup_le fun hν_mp ↦ hmax ν hν_prob hν_mp

/-- Zero-potential bridge: `μ` is an equilibrium state for `(f, 0)` iff `μ` is an `f`-invariant
probability measure of maximal finite Kolmogorov–Sinai entropy
`(kolmogorovSinaiEntropy f μ : EReal) = coverEntropy f Set.univ` with
`kolmogorovSinaiEntropy f μ ≠ ⊤`. -/
theorem isEquilibriumState_zero_iff {X : Type*} [UniformSpace X] [MeasurableSpace X]
    (f : X → X) (μ : Measure X) :
    IsEquilibriumState f 0 μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧
        (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal) = coverEntropy f (Set.univ : Set X) ∧
        MeasureTheory.kolmogorovSinaiEntropy f μ ≠ ⊤ := by
  rw [isEquilibriumState_iff]
  constructor
  · rintro ⟨hprob, hmp, _, hfin, heq⟩
    have hfe : ((measureFreeEnergy f 0 μ : ℝ) : EReal) =
        (kolmogorovSinaiEntropy f μ : EReal) := by
      rw [← freeEnergy_eq_coe_measureFreeEnergy hfin, freeEnergy_zero]
    rw [hfe, topologicalPressure_zero] at heq
    exact ⟨hprob, hmp, heq, hfin⟩
  · rintro ⟨hprob, hmp, heq, hfin⟩
    refine ⟨hprob, hmp, integrable_zero X ℝ μ, hfin, ?_⟩
    rw [← freeEnergy_eq_coe_measureFreeEnergy hfin, freeEnergy_zero, topologicalPressure_zero]
    exact heq

/-- Constant-shift invariance of equilibrium states: for every `c : ℝ`, `μ` is an equilibrium
state for `(f, φ + c)` iff `μ` is an equilibrium state for `(f, φ)`. -/
theorem isEquilibriumState_add_const_iff {X : Type*} [UniformSpace X] [MeasurableSpace X]
    (f : X → X) (φ : X → ℝ) (c : ℝ) (μ : Measure X) :
    IsEquilibriumState f (fun x ↦ φ x + c) μ ↔ IsEquilibriumState f φ μ := by
  rw [isEquilibriumState_iff, isEquilibriumState_iff]
  constructor
  · rintro ⟨hprob, hmp, hintc, hfin, heq⟩
    have hsub_eq : φ = fun x ↦ (φ x + c) - c := funext fun x ↦ by ring
    have hint : Integrable φ μ := hsub_eq ▸ hintc.sub (integrable_const c)
    refine ⟨hprob, hmp, hint, hfin, ?_⟩
    rw [← freeEnergy_eq_coe_measureFreeEnergy hfin, freeEnergy_add_const c hint,
      freeEnergy_eq_coe_measureFreeEnergy hfin, topologicalPressure_add_const] at heq
    exact (ereal_add_const_eq_add_const_iff c).mp heq
  · rintro ⟨hprob, hmp, hint, hfin, heq⟩
    refine ⟨hprob, hmp, hint.add (integrable_const c), hfin, ?_⟩
    rw [← freeEnergy_eq_coe_measureFreeEnergy hfin, freeEnergy_add_const c hint,
      freeEnergy_eq_coe_measureFreeEnergy hfin, topologicalPressure_add_const, heq]

/-- Bounded-coboundary invariance of equilibrium states: for any bounded measurable function
`u : X → ℝ`, `μ` is an equilibrium state for `(f, φ + u ∘ f - u)` iff `μ` is an equilibrium
state for `(f, φ)`. -/
theorem isEquilibriumState_add_coboundary_iff_of_bounded
    {X : Type*} [UniformSpace X] [MeasurableSpace X]
    {f : X → X} {φ u : X → ℝ} (hu : Measurable u) (hbdd : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (μ : Measure X) :
    IsEquilibriumState f (fun x ↦ φ x + u (f x) - u x) μ ↔ IsEquilibriumState f φ μ := by
  obtain ⟨C, hC⟩ := hbdd
  have hcob_int : ∀ {ν : Measure X}, IsProbabilityMeasure ν → MeasurePreserving f ν ν →
      Integrable (fun x ↦ u (f x) - u x) ν := fun {ν} _ hmp ↦ by
    have hu_int : Integrable u ν := Integrable.of_bound hu.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    have hu' : Integrable u (ν.map f) := by rwa [hmp.map_eq]
    have huf : Integrable (fun x ↦ u (f x)) ν :=
      (integrable_map_measure hu'.aestronglyMeasurable hmp.aemeasurable).mp hu'
    exact huf.sub hu_int
  have hfun_eq : (fun x ↦ φ x + u (f x) - u x) = fun x ↦ φ x + (u (f x) - u x) :=
    funext fun x ↦ add_sub_assoc _ _ _
  rw [isEquilibriumState_iff, isEquilibriumState_iff]
  constructor
  · rintro ⟨hprob, hmp, hintc, hfin, heq⟩
    have hdiff := hcob_int hprob hmp
    have hsub_eq : φ = fun x ↦ (φ x + u (f x) - u x) - (u (f x) - u x) :=
      funext fun x ↦ by ring
    have hint : Integrable φ μ := hsub_eq ▸ hintc.sub hdiff
    refine ⟨hprob, hmp, hint, hfin, ?_⟩
    rw [← freeEnergy_eq_coe_measureFreeEnergy hfin,
      freeEnergy_add_coboundary_of_bounded hmp hint hu ⟨C, hC⟩,
      freeEnergy_eq_coe_measureFreeEnergy hfin, topologicalPressure_add_coboundary Set.univ hC]
      at heq
    exact heq
  · rintro ⟨hprob, hmp, hint, hfin, heq⟩
    have hdiff := hcob_int hprob hmp
    refine ⟨hprob, hmp, ?_, hfin, ?_⟩
    · rw [hfun_eq]; exact hint.add hdiff
    · rw [← freeEnergy_eq_coe_measureFreeEnergy hfin,
        freeEnergy_add_coboundary_of_bounded hmp hint hu ⟨C, hC⟩,
        freeEnergy_eq_coe_measureFreeEnergy hfin, topologicalPressure_add_coboundary Set.univ hC]
      exact heq

/-- Continuous-coboundary invariance of equilibrium states on compact Borel uniform spaces: for
any continuous function `u : X → ℝ`, `μ` is an equilibrium state for `(f, φ + u ∘ f - u)` iff
`μ` is an equilibrium state for `(f, φ)`. -/
theorem isEquilibriumState_add_coboundary_iff
    {X : Type*} [UniformSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} {φ u : X → ℝ} (hu : Continuous u) (μ : Measure X) :
    IsEquilibriumState f (fun x ↦ φ x + u (f x) - u x) μ ↔ IsEquilibriumState f φ μ :=
  isEquilibriumState_add_coboundary_iff_of_bounded hu.measurable (exists_abs_le_of_continuous hu) μ

end EquilibriumStates

/-! ### 4. Nontrivial Separation Witnesses on `Bool` -/

section Witnesses

/-- On the two-point discrete uniform space `Bool` (`⊥ : UniformSpace Bool`), for the identity
map and `φ b := if b then 1 else 0`, the Dirac probability measure at `true` is an equilibrium
state. -/
theorem isEquilibriumState_id_bool_dirac_true :
    let _ : UniformSpace Bool := ⊥
    IsEquilibriumState (id : Bool → Bool) (fun b ↦ if b then (1 : ℝ) else 0)
      (Measure.dirac true) := by
  let _ : UniformSpace Bool := ⊥
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨inferInstance, MeasurePreserving.id _, integrable_dirac (by simp), ?_, ?_⟩
  · rw [kolmogorovSinaiEntropy_id]; exact zero_ne_top
  · rw [measureFreeEnergy_def, kolmogorovSinaiEntropy_id, ENNReal.toReal_zero, zero_add,
      integral_dirac φ true]
    simpa [φ] using topologicalPressure_id_bool_zero_lt_one.2.1.symm

/-- On the two-point discrete uniform space `Bool` (`⊥ : UniformSpace Bool`), for the identity
map and `φ b := if b then 1 else 0`, the Dirac probability measure at `false` is not an
equilibrium state. -/
theorem not_isEquilibriumState_id_bool_dirac_false :
    let _ : UniformSpace Bool := ⊥
    ¬ IsEquilibriumState (id : Bool → Bool) (fun b ↦ if b then (1 : ℝ) else 0)
        (Measure.dirac false) := by
  dsimp only
  let _ : UniformSpace Bool := ⊥
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  intro h
  rw [isEquilibriumState_iff] at h
  rcases h with ⟨_, _, _, _, heq⟩
  rw [measureFreeEnergy_def, kolmogorovSinaiEntropy_id, ENNReal.toReal_zero, zero_add,
    integral_dirac φ false, topologicalPressure_id_bool_zero_lt_one.2.1] at heq
  simp [φ] at heq

/-- On the two-point discrete uniform space `Bool` (`⊥ : UniformSpace Bool`), at the zero
potential every Dirac probability measure is an equilibrium state (measure of maximal entropy)
for `id`. -/
theorem isEquilibriumState_id_bool_zero_dirac (b : Bool) :
    let _ : UniformSpace Bool := ⊥
    IsEquilibriumState (id : Bool → Bool) 0 (Measure.dirac b) := by
  let _ : UniformSpace Bool := ⊥
  rw [isEquilibriumState_zero_iff]
  refine ⟨inferInstance, MeasurePreserving.id _, ?_, ?_⟩
  · rw [kolmogorovSinaiEntropy_id, EReal.coe_ennreal_zero,
      coverEntropy_id_of_totallyBounded Set.univ_nonempty (Set.toFinite Set.univ).totallyBounded]
  · rw [kolmogorovSinaiEntropy_id]; exact zero_ne_top

end Witnesses

end Dynamics
