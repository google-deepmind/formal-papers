/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Negentropy, Conditional Negentropy, Chain Rules, and Equidistribution

Discrete negentropy (redundancy against the uniform distribution) on finite nonempty alphabets for
measures, `PMF`s, random variables, conditional pairs, and indexed coordinate subsets, together
with uniform characterization, Kullback–Leibler and Pinsker bounds, chain rules and conditioning
superadditivity, conditional fiber Markov bounds, and quantitative quadratic equidistribution.

## Main declarations

- `InformationTheory.negentropyReal`, `InformationTheory.pmfNegentropyReal`,
  `InformationTheory.negentropyRVReal`, `InformationTheory.condNegentropyReal`,
  `InformationTheory.condNegentropyRVReal`, `InformationTheory.subsetNegentropyRVReal`.
- `InformationTheory.negentropyReal_nonneg`, `InformationTheory.negentropyReal_eq_zero_iff`,
  `InformationTheory.pmfNegentropyReal_nonneg`, `InformationTheory.pmfNegentropyReal_eq_zero_iff`,
  `InformationTheory.negentropyRVReal_nonneg`, `InformationTheory.condNegentropyReal_nonneg`,
  `InformationTheory.condNegentropyRVReal_nonneg`, `InformationTheory.negentropyRVReal_const`,
  `InformationTheory.negentropyRVReal_comp_equiv`,
  `InformationTheory.condNegentropyRVReal_comp_equiv_left`,
  `InformationTheory.condNegentropyRVReal_comp_equiv_right`.
- `InformationTheory.subsetNegentropyRVReal_empty`, `InformationTheory.subsetNegentropyRVReal_mono`,
  `InformationTheory.subsetNegentropyRVReal_supermodular`,
  `InformationTheory.sum_subsetNegentropyRVReal_le_biUnion`.
- `InformationTheory.pmfNegentropyReal_eq_toReal_klDiv_uniform`,
  `InformationTheory.negentropyReal_eq_toReal_klDiv_uniform`,
  `InformationTheory.tvDist_uniform_sq_le_two_mul_negentropyReal`,
  `InformationTheory.two_mul_sq_measureReal_singleton_sub_le_negentropyReal`.
- `InformationTheory.negentropyRVReal_prod_eq_add`,
  `InformationTheory.negentropyRVReal_le_condNegentropyRVReal`,
  `InformationTheory.negentropyRVReal_add_le_prod`,
  `InformationTheory.condNegentropyRVReal_prod_left`,
  `InformationTheory.condNegentropyRVReal_le_prod_right`,
  `InformationTheory.condNegentropyRVReal_eq_sum_cond`,
  `InformationTheory.mul_negentropyRVReal_cond_le_condNegentropyRVReal`.
- `InformationTheory.exists_pos_sq_sub_inv_card_le_of_negentropyReal_le`,
  `InformationTheory.exists_pos_sq_sub_inv_card_le_of_negentropyRVReal_le`.
- `InformationTheory.exists_pmf_bool_negentropy_zero_and_pos`,
  `InformationTheory.exists_bool_condNegentropyRVReal_zero_and_pos`,
  `InformationTheory.exists_fin_three_pmfNegentropyReal_strict_interior`,
  `InformationTheory.exists_fin_two_bool_subsetNegentropyRVReal_strict`,
  `InformationTheory.exists_fin_three_negentropyReal_not_small_equidist`.

## References

* Thomas Karam, *On the expressive power of mod-$p$ linear forms on the Boolean cube*,
  arXiv:2309.14229 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Negentropy definitions, nonnegativity, and uniform characterization -/

section DefinitionsAndBasicAPI

variable {D D' X X' Y Y' Ω : Type*}

/-- Real-valued discrete negentropy $J(\mu) = \log |D| - H_{\mathbb{R}}(\mu)$ of a measure $\mu$
on a finite measurable space $D$. -/
@[expose] def negentropyReal [Fintype D] [MeasurableSpace D] (μ : Measure D) : ℝ :=
  Real.log (Fintype.card D) - shannonEntropyReal μ

/-- Definitional unfolding of `negentropyReal`. -/
lemma negentropyReal_def [Fintype D] [MeasurableSpace D] (μ : Measure D) :
    negentropyReal μ = Real.log (Fintype.card D) - shannonEntropyReal μ := rfl

/-- Real-valued discrete negentropy of the zero measure equals $\log |D|$. -/
@[simp, grind =] theorem negentropyReal_zero [Fintype D] [MeasurableSpace D] :
    negentropyReal (0 : Measure D) = Real.log (Fintype.card D) := by
  simp [negentropyReal_def]

/-- Real-valued discrete negentropy of a Dirac point mass equals $\log |D|$. -/
@[simp, grind =] theorem negentropyReal_dirac [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (a : D) :
    negentropyReal (Measure.dirac a) = Real.log (Fintype.card D) := by
  simp [negentropyReal_def]

/-- Real-valued discrete negentropy of a probability measure is bounded above by $\log |D|$. -/
theorem negentropyReal_le_log_card [Fintype D] [MeasurableSpace D] (μ : Measure D)
    [IsProbabilityMeasure μ] : negentropyReal μ ≤ Real.log (Fintype.card D) := by
  rw [negentropyReal_def]
  linarith [shannonEntropyReal_nonneg μ]

/-- Real-valued discrete negentropy of a probability measure on a finite measurable singleton space
is nonnegative. -/
theorem negentropyReal_nonneg [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure D) [IsProbabilityMeasure μ] :
    0 ≤ negentropyReal μ :=
  sub_nonneg.mpr (shannonEntropyReal_le_log_card μ)

/-- Real-valued discrete negentropy is invariant under pushforward along a measurable
equivalence. -/
theorem negentropyReal_map_equiv [Fintype D] [Fintype D']
    [MeasurableSpace D] [MeasurableSpace D'] [MeasurableSingletonClass D']
    (e : D ≃ᵐ D') (μ : Measure D) :
    negentropyReal (μ.map e) = negentropyReal μ := by
  rw [negentropyReal_def, negentropyReal_def, shannonEntropyReal_map_equiv e μ,
    Fintype.card_congr e.toEquiv]

/-- Real-valued discrete negentropy $J(p) = \log |D| - H_{\mathbb{R}}(p)$ of a `PMF` on a
finite type $D$. -/
@[expose] def pmfNegentropyReal [Fintype D] (p : PMF D) : ℝ :=
  Real.log (Fintype.card D) - pmfShannonEntropyReal p

/-- Definitional unfolding of `pmfNegentropyReal`. -/
lemma pmfNegentropyReal_def [Fintype D] (p : PMF D) :
    pmfNegentropyReal p = Real.log (Fintype.card D) - pmfShannonEntropyReal p := rfl

/-- Real-valued negentropy of a Dirac `PMF.pure a` equals $\log |D|$. -/
@[simp, grind =] theorem pmfNegentropyReal_pure [Fintype D] (a : D) :
    pmfNegentropyReal (PMF.pure a) = Real.log (Fintype.card D) := by
  simp [pmfNegentropyReal_def]

/-- Real-valued negentropy of `PMF.uniformFintype D` vanishes. -/
@[simp, grind =] theorem pmfNegentropyReal_uniformFintype (D : Type*) [Fintype D] [Nonempty D] :
    pmfNegentropyReal (PMF.uniformFintype D) = 0 := by
  rw [pmfNegentropyReal_def, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, sub_self]

/-- Real-valued negentropy of a `PMF` on a finite type is at most $\log |D|$. -/
theorem pmfNegentropyReal_le_log_card [Fintype D] (p : PMF D) :
    pmfNegentropyReal p ≤ Real.log (Fintype.card D) := by
  rw [pmfNegentropyReal_def]
  linarith [pmfShannonEntropyReal_nonneg p]

/-- Real-valued negentropy of a `PMF` on a finite type is nonnegative. -/
theorem pmfNegentropyReal_nonneg [Fintype D] (p : PMF D) :
    0 ≤ pmfNegentropyReal p :=
  sub_nonneg.mpr (pmfShannonEntropyReal_le_log_card p)

/-- Real-valued negentropy of a `PMF` vanishes iff `p = PMF.uniformFintype D`. -/
@[simp, grind =] theorem pmfNegentropyReal_eq_zero_iff [Fintype D] [Nonempty D] (p : PMF D) :
    pmfNegentropyReal p = 0 ↔ p = PMF.uniformFintype D := by
  rw [pmfNegentropyReal_def, sub_eq_zero, eq_comm, pmfShannonEntropyReal_eq_log_card_iff]

/-- On a finite measurable singleton space, `negentropyReal p.toMeasure` agrees with
`pmfNegentropyReal p`. -/
@[simp] theorem negentropyReal_toMeasure [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (p : PMF D) :
    negentropyReal p.toMeasure = pmfNegentropyReal p := by
  rw [negentropyReal_def, pmfNegentropyReal_def, shannonEntropyReal_toMeasure]

/-- Real-valued negentropy of the uniform probability measure `(PMF.uniformFintype D).toMeasure`
vanishes. -/
theorem negentropyReal_uniformFintype (D : Type*) [Fintype D] [Nonempty D] [MeasurableSpace D]
    [MeasurableSingletonClass D] :
    negentropyReal (PMF.uniformFintype D).toMeasure = 0 := by
  simp

/-- Singleton-mass characterization of vanishing negentropy: `negentropyReal μ = 0` iff every
singleton has mass `(|D|)⁻¹`. -/
theorem negentropyReal_eq_zero_iff_apply [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure D) [IsProbabilityMeasure μ] :
    negentropyReal μ = 0 ↔ ∀ d : D, μ {d} = (Fintype.card D : ℝ≥0∞)⁻¹ := by
  rw [negentropyReal_def, sub_eq_zero, eq_comm, shannonEntropyReal_eq_log_card_iff]

/-- Uniform characterization of vanishing negentropy: `negentropyReal μ = 0` iff
`μ = (PMF.uniformFintype D).toMeasure`. -/
@[simp, grind =] theorem negentropyReal_eq_zero_iff [Fintype D] [Nonempty D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure D) [IsProbabilityMeasure μ] :
    negentropyReal μ = 0 ↔ μ = (PMF.uniformFintype D).toMeasure := by
  rw [← μ.toPMF_toMeasure, negentropyReal_toMeasure, pmfNegentropyReal_eq_zero_iff,
    PMF.toMeasure_inj]

/-- Real-valued random-variable negentropy $J_P(X) = J(X_\# P)$ of a map $X : \Omega \to D$
into a finite measurable space $D$ under a measure $P$ on $\Omega$. -/
@[expose] def negentropyRVReal [MeasurableSpace Ω] [Fintype D] [MeasurableSpace D]
    (X : Ω → D) (P : Measure Ω) : ℝ :=
  negentropyReal (P.map X)

/-- Definitional unfolding of `negentropyRVReal`. -/
lemma negentropyRVReal_def [MeasurableSpace Ω] [Fintype D] [MeasurableSpace D]
    (X : Ω → D) (P : Measure Ω) :
    negentropyRVReal X P = negentropyReal (P.map X) := rfl

/-- Real-valued negentropy of a constant random variable under a probability measure equals
$\log |D|$. -/
@[simp] theorem negentropyRVReal_const [MeasurableSpace Ω] [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (c : D) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    negentropyRVReal (fun _ : Ω ↦ c) P = Real.log (Fintype.card D) := by
  rw [negentropyRVReal_def, negentropyReal_def, ← shannonEntropyRVReal_def,
    shannonEntropyRVReal_const, sub_zero]

/-- Real-valued random-variable negentropy under a probability measure is nonnegative. -/
theorem negentropyRVReal_nonneg [MeasurableSpace Ω] [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (X : Ω → D) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ negentropyRVReal X P :=
  negentropyReal_nonneg (P.map X)

/-- Real-valued random-variable negentropy under a probability measure is at most $\log |D|$. -/
theorem negentropyRVReal_le_log_card [MeasurableSpace Ω] [Fintype D]
    [MeasurableSpace D] (X : Ω → D) (P : Measure Ω) [IsProbabilityMeasure P] :
    negentropyRVReal X P ≤ Real.log (Fintype.card D) :=
  negentropyReal_le_log_card (P.map X)

/-- Real-valued random-variable negentropy is invariant under post-composition by a measurable
equivalence. -/
theorem negentropyRVReal_comp_equiv [MeasurableSpace Ω] [Fintype D]
    [Fintype D'] [MeasurableSpace D] [MeasurableSpace D']
    [MeasurableSingletonClass D'] (e : D ≃ᵐ D') {U : Ω → D} {P : Measure Ω}
    (hU : AEMeasurable U P) :
    negentropyRVReal (e ∘ U) P = negentropyRVReal U P := by
  rw [negentropyRVReal_def, negentropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hU,
    negentropyReal_map_equiv]

/-- Pushforward characterization of vanishing random-variable negentropy. -/
theorem negentropyRVReal_eq_zero_iff [MeasurableSpace Ω] [Fintype D] [Nonempty D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (X : Ω → D) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    negentropyRVReal X P = 0 ↔ P.map X = (PMF.uniformFintype D).toMeasure :=
  negentropyReal_eq_zero_iff (P.map X)

/-- Event-probability characterization of vanishing random-variable negentropy. -/
theorem negentropyRVReal_eq_zero_iff_measureReal [MeasurableSpace Ω] [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] {X : Ω → D} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    negentropyRVReal X P = 0 ↔ ∀ d : D, P.real (X ⁻¹' {d}) = (Fintype.card D : ℝ)⁻¹ := by
  rw [negentropyRVReal_def, negentropyReal_eq_zero_iff_apply]
  refine forall_congr' fun d ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton d)]
  refine ⟨fun h ↦ by simp [Measure.real, h], fun h ↦ ?_⟩
  have hreal : (P (X ⁻¹' {d})).toReal = ((Fintype.card D : ℝ≥0∞)⁻¹).toReal := by
    simpa [Measure.real] using h
  have _ : Nonempty D := ⟨d⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (by simp)).1 hreal

/-- Conditional negentropy $J_{\mathrm{cond}}(\rho) = \log |X| - H_{\mathrm{cond}}(\rho)$ of a
measure $\rho$ on $X \times Y$. -/
@[expose] def condNegentropyReal [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] (ρ : Measure (X × Y)) : ℝ :=
  Real.log (Fintype.card X) - condEntropyReal ρ

/-- Definitional unfolding of `condNegentropyReal`. -/
lemma condNegentropyReal_def [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    condNegentropyReal ρ = Real.log (Fintype.card X) - condEntropyReal ρ := rfl

/-- Conditional negentropy of the zero measure on `X × Y` equals $\log |X|$. -/
@[simp, grind =] theorem condNegentropyReal_zero [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] :
    condNegentropyReal (0 : Measure (X × Y)) = Real.log (Fintype.card X) := by
  simp [condNegentropyReal_def]

/-- Conditional negentropy of a Dirac measure on `X × Y` equals $\log |X|$. -/
@[simp, grind =] theorem condNegentropyReal_dirac [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (z : X × Y) :
    condNegentropyReal (Measure.dirac z) = Real.log (Fintype.card X) := by
  simp [condNegentropyReal_def]

/-- Conditional negentropy of a product probability measure `μ.prod ν` equals `negentropyReal μ`. -/
@[simp, grind =] theorem condNegentropyReal_prod [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    condNegentropyReal (μ.prod ν) = negentropyReal μ := by
  rw [condNegentropyReal_def, condEntropyReal_prod, negentropyReal_def]

/-- Conditional negentropy of a probability measure on $X \times Y$ is nonnegative. -/
theorem condNegentropyReal_nonneg [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    0 ≤ condNegentropyReal ρ := by
  have hle : condEntropyReal ρ ≤ shannonEntropyReal ρ.fst := by
    have h := condEntropyRVReal_le_shannonEntropyRVReal
      (U := (Prod.fst : X × Y → X)) (V := (Prod.snd : X × Y → Y)) (P := ρ)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    simpa [condEntropyRVReal_def, shannonEntropyRVReal_def, Measure.fst] using h
  rw [condNegentropyReal_def]
  exact sub_nonneg.mpr (hle.trans (shannonEntropyReal_le_log_card ρ.fst))

/-- Conditional negentropy of a probability measure on $X \times Y$ is at most $\log |X|$. -/
theorem condNegentropyReal_le_log_card [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    condNegentropyReal ρ ≤ Real.log (Fintype.card X) := by
  rw [condNegentropyReal_def]
  linarith [condEntropyReal_nonneg ρ]

/-- Conditional random-variable negentropy
$J_P(U \mid V) = J_{\mathrm{cond}}((U, V)_\# P)$. -/
@[expose] def condNegentropyRVReal [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condNegentropyReal (P.map fun ω ↦ (U ω, V ω))

/-- Definitional unfolding of `condNegentropyRVReal`. -/
lemma condNegentropyRVReal_def [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condNegentropyRVReal U V P = condNegentropyReal (P.map fun ω ↦ (U ω, V ω)) := rfl

/-- Conditional negentropy of a constant random variable given `V` equals $\log |X|$. -/
@[simp] theorem condNegentropyRVReal_const_left [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (c : X) {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) :
    condNegentropyRVReal (fun _ : Ω ↦ c) V P = Real.log (Fintype.card X) := by
  rw [condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def,
    condEntropyRVReal_const_left c hV, sub_zero]

/-- Conditioning on a constant leaves random-variable negentropy unchanged. -/
@[simp] theorem condNegentropyRVReal_const_right [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} (c : Y) {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) :
    condNegentropyRVReal U (fun _ : Ω ↦ c) P = negentropyRVReal U P := by
  rw [condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def,
    condEntropyRVReal_const_right c hU, shannonEntropyRVReal_def, negentropyRVReal_def,
    negentropyReal_def]

/-- Conditional negentropy of a measurable function of the conditioning variable equals
$\log |X|$. -/
@[simp] theorem condNegentropyRVReal_comp_self [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {g : Y → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hg : Measurable g) (hV : AEMeasurable V P) :
    condNegentropyRVReal (g ∘ V) V P = Real.log (Fintype.card X) := by
  rw [condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def,
    condEntropyRVReal_comp_self hg hV, sub_zero]

/-- Conditional random-variable negentropy under a probability measure is nonnegative. -/
theorem condNegentropyRVReal_nonneg [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ condNegentropyRVReal U V P :=
  condNegentropyReal_nonneg _

/-- Conditional random-variable negentropy under a probability measure is at most $\log |X|$. -/
theorem condNegentropyRVReal_le_log_card [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] : condNegentropyRVReal U V P ≤ Real.log (Fintype.card X) :=
  condNegentropyReal_le_log_card _

/-- Conditional negentropy is invariant under measurable equivalences on the first variable. -/
theorem condNegentropyRVReal_comp_equiv_left [MeasurableSpace Ω] [Fintype X]
    [Fintype X'] [Fintype Y] [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] [MeasurableSingletonClass X'] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condNegentropyRVReal (e ∘ U) V P = condNegentropyRVReal U V P := by
  rw [condNegentropyRVReal_def, condNegentropyRVReal_def, condNegentropyReal_def,
    condNegentropyReal_def, ← condEntropyRVReal_def, ← condEntropyRVReal_def,
    condEntropyRVReal_comp_equiv_left e hU hV, Fintype.card_congr e.toEquiv]

/-- Conditional negentropy is invariant under measurable equivalences on the second variable. -/
theorem condNegentropyRVReal_comp_equiv_right [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Y'] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Y']
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y']
    (e : Y ≃ᵐ Y') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condNegentropyRVReal U (e ∘ V) P = condNegentropyRVReal U V P := by
  rw [condNegentropyRVReal_def, condNegentropyRVReal_def, condNegentropyReal_def,
    condNegentropyReal_def, ← condEntropyRVReal_def, ← condEntropyRVReal_def,
    condEntropyRVReal_comp_equiv_right e hU hV]

end DefinitionsAndBasicAPI

/-! ### 2. Subset negentropy, monotonicity, supermodularity, and superadditivity -/

section SubsetNegentropy

/-- Joint negentropy $J_P((U_i)_{i \in S})$ of a finite coordinate subset $S$ of random variables
$U_i : \Omega \to X_i$ into finite measurable spaces $X_i$. -/
@[expose] def subsetNegentropyRVReal {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) : ℝ := by
  classical exact Real.log (Fintype.card (∀ i : S, X i)) - subsetEntropyRVReal U P S

/-- Definitional unfolding of `subsetNegentropyRVReal`. -/
lemma subsetNegentropyRVReal_def {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    subsetNegentropyRVReal U P S =
      by classical exact Real.log (Fintype.card (∀ i : S, X i)) - subsetEntropyRVReal U P S :=
  rfl

/-- Additive decomposition of the uniform-capacity term: `subsetNegentropyRVReal U P S` equals
`(∑ i ∈ S, Real.log (Fintype.card (X i))) - subsetEntropyRVReal U P S`. -/
theorem subsetNegentropyRVReal_eq_sum_log_sub {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    subsetNegentropyRVReal U P S =
      (∑ i ∈ S, Real.log (Fintype.card (X i))) - subsetEntropyRVReal U P S := by
  classical
  rw [subsetNegentropyRVReal_def, Fintype.card_pi,
    Finset.prod_coe_sort S fun i ↦ Fintype.card (X i),
    Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- When `[DecidableEq I]` is in scope, `subsetNegentropyRVReal U P S` equals
`negentropyRVReal (fun ω (i : S) ↦ U i.1 ω) P`. -/
theorem subsetNegentropyRVReal_eq_negentropyRVReal {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    subsetNegentropyRVReal U P S = negentropyRVReal (fun ω (i : S) ↦ U i.val ω) P := by
  rw [subsetNegentropyRVReal_eq_sum_log_sub, negentropyRVReal_def, negentropyReal_def,
    ← shannonEntropyRVReal_def, ← subsetEntropyRVReal_eq_shannonEntropyRVReal,
    Fintype.card_pi, Finset.prod_coe_sort S fun i ↦ Fintype.card (X i),
    Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Subset negentropy of the empty coordinate subset vanishes under a probability measure. -/
@[simp, grind =] theorem subsetNegentropyRVReal_empty {Ω I : Type*} [MeasurableSpace Ω]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) [IsProbabilityMeasure P] :
    subsetNegentropyRVReal U P ∅ = 0 := by
  rw [subsetNegentropyRVReal_def, Fintype.card_unique]
  simp [subsetEntropyRVReal_empty]

/-- On a finite index type `I`, `subsetNegentropyRVReal U P Finset.univ` equals the joint
negentropy `negentropyRVReal (fun ω i ↦ U i ω) P` for a.e.-measurable coordinates `U i`. -/
@[simp, grind =] theorem subsetNegentropyRVReal_univ {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} (hU : ∀ i, AEMeasurable (U i) P) :
    subsetNegentropyRVReal U P Finset.univ = negentropyRVReal (fun ω i ↦ U i ω) P := by
  rw [subsetNegentropyRVReal_eq_sum_log_sub, subsetEntropyRVReal_univ hU,
    negentropyRVReal_def, negentropyReal_def, ← shannonEntropyRVReal_def,
    Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Subset negentropy is nonnegative under a probability measure. -/
theorem subsetNegentropyRVReal_nonneg {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Finset I) :
    0 ≤ subsetNegentropyRVReal U P S := by
  classical
  rw [subsetNegentropyRVReal_eq_negentropyRVReal]
  exact negentropyRVReal_nonneg _ _

/-- **Monotonicity of subset negentropy**: `S ⊆ T → J_P(U_S) ≤ J_P(U_T)`. -/
theorem subsetNegentropyRVReal_mono {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) {S T : Finset I} (hST : S ⊆ T) :
    subsetNegentropyRVReal U P S ≤ subsetNegentropyRVReal U P T := by
  classical
  have hsub := (isPolymatroidRank_subsetEntropyRVReal hU).submodular S (T \ S)
  rw [Finset.union_sdiff_of_subset hST, Finset.inter_sdiff_self S T,
    subsetEntropyRVReal_empty, add_zero] at hsub
  have hnn : 0 ≤ subsetNegentropyRVReal U P (T \ S) := subsetNegentropyRVReal_nonneg U P (T \ S)
  rw [subsetNegentropyRVReal_eq_sum_log_sub] at hnn
  rw [subsetNegentropyRVReal_eq_sum_log_sub, subsetNegentropyRVReal_eq_sum_log_sub,
    ← Finset.sum_sdiff hST]
  linarith

/-- **Supermodularity of subset negentropy**:
`J_P(U_S) + J_P(U_T) ≤ J_P(U_{S ∪ T}) + J_P(U_{S ∩ T})`. -/
theorem subsetNegentropyRVReal_supermodular {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (S T : Finset I) :
    subsetNegentropyRVReal U P S + subsetNegentropyRVReal U P T ≤
      subsetNegentropyRVReal U P (S ∪ T) + subsetNegentropyRVReal U P (S ∩ T) := by
  have hsub := (isPolymatroidRank_subsetEntropyRVReal hU).submodular S T
  have hmod := Finset.sum_union_inter (s₁ := S) (s₂ := T)
    (f := fun i ↦ Real.log (Fintype.card (X i)))
  simp_rw [subsetNegentropyRVReal_eq_sum_log_sub]
  linarith

/-- **Pairwise-disjoint superadditivity of subset negentropy**: for any pairwise disjoint finite
family `(A j)_{j ∈ J}` of coordinate subsets, `∑ j ∈ J, J_P(U_{A j}) ≤ J_P(U_{⋃_{j ∈ J} A j})`. -/
theorem sum_subsetNegentropyRVReal_le_biUnion {Ω I ι : Type*} [MeasurableSpace Ω]
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (J : Finset ι) (A : ι → Finset I)
    (hdisj : (J : Set ι).PairwiseDisjoint A) :
    ∑ j ∈ J, subsetNegentropyRVReal U P (A j) ≤ subsetNegentropyRVReal U P (J.biUnion A) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | @insert j J hj ih =>
    have hdisj' : (J : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert j J))
    have hdj : Disjoint (A j) (J.biUnion A) := Finset.disjoint_left.mpr fun x hxj hxJ ↦ by
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hxJ
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self j J))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk)) (ne_of_mem_of_not_mem hk hj).symm)
        hxj hxk
    have hsup := subsetNegentropyRVReal_supermodular hU (A j) (J.biUnion A)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdj, subsetNegentropyRVReal_empty, add_zero,
      ← Finset.biUnion_insert] at hsup
    rw [Finset.sum_insert hj]
    linarith [ih hdisj']

end SubsetNegentropy

/-! ### 3. Kullback–Leibler representation and Pinsker inequalities -/

section KLAndPinsker

private lemma sum_measureReal_singleton_eq_one_local {D : Type*} [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure D) [IsProbabilityMeasure μ] :
    ∑ d : D, μ.real {d} = 1 := by
  have h : (Finset.univ : Finset D).sum (fun d ↦ μ {d}) = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _, h, ENNReal.toReal_one]

variable {D : Type*} [Fintype D] [Nonempty D] [MeasurableSpace D] [MeasurableSingletonClass D]

/-- Extended relative entropy of a probability measure $\mu$ on $D$ against the uniform
distribution equals `ENNReal.ofReal (negentropyReal μ)`. -/
theorem klDiv_uniform_eq_ofReal_negentropyReal (μ : Measure D) [IsProbabilityMeasure μ] :
    klDiv μ (PMF.uniformFintype D).toMeasure = ENNReal.ofReal (negentropyReal μ) := by
  let u : Measure D := (PMF.uniformFintype D).toMeasure
  have hu : ∀ d : D, u {d} ≠ 0 := fun d ↦ by
    rw [PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d), PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hu]
  congr 1
  rw [probReal_univ, probReal_univ, add_sub_cancel_right, negentropyReal_def,
    shannonEntropyReal_def]
  have hterm : ∀ d : D, μ.real {d} * Real.log (μ.real {d} / u.real {d}) =
      μ.real {d} * Real.log (Fintype.card D) - Real.negMulLog (μ.real {d}) := fun d ↦ by
    have hu_real : u.real {d} = (Fintype.card D : ℝ)⁻¹ := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d),
        PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hu_real, div_inv_eq_mul]
    rcases eq_or_ne (μ.real {d}) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_mul hne (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.negMulLog]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_measureReal_singleton_eq_one_local μ, one_mul]

/-- Real-valued discrete negentropy of a probability measure $\mu$ equals the real relative entropy
against `(PMF.uniformFintype D).toMeasure`. -/
theorem negentropyReal_eq_toReal_klDiv_uniform (μ : Measure D) [IsProbabilityMeasure μ] :
    negentropyReal μ = (klDiv μ (PMF.uniformFintype D).toMeasure).toReal := by
  rw [klDiv_uniform_eq_ofReal_negentropyReal, ENNReal.toReal_ofReal (negentropyReal_nonneg μ)]

/-- Real-valued discrete negentropy of a `PMF` equals the real relative entropy against
`(PMF.uniformFintype D).toMeasure`. -/
theorem pmfNegentropyReal_eq_toReal_klDiv_uniform (p : PMF D) :
    pmfNegentropyReal p = (klDiv p.toMeasure (PMF.uniformFintype D).toMeasure).toReal := by
  rw [← negentropyReal_toMeasure, negentropyReal_eq_toReal_klDiv_uniform]

/-- `klFun`-sum representation of negentropy:
`negentropyReal μ = (Fintype.card D : ℝ)⁻¹ * ∑ d : D, klFun ((Fintype.card D : ℝ) * μ.real {d})`. -/
theorem negentropyReal_eq_sum_klFun (μ : Measure D) [IsProbabilityMeasure μ] :
    negentropyReal μ =
      (Fintype.card D : ℝ)⁻¹ * ∑ d : D, klFun ((Fintype.card D : ℝ) * μ.real {d}) := by
  have hn_pos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card D : ℝ) ≠ 0 := hn_pos.ne'
  have hterm : ∀ d : D, klFun ((Fintype.card D : ℝ) * μ.real {d}) =
      (Fintype.card D : ℝ) * (μ.real {d} * Real.log (Fintype.card D) -
        Real.negMulLog (μ.real {d})) + 1 - (Fintype.card D : ℝ) * μ.real {d} := fun d ↦ by
    rw [klFun_apply]
    rcases eq_or_ne (μ.real {d}) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_mul hn_ne hne, Real.negMulLog]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_measureReal_singleton_eq_one_local μ, mul_one, one_mul, negentropyReal_def,
    shannonEntropyReal_def]
  field_simp [hn_ne]
  ring

/-- **Pinsker's total-variation inequality for negentropy**:
`(MeasureTheory.tvDist μ (PMF.uniformFintype D).toMeasure) ^ 2 ≤ 2 * negentropyReal μ`. -/
theorem tvDist_uniform_sq_le_two_mul_negentropyReal (μ : Measure D) [IsProbabilityMeasure μ] :
    (MeasureTheory.tvDist μ (PMF.uniformFintype D).toMeasure) ^ 2 ≤ 2 * negentropyReal μ := by
  have hkl := TauCeti.etvDist_sq_le_two_mul_klDiv
    (μ := μ) (ν := (PMF.uniformFintype D).toMeasure)
  have hne_top : 2 * klDiv μ (PMF.uniformFintype D).toMeasure ≠ ∞ := by
    rw [klDiv_uniform_eq_ofReal_negentropyReal]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono hne_top hkl
  rw [ENNReal.toReal_pow, ← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ← negentropyReal_eq_toReal_klDiv_uniform] at hr
  exact hr

/-- **Singleton Pinsker bound for negentropy**: for every atom $d \in D$,
`2 * (μ.real {d} - (Fintype.card D : ℝ)⁻¹) ^ 2 ≤ negentropyReal μ`. -/
theorem two_mul_sq_measureReal_singleton_sub_le_negentropyReal (μ : Measure D)
    [IsProbabilityMeasure μ] (d : D) :
    2 * (μ.real {d} - (Fintype.card D : ℝ)⁻¹) ^ 2 ≤ negentropyReal μ := by
  have hp := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := μ) (ν := (PMF.uniformFintype D).toMeasure) (measurableSet_singleton d)
  have hnu : ((PMF.uniformFintype D).toMeasure).real {d} = (Fintype.card D : ℝ)⁻¹ := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hnu, klDiv_uniform_eq_ofReal_negentropyReal,
    ENNReal.ofReal_le_ofReal_iff (negentropyReal_nonneg μ)] at hp
  exact hp

end KLAndPinsker

/-! ### 4. Chain rules, conditioning superadditivity, and Markov fiber inequalities -/

private lemma cond_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s t : Set Ω}
    (hst : s =ᵐ[P] t) : P[|s] = P[|t] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hst,
    Measure.restrict_congr_set hst]

private lemma ae_eq_set_preimage {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V V' : Ω → Y}
    (hVV' : V =ᵐ[P] V') (y : Y) : V ⁻¹' {y} =ᵐ[P] V' ⁻¹' {y} :=
  hVV'.mono fun ω hω ↦ ⟨fun h ↦ by simpa [hω] using h, fun h ↦ by simpa [hω] using h⟩

section ChainRulesAndConditioning

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Binary chain rule for negentropy** conditioning on the second variable:
`J(U, V) = J(V) + J(U | V)`. -/
theorem negentropyRVReal_prod_eq_add [Nonempty X] [Nonempty Y] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    negentropyRVReal (fun ω ↦ (U ω, V ω)) P =
      negentropyRVReal V P + condNegentropyRVReal U V P := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [negentropyRVReal_def, negentropyReal_def, Fintype.card_prod, Nat.cast_mul,
    Real.log_mul hX hY, ← shannonEntropyRVReal_def, shannonEntropyRVReal_prod_eq_right hU hV,
    negentropyRVReal_def, negentropyReal_def, ← shannonEntropyRVReal_def,
    condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def]
  ring

/-- **Binary chain rule for negentropy** conditioning on the first variable:
`J(U, V) = J(U) + J(V | U)`. -/
theorem negentropyRVReal_prod_eq_add_left [Nonempty X] [Nonempty Y] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    negentropyRVReal (fun ω ↦ (U ω, V ω)) P =
      negentropyRVReal U P + condNegentropyRVReal V U P := by
  have hswap : negentropyRVReal (fun ω ↦ (V ω, U ω)) P =
      negentropyRVReal (fun ω ↦ (U ω, V ω)) P := by
    change negentropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, V ω)) P = _
    exact negentropyRVReal_comp_equiv MeasurableEquiv.prodComm (hU.prodMk hV)
  rw [← hswap, negentropyRVReal_prod_eq_add hV hU]

/-- **Conditioning increases negentropy**: `J(U) ≤ J(U | V)`. -/
theorem negentropyRVReal_le_condNegentropyRVReal {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    negentropyRVReal U P ≤ condNegentropyRVReal U V P := by
  rw [negentropyRVReal_def, negentropyReal_def, ← shannonEntropyRVReal_def,
    condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def]
  linarith [condEntropyRVReal_le_shannonEntropyRVReal hU hV]

/-- **Superadditivity of joint negentropy**: `J(U) + J(V) ≤ J(U, V)`. -/
theorem negentropyRVReal_add_le_prod [Nonempty X] [Nonempty Y] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    negentropyRVReal U P + negentropyRVReal V P ≤ negentropyRVReal (fun ω ↦ (U ω, V ω)) P := by
  linarith [negentropyRVReal_prod_eq_add hU hV, negentropyRVReal_le_condNegentropyRVReal hU hV]

/-- **Conditional chain rule for negentropy** of a pair given $W$:
`J((U, V) | W) = J(V | W) + J(U | (V, W))`. -/
theorem condNegentropyRVReal_prod_left [Nonempty X] [Nonempty Y] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condNegentropyRVReal (fun ω ↦ (U ω, V ω)) W P =
      condNegentropyRVReal V W P + condNegentropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [condNegentropyRVReal_def, condNegentropyReal_def, Fintype.card_prod, Nat.cast_mul,
    Real.log_mul hX hY, ← condEntropyRVReal_def, condEntropyRVReal_prod_left hU hV hW,
    condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def,
    condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def]
  ring

/-- **Additional conditioning cannot decrease conditional negentropy**:
`J(U | W) ≤ J(U | (V, W))`. -/
theorem condNegentropyRVReal_le_prod_right [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condNegentropyRVReal U W P ≤ condNegentropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
  rw [condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def,
    condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def]
  linarith [condEntropyRVReal_prod_right_le hU hV hW]

/-- **Conditional data processing for negentropy**: `J(U | (h ∘ V)) ≤ J(U | V)`. -/
theorem condNegentropyRVReal_comp_right_le [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {h : Y → Z} (hh : Measurable h) :
    condNegentropyRVReal U (h ∘ V) P ≤ condNegentropyRVReal U V P := by
  rw [condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def,
    condNegentropyRVReal_def, condNegentropyReal_def, ← condEntropyRVReal_def]
  linarith [condEntropyRVReal_le_comp_right hU hV hh]

/-- **Fiber conditional decomposition of conditional negentropy**:
`J_P(U | V) = ∑ y : Y, P.real (V ⁻¹' {y}) * J_{P[| V ⁻¹' {y}]}(U)`. -/
theorem condNegentropyRVReal_eq_sum_cond {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condNegentropyRVReal U V P =
      ∑ y : Y, P.real (V ⁻¹' {y}) * negentropyRVReal U (P[| V ⁻¹' {y}]) := by
  let U' : Ω → X := hU.mk U
  let V' : Ω → Y := hV.mk V
  have hU'_m : Measurable U' := hU.measurable_mk
  have hV'_m : Measurable V' := hV.measurable_mk
  have hUU' : U =ᵐ[P] U' := hU.ae_eq_mk
  have hVV' : V =ᵐ[P] V' := hV.ae_eq_mk
  have hmap_pair : (P.map fun ω ↦ (U ω, V ω)) = P.map fun ω ↦ (U' ω, V' ω) :=
    Measure.map_congr (hUU'.prodMk hVV')
  have hterm_eq : ∀ y : Y, P.real (V ⁻¹' {y}) * negentropyRVReal U (P[| V ⁻¹' {y}]) =
      P.real (V' ⁻¹' {y}) * negentropyRVReal U' (P[| V' ⁻¹' {y}]) := fun y ↦ by
    have hset := ae_eq_set_preimage hVV' y
    have hmeas : P.real (V ⁻¹' {y}) = P.real (V' ⁻¹' {y}) := by
      simp [Measure.real, measure_congr hset]
    have hcond : P[| V ⁻¹' {y}] = P[| V' ⁻¹' {y}] := cond_eq_of_ae_eq hset
    have hmap : (P[| V' ⁻¹' {y}]).map U = (P[| V' ⁻¹' {y}]).map U' :=
      Measure.map_congr (cond_absolutelyContinuous.ae_le hUU')
    rw [hmeas, hcond, negentropyRVReal_def, negentropyRVReal_def, hmap]
  simp_rw [hterm_eq]
  rw [condNegentropyRVReal_def, hmap_pair, condNegentropyReal_def, condEntropyReal_def]
  set ρ : Measure (X × Y) := P.map fun ω ↦ (U' ω, V' ω)
  have hρ_snd : ∀ y : Y, ρ.snd.real {y} = P.real (V' ⁻¹' {y}) := fun y ↦ by
    rw [Measure.snd_map_prodMk hU'_m hV'_m, Measure.real,
      Measure.map_apply hV'_m (measurableSet_singleton y), Measure.real]
  have hρ_pair : ∀ (x : X) (y : Y), ρ.real {(x, y)} = P.real (U' ⁻¹' {x} ∩ V' ⁻¹' {y}) :=
    fun x y ↦ by
      rw [Measure.real, Measure.map_apply (hU'_m.prodMk hV'_m) (measurableSet_singleton (x, y)),
        ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
  have hsum_V : ∑ y : Y, P.real (V' ⁻¹' {y}) = 1 := by
    have h := sum_measureReal_singleton_eq_one_local (P.map V')
    refine Eq.trans (Finset.sum_congr rfl fun y _ ↦ ?_) h
    symm
    rw [Measure.real, Measure.map_apply hV'_m (measurableSet_singleton y), Measure.real]
  have hfiber : ∀ y : Y,
      P.real (V' ⁻¹' {y}) * negentropyRVReal U' (P[| V' ⁻¹' {y}]) =
        P.real (V' ⁻¹' {y}) * Real.log (Fintype.card X) -
          ∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) := fun y ↦ by
    rw [negentropyRVReal_def, negentropyReal_def, mul_sub, shannonEntropyReal_def]
    congr 1
    by_cases hy : P (V' ⁻¹' {y}) = 0
    · have hy_real : P.real (V' ⁻¹' {y}) = 0 := by simp [Measure.real, hy]
      have hρy : ρ.snd.real {y} = 0 := by rw [hρ_snd y, hy_real]
      have hzero : ∀ x : X, ρ.real {(x, y)} = 0 := fun x ↦ by
        rw [hρ_pair x y]
        exact le_antisymm
          ((measureReal_mono Set.inter_subset_right).trans_eq hy_real) measureReal_nonneg
      simp [hy_real, hzero]
    · have hy_pos : 0 < P.real (V' ⁻¹' {y}) := ENNReal.toReal_pos hy (measure_ne_top P _)
      have hmV : MeasurableSet (V' ⁻¹' {y}) := hV'_m (measurableSet_singleton y)
      have hcond_sing : ∀ x : X, ((P[| V' ⁻¹' {y}]).map U').real {x} =
          ρ.real {(x, y)} / P.real (V' ⁻¹' {y}) := fun x ↦ by
        rw [Measure.real, Measure.map_apply hU'_m (measurableSet_singleton x),
          ProbabilityTheory.cond_apply hmV P (U' ⁻¹' {x}), ENNReal.toReal_mul,
          ENNReal.toReal_inv, Set.inter_comm, ← Measure.real, ← Measure.real, ← hρ_pair x y,
          div_eq_mul_inv, mul_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hcond_sing x, hρ_snd y]
      rcases eq_or_ne (ρ.real {(x, y)}) 0 with hxy0 | hxy_ne
      · simp [hxy0]
      · rw [Real.negMulLog, Real.log_div hxy_ne hy_pos.ne', Real.log_div hy_pos.ne' hxy_ne]
        have hy_ne : P.real (V' ⁻¹' {y}) ≠ 0 := hy_pos.ne'
        field_simp [hy_ne]
        ring
  simp_rw [hfiber, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_V, one_mul]

/-- **Conditional Markov inequality for negentropy**: for every conditioning value `y : Y`,
`P.real (V ⁻¹' {y}) * J_{P[| V ⁻¹' {y}]}(U) ≤ J_P(U | V)`. -/
theorem mul_negentropyRVReal_cond_le_condNegentropyRVReal {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (y : Y) :
    P.real (V ⁻¹' {y}) * negentropyRVReal U (P[| V ⁻¹' {y}]) ≤ condNegentropyRVReal U V P := by
  rw [condNegentropyRVReal_eq_sum_cond hU hV]
  refine Finset.single_le_sum (f := fun y' ↦ P.real (V ⁻¹' {y'}) *
    negentropyRVReal U (P[| V ⁻¹' {y'}])) (fun y' _ ↦ ?_) (Finset.mem_univ y)
  by_cases hy' : P (V ⁻¹' {y'}) = 0
  · simp [Measure.real, hy']
  · have _ : IsProbabilityMeasure (P[| V ⁻¹' {y'}]) :=
      ProbabilityTheory.cond_isProbabilityMeasure hy'
    exact mul_nonneg measureReal_nonneg (negentropyRVReal_nonneg U (P[| V ⁻¹' {y'}]))

end ChainRulesAndConditioning

/-! ### 5. Quantitative quadratic equidistribution under small negentropy -/

section QuadraticEquidistribution

private lemma sq_sub_one_div_four_le_klFun {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 2) :
    (u - 1) ^ 2 / 4 ≤ klFun u := by
  let g : ℝ → ℝ := fun t ↦ klFun t - (t - 1) ^ 2 / 4
  let g' : ℝ → ℝ := fun t ↦ Real.log t - (t - 1) / 2
  suffices h : 0 ≤ g u from sub_nonneg.mp h
  rcases hu.1.eq_or_lt with rfl | hu_pos
  · norm_num [g, klFun_zero]
  have hdg : ∀ t : ℝ, t ≠ 0 → HasDerivAt g (g' t) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 / 4) ((t - 1) / 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
        ((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2
      simpa using (h1.div_const (4 : ℝ)).congr_deriv (by ring)
    exact (hasDerivAt_klFun ht).sub hsq
  have hdg' : ∀ t : ℝ, t ≠ 0 → HasDerivAt g' (t⁻¹ - 1 / 2) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - 1) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).div_const (2 : ℝ)
    exact (Real.hasDerivAt_log ht).sub hlin
  have hg_cont : ContinuousOn g (Set.Ioc 0 2) := fun t ht ↦
    (hdg t ht.1.ne').continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Ioc 0 2) := fun t ht ↦
    (hdg' t ht.1.ne').continuousAt.continuousWithinAt
  have hg'_mono : MonotoneOn g' (Set.Ioc 0 2) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 2) hg'_cont
      (fun t ht ↦ (hdg' t (by
        rw [interior_Ioc] at ht; exact ht.1.ne')).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ioc] at ht
        rw [(hdg' t ht.1.ne').deriv]
        have hle : (1 : ℝ) / 2 ≤ t⁻¹ := by
          rw [one_div, inv_le_inv₀ (by norm_num) ht.1]; exact ht.2.le
        linarith
  have hg'1 : g' 1 = 0 := by norm_num [g']
  have hg1 : g 1 = 0 := by norm_num [g, klFun_one]
  rcases le_total u 1 with hu1 | h1u
  · have hg_anti : AntitoneOn g (Set.Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (hg_cont.mono (Set.Ioc_subset_Ioc_right (by norm_num)))
        (fun t ht ↦ (hdg t (by
          rw [interior_Ioc] at ht; exact ht.1.ne')).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Ioc] at ht
          rw [(hdg t ht.1.ne').deriv, ← hg'1]
          exact hg'_mono ⟨ht.1, ht.2.le.trans (by norm_num)⟩ ⟨zero_lt_one, by norm_num⟩ ht.2.le
    exact hg1 ▸ hg_anti ⟨hu_pos, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
  · have hg_mono : MonotoneOn g (Set.Icc 1 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
        (hg_cont.mono (fun _ ht ↦ ⟨zero_lt_one.trans_le ht.1, ht.2⟩))
        (fun t ht ↦ (hdg t (by
          rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hdg t (by linarith [ht.1])).deriv, ← hg'1]
          exact hg'_mono ⟨zero_lt_one, by norm_num⟩ ⟨zero_lt_one.trans ht.1, ht.2.le⟩ ht.1.le
    exact hg1 ▸ hg_mono ⟨le_rfl, by norm_num⟩ ⟨h1u, hu.2⟩ h1u

/-- **Quantitative quadratic equidistribution under small negentropy**: for any finite nonempty
measurable singleton space `D`, there exists `η₀ > 0` such that whenever `0 ≤ η < η₀` and a
probability measure `μ` satisfies `negentropyReal μ ≤ η`, its $L^2$-deviation from the uniform
distribution is bounded by `(8 / |D|) * negentropyReal μ` and every singleton mass differs from
`|D|⁻¹` by at most `√(8 * η / |D|)`. -/
theorem exists_pos_sq_sub_inv_card_le_of_negentropyReal_le {D : Type*} [Fintype D] [Nonempty D]
    [MeasurableSpace D] [MeasurableSingletonClass D] :
    ∃ η₀ > 0, ∀ η ∈ Set.Ico 0 η₀, ∀ (μ : Measure D) [IsProbabilityMeasure μ],
      negentropyReal μ ≤ η →
      (∑ d : D, (μ.real {d} - (Fintype.card D : ℝ)⁻¹) ^ 2 ≤
        (8 / (Fintype.card D : ℝ)) * negentropyReal μ) ∧
      (∀ d : D, |μ.real {d} - (Fintype.card D : ℝ)⁻¹| ≤
        Real.sqrt (8 * η / (Fintype.card D : ℝ))) := by
  set n : ℝ := (Fintype.card D : ℝ) with hn_def
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  refine ⟨2 / n ^ 2, by positivity, fun η hη μ _ hJ ↦ ?_⟩
  have hmem : ∀ d : D, n * μ.real {d} ∈ Set.Icc (0 : ℝ) 2 := fun d ↦ by
    refine ⟨mul_nonneg hn_pos.le measureReal_nonneg, ?_⟩
    have hp := two_mul_sq_measureReal_singleton_sub_le_negentropyReal μ d
    have hlt : 2 * (μ.real {d} - n⁻¹) ^ 2 < 2 / n ^ 2 := (hp.trans hJ).trans_lt hη.2
    have hsq : (μ.real {d} - n⁻¹) ^ 2 < (n⁻¹) ^ 2 := by
      rw [inv_pow]
      rw [div_eq_mul_inv] at hlt
      linarith
    have habs : |μ.real {d} - n⁻¹| < |n⁻¹| := sq_lt_sq.mp hsq
    rw [abs_of_pos (inv_pos.mpr hn_pos)] at habs
    have hle : μ.real {d} < 2 * n⁻¹ := by linarith [(abs_lt.mp habs).2]
    calc
      n * μ.real {d} ≤ n * (2 * n⁻¹) := mul_le_mul_of_nonneg_left hle.le hn_pos.le
      _ = 2 := by field_simp [hn_ne]
  have hsum_kl : ∑ d : D, (n * μ.real {d} - 1) ^ 2 ≤
      4 * ∑ d : D, klFun (n * μ.real {d}) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ ↦ by linarith [sq_sub_one_div_four_le_klFun (hmem d)]
  have hkl_eq : ∑ d : D, klFun (n * μ.real {d}) = n * negentropyReal μ := by
    rw [negentropyReal_eq_sum_klFun μ, ← hn_def]
    field_simp [hn_ne]
  have hlhs_eq : ∑ d : D, (n * μ.real {d} - 1) ^ 2 =
      n ^ 2 * ∑ d : D, (μ.real {d} - n⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have h1 : n * μ.real {d} - 1 = n * (μ.real {d} - n⁻¹) := by field_simp [hn_ne]
    rw [h1, mul_pow]
  rw [hlhs_eq, hkl_eq] at hsum_kl
  have hL2_four : ∑ d : D, (μ.real {d} - n⁻¹) ^ 2 ≤ (4 / n) * negentropyReal μ := by
    have hmul : n ^ 2 * ∑ d : D, (μ.real {d} - n⁻¹) ^ 2 ≤ n ^ 2 * ((4 / n) * negentropyReal μ) := by
      calc
        n ^ 2 * ∑ d : D, (μ.real {d} - n⁻¹) ^ 2 ≤ 4 * (n * negentropyReal μ) := hsum_kl
        _ = n ^ 2 * ((4 / n) * negentropyReal μ) := by field_simp [hn_ne]
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hn_pos)
  have hJ_nn : 0 ≤ negentropyReal μ := negentropyReal_nonneg μ
  have hL2 : ∑ d : D, (μ.real {d} - n⁻¹) ^ 2 ≤ (8 / n) * negentropyReal μ :=
    hL2_four.trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num) hJ_nn)
  refine ⟨hL2, fun d ↦ ?_⟩
  have hsingle : (μ.real {d} - n⁻¹) ^ 2 ≤ 8 * η / n := by
    calc
      (μ.real {d} - n⁻¹) ^ 2 ≤ ∑ d' : D, (μ.real {d'} - n⁻¹) ^ 2 :=
        Finset.single_le_sum (f := fun d' : D ↦ (μ.real {d'} - n⁻¹) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)
      _ ≤ (8 / n) * negentropyReal μ := hL2
      _ ≤ (8 / n) * η := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = 8 * η / n := by ring
  have hsqrt := Real.sqrt_le_sqrt hsingle
  rwa [Real.sqrt_sq_eq_abs] at hsqrt

/-- **Quantitative quadratic equidistribution for random variables**: uniform small-negentropy
threshold `η₀ > 0` across all probability spaces `(Ω, P)` and random variables `X : Ω → D`. -/
theorem exists_pos_sq_sub_inv_card_le_of_negentropyRVReal_le {D : Type*} [Fintype D] [Nonempty D]
    [MeasurableSpace D] [MeasurableSingletonClass D] :
    ∃ η₀ > 0, ∀ η ∈ Set.Ico 0 η₀, ∀ {Ω : Type*} [MeasurableSpace Ω] (X : Ω → D)
      (P : Measure Ω) [IsProbabilityMeasure P], negentropyRVReal X P ≤ η →
      (∑ d : D, (P.real (X ⁻¹' {d}) - (Fintype.card D : ℝ)⁻¹) ^ 2 ≤
        (8 / (Fintype.card D : ℝ)) * negentropyRVReal X P) ∧
      (∀ d : D, |P.real (X ⁻¹' {d}) - (Fintype.card D : ℝ)⁻¹| ≤
        Real.sqrt (8 * η / (Fintype.card D : ℝ))) := by
  obtain ⟨η₀, hη₀, hbound⟩ := exists_pos_sq_sub_inv_card_le_of_negentropyReal_le (D := D)
  refine ⟨min η₀ (1 / 2), lt_min hη₀ (by norm_num), fun η hη Ω _ X P _ hJ ↦ ?_⟩
  have hη' : η ∈ Set.Ico 0 η₀ := ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  rcases Nat.eq_zero_or_pos (Fintype.card D - 1) with hcard1 | hcard2
  · have hsub : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hpre : ∀ d : D, X ⁻¹' {d} = Set.univ := fun d ↦ Set.eq_univ_iff_forall.mpr fun ω ↦
      Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
    have hcard_eq : Fintype.card D = 1 := le_antisymm (by omega) Fintype.card_pos
    refine ⟨?_, fun d ↦ ?_⟩
    · simp only [hpre, probReal_univ, hcard_eq, Nat.cast_one, inv_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact mul_nonneg (by positivity) (negentropyRVReal_nonneg X P)
    · simp [hpre, hcard_eq, Real.sqrt_nonneg]
  · have h2card : 2 ≤ Fintype.card D := by omega
    have hae : AEMeasurable X P := by
      by_contra hnot
      have hdirac : P.map X = Measure.dirac Classical.ofNonempty := by
        rw [Measure.map_def, dite_eq_right hnot, ite_eq_right (IsProbabilityMeasure.ne_zero P)]
      have hJ_dirac : negentropyRVReal X P = Real.log (Fintype.card D) := by
        rw [negentropyRVReal_def, hdirac, negentropyReal_dirac]
      have hlog2 : (1 / 2 : ℝ) < Real.log (Fintype.card D) := by
        have h2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast h2card
        have hlt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        exact hlt.trans_le (Real.log_le_log (by norm_num) h2)
      have hlt_half : η < 1 / 2 := hη.2.trans_le (min_le_right _ _)
      linarith
    have hmap_real : ∀ d : D, P.real (X ⁻¹' {d}) = (P.map X).real {d} := fun d ↦ by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hae (measurableSet_singleton d)]
    simpa only [hmap_real, negentropyRVReal_def] using hbound η hη' (P.map X) hJ

end QuadraticEquidistribution

/-! ### 6. Concrete positive and negative witnesses on `Bool` and `Fin 3` -/

section Witnesses

/-- On `Bool`, the uniform `PMF` has zero negentropy while a Dirac `PMF` has strictly positive
negentropy $\log 2 > 0$. -/
theorem exists_pmf_bool_negentropy_zero_and_pos :
    ∃ (p₀ p₁ : PMF Bool), pmfNegentropyReal p₀ = 0 ∧ 0 < pmfNegentropyReal p₁ := by
  refine ⟨PMF.uniformFintype Bool, PMF.pure true, pmfNegentropyReal_uniformFintype Bool, ?_⟩
  rw [pmfNegentropyReal_pure, Fintype.card_bool]
  exact Real.log_pos (by norm_num)

/-- On `Bool × Bool` with independent fair coins, `condNegentropyRVReal` vanishes on independent
coordinates and strictly exceeds marginal negentropy under deterministic self-conditioning,
exhibiting strict superadditivity of joint negentropy. -/
theorem exists_bool_condNegentropyRVReal_zero_and_pos :
    (∃ (P : Measure (Bool × Bool)) (U V : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧
        negentropyRVReal U P = 0 ∧ condNegentropyRVReal U V P = 0) ∧
    (∃ (P : Measure Bool) (U V : Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable U ∧ Measurable V ∧
        negentropyRVReal U P = 0 ∧ negentropyRVReal V P = 0 ∧
        0 < condNegentropyRVReal U V P ∧
        negentropyRVReal U P + negentropyRVReal V P <
          negentropyRVReal (fun ω ↦ (U ω, V ω)) P) := by
  let P₀ : Measure (Bool × Bool) :=
    (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
  let P₁ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  refine ⟨⟨P₀, Prod.fst, Prod.snd, inferInstance, measurable_fst, measurable_snd, ?_, ?_⟩,
    ⟨P₁, id, id, inferInstance, measurable_id, measurable_id, ?_, ?_, ?_, ?_⟩⟩
  · have hmap : P₀.map Prod.fst = P₁ := by
      rw [← Measure.fst, Measure.fst_prod]
    rw [negentropyRVReal_def, hmap, negentropyReal_uniformFintype]
  · have hmap : P₀.map (fun z : Bool × Bool ↦ (z.1, z.2)) = P₀ := Measure.map_id
    rw [condNegentropyRVReal_def, hmap, condNegentropyReal_prod, negentropyReal_uniformFintype]
  · rw [negentropyRVReal_def, Measure.map_id, negentropyReal_uniformFintype]
  · rw [negentropyRVReal_def, Measure.map_id, negentropyReal_uniformFintype]
  · have hcond := condNegentropyRVReal_comp_self (g := id) measurable_id
      (V := id) (P := P₁) measurable_id.aemeasurable
    rw [Function.comp_id] at hcond
    rw [hcond, Fintype.card_bool]
    exact Real.log_pos (by norm_num)
  · have hprod := negentropyRVReal_prod_eq_add (U := id) (V := id) (P := P₁)
      measurable_id.aemeasurable measurable_id.aemeasurable
    have hcond := condNegentropyRVReal_comp_self (g := id) measurable_id
      (V := id) (P := P₁) measurable_id.aemeasurable
    rw [Function.comp_id] at hcond
    have hlog : (0 : ℝ) < Real.log (Fintype.card Bool) := by
      rw [Fintype.card_bool]; exact Real.log_pos (by norm_num)
    have hzero : negentropyRVReal (id : Bool → Bool) P₁ = 0 := by
      rw [negentropyRVReal_def, Measure.map_id, negentropyReal_uniformFintype]
    linarith

/-- On `Fin 3`, the dyadic distribution `(1/2, 1/4, 1/4)` is neither uniform nor deterministic:
`0 < pmfNegentropyReal p < Real.log (Fintype.card (Fin 3))`. -/
theorem exists_fin_three_pmfNegentropyReal_strict_interior :
    ∃ p : PMF (Fin 3), 0 < pmfNegentropyReal p ∧
      pmfNegentropyReal p < Real.log (Fintype.card (Fin 3)) := by
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 2⁻¹ else 4⁻¹
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> positivity
  have hw_sum : ∑ i : Fin 3, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, Fin.sum_univ_three]
    simp only [w, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    norm_num
  let p : PMF (Fin 3) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) hw_sum
  have hp_real : ∀ i : Fin 3, (p i).toReal = w i := fun i ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn i)]
  have hH_pos : 0 < pmfShannonEntropyReal p := by
    refine lt_of_le_of_ne (pmfShannonEntropyReal_nonneg p) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨a, ha⟩ := (pmfShannonEntropyReal_eq_zero_iff p).1 h0
    have h0_eq := congrArg (fun q : PMF (Fin 3) ↦ (q 0).toReal) ha
    rw [hp_real 0] at h0_eq
    rcases eq_or_ne a 0 with rfl | hne
    · simp [w, PMF.pure_apply] at h0_eq
    · simp [w, PMF.pure_apply, hne.symm] at h0_eq
  have hJ_pos : 0 < pmfNegentropyReal p := by
    refine lt_of_le_of_ne (pmfNegentropyReal_nonneg p) (Ne.symm fun h0 ↦ ?_)
    have huni := (pmfNegentropyReal_eq_zero_iff p).1 h0
    have h0_eq := congrArg (fun q : PMF (Fin 3) ↦ (q 0).toReal) huni
    rw [hp_real 0, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast] at h0_eq
    simp [w] at h0_eq
  refine ⟨p, hJ_pos, ?_⟩
  rw [pmfNegentropyReal_def]
  linarith

/-- On `Fin 2 → Bool`, the diagonal coin law `(true, true)` and `(false, false)` (each weight
`1/2`) has vanishing single-coordinate negentropies `J({0}) = J({1}) = 0` and strictly positive
joint negentropy `J({0, 1}) = log 2 > 0`. -/
theorem exists_fin_two_bool_subsetNegentropyRVReal_strict :
    ∃ (P : Measure (Fin 2 → Bool)) (U : ∀ _ : Fin 2, (Fin 2 → Bool) → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (U i)) ∧
        subsetNegentropyRVReal U P {0} = 0 ∧ subsetNegentropyRVReal U P {1} = 0 ∧
        0 < subsetNegentropyRVReal U P ({0, 1} : Finset (Fin 2)) := by
  let g : Bool → (Fin 2 → Bool) := fun b _ ↦ b
  have hg_inj : Function.Injective g := fun b₁ b₂ h ↦ congrFun h 0
  have hg_meas : Measurable g := Measurable.of_discrete
  let P : Measure (Fin 2 → Bool) := (PMF.uniformFintype Bool).toMeasure.map g
  let U : ∀ _ : Fin 2, (Fin 2 → Bool) → Bool := fun i x ↦ x i
  have hU_meas : ∀ i : Fin 2, Measurable (U i) := fun i ↦ measurable_pi_apply i
  have hcard : ∀ i : Fin 2, subsetNegentropyRVReal U P {i} = 0 := fun i ↦ by
    let e : (∀ j : ({i} : Finset (Fin 2)), Bool) ≃ᵐ Bool :=
      ⟨⟨fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩, fun b _ ↦ b,
        fun f ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl,
        fun _ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
    rw [subsetNegentropyRVReal_eq_negentropyRVReal]
    have hae : AEMeasurable (fun ω (j : ({i} : Finset (Fin 2))) ↦ U j.val ω) P :=
      AEMeasurable.of_eval fun j ↦ (hU_meas j.val).aemeasurable
    have heq : negentropyRVReal (fun ω (j : ({i} : Finset (Fin 2))) ↦ U j.val ω) P =
        negentropyRVReal (e ∘ fun ω (j : ({i} : Finset (Fin 2))) ↦ U j.val ω) P :=
      (negentropyRVReal_comp_equiv e hae).symm
    rw [heq, negentropyRVReal_def]
    have hmap : P.map (e ∘ fun ω (j : ({i} : Finset (Fin 2))) ↦ U j.val ω) =
        (PMF.uniformFintype Bool).toMeasure := by
      rw [Measure.map_map Measurable.of_discrete hg_meas]
      have hcomp : (e ∘ fun ω (j : ({i} : Finset (Fin 2))) ↦ U j.val ω) ∘ g = id := by
        funext b; simp [e, U, g]
      rw [hcomp, Measure.map_id]
    rw [hmap, negentropyReal_uniformFintype]
  refine ⟨P, U, inferInstance, hU_meas, hcard 0, hcard 1, ?_⟩
  have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [huniv, subsetNegentropyRVReal_univ fun i ↦ (hU_meas i).aemeasurable,
    show (fun ω i ↦ U i ω) = id by funext ω i; rfl, negentropyRVReal_def, Measure.map_id,
    negentropyReal_def, show P = ((PMF.uniformFintype Bool).map g).toMeasure from
      PMF.toMeasure_map g (PMF.uniformFintype Bool) hg_meas,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hg_inj,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have hlog : Real.log ((2 ^ 2 : ℕ) : ℝ) - Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [hlog]
  exact Real.log_pos (by norm_num)

/-- Negative boundary witness for small-negentropy equidistribution on `Fin 3`: the Dirac
point mass at `0` violates the threshold `η₀ = 2 / |Fin 3|²` and has singleton deviation
`|1 - 1/3| = 2/3 > 1/3` (which would be forbidden below `2 / |Fin 3|²`). -/
theorem exists_fin_three_negentropyReal_not_small_equidist :
    ∃ μ : Measure (Fin 3), IsProbabilityMeasure μ ∧
      (2 / (Fintype.card (Fin 3) : ℝ) ^ 2 < negentropyReal μ) ∧
      (Fintype.card (Fin 3) : ℝ)⁻¹ < |μ.real {0} - (Fintype.card (Fin 3) : ℝ)⁻¹| := by
  refine ⟨Measure.dirac 0, inferInstance, ?_, ?_⟩
  · rw [negentropyReal_dirac, Fintype.card_fin]
    have h2 : (2 / (3 : ℝ) ^ 2 : ℝ) < 1 / 2 := by norm_num
    have h3 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h23 : Real.log 2 ≤ Real.log (3 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
    push_cast
    linarith
  · simp [Measure.real, Fintype.card_fin]
    norm_num

end Witnesses

end InformationTheory

end
