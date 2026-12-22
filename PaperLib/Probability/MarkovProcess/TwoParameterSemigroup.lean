module

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Two-Parameter Markov Semigroups, Evolution Systems of Measures, and Weak Convergence

This module develops the general theory of inhomogeneous (two-parameter) Markov transition
semigroups and evolution systems of measures on measurable and topological spaces, together with
asymptotic merging, weak-convergence bridges, and limiting-law identification:

1. **Two-parameter Markov semigroups and transition operators**:
   `ProbabilityTheory.IsTwoParamMarkovSemigroup` (Markovianity for `0 ≤ s ≤ t`, diagonal
   identity `Q s s = Kernel.id`, and forward Chapman–Kolmogorov law `Q s u = Q t u ∘ₖ Q s t`),
   transition expectation operator `ProbabilityTheory.twoParamSemigroupOp`, composition identity
   via `Kernel.integral_comp`, and the homogeneous embedding
   `ProbabilityTheory.twoParamSemigroupOfSemigroup` from `ProbabilityTheory.IsMarkovSemigroup`.
2. **Evolution systems of measures**:
   `ProbabilityTheory.IsEvolutionSystemOfMeasures` (`μ t` is a probability measure for `t ≥ 0` and
   `(Q s t) ∘ₘ (μ s) = μ t` for `0 ≤ s ≤ t`), dual expectation identity
   `∫ twoParamSemigroupOp Q s t h ∂(μ s) = ∫ h ∂(μ t)`, constant evolution systems from
   autonomous invariant measures, and forward pushforward evolution systems `t ↦ (Q 0 t) ∘ₘ ν`.
3. **Asymptotic merging, weak convergence, and limiting-law identification**:
   dominated-convergence transfer from evolution-system weak convergence + point-merging to
   pointwise weak convergence of `Q s t x` (in both `E →ᵇ ℝ` and `ProbabilityMeasure E` forms),
   uniqueness of evolution systems in weak difference under point-merging, and uniqueness of weak
   limits on `[HasOuterApproxClosed E] [BorelSpace E]` spaces with identification of autonomous
   invariant limits.
4. **Reset two-parameter semigroup and examples on `Bool`**:
   `ProbabilityTheory.resetTwoParamSemigroup`, its constant evolution system and weak convergence,
   and counterexamples on `Bool` showing non-uniqueness of evolution systems for the identity
   semigroup and illustrating failure of the diagonal and flow axioms.

## Main declarations

* `ProbabilityTheory.IsTwoParamMarkovSemigroup`, `ProbabilityTheory.twoParamSemigroupOp`,
  `ProbabilityTheory.twoParamSemigroupOfSemigroup`,
  `ProbabilityTheory.isTwoParamMarkovSemigroup_twoParamSemigroupOfSemigroup`: two-parameter
  Markov semigroups, transition operators, and embedding of autonomous semigroups.
* `ProbabilityTheory.IsEvolutionSystemOfMeasures`,
  `ProbabilityTheory.IsEvolutionSystemOfMeasures.integral_eq`,
  `ProbabilityTheory.isEvolutionSystemOfMeasures_const_of_invariant`,
  `ProbabilityTheory.isEvolutionSystemOfMeasures_comp_zero`: evolution systems of measures and
  homogeneous/initial-measure bridges.
* `ProbabilityTheory.tendsto_twoParamSemigroupOp_of_tendsto_evolution`,
  `ProbabilityTheory.tendsto_probMeasure_max_of_tendsto_evolution`,
  `ProbabilityTheory.tendsto_integral_sub_of_evolution_of_merging`: asymptotic merging and weak
  convergence of two-parameter semigroups and evolution systems.
* `ProbabilityTheory.eq_of_eq_on_nonneg_of_tendsto_integral`,
  `ProbabilityTheory.eq_of_tendsto_probMeasure_of_eventuallyEq`,
  `ProbabilityTheory.eq_and_unique_invariant_of_semigroup_tendsto_of_eq`,
  `ProbabilityTheory.eq_and_unique_invariant_of_esm_semigroup`: uniqueness of weak limits and
  autonomous limiting-law identification.
* `ProbabilityTheory.resetTwoParamSemigroup`,
  `ProbabilityTheory.exists_resetTwoParamSemigroup_weak_convergent_bool`,
  `ProbabilityTheory.not_unique_esm_const_id_bool`,
  `ProbabilityTheory.not_isTwoParamMarkovSemigroup_const_dirac_bool`,
  `ProbabilityTheory.not_isEvolutionSystemOfMeasures_resetTwoParamSemigroup_bool`:
  two-parameter reset semigroup and examples/counterexamples on `Bool`.

## References

* Manh Hong Duong, Carsten Hartmann, Michela Ottobre, *Coarse graining of stochastic
  differential equations: averaging and projection method*, arXiv:2506.14939 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Two-Parameter Markov Semigroups and Transition Operators -/

section TwoParamSemigroup

variable {E : Type*} [MeasurableSpace E]

/-- **Two-parameter (inhomogeneous) Markov transition semigroup**: a family of transition kernels
`Q : ℝ → ℝ → Kernel E E` such that `Q s t` is a Markov kernel whenever `0 ≤ s ≤ t`,
`Q s s = Kernel.id` for `s ≥ 0`, and the forward Chapman–Kolmogorov identity
`Q s u = Q t u ∘ₖ Q s t` holds for all `0 ≤ s ≤ t ≤ u`. -/
@[expose]
def IsTwoParamMarkovSemigroup (Q : ℝ → ℝ → Kernel E E) : Prop :=
  (∀ s t, 0 ≤ s → s ≤ t → IsMarkovKernel (Q s t)) ∧
    (∀ s ≥ 0, Q s s = Kernel.id) ∧
    ∀ s t u, 0 ≤ s → s ≤ t → t ≤ u → Q s u = Q t u ∘ₖ Q s t

/-- Definitional unfolding of `ProbabilityTheory.IsTwoParamMarkovSemigroup`. -/
theorem isTwoParamMarkovSemigroup_def (Q : ℝ → ℝ → Kernel E E) :
    IsTwoParamMarkovSemigroup Q =
      ((∀ s t, 0 ≤ s → s ≤ t → IsMarkovKernel (Q s t)) ∧
        (∀ s ≥ 0, Q s s = Kernel.id) ∧
        ∀ s t u, 0 ≤ s → s ≤ t → t ≤ u → Q s u = Q t u ∘ₖ Q s t) := rfl

/-- Defining characterization of `ProbabilityTheory.IsTwoParamMarkovSemigroup`. -/
theorem isTwoParamMarkovSemigroup_iff {Q : ℝ → ℝ → Kernel E E} :
    IsTwoParamMarkovSemigroup Q ↔
      (∀ s t, 0 ≤ s → s ≤ t → IsMarkovKernel (Q s t)) ∧
        (∀ s ≥ 0, Q s s = Kernel.id) ∧
        ∀ s t u, 0 ≤ s → s ≤ t → t ≤ u → Q s u = Q t u ∘ₖ Q s t := Iff.rfl

section SemigroupProjections

variable {Q : ℝ → ℝ → Kernel E E}

/-- For `0 ≤ s ≤ t`, `Q s t` is a Markov kernel. -/
theorem IsTwoParamMarkovSemigroup.isMarkovKernel (hQ : IsTwoParamMarkovSemigroup Q)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : IsMarkovKernel (Q s t) :=
  hQ.1 s t hs hst

/-- On the nonnegative diagonal `s ≥ 0`, `Q s s` equals `Kernel.id`. -/
theorem IsTwoParamMarkovSemigroup.self_eq_id (hQ : IsTwoParamMarkovSemigroup Q)
    {s : ℝ} (hs : 0 ≤ s) : Q s s = Kernel.id :=
  hQ.2.1 s hs

/-- Forward Chapman–Kolmogorov identity `Q s u = Q t u ∘ₖ Q s t` for `0 ≤ s ≤ t ≤ u`. -/
theorem IsTwoParamMarkovSemigroup.comp_eq (hQ : IsTwoParamMarkovSemigroup Q)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u) :
    Q s u = Q t u ∘ₖ Q s t :=
  hQ.2.2 s t u hs hst htu

/-- Pointwise Chapman–Kolmogorov disintegration `Q s u x = (Q s t x).bind (Q t u)` for
`0 ≤ s ≤ t ≤ u`. -/
theorem IsTwoParamMarkovSemigroup.comp_apply (hQ : IsTwoParamMarkovSemigroup Q)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u) (x : E) :
    Q s u x = (Q s t x).bind (Q t u) := by
  rw [hQ.comp_eq hs hst htu, Kernel.comp_apply]

end SemigroupProjections

/-- The constant identity family `fun _ _ ↦ Kernel.id` is a two-parameter Markov semigroup. -/
theorem isTwoParamMarkovSemigroup_const_id :
    IsTwoParamMarkovSemigroup (fun _ _ : ℝ ↦ (Kernel.id : Kernel E E)) :=
  ⟨fun _ _ _ _ ↦ inferInstance, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by simp⟩

/-- **Two-parameter transition expectation operator**:
`twoParamSemigroupOp Q s t h x = ∫ y, h y ∂(Q s t x)`. -/
@[expose]
def twoParamSemigroupOp (Q : ℝ → ℝ → Kernel E E) (s t : ℝ) (h : E → ℝ) (x : E) : ℝ :=
  ∫ y, h y ∂(Q s t x)

/-- Definitional unfolding of `ProbabilityTheory.twoParamSemigroupOp`. -/
theorem twoParamSemigroupOp_def (Q : ℝ → ℝ → Kernel E E) (s t : ℝ) (h : E → ℝ) :
    twoParamSemigroupOp Q s t h = fun x ↦ ∫ y, h y ∂(Q s t x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoParamSemigroupOp`. -/
@[simp, grind =]
theorem twoParamSemigroupOp_apply (Q : ℝ → ℝ → Kernel E E) (s t : ℝ) (h : E → ℝ) (x : E) :
    twoParamSemigroupOp Q s t h x = ∫ y, h y ∂(Q s t x) := rfl

/-- A Markov transition kernel preserves constant functions under
`ProbabilityTheory.twoParamSemigroupOp`. -/
theorem twoParamSemigroupOp_const (Q : ℝ → ℝ → Kernel E E) (s t : ℝ) [IsMarkovKernel (Q s t)]
    (c : ℝ) (x : E) : twoParamSemigroupOp Q s t (fun _ ↦ c) x = c := by
  simp [twoParamSemigroupOp_apply]

/-- Uniform sup-norm bound for `ProbabilityTheory.twoParamSemigroupOp` under a Markov kernel:
if `|h y| ≤ C` for all `y`, then `|twoParamSemigroupOp Q s t h x| ≤ C`. -/
theorem abs_twoParamSemigroupOp_le (Q : ℝ → ℝ → Kernel E E) (s t : ℝ) [IsMarkovKernel (Q s t)]
    {h : E → ℝ} {C : ℝ} (hbdd : ∀ y, |h y| ≤ C) (x : E) :
    |twoParamSemigroupOp Q s t h x| ≤ C := by
  rw [twoParamSemigroupOp_apply, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (μ := Q s t x) (C := C)
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs (h y)).trans_le (hbdd y))).trans_eq (by simp)

/-- Kernel integration preserves strong measurability for
`ProbabilityTheory.twoParamSemigroupOp`. -/
theorem stronglyMeasurable_twoParamSemigroupOp (Q : ℝ → ℝ → Kernel E E) (s t : ℝ)
    {h : E → ℝ} (hm : StronglyMeasurable h) :
    StronglyMeasurable (twoParamSemigroupOp Q s t h) :=
  hm.integral_kernel

/-- Kernel integration preserves measurability for `ProbabilityTheory.twoParamSemigroupOp`. -/
theorem measurable_twoParamSemigroupOp (Q : ℝ → ℝ → Kernel E E) (s t : ℝ)
    {h : E → ℝ} (hm : Measurable h) :
    Measurable (twoParamSemigroupOp Q s t h) :=
  (stronglyMeasurable_twoParamSemigroupOp Q s t hm.stronglyMeasurable).measurable

/-- Semigroup action composition via `Kernel.integral_comp`: for `0 ≤ s ≤ t ≤ u` and an
observable `h` integrable against `Q s u x`,
`twoParamSemigroupOp Q s u h x = twoParamSemigroupOp Q s t (twoParamSemigroupOp Q t u h) x`. -/
theorem twoParamSemigroupOp_comp {Q : ℝ → ℝ → Kernel E E} (hQ : IsTwoParamMarkovSemigroup Q)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u) {h : E → ℝ} {x : E}
    (hh : Integrable h (Q s u x)) :
    twoParamSemigroupOp Q s u h x =
      twoParamSemigroupOp Q s t (twoParamSemigroupOp Q t u h) x := by
  rw [twoParamSemigroupOp_apply, hQ.comp_eq hs hst htu]
  exact Kernel.integral_comp (hQ.comp_eq hs hst htu ▸ hh)

/-- Bounded-measurable form of `ProbabilityTheory.twoParamSemigroupOp_comp`. -/
theorem twoParamSemigroupOp_comp_of_bounded {Q : ℝ → ℝ → Kernel E E}
    (hQ : IsTwoParamMarkovSemigroup Q) {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    {h : E → ℝ} (hm : Measurable h) {C : ℝ} (hbdd : ∀ y, |h y| ≤ C) (x : E) :
    twoParamSemigroupOp Q s u h x =
      twoParamSemigroupOp Q s t (twoParamSemigroupOp Q t u h) x := by
  have : IsMarkovKernel (Q s u) := hQ.isMarkovKernel hs (hst.trans htu)
  refine twoParamSemigroupOp_comp hQ hs hst htu
    (Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun y ↦ ?_))
  simpa only [Real.norm_eq_abs] using hbdd y

/-- **Time-homogeneous embedding**: given a one-parameter kernel family `P : ℝ → Kernel E E`,
define the two-parameter family `(s, t) ↦ P (t - s)`. -/
@[expose]
def twoParamSemigroupOfSemigroup (P : ℝ → Kernel E E) (s t : ℝ) : Kernel E E :=
  P (t - s)

/-- Definitional unfolding of `ProbabilityTheory.twoParamSemigroupOfSemigroup`. -/
theorem twoParamSemigroupOfSemigroup_def (P : ℝ → Kernel E E) (s t : ℝ) :
    twoParamSemigroupOfSemigroup P s t = P (t - s) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoParamSemigroupOfSemigroup`. -/
@[simp, grind =]
theorem twoParamSemigroupOfSemigroup_apply (P : ℝ → Kernel E E) (s t : ℝ) (x : E) :
    twoParamSemigroupOfSemigroup P s t x = P (t - s) x := rfl

/-- Any continuous-time Markov semigroup `P` induces a two-parameter Markov semigroup
`twoParamSemigroupOfSemigroup P`. -/
theorem isTwoParamMarkovSemigroup_twoParamSemigroupOfSemigroup {P : ℝ → Kernel E E}
    (hP : IsMarkovSemigroup P) :
    IsTwoParamMarkovSemigroup (twoParamSemigroupOfSemigroup P) := by
  refine ⟨fun s t _ hst ↦ hP.isMarkovKernel (sub_nonneg.mpr hst),
    fun s _ ↦ ?_, fun s t u _ hst htu ↦ ?_⟩
  · simp [twoParamSemigroupOfSemigroup_def, hP.zero_eq_id]
  · simp only [twoParamSemigroupOfSemigroup_def]
    rw [show u - s = (t - s) + (u - t) by ring]
    exact hP.add_eq_comp (sub_nonneg.mpr hst) (sub_nonneg.mpr htu)

end TwoParamSemigroup

/-! ### 2. Evolution Systems of Measures and Homogeneous / Initial Bridges -/

section EvolutionSystem

variable {E : Type*} [MeasurableSpace E]

/-- **Evolution system of measures** for a two-parameter kernel family `Q : ℝ → ℝ → Kernel E E`:
a measure family `μ : ℝ → Measure E` such that `μ t` is a probability measure for all `t ≥ 0` and
`(Q s t) ∘ₘ (μ s) = μ t` for all `0 ≤ s ≤ t`. -/
@[expose]
def IsEvolutionSystemOfMeasures (Q : ℝ → ℝ → Kernel E E) (μ : ℝ → Measure E) : Prop :=
  (∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧
    ∀ s t, 0 ≤ s → s ≤ t → (Q s t) ∘ₘ (μ s) = μ t

/-- Definitional unfolding of `ProbabilityTheory.IsEvolutionSystemOfMeasures`. -/
theorem isEvolutionSystemOfMeasures_def (Q : ℝ → ℝ → Kernel E E) (μ : ℝ → Measure E) :
    IsEvolutionSystemOfMeasures Q μ =
      ((∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧
        ∀ s t, 0 ≤ s → s ≤ t → (Q s t) ∘ₘ (μ s) = μ t) := rfl

/-- Defining characterization of `ProbabilityTheory.IsEvolutionSystemOfMeasures`. -/
theorem isEvolutionSystemOfMeasures_iff {Q : ℝ → ℝ → Kernel E E} {μ : ℝ → Measure E} :
    IsEvolutionSystemOfMeasures Q μ ↔
      (∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧
        ∀ s t, 0 ≤ s → s ≤ t → (Q s t) ∘ₘ (μ s) = μ t := Iff.rfl

section EvolutionProjections

variable {Q : ℝ → ℝ → Kernel E E} {μ : ℝ → Measure E}

/-- For `t ≥ 0`, `μ t` is a probability measure. -/
theorem IsEvolutionSystemOfMeasures.isProbabilityMeasure
    (hμ : IsEvolutionSystemOfMeasures Q μ) {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (μ t) :=
  hμ.1 t ht

/-- Forward transport identity `(Q s t) ∘ₘ (μ s) = μ t` for `0 ≤ s ≤ t`. -/
theorem IsEvolutionSystemOfMeasures.comp_eq
    (hμ : IsEvolutionSystemOfMeasures Q μ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Q s t) ∘ₘ (μ s) = μ t :=
  hμ.2 s t hs hst

/-- Dual expectation identity along an evolution system of measures: for `0 ≤ s ≤ t` and any
`μ t`-integrable observable `h`,
`∫ x, twoParamSemigroupOp Q s t h x ∂(μ s) = ∫ y, h y ∂(μ t)`. -/
theorem IsEvolutionSystemOfMeasures.integral_eq
    (hμ : IsEvolutionSystemOfMeasures Q μ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {h : E → ℝ} (hh : Integrable h (μ t)) :
    ∫ x, twoParamSemigroupOp Q s t h x ∂(μ s) = ∫ y, h y ∂(μ t) := by
  have hcomp : (Q s t) ∘ₘ (μ s) = μ t := hμ.comp_eq hs hst
  have hh' : Integrable h ((Q s t ∘ₖ Kernel.const Unit (μ s)) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hcomp]
  have hint := Kernel.integral_comp hh'
  rw [← Measure.comp_eq_comp_const_apply, hcomp] at hint
  simpa only [Kernel.const_apply, twoParamSemigroupOp_apply] using hint.symm

/-- Bounded-measurable form of `ProbabilityTheory.IsEvolutionSystemOfMeasures.integral_eq`. -/
theorem IsEvolutionSystemOfMeasures.integral_eq_of_bounded
    (hμ : IsEvolutionSystemOfMeasures Q μ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {h : E → ℝ} (hm : Measurable h) {C : ℝ} (hbdd : ∀ y, |h y| ≤ C) :
    ∫ x, twoParamSemigroupOp Q s t h x ∂(μ s) = ∫ y, h y ∂(μ t) := by
  have : IsProbabilityMeasure (μ t) := hμ.isProbabilityMeasure (hs.trans hst)
  refine hμ.integral_eq hs hst
    (Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun y ↦ ?_))
  simpa only [Real.norm_eq_abs] using hbdd y

end EvolutionProjections

/-- A probability measure `π` invariant under an autonomous kernel family `P` (`∀ t ≥ 0,
(P t).Invariant π`) yields a constant evolution system `fun _ ↦ π` for
`twoParamSemigroupOfSemigroup P`. -/
theorem isEvolutionSystemOfMeasures_const_of_invariant {P : ℝ → Kernel E E} {π : Measure E}
    [IsProbabilityMeasure π] (hπ : ∀ t ≥ 0, (P t).Invariant π) :
    IsEvolutionSystemOfMeasures (twoParamSemigroupOfSemigroup P) (fun _ ↦ π) :=
  ⟨fun _ _ ↦ inferInstance, fun s t _ hst ↦ (hπ (t - s) (sub_nonneg.mpr hst)).def⟩

/-- Any initial probability measure `ν` at time `0` generates an evolution system of measures
`t ↦ (Q 0 t) ∘ₘ ν` for a two-parameter Markov semigroup `Q`. -/
theorem isEvolutionSystemOfMeasures_comp_zero {Q : ℝ → ℝ → Kernel E E}
    (hQ : IsTwoParamMarkovSemigroup Q) (ν : Measure E) [IsProbabilityMeasure ν] :
    IsEvolutionSystemOfMeasures Q (fun t ↦ (Q 0 t) ∘ₘ ν) := by
  refine ⟨fun t ht ↦ ?_, fun s t hs hst ↦ ?_⟩
  · have : IsMarkovKernel (Q 0 t) := hQ.isMarkovKernel le_rfl ht
    infer_instance
  · rw [Measure.comp_assoc, ← hQ.comp_eq le_rfl hs hst]

end EvolutionSystem

/-! ### 3. Asymptotic Merging, Weak Convergence, and Limiting-Law Identification -/

section MergingAndWeakConvergence

private lemma integrable_twoParamSemigroupOp_of_bounded {E : Type*} [MeasurableSpace E]
    (Q : ℝ → ℝ → Kernel E E) (s t : ℝ) [IsMarkovKernel (Q s t)]
    (μ : Measure E) [IsFiniteMeasure μ]
    {h : E → ℝ} (hm : Measurable h) {C : ℝ} (hbdd : ∀ y, |h y| ≤ C) :
    Integrable (twoParamSemigroupOp Q s t h) μ := by
  refine Integrable.of_bound (measurable_twoParamSemigroupOp Q s t hm).aestronglyMeasurable C ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_twoParamSemigroupOp_le Q s t hbdd x

section MeasurableMerging

variable {E : Type*} [MeasurableSpace E]

/-- **Pointwise merging + evolution convergence (measurable form)**: for a fixed observable
`h` that is measurable and uniformly bounded, if `∫ h ∂(μ t) → ∫ h ∂ν` along `atTop` and
`Q s t h x - Q s t h y → 0` pointwise for every `y`, then dominated convergence against `μ s`
yields `Q s t h x → ∫ h ∂ν`. -/
theorem tendsto_twoParamSemigroupOp_of_tendsto_evolution_measurable
    {Q : ℝ → ℝ → Kernel E E} {μ : ℝ → Measure E} {ν : Measure E}
    (hQ : IsTwoParamMarkovSemigroup Q) (hμ : IsEvolutionSystemOfMeasures Q μ)
    {s : ℝ} (hs : 0 ≤ s) (x : E) {h : E → ℝ} (hm : Measurable h) {C : ℝ}
    (hbdd : ∀ z, |h z| ≤ C)
    (hμ_lim : Tendsto (fun t ↦ ∫ z, h z ∂(μ t)) atTop (𝓝 (∫ z, h z ∂ν)))
    (hmerge : ∀ y : E,
      Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x - twoParamSemigroupOp Q s t h y)
        atTop (𝓝 0)) :
    Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x) atTop (𝓝 (∫ z, h z ∂ν)) := by
  have : IsProbabilityMeasure (μ s) := hμ.isProbabilityMeasure hs
  have hF_meas : ∀ᶠ t in atTop,
      AEStronglyMeasurable
        (fun y ↦ twoParamSemigroupOp Q s t h x - twoParamSemigroupOp Q s t h y) (μ s) := by
    filter_upwards with t
    exact (stronglyMeasurable_const.sub
      (stronglyMeasurable_twoParamSemigroupOp Q s t hm.stronglyMeasurable)).aestronglyMeasurable
  have hF_bound : ∃ B : ℝ, ∀ᶠ t in atTop,
      ∀ᵐ y ∂(μ s), ‖twoParamSemigroupOp Q s t h x - twoParamSemigroupOp Q s t h y‖ ≤ B := by
    refine ⟨2 * C, eventually_ge_atTop s |>.mono fun t ht ↦ ae_of_all _ fun y ↦ ?_⟩
    have : IsMarkovKernel (Q s t) := hQ.isMarkovKernel hs ht
    rw [Real.norm_eq_abs]
    have hx := abs_twoParamSemigroupOp_le Q s t hbdd x
    have hy := abs_twoParamSemigroupOp_le Q s t hbdd y
    exact (abs_sub _ _).trans (by linarith)
  have hdom := tendsto_integral_filter_of_norm_le_const (μ := μ s) (f := fun _ : E ↦ (0 : ℝ))
    hF_meas hF_bound (ae_of_all _ hmerge)
  simp only [integral_zero] at hdom
  have hdiff_lim :
      Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x - ∫ z, h z ∂(μ t)) atTop (𝓝 0) := by
    refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    have : IsMarkovKernel (Q s t) := hQ.isMarkovKernel hs ht
    have hint_y : Integrable (twoParamSemigroupOp Q s t h) (μ s) :=
      integrable_twoParamSemigroupOp_of_bounded Q s t (μ s) hm hbdd
    rw [integral_sub (integrable_const _) hint_y, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      hμ.integral_eq_of_bounded hs ht hm hbdd]
  simpa using hdiff_lim.add hμ_lim

/-- **Evolution-system uniqueness in weak difference (measurable form)**: if `μ₁, μ₂` are two
evolution systems of measures for `Q` and `Q 0 t h x - Q 0 t h y → 0` for all `x, y : E`, then
`∫ h ∂(μ₁ t) - ∫ h ∂(μ₂ t) → 0` as `t → ∞`. -/
theorem tendsto_integral_sub_of_evolution_of_merging_measurable
    {Q : ℝ → ℝ → Kernel E E} {μ₁ μ₂ : ℝ → Measure E}
    (hQ : IsTwoParamMarkovSemigroup Q)
    (hμ₁ : IsEvolutionSystemOfMeasures Q μ₁) (hμ₂ : IsEvolutionSystemOfMeasures Q μ₂)
    {h : E → ℝ} (hm : Measurable h) {C : ℝ} (hbdd : ∀ z, |h z| ≤ C)
    (hmerge : ∀ x y : E,
      Tendsto (fun t ↦ twoParamSemigroupOp Q 0 t h x - twoParamSemigroupOp Q 0 t h y)
        atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ z, h z ∂(μ₁ t) - ∫ z, h z ∂(μ₂ t)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ₁ 0) := hμ₁.isProbabilityMeasure le_rfl
  have : IsProbabilityMeasure (μ₂ 0) := hμ₂.isProbabilityMeasure le_rfl
  let π : Measure (E × E) := (μ₁ 0).prod (μ₂ 0)
  have hF_meas : ∀ᶠ t in atTop,
      AEStronglyMeasurable
        (fun p : E × E ↦
          twoParamSemigroupOp Q 0 t h p.1 - twoParamSemigroupOp Q 0 t h p.2) π := by
    filter_upwards with t
    have hmOp := measurable_twoParamSemigroupOp Q 0 t hm
    exact ((hmOp.comp measurable_fst).sub (hmOp.comp measurable_snd)).aestronglyMeasurable
  have hF_bound : ∃ B : ℝ, ∀ᶠ t in atTop,
      ∀ᵐ p ∂π, ‖twoParamSemigroupOp Q 0 t h p.1 - twoParamSemigroupOp Q 0 t h p.2‖ ≤ B := by
    refine ⟨2 * C, eventually_ge_atTop 0 |>.mono fun t ht ↦ ae_of_all _ fun p ↦ ?_⟩
    have : IsMarkovKernel (Q 0 t) := hQ.isMarkovKernel le_rfl ht
    rw [Real.norm_eq_abs]
    have h1 := abs_twoParamSemigroupOp_le Q 0 t hbdd p.1
    have h2 := abs_twoParamSemigroupOp_le Q 0 t hbdd p.2
    exact (abs_sub _ _).trans (by linarith)
  have hdom := tendsto_integral_filter_of_norm_le_const (μ := π)
    (f := fun _ : E × E ↦ (0 : ℝ)) hF_meas hF_bound (ae_of_all _ fun p ↦ hmerge p.1 p.2)
  simp only [integral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have : IsMarkovKernel (Q 0 t) := hQ.isMarkovKernel le_rfl ht
  have hmOp := measurable_twoParamSemigroupOp Q 0 t hm
  have hint1 : Integrable (fun p : E × E ↦ twoParamSemigroupOp Q 0 t h p.1) π := by
    refine Integrable.of_bound (hmOp.comp measurable_fst).aestronglyMeasurable C ?_
    exact ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_twoParamSemigroupOp_le Q 0 t hbdd p.1
  have hint2 : Integrable (fun p : E × E ↦ twoParamSemigroupOp Q 0 t h p.2) π := by
    refine Integrable.of_bound (hmOp.comp measurable_snd).aestronglyMeasurable C ?_
    exact ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_twoParamSemigroupOp_le Q 0 t hbdd p.2
  have hfst : ∫ p : E × E, twoParamSemigroupOp Q 0 t h p.1 ∂π =
      ∫ x, twoParamSemigroupOp Q 0 t h x ∂(μ₁ 0) := by
    have hmap : π.map Prod.fst = μ₁ 0 := by simp [π]
    rw [← hmap, integral_map measurable_fst.aemeasurable hmOp.aestronglyMeasurable]
  have hsnd : ∫ p : E × E, twoParamSemigroupOp Q 0 t h p.2 ∂π =
      ∫ y, twoParamSemigroupOp Q 0 t h y ∂(μ₂ 0) := by
    have hmap : π.map Prod.snd = μ₂ 0 := by simp [π]
    rw [← hmap, integral_map measurable_snd.aemeasurable hmOp.aestronglyMeasurable]
  rw [integral_sub hint1 hint2, hfst, hsnd,
    hμ₁.integral_eq_of_bounded le_rfl ht hm hbdd,
    hμ₂.integral_eq_of_bounded le_rfl ht hm hbdd]

end MeasurableMerging

section TopologicalWeakConvergence

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Asymptotic merging + evolution-system weak convergence** (`E →ᵇ ℝ` form): if `μ` is an
evolution system of measures for `Q` converging weakly to `ν` and trajectories starting at `x`
and `y` merge at `s ≥ 0` in bounded continuous observables, then `Q s t x` converges weakly to
`ν` as `t → ∞`. -/
theorem tendsto_twoParamSemigroupOp_of_tendsto_evolution
    {Q : ℝ → ℝ → Kernel E E} {μ : ℝ → Measure E} {ν : Measure E}
    (hQ : IsTwoParamMarkovSemigroup Q) (hμ : IsEvolutionSystemOfMeasures Q μ)
    {s : ℝ} (hs : 0 ≤ s) (x : E)
    (hμ_lim : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ t)) atTop (𝓝 (∫ z, h z ∂ν)))
    (hmerge : ∀ (h : E →ᵇ ℝ) (y : E),
      Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x - twoParamSemigroupOp Q s t h y)
        atTop (𝓝 0)) :
    ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x) atTop (𝓝 (∫ z, h z ∂ν)) :=
  fun h ↦ tendsto_twoParamSemigroupOp_of_tendsto_evolution_measurable hQ hμ hs x
    h.continuous.measurable (fun z ↦ (Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm z))
    (hμ_lim h) (hmerge h)

/-- **`ProbabilityMeasure E` weak-convergence corollary** of
`ProbabilityTheory.tendsto_twoParamSemigroupOp_of_tendsto_evolution` for any family
`p : ℝ → ProbabilityMeasure E` eventually agreeing with `Q s t x`. -/
theorem tendsto_probMeasure_of_tendsto_evolution
    {Q : ℝ → ℝ → Kernel E E} {μ : ℝ → Measure E} {ν : Measure E} [IsProbabilityMeasure ν]
    (hQ : IsTwoParamMarkovSemigroup Q) (hμ : IsEvolutionSystemOfMeasures Q μ)
    {s : ℝ} (hs : 0 ≤ s) (x : E) {p : ℝ → ProbabilityMeasure E}
    (hp : ∀ᶠ t in atTop, (p t : Measure E) = Q s t x)
    (hμ_lim : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ t)) atTop (𝓝 (∫ z, h z ∂ν)))
    (hmerge : ∀ (h : E →ᵇ ℝ) (y : E),
      Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x - twoParamSemigroupOp Q s t h y)
        atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 ν.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro h
  refine (tendsto_twoParamSemigroupOp_of_tendsto_evolution hQ hμ hs x hμ_lim hmerge h).congr' ?_
  filter_upwards [hp] with t ht
  rw [twoParamSemigroupOp_apply, ht]

/-- **Canonical `ProbabilityMeasure E` weak-convergence theorem** for
`t ↦ (Q s (max s t) x).toProbabilityMeasure` under evolution-system weak convergence and
point-merging. -/
theorem tendsto_probMeasure_max_of_tendsto_evolution
    {Q : ℝ → ℝ → Kernel E E} {μ : ℝ → Measure E} {ν : Measure E} [IsProbabilityMeasure ν]
    (hQ : IsTwoParamMarkovSemigroup Q) (hμ : IsEvolutionSystemOfMeasures Q μ)
    {s : ℝ} (hs : 0 ≤ s) (x : E)
    (hμ_lim : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ t)) atTop (𝓝 (∫ z, h z ∂ν)))
    (hmerge : ∀ (h : E →ᵇ ℝ) (y : E),
      Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x - twoParamSemigroupOp Q s t h y)
        atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      have : IsProbabilityMeasure (Q s (max s t) x) :=
        (hQ.isMarkovKernel hs (le_max_left s t)).isProbabilityMeasure x
      (Q s (max s t) x).toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure) := by
  refine tendsto_probMeasure_of_tendsto_evolution hQ hμ hs x ?_ hμ_lim hmerge
  filter_upwards [eventually_ge_atTop s] with t ht
  simp [max_eq_right ht]

/-- **Evolution-system uniqueness in weak difference** (`E →ᵇ ℝ` form): if `μ₁, μ₂` are
evolution systems of measures for `Q` and `Q 0 t h x - Q 0 t h y → 0` for all `h : E →ᵇ ℝ` and
`x, y : E`, then `∫ h ∂(μ₁ t) - ∫ h ∂(μ₂ t) → 0` for all `h : E →ᵇ ℝ`. -/
theorem tendsto_integral_sub_of_evolution_of_merging
    {Q : ℝ → ℝ → Kernel E E} {μ₁ μ₂ : ℝ → Measure E}
    (hQ : IsTwoParamMarkovSemigroup Q)
    (hμ₁ : IsEvolutionSystemOfMeasures Q μ₁) (hμ₂ : IsEvolutionSystemOfMeasures Q μ₂)
    (hmerge : ∀ (h : E →ᵇ ℝ) (x y : E),
      Tendsto (fun t ↦ twoParamSemigroupOp Q 0 t h x - twoParamSemigroupOp Q 0 t h y)
        atTop (𝓝 0)) :
    ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ₁ t) - ∫ z, h z ∂(μ₂ t)) atTop (𝓝 0) :=
  fun h ↦ tendsto_integral_sub_of_evolution_of_merging_measurable hQ hμ₁ hμ₂
    h.continuous.measurable (fun z ↦ (Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm z))
    (hmerge h)

/-- Pushing forward an initial probability measure `μ₀` along an autonomous Markov semigroup `P`
whose point transitions converge weakly to `ν` yields weak convergence `(P t) ∘ₘ μ₀ → ν`. -/
theorem tendsto_integral_comp_of_semigroup_tendsto
    {P : ℝ → Kernel E E} {μ₀ ν : Measure E} [IsProbabilityMeasure μ₀]
    (hP : IsMarkovSemigroup P)
    (hP_lim : ∀ (x : E) (h : E →ᵇ ℝ),
      Tendsto (fun t ↦ ∫ y, h y ∂(P t x)) atTop (𝓝 (∫ y, h y ∂ν))) :
    ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ y, h y ∂((P t) ∘ₘ μ₀)) atTop (𝓝 (∫ y, h y ∂ν)) := by
  intro h
  have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (fun x ↦ ∫ y, h y ∂(P t x)) μ₀ := by
    filter_upwards with t
    exact h.continuous.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  have hF_bound : ∃ B : ℝ, ∀ᶠ t in atTop, ∀ᵐ x ∂μ₀, ‖∫ y, h y ∂(P t x)‖ ≤ B := by
    refine ⟨‖h‖, eventually_ge_atTop 0 |>.mono fun t ht ↦ ae_of_all _ fun x ↦ ?_⟩
    have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
    exact h.norm_integral_le_norm (P t x)
  have hdom := tendsto_integral_filter_of_norm_le_const (μ := μ₀)
    (f := fun _ : E ↦ ∫ y, h y ∂ν) hF_meas hF_bound (ae_of_all _ fun x ↦ hP_lim x h)
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
  have hint : Integrable h ((P t) ∘ₘ μ₀) := h.integrable ((P t) ∘ₘ μ₀)
  have hcomp : (P t) ∘ₘ μ₀ = ((P t) ∘ₖ Kernel.const Unit μ₀) () :=
    Measure.comp_eq_comp_const_apply
  rw [hcomp] at hint ⊢
  simpa only [Kernel.const_apply] using (Kernel.integral_comp hint).symm

end TopologicalWeakConvergence

section LimitIdentification

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [HasOuterApproxClosed E] [BorelSpace E]

/-- **Uniqueness of weak limits for measure families agreeing on `[0, ∞)`**: if `μ₁ t = μ₂ t` for
all `t ≥ 0` and `μ₁`, `μ₂` converge weakly to finite Borel measures `ρ̄`, `ν`, then `ρ̄ = ν`. -/
theorem eq_of_eq_on_nonneg_of_tendsto_integral
    {μ₁ μ₂ : ℝ → Measure E} {ρbar ν : Measure E}
    [IsFiniteMeasure ρbar] [IsFiniteMeasure ν]
    (heq : ∀ t ≥ 0, μ₁ t = μ₂ t)
    (h₁ : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ₁ t)) atTop (𝓝 (∫ z, h z ∂ρbar)))
    (h₂ : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ₂ t)) atTop (𝓝 (∫ z, h z ∂ν))) :
    ρbar = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ ?_
  have h₁' : Tendsto (fun t ↦ ∫ z, h z ∂(μ₂ t)) atTop (𝓝 (∫ z, h z ∂ρbar)) :=
    (h₁ h).congr' ((eventually_ge_atTop 0).mono fun t ht ↦ by rw [heq t ht])
  exact tendsto_nhds_unique h₁' (h₂ h)

/-- **Uniqueness of weak limits in `ProbabilityMeasure E`**: along any nontrivial filter `l`,
eventually equal sequences of probability measures have the same weak limit via
`MeasureTheory.ProbabilityMeasure.t2Space`. -/
theorem eq_of_tendsto_probMeasure_of_eventuallyEq
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {p₁ p₂ : ι → ProbabilityMeasure E} {ρbar ν : ProbabilityMeasure E}
    (heq : p₁ =ᶠ[l] p₂) (h₁ : Tendsto p₁ l (𝓝 ρbar)) (h₂ : Tendsto p₂ l (𝓝 ν)) :
    ρbar = ν :=
  tendsto_nhds_unique (h₁.congr' heq) h₂

/-- **Autonomous limiting-law identification**: if `μ₁ t = μ₂ t` for `t ≥ 0` with weak limits
`ρ̄` and `ν`, and `ν` is the unique invariant probability measure of `P` with `P t x → ν` weakly,
then `ρ̄ = ν`, `ρ̄` is the unique invariant probability measure of `P`, and `P t x → ρ̄` weakly for
every `x : E`. -/
theorem eq_and_unique_invariant_of_semigroup_tendsto_of_eq
    {μ₁ μ₂ : ℝ → Measure E} {ρbar ν : Measure E} {P : ℝ → Kernel E E}
    [IsProbabilityMeasure ρbar] [IsProbabilityMeasure ν]
    (heq : ∀ t ≥ 0, μ₁ t = μ₂ t)
    (h₁ : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ₁ t)) atTop (𝓝 (∫ z, h z ∂ρbar)))
    (h₂ : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ₂ t)) atTop (𝓝 (∫ z, h z ∂ν)))
    (hν_inv : ∀ t ≥ 0, (P t).Invariant ν)
    (hν_uniq : ∀ π : Measure E, IsProbabilityMeasure π → (∀ t ≥ 0, (P t).Invariant π) → π = ν)
    (hP_lim : ∀ (x : E) (h : E →ᵇ ℝ),
      Tendsto (fun t ↦ ∫ y, h y ∂(P t x)) atTop (𝓝 (∫ y, h y ∂ν))) :
    ρbar = ν ∧ (∀ t ≥ 0, (P t).Invariant ρbar) ∧
      (∀ π : Measure E, IsProbabilityMeasure π → (∀ t ≥ 0, (P t).Invariant π) → π = ρbar) ∧
      (∀ (x : E) (h : E →ᵇ ℝ),
        Tendsto (fun t ↦ ∫ y, h y ∂(P t x)) atTop (𝓝 (∫ y, h y ∂ρbar))) := by
  have hρν : ρbar = ν := eq_of_eq_on_nonneg_of_tendsto_integral heq h₁ h₂
  subst hρν
  exact ⟨rfl, hν_inv, hν_uniq, hP_lim⟩

/-- **Evolution-system / autonomous semigroup limiting-law identification**: if `P` is a
continuous-time Markov semigroup whose point transitions converge weakly to its unique invariant
probability measure `ν`, and `μ` is an evolution system of measures for
`twoParamSemigroupOfSemigroup P` converging weakly to a probability measure `ρ̄`, then `ρ̄ = ν`,
`ρ̄` is the unique invariant probability measure of `P`, and `P t x → ρ̄` weakly for every `x`. -/
theorem eq_and_unique_invariant_of_esm_semigroup
    {P : ℝ → Kernel E E} {μ : ℝ → Measure E} {ρbar ν : Measure E}
    [IsProbabilityMeasure ρbar] [IsProbabilityMeasure ν]
    (hP : IsMarkovSemigroup P)
    (hμ : IsEvolutionSystemOfMeasures (twoParamSemigroupOfSemigroup P) μ)
    (hμ_lim : ∀ h : E →ᵇ ℝ, Tendsto (fun t ↦ ∫ z, h z ∂(μ t)) atTop (𝓝 (∫ z, h z ∂ρbar)))
    (hν_inv : ∀ t ≥ 0, (P t).Invariant ν)
    (hν_uniq : ∀ π : Measure E, IsProbabilityMeasure π → (∀ t ≥ 0, (P t).Invariant π) → π = ν)
    (hP_lim : ∀ (x : E) (h : E →ᵇ ℝ),
      Tendsto (fun t ↦ ∫ y, h y ∂(P t x)) atTop (𝓝 (∫ y, h y ∂ν))) :
    ρbar = ν ∧ (∀ t ≥ 0, (P t).Invariant ρbar) ∧
      (∀ π : Measure E, IsProbabilityMeasure π → (∀ t ≥ 0, (P t).Invariant π) → π = ρbar) ∧
      (∀ (x : E) (h : E →ᵇ ℝ),
        Tendsto (fun t ↦ ∫ y, h y ∂(P t x)) atTop (𝓝 (∫ y, h y ∂ρbar))) := by
  have : IsProbabilityMeasure (μ 0) := hμ.isProbabilityMeasure le_rfl
  refine eq_and_unique_invariant_of_semigroup_tendsto_of_eq (μ₁ := μ)
    (μ₂ := fun t ↦ (P t) ∘ₘ (μ 0)) (fun t ht ↦ ?_) hμ_lim
    (tendsto_integral_comp_of_semigroup_tendsto hP hP_lim) hν_inv hν_uniq hP_lim
  simpa [twoParamSemigroupOfSemigroup_def] using (hμ.comp_eq le_rfl ht).symm

end LimitIdentification

end MergingAndWeakConvergence

/-! ### 4. Two-Parameter Reset Semigroup and Examples on `Bool` -/

section Witnesses

section ResetTwoParam

variable {E : Type*} [MeasurableSpace E]

/-- **Rate-`1` two-parameter reset semigroup** with target measure `ν`:
`resetTwoParamSemigroup ν s t = resetMixtureKernel (1 - Real.exp (-(t - s))) ν`. -/
@[expose]
def resetTwoParamSemigroup (ν : Measure E) (s t : ℝ) : Kernel E E :=
  resetMixtureKernel (1 - Real.exp (-(t - s))) ν

/-- Definitional unfolding of `ProbabilityTheory.resetTwoParamSemigroup`. -/
theorem resetTwoParamSemigroup_def (ν : Measure E) (s t : ℝ) :
    resetTwoParamSemigroup ν s t = resetMixtureKernel (1 - Real.exp (-(t - s))) ν := rfl

/-- Pointwise evaluation of `ProbabilityTheory.resetTwoParamSemigroup`. -/
@[simp, grind =]
theorem resetTwoParamSemigroup_apply (ν : Measure E) (s t : ℝ) (x : E) :
    resetTwoParamSemigroup ν s t x =
      ENNReal.ofReal (Real.exp (-(t - s))) • Measure.dirac x +
        ENNReal.ofReal (1 - Real.exp (-(t - s))) • ν := by
  rw [resetTwoParamSemigroup_def, resetMixtureKernel_apply, sub_sub_cancel]

/-- Identification of `ProbabilityTheory.resetTwoParamSemigroup` with the time-homogeneous
embedding of `ProbabilityTheory.resetSemigroup`. -/
theorem resetTwoParamSemigroup_eq_twoParamSemigroupOfSemigroup (ν : Measure E) :
    resetTwoParamSemigroup ν = twoParamSemigroupOfSemigroup (resetSemigroup ν) := rfl

/-- For every probability measure `ν`, `resetTwoParamSemigroup ν` is a two-parameter Markov
semigroup. -/
theorem isTwoParamMarkovSemigroup_resetTwoParamSemigroup (ν : Measure E)
    [IsProbabilityMeasure ν] :
    IsTwoParamMarkovSemigroup (resetTwoParamSemigroup ν) :=
  isTwoParamMarkovSemigroup_twoParamSemigroupOfSemigroup (isMarkovSemigroup_resetSemigroup ν)

/-- For every probability measure `ν`, the constant family `fun _ ↦ ν` is an evolution system of
measures for `resetTwoParamSemigroup ν`. -/
theorem isEvolutionSystemOfMeasures_const_resetTwoParamSemigroup (ν : Measure E)
    [IsProbabilityMeasure ν] :
    IsEvolutionSystemOfMeasures (resetTwoParamSemigroup ν) (fun _ ↦ ν) :=
  isEvolutionSystemOfMeasures_const_of_invariant fun _ ht ↦ invariant_resetSemigroup ν ht

/-- Exact transition expectation formula for `ProbabilityTheory.resetTwoParamSemigroup` when
`s ≤ t`. -/
theorem twoParamSemigroupOp_resetTwoParamSemigroup (ν : Measure E)
    {s t : ℝ} (hst : s ≤ t) {h : E → ℝ} (hm : Measurable h) (hh : Integrable h ν) (x : E) :
    twoParamSemigroupOp (resetTwoParamSemigroup ν) s t h x =
      Real.exp (-(t - s)) * h x + (1 - Real.exp (-(t - s))) * ∫ y, h y ∂ν := by
  have h1 : 0 ≤ 1 - Real.exp (-(t - s)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hdir : Integrable h (ENNReal.ofReal (Real.exp (-(t - s))) • Measure.dirac x) :=
    (integrable_dirac' hm.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hν' : Integrable h (ENNReal.ofReal (1 - Real.exp (-(t - s))) • ν) :=
    hh.smul_measure ENNReal.ofReal_lt_top.ne
  rw [twoParamSemigroupOp_apply, resetTwoParamSemigroup_apply,
    integral_add_measure hdir hν', integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal h1,
    smul_eq_mul, smul_eq_mul, integral_dirac' h x hm.stronglyMeasurable]

private lemma tendsto_exp_neg_sub (s : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(t - s))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (-s)
    tendsto_id))

/-- Pointwise convergence of `ProbabilityTheory.resetTwoParamSemigroup` expectations to `∫ h ∂ν`
as `t → ∞`. -/
theorem tendsto_twoParamSemigroupOp_resetTwoParamSemigroup (ν : Measure E)
    (s : ℝ) {h : E → ℝ} (hm : Measurable h) (hh : Integrable h ν) (x : E) :
    Tendsto (fun t ↦ twoParamSemigroupOp (resetTwoParamSemigroup ν) s t h x) atTop
      (𝓝 (∫ y, h y ∂ν)) := by
  have hexp := tendsto_exp_neg_sub s
  have hlim : Tendsto
      (fun t ↦ Real.exp (-(t - s)) * h x + (1 - Real.exp (-(t - s))) * ∫ y, h y ∂ν)
      atTop (𝓝 (0 * h x + (1 - 0) * ∫ y, h y ∂ν)) :=
    (hexp.mul_const (h x)).add ((tendsto_const_nhds.sub hexp).mul_const (∫ y, h y ∂ν))
  rw [zero_mul, sub_zero, one_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact (twoParamSemigroupOp_resetTwoParamSemigroup ν ht hm hh x).symm

/-- Asymptotic point-merging for `ProbabilityTheory.resetTwoParamSemigroup`:
`twoParamSemigroupOp (resetTwoParamSemigroup ν) s t h x -
twoParamSemigroupOp (resetTwoParamSemigroup ν) s t h y → 0` as `t → ∞`. -/
theorem tendsto_twoParamSemigroupOp_sub_resetTwoParamSemigroup (ν : Measure E)
    (s : ℝ) {h : E → ℝ} (hm : Measurable h) (hh : Integrable h ν)
    (x y : E) :
    Tendsto (fun t ↦ twoParamSemigroupOp (resetTwoParamSemigroup ν) s t h x -
        twoParamSemigroupOp (resetTwoParamSemigroup ν) s t h y) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_twoParamSemigroupOp_resetTwoParamSemigroup ν s hm hh x).sub
      (tendsto_twoParamSemigroupOp_resetTwoParamSemigroup ν s hm hh y)

/-- `ProbabilityMeasure E` weak convergence of `ProbabilityTheory.resetTwoParamSemigroup` to `ν`
as `t → ∞`. -/
theorem tendsto_probMeasure_resetTwoParamSemigroup [TopologicalSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 ≤ s) (x : E) :
    Tendsto (fun t : ℝ ↦
      have : IsProbabilityMeasure (resetTwoParamSemigroup ν s (max s t) x) :=
        ((isTwoParamMarkovSemigroup_resetTwoParamSemigroup ν).isMarkovKernel hs
          (le_max_left s t)).isProbabilityMeasure x
      (resetTwoParamSemigroup ν s (max s t) x).toProbabilityMeasure)
      atTop (𝓝 ν.toProbabilityMeasure) := by
  refine tendsto_probMeasure_max_of_tendsto_evolution
    (isTwoParamMarkovSemigroup_resetTwoParamSemigroup ν)
    (isEvolutionSystemOfMeasures_const_resetTwoParamSemigroup ν) hs x
    (fun _ ↦ tendsto_const_nhds) fun h y ↦
      tendsto_twoParamSemigroupOp_sub_resetTwoParamSemigroup ν s h.continuous.measurable
        (h.integrable ν) x y

end ResetTwoParam

section BoolWitnesses

/-- Example on `Bool`: `resetTwoParamSemigroup (Measure.dirac false)` is a two-parameter Markov
semigroup on the nontrivial space `Bool` admitting the constant evolution system
`fun _ ↦ Measure.dirac false`, asymptotic point-merging, and weak convergence to
`Measure.dirac false`. -/
theorem exists_resetTwoParamSemigroup_weak_convergent_bool :
    ∃ (Q : ℝ → ℝ → Kernel Bool Bool) (μ : ℝ → Measure Bool) (ν : Measure Bool),
      Nontrivial Bool ∧ IsTwoParamMarkovSemigroup Q ∧ IsEvolutionSystemOfMeasures Q μ ∧
      IsProbabilityMeasure ν ∧
      (∀ (s : ℝ) (h : Bool →ᵇ ℝ) (x y : Bool), 0 ≤ s →
        Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x - twoParamSemigroupOp Q s t h y)
          atTop (𝓝 0)) ∧
      (∀ (s : ℝ) (h : Bool →ᵇ ℝ) (x : Bool), 0 ≤ s →
        Tendsto (fun t ↦ twoParamSemigroupOp Q s t h x) atTop (𝓝 (∫ z, h z ∂ν))) := by
  let ν : Measure Bool := Measure.dirac false
  let Q : ℝ → ℝ → Kernel Bool Bool := resetTwoParamSemigroup ν
  refine ⟨Q, fun _ ↦ ν, ν, inferInstance,
    isTwoParamMarkovSemigroup_resetTwoParamSemigroup ν,
    isEvolutionSystemOfMeasures_const_resetTwoParamSemigroup ν,
    inferInstance, fun s h x y _ ↦ ?_, fun s h x _ ↦ ?_⟩
  · exact tendsto_twoParamSemigroupOp_sub_resetTwoParamSemigroup ν s
      h.continuous.measurable (h.integrable ν) x y
  · exact tendsto_twoParamSemigroupOp_resetTwoParamSemigroup ν s
      h.continuous.measurable (h.integrable ν) x

/-- Counterexample to uniqueness of evolution systems without merging: on `Bool`, the constant
identity semigroup `fun _ _ ↦ Kernel.id` is a two-parameter Markov semigroup admitting two distinct
constant evolution systems `fun _ ↦ Measure.dirac true` and `fun _ ↦ Measure.dirac false`. -/
theorem not_unique_esm_const_id_bool :
    IsTwoParamMarkovSemigroup (fun _ _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) ∧
      ∃ μ₁ μ₂ : ℝ → Measure Bool,
        IsEvolutionSystemOfMeasures (fun _ _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) μ₁ ∧
        IsEvolutionSystemOfMeasures (fun _ _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) μ₂ ∧
        μ₁ 0 ≠ μ₂ 0 := by
  refine ⟨isTwoParamMarkovSemigroup_const_id, fun _ ↦ Measure.dirac true,
    fun _ ↦ Measure.dirac false, ⟨fun _ _ ↦ inferInstance, fun _ _ _ _ ↦ Measure.id_comp⟩,
    ⟨fun _ _ ↦ inferInstance, fun _ _ _ _ ↦ Measure.id_comp⟩, fun heq ↦ ?_⟩
  have h := congrArg (fun m : Measure Bool ↦ m {true}) heq
  simp at h

/-- Counterexample to `ProbabilityTheory.IsTwoParamMarkovSemigroup`: on `Bool`, the constant
Dirac kernel family `fun _ _ ↦ Kernel.const Bool (Measure.dirac false)` fails the diagonal axiom
`Q 0 0 = Kernel.id`. -/
theorem not_isTwoParamMarkovSemigroup_const_dirac_bool :
    ¬ IsTwoParamMarkovSemigroup (fun _ _ : ℝ ↦ Kernel.const Bool (Measure.dirac false)) := by
  intro h
  have h0 := congrArg (fun κ : Kernel Bool Bool ↦ κ true {true}) (h.self_eq_id le_rfl)
  simp [Kernel.id_apply] at h0

/-- Counterexample to `ProbabilityTheory.IsEvolutionSystemOfMeasures`: on `Bool`,
`fun _ ↦ Measure.dirac true` is not an evolution system of measures for
`resetTwoParamSemigroup (Measure.dirac false)`. -/
theorem not_isEvolutionSystemOfMeasures_resetTwoParamSemigroup_bool :
    ¬ IsEvolutionSystemOfMeasures
      (resetTwoParamSemigroup (Measure.dirac false)) (fun _ : ℝ ↦ Measure.dirac true) := by
  intro h
  have h01 := congrArg (fun m : Measure Bool ↦ m {false}) (h.comp_eq le_rfl zero_le_one)
  have hcomp : resetTwoParamSemigroup (Measure.dirac false) 0 1 ∘ₘ Measure.dirac true =
      resetTwoParamSemigroup (Measure.dirac false) 0 1 true :=
    Measure.dirac_bind (resetTwoParamSemigroup (Measure.dirac false) 0 1).measurable true
  rw [hcomp, resetTwoParamSemigroup_apply] at h01
  simp at h01
  linarith

end BoolWitnesses

end Witnesses

end ProbabilityTheory
