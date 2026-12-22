module

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovChain.PotentialTheory
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Probability.MarkovChain.Examples.Absorbing

import TauCeti.Probability.Kernel.Invariance

/-!
# Doubly Stochastic Kernels, Taboo-Harmonic Transience, and $L^p$ Transition Operators

This module develops four connected pieces of discrete-time Markov-chain and operator theory on a
countable measurable state space `(S, 𝒮)` with measurable singletons:

1. **Doubly stochastic kernels**: A transition kernel `κ : Kernel S S` is doubly stochastic
   (`Kernel.IsDoublyStochastic κ`) if every column sums to `1`, i.e., `∀ y, ∑' x, κ x {y} = 1`.
   On a countable space this is equivalent to invariance of counting measure `Measure.count`.
   Using uniqueness of invariant measures up to scaling
   (`Kernel.Invariant.eq_smul_cycleOccupation`), at a recurrent state `x` of an irreducible doubly
   stochastic Markov kernel the cycle occupation measure `κ.cycleOccupation x` equals
   `Measure.count`; consequently, on an infinite state space such a kernel admits no invariant
   probability measure, has no positive recurrent state, and makes every recurrent state null
   recurrent.
2. **Taboo-harmonic transience criterion** (Lawler Ch. 2; Ouvrard Cor. 16.48): A real-valued
   function `v : S → ℝ` is taboo-harmonic for `κ` at `x₀` (`Kernel.IsTabooHarmonic κ x₀ v`) if
   `0 ≤ v x ≤ 1` for all `x ≠ x₀`, `∃ x ≠ x₀, 0 < v x`, and
   `v x = ∑' y, if y = x₀ then 0 else (κ x {y}).toReal * v y` for all `x ≠ x₀`. For an irreducible
   Markov kernel `κ`, `κ.IsTransient x₀ ↔ ∃ v, κ.IsTabooHarmonic x₀ v`.
3. **Superharmonic constancy on irreducible recurrent chains**: Every nonnegative `ℝ≥0∞`-valued
   superharmonic function — and in particular every bounded nonnegative real superharmonic
   function — on an irreducible recurrent Markov chain is constant.
4. **Bounded Markov transition operators on `lp (fun _ : S ↦ ℂ) α` and block spectral identity**:
   Every Markov kernel `κ` defines a contraction `Kernel.transitionLinftyCLM κ` on `ℓ^∞(S, ℂ)` with
   spectrum in `Metric.closedBall 0 1`. Under the column-sum bound `∀ y, ∑' x, κ x {y} ≤ C`
   (`C : ℝ≥0`), Schur's test / Hölder's inequality yields a bounded linear operator
   `Kernel.transitionLpCLM κ α hC` on `ℓ^α(S, ℂ)` (`1 ≤ α ≤ ∞`) of norm at most
   `C ^ (1 / α.toReal)`, which is a contraction with spectrum in `Metric.closedBall 0 1` whenever
   `C ≤ 1` (in particular for doubly stochastic kernels). A general algebraic block-diagonalization
   identity `spectrum.eq_of_block_decomp` (specialized to
   `ContinuousLinearMap.spectrum_eq_of_block_decomp`) shows that a finite direct-sum block operator
   `∑ i, P i ∘L S ∘L F i` has the same spectrum as its diagonal block `S`.

## Main declarations

* `ProbabilityTheory.Kernel.IsDoublyStochastic`,
  `ProbabilityTheory.Kernel.isDoublyStochastic_iff_invariant_count`,
  `ProbabilityTheory.Kernel.IsDoublyStochastic.invariant_count`,
  `ProbabilityTheory.Kernel.IsDoublyStochastic.cycleOccupation_eq_count`,
  `ProbabilityTheory.Kernel.IsDoublyStochastic.meanReturnTime_eq_count_univ`,
  `ProbabilityTheory.Kernel.IsDoublyStochastic.not_isPositiveRecurrent`,
  `ProbabilityTheory.Kernel.IsDoublyStochastic.not_exists_invariant_isProbabilityMeasure`,
  `ProbabilityTheory.Kernel.IsDoublyStochastic.isNullRecurrent_of_isRecurrent`.
* `ProbabilityTheory.Kernel.IsTabooHarmonic`,
  `ProbabilityTheory.Kernel.IsTransient.exists_isTabooHarmonic`,
  `ProbabilityTheory.Kernel.IsTabooHarmonic.isTransient`,
  `ProbabilityTheory.Kernel.isTransient_iff_exists_isTabooHarmonic`.
* `ProbabilityTheory.Kernel.IsSuperharmonic.eq_const_of_isRecurrent`,
  `ProbabilityTheory.Kernel.IsHarmonic.eq_const_of_isRecurrent`,
  `ProbabilityTheory.Kernel.eq_const_of_superharmonic_real_of_bddBelow`,
  `ProbabilityTheory.Kernel.eq_const_of_superharmonic_real`.
* `ProbabilityTheory.Kernel.transitionLinftyCLM`,
  `ProbabilityTheory.Kernel.norm_transitionLinftyCLM_le_one`,
  `ProbabilityTheory.Kernel.spectrum_transitionLinftyCLM_subset_closedBall`,
  `ProbabilityTheory.Kernel.transitionLpCLM`,
  `ProbabilityTheory.Kernel.transitionLpCLM_top_eq`,
  `ProbabilityTheory.Kernel.norm_transitionLpCLM_le`,
  `ProbabilityTheory.Kernel.spectrum_transitionLpCLM_subset_closedBall`.
* `spectrum.eq_of_block_decomp`, `ContinuousLinearMap.spectrum_eq_of_block_decomp`.
* Concrete `[Nontrivial]` witnesses: `ProbabilityTheory.Kernel.isDoublyStochastic_cycleKernel`,
  `ProbabilityTheory.Kernel.isDoublyStochastic_integerWalk_half`,
  `ProbabilityTheory.Kernel.not_isDoublyStochastic_absorbingChain`,
  `ProbabilityTheory.Kernel.exists_isTabooHarmonic_integerWalk_two_thirds`,
  `ProbabilityTheory.Kernel.not_exists_isTabooHarmonic_cycleKernel_two`,
  `ProbabilityTheory.Kernel.exists_nonconst_superharmonic_integerWalk_two_thirds`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory.Kernel

/-! ### 1. Doubly stochastic transition kernels -/

section DoublyStochastic

variable {S : Type*} [MeasurableSpace S]

/-- A transition kernel `κ : Kernel S S` is **doubly stochastic** if every column sums to `1`,
i.e., `∑' x : S, κ x {y} = 1` for every `y : S`. -/
def IsDoublyStochastic (κ : Kernel S S) : Prop :=
  ∀ y : S, ∑' x : S, κ x {y} = 1

/-- Definitional expansion of `ProbabilityTheory.Kernel.IsDoublyStochastic`. -/
theorem isDoublyStochastic_def (κ : Kernel S S) :
    κ.IsDoublyStochastic = (∀ y : S, ∑' x : S, κ x {y} = 1) := by rfl

/-- Characterization of `ProbabilityTheory.Kernel.IsDoublyStochastic`. -/
@[simp, grind =]
theorem isDoublyStochastic_iff {κ : Kernel S S} :
    κ.IsDoublyStochastic ↔ ∀ y : S, ∑' x : S, κ x {y} = 1 := by rfl

/-- Every singleton transition mass of a doubly stochastic kernel is finite. -/
theorem IsDoublyStochastic.apply_singleton_ne_top {κ : Kernel S S} (hκ : κ.IsDoublyStochastic)
    (x y : S) : κ x {y} ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hκ y ▸ le_tsum (fun z ↦ κ z {y}) x)

/-- For a doubly stochastic kernel, every column of real transition probabilities is summable. -/
theorem IsDoublyStochastic.summable_toReal {κ : Kernel S S} (hκ : κ.IsDoublyStochastic) (y : S) :
    Summable fun x : S ↦ (κ x {y}).toReal :=
  ENNReal.summable_toReal (by rw [hκ y]; exact ENNReal.one_ne_top)

/-- For a doubly stochastic kernel, every column of real transition probabilities sums to `1`. -/
theorem IsDoublyStochastic.tsum_toReal_eq_one {κ : Kernel S S} (hκ : κ.IsDoublyStochastic)
    (y : S) : ∑' x : S, (κ x {y}).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ hκ.apply_singleton_ne_top x y), hκ y, ENNReal.toReal_one]

/-- The identity kernel `Kernel.id` is doubly stochastic on any measurable space with measurable
singletons. -/
theorem isDoublyStochastic_id [MeasurableSingletonClass S] :
    (Kernel.id : Kernel S S).IsDoublyStochastic := by
  classical
  intro y
  rw [tsum_eq_single y]
  · simp [Kernel.id_apply]
  · intro x hx
    simp [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y), hx]

/-- On a countable measurable space with measurable singletons, a kernel is doubly stochastic if
and only if counting measure `Measure.count` is invariant under it. -/
theorem isDoublyStochastic_iff_invariant_count [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} : κ.IsDoublyStochastic ↔ κ.Invariant Measure.count := by
  rw [isDoublyStochastic_iff, invariant_iff_singleton]
  refine forall_congr' fun y ↦ ?_
  simp

/-- Counting measure `Measure.count` is invariant under every doubly stochastic kernel on a
countable space with measurable singletons. -/
theorem IsDoublyStochastic.invariant_count [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} (hκ : κ.IsDoublyStochastic) : κ.Invariant Measure.count :=
  isDoublyStochastic_iff_invariant_count.mp hκ

/-- The composition of two doubly stochastic kernels on a countable space is doubly stochastic. -/
theorem IsDoublyStochastic.comp [Countable S] [MeasurableSingletonClass S]
    {κ η : Kernel S S} (hκ : κ.IsDoublyStochastic) (hη : η.IsDoublyStochastic) :
    (κ ∘ₖ η).IsDoublyStochastic := by
  rw [isDoublyStochastic_iff_invariant_count, Invariant, ← Measure.comp_assoc,
    hη.invariant_count.def, hκ.invariant_count.def]

/-- Every `n`-fold power of a doubly stochastic kernel on a countable space is doubly stochastic. -/
theorem IsDoublyStochastic.pow [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} (hκ : κ.IsDoublyStochastic) (n : ℕ) : (κ ^ n).IsDoublyStochastic :=
  isDoublyStochastic_iff_invariant_count.mpr (hκ.invariant_count.pow n)

/-- At a recurrent state `x` of an irreducible doubly stochastic Markov kernel, the cycle
occupation measure coincides with counting measure `Measure.count`. -/
theorem IsDoublyStochastic.cycleOccupation_eq_count [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hκ : κ.IsDoublyStochastic) {x : S} (hx : κ.IsRecurrent x) :
    κ.cycleOccupation x = Measure.count := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have heq := hκ.invariant_count.eq_smul_cycleOccupation hx (by simp)
  simpa using heq.symm

/-- At a recurrent state `x` of an irreducible doubly stochastic Markov kernel, the mean return
time equals `Measure.count (Set.univ : Set S)`. -/
theorem IsDoublyStochastic.meanReturnTime_eq_count_univ [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hκ : κ.IsDoublyStochastic) {x : S} (hx : κ.IsRecurrent x) :
    κ.meanReturnTime x = Measure.count (Set.univ : Set S) := by
  rw [← cycleOccupation_univ, hκ.cycleOccupation_eq_count hx]

/-- On an infinite state space, no state of an irreducible doubly stochastic Markov kernel is
positive recurrent. -/
theorem IsDoublyStochastic.not_isPositiveRecurrent [MeasurableSingletonClass S] [Infinite S]
    {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hκ : κ.IsDoublyStochastic) (x : S) : ¬ κ.IsPositiveRecurrent x := by
  intro hx
  have hm := hκ.meanReturnTime_eq_count_univ hx.isRecurrent
  rw [Measure.count_apply_infinite Set.infinite_univ] at hm
  exact hx.meanReturnTime_ne_top hm

/-- On an infinite state space, an irreducible doubly stochastic Markov kernel admits no invariant
probability measure. -/
theorem IsDoublyStochastic.not_exists_invariant_isProbabilityMeasure
    [MeasurableSingletonClass S] [Infinite S]
    {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hκ : κ.IsDoublyStochastic) :
    ¬ ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  rintro ⟨π, hprob, hinv⟩
  obtain ⟨x⟩ := ‹Infinite S›.nonempty
  exact hκ.not_isPositiveRecurrent x (hinv.isPositiveRecurrent x)

/-- On an infinite state space, every recurrent state of an irreducible doubly stochastic Markov
kernel is null recurrent. -/
theorem IsDoublyStochastic.isNullRecurrent_of_isRecurrent [MeasurableSingletonClass S] [Infinite S]
    {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hκ : κ.IsDoublyStochastic) {x : S} (hx : κ.IsRecurrent x) : κ.IsNullRecurrent x := by
  rw [isNullRecurrent_iff]
  refine ⟨hx, ?_⟩
  rw [hκ.meanReturnTime_eq_count_univ hx, Measure.count_apply_infinite Set.infinite_univ]

end DoublyStochastic

/-! ### 2. Row-sum helpers for countable Markov kernels -/

section RowHelpers

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private lemma discreteMeasurableSpace_of_countable : DiscreteMeasurableSpace S :=
  ⟨fun s ↦ s.to_countable.measurableSet⟩

private lemma tsum_apply_singleton_eq_one (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ∑' y : S, κ x {y} = 1 := by
  simpa using Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ

private lemma summable_toReal_apply_singleton (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    Summable fun y : S ↦ (κ x {y}).toReal :=
  ENNReal.summable_toReal (by rw [tsum_apply_singleton_eq_one]; exact ENNReal.one_ne_top)

private lemma tsum_toReal_apply_singleton_eq_one (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ∑' y : S, (κ x {y}).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun y ↦ measure_ne_top (κ x) {y}),
    tsum_apply_singleton_eq_one, ENNReal.toReal_one]

private lemma summable_toReal_mul_of_bdd (κ : Kernel S S) [IsMarkovKernel κ] (x : S)
    {v : S → ℝ} {M : ℝ} (hv : ∀ y, ‖v y‖ ≤ M) :
    Summable fun y : S ↦ (κ x {y}).toReal * v y := by
  refine Summable.of_norm_bounded ((summable_toReal_apply_singleton κ x).mul_right M) fun y ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hv y) ENNReal.toReal_nonneg

private lemma lintegral_ofReal_eq_ofReal_tsum (κ : Kernel S S) [IsMarkovKernel κ] (x : S)
    {v : S → ℝ} (hv0 : ∀ y, 0 ≤ v y) (hsum : Summable fun y : S ↦ (κ x {y}).toReal * v y) :
    ∫⁻ y, ENNReal.ofReal (v y) ∂(κ x) = ENNReal.ofReal (∑' y : S, (κ x {y}).toReal * v y) := by
  rw [lintegral_countable', ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hv0 y)) hsum]
  refine tsum_congr fun y ↦ ?_
  rw [mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})]

end RowHelpers

/-! ### 3. Taboo-harmonic transience criterion -/

section TabooHarmonic

variable {S : Type*} [MeasurableSpace S]

/-- A real-valued function `v : S → ℝ` is **taboo-harmonic** for a transition kernel `κ` at a
reference state `x₀ : S` if `0 ≤ v x ≤ 1` for every `x ≠ x₀`, `v` is strictly positive at some
state `x ≠ x₀`, and `v x = ∑' y, if y = x₀ then 0 else (κ x {y}).toReal * v y` for all `x ≠ x₀`. -/
def IsTabooHarmonic (κ : Kernel S S) (x₀ : S) (v : S → ℝ) : Prop := by
  classical
  exact (∀ x, x ≠ x₀ → 0 ≤ v x ∧ v x ≤ 1) ∧
    (∃ x, x ≠ x₀ ∧ 0 < v x) ∧
    ∀ x, x ≠ x₀ → v x = ∑' y, if y = x₀ then 0 else (κ x {y}).toReal * v y

/-- Definitional expansion of `ProbabilityTheory.Kernel.IsTabooHarmonic`. -/
theorem isTabooHarmonic_def [DecidableEq S] (κ : Kernel S S) (x₀ : S) (v : S → ℝ) :
    κ.IsTabooHarmonic x₀ v =
      ((∀ x, x ≠ x₀ → 0 ≤ v x ∧ v x ≤ 1) ∧
        (∃ x, x ≠ x₀ ∧ 0 < v x) ∧
        ∀ x, x ≠ x₀ → v x = ∑' y, if y = x₀ then 0 else (κ x {y}).toReal * v y) := by
  change ((∀ x, x ≠ x₀ → 0 ≤ v x ∧ v x ≤ 1) ∧
      (∃ x, x ≠ x₀ ∧ 0 < v x) ∧
      ∀ x, x ≠ x₀ → v x = ∑' y, @ite _ (y = x₀) (Classical.propDecidable _) 0
        ((κ x {y}).toReal * v y)) = _
  congr!

/-- Characterization of `ProbabilityTheory.Kernel.IsTabooHarmonic`. -/
@[simp, grind =]
theorem isTabooHarmonic_iff [DecidableEq S] {κ : Kernel S S} {x₀ : S} {v : S → ℝ} :
    κ.IsTabooHarmonic x₀ v ↔
      (∀ x, x ≠ x₀ → 0 ≤ v x ∧ v x ≤ 1) ∧
        (∃ x, x ≠ x₀ ∧ 0 < v x) ∧
        ∀ x, x ≠ x₀ → v x = ∑' y, if y = x₀ then 0 else (κ x {y}).toReal * v y := by
  rw [isTabooHarmonic_def]

/-- On a nontrivial state space, any function strictly positive and bounded by `1` off `x₀` that
satisfies the taboo-harmonic equation is taboo-harmonic at `x₀`. -/
theorem isTabooHarmonic_of_pos [Nontrivial S] [DecidableEq S] {κ : Kernel S S} {x₀ : S}
    {v : S → ℝ} (hbdd : ∀ x, x ≠ x₀ → 0 < v x ∧ v x ≤ 1)
    (heq : ∀ x, x ≠ x₀ → v x = ∑' y, if y = x₀ then 0 else (κ x {y}).toReal * v y) :
    κ.IsTabooHarmonic x₀ v := by
  obtain ⟨x, hx⟩ := exists_ne x₀
  rw [isTabooHarmonic_iff]
  exact ⟨fun z hz ↦ ⟨(hbdd z hz).1.le, (hbdd z hz).2⟩, ⟨x, hx, (hbdd x hx).1⟩, heq⟩

variable [MeasurableSingletonClass S]

private lemma return_prob_eq_transitionOp_entranceProb (κ : Kernel S S) [IsMarkovKernel κ]
    (x₀ : S) :
    markovChainLaw (Measure.dirac x₀) κ
        {ω | Function.hittingAfter ω {x₀} 1 ≠ ⊤} =
      κ.transitionOp (κ.entranceProb {x₀}) x₀ := by
  have hE : MeasurableSet {ω : ℕ → S | Function.hittingAfter ω {x₀} 0 ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton x₀) 0
  have hpre : {ω : ℕ → S | Function.hittingAfter ω {x₀} 1 ≠ ⊤} =
      (shift S)^[1] ⁻¹' {ω : ℕ → S | Function.hittingAfter ω {x₀} 0 ≠ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, iterate_one, ne_eq,
      Function.hittingAfter_eq_top_iff, not_forall, zero_le, true_implies, not_not]
    exact ⟨fun ⟨j, hj1, hj⟩ ↦ ⟨j - 1, by simpa [shift_apply, Nat.sub_add_cancel hj1] using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j + 1, by omega, by simpa [shift_apply] using hj⟩⟩
  rw [hpre, ← Measure.map_apply (measurable_shift_iterate 1) hE,
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hE κ.markovChainKernel.aemeasurable]
  simp_rw [markovChainKernel_apply]
  rfl

/-- **Forward direction of the taboo-harmonic transience criterion.** If a state `x₀` of a Markov
kernel on a countable space is transient, then `v x = 1 - (κ.entranceProb {x₀} x).toReal` is
taboo-harmonic at `x₀`. -/
theorem IsTransient.exists_isTabooHarmonic [Countable S] {κ : Kernel S S} [IsMarkovKernel κ]
    {x₀ : S} (htr : κ.IsTransient x₀) : ∃ v : S → ℝ, κ.IsTabooHarmonic x₀ v := by
  classical
  let p : S → ℝ≥0∞ := κ.entranceProb {x₀}
  let v : S → ℝ := fun x ↦ 1 - (p x).toReal
  have hp_le : ∀ x, p x ≤ 1 := fun x ↦ κ.entranceProb_le_one {x₀} x
  have hp_ne_top : ∀ x, p x ≠ ∞ := fun x ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hp_le x)
  have hp_x₀ : p x₀ = 1 := κ.entranceProb_eq_one_of_mem (measurableSet_singleton x₀) rfl
  have hv_bdd : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := fun x ↦ by
    have h1 : (p x).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp_le x)
    exact ⟨sub_nonneg.mpr h1, sub_le_self 1 ENNReal.toReal_nonneg⟩
  have hex : ∃ x, x ≠ x₀ ∧ 0 < v x := by
    by_contra hall
    push Not at hall
    have hp_one : ∀ y : S, p y = 1 := fun y ↦ by
      by_cases hy : y = x₀
      · exact hy ▸ hp_x₀
      · have hle0 : v y ≤ 0 := hall y hy
        have hge1 : 1 ≤ (p y).toReal := by linarith [show v y = 1 - (p y).toReal from rfl]
        have hge1' : 1 ≤ p y := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (hp_ne_top y)]
          exact ENNReal.ofReal_le_ofReal hge1
        exact le_antisymm (hp_le y) hge1'
    have hret := isTransient_iff_return_probability_lt_one.mp htr
    rw [return_prob_eq_transitionOp_entranceProb] at hret
    have htop1 : κ.transitionOp p x₀ = 1 := by simp [transitionOp_apply, hp_one]
    exact lt_irrefl 1 (htop1 ▸ hret)
  refine ⟨v, isTabooHarmonic_iff.mpr ⟨fun x _ ↦ hv_bdd x, hex, fun x hx ↦ ?_⟩⟩
  have hharm : p x = κ.transitionOp p x :=
    κ.entranceProb_eq_transitionOp_of_notMem (measurableSet_singleton x₀) hx
  have hpeq : (p x).toReal = ∑' y : S, (κ x {y}).toReal * (p y).toReal := by
    rw [hharm, transitionOp_apply, lintegral_countable', ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun y ↦ ?_; rw [mul_comm, ENNReal.toReal_mul]
    · intro y; exact ENNReal.mul_ne_top (hp_ne_top y) (measure_ne_top (κ x) {y})
  have hsum_p : Summable fun y : S ↦ (κ x {y}).toReal * (p y).toReal :=
    summable_toReal_mul_of_bdd κ x (M := 1) fun y ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp_le y)
  have hsub := (summable_toReal_apply_singleton κ x).tsum_sub hsum_p
  rw [tsum_toReal_apply_singleton_eq_one, ← hpeq] at hsub
  change 1 - (p x).toReal = _
  rw [← hsub]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y = x₀
  · subst hy; simp [hp_x₀]
  · simp [hy, v, mul_sub]

/-- **Exterior Dirichlet upper bound from a taboo-harmonic function.** If `κ.IsTabooHarmonic x₀ v`,
then `κ.entranceProb {x₀} x ≤ ENNReal.ofReal (1 - v x)` for every `x ≠ x₀`. -/
theorem IsTabooHarmonic.entranceProb_le [Countable S] {κ : Kernel S S} [IsMarkovKernel κ]
    {x₀ : S} {v : S → ℝ} (hv : κ.IsTabooHarmonic x₀ v) {x : S} (hx : x ≠ x₀) :
    κ.entranceProb {x₀} x ≤ ENNReal.ofReal (1 - v x) := by
  classical
  obtain ⟨hbdd, _, heq⟩ := isTabooHarmonic_iff.mp hv
  let u : S → ℝ := fun y ↦ if y = x₀ then 0 else v y
  have hu_bdd : ∀ y, 0 ≤ u y ∧ u y ≤ 1 := fun y ↦ by
    by_cases hy : y = x₀
    · simp [u, hy]
    · simpa [u, hy] using hbdd y hy
  let w : S → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (1 - u y)
  have hw_le := κ.entranceProb_le_of_exterior_dirichlet (measurableSet_singleton x₀) (v := w)
    (fun z hz ↦ by simp [w, u, Set.mem_singleton_iff.mp hz])
    (fun z hz ↦ by
      have hz' : z ≠ x₀ := fun h ↦ hz (Set.mem_singleton_iff.mpr h)
      have hsum_u : Summable fun y : S ↦ (κ z {y}).toReal * u y :=
        summable_toReal_mul_of_bdd κ z (M := 1) fun y ↦ by
          rw [Real.norm_of_nonneg (hu_bdd y).1]; exact (hu_bdd y).2
      have hsum_1u : Summable fun y : S ↦ (κ z {y}).toReal * (1 - u y) := by
        simpa [mul_sub] using (summable_toReal_apply_singleton κ z).sub hsum_u
      rw [transitionOp_apply, lintegral_ofReal_eq_ofReal_tsum κ z
        (fun y ↦ sub_nonneg.mpr (hu_bdd y).2) hsum_1u]
      have hdiff : ∑' y : S, (κ z {y}).toReal * (1 - u y) = 1 - v z := by
        have h := (summable_toReal_apply_singleton κ z).tsum_sub hsum_u
        rw [tsum_toReal_apply_singleton_eq_one] at h
        have hvu : ∑' y : S, (κ z {y}).toReal * u y = v z := by
          rw [heq z hz']
          exact tsum_congr fun y ↦ by by_cases hy : y = x₀ <;> simp [u, hy]
        rw [hvu] at h
        simpa [mul_sub] using h
      rw [hdiff]
      simp [w, u, hz']) x
  simpa [w, u, hx] using hw_le

/-- **Backward direction of the taboo-harmonic transience criterion.** On an irreducible Markov
chain, the existence of a taboo-harmonic function at `x₀` forces `x₀` to be transient. -/
theorem IsTabooHarmonic.isTransient {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {x₀ : S} {v : S → ℝ} (hv : κ.IsTabooHarmonic x₀ v) :
    κ.IsTransient x₀ := by
  classical
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  obtain ⟨hbdd, ⟨x₁, hx₁, hv₁_pos⟩, _⟩ := isTabooHarmonic_iff.mp hv
  by_contra hnot
  have hrec : κ.IsRecurrent x₀ := by rw [isTransient_iff, not_not] at hnot; exact hnot
  have hhit_ae := hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac x₁) x₀
  have hprob_one : κ.entranceProb {x₀} x₁ = 1 := by
    rw [entranceProb_def]
    exact (prob_compl_eq_zero_iff
      (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton x₀) 0)).mp
      (measure_eq_zero_iff_ae_notMem.mpr
        (by filter_upwards [hhit_ae] with ω hω hnot; exact hnot hω))
  have hle : κ.entranceProb {x₀} x₁ ≤ ENNReal.ofReal (1 - v x₁) := hv.entranceProb_le hx₁
  rw [hprob_one, ← ENNReal.ofReal_one] at hle
  have h1le : (1 : ℝ) ≤ 1 - v x₁ :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hbdd x₁ hx₁).2)).mp hle
  linarith

/-- **Taboo-harmonic transience criterion** (Lawler Ch. 2; Ouvrard Cor. 16.48). An irreducible
Markov kernel `κ` is transient at `x₀` if and only if there exists a taboo-harmonic function for
`κ` at `x₀`. -/
theorem isTransient_iff_exists_isTabooHarmonic {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (x₀ : S) :
    κ.IsTransient x₀ ↔ ∃ v : S → ℝ, κ.IsTabooHarmonic x₀ v := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  exact ⟨IsTransient.exists_isTabooHarmonic, fun ⟨_, hv⟩ ↦ hv.isTransient⟩

end TabooHarmonic

/-! ### 4. Superharmonic constancy on irreducible recurrent chains -/

section SuperharmonicConstancy

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Nonnegative superharmonic Liouville theorem.** Every `ℝ≥0∞`-valued `κ`-superharmonic
function on an irreducible Markov chain with a recurrent state `x₀` is constant. -/
theorem IsSuperharmonic.eq_const_of_isRecurrent {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {x₀ : S} (hx₀ : κ.IsRecurrent x₀)
    {u : S → ℝ≥0∞} (hu : κ.IsSuperharmonic u) (x y : S) : u x = u y := by
  have hle : ∀ a b : S, u a ≤ u b := fun a b ↦ by
    by_contra hlt
    have hba : u b < u a := lt_of_not_ge hlt
    by_cases htop : u a = ∞
    · obtain ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) b a
      have hiter : ∫⁻ z, u z ∂((κ ^ n) b) ≤ u b := by
        rw [← κ.transitionOp_iterate_eq_lintegral_pow hu.1 n b]
        exact κ.antitone_transitionOp_iterate_of_isSuperharmonic hu b (Nat.zero_le n)
      have hsing : u a * (κ ^ n) b {a} ≤ ∫⁻ z, u z ∂((κ ^ n) b) := by
        rw [← lintegral_singleton u a]
        exact setLIntegral_le_lintegral _ _
      have hinf : ∞ ≤ u b := by
        calc ∞ = u a * (κ ^ n) b {a} := by rw [htop, ENNReal.top_mul hn.ne']
          _ ≤ ∫⁻ z, u z ∂((κ ^ n) b) := hsing
          _ ≤ u b := hiter
      exact (htop ▸ hba).not_ge hinf
    · have ha_pos : 0 < u a := lt_of_le_of_lt bot_le hba
      let w : S → ℝ≥0∞ := (u a)⁻¹ • u
      have hw_sup : κ.IsSuperharmonic w := hu.smul (u a)⁻¹
      have hw_a : w a = 1 := by simp [w, ENNReal.inv_mul_cancel ha_pos.ne' htop]
      have hent := κ.entranceProb_le_of_exterior_dirichlet (measurableSet_singleton a) (v := w)
        (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, hw_a]) (fun z _ ↦ hw_sup.2 z) b
      have hhit_ae := hx₀.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac b) a
      have hprob_one : κ.entranceProb {a} b = 1 := by
        rw [entranceProb_def]
        exact (prob_compl_eq_zero_iff
          (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 0)).mp
          (measure_eq_zero_iff_ae_notMem.mpr
            (by filter_upwards [hhit_ae] with ω hω hnot; exact hnot hω))
      rw [hprob_one] at hent
      have hwb_lt : w b < 1 := by
        change (u a)⁻¹ * u b < 1
        rw [← ENNReal.inv_mul_cancel ha_pos.ne' htop]
        exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr htop)
          (ENNReal.inv_ne_top.mpr ha_pos.ne') hba
      exact hwb_lt.not_ge hent
  exact le_antisymm (hle x y) (hle y x)

/-- Every `ℝ≥0∞`-valued `κ`-harmonic function on an irreducible recurrent Markov chain is
constant. -/
theorem IsHarmonic.eq_const_of_isRecurrent {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {x₀ : S} (hx₀ : κ.IsRecurrent x₀)
    {u : S → ℝ≥0∞} (hu : κ.IsHarmonic u) (x y : S) : u x = u y :=
  hu.isSuperharmonic.eq_const_of_isRecurrent hx₀ x y

/-- **Bounded-below real superharmonic constancy.** If `κ` is an irreducible Markov kernel
recurrent at `x₀`, then every real-valued function `v : S → ℝ` that is bounded below, has summable
transition series `∑' y, (κ x {y}).toReal * v y` for all `x`, and satisfies
`∀ x, ∑' y, (κ x {y}).toReal * v y ≤ v x` is constant. -/
theorem eq_const_of_superharmonic_real_of_bddBelow {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {x₀ : S} (hx₀ : κ.IsRecurrent x₀)
    {v : S → ℝ} (hv_bdd : ∃ c : ℝ, ∀ x, c ≤ v x)
    (hv_sum : ∀ x, Summable fun y : S ↦ (κ x {y}).toReal * v y)
    (hsup : ∀ x, ∑' y : S, (κ x {y}).toReal * v y ≤ v x) (x y : S) : v x = v y := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have : DiscreteMeasurableSpace S := discreteMeasurableSpace_of_countable
  obtain ⟨c, hc⟩ := hv_bdd
  have hw_nn : ∀ z, 0 ≤ v z - c := fun z ↦ sub_nonneg.mpr (hc z)
  let u : S → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (v z - c)
  have hu_sup : κ.IsSuperharmonic u := by
    refine ⟨Measurable.of_discrete, fun z ↦ ?_⟩
    have hconst_sum : Summable fun w : S ↦ (κ z {w}).toReal * c :=
      (summable_toReal_apply_singleton κ z).mul_right c
    have hsub_sum : Summable fun w : S ↦ (κ z {w}).toReal * (v w - c) := by
      simpa only [mul_sub] using (hv_sum z).sub hconst_sum
    rw [transitionOp_apply, lintegral_ofReal_eq_ofReal_tsum κ z hw_nn hsub_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have htsum : (∑' w : S, (κ z {w}).toReal * (v w - c)) =
        (∑' w : S, (κ z {w}).toReal * v w) - c := by
      calc (∑' w : S, (κ z {w}).toReal * (v w - c))
          = ∑' w : S, ((κ z {w}).toReal * v w - (κ z {w}).toReal * c) := by
            congr 1; ext w; ring
        _ = (∑' w : S, (κ z {w}).toReal * v w) - ∑' w : S, (κ z {w}).toReal * c :=
            (hv_sum z).tsum_sub hconst_sum
        _ = (∑' w : S, (κ z {w}).toReal * v w) - c := by
            rw [tsum_mul_right, tsum_toReal_apply_singleton_eq_one, one_mul]
    rw [htsum]
    exact sub_le_sub_right (hsup z) c
  have heq := (ENNReal.ofReal_eq_ofReal_iff (hw_nn x) (hw_nn y)).mp
    (hu_sup.eq_const_of_isRecurrent hx₀ x y)
  linarith

/-- **Bounded nonnegative real superharmonic constancy.** If `κ` is an irreducible Markov kernel
recurrent at `x₀`, then every bounded nonnegative real-valued function `v : S → ℝ` satisfying
`∀ x, ∑' y, (κ x {y}).toReal * v y ≤ v x` is constant. -/
theorem eq_const_of_superharmonic_real {κ : Kernel S S} [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {x₀ : S} (hx₀ : κ.IsRecurrent x₀)
    {v : S → ℝ} (hv_nonneg : ∀ x, 0 ≤ v x) (hv_bdd : ∃ M, ∀ x, v x ≤ M)
    (hsup : ∀ x, ∑' y : S, (κ x {y}).toReal * v y ≤ v x) (x y : S) : v x = v y := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have : DiscreteMeasurableSpace S := discreteMeasurableSpace_of_countable
  obtain ⟨M, hM⟩ := hv_bdd
  exact eq_const_of_superharmonic_real_of_bddBelow hx₀ ⟨0, hv_nonneg⟩
    (fun z ↦ summable_toReal_mul_of_bdd κ z (M := M) fun w ↦ by
      rw [Real.norm_of_nonneg (hv_nonneg w)]; exact hM w) hsup x y

end SuperharmonicConstancy

/-! ### 5. Bounded Markov transition operators on `lp (fun _ : S ↦ ℂ) α` -/

section TransitionOperators

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private lemma summable_complex_mul_of_memℓp (κ : Kernel S S) [IsMarkovKernel κ]
    {α : ℝ≥0∞} (hα : α ≠ 0) (v : lp (fun _ : S ↦ ℂ) α) (x : S) :
    Summable fun y : S ↦ ((κ x {y}).toReal : ℂ) * v y := by
  refine Summable.of_norm_bounded ((summable_toReal_apply_singleton κ x).mul_right ‖v‖) fun y ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hα v y) ENNReal.toReal_nonneg

private lemma norm_tsum_complex_mul_le_tsum (κ : Kernel S S) [IsMarkovKernel κ]
    {α : ℝ≥0∞} (hα : α ≠ 0) (v : lp (fun _ : S ↦ ℂ) α) (x : S) :
    ‖∑' y : S, ((κ x {y}).toReal : ℂ) * v y‖ ≤ ∑' y : S, (κ x {y}).toReal * ‖v y‖ := by
  refine (norm_tsum_le_tsum_norm (summable_complex_mul_of_memℓp κ hα v x).norm).trans_eq
    (tsum_congr fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

private lemma norm_tsum_complex_mul_le (κ : Kernel S S) [IsMarkovKernel κ]
    {α : ℝ≥0∞} (hα : α ≠ 0) (v : lp (fun _ : S ↦ ℂ) α) (x : S) :
    ‖∑' y : S, ((κ x {y}).toReal : ℂ) * v y‖ ≤ ‖v‖ := by
  have hsum_norm : Summable fun y : S ↦ (κ x {y}).toReal * ‖v y‖ :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun y ↦ mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hα v y) ENNReal.toReal_nonneg)
      ((summable_toReal_apply_singleton κ x).mul_right ‖v‖)
  calc ‖∑' y : S, ((κ x {y}).toReal : ℂ) * v y‖
      ≤ ∑' y : S, (κ x {y}).toReal * ‖v y‖ := norm_tsum_complex_mul_le_tsum κ hα v x
    _ ≤ ∑' y : S, (κ x {y}).toReal * ‖v‖ :=
        hsum_norm.tsum_le_tsum
          (fun y ↦ mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hα v y) ENNReal.toReal_nonneg)
          ((summable_toReal_apply_singleton κ x).mul_right ‖v‖)
    _ = ‖v‖ := by rw [tsum_mul_right, tsum_toReal_apply_singleton_eq_one, one_mul]

private lemma rpow_norm_tsum_complex_mul_le (κ : Kernel S S) [IsMarkovKernel κ]
    {α : ℝ≥0∞} (hα1 : 1 ≤ α) (hα_top : α ≠ ∞) (v : lp (fun _ : S ↦ ℂ) α) (x : S) :
    ‖∑' y : S, ((κ x {y}).toReal : ℂ) * v y‖ ^ α.toReal ≤
      ∑' y : S, (κ x {y}).toReal * ‖v y‖ ^ α.toReal := by
  have hα0 : α ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hα1)
  set p : ℝ := α.toReal
  have hp1 : 1 ≤ p := by simpa [p] using ENNReal.toReal_mono hα_top hα1
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hv_sum : Summable fun y : S ↦ ‖v y‖ ^ p := (lp.memℓp v).summable hp_pos
  have hrow_v_sum : Summable fun y : S ↦ (κ x {y}).toReal * ‖v y‖ ^ p :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) p))
      (fun y ↦ mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) p)
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
      hv_sum
  rcases eq_or_lt_of_le hp1 with hp_eq | hp_gt
  · rw [← hp_eq]; simpa [Real.rpow_one] using norm_tsum_complex_mul_le_tsum κ hα0 v x
  · have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp_gt
    set q : ℝ := Real.conjExponent p
    have hpq_one : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
    have hfp : ∀ y : S,
        ((κ x {y}).toReal ^ (1 / p) * ‖v y‖) ^ p = (κ x {y}).toReal * ‖v y‖ ^ p := fun y ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (norm_nonneg _),
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hgq : ∀ y : S, ((κ x {y}).toReal ^ (1 / q)) ^ q = (κ x {y}).toReal := fun y ↦ by
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
    have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
      (f := fun y : S ↦ (κ x {y}).toReal ^ (1 / p) * ‖v y‖)
      (g := fun y : S ↦ (κ x {y}).toReal ^ (1 / q))
      (fun y ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (norm_nonneg _))
      (fun y ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (by simpa only [hfp] using hrow_v_sum)
      (by simpa only [hgq] using summable_toReal_apply_singleton κ x)
    have hfg : ∀ y : S,
        ((κ x {y}).toReal ^ (1 / p) * ‖v y‖) * (κ x {y}).toReal ^ (1 / q) =
          (κ x {y}).toReal * ‖v y‖ := fun y ↦ by
      rw [mul_right_comm, ← Real.rpow_add' ENNReal.toReal_nonneg
        (by rw [hpq_one]; exact one_ne_zero), hpq_one, Real.rpow_one]
    simp_rw [hfg, hfp, hgq, tsum_toReal_apply_singleton_eq_one, Real.one_rpow, mul_one] at hholder
    have hnonneg : 0 ≤ ∑' y : S, (κ x {y}).toReal * ‖v y‖ ^ p :=
      tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    calc ‖∑' y : S, ((κ x {y}).toReal : ℂ) * v y‖ ^ p
        ≤ ((∑' y : S, (κ x {y}).toReal * ‖v y‖ ^ p) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _)
            ((norm_tsum_complex_mul_le_tsum κ hα0 v x).trans hholder) hp_pos.le
      _ = ∑' y : S, (κ x {y}).toReal * ‖v y‖ ^ p := by
          rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- The bounded Markov transition operator `v ↦ (x ↦ ∑' y, (κ x {y}).toReal * v y)` acting on
`ℓ^∞(S, ℂ) = lp (fun _ : S ↦ ℂ) ⊤`. -/
noncomputable def transitionLinftyCLM (κ : Kernel S S) [IsMarkovKernel κ] :
    lp (fun _ : S ↦ ℂ) ⊤ →L[ℂ] lp (fun _ : S ↦ ℂ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun x ↦ ∑' y : S, ((κ x {y}).toReal : ℂ) * v y,
          memℓp_infty ⟨‖v‖, by
            rintro _ ⟨x, rfl⟩; exact norm_tsum_complex_mul_le κ ENNReal.top_ne_zero v x⟩⟩
      map_add' := fun u v ↦ by
        ext x
        change (∑' y : S, ((κ x {y}).toReal : ℂ) * (u y + v y)) =
          (∑' y : S, ((κ x {y}).toReal : ℂ) * u y) + ∑' y : S, ((κ x {y}).toReal : ℂ) * v y
        simp_rw [mul_add]
        exact (summable_complex_mul_of_memℓp κ ENNReal.top_ne_zero u x).tsum_add
          (summable_complex_mul_of_memℓp κ ENNReal.top_ne_zero v x)
      map_smul' := fun c v ↦ by
        ext x
        change (∑' y : S, ((κ x {y}).toReal : ℂ) * (c * v y)) =
          c * ∑' y : S, ((κ x {y}).toReal : ℂ) * v y
        simp_rw [mul_left_comm _ c, tsum_mul_left] }
    1
    (fun v ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg v) fun x ↦
        norm_tsum_complex_mul_le κ ENNReal.top_ne_zero v x)

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.transitionLinftyCLM`. -/
@[simp, grind =]
theorem transitionLinftyCLM_apply (κ : Kernel S S) [IsMarkovKernel κ]
    (v : lp (fun _ : S ↦ ℂ) ⊤) (x : S) :
    (κ.transitionLinftyCLM v) x = ∑' y : S, ((κ x {y}).toReal : ℂ) * v y := by rfl

/-- The `ℓ^∞` Markov transition operator is a contraction: `‖κ.transitionLinftyCLM‖ ≤ 1`. -/
theorem norm_transitionLinftyCLM_le_one (κ : Kernel S S) [IsMarkovKernel κ] :
    ‖κ.transitionLinftyCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The spectrum of `κ.transitionLinftyCLM` lies in the closed unit disk `Metric.closedBall 0 1`. -/
theorem spectrum_transitionLinftyCLM_subset_closedBall (κ : Kernel S S) [IsMarkovKernel κ] :
    spectrum ℂ κ.transitionLinftyCLM ⊆ Metric.closedBall 0 1 :=
  (spectrum.subset_closedBall_norm κ.transitionLinftyCLM).trans
    (Metric.closedBall_subset_closedBall (norm_transitionLinftyCLM_le_one κ))

private lemma memℓp_and_norm_le_of_col_bound (κ : Kernel S S) [IsMarkovKernel κ]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] {C : ℝ≥0} (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C)
    (v : lp (fun _ : S ↦ ℂ) α) :
    ∃ (hmem : Memℓp (fun x : S ↦ ∑' y : S, ((κ x {y}).toReal : ℂ) * v y) α),
      ‖(⟨fun x : S ↦ ∑' y : S, ((κ x {y}).toReal : ℂ) * v y, hmem⟩ :
          lp (fun _ : S ↦ ℂ) α)‖ ≤ (C : ℝ) ^ (1 / α.toReal) * ‖v‖ := by
  have hα1 : 1 ≤ α := Fact.out
  by_cases htop : α = ∞
  · subst htop
    have hmem : Memℓp (fun x : S ↦ ∑' y : S, ((κ x {y}).toReal : ℂ) * v y) ∞ :=
      memℓp_infty ⟨‖v‖, by
        rintro _ ⟨x, rfl⟩; exact norm_tsum_complex_mul_le κ ENNReal.top_ne_zero v x⟩
    refine ⟨hmem, ?_⟩
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg v) fun x ↦
      norm_tsum_complex_mul_le κ ENNReal.top_ne_zero v x
  · set p : ℝ := α.toReal
    have hp1 : 1 ≤ p := by simpa [p] using ENNReal.toReal_mono htop hα1
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have hv_sum : Summable fun y : S ↦ ‖v y‖ ^ p := (lp.memℓp v).summable hp_pos
    have hcol_sum : ∀ y : S, Summable fun x : S ↦ (κ x {y}).toReal := fun y ↦
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC y))
    have hcol_le : ∀ y : S, ∑' x : S, (κ x {y}).toReal ≤ C := fun y ↦ by
      rw [← ENNReal.tsum_toReal_eq (fun x ↦ measure_ne_top (κ x) {y})]
      exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by simpa using hC y)
    have hfin_bound : ∀ t : Finset S,
        ∑ x ∈ t, ‖∑' y : S, ((κ x {y}).toReal : ℂ) * v y‖ ^ p ≤ (C : ℝ) * ‖v‖ ^ p := by
      intro t
      have hterm_sum : ∀ x ∈ t, Summable fun y : S ↦ (κ x {y}).toReal * ‖v y‖ ^ p := fun x _ ↦
        Summable.of_nonneg_of_le
          (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) p))
          (fun y ↦ mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) p)
            (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
          hv_sum
      have hcol_t : ∀ y : S, ∑ x ∈ t, (κ x {y}).toReal ≤ C := fun y ↦
        ((hcol_sum y).sum_le_tsum t fun _ _ ↦ ENNReal.toReal_nonneg).trans (hcol_le y)
      calc ∑ x ∈ t, ‖∑' y : S, ((κ x {y}).toReal : ℂ) * v y‖ ^ p
          ≤ ∑ x ∈ t, ∑' y : S, (κ x {y}).toReal * ‖v y‖ ^ p :=
            Finset.sum_le_sum fun x _ ↦ rpow_norm_tsum_complex_mul_le κ hα1 htop v x
        _ = ∑' y : S, ∑ x ∈ t, (κ x {y}).toReal * ‖v y‖ ^ p :=
            (Summable.tsum_finsetSum hterm_sum).symm
        _ = ∑' y : S, (∑ x ∈ t, (κ x {y}).toReal) * ‖v y‖ ^ p :=
            tsum_congr fun y ↦ (Finset.sum_mul t _ _).symm
        _ ≤ ∑' y : S, (C : ℝ) * ‖v y‖ ^ p := by
            refine Summable.tsum_le_tsum
              (fun y ↦ mul_le_mul_of_nonneg_right (hcol_t y) (Real.rpow_nonneg (norm_nonneg _) p))
              (Summable.of_nonneg_of_le
                (fun y ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
                  (Real.rpow_nonneg (norm_nonneg _) p))
                (fun y ↦ mul_le_mul_of_nonneg_right (hcol_t y)
                  (Real.rpow_nonneg (norm_nonneg _) p))
                (hv_sum.mul_left (C : ℝ)))
              (hv_sum.mul_left (C : ℝ))
        _ = (C : ℝ) * ∑' y : S, ‖v y‖ ^ p := tsum_mul_left
        _ = (C : ℝ) * ‖v‖ ^ p := by rw [← lp.norm_rpow_eq_tsum hp_pos v]
    refine ⟨memℓp_gen' hfin_bound, lp.norm_le_of_forall_sum_le hp_pos
      (mul_nonneg (Real.rpow_nonneg C.coe_nonneg _) (norm_nonneg v)) fun t ↦ ?_⟩
    have hrpow : ((C : ℝ) ^ (1 / p) * ‖v‖) ^ p = (C : ℝ) * ‖v‖ ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg C.coe_nonneg _) (norm_nonneg v),
        ← Real.rpow_mul C.coe_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hrpow]
    exact hfin_bound t

/-- The bounded Markov transition operator `v ↦ (x ↦ ∑' y, (κ x {y}).toReal * v y)` acting on
`ℓ^α(S, ℂ) = lp (fun _ : S ↦ ℂ) α` (`1 ≤ α ≤ ∞`), under the uniform column-sum bound
`∀ y, ∑' x, κ x {y} ≤ C`. -/
noncomputable def transitionLpCLM (κ : Kernel S S) [IsMarkovKernel κ]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] {C : ℝ≥0} (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C) :
    lp (fun _ : S ↦ ℂ) α →L[ℂ] lp (fun _ : S ↦ ℂ) α :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun x ↦ ∑' y : S, ((κ x {y}).toReal : ℂ) * v y,
          (memℓp_and_norm_le_of_col_bound κ α hC v).1⟩
      map_add' := fun u v ↦ by
        have hα0 : α ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
        ext x
        change (∑' y : S, ((κ x {y}).toReal : ℂ) * (u y + v y)) =
          (∑' y : S, ((κ x {y}).toReal : ℂ) * u y) + ∑' y : S, ((κ x {y}).toReal : ℂ) * v y
        simp_rw [mul_add]
        exact (summable_complex_mul_of_memℓp κ hα0 u x).tsum_add
          (summable_complex_mul_of_memℓp κ hα0 v x)
      map_smul' := fun c v ↦ by
        ext x
        change (∑' y : S, ((κ x {y}).toReal : ℂ) * (c * v y)) =
          c * ∑' y : S, ((κ x {y}).toReal : ℂ) * v y
        simp_rw [mul_left_comm _ c, tsum_mul_left] }
    ((C : ℝ) ^ (1 / α.toReal))
    (fun v ↦ (memℓp_and_norm_le_of_col_bound κ α hC v).2)

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.transitionLpCLM`. -/
@[simp, grind =]
theorem transitionLpCLM_apply (κ : Kernel S S) [IsMarkovKernel κ]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] {C : ℝ≥0} (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C)
    (v : lp (fun _ : S ↦ ℂ) α) (x : S) :
    (κ.transitionLpCLM α hC v) x = ∑' y : S, ((κ x {y}).toReal : ℂ) * v y := by rfl

/-- At `α = ⊤`, `κ.transitionLpCLM ⊤ hC` coincides with `κ.transitionLinftyCLM`. -/
@[simp]
theorem transitionLpCLM_top_eq (κ : Kernel S S) [IsMarkovKernel κ] {C : ℝ≥0}
    (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C) :
    κ.transitionLpCLM ⊤ hC = κ.transitionLinftyCLM := by
  ext v x
  rfl

/-- **Schur / Riesz–Thorin norm bound**: `‖κ.transitionLpCLM α hC‖ ≤ C ^ (1 / α.toReal)`. -/
theorem norm_transitionLpCLM_le (κ : Kernel S S) [IsMarkovKernel κ]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] {C : ℝ≥0} (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C) :
    ‖κ.transitionLpCLM α hC‖ ≤ (C : ℝ) ^ (1 / α.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg C.coe_nonneg _) _

/-- When `C ≤ 1`, `κ.transitionLpCLM α hC` is a contraction on `ℓ^α(S, ℂ)`. -/
theorem norm_transitionLpCLM_le_one (κ : Kernel S S) [IsMarkovKernel κ]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] {C : ℝ≥0} (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C) (hC1 : C ≤ 1) :
    ‖κ.transitionLpCLM α hC‖ ≤ 1 :=
  (norm_transitionLpCLM_le κ α hC).trans
    (Real.rpow_le_one C.coe_nonneg (by exact_mod_cast hC1) (by positivity))

/-- The spectrum of `κ.transitionLpCLM α hC` lies in `Metric.closedBall 0 (C ^ (1 / α.toReal))`. -/
theorem spectrum_transitionLpCLM_subset_closedBall_rpow (κ : Kernel S S) [IsMarkovKernel κ]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] {C : ℝ≥0} (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C) :
    spectrum ℂ (κ.transitionLpCLM α hC) ⊆ Metric.closedBall 0 ((C : ℝ) ^ (1 / α.toReal)) :=
  (spectrum.subset_closedBall_norm (κ.transitionLpCLM α hC)).trans
    (Metric.closedBall_subset_closedBall (norm_transitionLpCLM_le κ α hC))

/-- When `C ≤ 1`, the spectrum of `κ.transitionLpCLM α hC` lies in `Metric.closedBall 0 1`. -/
theorem spectrum_transitionLpCLM_subset_closedBall (κ : Kernel S S) [IsMarkovKernel κ]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] {C : ℝ≥0} (hC : ∀ y : S, ∑' x : S, κ x {y} ≤ C) (hC1 : C ≤ 1) :
    spectrum ℂ (κ.transitionLpCLM α hC) ⊆ Metric.closedBall 0 1 :=
  (spectrum_transitionLpCLM_subset_closedBall_rpow κ α hC).trans
    (Metric.closedBall_subset_closedBall
      (Real.rpow_le_one C.coe_nonneg (by exact_mod_cast hC1) (by positivity)))

/-- For a doubly stochastic Markov kernel, `transitionLpCLM` is a contraction on every `ℓ^α`
(`1 ≤ α ≤ ∞`). -/
theorem IsDoublyStochastic.norm_transitionLpCLM_le_one {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : κ.IsDoublyStochastic) (α : ℝ≥0∞) [Fact (1 ≤ α)] :
    ‖κ.transitionLpCLM α (C := 1) (fun y ↦ (isDoublyStochastic_iff.mp hκ y).le)‖ ≤ 1 :=
  Kernel.norm_transitionLpCLM_le_one κ α (fun y ↦ (isDoublyStochastic_iff.mp hκ y).le) le_rfl

/-- For a doubly stochastic Markov kernel, the spectrum of `transitionLpCLM` on every `ℓ^α`
(`1 ≤ α ≤ ∞`) lies in the closed unit disk `Metric.closedBall 0 1`. -/
theorem IsDoublyStochastic.spectrum_transitionLpCLM_subset_closedBall {κ : Kernel S S}
    [IsMarkovKernel κ] (hκ : κ.IsDoublyStochastic) (α : ℝ≥0∞) [Fact (1 ≤ α)] :
    spectrum ℂ (κ.transitionLpCLM α (C := 1) (fun y ↦ (isDoublyStochastic_iff.mp hκ y).le)) ⊆
      Metric.closedBall 0 1 :=
  Kernel.spectrum_transitionLpCLM_subset_closedBall κ α
    (fun y ↦ (isDoublyStochastic_iff.mp hκ y).le) le_rfl

end TransitionOperators

end ProbabilityTheory.Kernel

/-! ### 6. Direct-sum block spectral identity -/

section BlockSpectralIdentity

/-- **Algebraic direct-sum block spectral identity.** In any unital `R`-algebra `A`, if a finite
nonempty family `(P i, F i)` satisfies the biorthogonal decomposition relations
`F i * P j = if i = j then 1 else 0` and `∑ i, P i * F i = 1`, then the block-diagonal element
`t = ∑ i, P i * s * F i` has the same `R`-spectrum as `s`. -/
theorem spectrum.eq_of_block_decomp {R A ι : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P F : ι → A} {t s : A}
    (hFP : ∀ i j, F i * P j = if i = j then 1 else 0)
    (hsum : ∑ i, P i * F i = 1)
    (ht : t = ∑ i, P i * s * F i) :
    spectrum R t = spectrum R s := by
  suffices hres : resolventSet R t = resolventSet R s by simp only [spectrum, hres]
  ext μ
  simp only [resolventSet, Set.mem_ofPred_eq]
  set a : A := algebraMap R A μ - t
  set b : A := algebraMap R A μ - s
  have ha_eq : a = ∑ i, P i * b * F i := by
    calc a = algebraMap R A μ * (∑ i, P i * F i) - ∑ i, P i * s * F i := by
            change algebraMap R A μ - t = _
            rw [hsum, mul_one, ht]
      _ = ∑ i, (algebraMap R A μ * (P i * F i) - P i * s * F i) := by
            rw [Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ∑ i, P i * b * F i := Finset.sum_congr rfl fun i _ ↦ by
            rw [← mul_assoc, Algebra.commutes μ (P i), mul_sub, sub_mul]
  have hFa : ∀ i, F i * a = b * F i := fun i ↦ by
    rw [ha_eq, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, ← mul_assoc, hFP i i, ite_eq_left rfl, one_mul]
    · intro j _ hji
      rw [← mul_assoc, ← mul_assoc, hFP i j, ite_eq_right hji.symm, zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have haP : ∀ i, a * P i = P i * b := fun i ↦ by
    rw [ha_eq, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, mul_assoc, hFP i i, ite_eq_left rfl, mul_one]
    · intro j _ hji
      rw [mul_assoc, mul_assoc, hFP j i, ite_eq_right hji, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hau : a * (u⁻¹ : Aˣ) = 1 := by rw [← hu, Units.mul_inv]
    have hua' : (u⁻¹ : Aˣ) * a = 1 := by rw [← hu, Units.inv_mul]
    let w : A := F i₀ * (u⁻¹ : Aˣ) * P i₀
    refine ⟨⟨b, w, ?_, ?_⟩, rfl⟩
    · calc b * w = (b * F i₀) * (u⁻¹ : Aˣ) * P i₀ := by simp only [w, mul_assoc]
        _ = (F i₀ * a) * (u⁻¹ : Aˣ) * P i₀ := by rw [hFa i₀]
        _ = F i₀ * (a * (u⁻¹ : Aˣ)) * P i₀ := by simp only [mul_assoc]
        _ = 1 := by rw [hau, mul_one, hFP i₀ i₀, ite_eq_left rfl]
    · calc w * b = F i₀ * (u⁻¹ : Aˣ) * (P i₀ * b) := by simp only [w, mul_assoc]
        _ = F i₀ * (u⁻¹ : Aˣ) * (a * P i₀) := by rw [haP i₀]
        _ = F i₀ * ((u⁻¹ : Aˣ) * a) * P i₀ := by simp only [mul_assoc]
        _ = 1 := by rw [hua', mul_one, hFP i₀ i₀, ite_eq_left rfl]
  · rintro ⟨u, hu⟩
    have hbu : b * (u⁻¹ : Aˣ) = 1 := by rw [← hu, Units.mul_inv]
    have hub' : (u⁻¹ : Aˣ) * b = 1 := by rw [← hu, Units.inv_mul]
    let v : A := ∑ i, P i * (u⁻¹ : Aˣ) * F i
    refine ⟨⟨a, v, ?_, ?_⟩, rfl⟩
    · calc a * v = ∑ i, a * (P i * (u⁻¹ : Aˣ) * F i) := by rw [Finset.mul_sum]
        _ = ∑ i, (a * P i) * (u⁻¹ : Aˣ) * F i :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc]
        _ = ∑ i, P i * (b * (u⁻¹ : Aˣ)) * F i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [haP i]; simp only [mul_assoc]
        _ = 1 := by simp only [hbu, mul_one, hsum]
    · calc v * a = ∑ i, (P i * (u⁻¹ : Aˣ) * F i) * a := by rw [Finset.sum_mul]
        _ = ∑ i, P i * (u⁻¹ : Aˣ) * (F i * a) :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc]
        _ = ∑ i, P i * ((u⁻¹ : Aˣ) * b) * F i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hFa i]; simp only [mul_assoc]
        _ = 1 := by simp only [hub', mul_one, hsum]

/-- **Direct-sum block spectral identity for bounded linear operators.** Let `E` be a complex
normed space, `d ≥ 1`, and `P, F : Fin d → E →L[ℂ] E` satisfy `F i ∘L P j = if i = j then 1 else 0`
and `∑ i, P i ∘L F i = 1`. If `T = ∑ i, P i ∘L S ∘L F i`, then `spectrum ℂ T = spectrum ℂ S`. -/
theorem ContinuousLinearMap.spectrum_eq_of_block_decomp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : ℕ} (hd : 0 < d)
    {P F : Fin d → E →L[ℂ] E} {T S : E →L[ℂ] E}
    (hFP : ∀ i j, F i ∘L P j = if i = j then 1 else 0)
    (hsum : ∑ i, P i ∘L F i = 1)
    (hT : T = ∑ i, P i ∘L S ∘L F i) :
    spectrum ℂ T = spectrum ℂ S := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact spectrum.eq_of_block_decomp (R := ℂ) (P := P) (F := F) hFP hsum hT

end BlockSpectralIdentity

/-! ### 7. Nontrivial positive, negative, and sharpness witnesses -/

namespace ProbabilityTheory.Kernel

section Witnesses

private lemma tsum_integerWalk_toReal_mul (p : unitInterval) (k : ℤ) (g : ℤ → ℝ) :
    (∑' y : ℤ, (integerWalk p k {y}).toReal * g y) =
      (p : ℝ) * g (k + 1) + (1 - (p : ℝ)) * g (k - 1) := by
  have hzero : ∀ y : ℤ, y ≠ k + 1 → y ≠ k - 1 → integerWalk p k {y} = 0 := fun y h1 h2 ↦ by
    rw [integerWalk_apply, bernoulliMeasure_def]
    simp [Measure.dirac_apply' _ (measurableSet_singleton y), Ne.symm h1, Ne.symm h2]
  have hfin : (∑' y : ℤ, (integerWalk p k {y}).toReal * g y) =
      ∑ y ∈ ({k + 1, k - 1} : Finset ℤ), (integerWalk p k {y}).toReal * g y :=
    tsum_eq_sum fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [hzero y hy.1 hy.2]; simp
  rw [hfin, Finset.sum_pair (by omega : k + 1 ≠ k - 1),
    integerWalk_apply_add_one, integerWalk_apply_sub_one,
    ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]

/-- Positive `[Nontrivial]` witness: every finite deterministic cycle `cycleKernel n` (`n ≥ 1`) is
doubly stochastic (in particular on `Fin 2`). -/
theorem isDoublyStochastic_cycleKernel (n : ℕ) [NeZero n] :
    (cycleKernel n).IsDoublyStochastic := by
  intro y
  rw [tsum_eq_single (y - 1)]
  · simp [cycleKernel_apply]
  · intro x hx
    have hne : x + 1 ≠ y := fun h ↦ hx (eq_sub_of_add_eq h)
    simp [cycleKernel_apply, Measure.dirac_apply' _ (measurableSet_singleton y), hne]

/-- Positive infinite `[Nontrivial]` witness: the symmetric nearest-neighbor integer walk
`integerWalk ⟨1 / 2, _⟩` on `ℤ` is doubly stochastic (hence admits no invariant probability measure
and is null recurrent). -/
theorem isDoublyStochastic_integerWalk_half :
    (integerWalk ⟨1 / 2, by norm_num⟩).IsDoublyStochastic := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  intro y
  have hzero : ∀ x : ℤ, x ≠ y - 1 → x ≠ y + 1 → integerWalk p x {y} = 0 := fun x h1 h2 ↦ by
    rw [integerWalk_apply, bernoulliMeasure_def]
    simp [Measure.dirac_apply' _ (measurableSet_singleton y), show x + 1 ≠ y by omega,
      show x - 1 ≠ y by omega]
  have hfin : (∑' x : ℤ, integerWalk p x {y}) =
      ∑ x ∈ ({y - 1, y + 1} : Finset ℤ), integerWalk p x {y} :=
    tsum_eq_sum fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hzero x hx.1 hx.2
  rw [hfin, Finset.sum_pair (by omega : y - 1 ≠ y + 1)]
  have h1 : integerWalk p (y - 1) {y} = ENNReal.ofReal (1 / 2) := by
    have h := integerWalk_apply_add_one p (y - 1)
    rwa [sub_add_cancel] at h
  have h2 : integerWalk p (y + 1) {y} = ENNReal.ofReal (1 / 2) := by
    have h := integerWalk_apply_sub_one p (y + 1)
    rw [add_sub_cancel_right] at h
    rw [h, show (1 : ℝ) - (p : ℝ) = 1 / 2 by norm_num [p]]
  rw [h1, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Negative `[Nontrivial]` witness on `Bool`: the absorbing two-state chain `absorbingChain p` is
not doubly stochastic whenever `p < 1`. -/
theorem not_isDoublyStochastic_absorbingChain (p : unitInterval) (hp : p < 1) :
    ¬ (absorbingChain p).IsDoublyStochastic := by
  intro hds
  have hfalse := hds false
  rw [tsum_fintype, Fintype.sum_bool] at hfalse
  have ht : absorbingChain p true {false} = 0 := by simp
  have hf : absorbingChain p false {false} = (unitInterval.toNNReal p : ℝ≥0∞) := by simp
  rw [ht, hf, zero_add] at hfalse
  have hnn : unitInterval.toNNReal p = 1 := ENNReal.coe_inj.mp (by simpa using hfalse)
  have hp1 : (p : ℝ) = 1 := congrArg NNReal.toReal hnn
  exact hp.ne (Subtype.ext hp1)

/-- Positive `[Nontrivial]` witness for `IsTabooHarmonic` on `ℤ`: the biased nearest-neighbor
integer walk `integerWalk (2 / 3)` admits the explicit taboo-harmonic function
`v k = if 0 < k then 1 - (1 / 2) ^ k.toNat else 0` at `0 : ℤ`. -/
theorem exists_isTabooHarmonic_integerWalk_two_thirds :
    ∃ (p : unitInterval) (v : ℤ → ℝ),
      (integerWalk p).IsTabooHarmonic 0 v := by
  let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  let v : ℤ → ℝ := fun k ↦ if 0 < k then 1 - (1 / 2 : ℝ) ^ k.toNat else 0
  refine ⟨p, v, isTabooHarmonic_iff.mpr ⟨?_, ⟨1, one_ne_zero, by norm_num [v]⟩, ?_⟩⟩
  · intro x _
    dsimp [v]
    split_ifs
    · have hpow : (1 / 2 : ℝ) ^ x.toNat ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ x.toNat := by positivity
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro x hx
    have hstep := tsum_integerWalk_toReal_mul p x (fun y ↦ if y = 0 then 0 else v y)
    have hcongr : (∑' y : ℤ, if y = 0 then 0 else (integerWalk p x {y}).toReal * v y) =
        ∑' y : ℤ, (integerWalk p x {y}).toReal * (if y = 0 then 0 else v y) :=
      tsum_congr fun y ↦ by split_ifs <;> simp
    rw [hcongr, hstep]
    by_cases hxpos : 0 < x
    · have hx1_ne : x + 1 ≠ 0 := by omega
      have hx1_pos : 0 < x + 1 := by omega
      have hx1_nat : (x + 1).toNat = x.toNat + 1 := by omega
      by_cases hx1 : x = 1
      · subst hx1; simp only [v, p, hxpos, ↓reduceIte, hx1_ne, sub_self]; norm_num
      · have hxm_ne : x - 1 ≠ 0 := by omega
        have hxm_pos : 0 < x - 1 := by omega
        have hx_nat : x.toNat = (x - 1).toNat + 1 := by omega
        simp only [hx1_ne, hxm_ne, ↓reduceIte, p, v, hxpos, hx1_pos, hxm_pos, hx1_nat, hx_nat]
        ring
    · have hxneg : x < 0 := lt_of_le_of_ne (not_lt.mp hxpos) hx
      have hxm_neg : ¬ 0 < x - 1 := by omega
      have hx1_nneg : ¬ 0 < x + 1 := by omega
      simp only [v, hxpos, hxm_neg, hx1_nneg, ↓reduceIte, ite_self, mul_zero, add_zero]

/-- Negative `[Nontrivial]` witness for `IsTabooHarmonic` on `Fin 2`: the recurrent deterministic
2-cycle `cycleKernel 2` admits no taboo-harmonic function at `0 : Fin 2`. -/
theorem not_exists_isTabooHarmonic_cycleKernel_two :
    ¬ ∃ v : Fin 2 → ℝ, (cycleKernel 2).IsTabooHarmonic 0 v := by
  rw [← isTransient_iff_exists_isTabooHarmonic]
  exact (cycleKernel_isPositiveRecurrent 2 0).not_isTransient

/-- **Sharpness witness (recurrence cannot be omitted from superharmonic constancy)**: on `ℤ`,
the transient irreducible biased walk `integerWalk (2 / 3)` admits a nonconstant bounded
nonnegative real superharmonic function. -/
theorem exists_nonconst_superharmonic_integerWalk_two_thirds :
    ∃ (p : unitInterval) (v : ℤ → ℝ),
      (∀ k, 0 ≤ v k) ∧ (∃ M, ∀ k, v k ≤ M) ∧
      (∀ k, ∑' y : ℤ, (integerWalk p k {y}).toReal * v y ≤ v k) ∧
      v 0 ≠ v 1 := by
  let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  let v : ℤ → ℝ := fun k ↦ if 0 ≤ k then (1 / 2 : ℝ) ^ k.toNat else 1
  refine ⟨p, v, ?_, ⟨1, ?_⟩, ?_, by norm_num [v]⟩
  · intro k; dsimp [v]; split_ifs <;> positivity
  · intro k; dsimp [v]; split_ifs
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact le_rfl
  · intro k
    rw [tsum_integerWalk_toReal_mul]
    by_cases hk1 : 1 ≤ k
    · have hk0 : 0 ≤ k := by omega
      have hkp : 0 ≤ k + 1 := by omega
      have hkm : 0 ≤ k - 1 := by omega
      have hnat_k : k.toNat = (k - 1).toNat + 1 := by omega
      have hnat_kp : (k + 1).toNat = (k - 1).toNat + 2 := by omega
      simp only [p, v, hk0, hkp, hkm, ↓reduceIte, hnat_k, hnat_kp]
      linarith [show (2 / 3 : ℝ) * (1 / 2) ^ ((k - 1).toNat + 2) +
          (1 - 2 / 3) * (1 / 2) ^ (k - 1).toNat = (1 / 2) ^ ((k - 1).toNat + 1) by ring]
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [p, v, le_refl, zero_add, zero_le_one, zero_sub,
          show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte]
        norm_num
      · have hkneg : ¬ 0 ≤ k := by omega
        have hkm_neg : ¬ 0 ≤ k - 1 := by omega
        have hkp_le : v (k + 1) ≤ 1 := by
          dsimp [v]; split_ifs
          · exact pow_le_one₀ (by norm_num) (by norm_num)
          · exact le_rfl
        simp only [p, v, hkneg, hkm_neg, ↓reduceIte, mul_one]
        linarith

end Witnesses

end ProbabilityTheory.Kernel
