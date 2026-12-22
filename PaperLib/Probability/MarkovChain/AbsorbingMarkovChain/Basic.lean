module

public import PaperLib.Probability.CoveringHittingTimes.TailBounds
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Data.Matrix.Block
public import TauCeti.Probability.Kernel.Matrix.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Foundations of Finite Absorbing Markov Chains

This module develops the foundational theory of absorbing Markov chains for both measurable
transition kernels `ProbabilityTheory.Kernel` and finite row-stochastic matrices `Matrix`:

1. **Kernel absorbing states and chains (`PaperLib.ProbabilityTheory.Kernel`)**: absorbing states
   `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState` (`κ x = Measure.dirac x`), power
   invariance (`IsAbsorbingState.pow_apply`), closedness, recurrence, `meanReturnTime = 1`,
   absorbing chains `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain`, almost-sure finite-state
   absorption (`PaperLib.ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_isAbsorbingChain`),
   eventual pathwise permanence, uniform tail contraction
   (`PaperLib.ProbabilityTheory.Kernel.exists_maxHittingTail_lt_one_of_isAbsorbingChain`), and
   finite expected absorption time
   (`PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_ne_top_of_isAbsorbingChain`).
2. **Matrix absorbing chains and kernel bridges (`PaperLib.Matrix`)**: matrix absorbing states
   `PaperLib.Matrix.IsAbsorbingState` (`P x x = 1`), absorbing stochastic matrices
   `PaperLib.Matrix.IsAbsorbingChain`, and exact equivalence bridges
   (`PaperLib.Matrix.isAbsorbingState_iff_toKernel`,
   `PaperLib.Matrix.isAbsorbingChain_iff_toKernel`) via `IsStochasticMatrix.toRowStochastic` and
   `Matrix.rowStochastic.toKernel`.
3. **Canonical block decomposition and fundamental matrix**: block pairs
   `PaperLib.Matrix.IsAbsorbingBlock Q R` for `Matrix.fromBlocks Q R 0 1` on `T ⊕ A`, the exact
   block power formula `PaperLib.Matrix.fromBlocks_pow`, equivalence with `IsAbsorbingChain` when
   `T` contains no absorbing states, canonical partition of arbitrary finite absorbing matrices,
   uniform transient contraction, geometric decay `(Q ^ (k * m)) i j ≤ ρ ^ k`, `Q ^ t → 0`,
   summability, invertibility of `1 - Q`, the fundamental matrix
   `PaperLib.Matrix.absorbingFundamental Q = (1 - Q)⁻¹` with its Neumann series
   `(1 - Q)⁻¹ i j = ∑' t, (Q ^ t) i j`, limiting transition matrix
   `Matrix.fromBlocks 0 ((1 - Q)⁻¹ * R) 0 1`, unit row sums `((1 - Q)⁻¹ * R) *ᵥ 1 = 1`, and
   exact trajectory absorption probabilities and mean absorption times.
4. **Separation and sharpness witnesses**: a concrete 3-state non-unichain absorbing chain on
   `Fin 1 ⊕ Fin 2` with absorption probabilities `1 / 3` and `2 / 3`, the periodic `Fin 2` swap
   matrix where `IsAbsorbingChain` fails and `1 - Q` is singular, and a block identity sharpness
   witness.

## Main declarations

* `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState`,
  `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState.pow_apply`,
  `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain`,
  `PaperLib.ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_isAbsorbingChain`,
  `PaperLib.ProbabilityTheory.Kernel.meanSetHittingTime_ne_top_of_isAbsorbingChain`.
* `PaperLib.Matrix.IsAbsorbingState`, `PaperLib.Matrix.IsAbsorbingChain`,
  `PaperLib.Matrix.isAbsorbingState_iff_toKernel`,
  `PaperLib.Matrix.isAbsorbingChain_iff_toKernel`.
* `PaperLib.Matrix.IsAbsorbingBlock`, `PaperLib.Matrix.fromBlocks_pow`,
  `PaperLib.Matrix.isAbsorbingBlock_iff_isAbsorbingChain`,
  `PaperLib.Matrix.absorbingFundamental`,
  `PaperLib.Matrix.IsAbsorbingBlock.exists_uniform_contraction`,
  `PaperLib.Matrix.IsAbsorbingBlock.pow_mul_apply_le`,
  `PaperLib.Matrix.IsAbsorbingBlock.tendsto_pow_apply_zero`,
  `PaperLib.Matrix.IsAbsorbingBlock.summable_pow_apply`,
  `PaperLib.Matrix.IsAbsorbingBlock.isUnit_one_sub`,
  `PaperLib.Matrix.IsAbsorbingBlock.inv_one_sub_apply_eq_tsum`,
  `PaperLib.Matrix.IsAbsorbingBlock.tendsto_fromBlocks_pow`,
  `PaperLib.Matrix.IsAbsorbingBlock.inv_one_sub_mul_mulVec_one`.
* `PaperLib.Matrix.threeStateAbsorbingMatrix`, `PaperLib.Matrix.isAbsorbingBlock_threeState`,
  `PaperLib.Matrix.not_isUnichain_threeStateAbsorbingMatrix`,
  `PaperLib.Matrix.absorptionProb_threeState`,
  `PaperLib.Matrix.not_isAbsorbingChain_swapMatrixFinTwo`,
  `PaperLib.Matrix.not_isUnit_one_sub_swapMatrixFinTwo`.

## References

* J. R. Norris, *Markov Chains*, Cambridge Univ. Press, 1997, doi:10.1017/cbo9780511810633.
* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993,
  doi:10.1007/978-1-4471-3267-7.
* J. N. Darroch and E. Seneta, *On quasi-stationary distributions in absorbing discrete-time
  finite Markov chains*, J. Appl. Probab. 2 (1965), 88–100, doi:10.1017/s0021900200031600.
* J. N. Darroch and E. Seneta, *On quasi-stationary distributions in absorbing continuous-time
  finite Markov chains*, J. Appl. Probab. 4 (1967), 192–196, doi:10.1017/s0021900200025341.
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Springer, 1976.
* Zeyi Chen, *Utilitarian Welfare Optimization in the Generalized Vertex Coloring Games: An
  Implication to Venue Selection in Events Planning*, arXiv:2206.09153 (2022) (source licensed
  under CC BY 4.0).

## Tags

Markov chain, absorbing state, absorbing Markov chain, fundamental matrix, Neumann series
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Part 1: Kernel Absorbing States, Absorbing Chains, and Finite-State Absorption -/

namespace PaperLib.ProbabilityTheory.Kernel

section KernelDefs

variable {S : Type*} [MeasurableSpace S]

/-- A state `x : S` is **absorbing** for a transition kernel `κ : Kernel S S` if `κ x` is the
Dirac point mass at `x`. -/
@[expose]
def IsAbsorbingState (κ : Kernel S S) (x : S) : Prop :=
  κ x = Measure.dirac x

/-- Definitional equality for `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState`. -/
theorem isAbsorbingState_def (κ : Kernel S S) (x : S) :
    IsAbsorbingState κ x = (κ x = Measure.dirac x) :=
  rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState`. -/
@[simp, grind =]
theorem isAbsorbingState_iff (κ : Kernel S S) (x : S) :
    IsAbsorbingState κ x ↔ κ x = Measure.dirac x :=
  Iff.rfl

/-- An absorbing state assigns transition measure `Measure.dirac x`. -/
theorem IsAbsorbingState.apply_eq {κ : Kernel S S} {x : S} (hx : IsAbsorbingState κ x) :
    κ x = Measure.dirac x :=
  hx

/-- Every iterate `(κ ^ n) x` starting at an absorbing state `x` equals `Measure.dirac x`. -/
theorem IsAbsorbingState.pow_apply {κ : Kernel S S} {x : S} (hx : IsAbsorbingState κ x) (n : ℕ) :
    (κ ^ n) x = Measure.dirac x := by
  induction n with
  | zero => rw [pow_zero, _root_.ProbabilityTheory.Kernel.one_def,
      _root_.ProbabilityTheory.Kernel.id_apply]
  | succ n ih =>
    change ((κ ^ n) ∘ₖ κ) x = Measure.dirac x
    rw [_root_.ProbabilityTheory.Kernel.comp_apply, hx.apply_eq,
      Measure.dirac_bind (κ ^ n).measurable, ih]

/-- At an absorbing state, the Dirac measure `Measure.dirac x` is invariant under `κ`. -/
theorem IsAbsorbingState.invariant_dirac {κ : Kernel S S} {x : S} (hx : IsAbsorbingState κ x) :
    κ.Invariant (Measure.dirac x) := by
  rw [_root_.ProbabilityTheory.Kernel.Invariant, Measure.dirac_bind κ.measurable, hx.apply_eq]

/-- For a kernel with measurable singletons, `{x}` is closed whenever `x` is absorbing. -/
theorem IsAbsorbingState.isClosedSet_singleton [MeasurableSingletonClass S] {κ : Kernel S S}
    {x : S} (hx : IsAbsorbingState κ x) : κ.IsClosedSet {x} := by
  rw [_root_.ProbabilityTheory.Kernel.isClosedSet_def]
  intro y hy
  rcases hy with rfl
  rw [hx.apply_eq, Measure.dirac_apply' y (measurableSet_singleton y).compl]
  simp

/-- From an absorbing state, every reachable state equals the starting state. -/
theorem IsAbsorbingState.eq_of_reaches [MeasurableSingletonClass S] {κ : Kernel S S} {x y : S}
    (hx : IsAbsorbingState κ x) (hxy : κ.Reaches x y) : y = x := by
  obtain ⟨n, hn⟩ := (_root_.ProbabilityTheory.Kernel.reaches_def x y).mp hxy
  rw [hx.pow_apply n, Measure.dirac_apply' x (measurableSet_singleton y)] at hn
  by_contra hne
  rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))] at hn
  simp at hn

/-- An absorbing state reaches `y` if and only if `y = x`. -/
theorem IsAbsorbingState.reaches_iff [MeasurableSingletonClass S] {κ : Kernel S S} {x y : S}
    (hx : IsAbsorbingState κ x) : κ.Reaches x y ↔ y = x :=
  ⟨hx.eq_of_reaches, fun h ↦ by subst h; exact _root_.ProbabilityTheory.Kernel.Reaches.refl y⟩

/-- Every absorbing state of a Markov kernel is recurrent. -/
theorem IsAbsorbingState.isRecurrent [MeasurableSingletonClass S] {κ : Kernel S S}
    [IsMarkovKernel κ] {x : S} (hx : IsAbsorbingState κ x) : κ.IsRecurrent x := by
  rw [_root_.ProbabilityTheory.Kernel.isRecurrent_iff]
  have h1 : markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → S ↦ ω 1) ⁻¹' {x}) = 1 := by
    rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton x),
      Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable, hx.apply_eq,
      Measure.dirac_apply' x (measurableSet_singleton x)]
    simp
  have hsub : (fun ω : ℕ → S ↦ ω 1) ⁻¹' {x} ⊆
      {ω : ℕ → S | Function.hittingAfter ω {x} 1 ≠ ⊤} := by
    intro ω hω htop
    exact absurd (Set.mem_singleton_iff.mpr hω)
      (Function.hittingAfter_eq_top_iff.mp htop 1 le_rfl)
  exact le_antisymm prob_le_one (h1 ▸ measure_mono hsub)

/-- Every absorbing state of a Markov kernel has mean return time `1`. -/
theorem IsAbsorbingState.meanReturnTime_eq_one [MeasurableSingletonClass S] {κ : Kernel S S}
    [IsMarkovKernel κ] {x : S} (hx : IsAbsorbingState κ x) : κ.meanReturnTime x = 1 := by
  rw [_root_.ProbabilityTheory.Kernel.meanReturnTime_eq_one_add_lintegral_meanHittingTime,
    hx.apply_eq, lintegral_dirac' x (κ.measurable_meanHittingTime_left x),
    _root_.ProbabilityTheory.Kernel.meanHittingTime_self, add_zero]

/-- Every state is absorbing for the identity kernel `Kernel.id`. -/
theorem isAbsorbingState_id (x : S) :
    IsAbsorbingState (_root_.ProbabilityTheory.Kernel.id : Kernel S S) x :=
  _root_.ProbabilityTheory.Kernel.id_apply x

/-- A transition kernel `κ : Kernel S S` is an **absorbing chain** if from every state `x : S`
some absorbing state `y : S` is reachable. -/
@[expose]
def IsAbsorbingChain (κ : Kernel S S) : Prop :=
  ∀ x : S, ∃ y : S, IsAbsorbingState κ y ∧ κ.Reaches x y

/-- Definitional equality for `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain`. -/
theorem isAbsorbingChain_def (κ : Kernel S S) :
    IsAbsorbingChain κ = ∀ x : S, ∃ y : S, IsAbsorbingState κ y ∧ κ.Reaches x y :=
  rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain`. -/
@[grind =]
theorem isAbsorbingChain_iff (κ : Kernel S S) :
    IsAbsorbingChain κ ↔ ∀ x : S, ∃ y : S, IsAbsorbingState κ y ∧ κ.Reaches x y :=
  Iff.rfl

/-- The identity kernel `Kernel.id` is an absorbing chain on every measurable state space. -/
theorem isAbsorbingChain_id :
    IsAbsorbingChain (_root_.ProbabilityTheory.Kernel.id : Kernel S S) :=
  fun x ↦ ⟨x, isAbsorbingState_id x, _root_.ProbabilityTheory.Kernel.Reaches.refl x⟩

/-- In an absorbing chain, the set of all absorbing states is accessible with positive probability
from every starting state. -/
theorem IsAbsorbingChain.exists_pos_pow_apply_absorbing {κ : Kernel S S}
    (hκ : IsAbsorbingChain κ) (x : S) :
    ∃ n : ℕ, 0 < (κ ^ n) x {y : S | IsAbsorbingState κ y} := by
  obtain ⟨y, hy_abs, hy_reach⟩ := hκ x
  obtain ⟨n, hn⟩ := (_root_.ProbabilityTheory.Kernel.reaches_def x y).mp hy_reach
  exact ⟨n, lt_of_lt_of_le hn (measure_mono (Set.singleton_subset_iff.mpr hy_abs))⟩

end KernelDefs

section FiniteAbsorption

variable {S : Type*} [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]

/-- On a finite state space with measurable singletons, the absorbing-state set is measurable. -/
theorem measurableSet_isAbsorbingState (κ : Kernel S S) :
    MeasurableSet {y : S | IsAbsorbingState κ y} :=
  (Set.toFinite _).measurableSet

/-- **Almost-sure absorption for finite absorbing Markov kernels.** For any initial measure `ν`
(finite or not), a finite-state absorbing Markov kernel enters `{y | IsAbsorbingState κ y}` almost
surely in finite time. -/
theorem ae_hittingAfter_ne_top_of_isAbsorbingChain {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsAbsorbingChain κ) (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Function.hittingAfter ω {y : S | IsAbsorbingState κ y} 0 ≠ ⊤ :=
  κ.ae_hittingAfter_ne_top_of_finite (measurableSet_isAbsorbingState κ)
    hκ.exists_pos_pow_apply_absorbing ν

/-- **Eventual stationarity at an absorbing state.** Along almost every trajectory of a finite-state
absorbing Markov kernel, there exists a finite time from which the trajectory remains permanently at
a single absorbing state. -/
theorem ae_eventually_isAbsorbingState_of_isAbsorbingChain {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsAbsorbingChain κ) (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      ∃ N : ℕ, IsAbsorbingState κ (ω N) ∧ ∀ n : ℕ, N ≤ n → ω n = ω N := by
  filter_upwards [ae_hittingAfter_ne_top_of_isAbsorbingChain hκ ν,
    κ.ae_forall_reaches ν] with ω hhit hreach
  have hex : ∃ N : ℕ, IsAbsorbingState κ (ω N) := by
    simpa only [ne_eq, Function.hittingAfter_eq_top_iff, zero_le, forall_const, Set.mem_ofPred_eq,
      not_forall, not_not] using hhit
  obtain ⟨N, hN⟩ := hex
  exact ⟨N, hN, fun n hn ↦ hN.eq_of_reaches (hreach N n hn)⟩

/-- **Uniform absorption tail contraction.** For every finite absorbing Markov kernel `κ`, there
exists a positive horizon `m > 0` such that `κ.maxHittingTail {y | IsAbsorbingState κ y} m < 1`. -/
theorem exists_maxHittingTail_lt_one_of_isAbsorbingChain {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsAbsorbingChain κ) :
    ∃ m : ℕ, 0 < m ∧ κ.maxHittingTail {y : S | IsAbsorbingState κ y} m < 1 :=
  κ.exists_maxHittingTail_lt_one_of_finite (measurableSet_isAbsorbingState κ)
    hκ.exists_pos_pow_apply_absorbing

/-- **Uniform finiteness of mean absorption time.** For every finite absorbing Markov kernel `κ`,
the worst-case expected absorption time `⨆ x, κ.meanSetHittingTime {y | IsAbsorbingState κ y} x` is
strictly less than `⊤`. -/
theorem iSup_meanSetHittingTime_lt_top_of_isAbsorbingChain {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsAbsorbingChain κ) :
    (⨆ x : S, κ.meanSetHittingTime {y : S | IsAbsorbingState κ y} x) < ⊤ :=
  κ.iSup_meanSetHittingTime_lt_top_of_finite (measurableSet_isAbsorbingState κ)
    hκ.exists_pos_pow_apply_absorbing

/-- **Finite mean absorption time from every starting state.** For every finite absorbing Markov
kernel `κ` and starting state `x : S`, `κ.meanSetHittingTime {y | IsAbsorbingState κ y} x ≠ ⊤`. -/
theorem meanSetHittingTime_ne_top_of_isAbsorbingChain {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsAbsorbingChain κ) (x : S) :
    κ.meanSetHittingTime {y : S | IsAbsorbingState κ y} x ≠ ⊤ :=
  κ.meanSetHittingTime_ne_top_of_finite (measurableSet_isAbsorbingState κ)
    hκ.exists_pos_pow_apply_absorbing x

end FiniteAbsorption

end PaperLib.ProbabilityTheory.Kernel

/-! ### Part 2: Matrix Absorbing States, Absorbing Chains, and Kernel Bridges -/

namespace PaperLib.Matrix

section MatrixAbsorbingDefs

/-- A state `x : S` is **absorbing** for a square real matrix `P : Matrix S S ℝ` if `P x x = 1`. -/
@[expose]
def IsAbsorbingState {S : Type*} (P : Matrix S S ℝ) (x : S) : Prop :=
  P x x = 1

/-- Definitional equality for `PaperLib.Matrix.IsAbsorbingState`. -/
theorem isAbsorbingState_def {S : Type*} (P : Matrix S S ℝ) (x : S) :
    IsAbsorbingState P x = (P x x = 1) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Matrix.IsAbsorbingState`. -/
@[simp, grind =]
theorem isAbsorbingState_iff {S : Type*} (P : Matrix S S ℝ) (x : S) :
    IsAbsorbingState P x ↔ P x x = 1 :=
  Iff.rfl

/-- For a row-stochastic matrix, an absorbing state assigns zero mass to all other states. -/
theorem IsAbsorbingState.apply_eq_zero_of_ne {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {x y : S} (hx : IsAbsorbingState P x) (hxy : y ≠ x) :
    P x y = 0 := by
  classical
  have hsum := hP.row_sum x
  have hx1 : P x x = 1 := hx
  have hadd : P x x + P x y ≤ ∑ j : S, P x j := by
    have hmem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ y⟩
    have hle : P x y ≤ ∑ j ∈ Finset.univ.erase x, P x j :=
      Finset.single_le_sum (fun j _ ↦ hP.nonneg x j) hmem
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ P x j) (Finset.mem_univ x)]
  linarith [hP.nonneg x y]

/-- Every natural power `P ^ t` of a row-stochastic matrix leaves an absorbing state fixed. -/
theorem IsAbsorbingState.pow_apply {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {x : S} (hx : IsAbsorbingState P x) (t : ℕ) (y : S) :
    (P ^ t) x y = if y = x then 1 else 0 := by
  induction t generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : y = x
    · simp [h]
    · simp [h, Ne.symm h]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hrow : ∀ z : S, P x z * (P ^ t) z y = if z = x then (P ^ t) x y else 0 := fun z ↦ by
      by_cases hzx : z = x
      · rw [hzx]
        have hx1 : P x x = 1 := hx
        simp [hx1]
      · simp [hx.apply_eq_zero_of_ne hP hzx, hzx]
    simp_rw [hrow]
    simp [ih y]

/-- Every natural power of a row-stochastic matrix has diagonal entry `1` at an absorbing state. -/
theorem IsAbsorbingState.pow_apply_self {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {x : S} (hx : IsAbsorbingState P x) (t : ℕ) :
    (P ^ t) x x = 1 := by
  simp [hx.pow_apply hP t x]

/-- Every natural power of a row-stochastic matrix is row-stochastic. -/
theorem isStochasticMatrix_pow {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (t : ℕ) : IsStochasticMatrix (P ^ t) := by
  induction t with
  | zero => simpa using isStochasticMatrix_one
  | succ t ih => rw [pow_succ]; exact ih.mul hP

/-- A finite matrix `P : Matrix S S ℝ` is an **absorbing Markov chain** if it is row-stochastic
and every state reaches at least one absorbing state in finite time. -/
@[expose]
def IsAbsorbingChain {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) : Prop :=
  IsStochasticMatrix P ∧ ∀ x : S, ∃ y : S, IsAbsorbingState P y ∧ ∃ n : ℕ, 0 < (P ^ n) x y

/-- Definitional equality for `PaperLib.Matrix.IsAbsorbingChain`. -/
theorem isAbsorbingChain_def {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) :
    IsAbsorbingChain P =
      (IsStochasticMatrix P ∧ ∀ x : S, ∃ y : S, IsAbsorbingState P y ∧ ∃ n : ℕ, 0 < (P ^ n) x y) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Matrix.IsAbsorbingChain`. -/
@[grind =]
theorem isAbsorbingChain_iff {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) :
    IsAbsorbingChain P ↔
      (IsStochasticMatrix P ∧ ∀ x : S, ∃ y : S, IsAbsorbingState P y ∧ ∃ n : ℕ, 0 < (P ^ n) x y) :=
  Iff.rfl

/-- An absorbing matrix is row-stochastic. -/
theorem IsAbsorbingChain.isStochasticMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsAbsorbingChain P) : IsStochasticMatrix P :=
  hP.1

/-- The identity matrix on any finite state space is an absorbing chain. -/
theorem isAbsorbingChain_one (S : Type*) [Fintype S] [DecidableEq S] :
    IsAbsorbingChain (1 : Matrix S S ℝ) :=
  ⟨isStochasticMatrix_one, fun x ↦ ⟨x, by simp [isAbsorbingState_iff], 0, by simp⟩⟩

end MatrixAbsorbingDefs

section KernelMatrixBridge

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma toKernel_pow_pos_iff' {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (n : ℕ) (x y : S) :
    0 < ((Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)) ^ n) x {y} ↔
      0 < (P ^ n) x y := by
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hP]

/-- **Kernel–matrix absorbing-state bridge.** For a row-stochastic matrix `P`, state `x` is
absorbing for `P` if and only if `x` is absorbing for the induced Markov kernel. -/
theorem isAbsorbingState_iff_toKernel {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x : S) :
    IsAbsorbingState P x ↔
      PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState
        (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)) x := by
  let κ := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  rw [isAbsorbingState_iff, PaperLib.ProbabilityTheory.Kernel.isAbsorbingState_iff]
  constructor
  · intro hx
    refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton,
      Measure.dirac_apply' x (measurableSet_singleton y)]
    by_cases hyx : y = x
    · subst hyx
      have hcoe : (((IsStochasticMatrix.toRowStochastic hP).val y y : ℝ≥0) : ℝ) = 1 := by
        rw [IsStochasticMatrix.coe_toRowStochastic_apply hP]
        exact hx
      have hnn : (IsStochasticMatrix.toRowStochastic hP).val y y = 1 := NNReal.coe_injective hcoe
      simp [hnn]
    · have hcoe : (((IsStochasticMatrix.toRowStochastic hP).val x y : ℝ≥0) : ℝ) = 0 := by
        rw [IsStochasticMatrix.coe_toRowStochastic_apply hP]
        exact IsAbsorbingState.apply_eq_zero_of_ne hP hx hyx
      have hnn : (IsStochasticMatrix.toRowStochastic hP).val x y = 0 := NNReal.coe_injective hcoe
      simp [hnn, hyx]
  · intro hx
    have h1 : κ x {x} = 1 := by simp [κ, hx]
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_one] at h1
    have hcoe := congrArg (NNReal.toReal) h1
    simpa [IsStochasticMatrix.coe_toRowStochastic_apply hP] using hcoe

/-- **Kernel–matrix absorbing-chain bridge.** A row-stochastic matrix `P` is an absorbing matrix
if and only if its induced Markov kernel is an absorbing kernel. -/
theorem isAbsorbingChain_iff_toKernel {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    IsAbsorbingChain P ↔
      PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain
        (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)) := by
  rw [isAbsorbingChain_iff, PaperLib.ProbabilityTheory.Kernel.isAbsorbingChain_iff]
  simp only [hP, true_and]
  refine forall_congr' fun x ↦ exists_congr fun y ↦ ?_
  rw [isAbsorbingState_iff_toKernel hP y, _root_.ProbabilityTheory.Kernel.reaches_def]
  exact and_congr_right fun _ ↦ (exists_congr fun n ↦ (toKernel_pow_pos_iff' hP n x y).symm)

/-- Kernel bridge specialized to `M : Matrix.rowStochastic ℝ≥0 S`. -/
theorem isAbsorbingChain_iff_toKernel_rowStochastic (M : Matrix.rowStochastic ℝ≥0 S) :
    IsAbsorbingChain (M.val.map NNReal.toReal) ↔
      PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain (Matrix.rowStochastic.toKernel M) := by
  have hStoch : IsStochasticMatrix (M.val.map NNReal.toReal) :=
    ⟨fun _ _ ↦ by simp, fun i ↦ by
      simp only [Matrix.map_apply, ← NNReal.coe_sum, Matrix.sum_row_of_mem_rowStochastic M.property,
        NNReal.coe_one]⟩
  have hM : IsStochasticMatrix.toRowStochastic hStoch = M := by
    apply Subtype.ext
    ext i j
    simp [IsStochasticMatrix.toRowStochastic_def, Real.toNNReal_coe]
  rw [isAbsorbingChain_iff_toKernel hStoch, hM]

/-- The induced Markov kernel of an absorbing matrix is an absorbing kernel. -/
theorem IsAbsorbingChain.isAbsorbingChain_toKernel {P : Matrix S S ℝ} (hP : IsAbsorbingChain P) :
    PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain
      (Matrix.rowStochastic.toKernel
        (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)) :=
  (isAbsorbingChain_iff_toKernel hP.isStochasticMatrix).mp hP

end KernelMatrixBridge

/-! ### Part 3: Canonical Block Decomposition, Contraction, and Fundamental Matrix -/

section BlockDecomposition

variable {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]

/-- A pair `(Q, R)` of transient-to-transient (`Q : Matrix T T ℝ`) and transient-to-absorbing
(`R : Matrix T A ℝ`) blocks is an **absorbing block pair** if `Matrix.fromBlocks Q R 0 1` is
row-stochastic and every transient row has some power of `Q` with row sum strictly below `1`. -/
@[expose]
def IsAbsorbingBlock (Q : Matrix T T ℝ) (R : Matrix T A ℝ) : Prop :=
  IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ∧
    ∀ i : T, ∃ t : ℕ, ∑ j : T, (Q ^ t) i j < 1

/-- Definitional equality for `PaperLib.Matrix.IsAbsorbingBlock`. -/
theorem isAbsorbingBlock_def (Q : Matrix T T ℝ) (R : Matrix T A ℝ) :
    IsAbsorbingBlock Q R =
      (IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ∧
        ∀ i : T, ∃ t : ℕ, ∑ j : T, (Q ^ t) i j < 1) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Matrix.IsAbsorbingBlock`. -/
@[grind =]
theorem isAbsorbingBlock_iff (Q : Matrix T T ℝ) (R : Matrix T A ℝ) :
    IsAbsorbingBlock Q R ↔
      (IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ∧
        ∀ i : T, ∃ t : ℕ, ∑ j : T, (Q ^ t) i j < 1) :=
  Iff.rfl

/-- The canonical block matrix of an absorbing block pair is row-stochastic. -/
theorem IsAbsorbingBlock.isStochasticMatrix {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) :=
  hQR.1

omit [DecidableEq T] in
/-- Characterization of row-stochasticity for the canonical block matrix `fromBlocks Q R 0 1`. -/
theorem isStochasticMatrix_fromBlocks_iff (Q : Matrix T T ℝ) (R : Matrix T A ℝ) :
    IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ↔
      (∀ i j, 0 ≤ Q i j) ∧ (∀ i a, 0 ≤ R i a) ∧ ∀ i : T, ∑ j : T, Q i j + ∑ a : A, R i a = 1 := by
  rw [isStochasticMatrix_iff]
  constructor
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun i j ↦ hnn (Sum.inl i) (Sum.inl j), fun i a ↦ hnn (Sum.inl i) (Sum.inr a),
      fun i ↦ ?_⟩
    simpa [Fintype.sum_sum_type] using hsum (Sum.inl i)
  · rintro ⟨hQ, hR, hsum⟩
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · rcases x with i | a <;> rcases y with j | b
      · exact hQ i j
      · exact hR i b
      · simp
      · by_cases hab : a = b <;> simp [hab]
    · rcases x with i | a
      · simpa [Fintype.sum_sum_type] using hsum i
      · simp [Fintype.sum_sum_type, Matrix.one_apply]

/-- **Exact block power formula.** For every `t : ℕ`, `(Matrix.fromBlocks Q R 0 1) ^ t` equals
`Matrix.fromBlocks (Q ^ t) ((∑ s ∈ Finset.range t, Q ^ s) * R) 0 1`. -/
theorem fromBlocks_pow (Q : Matrix T T ℝ) (R : Matrix T A ℝ) (t : ℕ) :
    (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ^ t =
      Matrix.fromBlocks (Q ^ t) ((∑ s ∈ Finset.range t, Q ^ s) * R)
        (0 : Matrix A T ℝ) (1 : Matrix A A ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_zero, add_zero, pow_succ]
    · rw [Matrix.mul_one, Finset.sum_range_succ, Matrix.add_mul, add_comm]
    · simp
    · simp

private lemma block_rowSum_identity (Q : Matrix T T ℝ) (R : Matrix T A ℝ)
    (hP : IsStochasticMatrix (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)))
    (t : ℕ) (i : T) :
    ∑ j : T, (Q ^ t) i j + ∑ a : A, ((∑ s ∈ Finset.range t, Q ^ s) * R) i a = 1 := by
  have hPt := (isStochasticMatrix_pow hP t).row_sum (Sum.inl i)
  rw [fromBlocks_pow, Fintype.sum_sum_type] at hPt
  simpa using hPt

/-- Every entry of the transient block `Q` in an absorbing block pair is nonnegative. -/
theorem IsAbsorbingBlock.q_nonneg {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) : 0 ≤ Q i j :=
  ((isStochasticMatrix_fromBlocks_iff Q R).mp hQR.1).1 i j

/-- Every entry of the exit block `R` in an absorbing block pair is nonnegative. -/
theorem IsAbsorbingBlock.r_nonneg {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) (a : A) : 0 ≤ R i a :=
  ((isStochasticMatrix_fromBlocks_iff Q R).mp hQR.1).2.1 i a

/-- Every row of `Q` plus the corresponding row of `R` sums to `1`. -/
theorem IsAbsorbingBlock.q_rowSum_add_r_rowSum {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) : ∑ j : T, Q i j + ∑ a : A, R i a = 1 :=
  ((isStochasticMatrix_fromBlocks_iff Q R).mp hQR.1).2.2 i

/-- Every row sum of `Q` is at most `1`. -/
theorem IsAbsorbingBlock.q_rowSum_le_one {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) : ∑ j : T, Q i j ≤ 1 := by
  have hsum := hQR.q_rowSum_add_r_rowSum i
  have hR : 0 ≤ ∑ a : A, R i a := Finset.sum_nonneg fun a _ ↦ hQR.r_nonneg i a
  linarith

/-- Every entry of `Q ^ t` is nonnegative. -/
theorem IsAbsorbingBlock.pow_q_nonneg {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (t : ℕ) (i j : T) : 0 ≤ (Q ^ t) i j := by
  have hnn := (isStochasticMatrix_pow hQR.1 t).nonneg (Sum.inl i) (Sum.inl j)
  simpa [fromBlocks_pow] using hnn

/-- Every row sum of `Q ^ t` is at most `1`. -/
theorem IsAbsorbingBlock.pow_q_rowSum_le_one {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (t : ℕ) (i : T) : ∑ j : T, (Q ^ t) i j ≤ 1 := by
  have hPt := isStochasticMatrix_pow hQR.1 t
  have hsum := block_rowSum_identity Q R hQR.1 t i
  have hR : 0 ≤ ∑ a : A, ((∑ s ∈ Finset.range t, Q ^ s) * R) i a :=
    Finset.sum_nonneg fun a _ ↦ by
      have hnn := hPt.nonneg (Sum.inl i) (Sum.inr a)
      simpa [fromBlocks_pow] using hnn
  linarith

/-- For each transient state `i`, `t ↦ ∑ j, (Q ^ t) i j` is antitone. -/
theorem IsAbsorbingBlock.pow_q_rowSum_antitone {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) : Antitone (fun t : ℕ ↦ ∑ j : T, (Q ^ t) i j) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  calc ∑ j : T, (Q ^ (t + 1)) i j
      = ∑ l : T, (Q ^ t) i l * ∑ j : T, Q l j := by
        simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ l : T, (Q ^ t) i l * 1 :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hQR.q_rowSum_le_one l) (hQR.pow_q_nonneg t i l)
    _ = ∑ l : T, (Q ^ t) i l := by simp

/-- No transient index `i : T` in an absorbing block pair has `Q i i = 1`. -/
theorem IsAbsorbingBlock.diag_ne_one {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) : Q i i ≠ 1 := by
  intro h1
  obtain ⟨t, ht⟩ := hQR.2 i
  have habs : IsAbsorbingState (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ))
      (Sum.inl i) := h1
  have hpow := habs.pow_apply_self hQR.1 t
  rw [fromBlocks_pow, Matrix.fromBlocks_apply₁₁] at hpow
  have hle : (Q ^ t) i i ≤ ∑ j : T, (Q ^ t) i j :=
    Finset.single_le_sum (fun j _ ↦ hQR.pow_q_nonneg t i j) (Finset.mem_univ i)
  linarith

/-- Every transient index `i : T` in an absorbing block pair satisfies `Q i i < 1`. -/
theorem IsAbsorbingBlock.diag_lt_one {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) : Q i i < 1 := by
  have hle : Q i i ≤ ∑ j : T, Q i j :=
    Finset.single_le_sum (fun j _ ↦ hQR.q_nonneg i j) (Finset.mem_univ i)
  exact lt_of_le_of_ne (hle.trans (hQR.q_rowSum_le_one i)) (hQR.diag_ne_one i)

/-- In an absorbing block pair, the absorbing states of `fromBlocks Q R 0 1` are precisely `A`. -/
theorem IsAbsorbingBlock.isAbsorbingState_fromBlocks_iff {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (x : T ⊕ A) :
    IsAbsorbingState (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) x ↔
      ∃ a : A, x = Sum.inr a := by
  rcases x with i | a
  · simp [isAbsorbingState_iff, hQR.diag_ne_one i]
  · simp [isAbsorbingState_iff]

/-- Every absorbing block pair yields an absorbing Markov chain `Matrix.fromBlocks Q R 0 1`. -/
theorem IsAbsorbingBlock.isAbsorbingChain {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    IsAbsorbingChain (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) := by
  refine ⟨hQR.1, fun x ↦ ?_⟩
  rcases x with i | a
  · obtain ⟨t, ht⟩ := hQR.2 i
    have hPt := isStochasticMatrix_pow hQR.1 t
    have hsum := block_rowSum_identity Q R hQR.1 t i
    have hpos_sum : 0 < ∑ a : A, ((∑ s ∈ Finset.range t, Q ^ s) * R) i a := by linarith
    have hRnn (a : A) : 0 ≤ ((∑ s ∈ Finset.range t, Q ^ s) * R) i a := by
      have hnn := hPt.nonneg (Sum.inl i) (Sum.inr a)
      simpa [fromBlocks_pow] using hnn
    obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg fun a _ ↦ hRnn a).mp hpos_sum
    refine ⟨Sum.inr a, ?_, t, ?_⟩
    · simp [isAbsorbingState_iff]
    · simpa [fromBlocks_pow] using ha
  · refine ⟨Sum.inr a, ?_, 0, by simp⟩
    simp [isAbsorbingState_iff]

/-- **Characterization of absorbing block pairs.** `(Q, R)` is an absorbing block pair if and only
if `Matrix.fromBlocks Q R 0 1` is an absorbing Markov chain and no index in `T` is absorbing
(`∀ i : T, Q i i ≠ 1`). -/
theorem isAbsorbingBlock_iff_isAbsorbingChain_and_diag_ne_one (Q : Matrix T T ℝ)
    (R : Matrix T A ℝ) :
    IsAbsorbingBlock Q R ↔
      IsAbsorbingChain (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ∧
        ∀ i : T, Q i i ≠ 1 := by
  constructor
  · intro hQR
    exact ⟨hQR.isAbsorbingChain, hQR.diag_ne_one⟩
  · rintro ⟨⟨hStoch, hreach⟩, hdiag⟩
    refine ⟨hStoch, fun i ↦ ?_⟩
    obtain ⟨y, hy_abs, t, ht⟩ := hreach (Sum.inl i)
    rcases y with j | a
    · exact absurd hy_abs (hdiag j)
    · refine ⟨t, ?_⟩
      have hPt := isStochasticMatrix_pow hStoch t
      have hsum := block_rowSum_identity Q R hStoch t i
      have hRnn (b : A) : 0 ≤ ((∑ s ∈ Finset.range t, Q ^ s) * R) i b := by
        have hnn := hPt.nonneg (Sum.inl i) (Sum.inr b)
        simpa [fromBlocks_pow] using hnn
      have hpos_a : 0 < ((∑ s ∈ Finset.range t, Q ^ s) * R) i a := by
        simpa [fromBlocks_pow] using ht
      have hpos_sum : 0 < ∑ b : A, ((∑ s ∈ Finset.range t, Q ^ s) * R) i b :=
        lt_of_lt_of_le hpos_a
          (Finset.single_le_sum (fun b _ ↦ hRnn b) (Finset.mem_univ a))
      linarith

/-- **Equivalence between `IsAbsorbingBlock` and `IsAbsorbingChain` on transient indices.** When
no index in `T` is absorbing (`∀ i : T, Q i i ≠ 1`), `IsAbsorbingBlock Q R` holds if and only if
`Matrix.fromBlocks Q R 0 1` is an absorbing Markov chain. -/
theorem isAbsorbingBlock_iff_isAbsorbingChain {Q : Matrix T T ℝ} (R : Matrix T A ℝ)
    (hQ : ∀ i : T, Q i i ≠ 1) :
    IsAbsorbingBlock Q R ↔
      IsAbsorbingChain (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) := by
  rw [isAbsorbingBlock_iff_isAbsorbingChain_and_diag_ne_one]
  exact ⟨And.left, fun h ↦ ⟨h, hQ⟩⟩

end BlockDecomposition

section CanonicalPartition

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Canonical partition equivalence splitting a state space `S` into non-absorbing states
`{x : S // ¬ IsAbsorbingState P x}` and absorbing states `{x : S // IsAbsorbingState P x}`. -/
@[expose]
noncomputable def absorbingPartitionEquiv {S : Type*} (P : Matrix S S ℝ) :
    {x : S // ¬ IsAbsorbingState P x} ⊕ {x : S // IsAbsorbingState P x} ≃ S where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun s :=
    @dite _ (IsAbsorbingState P s) (Classical.propDecidable _)
      (fun hs ↦ Sum.inr ⟨s, hs⟩) (fun hs ↦ Sum.inl ⟨s, hs⟩)
  left_inv x := by
    rcases x with ⟨s, hs⟩ | ⟨s, hs⟩ <;> dsimp only <;> split_ifs with h
    · exact absurd h hs
    · rfl
    · rfl
    · exact absurd hs h
  right_inv s := by
    dsimp only
    split_ifs <;> rfl

/-- Evaluation of `PaperLib.Matrix.absorbingPartitionEquiv` on transient states. -/
@[simp, grind =]
theorem absorbingPartitionEquiv_inl {S : Type*} (P : Matrix S S ℝ)
    (x : {x : S // ¬ IsAbsorbingState P x}) :
    absorbingPartitionEquiv P (Sum.inl x) = x.val :=
  rfl

/-- Evaluation of `PaperLib.Matrix.absorbingPartitionEquiv` on absorbing states. -/
@[simp, grind =]
theorem absorbingPartitionEquiv_inr {S : Type*} (P : Matrix S S ℝ)
    (a : {x : S // IsAbsorbingState P x}) :
    absorbingPartitionEquiv P (Sum.inr a) = a.val :=
  rfl

/-- Reindexing any row-stochastic matrix along `PaperLib.Matrix.absorbingPartitionEquiv P`
places it into canonical block form `Matrix.fromBlocks Q R 0 1`. -/
theorem isStochasticMatrix_reindex_sumCompl_eq_fromBlocks {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    P.reindex (absorbingPartitionEquiv P).symm (absorbingPartitionEquiv P).symm =
      Matrix.fromBlocks
        (P.submatrix (Subtype.val : {x : S // ¬ IsAbsorbingState P x} → S) Subtype.val)
        (P.submatrix (Subtype.val : {x : S // ¬ IsAbsorbingState P x} → S)
          (Subtype.val : {x : S // IsAbsorbingState P x} → S))
        (0 : Matrix {x : S // IsAbsorbingState P x} {x : S // ¬ IsAbsorbingState P x} ℝ)
        (1 : Matrix {x : S // IsAbsorbingState P x} {x : S // IsAbsorbingState P x} ℝ) := by
  ext x y
  rcases x with ⟨i, hi⟩ | ⟨a, ha⟩ <;> rcases y with ⟨j, hj⟩ | ⟨b, hb⟩
  · simp [Matrix.reindex_apply]
  · simp [Matrix.reindex_apply]
  · have hne : j ≠ a := fun h ↦ hj (h ▸ ha)
    simp [Matrix.reindex_apply, ha.apply_eq_zero_of_ne hP hne]
  · by_cases hab : a = b
    · subst hab
      have h1 : P a a = 1 := ha
      simp [Matrix.reindex_apply, h1]
    · have hne : b ≠ a := Ne.symm hab
      simp [Matrix.reindex_apply, hab, ha.apply_eq_zero_of_ne hP hne]

private lemma reindex_pow {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (e : m ≃ n) (k : ℕ) :
    (A.reindex e e) ^ k = (A ^ k).reindex e e := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [Matrix.reindex_apply, hij]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun l ↦ (A ^ k) (e.symm i) l * A l (e.symm j)

/-- **Canonical absorbing block decomposition.** Reindexing any finite absorbing matrix `P` along
the partition into non-absorbing and absorbing states produces an `IsAbsorbingBlock` pair. -/
theorem IsAbsorbingChain.isAbsorbingBlock_transient {P : Matrix S S ℝ}
    (hP : IsAbsorbingChain P) :
    @IsAbsorbingBlock
      {x : S // ¬ IsAbsorbingState P x} {x : S // IsAbsorbingState P x}
      (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance
      (P.submatrix Subtype.val Subtype.val)
      (P.submatrix Subtype.val Subtype.val) := by
  classical
  let e := absorbingPartitionEquiv P
  let P' := P.reindex e.symm e.symm
  have hP'_eq : P' = Matrix.fromBlocks
      (P.submatrix (Subtype.val : {x : S // ¬ IsAbsorbingState P x} → S) Subtype.val)
      (P.submatrix (Subtype.val : {x : S // ¬ IsAbsorbingState P x} → S)
        (Subtype.val : {x : S // IsAbsorbingState P x} → S))
      (0 : Matrix {x : S // IsAbsorbingState P x} {x : S // ¬ IsAbsorbingState P x} ℝ)
      (1 : Matrix {x : S // IsAbsorbingState P x} {x : S // IsAbsorbingState P x} ℝ) :=
    isStochasticMatrix_reindex_sumCompl_eq_fromBlocks hP.isStochasticMatrix
  have hP'_chain : IsAbsorbingChain P' := by
    refine ⟨⟨fun x y ↦ hP.isStochasticMatrix.nonneg _ _, fun x ↦ ?_⟩, fun x ↦ ?_⟩
    · change ∑ y, P (e x) (e y) = 1
      exact (e.sum_comp fun s ↦ P (e x) s).trans (hP.isStochasticMatrix.row_sum (e x))
    · obtain ⟨y, hy_abs, n, hn⟩ := hP.2 (e x)
      refine ⟨e.symm y, ?_, n, ?_⟩
      · simpa [P', isAbsorbingState_iff] using hy_abs
      · have hpow : (P' ^ n) x (e.symm y) = (P ^ n) (e x) y := by
          change ((P.reindex e.symm e.symm) ^ n) x (e.symm y) = _
          rw [reindex_pow]
          simp [Matrix.reindex_apply]
        simpa [hpow] using hn
  rw [hP'_eq] at hP'_chain
  have hiff := @isAbsorbingBlock_iff_isAbsorbingChain
    {x : S // ¬ IsAbsorbingState P x} {x : S // IsAbsorbingState P x}
    (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance
    (P.submatrix Subtype.val Subtype.val)
    (P.submatrix Subtype.val Subtype.val)
    fun i ↦ i.property
  refine hiff.mpr ?_
  convert hP'_chain

end CanonicalPartition

section ContractionAndFundamental

variable {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]

/-- **Uniform block contraction.** In an absorbing block pair `(Q, R)`, there exist a positive
horizon `m > 0` and a contraction factor `ρ ∈ [0, 1)` such that every row sum of `Q ^ m` is at
most `ρ`. -/
theorem IsAbsorbingBlock.exists_uniform_contraction {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    ∃ m : ℕ, 0 < m ∧ ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ i : T, ∑ j : T, (Q ^ m) i j ≤ ρ := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨1, Nat.zero_lt_one, 0, zero_lt_one, le_rfl, fun i ↦ isEmptyElim i⟩
  · have hex : ∀ i : T, ∃ t : ℕ, ∑ j : T, (Q ^ t) i j < 1 := hQR.2
    choose t ht using hex
    let m : ℕ := 1 + Finset.univ.sup t
    have hm : 0 < m := by omega
    have hm_lt : ∀ i : T, ∑ j : T, (Q ^ m) i j < 1 := fun i ↦ by
      have hti_le : t i ≤ m := (Finset.le_sup (Finset.mem_univ i)).trans (by omega)
      exact (hQR.pow_q_rowSum_antitone i hti_le).trans_lt (ht i)
    let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : T ↦ ∑ j : T, (Q ^ m) i j)
    have hρ_lt : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hm_lt i
    obtain ⟨i₀⟩ := hT
    have hρ0 : 0 ≤ ρ :=
      (Finset.sum_nonneg fun j _ ↦ hQR.pow_q_nonneg m i₀ j).trans
        (Finset.le_sup' (fun i : T ↦ ∑ j : T, (Q ^ m) i j) (Finset.mem_univ i₀))
    exact ⟨m, hm, ρ, hρ_lt, hρ0,
      fun i ↦ Finset.le_sup' (fun k : T ↦ ∑ j : T, (Q ^ m) k j) (Finset.mem_univ i)⟩

/-- **Geometric decay of block row sums.** If every row sum of `Q ^ m` is at most `ρ` (with
`0 ≤ ρ`), then every row sum of `Q ^ (k * m)` is at most `ρ ^ k`. -/
theorem IsAbsorbingBlock.pow_mul_rowSum_le {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) {m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hm : ∀ i : T, ∑ j : T, (Q ^ m) i j ≤ ρ) (k : ℕ) (i : T) :
    ∑ j : T, (Q ^ (k * m)) i j ≤ ρ ^ k := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    calc ∑ j : T, (Q ^ ((k + 1) * m)) i j
        = ∑ l : T, (Q ^ (k * m)) i l * ∑ j : T, (Q ^ m) l j := by
          rw [Nat.succ_mul, pow_add]
          simp_rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ l : T, (Q ^ (k * m)) i l * ρ :=
          Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (hm l) (hQR.pow_q_nonneg (k * m) i l)
      _ = (∑ l : T, (Q ^ (k * m)) i l) * ρ := (Finset.sum_mul _ _ _).symm
      _ ≤ ρ ^ k * ρ := mul_le_mul_of_nonneg_right ih hρ0
      _ = ρ ^ (k + 1) := (pow_succ ρ k).symm

/-- **Geometric entrywise block decay.** If every row sum of `Q ^ m` is at most `ρ` (with
`0 ≤ ρ`), then `(Q ^ (k * m)) i j ≤ ρ ^ k` for all `k : ℕ` and `i, j : T`. -/
theorem IsAbsorbingBlock.pow_mul_apply_le {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) {m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hm : ∀ i : T, ∑ j : T, (Q ^ m) i j ≤ ρ) (k : ℕ) (i j : T) :
    (Q ^ (k * m)) i j ≤ ρ ^ k :=
  (Finset.single_le_sum (fun l _ ↦ hQR.pow_q_nonneg (k * m) i l) (Finset.mem_univ j)).trans
    (hQR.pow_mul_rowSum_le hρ0 hm k i)

private lemma pow_apply_le_div_of_contraction {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) {m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hm : ∀ i : T, ∑ j : T, (Q ^ m) i j ≤ ρ) (t : ℕ) (i j : T) :
    (Q ^ t) i j ≤ ρ ^ (t / m) := by
  have hle_sum : (Q ^ t) i j ≤ ∑ l : T, (Q ^ t) i l :=
    Finset.single_le_sum (fun l _ ↦ hQR.pow_q_nonneg t i l) (Finset.mem_univ j)
  have hanti : ∑ l : T, (Q ^ t) i l ≤ ∑ l : T, (Q ^ ((t / m) * m)) i l :=
    hQR.pow_q_rowSum_antitone i (Nat.div_mul_le_self t m)
  exact hle_sum.trans (hanti.trans (hQR.pow_mul_rowSum_le hρ0 hm (t / m) i))

/-- **Entrywise convergence of `Q ^ t` to zero.** For every absorbing block pair `(Q, R)`,
`(Q ^ t) i j → 0` as `t → ∞`. -/
theorem IsAbsorbingBlock.tendsto_pow_apply_zero {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) :
    Tendsto (fun t : ℕ ↦ (Q ^ t) i j) atTop (𝓝 0) := by
  obtain ⟨m, hm_pos, ρ, hρ_lt, hρ0, hm⟩ := hQR.exists_uniform_contraction
  have hdiv : Tendsto (fun t : ℕ ↦ t / m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K * m, fun t ht ↦ (Nat.le_div_iff_mul_le hm_pos).mpr ht⟩
  have hρ_lim : Tendsto (fun t : ℕ ↦ ρ ^ (t / m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ_lt).comp hdiv
  exact squeeze_zero (fun t ↦ hQR.pow_q_nonneg t i j)
    (fun t ↦ pow_apply_le_div_of_contraction hQR hρ0 hm t i j) hρ_lim

/-- **Matrix convergence `Q ^ t → 0`.** For every absorbing block pair `(Q, R)`, `Q ^ t → 0` in the
matrix topology on `Matrix T T ℝ`. -/
theorem IsAbsorbingBlock.tendsto_pow_zero {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    Tendsto (fun t : ℕ ↦ Q ^ t) atTop (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hQR.tendsto_pow_apply_zero i j

private lemma sum_range_mul_pow_div {m : ℕ} (hm : 0 < m) (ρ : ℝ) (K : ℕ) :
    ∑ t ∈ Finset.range (K * m), ρ ^ (t / m) = (m : ℝ) * ∑ k ∈ Finset.range K, ρ ^ k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hterm : ∀ r ∈ Finset.range m, ρ ^ ((K * m + r) / m) = ρ ^ K := fun r hr ↦ by
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hdiv : (K * m + r) / m = K := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr_lt, add_zero]
      rw [hdiv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Entrywise summability of `Q ^ t`.** For every absorbing block pair `(Q, R)`, the series
`fun t ↦ (Q ^ t) i j` is summable over `ℕ`. -/
theorem IsAbsorbingBlock.summable_pow_apply {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) :
    Summable (fun t : ℕ ↦ (Q ^ t) i j) := by
  obtain ⟨m, hm_pos, ρ, hρ_lt, hρ0, hm⟩ := hQR.exists_uniform_contraction
  refine summable_of_sum_range_le (fun t ↦ hQR.pow_q_nonneg t i j)
    (c := (m : ℝ) * (1 - ρ)⁻¹) fun N ↦ ?_
  have hN_le : N ≤ (N + 1) * m := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) hm_pos)
  calc ∑ t ∈ Finset.range N, (Q ^ t) i j
      ≤ ∑ t ∈ Finset.range ((N + 1) * m), (Q ^ t) i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le)
          fun t _ _ ↦ hQR.pow_q_nonneg t i j
    _ ≤ ∑ t ∈ Finset.range ((N + 1) * m), ρ ^ (t / m) :=
        Finset.sum_le_sum fun t _ ↦ pow_apply_le_div_of_contraction hQR hρ0 hm t i j
    _ = (m : ℝ) * ∑ k ∈ Finset.range (N + 1), ρ ^ k := sum_range_mul_pow_div hm_pos ρ (N + 1)
    _ ≤ (m : ℝ) * (1 - ρ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
        calc ∑ k ∈ Finset.range (N + 1), ρ ^ k
            ≤ ∑' k : ℕ, ρ ^ k :=
              (summable_geometric_of_lt_one hρ0 hρ_lt).sum_le_tsum (Finset.range (N + 1))
                fun k _ ↦ pow_nonneg hρ0 k
          _ = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ0 hρ_lt

/-- **Matrix summability of `Q ^ t`.** For every absorbing block pair `(Q, R)`, `fun t ↦ Q ^ t` is
summable in `Matrix T T ℝ`. -/
theorem IsAbsorbingBlock.summable_pow {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : Summable (fun t : ℕ ↦ Q ^ t) :=
  Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hQR.summable_pow_apply i j

/-- The **absorbing fundamental matrix** associated with a transient block `Q : Matrix T T ℝ`,
defined as `N = (1 - Q)⁻¹`. -/
@[expose]
noncomputable def absorbingFundamental (Q : Matrix T T ℝ) : Matrix T T ℝ :=
  (1 - Q)⁻¹

/-- Definitional equality for `PaperLib.Matrix.absorbingFundamental`. -/
theorem absorbingFundamental_def (Q : Matrix T T ℝ) :
    absorbingFundamental Q = (1 - Q)⁻¹ :=
  rfl

private lemma partial_sum_one_sub_identities (Q : Matrix T T ℝ) (N : ℕ) :
    (1 - Q) * (∑ t ∈ Finset.range N, Q ^ t) = 1 - Q ^ N ∧
      (∑ t ∈ Finset.range N, Q ^ t) * (1 - Q) = 1 - Q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    constructor
    · rw [Finset.sum_range_succ, Matrix.mul_add, ih.1, sub_mul, Matrix.one_mul, ← pow_succ']
      abel
    · rw [Finset.sum_range_succ, Matrix.add_mul, ih.2, mul_sub, Matrix.mul_one, ← pow_succ]
      abel

private lemma one_sub_mul_tsum_pow {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    (1 - Q) * (∑' t : ℕ, Q ^ t) = 1 ∧ (∑' t : ℕ, Q ^ t) * (1 - Q) = 1 := by
  have hsum := hQR.summable_pow
  have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix T T ℝ) - Q ^ N) atTop (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hQR.tendsto_pow_zero
  have hl : Tendsto (fun N : ℕ ↦ (1 - Q) * ∑ t ∈ Finset.range N, Q ^ t) atTop
      (𝓝 ((1 - Q) * ∑' t : ℕ, Q ^ t)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have hr : Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N, Q ^ t) * (1 - Q)) atTop
      (𝓝 ((∑' t : ℕ, Q ^ t) * (1 - Q))) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  exact ⟨tendsto_nhds_unique hl
      (hrhs.congr fun N ↦ (partial_sum_one_sub_identities Q N).1.symm),
    tendsto_nhds_unique hr
      (hrhs.congr fun N ↦ (partial_sum_one_sub_identities Q N).2.symm)⟩

/-- For every absorbing block pair `(Q, R)`, `1 - Q` is invertible (`IsUnit (1 - Q)`). -/
theorem IsAbsorbingBlock.isUnit_one_sub {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : IsUnit (1 - Q) :=
  let ⟨hl, hr⟩ := one_sub_mul_tsum_pow hQR
  ⟨⟨1 - Q, ∑' t : ℕ, Q ^ t, hl, hr⟩, rfl⟩

/-- Right-inverse identity `(1 - Q) * (1 - Q)⁻¹ = 1` for an absorbing block pair. -/
theorem IsAbsorbingBlock.one_sub_mul_inv {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : (1 - Q) * (1 - Q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (1 - Q) ((Matrix.isUnit_iff_isUnit_det _).mp hQR.isUnit_one_sub)

/-- Left-inverse identity `(1 - Q)⁻¹ * (1 - Q) = 1` for an absorbing block pair. -/
theorem IsAbsorbingBlock.inv_mul_one_sub {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : (1 - Q)⁻¹ * (1 - Q) = 1 :=
  Matrix.nonsing_inv_mul (1 - Q) ((Matrix.isUnit_iff_isUnit_det _).mp hQR.isUnit_one_sub)

/-- Right-inverse identity `(1 - Q) * absorbingFundamental Q = 1`. -/
theorem IsAbsorbingBlock.one_sub_mul_absorbingFundamental {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : (1 - Q) * absorbingFundamental Q = 1 :=
  hQR.one_sub_mul_inv

/-- Left-inverse identity `absorbingFundamental Q * (1 - Q) = 1`. -/
theorem IsAbsorbingBlock.absorbingFundamental_mul_one_sub {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : absorbingFundamental Q * (1 - Q) = 1 :=
  hQR.inv_mul_one_sub

/-- **Neumann series `HasSum` representation.** For every absorbing block pair `(Q, R)`,
`HasSum (fun t ↦ Q ^ t) (1 - Q)⁻¹`. -/
theorem IsAbsorbingBlock.hasSum_pow_inv_one_sub {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : HasSum (fun t : ℕ ↦ Q ^ t) (1 - Q)⁻¹ := by
  rw [Matrix.inv_eq_right_inv (one_sub_mul_tsum_pow hQR).1]
  exact hQR.summable_pow.hasSum

/-- Matrix `tsum` formula `(1 - Q)⁻¹ = ∑' t : ℕ, Q ^ t`. -/
theorem IsAbsorbingBlock.inv_one_sub_eq_tsum {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : (1 - Q)⁻¹ = ∑' t : ℕ, Q ^ t :=
  hQR.hasSum_pow_inv_one_sub.tsum_eq.symm

/-- **Entrywise Neumann series.** For every absorbing block pair `(Q, R)` and `i, j : T`,
`(1 - Q)⁻¹ i j = ∑' t : ℕ, (Q ^ t) i j`. -/
theorem IsAbsorbingBlock.inv_one_sub_apply_eq_tsum {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) : (1 - Q)⁻¹ i j = ∑' t : ℕ, (Q ^ t) i j := by
  simpa using (Pi.hasSum.mp (Pi.hasSum.mp hQR.hasSum_pow_inv_one_sub i) j).tsum_eq.symm

/-- Entrywise Neumann series written via `PaperLib.Matrix.absorbingFundamental`. -/
theorem IsAbsorbingBlock.absorbingFundamental_apply_eq_tsum {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) :
    absorbingFundamental Q i j = ∑' t : ℕ, (Q ^ t) i j :=
  hQR.inv_one_sub_apply_eq_tsum i j

/-- Every entry of `(1 - Q)⁻¹` is nonnegative. -/
theorem IsAbsorbingBlock.inv_one_sub_nonneg {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) : 0 ≤ (1 - Q)⁻¹ i j := by
  rw [hQR.inv_one_sub_apply_eq_tsum i j]
  exact tsum_nonneg fun t ↦ hQR.pow_q_nonneg t i j

/-- Every entry of `absorbingFundamental Q` is nonnegative. -/
theorem IsAbsorbingBlock.absorbingFundamental_nonneg {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i j : T) : 0 ≤ absorbingFundamental Q i j :=
  hQR.inv_one_sub_nonneg i j

/-- Fundamental-matrix recurrence `absorbingFundamental Q = 1 + Q * absorbingFundamental Q`. -/
theorem IsAbsorbingBlock.absorbingFundamental_eq_one_add_mul {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    absorbingFundamental Q = 1 + Q * absorbingFundamental Q := by
  have h := hQR.one_sub_mul_absorbingFundamental
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h
  exact h

/-- Fundamental-matrix right recurrence
`absorbingFundamental Q = 1 + absorbingFundamental Q * Q`. -/
theorem IsAbsorbingBlock.absorbingFundamental_eq_one_add_mul_right {Q : Matrix T T ℝ}
    {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) :
    absorbingFundamental Q = 1 + absorbingFundamental Q * Q := by
  have h := hQR.absorbingFundamental_mul_one_sub
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add] at h
  exact h

/-- **Limiting transition matrix for absorbing Markov chains.** As `t → ∞`, the block powers
`(Matrix.fromBlocks Q R 0 1) ^ t` converge to `Matrix.fromBlocks 0 ((1 - Q)⁻¹ * R) 0 1`. -/
theorem IsAbsorbingBlock.tendsto_fromBlocks_pow {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) :
    Tendsto (fun t : ℕ ↦ (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) ^ t)
      atTop (𝓝 (Matrix.fromBlocks 0 ((1 - Q)⁻¹ * R)
        (0 : Matrix A T ℝ) (1 : Matrix A A ℝ))) := by
  have hR_lim : Tendsto (fun t : ℕ ↦ (∑ s ∈ Finset.range t, Q ^ s) * R) atTop
      (𝓝 ((1 - Q)⁻¹ * R)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp
      hQR.hasSum_pow_inv_one_sub.tendsto_sum_nat
  refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
  rcases x with i | a <;> rcases y with j | b
  · simpa [fromBlocks_pow] using hQR.tendsto_pow_apply_zero i j
  · have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR_lim i) b
    simpa [fromBlocks_pow] using h
  · simp [fromBlocks_pow]
  · simp [fromBlocks_pow]

/-- Every entry of the absorption probability matrix `(1 - Q)⁻¹ * R` is nonnegative. -/
theorem IsAbsorbingBlock.inv_one_sub_mul_nonneg {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) (a : A) : 0 ≤ ((1 - Q)⁻¹ * R) i a := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQR.inv_one_sub_nonneg i j) (hQR.r_nonneg j a)

/-- **Unit row sums of the absorption probability matrix.** For every absorbing block pair `(Q, R)`,
`((1 - Q)⁻¹ * R) *ᵥ 1 = 1`. -/
theorem IsAbsorbingBlock.inv_one_sub_mul_mulVec_one {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : ((1 - Q)⁻¹ * R) *ᵥ 1 = 1 := by
  have hR_mulVec : R *ᵥ 1 = (1 - Q) *ᵥ 1 := by
    ext i
    have hsum := hQR.q_rowSum_add_r_rowSum i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.one_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    linarith
  calc ((1 - Q)⁻¹ * R) *ᵥ 1
      = (1 - Q)⁻¹ *ᵥ (R *ᵥ 1) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (1 - Q)⁻¹ *ᵥ ((1 - Q) *ᵥ 1) := by rw [hR_mulVec]
    _ = ((1 - Q)⁻¹ * (1 - Q)) *ᵥ 1 := Matrix.mulVec_mulVec _ _ _
    _ = 1 := by rw [hQR.inv_mul_one_sub, Matrix.one_mulVec]

/-- Unit row sums written via `PaperLib.Matrix.absorbingFundamental`. -/
theorem IsAbsorbingBlock.absorbingFundamental_mul_mulVec_one {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) : (absorbingFundamental Q * R) *ᵥ 1 = 1 :=
  hQR.inv_one_sub_mul_mulVec_one

/-- Discrete harmonic equation `(1 - Q) * (absorbingFundamental Q * R) = R`. -/
theorem IsAbsorbingBlock.one_sub_mul_absorbingFundamental_mul_right {Q : Matrix T T ℝ}
    {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) :
    (1 - Q) * (absorbingFundamental Q * R) = R := by
  rw [← Matrix.mul_assoc, hQR.one_sub_mul_absorbingFundamental, Matrix.one_mul]

/-- Expected absorption-time Poisson equation `(1 - Q) *ᵥ (absorbingFundamental Q *ᵥ 1) = 1`. -/
theorem IsAbsorbingBlock.one_sub_mulVec_absorbingFundamental_mulVec_one {Q : Matrix T T ℝ}
    {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) :
    (1 - Q) *ᵥ (absorbingFundamental Q *ᵥ 1) = 1 := by
  rw [Matrix.mulVec_mulVec, hQR.one_sub_mul_absorbingFundamental, Matrix.one_mulVec]

/-- Uniqueness of the expected absorption-time vector: any `v : T → ℝ` with `(1 - Q) *ᵥ v = 1`
equals `absorbingFundamental Q *ᵥ 1`. -/
theorem IsAbsorbingBlock.eq_absorbingFundamental_mulVec_one_of_one_sub_mulVec {Q : Matrix T T ℝ}
    {R : Matrix T A ℝ} (hQR : IsAbsorbingBlock Q R) {v : T → ℝ} (hv : (1 - Q) *ᵥ v = 1) :
    v = absorbingFundamental Q *ᵥ 1 := by
  calc v = (absorbingFundamental Q * (1 - Q)) *ᵥ v := by
        rw [hQR.absorbingFundamental_mul_one_sub, Matrix.one_mulVec]
    _ = absorbingFundamental Q *ᵥ ((1 - Q) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = absorbingFundamental Q *ᵥ 1 := by rw [hv]

end ContractionAndFundamental

section ProbabilisticBridge

variable {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  [MeasurableSpace (T ⊕ A)] [MeasurableSingletonClass (T ⊕ A)]

/-- **Exact trajectory absorption probability into a specific absorbing state.** Starting from a
transient state `Sum.inl i`, the `markovChainLaw` probability of eventually hitting the absorbing
state `Sum.inr a` equals `ENNReal.ofReal (((1 - Q)⁻¹ * R) i a)`. -/
theorem IsAbsorbingBlock.markovChainLaw_hittingAfter_inr_eq {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) (a : A) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    markovChainLaw (Measure.dirac (Sum.inl i)) κ
        {ω : ℕ → T ⊕ A | Function.hittingAfter ω {Sum.inr a} 0 ≠ ⊤} =
      ENNReal.ofReal (((1 - Q)⁻¹ * R) i a) := by
  dsimp only
  let P := Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)
  let κ : Kernel (T ⊕ A) (T ⊕ A) :=
    Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic (S := T ⊕ A) hQR.isStochasticMatrix)
  let μ := markovChainLaw (Measure.dirac (Sum.inl i)) κ
  let R_ev : Set (ℕ → T ⊕ A) := {ω | ∀ m n : ℕ, m ≤ n → κ.Reaches (ω m) (ω n)}
  have hae_reach : ∀ᵐ ω ∂μ, ω ∈ R_ev := κ.ae_forall_reaches (Measure.dirac (Sum.inl i))
  have hR_meas : MeasurableSet R_ev := by
    have : R_ev = ⋂ m : ℕ, ⋂ n : ℕ, ⋂ _ : m ≤ n,
        (fun ω : ℕ → T ⊕ A ↦ (ω m, ω n)) ⁻¹' {p : (T ⊕ A) × (T ⊕ A) | κ.Reaches p.1 p.2} := by
      ext ω; simp [R_ev]
    rw [this]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact (Set.toFinite _).measurableSet.preimage
      ((measurable_pi_apply m).prodMk (measurable_pi_apply n))
  let E : ℕ → Set (ℕ → T ⊕ A) := fun t ↦ R_ev ∩ {ω | ω t = Sum.inr a}
  have hE_meas (t : ℕ) : MeasurableSet (E t) :=
    hR_meas.inter ((measurableSet_singleton (Sum.inr a)).preimage (measurable_pi_apply t))
  have ha_abs : PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ (Sum.inr a) :=
    (isAbsorbingState_iff_toKernel hQR.isStochasticMatrix (Sum.inr a)).mp
      (by simp [isAbsorbingState_iff])
  have hE_mono : Monotone E := fun m n hmn ω ⟨hωR, hωm⟩ ↦
    ⟨hωR, ha_abs.eq_of_reaches (hωm ▸ hωR m n hmn)⟩
  have hE_meas_eq (t : ℕ) : μ (E t) = ENNReal.ofReal ((P ^ t) (Sum.inl i) (Sum.inr a)) := by
    have hcongr : E t =ᵐ[μ] {ω : ℕ → T ⊕ A | ω t = Sum.inr a} := by
      filter_upwards [hae_reach] with ω hω
      simp [E, hω]
    rw [measure_congr hcongr]
    change μ ((fun ω : ℕ → T ⊕ A ↦ ω t) ⁻¹' {Sum.inr a}) = _
    rw [← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton (Sum.inr a)),
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ t).measurable,
      ← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ← ENNReal.ofReal_coe_nnreal,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply]
  have hUnion_eq : (⋃ t : ℕ, E t) =ᵐ[μ]
      {ω : ℕ → T ⊕ A | Function.hittingAfter ω {Sum.inr a} 0 ≠ ⊤} := by
    filter_upwards [hae_reach] with ω hω
    simp [E, hω, Function.hittingAfter_eq_top_iff]
  have hlim1 : Tendsto (fun t : ℕ ↦ μ (E t)) atTop
      (𝓝 (μ {ω : ℕ → T ⊕ A | Function.hittingAfter ω {Sum.inr a} 0 ≠ ⊤})) := by
    rw [← measure_congr hUnion_eq]
    exact tendsto_measure_iUnion_atTop hE_mono
  have hlim2 : Tendsto (fun t : ℕ ↦ μ (E t)) atTop (𝓝 (ENNReal.ofReal (((1 - Q)⁻¹ * R) i a))) := by
    simp_rw [hE_meas_eq]
    have hpow_lim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQR.tendsto_fromBlocks_pow (Sum.inl i))
      (Sum.inr a)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow_lim
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Exact mean absorption time from the fundamental matrix.** Starting from a transient state
`Sum.inl i`, the expected hitting time
`κ.meanSetHittingTime {y | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y} (Sum.inl i)`
equals `ENNReal.ofReal (((1 - Q)⁻¹ *ᵥ 1) i)`. -/
theorem IsAbsorbingBlock.meanSetHittingTime_inl_eq {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : IsAbsorbingBlock Q R) (i : T) :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hQR.isStochasticMatrix)
    κ.meanSetHittingTime
        {y : T ⊕ A | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y} (Sum.inl i) =
      ENNReal.ofReal (((1 - Q)⁻¹ *ᵥ 1) i) := by
  dsimp only
  let κ : Kernel (T ⊕ A) (T ⊕ A) :=
    Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic (S := T ⊕ A) hQR.isStochasticMatrix)
  let μ := markovChainLaw (Measure.dirac (Sum.inl i)) κ
  let A_set : Set (T ⊕ A) :=
    {y | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y}
  have hA_eq : A_set = Set.range Sum.inr := by
    ext y
    simp only [A_set, Set.mem_ofPred_eq, Set.mem_range]
    rw [← isAbsorbingState_iff_toKernel hQR.isStochasticMatrix y]
    exact (hQR.isAbsorbingState_fromBlocks_iff y).trans (exists_congr fun a ↦ eq_comm)
  have hA_meas : MeasurableSet A_set :=
    PaperLib.ProbabilityTheory.Kernel.measurableSet_isAbsorbingState κ
  rw [_root_.ProbabilityTheory.Kernel.meanSetHittingTime_def,
    lintegral_toENNReal_eq_tsum_measure_ge_succ μ
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA_meas).measurable']
  have hae_reach : ∀ᵐ ω ∂μ, ∀ m n : ℕ, m ≤ n → κ.Reaches (ω m) (ω n) :=
    κ.ae_forall_reaches (Measure.dirac (Sum.inl i))
  have htail (k : ℕ) :
      μ {ω : ℕ → T ⊕ A | ((k + 1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω A_set 0} =
        ENNReal.ofReal (∑ j : T, (Q ^ k) i j) := by
    have hcongr :
        {ω : ℕ → T ⊕ A | ((k + 1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω A_set 0} =ᵐ[μ]
          {ω : ℕ → T ⊕ A | ω k ∈ Set.range Sum.inl} := by
      filter_upwards [hae_reach] with ω hω
      constructor
      · intro hge
        have hnot : ω k ∉ A_set := fun hmem ↦ by
          have hle := Function.hittingAfter_le_of_mem (f := ω) (Nat.zero_le k) hmem
          have hk : k + 1 ≤ k := WithTop.coe_le_coe.mp (hge.trans hle)
          omega
        rw [hA_eq] at hnot
        rcases hwk : ω k with j | a
        · exact ⟨j, rfl⟩
        · exact absurd ⟨a, hwk.symm⟩ hnot
      · rintro ⟨j, hj⟩
        by_contra! hlt
        rw [Nat.cast_withTop, Function.hittingAfter_lt_iff] at hlt
        obtain ⟨n, ⟨_, hn_lt⟩, hn_mem⟩ := hlt
        have hn_abs : PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ (ω n) := hn_mem
        have heq : ω k = ω n := hn_abs.eq_of_reaches (hω n k (by omega))
        rw [hA_eq] at hn_mem
        obtain ⟨a, ha⟩ := hn_mem
        exact Sum.inl_ne_inr (hj.trans (heq.trans ha.symm))
    rw [measure_congr hcongr]
    change μ ((fun ω : ℕ → T ⊕ A ↦ ω k) ⁻¹' Set.range Sum.inl) = _
    rw [← Measure.map_apply (measurable_pi_apply k) (Set.toFinite _).measurableSet,
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ k).measurable,
      ← Matrix.rowStochastic.toKernel_pow]
    have hrange : Set.range (Sum.inl : T → T ⊕ A) = ⋃ j : T, {Sum.inl j} := by
      ext y; simp [eq_comm]
    rw [hrange, measure_iUnion (fun j₁ j₂ hne ↦ by simp [hne])
      (fun j ↦ measurableSet_singleton (Sum.inl j)), tsum_fintype]
    have hterm (j : T) : (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic
        (S := T ⊕ A) hQR.isStochasticMatrix ^ k)) (Sum.inl i) {Sum.inl j} =
        ENNReal.ofReal ((Q ^ k) i j) := by
      rw [Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
        ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_pow_apply,
        fromBlocks_pow, Matrix.fromBlocks_apply₁₁]
    simp_rw [hterm]
    exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hQR.pow_q_nonneg k i j).symm
  simp_rw [htail]
  have hsum_rows : Summable (fun k : ℕ ↦ ∑ j : T, (Q ^ k) i j) :=
    summable_sum fun j _ ↦ hQR.summable_pow_apply i j
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Finset.sum_nonneg fun j _ ↦ hQR.pow_q_nonneg k i j)
    hsum_rows]
  congr 1
  rw [Summable.tsum_finsetSum (fun j _ ↦ hQR.summable_pow_apply i j)]
  simp_rw [← hQR.inv_one_sub_apply_eq_tsum i]
  simp [Matrix.mulVec, dotProduct]

end ProbabilisticBridge

/-! ### Part 4: Concrete Non-Unichain and Periodic Separation Witnesses -/

section Witnesses

/-- Transient transition block `Q = [[1/4]]` on `Fin 1` for the 3-state absorbing chain. -/
@[expose]
noncomputable def threeStateQ : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ (1 / 4 : ℝ)

/-- Definitional equality for `PaperLib.Matrix.threeStateQ`. -/
theorem threeStateQ_def : threeStateQ = fun _ _ : Fin 1 ↦ (1 / 4 : ℝ) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.threeStateQ`. -/
@[simp, grind =]
theorem threeStateQ_apply (i j : Fin 1) : threeStateQ i j = 1 / 4 :=
  rfl

/-- Transient-to-absorbing exit block `R = [[1/4, 1/2]]` on `Fin 1 × Fin 2`. -/
@[expose]
noncomputable def threeStateR : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 / 4 : ℝ) else 1 / 2

/-- Definitional equality for `PaperLib.Matrix.threeStateR`. -/
theorem threeStateR_def :
    threeStateR =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 / 4 : ℝ) else 1 / 2 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.threeStateR`. -/
@[simp, grind =]
theorem threeStateR_apply (i : Fin 1) (j : Fin 2) :
    threeStateR i j = if j = 0 then 1 / 4 else 1 / 2 :=
  rfl

/-- Concrete 3-state absorbing Markov chain on `Fin 1 ⊕ Fin 2` with transient state `Sum.inl 0`
and two distinct absorbing states `Sum.inr 0`, `Sum.inr 1`. -/
@[expose]
noncomputable def threeStateAbsorbingMatrix : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks threeStateQ threeStateR 0 1

/-- Definitional equality for `PaperLib.Matrix.threeStateAbsorbingMatrix`. -/
theorem threeStateAbsorbingMatrix_def :
    threeStateAbsorbingMatrix = Matrix.fromBlocks threeStateQ threeStateR 0 1 :=
  rfl

/-- `(threeStateQ, threeStateR)` is a valid absorbing block pair. -/
theorem isAbsorbingBlock_threeState : IsAbsorbingBlock threeStateQ threeStateR := by
  refine ⟨(isStochasticMatrix_fromBlocks_iff threeStateQ threeStateR).mpr ⟨?_, ?_, ?_⟩,
    fun _ ↦ ⟨1, ?_⟩⟩
  · intro _ _
    norm_num
  · intro _ j
    fin_cases j <;> norm_num
  · intro _
    norm_num [Fin.sum_univ_two]
  · norm_num

/-- `threeStateAbsorbingMatrix` is a finite absorbing Markov chain. -/
theorem isAbsorbingChain_threeStateAbsorbingMatrix :
    IsAbsorbingChain threeStateAbsorbingMatrix :=
  isAbsorbingBlock_threeState.isAbsorbingChain

/-- `threeStateAbsorbingMatrix` is NOT unichain (it has two distinct closed absorbing classes
`{Sum.inr 0}` and `{Sum.inr 1}`), separating absorbing chains from unichains. -/
theorem not_isUnichain_threeStateAbsorbingMatrix : ¬ threeStateAbsorbingMatrix.IsUnichain := by
  intro hU
  obtain ⟨y, hy⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos hU.isStochasticMatrix).mp hU
  have h0_eq : y = Sum.inr 0 := by
    obtain ⟨n, hn⟩ := hy (Sum.inr 0)
    have habs : IsAbsorbingState threeStateAbsorbingMatrix (Sum.inr 0) := by
      simp [threeStateAbsorbingMatrix_def, isAbsorbingState_iff]
    rw [habs.pow_apply hU.isStochasticMatrix n y] at hn
    by_contra hne
    simp [hne] at hn
  have h1_eq : y = Sum.inr 1 := by
    obtain ⟨n, hn⟩ := hy (Sum.inr 1)
    have habs : IsAbsorbingState threeStateAbsorbingMatrix (Sum.inr 1) := by
      simp [threeStateAbsorbingMatrix_def, isAbsorbingState_iff]
    rw [habs.pow_apply hU.isStochasticMatrix n y] at hn
    by_contra hne
    simp [hne] at hn
  exact absurd (h0_eq.symm.trans h1_eq) (by decide)

/-- The fundamental matrix of `threeStateQ` equals `[[4 / 3]]`. -/
theorem absorbingFundamental_threeStateQ :
    absorbingFundamental threeStateQ = Matrix.of fun _ _ : Fin 1 ↦ (4 / 3 : ℝ) := by
  rw [absorbingFundamental_def]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]
  norm_num

/-- Exact absorption probabilities of `threeStateAbsorbingMatrix` from the transient state into the
two absorbing states: `1 / 3` and `2 / 3`. -/
theorem absorptionProb_threeState :
    (absorbingFundamental threeStateQ * threeStateR) 0 0 = 1 / 3 ∧
      (absorbingFundamental threeStateQ * threeStateR) 0 1 = 2 / 3 := by
  rw [absorbingFundamental_threeStateQ]
  refine ⟨?_, ?_⟩ <;> (rw [Matrix.mul_apply]; norm_num)

/-- Expected time to absorption from the transient state of `threeStateAbsorbingMatrix` is
`4 / 3`. -/
theorem expectedAbsorptionTime_threeState :
    (absorbingFundamental threeStateQ *ᵥ 1) 0 = 4 / 3 := by
  rw [absorbingFundamental_threeStateQ, Matrix.mulVec, dotProduct]
  norm_num

/-- Singletons in a disjoint union `α ⊕ β` are measurable when singletons in `α` and `β` are
measurable. -/
scoped instance instMeasurableSingletonClassSum {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    MeasurableSingletonClass (α ⊕ β) where
  measurableSet_singleton x := by
    rcases x with a | b
    · rw [← Set.image_singleton]
      exact (measurableSet_singleton a).inl_image
    · rw [← Set.image_singleton]
      exact (measurableSet_singleton b).inr_image

/-- Pathwise absorption probabilities (`1 / 3`, `2 / 3`) and expected hitting time (`4 / 3`) for
the 3-state absorbing chain kernel on `Fin 1 ⊕ Fin 2`. -/
theorem markovChainLaw_threeState :
    let κ := Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic isAbsorbingBlock_threeState.isStochasticMatrix)
    markovChainLaw (Measure.dirac (Sum.inl 0)) κ
        {ω : ℕ → Fin 1 ⊕ Fin 2 | Function.hittingAfter ω {Sum.inr 0} 0 ≠ ⊤} =
      ENNReal.ofReal (1 / 3) ∧
    markovChainLaw (Measure.dirac (Sum.inl 0)) κ
        {ω : ℕ → Fin 1 ⊕ Fin 2 | Function.hittingAfter ω {Sum.inr 1} 0 ≠ ⊤} =
      ENNReal.ofReal (2 / 3) ∧
    κ.meanSetHittingTime
        {y | PaperLib.ProbabilityTheory.Kernel.IsAbsorbingState κ y} (Sum.inl 0) =
      ENNReal.ofReal (4 / 3) := by
  dsimp only
  have h0 := isAbsorbingBlock_threeState.markovChainLaw_hittingAfter_inr_eq 0 0
  have h1 := isAbsorbingBlock_threeState.markovChainLaw_hittingAfter_inr_eq 0 1
  have hm := isAbsorbingBlock_threeState.meanSetHittingTime_inl_eq 0
  have hp := absorptionProb_threeState
  have ht := expectedAbsorptionTime_threeState
  rw [absorbingFundamental_def] at hp ht
  refine ⟨h0.trans (congrArg ENNReal.ofReal hp.1), h1.trans (congrArg ENNReal.ofReal hp.2),
    hm.trans (congrArg ENNReal.ofReal ht)⟩

/-- **Sharpness counterexample (`Fin 2` swap matrix).** `ProbabilityTheory.swapMatrixFinTwo` is
unichain yet fails `PaperLib.Matrix.IsAbsorbingChain` (and its Markov kernel fails
`PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain`), because neither state is absorbing. -/
theorem not_isAbsorbingChain_swapMatrixFinTwo :
    ¬ IsAbsorbingChain swapMatrixFinTwo ∧
      ¬ PaperLib.ProbabilityTheory.Kernel.IsAbsorbingChain
        (Matrix.rowStochastic.toKernel
          (IsStochasticMatrix.toRowStochastic
            isStochasticMatrix_swapMatrixFinTwo)) := by
  have hnot_mat : ¬ IsAbsorbingChain swapMatrixFinTwo := by
    rintro ⟨_, hreach⟩
    obtain ⟨y, hy_abs, _⟩ := hreach 0
    fin_cases y <;> norm_num [isAbsorbingState_iff, swapMatrixFinTwo_apply] at hy_abs
  exact ⟨hnot_mat, fun hker ↦
    hnot_mat ((isAbsorbingChain_iff_toKernel isStochasticMatrix_swapMatrixFinTwo).mpr hker)⟩

/-- `swapMatrixFinTwo` with empty absorbing block fails `IsAbsorbingBlock`. -/
theorem not_isAbsorbingBlock_swapMatrixFinTwo :
    ¬ IsAbsorbingBlock swapMatrixFinTwo (0 : Matrix (Fin 2) Empty ℝ) := by
  intro hQR
  obtain ⟨t, ht⟩ := hQR.2 (0 : Fin 2)
  have hsum := (isStochasticMatrix_pow isStochasticMatrix_swapMatrixFinTwo t).row_sum 0
  linarith

/-- For the `Fin 2` swap matrix, `1 - swapMatrixFinTwo` is NOT invertible (`¬ IsUnit`). -/
theorem not_isUnit_one_sub_swapMatrixFinTwo :
    ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - swapMatrixFinTwo) := by
  intro hunit
  have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - swapMatrixFinTwo) *ᵥ (1 : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swapMatrixFinTwo_apply]
  have h1 : (1 : Fin 2 → ℝ) = 0 := by
    have hdet : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - swapMatrixFinTwo).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hmul_inv := congrArg (((1 : Matrix (Fin 2) (Fin 2) ℝ) - swapMatrixFinTwo)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul_inv
    exact hmul_inv
  exact one_ne_zero (congrFun h1 0)

/-- **Transient-diagonal sharpness witness.** On `Fin 1 ⊕ Fin 1`, `fromBlocks 1 0 0 1` is an
absorbing chain (`1`), yet `(1, 0)` fails `IsAbsorbingBlock` because the `T`-block diagonal is
`1`. -/
theorem isAbsorbingChain_one_fin_one_not_isAbsorbingBlock :
    IsAbsorbingChain (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1) ∧
      ¬ IsAbsorbingBlock (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨?_, fun hQR ↦ hQR.diag_ne_one 0 rfl⟩
  rw [Matrix.fromBlocks_one]
  exact isAbsorbingChain_one (Fin 1 ⊕ Fin 1)

end Witnesses

end PaperLib.Matrix
