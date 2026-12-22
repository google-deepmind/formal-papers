module

public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Kernel.Invariance

/-!
# Countable Time-Reversed Kernels and Backward Trajectory Duality

This module develops atomic time reversal of transition kernels on countable measurable spaces with
measurable singletons, together with adjoint flux duality, stationarity preservation, involution,
and finite-horizon backward trajectory duality for homogeneous discrete-time Markov chains.

Given a kernel `κ : Kernel S S` and a measure `π : Measure S` on a countable space `S` with
measurable singletons, `Kernel.timeReversed κ π` (`κ^{*,π}`) normalizes the backward flux measure
with counting density `y ↦ π {y} * κ y {x}` by `(π {x})⁻¹` whenever `0 < π {x} < ∞`, and falls back
to the point mass `Measure.dirac x` when `π {x} = 0` or `π {x} = ∞`. When `π` is `σ`-finite and
`κ`-invariant, `κ.timeReversed π` is a Markov kernel satisfying the flux-duality equation
`π {x} * (κ.timeReversed π) x {y} = π {y} * κ y {x}`, preserving `π`-invariance when `κ` is a Markov
kernel, and satisfying the involution law `((κ.timeReversed π).timeReversed π) x = κ x` on
`{x | 0 < π {x}}`. Pushing forward finite-horizon prefix marginals of `markovChainLaw π κ` along
word reversal `Kernel.revPrefix N` yields the prefix marginals of
`markovChainLaw π (κ.timeReversed π)`, characterizing reversibility both on finite prefixes and on
full path laws.

## Main declarations

* `Kernel.timeReversed`, `Kernel.timeReversed_of_pos_of_lt_top`,
  `Kernel.timeReversed_apply_singleton`: countable time-reversed kernel and evaluation formulas.
* `Kernel.Invariant.mul_timeReversed_apply_singleton`,
  `Kernel.Invariant.isMarkovKernel_timeReversed`, `Kernel.Invariant.timeReversed`,
  `Kernel.Invariant.timeReversed_timeReversed_apply_of_pos`,
  `Kernel.Invariant.timeReversed_timeReversed_eq`,
  `Kernel.Invariant.isReversible_iff_timeReversed_eq_on_pos`,
  `Kernel.Invariant.isReversible_iff_timeReversed_eq`: flux duality, Markov property, stationarity
  preservation, involution, and fixed-point characterization of reversibility.
* `Kernel.revPrefix`, `Kernel.Invariant.markovChainLaw_map_prefix_apply_singleton_eq_timeReversed`,
  `Kernel.Invariant.markovChainLaw_map_prefix_map_revPrefix_eq`,
  `Kernel.tfae_isReversible_revPrefix`,
  `Kernel.Invariant.isReversible_iff_markovChainLaw_timeReversed_eq`: finite-horizon trajectory
  reversal and path-law equivalences for reversibility.
* `TauCeti.Probability.timeReversed_id_uniformOn_fin_two`,
  `TauCeti.Probability.cycleKernel_three_timeReversed_uniformOn_apply`,
  `TauCeti.Probability.cycleKernel_three_timeReversed_uniformOn_ne`: concrete `Fin 2` and `Fin 3`
  fixed-point and non-reversible backward-shift witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Fin.NatCast

namespace ProbabilityTheory.Kernel

/-! ### Countable time-reversed transition kernel -/

section TimeReversed

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- The **time-reversed transition kernel** `κ^{*,π}` of a kernel `κ` with respect to a measure `π`
on a countable measurable space `S` with measurable singletons: for `x : S`, if
`0 < π {x} ∧ π {x} < ∞` it normalizes the backward flux measure with density
`y ↦ π {y} * κ y {x}` against counting measure by `(π {x})⁻¹`, and otherwise falls back to the
point mass `Measure.dirac x`. -/
noncomputable def timeReversed (κ : Kernel S S) (π : Measure S) : Kernel S S :=
  ofFunOfCountable fun x ↦
    if 0 < π {x} ∧ π {x} < ∞ then
      (π {x})⁻¹ • Measure.count.withDensity (fun y ↦ π {y} * κ y {x})
    else
      Measure.dirac x

/-- Definitional unfolding of `ProbabilityTheory.Kernel.timeReversed`. -/
theorem timeReversed_def (κ : Kernel S S) (π : Measure S) :
    κ.timeReversed π = ofFunOfCountable fun x ↦
      if 0 < π {x} ∧ π {x} < ∞ then
        (π {x})⁻¹ • Measure.count.withDensity (fun y ↦ π {y} * κ y {x})
      else
        Measure.dirac x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.timeReversed` at a state `x`. -/
theorem timeReversed_apply (κ : Kernel S S) (π : Measure S) (x : S) :
    κ.timeReversed π x =
      if 0 < π {x} ∧ π {x} < ∞ then
        (π {x})⁻¹ • Measure.count.withDensity (fun y ↦ π {y} * κ y {x})
      else
        Measure.dirac x := rfl

/-- When `0 < π {x} < ∞`, evaluating `κ.timeReversed π x` on any set `A` gives `(π {x})⁻¹` times
the indicator sum of backward fluxes `π {y} * κ y {x}` over `S`. -/
theorem timeReversed_of_pos_of_lt_top_indicator (κ : Kernel S S) (π : Measure S) {x : S}
    (hpos : 0 < π {x}) (hlt : π {x} < ∞) (A : Set S) :
    κ.timeReversed π x A =
      (π {x})⁻¹ * ∑' y : S, A.indicator (fun y ↦ π {y} * κ y {x}) y := by
  rw [timeReversed_apply, ite_eq_left ⟨hpos, hlt⟩, smul_apply, smul_eq_mul,
    withDensity_apply _ A.to_countable.measurableSet,
    ← lintegral_indicator A.to_countable.measurableSet, lintegral_count]

/-- **Setwise formula for the countable time-reversed kernel.** When `0 < π {x} < ∞`,
`κ.timeReversed π x A = (π {x})⁻¹ * ∑' y : A, π {y} * κ y {x}` for every `A : Set S`. -/
theorem timeReversed_of_pos_of_lt_top (κ : Kernel S S) (π : Measure S) {x : S}
    (hpos : 0 < π {x}) (hlt : π {x} < ∞) (A : Set S) :
    κ.timeReversed π x A = (π {x})⁻¹ * ∑' y : A, π {(y : S)} * κ (y : S) {x} := by
  rw [timeReversed_of_pos_of_lt_top_indicator κ π hpos hlt A,
    ← tsum_subtype A (fun y ↦ π {y} * κ y {x})]

/-- When `0 < π {x} < ∞`, the singleton mass `κ.timeReversed π x {y}` equals
`(π {x})⁻¹ * (π {y} * κ y {x})`. -/
theorem timeReversed_apply_singleton_of_pos_of_lt_top (κ : Kernel S S) (π : Measure S) {x : S}
    (hpos : 0 < π {x}) (hlt : π {x} < ∞) (y : S) :
    κ.timeReversed π x {y} = (π {x})⁻¹ * (π {y} * κ y {x}) := by
  rw [timeReversed_of_pos_of_lt_top_indicator κ π hpos hlt {y}, tsum_eq_single y]
  · simp
  · intro z hz
    simp [hz]

/-- At a state `x` with `π {x} = 0`, `κ.timeReversed π x` falls back to `Measure.dirac x`. -/
theorem timeReversed_of_apply_singleton_eq_zero (κ : Kernel S S) (π : Measure S) {x : S}
    (hzero : π {x} = 0) :
    κ.timeReversed π x = Measure.dirac x := by
  rw [timeReversed_apply, ite_eq_right (by simp [hzero])]

/-- At a state `x` with `π {x} = ∞`, `κ.timeReversed π x` falls back to `Measure.dirac x`. -/
theorem timeReversed_of_apply_singleton_eq_top (κ : Kernel S S) (π : Measure S) {x : S}
    (htop : π {x} = ∞) :
    κ.timeReversed π x = Measure.dirac x := by
  rw [timeReversed_apply, ite_eq_right (by simp [htop])]

/-- Singleton transition probability of `ProbabilityTheory.Kernel.timeReversed`. -/
@[simp, grind =]
theorem timeReversed_apply_singleton (κ : Kernel S S) (π : Measure S) (x y : S) :
    κ.timeReversed π x {y} =
      if 0 < π {x} ∧ π {x} < ∞ then (π {x})⁻¹ * (π {y} * κ y {x})
      else ({x} : Set S).indicator 1 y := by
  split_ifs with h
  · exact timeReversed_apply_singleton_of_pos_of_lt_top κ π h.1 h.2 y
  · rw [timeReversed_apply, ite_eq_right h, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [Set.indicator_of_notMem (by simpa [eq_comm] using hxy),
        Set.indicator_of_notMem (by simpa [eq_comm] using hxy)]

/-! ### Adjoint flux duality, stationarity preservation, and involution -/

/-- **Flux-duality equation.** For any kernel `κ` and any `σ`-finite `κ`-invariant measure `π` on a
countable space with measurable singletons,
`π {x} * (κ.timeReversed π) x {y} = π {y} * κ y {x}` holds for all `x, y : S`. -/
theorem Invariant.mul_timeReversed_apply_singleton {κ : Kernel S S} {π : Measure S}
    [SigmaFinite π] (hπ : κ.Invariant π) (x y : S) :
    π {x} * (κ.timeReversed π) x {y} = π {y} * κ y {x} := by
  have hlt : π {x} < ∞ := measure_singleton_lt_top
  rcases eq_zero_or_pos (π {x}) with hx0 | hpos
  · rw [hx0, zero_mul]
    have hsum : ∑' z : S, π {z} * κ z {x} = 0 := by
      rw [invariant_iff_singleton.mp hπ x, hx0]
    exact (tsum_eq_zero_iff.mp hsum y).symm
  · rw [timeReversed_apply_singleton_of_pos_of_lt_top κ π hpos hlt y, ← mul_assoc,
      ENNReal.mul_inv_cancel hpos.ne' hlt.ne, one_mul]

/-- **Markov property of the time-reversed kernel.** For any kernel `κ` and any `σ`-finite
`κ`-invariant measure `π`, `κ.timeReversed π` is a Markov kernel. -/
theorem Invariant.isMarkovKernel_timeReversed {κ : Kernel S S}
    {π : Measure S} [SigmaFinite π] (hπ : κ.Invariant π) :
    IsMarkovKernel (κ.timeReversed π) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hlt : π {x} < ∞ := measure_singleton_lt_top
  rcases eq_zero_or_pos (π {x}) with hx0 | hpos
  · rw [timeReversed_of_apply_singleton_eq_zero κ π hx0]
    exact measure_univ
  · rw [timeReversed_of_pos_of_lt_top_indicator κ π hpos hlt Set.univ]
    simp_rw [Set.indicator_univ]
    rw [invariant_iff_singleton.mp hπ x]
    exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne

/-- **Stationarity preservation under time reversal.** If `κ` is a Markov kernel and `π` is a
`σ`-finite `κ`-invariant measure, then `π` is also invariant under `κ.timeReversed π`. -/
theorem Invariant.timeReversed {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [SigmaFinite π] (hπ : κ.Invariant π) :
    (κ.timeReversed π).Invariant π := by
  rw [invariant_iff_singleton]
  intro y
  simp_rw [hπ.mul_timeReversed_apply_singleton, ENNReal.tsum_mul_left]
  have hsum : ∑' x : S, κ y {x} = 1 := by
    have hu := Measure.tsum_indicator_apply_singleton (κ y) Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, measure_univ] at hu
    exact hu
  rw [hsum, mul_one]

/-- **Pointwise time-reversal involution.** For any kernel `κ`, `σ`-finite `κ`-invariant measure
`π`, and state `x` with `0 < π {x}`, `((κ.timeReversed π).timeReversed π) x = κ x`. -/
theorem Invariant.timeReversed_timeReversed_apply_of_pos {κ : Kernel S S} {π : Measure S}
    [SigmaFinite π] (hπ : κ.Invariant π) {x : S} (hx : 0 < π {x}) :
    ((κ.timeReversed π).timeReversed π) x = κ x := by
  have hlt : π {x} < ∞ := measure_singleton_lt_top
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [timeReversed_apply_singleton_of_pos_of_lt_top _ π hx hlt y,
    hπ.mul_timeReversed_apply_singleton y x, ← mul_assoc,
    ENNReal.inv_mul_cancel hx.ne' hlt.ne, one_mul]

/-- **Global time-reversal involution.** When `π` is `σ`-finite, `κ`-invariant, and strictly
positive on all singletons, `(κ.timeReversed π).timeReversed π = κ`. -/
theorem Invariant.timeReversed_timeReversed_eq {κ : Kernel S S} {π : Measure S}
    [SigmaFinite π] (hπ : κ.Invariant π) (hpos : ∀ x : S, 0 < π {x}) :
    (κ.timeReversed π).timeReversed π = κ :=
  Kernel.ext fun x ↦ hπ.timeReversed_timeReversed_apply_of_pos (hpos x)

/-- **Fixed-point characterization of reversibility on positive-mass states.** For a `σ`-finite
`κ`-invariant measure `π`, `κ` is reversible with respect to `π` if and only if
`(κ.timeReversed π) x = κ x` at every state `x` with `0 < π {x}`. -/
theorem Invariant.isReversible_iff_timeReversed_eq_on_pos {κ : Kernel S S} {π : Measure S}
    [SigmaFinite π] (hπ : κ.Invariant π) :
    κ.IsReversible π ↔ ∀ x : S, 0 < π {x} → (κ.timeReversed π) x = κ x := by
  rw [isReversible_iff_singleton]
  refine ⟨fun hrev x hx ↦ Measure.ext_of_singleton fun y ↦ ?_, fun heq x y ↦ ?_⟩
  · have hlt : π {x} < ∞ := measure_singleton_lt_top
    rw [timeReversed_apply_singleton_of_pos_of_lt_top κ π hx hlt y, ← hrev x y,
      ← mul_assoc, ENNReal.inv_mul_cancel hx.ne' hlt.ne, one_mul]
  · rcases eq_zero_or_pos (π {x}) with hx0 | hx
    · rw [← hπ.mul_timeReversed_apply_singleton x y, hx0, zero_mul, zero_mul]
    · rw [← hπ.mul_timeReversed_apply_singleton x y, heq x hx]

/-- **Global fixed-point characterization of reversibility.** When `π` is `σ`-finite, `κ`-invariant,
and charges all singletons positively, `κ.IsReversible π ↔ κ.timeReversed π = κ`. -/
theorem Invariant.isReversible_iff_timeReversed_eq {κ : Kernel S S} {π : Measure S}
    [SigmaFinite π] (hπ : κ.Invariant π) (hpos : ∀ x : S, 0 < π {x}) :
    κ.IsReversible π ↔ κ.timeReversed π = κ := by
  rw [hπ.isReversible_iff_timeReversed_eq_on_pos]
  exact ⟨fun h ↦ Kernel.ext fun x ↦ h x (hpos x), fun h x _ ↦ by rw [h]⟩

end TimeReversed

/-! ### Finite-horizon trajectory reversal -/

section RevPrefix

/-- **Finite-horizon word reversal** `rev_N`: reverses an `(N + 1)`-tuple `(w 0, ..., w N)` to
`(w N, ..., w 0)` via `Fin.rev`. -/
def revPrefix {S : Type*} (N : ℕ) (w : Fin (N + 1) → S) : Fin (N + 1) → S :=
  fun i ↦ w i.rev

/-- Definitional unfolding of `ProbabilityTheory.Kernel.revPrefix`. -/
theorem revPrefix_def {S : Type*} (N : ℕ) (w : Fin (N + 1) → S) :
    revPrefix N w = fun i ↦ w i.rev := rfl

/-- Coordinate evaluation of `ProbabilityTheory.Kernel.revPrefix`. -/
@[simp, grind =]
theorem revPrefix_apply {S : Type*} (N : ℕ) (w : Fin (N + 1) → S) (i : Fin (N + 1)) :
    revPrefix N w i = w i.rev := rfl

/-- Reversing a finite prefix twice recovers the original prefix. -/
@[simp]
theorem revPrefix_revPrefix {S : Type*} (N : ℕ) (w : Fin (N + 1) → S) :
    revPrefix N (revPrefix N w) = w := by
  ext i
  simp

/-- `revPrefix N` is measurable on product spaces. -/
theorem measurable_revPrefix {S : Type*} [MeasurableSpace S] (N : ℕ) :
    Measurable (revPrefix N : (Fin (N + 1) → S) → (Fin (N + 1) → S)) := by
  have : (revPrefix N : (Fin (N + 1) → S) → (Fin (N + 1) → S)) = fun w i ↦ w i.rev :=
    funext (revPrefix_def N)
  rw [this]
  fun_prop

end RevPrefix

section PathTimeReversal

variable {S : Type*} [MeasurableSpace S]

private lemma prod_prefix_flux_duality {κ η : Kernel S S} {π : Measure S}
    (hflux : ∀ x y : S, π {x} * η x {y} = π {y} * κ y {x}) :
    ∀ (N : ℕ) (w : Fin (N + 1) → S),
      π {w 0} * ∏ i : Fin N, κ (w i.castSucc) {w i.succ} =
        π {w (Fin.last N)} *
          ∏ i : Fin N, η (revPrefix N w i.castSucc) {revPrefix N w i.succ}
  | 0, w => by simp [Fin.last_zero]
  | N + 1, w => by
    have hw0 : Fin.init w 0 = w 0 := rfl
    have hw_prod : (∏ i : Fin N, κ (w i.castSucc.castSucc) {w i.castSucc.succ}) =
        ∏ i : Fin N, κ (Fin.init w i.castSucc) {Fin.init w i.succ} := rfl
    have hlast_init : Fin.init w (Fin.last N) = w (Fin.last N).castSucc := rfl
    have hsucc_last : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
    rw [Fin.prod_univ_castSucc, ← mul_assoc, hw_prod, ← hw0,
      prod_prefix_flux_duality hflux N (Fin.init w), hlast_init, hsucc_last, mul_right_comm,
      ← hflux (w (Fin.last (N + 1))) (w (Fin.last N).castSucc), mul_assoc]
    congr 1
    rw [Fin.prod_univ_succ (f := fun i : Fin (N + 1) ↦
      η (revPrefix (N + 1) w i.castSucc) {revPrefix (N + 1) w i.succ})]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
    · simp only [revPrefix_apply, Fin.castSucc_zero, Fin.rev_zero]
      have hs0 : (0 : Fin (N + 1)).succ.rev = (Fin.last N).castSucc := by
        ext; simp [Fin.rev]
      rw [hs0]
    · simp only [revPrefix_apply, Fin.init]
      have hc : i.succ.castSucc.rev = i.castSucc.rev.castSucc := by ext; simp [Fin.rev]
      have hs : i.succ.succ.rev = i.succ.rev.castSucc := by ext; simp [Fin.rev]
      rw [hc, hs]

private lemma markovChainLaw_map_pair_apply_singleton [MeasurableSingletonClass S]
    (π : Measure S) (κ : Kernel S S) [IsMarkovKernel κ] (x y : S) :
    ((markovChainLaw π κ).map fun ω ↦ (ω 0, ω 1)) {(x, y)} = π {x} * κ x {y} := by
  let w : Fin 2 → S := ![x, y]
  have hmap : (fun ω : ℕ → S ↦ (ω 0, ω 1)) =
      (fun u : Fin 2 → S ↦ (u 0, u 1)) ∘ (fun ω (i : Fin 2) ↦ ω i.val) := rfl
  rw [hmap, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_singleton (x, y))]
  have hpre : (fun u : Fin 2 → S ↦ (u 0, u 1)) ⁻¹' {(x, y)} = {w} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff,
      Fin.forall_fin_two]
    simp [w]
  rw [hpre, markovChainLaw_map_prefix_apply_singleton]
  simp [w]

variable [Countable S] [MeasurableSingletonClass S]

/-- **Singleton cylinder backward path duality.** Under a `σ`-finite `κ`-invariant initial measure
`π`, the probability of observing `(w 0, ..., w N)` under `markovChainLaw π κ` equals the
probability of observing `(w N, ..., w 0)` under `markovChainLaw π (κ.timeReversed π)`. -/
theorem Invariant.markovChainLaw_map_prefix_apply_singleton_eq_timeReversed {κ : Kernel S S}
    [IsMarkovKernel κ] {π : Measure S} [SigmaFinite π] (hπ : κ.Invariant π) (N : ℕ)
    (w : Fin (N + 1) → S) :
    ((markovChainLaw π κ).map fun ω (i : Fin (N + 1)) ↦ ω i.val) {w} =
      ((@markovChainLaw S _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed).map
        fun ω (i : Fin (N + 1)) ↦ ω i.val) {revPrefix N w} := by
  have := hπ.isMarkovKernel_timeReversed
  rw [markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton]
  simpa [revPrefix_apply, Fin.rev_zero] using
    prod_prefix_flux_duality hπ.mul_timeReversed_apply_singleton N w

/-- **Finite-horizon path-law reversal.** Pushing forward the `(N + 1)`-step prefix law of
`markovChainLaw π κ` along `revPrefix N` yields the `(N + 1)`-step prefix law of
`markovChainLaw π (κ.timeReversed π)`. -/
theorem Invariant.markovChainLaw_map_prefix_map_revPrefix_eq {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [SigmaFinite π] (hπ : κ.Invariant π) (N : ℕ) :
    ((markovChainLaw π κ).map fun ω (i : Fin (N + 1)) ↦ ω i.val).map (revPrefix N) =
      (@markovChainLaw S _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed).map
        fun ω (i : Fin (N + 1)) ↦ ω i.val := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply (measurable_revPrefix N) (measurableSet_singleton w)]
  have hpre : revPrefix N ⁻¹' ({w} : Set (Fin (N + 1) → S)) = {revPrefix N w} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, revPrefix_revPrefix], fun h ↦ by rw [h, revPrefix_revPrefix]⟩
  rw [hpre, hπ.markovChainLaw_map_prefix_apply_singleton_eq_timeReversed N (revPrefix N w),
    revPrefix_revPrefix]

/-- **Path-reversal characterizations of reversibility** (for an arbitrary measure `π` on a
countable measurable space with measurable singletons, requiring neither finiteness nor prior
invariance of `π`): equivalence between detailed balance `κ.IsReversible π`, reversal symmetry of
all `(N + 1)`-step prefix laws, reversal symmetry at horizon `N = 1`, and symmetry of the one-step
joint law `(ω 0, ω 1)`. -/
theorem tfae_isReversible_revPrefix (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) :
    [ κ.IsReversible π,
      ∀ N : ℕ, ((markovChainLaw π κ).map fun ω (i : Fin (N + 1)) ↦ ω i.val).map (revPrefix N) =
        (markovChainLaw π κ).map fun ω (i : Fin (N + 1)) ↦ ω i.val,
      ((markovChainLaw π κ).map fun ω (i : Fin 2) ↦ ω i.val).map (revPrefix 1) =
        (markovChainLaw π κ).map fun ω (i : Fin 2) ↦ ω i.val,
      (markovChainLaw π κ).map (fun ω ↦ (ω 1, ω 0)) =
        (markovChainLaw π κ).map (fun ω ↦ (ω 0, ω 1)) ].TFAE := by
  tfae_have 1 → 2 := fun hrev N ↦ by
    refine Measure.ext_of_singleton fun w ↦ ?_
    rw [Measure.map_apply (measurable_revPrefix N) (measurableSet_singleton w)]
    have hpre : revPrefix N ⁻¹' ({w} : Set (Fin (N + 1) → S)) = {revPrefix N w} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, revPrefix_revPrefix], fun h ↦ by rw [h, revPrefix_revPrefix]⟩
    rw [hpre, markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton]
    have key := prod_prefix_flux_duality (isReversible_iff_singleton.mp hrev) N (revPrefix N w)
    simpa [revPrefix_revPrefix] using key
  tfae_have 2 → 3 := fun h ↦ h 1
  tfae_have 3 → 4 := fun h ↦ by
    have hcomp1 : (fun ω : ℕ → S ↦ (ω 1, ω 0)) =
        (fun u : Fin 2 → S ↦ (u 0, u 1)) ∘ revPrefix 1 ∘ (fun ω (i : Fin 2) ↦ ω i.val) := rfl
    have hcomp2 : (fun ω : ℕ → S ↦ (ω 0, ω 1)) =
        (fun u : Fin 2 → S ↦ (u 0, u 1)) ∘ (fun ω (i : Fin 2) ↦ ω i.val) := rfl
    rw [hcomp1, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), h,
      Measure.map_map (by fun_prop) (by fun_prop), ← hcomp2]
  tfae_have 4 → 1 := fun h ↦ by
    rw [isReversible_iff_singleton]
    intro x y
    have heval := congrArg (fun μ : Measure (S × S) ↦ μ {(y, x)}) h
    have hswap : (fun ω : ℕ → S ↦ (ω 1, ω 0)) = Prod.swap ∘ (fun ω : ℕ → S ↦ (ω 0, ω 1)) := rfl
    rw [hswap, ← Measure.map_map measurable_swap (by fun_prop),
      Measure.map_apply measurable_swap (measurableSet_singleton (y, x))] at heval
    have hpre : Prod.swap ⁻¹' ({(y, x)} : Set (S × S)) = {(x, y)} := by
      ext p; simp [Prod.ext_iff, and_comm]
    rw [hpre, markovChainLaw_map_pair_apply_singleton,
      markovChainLaw_map_pair_apply_singleton] at heval
    exact heval
  tfae_finish

/-- For a finite `κ`-invariant measure `π`, `κ` is reversible with respect to `π` if and only if
the full path law `markovChainLaw π (κ.timeReversed π)` coincides with `markovChainLaw π κ`. -/
theorem Invariant.isReversible_iff_markovChainLaw_timeReversed_eq {κ : Kernel S S}
    [IsMarkovKernel κ] {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    κ.IsReversible π ↔
      @markovChainLaw S _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed =
        markovChainLaw π κ := by
  have := hπ.isMarkovKernel_timeReversed
  have h12 : κ.IsReversible π ↔
      ∀ N : ℕ, ((markovChainLaw π κ).map fun ω (i : Fin (N + 1)) ↦ ω i.val).map (revPrefix N) =
        (markovChainLaw π κ).map fun ω (i : Fin (N + 1)) ↦ ω i.val :=
    (tfae_isReversible_revPrefix κ π).out 1 2
  refine ⟨fun hrev ↦ ?_, fun heq ↦ h12.mpr fun N ↦ ?_⟩
  · refine (measure_eq_of_prefixProj_map_eq (μ := markovChainLaw π κ) fun n ↦ ?_).symm
    have hc : prefixProj S n =
        (fun (w : Fin (n + 1) → S) (i : Fin n) ↦ w i.castSucc) ∘
          (fun ω (i : Fin (n + 1)) ↦ ω i.val) := by funext ω i; rfl
    rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← hπ.markovChainLaw_map_prefix_map_revPrefix_eq n, h12.mp hrev n]
  · rw [hπ.markovChainLaw_map_prefix_map_revPrefix_eq N, heq]

end PathTimeReversal
end ProbabilityTheory.Kernel

/-! ### Concrete non-vacuity and separation witnesses for time reversal -/

namespace TauCeti.Probability

open ProbabilityTheory.Kernel

/-- **Reversible fixed-point witness on `Fin 2`.** The identity Markov kernel on `Fin 2` is fixed by
time reversal with respect to `uniformOn Set.univ`. -/
theorem timeReversed_id_uniformOn_fin_two :
    Nontrivial (Fin 2) ∧
      (Kernel.id : Kernel (Fin 2) (Fin 2)).timeReversed
        (uniformOn (Set.univ : Set (Fin 2))) = Kernel.id := by
  have hrev : (Kernel.id : Kernel (Fin 2) (Fin 2)).IsReversible
      (uniformOn (Set.univ : Set (Fin 2))) := by
    rw [Kernel.isReversible_iff_singleton]
    intro x y
    rw [Kernel.id_apply, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y),
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    fin_cases x <;> fin_cases y <;> simp [Set.indicator]
  refine ⟨inferInstance, (hrev.invariant.isReversible_iff_timeReversed_eq fun x ↦ ?_).mp hrev⟩
  rw [uniformOn_univ]
  simp

/-- On `Fin 3`, reversing the forward unit-shift cycle `cycleKernel 3` with respect to
`uniformOn Set.univ` yields the backward unit-shift point mass `Measure.dirac (x - 1)`. -/
theorem cycleKernel_three_timeReversed_uniformOn_apply (x : Fin 3) :
    ((cycleKernel 3).timeReversed (uniformOn (Set.univ : Set (Fin 3)))) x =
      Measure.dirac (x - 1) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hpos : 0 < (uniformOn (Set.univ : Set (Fin 3))) {x} := by
    rw [uniformOn_univ]; simp
  have hlt : (uniformOn (Set.univ : Set (Fin 3))) {x} < ∞ := measure_lt_top _ _
  have hunif : (uniformOn (Set.univ : Set (Fin 3))) {y} =
      (uniformOn (Set.univ : Set (Fin 3))) {x} := by
    rw [uniformOn_univ, uniformOn_univ]; simp
  rw [timeReversed_apply_singleton_of_pos_of_lt_top _ _ hpos hlt y, hunif, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos.ne' hlt.ne, one_mul, cycleKernel_apply,
    Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  have heq : (y + 1 = x) ↔ (x - 1 = y) := ⟨fun h ↦ by rw [← h, add_sub_cancel_right],
    fun h ↦ by rw [← h, sub_add_cancel]⟩
  by_cases h : x - 1 = y
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr (heq.mpr h)),
      Set.indicator_of_mem (Set.mem_singleton_iff.mpr h)]
    rfl
  · rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (mt heq.mp h)),
      Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp h)]

/-- **Non-reversible time-reversal witness on `Fin 3`.** Although `uniformOn Set.univ` is invariant
for `cycleKernel 3`, `(cycleKernel 3).timeReversed (uniformOn Set.univ)` steps backward (`0 ↦ 2`)
and hence differs from `cycleKernel 3` (`0 ↦ 1`). -/
theorem cycleKernel_three_timeReversed_uniformOn_ne :
    Nontrivial (Fin 3) ∧
      (cycleKernel 3).Invariant (uniformOn (Set.univ : Set (Fin 3))) ∧
      (cycleKernel 3).timeReversed (uniformOn (Set.univ : Set (Fin 3))) ≠ cycleKernel 3 := by
  refine ⟨inferInstance, cycleKernel_invariant_uniformOn 3, fun h ↦ ?_⟩
  have h02 := congrArg (fun κ : Kernel (Fin 3) (Fin 3) ↦ κ 0 {2}) h
  rw [cycleKernel_three_timeReversed_uniformOn_apply, cycleKernel_apply,
    Measure.dirac_apply' _ (measurableSet_singleton 2),
    Measure.dirac_apply' _ (measurableSet_singleton 2)] at h02
  have hmem : (0 : Fin 3) - 1 ∈ ({(2 : Fin 3)} : Set (Fin 3)) := by decide
  have hnotmem : (0 : Fin 3) + 1 ∉ ({(2 : Fin 3)} : Set (Fin 3)) := by decide
  rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnotmem] at h02
  exact one_ne_zero h02

end TauCeti.Probability
