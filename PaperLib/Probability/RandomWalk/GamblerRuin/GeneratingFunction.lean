module

public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

/-!
# Gambler's Ruin Generating Function

This module develops the exact generating function of the ruin time in the classical two-barrier
gambler's ruin problem (Shiryaev, *Problems in Probability*), both for the canonical
nearest-neighbor Markov kernel `TauCeti.Probability.integerWalk p` on `ℤ` and for arbitrary i.i.d.
`±1`-valued step sequences on a probability space.

First, for any Markov kernel `κ : Kernel S S` and measurable boundary sets `B, C : Set S`, we
define the timed exit-before event
`ProbabilityTheory.hitBeforeAtEvent B C n = {ω | hittingAfter (B ∪ C) 0 ω = n ∧ ω n ∈ B}`,
its probability `ProbabilityTheory.Kernel.hitBeforeAtProb κ B C x n`, and its probability
generating function `ProbabilityTheory.Kernel.hitBeforeGenFun κ B C x s`. We prove the boundary
identities, the one-step Markov shift recursion (`hitBeforeAtProb_succ_eq_integral`), the
discounted harmonic equation (`hitBeforeGenFun_eq_mul_integral`), and the specialization at `s = 1`
recovering `ProbabilityTheory.Kernel.hitBeforeProb` when `Disjoint B C`.

Second, we solve the discrete discounted Dirichlet boundary problem
`g 0 = 1`, `g A = 0`, `g x = p * s * g (x + 1) + (1 - p) * s * g (x - 1)` (`0 < x < A`) via the
characteristic roots `gamblerRuinCharRootPos p s` and `gamblerRuinCharRootNeg p s` of
`p * s * λ^2 - λ + (1 - p) * s = 0`, establishing uniqueness on `{0, …, A}` by a finite maximum
principle whenever `|s| < 1` (`eq_gamblerRuinGenFunFormula_of_recurrence`).

Third, we apply this uniqueness theorem to both:
- `TauCeti.Probability.integerWalk p`: proving
  `TauCeti.Probability.integerWalk_hitBeforeGenFun_eq_formula` for `0 < (p : ℝ) < 1`, `0 < A`,
  `s ≠ 0`, `|s| < 1`, and `x ≤ A`; and
- arbitrary i.i.d. `±1`-step random walks on any probability space: proving
  `ProbabilityTheory.randomWalk_ruin_generating_function`.

Finally, we exhibit concrete witnesses for `A = 3, x = 1, p = 1 / 2` (yielding the exact rational
generating function `2 * s / (4 - s ^ 2)`) and boundary witnesses showing that the characteristic
denominator vanishes at `p = 1 / 2, s = 1`.

## Main declarations

* `ProbabilityTheory.hitBeforeAtEvent`, `ProbabilityTheory.Kernel.hitBeforeAtProb`,
  `ProbabilityTheory.Kernel.hitBeforeGenFun`: timed exit-before event, probability, and generating
  function for general Markov kernels, with `_def`, boundary values, one-step integral recursion
  (`hitBeforeAtProb_succ_eq_integral`, `hitBeforeGenFun_eq_mul_integral`), and
  `hitBeforeGenFun_one_eq_hitBeforeProb`.
* `ProbabilityTheory.gamblerRuinCharRootPos`, `ProbabilityTheory.gamblerRuinCharRootNeg`,
  `ProbabilityTheory.gamblerRuinGenFunFormula`: characteristic roots and closed-form generating
  function formula, with `gamblerRuinCharRootPos_sq`, `gamblerRuinCharRootNeg_sq`,
  `gamblerRuinCharRoot_pow_sub_ne_zero`, and `eq_gamblerRuinGenFunFormula_of_recurrence`.
* `ProbabilityTheory.randomWalk_ruin_generating_function`: Shiryaev's closed-form ruin-time
  generating function for arbitrary i.i.d. `±1`-step random walks.
* `TauCeti.Probability.integerWalk_hitBeforeGenFun_eq_formula`: closed-form ruin-time generating
  function for `TauCeti.Probability.integerWalk p`.
* `TauCeti.Probability.integerWalk_hitBeforeGenFun_three_one_half`,
  `ProbabilityTheory.gamblerRuinCharRoot_pow_sub_eq_zero_at_half_one`: concrete positive and
  boundary witnesses.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Timed exit-before probabilities and generating functions for Markov kernels -/

section KernelHitBeforeGenFun

variable {S : Type*}

/-- The event that a trajectory first enters `B ∪ C` at exact time `n` and lands in `B`. -/
def hitBeforeAtEvent (B C : Set S) (n : ℕ) : Set (ℕ → S) :=
  {ω : ℕ → S | Function.hittingAfter ω (B ∪ C) 0 = (n : WithTop ℕ) ∧ ω n ∈ B}

/-- Definitional unfolding of `ProbabilityTheory.hitBeforeAtEvent`. -/
theorem hitBeforeAtEvent_def (B C : Set S) (n : ℕ) :
    hitBeforeAtEvent B C n =
      {ω : ℕ → S | Function.hittingAfter ω (B ∪ C) 0 = (n : WithTop ℕ) ∧ ω n ∈ B} := by
  rfl

/-- Explicit coordinate characterization of `hitBeforeAtEvent B C n`: the trajectory avoids
`B ∪ C` at all steps `k < n` and lies in `B` at step `n`. -/
theorem mem_hitBeforeAtEvent_iff {B C : Set S} {n : ℕ} {ω : ℕ → S} :
    ω ∈ hitBeforeAtEvent B C n ↔ (∀ k < n, ω k ∉ B ∪ C) ∧ ω n ∈ B := by
  rw [hitBeforeAtEvent_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hhit, hnB⟩
    refine ⟨fun k hk hkBC ↦ ?_, hnB⟩
    have hle : Function.hittingAfter ω (B ∪ C) 0 ≤ (k : WithTop ℕ) :=
      Function.hittingAfter_le_of_mem (Nat.zero_le k) hkBC
    rw [hhit] at hle
    exact not_le_of_gt hk (WithTop.coe_le_coe.mp hle)
  · rintro ⟨havoid, hnB⟩
    refine ⟨le_antisymm (Function.hittingAfter_le_of_mem (Nat.zero_le n) (Or.inl hnB)) ?_, hnB⟩
    by_contra hlt
    push Not at hlt
    cases h : Function.hittingAfter ω (B ∪ C) 0 with
    | top => rw [h] at hlt; exact not_top_lt hlt
    | coe k =>
      rw [h] at hlt
      have hkn : k < n := WithTop.coe_lt_coe.mp hlt
      have hkBC : ω k ∈ B ∪ C := by
        have hmem := Function.hittingAfter_mem_of_ne_top (f := ω)
          (A := B ∪ C) (t₀ := 0) (by simp [h])
        rwa [h] at hmem
      exact havoid k hkn hkBC

/-- At `n = 0`, `hitBeforeAtEvent B C 0` is simply `{ω | ω 0 ∈ B}`. -/
@[simp, grind =]
theorem hitBeforeAtEvent_zero (B C : Set S) :
    hitBeforeAtEvent B C 0 = {ω : ℕ → S | ω 0 ∈ B} := by
  ext ω; simp [mem_hitBeforeAtEvent_iff]

/-- Measurability of `hitBeforeAtEvent B C n` for measurable sets `B` and `C`. -/
theorem measurableSet_hitBeforeAtEvent [MeasurableSpace S] {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet (hitBeforeAtEvent B C n) := by
  have heq : hitBeforeAtEvent B C n =
      (⋂ k : Fin n, (fun ω : ℕ → S ↦ ω k.val) ⁻¹' (B ∪ C)ᶜ) ∩ (fun ω : ℕ → S ↦ ω n) ⁻¹' B := by
    ext ω
    simp only [mem_hitBeforeAtEvent_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff]
    exact and_congr_left' ⟨fun h k ↦ h k.val k.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun k : Fin n ↦
    (measurable_pi_apply (a := k.val)) (hB.union hC).compl).inter ((measurable_pi_apply (a :=
        n)) hB)

/-- For distinct times `m ≠ n`, `hitBeforeAtEvent B C m` and `hitBeforeAtEvent B C n` are disjoint.
-/
theorem pairwiseDisjoint_hitBeforeAtEvent (B C : Set S) :
    Pairwise (Function.onFun Disjoint (hitBeforeAtEvent B C)) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro ω hm hn
  rw [hitBeforeAtEvent_def] at hm hn
  exact hmn (WithTop.coe_inj.mp (hm.1.symm.trans hn.1))

/-- When `B` and `C` are disjoint, `hitBeforeEvent B C` is the countable disjoint union of
`hitBeforeAtEvent B C n` over `n : ℕ`. -/
theorem iUnion_hitBeforeAtEvent_eq_hitBeforeEvent {B C : Set S} (hBC : Disjoint B C) :
    (⋃ n : ℕ, hitBeforeAtEvent B C n) = hitBeforeEvent B C := by
  ext ω
  simp only [Set.mem_iUnion, mem_hitBeforeAtEvent_iff, mem_hitBeforeEvent_iff]
  constructor
  · rintro ⟨n, havoid, hnB⟩
    have hBn : Function.hittingAfter ω B 0 ≤ (n : WithTop ℕ) :=
      Function.hittingAfter_le_of_mem (Nat.zero_le n) hnB
    have hCn : (n : WithTop ℕ) < Function.hittingAfter ω C 0 := by
      by_contra hle
      push Not at hle
      cases h : Function.hittingAfter ω C 0 with
      | top => rw [h] at hle; exact not_le_of_gt (WithTop.coe_lt_top n) hle
      | coe k =>
        rw [h] at hle
        have hkn : k ≤ n := WithTop.coe_le_coe.mp hle
        have hkC : ω k ∈ C := by
          have hmem := Function.hittingAfter_mem_of_ne_top (f := ω)
            (A := C) (t₀ := 0) (by simp [h])
          rwa [h] at hmem
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · exact Set.disjoint_left.mp hBC hnB hkC
        · exact havoid k hlt (Or.inr hkC)
    exact lt_of_le_of_lt hBn hCn
  · intro hlt
    have hne : Function.hittingAfter ω B 0 ≠ ⊤ := ne_top_of_lt hlt
    cases h : Function.hittingAfter ω B 0 with
    | top => exact absurd h hne
    | coe n =>
      refine ⟨n, fun k hkn hkBC ↦ ?_, ?_⟩
      · rcases hkBC with hkB | hkC
        · have hle : Function.hittingAfter ω B 0 ≤ (k : WithTop ℕ) :=
            Function.hittingAfter_le_of_mem (Nat.zero_le k) hkB
          rw [h] at hle
          exact not_le_of_gt hkn (WithTop.coe_le_coe.mp hle)
        · have hle : Function.hittingAfter ω C 0 ≤ (k : WithTop ℕ) :=
            Function.hittingAfter_le_of_mem (Nat.zero_le k) hkC
          rw [h] at hlt
          exact not_lt_of_ge (hle.trans (WithTop.coe_le_coe.mpr hkn.le)) hlt
      · have hmem := Function.hittingAfter_mem_of_ne_top (f := ω)
          (A := B) (t₀ := 0) (by simp [h])
        rwa [h] at hmem

variable [MeasurableSpace S]

/-- Probability that the Markov chain with kernel `κ` started at `x` first hits `B ∪ C` at step `n`
and lands in `B`. -/
noncomputable def Kernel.hitBeforeAtProb (κ : Kernel S S) [IsMarkovKernel κ]
    (B C : Set S) (x : S) (n : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac x) κ).real (hitBeforeAtEvent B C n)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.hitBeforeAtProb`. -/
theorem Kernel.hitBeforeAtProb_def (κ : Kernel S S) [IsMarkovKernel κ]
    (B C : Set S) (x : S) (n : ℕ) :
    κ.hitBeforeAtProb B C x n =
      (markovChainLaw (Measure.dirac x) κ).real (hitBeforeAtEvent B C n) := by rfl

/-- `κ.hitBeforeAtProb B C x n` is nonnegative. -/
theorem Kernel.hitBeforeAtProb_nonneg (κ : Kernel S S) [IsMarkovKernel κ]
    (B C : Set S) (x : S) (n : ℕ) :
    0 ≤ κ.hitBeforeAtProb B C x n :=
  measureReal_nonneg

/-- `κ.hitBeforeAtProb B C x n` is at most `1`. -/
theorem Kernel.hitBeforeAtProb_le_one (κ : Kernel S S) [IsMarkovKernel κ]
    (B C : Set S) (x : S) (n : ℕ) :
    κ.hitBeforeAtProb B C x n ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Measurability of `x ↦ κ.hitBeforeAtProb B C x n`. -/
theorem Kernel.measurable_hitBeforeAtProb (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C) (n : ℕ) :
    Measurable fun x : S ↦ κ.hitBeforeAtProb B C x n := by
  have hmeas : Measurable fun x : S ↦
      (κ.markovChainKernel x) (hitBeforeAtEvent B C n) :=
    Kernel.measurable_coe κ.markovChainKernel (measurableSet_hitBeforeAtEvent hB hC n)
  have hfn : (fun x : S ↦ κ.hitBeforeAtProb B C x n) =
      ENNReal.toReal ∘ fun x : S ↦ (κ.markovChainKernel x) (hitBeforeAtEvent B C n) := by
    ext x; simp [Kernel.hitBeforeAtProb_def, measureReal_def, Kernel.markovChainKernel_apply]
  rw [hfn]
  exact ENNReal.measurable_toReal.comp hmeas

/-- At step `0`, `κ.hitBeforeAtProb B C x 0 = 1` when `x ∈ B`. -/
@[simp, grind =]
theorem Kernel.hitBeforeAtProb_zero_of_mem (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) {x : S} (hx : x ∈ B) :
    κ.hitBeforeAtProb B C x 0 = 1 := by
  rw [Kernel.hitBeforeAtProb_def, hitBeforeAtEvent_zero, measureReal_def]
  change ((markovChainLaw (Measure.dirac x) κ) ((fun ω : ℕ → S ↦ ω 0) ⁻¹' B)).toReal = 1
  rw [← Measure.map_apply (measurable_pi_apply 0) hB, markovChainLaw_map_eval_zero,
    Measure.dirac_apply' x hB]
  simp [Set.indicator_of_mem hx]

/-- At step `0`, `κ.hitBeforeAtProb B C x 0 = 0` when `x ∉ B`. -/
@[simp, grind =]
theorem Kernel.hitBeforeAtProb_zero_of_notMem (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) {x : S} (hx : x ∉ B) :
    κ.hitBeforeAtProb B C x 0 = 0 := by
  rw [Kernel.hitBeforeAtProb_def, hitBeforeAtEvent_zero, measureReal_def]
  change ((markovChainLaw (Measure.dirac x) κ) ((fun ω : ℕ → S ↦ ω 0) ⁻¹' B)).toReal = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) hB, markovChainLaw_map_eval_zero,
    Measure.dirac_apply' x hB]
  simp [Set.indicator_of_notMem hx]

/-- Starting inside `B ∪ C`, no positive hitting time `n + 1` occurs. -/
theorem Kernel.hitBeforeAtProb_succ_of_mem_union (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {x : S} (hx : x ∈ B ∪ C) (n : ℕ) :
    κ.hitBeforeAtProb B C x (n + 1) = 0 := by
  rw [Kernel.hitBeforeAtProb_def, measureReal_def]
  have hzero : markovChainLaw (Measure.dirac x) κ (hitBeforeAtEvent B C (n + 1)) = 0 := by
    refine measure_mono_null (t := (fun ω : ℕ → S ↦ ω 0) ⁻¹' (B ∪ C)ᶜ) ?_ ?_
    · intro ω hω
      exact ((mem_hitBeforeAtEvent_iff.mp hω).1 0 (Nat.zero_lt_succ n))
    · rw [← Measure.map_apply (measurable_pi_apply 0) (hB.union hC).compl,
        markovChainLaw_map_eval_zero, Measure.dirac_apply' x (hB.union hC).compl,
        Set.indicator_of_notMem (show x ∉ (B ∪ C)ᶜ from not_not.mpr hx)]
  rw [hzero, ENNReal.toReal_zero]

/-- **One-step Markov shift recursion** for `hitBeforeAtProb`: starting outside `B ∪ C`,
`κ.hitBeforeAtProb B C x (n + 1) = ∫ y, κ.hitBeforeAtProb B C y n ∂(κ x)`. -/
theorem Kernel.hitBeforeAtProb_succ_eq_integral (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {x : S} (hx : x ∉ B ∪ C) (n : ℕ) :
    κ.hitBeforeAtProb B C x (n + 1) = ∫ y, κ.hitBeforeAtProb B C y n ∂(κ x) := by
  have hE : MeasurableSet (hitBeforeAtEvent B C n) := measurableSet_hitBeforeAtEvent hB hC n
  have hae : (hitBeforeAtEvent B C (n + 1) : Set (ℕ → S)) =ᵐ[markovChainLaw (Measure.dirac x) κ]
      ((shift S)^[1] ⁻¹' hitBeforeAtEvent B C n) := by
    have h0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 ∉ B ∪ C := by
      have hnull : markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → S ↦ ω 0) ⁻¹' (B ∪ C)) = 0 := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (hB.union hC),
          markovChainLaw_map_eval_zero, Measure.dirac_apply' x (hB.union hC)]
        simp [Set.indicator_of_notMem hx]
      rw [ae_iff]
      convert hnull using 2
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_not]
    filter_upwards [h0] with ω hω0
    simp only [mem_hitBeforeAtEvent_iff, Set.mem_preimage, Function.iterate_one, shift_apply]
    constructor
    · rintro ⟨havoid, hnB⟩
      exact ⟨fun k hk ↦ havoid (k + 1) (Nat.succ_lt_succ hk), hnB⟩
    · rintro ⟨havoid, hnB⟩
      refine ⟨fun k hk ↦ ?_, hnB⟩
      rcases k with _ | k
      · exact hω0
      · exact havoid k (Nat.lt_of_succ_lt_succ hk)
  have henn : markovChainLaw (Measure.dirac x) κ (hitBeforeAtEvent B C (n + 1)) =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ (hitBeforeAtEvent B C n) ∂(κ x) := by
    rw [measure_congr hae, ← Measure.map_apply (measurable_shift_iterate 1) hE,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hE κ.markovChainKernel.measurable.aemeasurable]
    exact lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply]
  have hmeas_enn : Measurable fun y : S ↦
      markovChainLaw (Measure.dirac y) κ (hitBeforeAtEvent B C n) := by
    simpa only [Kernel.markovChainKernel_apply] using
      Kernel.measurable_coe κ.markovChainKernel hE
  rw [Kernel.hitBeforeAtProb_def, measureReal_def, henn]
  simpa only [Kernel.hitBeforeAtProb_def, measureReal_def] using
    (integral_toReal hmeas_enn.aemeasurable
      (Filter.Eventually.of_forall fun y ↦ measure_lt_top _ _)).symm

/-- Generating function of the timed exit-before probability:
`κ.hitBeforeGenFun B C x s = ∑' n : ℕ, κ.hitBeforeAtProb B C x n * s ^ n`. -/
noncomputable def Kernel.hitBeforeGenFun (κ : Kernel S S) [IsMarkovKernel κ]
    (B C : Set S) (x : S) (s : ℝ) : ℝ :=
  ∑' n : ℕ, κ.hitBeforeAtProb B C x n * s ^ n

/-- Definitional unfolding of `ProbabilityTheory.Kernel.hitBeforeGenFun`. -/
theorem Kernel.hitBeforeGenFun_def (κ : Kernel S S) [IsMarkovKernel κ]
    (B C : Set S) (x : S) (s : ℝ) :
    κ.hitBeforeGenFun B C x s = ∑' n : ℕ, κ.hitBeforeAtProb B C x n * s ^ n := by rfl

/-- Summability of the generating-function series for `|s| < 1`. -/
theorem Kernel.summable_hitBeforeAtProb_mul_pow (κ : Kernel S S) [IsMarkovKernel κ]
    (B C : Set S) (x : S) {s : ℝ} (hs : |s| < 1) :
    Summable fun n : ℕ ↦ κ.hitBeforeAtProb B C x n * s ^ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg s) hs) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (κ.hitBeforeAtProb_nonneg B C x n)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) n) (κ.hitBeforeAtProb_le_one B C x n)

/-- Boundary value on `B`: `κ.hitBeforeGenFun B C x s = 1` for `x ∈ B`. -/
@[simp, grind =]
theorem Kernel.hitBeforeGenFun_of_mem_left (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {x : S} (hx : x ∈ B) (s : ℝ) :
    κ.hitBeforeGenFun B C x s = 1 := by
  rw [Kernel.hitBeforeGenFun_def, tsum_eq_single 0]
  · rw [κ.hitBeforeAtProb_zero_of_mem hB hx, pow_zero, mul_one]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [κ.hitBeforeAtProb_succ_of_mem_union hB hC (Or.inl hx) m, zero_mul]

/-- Boundary value on `C \ B`: `κ.hitBeforeGenFun B C x s = 0` for `x ∈ C` with `x ∉ B`. -/
@[simp, grind =]
theorem Kernel.hitBeforeGenFun_of_mem_right (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {x : S} (hxC : x ∈ C) (hxB : x ∉ B) (s : ℝ) :
    κ.hitBeforeGenFun B C x s = 0 := by
  have hzero : (fun n : ℕ ↦ κ.hitBeforeAtProb B C x n * s ^ n) = fun _ ↦ 0 := by
    ext n
    rcases n with _ | m
    · simp [κ.hitBeforeAtProb_zero_of_notMem hB hxB]
    · simp [κ.hitBeforeAtProb_succ_of_mem_union hB hC (Or.inr hxC) m]
  rw [Kernel.hitBeforeGenFun_def, hzero, tsum_zero]

/-- **Discounted harmonic equation**: for `|s| < 1` and `x ∉ B ∪ C`,
`κ.hitBeforeGenFun B C x s = s * ∫ y, κ.hitBeforeGenFun B C y s ∂(κ x)`. -/
theorem Kernel.hitBeforeGenFun_eq_mul_integral (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {x : S} (hx : x ∉ B ∪ C) {s : ℝ} (hs : |s| < 1) :
    κ.hitBeforeGenFun B C x s = s * ∫ y, κ.hitBeforeGenFun B C y s ∂(κ x) := by
  have hsum := κ.summable_hitBeforeAtProb_mul_pow B C x hs
  rw [Kernel.hitBeforeGenFun_def, hsum.tsum_eq_zero_add,
    κ.hitBeforeAtProb_zero_of_notMem hB (fun h ↦ hx (Or.inl h)), zero_mul, zero_add]
  have hstep : (fun n : ℕ ↦ κ.hitBeforeAtProb B C x (n + 1) * s ^ (n + 1)) =
      fun n : ℕ ↦ s * ∫ y, κ.hitBeforeAtProb B C y n * s ^ n ∂(κ x) := by
    ext n
    rw [κ.hitBeforeAtProb_succ_eq_integral hB hC hx n, pow_succ, ← mul_assoc,
      ← integral_mul_const, mul_comm _ s]
  rw [hstep, tsum_mul_left]
  congr 1
  symm
  refine integral_tsum (fun n ↦ ?_) ?_
  · exact ((κ.measurable_hitBeforeAtProb hB hC n).mul_const (s ^ n)).aestronglyMeasurable
  · have hle : ∀ n : ℕ, ∫⁻ y, ‖κ.hitBeforeAtProb B C y n * s ^ n‖ₑ ∂(κ x) ≤
        ENNReal.ofReal (|s| ^ n) := fun n ↦ by
      calc ∫⁻ y, ‖κ.hitBeforeAtProb B C y n * s ^ n‖ₑ ∂(κ x)
          ≤ ∫⁻ _y, ENNReal.ofReal (|s| ^ n) ∂(κ x) := by
            refine lintegral_mono fun y ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_pow,
              abs_of_nonneg (κ.hitBeforeAtProb_nonneg B C y n)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) n)
                (κ.hitBeforeAtProb_le_one B C y n))
        _ = ENNReal.ofReal (|s| ^ n) := by simp
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (abs_nonneg s) _)
      (summable_geometric_of_lt_one (abs_nonneg s) hs)]
    exact ENNReal.ofReal_lt_top

/-- Evaluating `κ.hitBeforeGenFun B C x` at `s = 1` recovers `κ.hitBeforeProb B C x` whenever
`B` and `C` are disjoint. -/
theorem Kernel.hitBeforeGenFun_one_eq_hitBeforeProb (κ : Kernel S S) [IsMarkovKernel κ]
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : Disjoint B C) (x : S) :
    κ.hitBeforeGenFun B C x 1 = κ.hitBeforeProb B C x := by
  rw [Kernel.hitBeforeGenFun_def, Kernel.hitBeforeProb_def]
  simp only [one_pow, mul_one, Kernel.hitBeforeAtProb_def, measureReal_def]
  rw [← iUnion_hitBeforeAtEvent_eq_hitBeforeEvent hBC,
    measure_iUnion (pairwiseDisjoint_hitBeforeAtEvent B C)
      (fun n ↦ measurableSet_hitBeforeAtEvent hB hC n),
    ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _]

end KernelHitBeforeGenFun

/-! ### 2. Characteristic roots and discounted Dirichlet uniqueness -/

section CharacteristicRoots

/-- Larger-magnitude root `λ₁(p, s) = (1 + √(1 - 4 p (1 - p) s²)) / (2 p s)` of the gambler's
ruin characteristic quadratic `p s λ² - λ + (1 - p) s = 0`. -/
noncomputable def gamblerRuinCharRootPos (p s : ℝ) : ℝ :=
  (1 / (2 * p * s)) * (1 + Real.sqrt (1 - 4 * p * (1 - p) * s ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.gamblerRuinCharRootPos`. -/
theorem gamblerRuinCharRootPos_def (p s : ℝ) :
    gamblerRuinCharRootPos p s =
      (1 / (2 * p * s)) * (1 + Real.sqrt (1 - 4 * p * (1 - p) * s ^ 2)) := by rfl

/-- Smaller-magnitude root `λ₂(p, s) = (1 - √(1 - 4 p (1 - p) s²)) / (2 p s)` of the gambler's
ruin characteristic quadratic `p s λ² - λ + (1 - p) s = 0`. -/
noncomputable def gamblerRuinCharRootNeg (p s : ℝ) : ℝ :=
  (1 / (2 * p * s)) * (1 - Real.sqrt (1 - 4 * p * (1 - p) * s ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.gamblerRuinCharRootNeg`. -/
theorem gamblerRuinCharRootNeg_def (p s : ℝ) :
    gamblerRuinCharRootNeg p s =
      (1 / (2 * p * s)) * (1 - Real.sqrt (1 - 4 * p * (1 - p) * s ^ 2)) := by rfl

/-- Shiryaev's closed-form expression for the gambler's ruin generating function on `[0, A]`:
`((1 - p) / p) ^ x * ((λ₁ ^ (A - x) - λ₂ ^ (A - x)) / (λ₁ ^ A - λ₂ ^ A))`. -/
noncomputable def gamblerRuinGenFunFormula (p : ℝ) (A x : ℕ) (s : ℝ) : ℝ :=
  ((1 - p) / p) ^ x *
    ((gamblerRuinCharRootPos p s ^ (A - x) - gamblerRuinCharRootNeg p s ^ (A - x)) /
      (gamblerRuinCharRootPos p s ^ A - gamblerRuinCharRootNeg p s ^ A))

/-- Definitional unfolding of `ProbabilityTheory.gamblerRuinGenFunFormula`. -/
theorem gamblerRuinGenFunFormula_def (p : ℝ) (A x : ℕ) (s : ℝ) :
    gamblerRuinGenFunFormula p A x s =
      ((1 - p) / p) ^ x *
        ((gamblerRuinCharRootPos p s ^ (A - x) - gamblerRuinCharRootNeg p s ^ (A - x)) /
          (gamblerRuinCharRootPos p s ^ A - gamblerRuinCharRootNeg p s ^ A)) := by rfl

private lemma disc_pos_of_unit_abs_lt_one {p s : ℝ} (hs1 : |s| < 1) :
    0 < 1 - 4 * p * (1 - p) * s ^ 2 := by
  have h4pq : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs1).1, (abs_lt.mp hs1).2]
  nlinarith [sq_nonneg s]

/-- `gamblerRuinCharRootPos p s` solves `p * s * λ ^ 2 - λ + (1 - p) * s = 0`. -/
theorem gamblerRuinCharRootPos_sq {p s : ℝ} (hp : p ≠ 0) (hs0 : s ≠ 0) (hs1 : |s| < 1) :
    p * s * gamblerRuinCharRootPos p s ^ 2 - gamblerRuinCharRootPos p s + (1 - p) * s = 0 := by
  have hdisc := disc_pos_of_unit_abs_lt_one (p := p) hs1
  set r := Real.sqrt (1 - 4 * p * (1 - p) * s ^ 2)
  have hsq : r ^ 2 = 1 - 4 * p * (1 - p) * s ^ 2 := Real.sq_sqrt hdisc.le
  rw [gamblerRuinCharRootPos_def]
  change p * s * ((1 / (2 * p * s)) * (1 + r)) ^ 2 - (1 / (2 * p * s)) * (1 + r) + (1 - p) * s = 0
  field_simp [hp, hs0]
  linear_combination hsq

/-- `gamblerRuinCharRootNeg p s` solves `p * s * λ ^ 2 - λ + (1 - p) * s = 0`. -/
theorem gamblerRuinCharRootNeg_sq {p s : ℝ} (hp : p ≠ 0) (hs0 : s ≠ 0) (hs1 : |s| < 1) :
    p * s * gamblerRuinCharRootNeg p s ^ 2 - gamblerRuinCharRootNeg p s + (1 - p) * s = 0 := by
  have hdisc := disc_pos_of_unit_abs_lt_one (p := p) hs1
  set r := Real.sqrt (1 - 4 * p * (1 - p) * s ^ 2)
  have hsq : r ^ 2 = 1 - 4 * p * (1 - p) * s ^ 2 := Real.sq_sqrt hdisc.le
  rw [gamblerRuinCharRootNeg_def]
  change p * s * ((1 / (2 * p * s)) * (1 - r)) ^ 2 - (1 / (2 * p * s)) * (1 - r) + (1 - p) * s = 0
  field_simp [hp, hs0]
  linear_combination hsq

/-- For `0 < p < 1`, `s ≠ 0`, `|s| < 1`, and `0 < A`, the characteristic denominator
`λ₁ ^ A - λ₂ ^ A` is nonzero (in fact `|λ₂| < |λ₁|`). -/
theorem gamblerRuinCharRoot_pow_sub_ne_zero {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs0 : s ≠ 0) (hs1 : |s| < 1) {A : ℕ} (hA : 0 < A) :
    gamblerRuinCharRootPos p s ^ A - gamblerRuinCharRootNeg p s ^ A ≠ 0 := by
  have hdisc := disc_pos_of_unit_abs_lt_one (p := p) hs1
  set r := Real.sqrt (1 - 4 * p * (1 - p) * s ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
  have h4pqs2 : 0 < 4 * p * (1 - p) * s ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hp0) (sub_pos.mpr hp1)) (sq_pos_of_ne_zero hs0)
  have hr_lt : r < 1 := by
    calc r < Real.sqrt 1 := Real.sqrt_lt_sqrt hdisc.le (by linarith)
      _ = 1 := Real.sqrt_one
  have habs : |gamblerRuinCharRootNeg p s| < |gamblerRuinCharRootPos p s| := by
    rw [gamblerRuinCharRootNeg_def, gamblerRuinCharRootPos_def, abs_mul, abs_mul]
    refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr (one_div_ne_zero (by positivity)))
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  have hpow : |gamblerRuinCharRootNeg p s ^ A| < |gamblerRuinCharRootPos p s ^ A| := by
    rw [abs_pow, abs_pow]
    exact pow_lt_pow_left₀ habs (abs_nonneg _) hA.ne'
  intro heq
  rw [sub_eq_zero] at heq
  rw [heq] at hpow
  exact lt_irrefl _ hpow

/-- **Discrete discounted Dirichlet uniqueness**: any solution `g : ℕ → ℝ` to
`g 0 = 1`, `g A = 0`, `g x = p * s * g (x + 1) + (1 - p) * s * g (x - 1)` (`0 < x < A`) with
`0 < p < 1`, `s ≠ 0`, `|s| < 1`, `0 < A` agrees with `gamblerRuinGenFunFormula p A x s` for every
`x ≤ A`. -/
theorem eq_gamblerRuinGenFunFormula_of_recurrence {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs0 : s ≠ 0) (hs1 : |s| < 1) {A : ℕ} (hA : 0 < A) {g : ℕ → ℝ}
    (hg0 : g 0 = 1) (hgA : g A = 0)
    (hg_rec : ∀ x : ℕ, 0 < x → x < A → g x = p * s * g (x + 1) + (1 - p) * s * g (x - 1)) :
    ∀ x : ℕ, x ≤ A → g x = gamblerRuinGenFunFormula p A x s := by
  let f : ℕ → ℝ := fun x ↦ gamblerRuinGenFunFormula p A x s
  have hD : gamblerRuinCharRootPos p s ^ A - gamblerRuinCharRootNeg p s ^ A ≠ 0 :=
    gamblerRuinCharRoot_pow_sub_ne_zero hp0 hp1 hs0 hs1 hA
  have hlam1 := gamblerRuinCharRootPos_sq hp0.ne' hs0 hs1
  have hlam2 := gamblerRuinCharRootNeg_sq hp0.ne' hs0 hs1
  have hf0 : f 0 = 1 := by
    simp [f, gamblerRuinGenFunFormula_def, div_self hD]
  have hfA : f A = 0 := by
    simp [f, gamblerRuinGenFunFormula_def]
  have hf_rec : ∀ x : ℕ, 0 < x → x < A →
      f x = p * s * f (x + 1) + (1 - p) * s * f (x - 1) := fun x hx0 hxA ↦ by
    dsimp only [f]
    rw [gamblerRuinGenFunFormula_def, gamblerRuinGenFunFormula_def, gamblerRuinGenFunFormula_def]
    set r := (1 - p) / p
    have hq_eq : 1 - p = p * r := by dsimp only [r]; rw [mul_div_cancel₀ _ hp0.ne']
    have hx1 : r ^ x = r ^ (x - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hx0]
    have hx2 : r ^ (x + 1) = r ^ (x - 1) * r ^ 2 := by
      rw [← pow_add, show x - 1 + 2 = x + 1 by omega]
    have hAx1 : ∀ z : ℝ, z ^ (A - x) = z ^ (A - (x + 1)) * z := fun z ↦ by
      rw [← pow_succ, show A - (x + 1) + 1 = A - x by omega]
    have hAx2 : ∀ z : ℝ, z ^ (A - (x - 1)) = z ^ (A - (x + 1)) * z ^ 2 := fun z ↦ by
      rw [← pow_add, show A - (x + 1) + 2 = A - (x - 1) by omega]
    rw [hx1, hx2, hAx1 (gamblerRuinCharRootPos p s), hAx1 (gamblerRuinCharRootNeg p s),
      hAx2 (gamblerRuinCharRootPos p s), hAx2 (gamblerRuinCharRootNeg p s), hq_eq]
    rw [hq_eq] at hlam1 hlam2
    set rk := r ^ (x - 1)
    set m1 := gamblerRuinCharRootPos p s ^ (A - (x + 1))
    set m2 := gamblerRuinCharRootNeg p s ^ (A - (x + 1))
    set D := gamblerRuinCharRootPos p s ^ A - gamblerRuinCharRootNeg p s ^ A
    linear_combination -(r * rk * m1 / D) * hlam1 + (r * rk * m2 / D) * hlam2
  let d : ℕ → ℝ := fun x ↦ g x - f x
  have hne : (Finset.Iic A).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le A)⟩
  let M : ℝ := (Finset.Iic A).sup' hne fun y ↦ |d y|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (d 0))
    (Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Iic.mpr (Nat.zero_le A)))
  have hM_bound : ∀ x ∈ Finset.Iic A, |d x| ≤ |s| * M := fun x hx ↦ by
    rw [Finset.mem_Iic] at hx
    rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hx0
    · simp only [d, hg0, hf0, sub_self, abs_zero]; positivity
    · rcases eq_or_lt_of_le hx with rfl | hxA
      · simp only [d, hgA, hfA, sub_self, abs_zero]; positivity
      · have hle1 : |d (x + 1)| ≤ M :=
          Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Iic.mpr (by omega))
        have hle2 : |d (x - 1)| ≤ M :=
          Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Iic.mpr (by omega))
        have hd_rec : d x = p * s * d (x + 1) + (1 - p) * s * d (x - 1) := by
          dsimp only [d]; linarith [hg_rec x hx0 hxA, hf_rec x hx0 hxA]
        calc |d x|
            ≤ |p * s * d (x + 1)| + |(1 - p) * s * d (x - 1)| := by
              rw [hd_rec]; exact abs_add_le _ _
          _ = p * |s| * |d (x + 1)| + (1 - p) * |s| * |d (x - 1)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (sub_pos.mpr hp1)]
          _ ≤ p * |s| * M + (1 - p) * |s| * M := by
              have hps : 0 ≤ p * |s| := by positivity
              have hqs : 0 ≤ (1 - p) * |s| := mul_nonneg (sub_nonneg.mpr hp1.le) (abs_nonneg s)
              nlinarith
          _ = |s| * M := by ring
  have hM_zero : M = 0 := by nlinarith [Finset.sup'_le hne _ hM_bound]
  intro x hx
  have hdx_le : |d x| ≤ 0 := hM_zero ▸ Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Iic.mpr hx)
  have hdx : d x = 0 := abs_eq_zero.mp (le_antisymm hdx_le (abs_nonneg _))
  exact sub_eq_zero.mp hdx

end CharacteristicRoots

/-! ### 3. General i.i.d. `±1`-step random walk ruin generating function (Shiryaev) -/

section IIDRandomWalkRuin

private lemma sInf_eq_and_zero_iff {A : ℕ} (f : ℕ → ℤ) (n : ℕ) :
    (sInf {m : ℕ | f m = 0 ∨ f m = (A : ℤ)} = n ∧ f n = 0) ↔
      ((∀ m < n, f m ≠ 0 ∧ f m ≠ (A : ℤ)) ∧ f n = 0) := by
  let S : Set ℕ := {m : ℕ | f m = 0 ∨ f m = (A : ℤ)}
  change (sInf S = n ∧ f n = 0) ↔ _
  constructor
  · rintro ⟨hinf, hfn⟩
    refine ⟨fun m hm ↦ ⟨fun h0 ↦ ?_, fun hA ↦ ?_⟩, hfn⟩
    · have hmS : m ∈ S := Or.inl h0
      have := Nat.sInf_le hmS; omega
    · have hmS : m ∈ S := Or.inr hA
      have := Nat.sInf_le hmS; omega
  · rintro ⟨hlt, hfn⟩
    refine ⟨?_, hfn⟩
    have hle : sInf S ≤ n := Nat.sInf_le (Or.inl hfn : n ∈ S)
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨n, Or.inl hfn⟩
    by_contra hne
    obtain ⟨h0, hA⟩ := hlt (sInf S) (lt_of_le_of_ne hle hne)
    exact hmem.elim h0 hA

private def ruinStepPartialSum (y n m : ℕ) (v : Fin n → ℤ) : ℤ :=
  (y : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), v i

private def ruinStepSet (A y n : ℕ) : Set (Fin n → ℤ) :=
  {v : Fin n → ℤ | (∀ m < n, ruinStepPartialSum y n m v ≠ 0 ∧
      ruinStepPartialSum y n m v ≠ (A : ℤ)) ∧ ruinStepPartialSum y n n v = 0}

private lemma sum_range_eq_sum_fin_filter (ξ : ℕ → ℤ) {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range m, ξ k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), ξ i.val := by
  symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro a _ b _ hab; exact Fin.ext hab
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  · intro _ _; rfl

private lemma sum_range_succ_eq_first_add (ξ : ℕ → ℤ) {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range (m + 1), ξ k =
      ξ 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), ξ (i.val + 1) := by
  rw [Finset.sum_range_succ', add_comm, sum_range_eq_sum_fin_filter (fun k ↦ ξ (k + 1)) hm]

private lemma measureReal_split_pm_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ξ₀ : Ω → ℤ} (hmeas : Measurable ξ₀) {p q : ℝ} (hpq : p + q = 1)
    (hp : P.real {ω | ξ₀ ω = 1} = p) (hq : P.real {ω | ξ₀ ω = -1} = q)
    {E : Set Ω} (hE : MeasurableSet E) :
    P.real E = P.real (E ∩ {ω | ξ₀ ω = 1}) + P.real (E ∩ {ω | ξ₀ ω = -1}) := by
  let U₁ : Set Ω := {ω | ξ₀ ω = 1}
  let U₂ : Set Ω := {ω | ξ₀ ω = -1}
  have hU₁ : MeasurableSet U₁ := hmeas (MeasurableSet.of_discrete (s := {1}))
  have hU₂ : MeasurableSet U₂ := hmeas (MeasurableSet.of_discrete (s := {-1}))
  have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    change ξ₀ ω = 1 at h1; change ξ₀ ω = -1 at h2; omega
  have hU12 : P.real (U₁ ∪ U₂) = 1 := by rw [measureReal_union hdisj hU₂, hp, hq, hpq]
  have hcompl : P.real (U₁ ∪ U₂)ᶜ = 0 := by
    have huniv := measureReal_union disjoint_compl_right (hU₁.union hU₂).compl (μ := P)
    rw [Set.union_compl_self, probReal_univ, hU12] at huniv
    linarith
  have hdiff : P.real (E \ (U₁ ∪ U₂)) = 0 :=
    le_antisymm ((measureReal_mono (Set.sdiff_subset_compl E (U₁ ∪ U₂))).trans hcompl.le)
      measureReal_nonneg
  have hE_eq : E = (E ∩ U₁ ∪ E ∩ U₂) ∪ (E \ (U₁ ∪ U₂)) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hd1 : Disjoint (E ∩ U₁) (E ∩ U₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hdisj.le_bot ⟨h1.2, h2.2⟩
  have hd2 : Disjoint (E ∩ U₁ ∪ E ∩ U₂) (E \ (U₁ ∪ U₂)) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h2.2 (Or.inl h)
    · exact h2.2 (Or.inr h)
  calc P.real E
      = P.real ((E ∩ U₁ ∪ E ∩ U₂) ∪ (E \ (U₁ ∪ U₂))) := by rw [← hE_eq]
    _ = P.real (E ∩ U₁ ∪ E ∩ U₂) + P.real (E \ (U₁ ∪ U₂)) :=
        measureReal_union hd2 (hE.diff (hU₁.union hU₂))
    _ = P.real (E ∩ U₁) + P.real (E ∩ U₂) := by
        rw [measureReal_union hd1 (hE.inter hU₂), hdiff, add_zero]

private lemma shift_tuple_indep_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℤ} (hmeas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hident : ∀ i j, IdentDistrib (ξ i) (ξ j) P P)
    (n : ℕ) (B : Set (Fin n → ℤ)) (c : ℤ) :
    P.real ((fun ω (k : Fin n) ↦ ξ (k.val + 1) ω) ⁻¹' B ∩ {ω | ξ 0 ω = c}) =
      P.real ((fun ω (k : Fin n) ↦ ξ k.val ω) ⁻¹' B) * P.real {ω | ξ 0 ω = c} := by
  let Φ₀ : Ω → Fin n → ℤ := fun ω k ↦ ξ k.val ω
  let Φ₁ : Ω → Fin n → ℤ := fun ω k ↦ ξ (k.val + 1) ω
  have hΦ₀ : Measurable Φ₀ := measurable_pi_iff.mpr fun k ↦ hmeas k.val
  have hΦ₁ : Measurable Φ₁ := measurable_pi_iff.mpr fun k ↦ hmeas (k.val + 1)
  have hg₀ : Function.Injective (fun k : Fin n ↦ k.val) := fun _ _ h ↦ Fin.ext h
  have hg₁ : Function.Injective (fun k : Fin n ↦ k.val + 1) := fun a b h ↦
    Fin.ext (by dsimp at h; omega)
  have hmap₀ := (iIndepFun_iff_map_fun_eq_pi_map fun k : Fin n ↦ (hmeas k.val).aemeasurable).mp
    (hindep.precomp hg₀)
  have hmap₁ := (iIndepFun_iff_map_fun_eq_pi_map fun k : Fin n ↦ (hmeas (k.val +
      1)).aemeasurable).mp
    (hindep.precomp hg₁)
  have hmap_eq : P.map Φ₁ = P.map Φ₀ := by
    change Measure.map (fun ω (k : Fin n) ↦ ξ (k.val + 1) ω) P =
      Measure.map (fun ω (k : Fin n) ↦ ξ k.val ω) P
    rw [hmap₀, hmap₁]
    congr 1; ext k : 1
    exact (hident (k.val + 1) k.val).map_eq
  have hdisj : Disjoint (Finset.Icc 1 n) ({0} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hind_ST := hindep.indepFun_finset (Finset.Icc 1 n) {0} hdisj hmeas
  let φ : (Finset.Icc 1 n → ℤ) → (Fin n → ℤ) :=
    fun u k ↦ u ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hψ : Measurable (fun v : ({0} : Finset ℕ) → ℤ ↦ v ⟨0, Finset.mem_singleton_self 0⟩) :=
    measurable_pi_apply _
  have hind : IndepFun Φ₁ (ξ 0) P := hind_ST.comp hφ hψ
  have hpre : P (Φ₁ ⁻¹' B) = P (Φ₀ ⁻¹' B) := by
    rw [← Measure.map_apply hΦ₁ MeasurableSet.of_discrete,
      ← Measure.map_apply hΦ₀ MeasurableSet.of_discrete, hmap_eq]
  change (P (Φ₁ ⁻¹' B ∩ ξ 0 ⁻¹' {c})).toReal = (P (Φ₀ ⁻¹' B)).toReal * (P (ξ 0 ⁻¹' {c})).toReal
  rw [hind.measure_inter_preimage_eq_mul B {c} MeasurableSet.of_discrete MeasurableSet.of_discrete,
    hpre, ENNReal.toReal_mul]

/-- **Gambler's ruin generating function for arbitrary i.i.d. `±1`-step random walks**: let
`S x n = x + ∑ k ∈ range n, ξ k` with i.i.d. `±1` steps having `P{ξ k = 1} = p`,
`P{ξ k = -1} = q`, `p + q = 1`, `0 < p`, `0 < q`, and let
`τ x = sInf {n | S x n = 0 ∨ S x n = A}` (`0 < A`). Then for `0 < |s| < 1`, the generating function
`G x s = ∑' n, P{τ x = n ∧ S x n = 0} * s ^ n` satisfies the boundary conditions `G 0 s = 1`,
`G A s = 0`, the discounted recurrence `G x s = p * s * G (x + 1) s + q * s * G (x - 1) s`, and
equals `gamblerRuinGenFunFormula p A x s` for every `x ≤ A`. -/
theorem randomWalk_ruin_generating_function
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℤ} (hmeas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hident : ∀ i j, IdentDistrib (ξ i) (ξ j) P P)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hξ_p : ∀ k, P.real {ω | ξ k ω = 1} = p)
    (hξ_q : ∀ k, P.real {ω | ξ k ω = -1} = q)
    {A : ℕ} (hA : 0 < A) {s : ℝ} (hs0 : s ≠ 0) (hs1 : |s| < 1) :
    let S (x n : ℕ) (ω : Ω) : ℤ := (x : ℤ) + ∑ k ∈ Finset.range n, ξ k ω
    let τ (x : ℕ) (ω : Ω) : ℕ := sInf {n : ℕ | S x n ω = 0 ∨ S x n ω = (A : ℤ)}
    let p_x (x n : ℕ) : ℝ := P.real {ω | τ x ω = n ∧ S x n ω = 0}
    let G (x : ℕ) (t : ℝ) : ℝ := ∑' n : ℕ, p_x x n * t ^ n
    G 0 s = 1 ∧
      G A s = 0 ∧
      (∀ x : ℕ, 0 < x → x < A → G x s = p * s * G (x + 1) s + q * s * G (x - 1) s) ∧
      (∀ x : ℕ, x ≤ A → G x s = gamblerRuinGenFunFormula p A x s) := by
  intro S τ p_x G
  have hsum : ∀ x : ℕ, Summable fun n : ℕ ↦ p_x x n * s ^ n := fun x ↦
    Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg s) hs1) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) n)
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hpre : ∀ y n : ℕ, {ω : Ω | τ y ω = n ∧ S y n ω = 0} =
      (fun ω (k : Fin n) ↦ ξ k.val ω) ⁻¹' ruinStepSet A y n := fun y n ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ruinStepSet]
    rw [sInf_eq_and_zero_iff (fun m ↦ S y m ω) n]
    have hEq : ∀ m ≤ n, S y m ω = ruinStepPartialSum y n m (fun k ↦ ξ k.val ω) := fun m hm ↦ by
      dsimp only [S, ruinStepPartialSum]; rw [sum_range_eq_sum_fin_filter (fun k ↦ ξ k ω) hm]
    exact and_congr (forall₂_congr fun m hm ↦ by rw [hEq m hm.le]) (by rw [hEq n le_rfl])
  have hG0 : G 0 s = 1 := by
    have hp00 : p_x 0 0 = 1 := by
      have huniv : {ω : Ω | τ 0 ω = 0 ∧ S 0 0 ω = 0} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [sInf_eq_and_zero_iff (fun m ↦ S 0 m ω) 0]
        exact ⟨fun m hm ↦ by omega, by simp [S]⟩
      dsimp only [p_x]; rw [huniv, probReal_univ]
    have hp0n : ∀ n ≠ 0, p_x 0 n = 0 := fun n hn ↦ by
      have hempty : {ω : Ω | τ 0 ω = n ∧ S 0 n ω = 0} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [sInf_eq_and_zero_iff (fun m ↦ S 0 m ω) n]
        rintro ⟨hlt, _⟩; exact (hlt 0 (Nat.pos_of_ne_zero hn)).1 (by simp [S])
      dsimp only [p_x]; rw [hempty, measureReal_empty]
    dsimp only [G]
    rw [tsum_eq_single 0]
    · rw [hp00, pow_zero, mul_one]
    · intro n hn; rw [hp0n n hn, zero_mul]
  have hGA : G A s = 0 := by
    have hpAn : ∀ n : ℕ, p_x A n = 0 := fun n ↦ by
      have hempty : {ω : Ω | τ A ω = n ∧ S A n ω = 0} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [sInf_eq_and_zero_iff (fun m ↦ S A m ω) n]
        rintro ⟨hlt, hend⟩
        rcases n with _ | m
        · simp [S] at hend; omega
        · exact (hlt 0 (Nat.zero_lt_succ m)).2 (by simp [S])
      dsimp only [p_x]; rw [hempty, measureReal_empty]
    dsimp only [G]; simp [hpAn]
  have hG_rec : ∀ x : ℕ, 0 < x → x < A →
      G x s = p * s * G (x + 1) s + q * s * G (x - 1) s := fun x hx0 hxA ↦ by
    have hpx0 : p_x x 0 = 0 := by
      have hempty : {ω : Ω | τ x ω = 0 ∧ S x 0 ω = 0} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hS0⟩; simp [S] at hS0; omega
      dsimp only [p_x]; rw [hempty, measureReal_empty]
    have hstep_inter : ∀ (y n : ℕ) (c : ℤ), (x : ℤ) + c = (y : ℤ) →
        {ω : Ω | τ x ω = n + 1 ∧ S x (n + 1) ω = 0} ∩ {ω | ξ 0 ω = c} =
          (fun ω (k : Fin n) ↦ ξ (k.val + 1) ω) ⁻¹' ruinStepSet A y n ∩ {ω | ξ 0 ω = c} :=
      fun y n c hy ↦ by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, ruinStepSet]
        rw [sInf_eq_and_zero_iff (fun m ↦ S x m ω) (n + 1)]
        refine and_congr_left fun hc ↦ ?_
        have hS_succ : ∀ m ≤ n, S x (m + 1) ω =
            ruinStepPartialSum y n m (fun k ↦ ξ (k.val + 1) ω) := fun m hm ↦ by
          dsimp only [S, ruinStepPartialSum]
          rw [sum_range_succ_eq_first_add (fun k ↦ ξ k ω) hm, hc, ← add_assoc, hy]
        constructor
        · rintro ⟨hlt, hend⟩
          exact ⟨fun m hm ↦ hS_succ m hm.le ▸ hlt (m + 1) (by omega), hS_succ n le_rfl ▸ hend⟩
        · rintro ⟨hlt, hend⟩
          refine ⟨fun m hm ↦ ?_, hS_succ n le_rfl ▸ hend⟩
          rcases m with _ | m
          · simp [S]; omega
          · exact hS_succ m (by omega) ▸ hlt m (by omega)
    have hpx_succ : ∀ n : ℕ, p_x x (n + 1) = p * p_x (x + 1) n + q * p_x (x - 1) n := fun n ↦ by
      have hE_meas : MeasurableSet {ω : Ω | τ x ω = n + 1 ∧ S x (n + 1) ω = 0} := by
        rw [hpre x (n + 1)]
        exact (measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ hmeas k.val) MeasurableSet.of_discrete
      dsimp only [p_x]
      rw [measureReal_split_pm_one P (hmeas 0) hpq (hξ_p 0) (hξ_q 0) hE_meas,
        hstep_inter (x + 1) n 1 (by push_cast; ring),
        hstep_inter (x - 1) n (-1) (by omega),
        shift_tuple_indep_real P hmeas hindep hident n (ruinStepSet A (x + 1) n) 1,
        shift_tuple_indep_real P hmeas hindep hident n (ruinStepSet A (x - 1) n) (-1),
        ← hpre (x + 1) n, ← hpre (x - 1) n, hξ_p 0, hξ_q 0]
      ring
    dsimp only [G]
    rw [(hsum x).tsum_eq_zero_add, hpx0, zero_mul, zero_add]
    have hterm : (fun n : ℕ ↦ p_x x (n + 1) * s ^ (n + 1)) =
        fun n : ℕ ↦ p * s * (p_x (x + 1) n * s ^ n) + q * s * (p_x (x - 1) n * s ^ n) := by
      ext n; rw [hpx_succ n]; ring
    rw [hterm,
      Summable.tsum_add ((hsum (x + 1)).mul_left (p * s)) ((hsum (x - 1)).mul_left (q * s)),
      tsum_mul_left, tsum_mul_left]
  have hq_eq : q = 1 - p := by linarith
  have hp1 : p < 1 := by linarith
  refine ⟨hG0, hGA, hG_rec, ?_⟩
  exact eq_gamblerRuinGenFunFormula_of_recurrence hp hp1 hs0 hs1 hA hG0 hGA
    fun x hx0 hxA ↦ by rw [← hq_eq]; exact hG_rec x hx0 hxA

end IIDRandomWalkRuin

end ProbabilityTheory

/-! ### 4. Specialization to `TauCeti.Probability.integerWalk` and witnesses -/

namespace TauCeti.Probability

section IntegerWalkGenFun

private lemma integral_integerWalk_genFun (p : unitInterval) (z : ℤ) (f : ℤ → ℝ) :
    ∫ y, f y ∂integerWalk p z = (p : ℝ) * f (z + 1) + (1 - (p : ℝ)) * f (z - 1) := by
  rw [integerWalk_apply, integral_bernoulliMeasure]; simp [smul_eq_mul]

/-- Discounted recurrence for `(integerWalk p).hitBeforeGenFun {0} {(A : ℤ)}` on interior states
`0 < x < A`. -/
theorem integerWalk_hitBeforeGenFun_recurrence (p : unitInterval) {A x : ℕ}
    (hx0 : 0 < x) (hxA : x < A) {s : ℝ} (hs1 : |s| < 1) :
    (integerWalk p).hitBeforeGenFun {0} {(A : ℤ)} (x : ℤ) s =
      (p : ℝ) * s * (integerWalk p).hitBeforeGenFun {0} {(A : ℤ)} ((x + 1 : ℕ) : ℤ) s +
        (1 - (p : ℝ)) * s * (integerWalk p).hitBeforeGenFun {0} {(A : ℤ)} ((x - 1 : ℕ) : ℤ) s := by
  have hxnot : (x : ℤ) ∉ ({0} : Set ℤ) ∪ {(A : ℤ)} := by
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or]; omega
  rw [(integerWalk p).hitBeforeGenFun_eq_mul_integral MeasurableSet.of_discrete
      MeasurableSet.of_discrete hxnot hs1, integral_integerWalk_genFun]
  have hxp : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
  have hxm : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
  rw [hxp, hxm]
  ring

/-- **Closed-form gambler's ruin generating function for `TauCeti.Probability.integerWalk p`**:
for `0 < (p : ℝ) < 1`, `0 < A`, `s ≠ 0`, `|s| < 1`, and `x ≤ A`, the ruin-time generating function
`(integerWalk p).hitBeforeGenFun {0} {(A : ℤ)} (x : ℤ) s` equals
`ProbabilityTheory.gamblerRuinGenFunFormula (p : ℝ) A x s`. -/
theorem integerWalk_hitBeforeGenFun_eq_formula {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A : ℕ} (hA : 0 < A)
    {s : ℝ} (hs0 : s ≠ 0) (hs1 : |s| < 1) {x : ℕ} (hx : x ≤ A) :
    (integerWalk p).hitBeforeGenFun {0} {(A : ℤ)} (x : ℤ) s =
      ProbabilityTheory.gamblerRuinGenFunFormula (p : ℝ) A x s := by
  have h0 : (integerWalk p).hitBeforeGenFun {0} {(A : ℤ)} (0 : ℕ) s = 1 := by
    simp
  have hA0 : (integerWalk p).hitBeforeGenFun {0} {(A : ℤ)} (A : ℕ) s = 0 :=
    (integerWalk p).hitBeforeGenFun_of_mem_right (B := {0}) (C := {(A : ℤ)})
      MeasurableSet.of_discrete MeasurableSet.of_discrete (Set.mem_singleton (A : ℤ))
      (by simp; omega) s
  exact ProbabilityTheory.eq_gamblerRuinGenFunFormula_of_recurrence hp0 hp1 hs0 hs1 hA h0 hA0
    (fun y hy0 hyA ↦ integerWalk_hitBeforeGenFun_recurrence p hy0 hyA hs1) x hx

end IntegerWalkGenFun

/-! ### 5. Positive and boundary witnesses -/

section Witnesses

/-- Concrete symmetric witness (`A = 3, x = 1, p = 1 / 2`): for every `0 < |s| < 1`, the ruin-time
generating function from fortune `1` against barriers `0` and `3` equals the non-polynomial
rational function `2 * s / (4 - s ^ 2)`. -/
theorem integerWalk_hitBeforeGenFun_three_one_half {s : ℝ} (hs0 : s ≠ 0) (hs1 : |s| < 1) :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (integerWalk p).hitBeforeGenFun {0} {(3 : ℤ)} 1 s = 2 * s / (4 - s ^ 2) := by
  intro p
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    integerWalk_hitBeforeGenFun_eq_formula hp0 hp1 (by omega) hs0 hs1 (by omega),
    gamblerRuinGenFunFormula_def]
  have hD := gamblerRuinCharRoot_pow_sub_ne_zero hp0 hp1 hs0 hs1 (A := 3) (by omega)
  have hsum : gamblerRuinCharRootPos (p : ℝ) s + gamblerRuinCharRootNeg (p : ℝ) s = 2 / s := by
    rw [gamblerRuinCharRootPos_def, gamblerRuinCharRootNeg_def]
    dsimp only [p]
    field_simp [hs0]
    ring
  have hprod : gamblerRuinCharRootPos (p : ℝ) s * gamblerRuinCharRootNeg (p : ℝ) s = 1 := by
    rw [gamblerRuinCharRootPos_def, gamblerRuinCharRootNeg_def]
    have hdisc : 0 ≤ 1 - 4 * (p : ℝ) * (1 - (p : ℝ)) * s ^ 2 := by
      have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs1).1, (abs_lt.mp hs1).2]
      dsimp only [p]; linarith
    set r := Real.sqrt (1 - 4 * (p : ℝ) * (1 - (p : ℝ)) * s ^ 2)
    have hsq : r ^ 2 = 1 - 4 * (p : ℝ) * (1 - (p : ℝ)) * s ^ 2 := Real.sq_sqrt hdisc
    change (1 / (2 * (p : ℝ) * s)) * (1 + r) * ((1 / (2 * (p : ℝ) * s)) * (1 - r)) = 1
    dsimp only [p] at hsq ⊢
    field_simp [hs0]
    linear_combination -hsq
  have h4s2 : 4 - s ^ 2 ≠ 0 := by
    have hs2 : s ^ 2 < 1 := by nlinarith [(abs_lt.mp hs1).1, (abs_lt.mp hs1).2]
    linarith
  have hrat : (1 - (p : ℝ)) / (p : ℝ) = 1 := by norm_num [p]
  rw [hrat, one_pow, one_mul]
  set u := gamblerRuinCharRootPos (p : ℝ) s
  set v := gamblerRuinCharRootNeg (p : ℝ) s
  have hfac : u ^ 3 - v ^ 3 = (u - v) * ((u + v) ^ 2 - u * v) := by ring
  have hnum : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
  have huv_ne : u - v ≠ 0 := fun h ↦ hD (by rw [hfac, h, zero_mul])
  have hdenom : (2 / s) ^ 2 - 1 = (4 - s ^ 2) / s ^ 2 := by field_simp [hs0]; ring
  rw [show 3 - 1 = 2 by omega, hnum, hfac, mul_div_mul_left _ _ huv_ne, hsum, hprod, hdenom]
  field_simp [hs0, h4s2]

end Witnesses

end TauCeti.Probability

namespace ProbabilityTheory

/-- Boundary witness showing why `|s| < 1` is required in `gamblerRuinCharRoot_pow_sub_ne_zero`:
at `p = 1 / 2` and `s = 1`, the two characteristic roots coalesce (`λ₁ = λ₂ = 1`), so the
denominator `λ₁ ^ A - λ₂ ^ A` vanishes for every `A : ℕ`. -/
theorem gamblerRuinCharRoot_pow_sub_eq_zero_at_half_one (A : ℕ) :
    gamblerRuinCharRootPos (1 / 2) 1 ^ A - gamblerRuinCharRootNeg (1 / 2) 1 ^ A = 0 := by
  have h1 : gamblerRuinCharRootPos (1 / 2) 1 = 1 := by
    rw [gamblerRuinCharRootPos_def]; norm_num
  have h2 : gamblerRuinCharRootNeg (1 / 2) 1 = 1 := by
    rw [gamblerRuinCharRootNeg_def]; norm_num
  rw [h1, h2, one_pow, sub_self]

end ProbabilityTheory
