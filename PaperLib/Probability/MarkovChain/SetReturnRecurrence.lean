/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FosterDrift
public import TauCeti.Probability.MarkovChain.Period

import PaperLib.Probability.MarkovChain.PositiveRecurrence
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Finite Mean Set-Return Time Criterion and Convergence to Equilibrium

Asmussen's finite mean set-return time criterion for positive recurrence of discrete-time
homogeneous Markov chains on countable state spaces, together with uniqueness of the stationary
probability distribution and setwise convergence to equilibrium in the aperiodic regime. All
results are proved under standard Lean axioms.

Given an irreducible Markov kernel `κ : Kernel S S` on a measurable space `S` with measurable
singletons and a finite nonempty subset `A ⊆ S` such that `κ.meanSetReturnTime A a < ∞` for all
`a ∈ A`, the induced first-return kernel `κ.firstReturnKernel` on `A` is an irreducible Markov
kernel on a finite nonempty state space, hence possesses a unique stationary probability measure
`ν`. Lifting `ν` via the set excursion occupation measures `κ.excursionSetMeasure A a` produces a
finite nonzero `κ`-invariant measure `μ` (`μ A = 1`), establishing positive recurrence of every
state `x₀ : S`, uniqueness of the stationary probability measure `π`, and convergence
`(κ ^ t) x B → π B` for every `x : S` and measurable `B ⊆ S` whenever `κ` is aperiodic.

## Main definitions

* `ProbabilityTheory.Kernel.lazyReflectedNatWalk`: the lazy reflected nearest-neighbor random walk
  on `ℕ` with upward step probability `p : unitInterval`.

## Main results

* `ProbabilityTheory.Kernel.isPositiveRecurrent_of_meanSetReturnTime_lt_top`: positive recurrence
  of every state from finite expected return times to a finite nonempty set `A`.
* `ProbabilityTheory.Kernel.existsUnique_invariant_probabilityMeasure_of_meanSetReturnTime_lt_top`:
  existence and uniqueness of the stationary probability measure under finite set-return times.
* `ProbabilityTheory.Kernel.tendsto_pow_apply_of_meanSetReturnTime_lt_top`: setwise convergence
  `(κ ^ t) x B → π B` for irreducible aperiodic chains with finite mean set-return times.
* `Kernel.isIrreducible_lazyReflectedNatWalk`, `Kernel.isAperiodic_lazyReflectedNatWalk`,
  `Kernel.meanSetReturnTime_lazyReflectedNatWalk_lt_top`,
  `Kernel.exists_infinite_isPositiveRecurrent_tendsto_of_meanSetReturnTime_lt_top`:
  concrete non-degenerate infinite-state witness on `ℕ`.

## References

* Søren Asmussen, *Applied Probability and Queues*, 2nd ed., Springer, New York, 2003,
  Chapter I, doi:10.1007/b97236.
* Sean P. Meyn and Richard L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed.,
  Cambridge University Press, 2009, Chapter 11, doi:10.1017/CBO9780511626630.
* James R. Norris, *Markov Chains*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511810633.
* Richard L. Tweedie, *Criteria for classifying general Markov chains*, Advances in Applied
  Probability 8 (1976), 737–771, doi:10.2307/1425932.
* Mark Kac, *On the notion of recurrence in discrete stochastic processes*, Bulletin of the
  American Mathematical Society 53 (1947), 1002–1010, doi:10.1090/s0002-9904-1947-08927-8.
* Rami Atar, Isaac Keslassy, Gal Mendelson, Ariel Orda, Shay Vargaftik, *On the Persistent-Idle
  Load Distribution Policy Under Batch Arrivals and Random Service Capacity*, arXiv:2103.12140
  (2021) (source licensed under CC BY 4.0).

## Tags

Markov chain, positive recurrence, set return time, stationary distribution,
convergence to equilibrium
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Asmussen's finite mean set-return time criterion -/

section SetReturnCriterion

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Asmussen's finite mean set-return time criterion for positive recurrence.** Let `κ` be an
irreducible Markov kernel on a measurable space `S` with measurable singletons, and let `A ⊆ S`
be a finite nonempty subset such that the expected first positive return time
`κ.meanSetReturnTime A a` is finite for every `a ∈ A`. Then every state `x₀ : S` is positive
recurrent for `κ`. -/
theorem isPositiveRecurrent_of_meanSetReturnTime_lt_top (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite) (hAne : A.Nonempty)
    (hret : ∀ a ∈ A, κ.meanSetReturnTime A a < ∞) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  classical
  -- Step 1: Build the finite irreducible first-return Markov kernel on `A` and its stationary law.
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hA_meas : MeasurableSet A := hA.countable.measurableSet
  have hret_ae (a : S) (ha : a ∈ A) : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ,
      Function.hittingAfter ω A 1 ≠ ⊤ :=
    ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top κ hA_meas (hret a ha).ne
  have : Finite A := hA.to_subtype
  have : Nonempty A := hAne.to_subtype
  have : Fintype A := Fintype.ofFinite A
  let K : Kernel A A := κ.firstReturnKernel hA.countable
  have : IsMarkovKernel K := isMarkovKernel_firstReturnKernel κ hA.countable hret_ae
  have : K.IsIrreducible Measure.count := isIrreducible_firstReturnKernel κ hA.countable
  obtain ⟨ν, ⟨hν_prob, hν_inv⟩, -⟩ := existsUnique_invariant_probability K
  have : IsProbabilityMeasure ν := hν_prob
  -- Step 2: Lift `ν` via set excursion occupation measures to a finite nonzero measure `μ` on `S`.
  let μ : Measure S := Measure.sum fun a : A ↦ ν {a} • κ.excursionSetMeasure A a.val
  have hμ_apply {C : Set S} (hC : MeasurableSet C) :
      μ C = ∑ a : A, ν {a} * κ.excursionSetMeasure A a.val C := by
    rw [Measure.sum_apply _ hC, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_apply MeasurableSet.univ]
    refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
    rw [excursionSetMeasure_univ κ hA_meas a.val]
    exact ENNReal.mul_lt_top (measure_lt_top ν {a}) (hret a.val a.property)⟩
  have hμ_A : μ A = 1 := by
    rw [hμ_apply hA_meas]
    simp_rw [excursionSetMeasure_apply_self κ hA_meas (Subtype.coe_prop _), mul_one]
    rw [show (∑ a : A, ν {a}) = ν Set.univ by rw [← Finset.coe_univ, ← sum_measure_singleton],
      measure_univ]
  -- Step 3: Verify `κ`-invariance of `μ` by telescoping the excursion identity against `ν`.
  have hμ_inv : κ.Invariant μ := by
    rw [Invariant]
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hy := measurableSet_singleton y
    have hbind :
        (κ ∘ₘ μ) {y} = ∑ a : A, ν {a} * (κ ∘ₘ κ.excursionSetMeasure A a.val) {y} := by
      rw [Measure.bind_apply hy κ.aemeasurable, lintegral_sum_measure, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hy κ.aemeasurable]
    let νS : ℝ≥0∞ := ∑ a : A, ν {a} * Measure.dirac a.val {y}
    have hνS_eq : νS = ∑ a : A, ν {a} * κ.firstReturnMeasure A a.val {y} := by
      by_cases hyA : y ∈ A
      · have hi := (invariant_iff_singleton.mp hν_inv) ⟨y, hyA⟩
        rw [tsum_fintype] at hi
        simp only [K, firstReturnKernel_apply_singleton] at hi
        rw [hi]
        refine (Finset.sum_eq_single ⟨y, hyA⟩ (fun a _ hne ↦ ?_) (by simp)).trans (by simp)
        have hne' : a.val ≠ y := mt (fun h ↦ Subtype.ext h) hne
        simp [Measure.dirac_apply' _ hy, hne']
      · have h0 (a : A) : κ.firstReturnMeasure A a.val {y} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hyA)
            (firstReturnMeasure_compl κ hA_meas a.val)
        have h1 (a : A) : a.val ≠ y := fun h ↦ hyA (h ▸ a.property)
        simp [νS, h0, Measure.dirac_apply' _ hy, h1]
    have htele : νS + (κ ∘ₘ μ) {y} = νS + μ {y} := by
      rw [hbind, hμ_apply hy]
      conv_rhs => rw [hνS_eq]
      simp only [νS, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (ν {a} * ·) <| by
        simpa only [add_apply] using congrArg (fun m : Measure S ↦ m {y})
          (dirac_add_comp_excursionSetMeasure_eq κ hA_meas (hret_ae a.val a.property))
    exact (ENNReal.add_right_inj (ENNReal.sum_lt_top.mpr fun a _ ↦
      ENNReal.mul_lt_top (measure_lt_top ν {a}) (measure_lt_top _ _)).ne).mp htele
  -- Step 4: Normalize `μ` to an invariant probability measure and apply Kac's theorem.
  have hμ_ne : μ Set.univ ≠ 0 := fun h0 ↦ by
    have hle : μ A ≤ 0 := h0 ▸ measure_mono (Set.subset_univ A)
    simp [hμ_A] at hle
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne (measure_ne_top μ Set.univ)]⟩
  exact (show κ.Invariant ((μ Set.univ)⁻¹ • μ) by
    rw [Invariant, Measure.comp_smul, hμ_inv.def]).isPositiveRecurrent x₀

/-- **Existence and uniqueness of the stationary probability measure via finite set-return times.**
For an irreducible Markov kernel `κ` admitting a finite nonempty subset `A ⊆ S` with finite
expected return times `κ.meanSetReturnTime A a < ∞` for all `a ∈ A`, there exists a unique
`κ`-invariant probability measure on `S`. -/
theorem existsUnique_invariant_probabilityMeasure_of_meanSetReturnTime_lt_top (κ : Kernel S S)
    [IsMarkovKernel κ] [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite)
    (hAne : A.Nonempty) (hret : ∀ a ∈ A, κ.meanSetReturnTime A a < ∞) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π :=
  let ⟨a, haA⟩ := hAne
  (isPositiveRecurrent_of_meanSetReturnTime_lt_top κ A hA ⟨a, haA⟩ hret a)
    |>.existsUnique_invariant_probability

/-- **Convergence to equilibrium via finite set-return times.** Let `κ` be an irreducible,
aperiodic Markov kernel on a measurable space `S` with measurable singletons, admitting a finite
nonempty subset `A ⊆ S` with finite expected return times `κ.meanSetReturnTime A a < ∞` for all
`a ∈ A`, and let `π` be an invariant probability measure for `κ`. Then for every starting state
`x : S` and measurable set `B ⊆ S`, `(κ ^ t) x B → π B` in `ℝ≥0∞` as `t → ∞`. -/
theorem tendsto_pow_apply_of_meanSetReturnTime_lt_top (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (haper : κ.IsAperiodic) (A : Set S) (hA : A.Finite)
    (hAne : A.Nonempty) (hret : ∀ a ∈ A, κ.meanSetReturnTime A a < ∞)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (x : S)
    {B : Set S} (hB : MeasurableSet B) :
    Filter.Tendsto (fun t : ℕ ↦ (κ ^ t) x B) Filter.atTop (nhds (π B)) := by
  obtain ⟨a, haA⟩ := hAne
  have ha : κ.IsPositiveRecurrent a :=
    isPositiveRecurrent_of_meanSetReturnTime_lt_top κ A hA ⟨a, haA⟩ hret a
  set π₀ : Measure S := (κ.meanReturnTime a)⁻¹ • κ.cycleOccupation a
  have hπ_eq : π = π₀ := hπ.eq_inv_meanReturnTime_smul_cycleOccupation a
  rw [hπ_eq]
  have hπ' : κ.Invariant π₀ := ha.invariant_inv_meanReturnTime_smul_cycleOccupation
  have : IsProbabilityMeasure π₀ :=
    ha.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
  have htv : Filter.Tendsto (fun t : ℕ ↦ tvDist ((κ ^ t : Kernel S S) ∘ₘ Measure.dirac x) π₀)
      Filter.atTop (nhds 0) :=
    hπ'.tendsto_tvDist_pow_comp haper (Measure.dirac x)
  have habs : Filter.Tendsto (fun t : ℕ ↦ |((κ ^ t) x).real B - π₀.real B|)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv
      (fun _ ↦ abs_nonneg _) fun t ↦ by
        simpa only [Measure.dirac_bind (κ ^ t).measurable] using
          abs_measureReal_sub_le_tvDist (μ := (κ ^ t) x) (ν := π₀) hB
  have hreal : Filter.Tendsto (fun t : ℕ ↦ ((κ ^ t) x B).toReal) Filter.atTop
      (nhds (π₀ B).toReal) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs, Measure.real_def]
      using habs)
  exact (ENNReal.tendsto_toReal_iff (fun t ↦ measure_ne_top ((κ ^ t) x) B)
    (measure_ne_top π₀ B)).mp hreal

end SetReturnCriterion

/-! ### 2. Concrete non-degenerate infinite-state witness on `ℕ` -/

section Witnesses

/-- The **lazy reflected nearest-neighbor walk on `ℕ`** with upward step probability
`p : unitInterval`: `0 ↦ (1 - p) δ₀ + p δ₁` and `n + 1 ↦ p δ_{n+2} + (1 - p) δ_n`. -/
@[expose] noncomputable def lazyReflectedNatWalk (p : unitInterval) : Kernel ℕ ℕ where
  toFun
    | 0 => ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac 0 +
        ENNReal.ofReal (p : ℝ) • Measure.dirac 1
    | n + 1 => ENNReal.ofReal (p : ℝ) • Measure.dirac (n + 2) +
        ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac n
  measurable' := measurable_of_countable _

/-- Definitional expansion of `ProbabilityTheory.Kernel.lazyReflectedNatWalk`. -/
theorem lazyReflectedNatWalk_def (p : unitInterval) :
    lazyReflectedNatWalk p = Kernel.mk
      (fun x ↦ match x with
        | 0 => ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac 0 +
            ENNReal.ofReal (p : ℝ) • Measure.dirac 1
        | n + 1 => ENNReal.ofReal (p : ℝ) • Measure.dirac (n + 2) +
            ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac n)
      (measurable_of_countable _) := rfl

/-- From `0`, `lazyReflectedNatWalk p` stays at `0` with probability `1 - p` and jumps to `1`
with probability `p`. -/
@[simp, grind =]
theorem lazyReflectedNatWalk_zero (p : unitInterval) :
    lazyReflectedNatWalk p 0 = ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac 0 +
      ENNReal.ofReal (p : ℝ) • Measure.dirac 1 := rfl

/-- From `n + 1`, `lazyReflectedNatWalk p` jumps to `n + 2` with probability `p` and to `n`
with probability `1 - p`. -/
@[simp, grind =]
theorem lazyReflectedNatWalk_succ (p : unitInterval) (n : ℕ) :
    lazyReflectedNatWalk p (n + 1) = ENNReal.ofReal (p : ℝ) • Measure.dirac (n + 2) +
      ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac n := rfl

/-- `lazyReflectedNatWalk p` is a Markov kernel for every `p : unitInterval`. -/
instance instIsMarkovKernelLazyReflectedNatWalk (p : unitInterval) :
    IsMarkovKernel (lazyReflectedNatWalk p) :=
  ⟨fun n ↦ ⟨by
    cases n with
    | zero =>
      simp only [lazyReflectedNatWalk_zero, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add
          (sub_nonneg.mpr p.property.2) p.property.1, sub_add_cancel, ENNReal.ofReal_one]
    | succ n =>
      simp only [lazyReflectedNatWalk_succ, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add p.property.1
          (sub_nonneg.mpr p.property.2), add_sub_cancel, ENNReal.ofReal_one]⟩⟩

/-- For `0 < (p : ℝ) < 1`, `lazyReflectedNatWalk p` is irreducible on `ℕ`. -/
theorem isIrreducible_lazyReflectedNatWalk (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : (lazyReflectedNatWalk p).IsIrreducible Measure.count := by
  rw [isIrreducible_count_iff_forall_reaches]
  have hup (n : ℕ) : (lazyReflectedNatWalk p).Reaches n (n + 1) := reaches_of_pos <| by
    cases n with
    | zero =>
      rw [lazyReflectedNatWalk_zero, add_apply]
      exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr hp0]) le_add_self
    | succ n =>
      rw [lazyReflectedNatWalk_succ, add_apply]
      exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr hp0]) le_self_add
  have hdown (n : ℕ) : (lazyReflectedNatWalk p).Reaches (n + 1) n := reaches_of_pos <| by
    rw [lazyReflectedNatWalk_succ, add_apply]
    exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)]) le_add_self
  intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Reaches.refl a
    | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Reaches.refl b
    | succ k _ ih => exact (hdown k).trans ih

/-- For `0 < (p : ℝ) < 1`, `lazyReflectedNatWalk p` is aperiodic on `ℕ` because it has a positive
holding probability `1 - p > 0` at `0`. -/
theorem isAperiodic_lazyReflectedNatWalk (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : (lazyReflectedNatWalk p).IsAperiodic := by
  have := isIrreducible_lazyReflectedNatWalk p hp0 hp1
  refine (isAperiodic_iff_period_eq_one 0).mpr (period_eq_one_of_pos_apply ?_)
  rw [lazyReflectedNatWalk_zero, add_apply]
  exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)]) le_self_add

/-- For `0 < (p : ℝ) < 1 / 2`, `lazyReflectedNatWalk p` has finite expected return time to `{0}`
starting from `0`. -/
theorem meanSetReturnTime_lazyReflectedNatWalk_lt_top (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp_half : (p : ℝ) < 1 / 2) :
    (lazyReflectedNatWalk p).meanSetReturnTime {0} 0 < ∞ := by
  set ε : ℝ≥0∞ := ENNReal.ofReal (1 - 2 * (p : ℝ))
  have hε0 : 0 < ε := ENNReal.ofReal_pos.mpr (by linarith)
  have hdrift (n : ℕ) (hn : n ∉ ({0} : Set ℕ)) :
      ε + (lazyReflectedNatWalk p).transitionOp (fun k : ℕ ↦ (k : ℝ≥0∞)) n ≤ (n : ℝ≥0∞) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn : n ≠ 0)
    rw [transitionOp_apply, lazyReflectedNatWalk_succ, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      smul_eq_mul, smul_eq_mul]
    simp_rw [← ENNReal.ofReal_natCast]
    have hq : 0 ≤ (1 - (p : ℝ)) * (m : ℝ) :=
        mul_nonneg (sub_nonneg.mpr p.property.2) (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_mul p.property.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.property.2),
      ← ENNReal.ofReal_add (by positivity) hq,
      ← ENNReal.ofReal_add (by linarith) (add_nonneg (by positivity) hq)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  have hbound : (lazyReflectedNatWalk p).transitionOp (fun k : ℕ ↦ (k : ℝ≥0∞)) 0 ≠ ∞ := by
    rw [transitionOp_apply, lazyReflectedNatWalk_zero, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      smul_eq_mul, smul_eq_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)⟩
  exact meanSetReturnTime_lt_top_of_foster (lazyReflectedNatWalk p) (measurableSet_singleton 0)
    hε0 ENNReal.ofReal_ne_top Measurable.of_discrete hdrift hbound

/-- **Concrete `[Nontrivial]` infinite-state application of Asmussen's criterion:** on `ℕ`,
`lazyReflectedNatWalk (1 / 3)` is an irreducible, aperiodic Markov kernel with finite expected
return time to `{0}`, so every state is positive recurrent, a unique stationary probability
measure `π` exists, and `(κ ^ t) x B → π B` for every `x : ℕ` and measurable `B ⊆ ℕ`. -/
theorem exists_infinite_isPositiveRecurrent_tendsto_of_meanSetReturnTime_lt_top :
    Infinite ℕ ∧ Nontrivial ℕ ∧
      let κ := lazyReflectedNatWalk ⟨1 / 3, by constructor <;> norm_num⟩
      (∀ n : ℕ, κ.IsPositiveRecurrent n) ∧
      (∃! π : Measure ℕ, IsProbabilityMeasure π ∧ κ.Invariant π) ∧
      ∃ π : Measure ℕ, IsProbabilityMeasure π ∧ κ.Invariant π ∧
        ∀ (x : ℕ) (B : Set ℕ), MeasurableSet B →
          Filter.Tendsto (fun t : ℕ ↦ (κ ^ t) x B) Filter.atTop (nhds (π B)) := by
  let p : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  let κ := lazyReflectedNatWalk p
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp_half : (p : ℝ) < 1 / 2 := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hirr : κ.IsIrreducible Measure.count := isIrreducible_lazyReflectedNatWalk p hp0 hp1
  have haper : κ.IsAperiodic := isAperiodic_lazyReflectedNatWalk p hp0 hp1
  have hret : ∀ a ∈ ({0} : Set ℕ), κ.meanSetReturnTime {0} a < ∞ := fun a ha ↦ by
    rw [Set.mem_singleton_iff.mp ha]
    exact meanSetReturnTime_lazyReflectedNatWalk_lt_top p hp0 hp_half
  have hpos : ∀ n : ℕ, κ.IsPositiveRecurrent n :=
    isPositiveRecurrent_of_meanSetReturnTime_lt_top κ {0} (Set.finite_singleton 0)
      (Set.singleton_nonempty 0) hret
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ :=
    existsUnique_invariant_probabilityMeasure_of_meanSetReturnTime_lt_top κ {0}
      (Set.finite_singleton 0) (Set.singleton_nonempty 0) hret
  have : IsProbabilityMeasure π := hπ_prob
  refine ⟨inferInstance, inferInstance, hpos, ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩, π, hπ_prob,
    hπ_inv, fun x B hB ↦
      tendsto_pow_apply_of_meanSetReturnTime_lt_top κ haper {0} (Set.finite_singleton 0)
        (Set.singleton_nonempty 0) hret hπ_inv x hB⟩

end Witnesses

end ProbabilityTheory.Kernel
