module

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Recurrence

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Cyclic Decomposition of Irreducible Periodic Chains and Birth–Death Stationarity

This module develops the periodic cyclic-class decomposition and restricted-class total-variation
ergodic theory for counting-measure irreducible Markov kernels, together with a complete
irreducibility, periodicity, detailed-balance, and stationarity classification for reflecting
nearest-neighbor birth–death chains on `ℕ`.

1. **Period positivity and cyclic partition**: for any Markov kernel `κ` on a space with
   measurable singletons that is irreducible with respect to `Measure.count`, every state has
   positive period `0 < κ.period x₀` (`ProbabilityTheory.Kernel.period_pos_of_isIrreducible`).
   The cyclic classes `κ.cyclicClass x₀ i` partition the state space into `κ.period x₀`
   disjoint nonempty measurable classes advancing deterministically modulo `κ.period x₀` under
   `κ` and closed under `κ ^ κ.period x₀`.
2. **Restricted `ℓ`-step ergodicity and cyclic TV convergence**: restricting `κ ^ κ.period x₀`
   to `κ.cyclicClass x₀ i` yields an irreducible aperiodic Markov kernel. Every `κ`-invariant
   probability measure `ρ` assigns equal mass `(κ.period x₀ : ℝ≥0∞)⁻¹` to each cyclic class,
   and conditioning `ρ` onto `κ.cyclicClass x₀ i` gives the `(κ ^ κ.period x₀)`-invariant
   probability `cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)` to which `(κ ^ (κ.period x₀ * n)) x`
   converges in total variation (`Invariant.tendsto_tvDist_pow_period_mul`).
3. **Reflecting birth–death chains on `ℕ`**: `reflectingBirthDeathKernel p hp0 hp` models a
   nearest-neighbor chain on `ℕ` reflecting at `0` with upward jump probabilities `p x`. When
   `0 < p x < 1` for all `x ≥ 1`, the chain is irreducible of period `2` with cyclic classes
   `{x | Even x}` and `{x | Odd x}`, admits an invariant probability measure iff
   `Summable (birthDeathWeight p)`, and has concrete positive-recurrent (`p x = 1 / (1 + x)`)
   and non-stationary (`p x = 2 / 3` for `x ≥ 1`) benchmark witnesses.

## Main declarations

* `ProbabilityTheory.Kernel.period_pos_of_isIrreducible`,
  `ProbabilityTheory.Kernel.cyclicClass`, `ProbabilityTheory.Kernel.cyclicClass_def`,
  `ProbabilityTheory.Kernel.mem_cyclicClass_iff`, `ProbabilityTheory.Kernel.cyclicClass_mod_eq`,
  `ProbabilityTheory.Kernel.measurableSet_cyclicClass`,
  `ProbabilityTheory.Kernel.mem_cyclicClass_self`, `ProbabilityTheory.Kernel.cyclicClass_nonempty`,
  `ProbabilityTheory.Kernel.exists_mem_cyclicClass`, `ProbabilityTheory.Kernel.biUnion_cyclicClass`,
  `ProbabilityTheory.Kernel.disjoint_cyclicClass`: period positivity and cyclic partition API.
* `ProbabilityTheory.Kernel.apply_cyclicClass_succ`,
  `ProbabilityTheory.Kernel.apply_cyclicClass_eq_zero`,
  `ProbabilityTheory.Kernel.pow_apply_cyclicClass_add`,
  `ProbabilityTheory.Kernel.isClosedSet_pow_period_cyclicClass`,
  `ProbabilityTheory.Kernel.isIrreducible_subtype_pow_period_cyclicClass`,
  `ProbabilityTheory.Kernel.isAperiodic_subtype_pow_period_cyclicClass`: cyclic transitions and
  restricted period-step irreducibility and aperiodicity.
* `ProbabilityTheory.Kernel.cyclicStationaryMeasure`,
  `ProbabilityTheory.Kernel.Invariant.measure_cyclicClass_eq`,
  `ProbabilityTheory.Kernel.Invariant.measure_cyclicClass_pos`,
  `ProbabilityTheory.Kernel.Invariant.tendsto_tvDist_pow_period_mul`,
  `ProbabilityTheory.Kernel.Invariant.tendsto_pow_period_mul_apply`: equal cyclic-class
  stationary masses and periodic total-variation convergence.
* `ProbabilityTheory.Kernel.reflectingBirthDeathKernel`,
  `ProbabilityTheory.Kernel.birthDeathWeight`, `ProbabilityTheory.Kernel.birthDeathMeasure`,
  `ProbabilityTheory.Kernel.birthDeathProbMeasure`,
  `ProbabilityTheory.Kernel.isIrreducible_reflectingBirthDeathKernel`,
  `ProbabilityTheory.Kernel.period_reflectingBirthDeathKernel`,
  `ProbabilityTheory.Kernel.cyclicClass_reflectingBirthDeathKernel_zero`,
  `ProbabilityTheory.Kernel.cyclicClass_reflectingBirthDeathKernel_one`,
  `ProbabilityTheory.Kernel.exists_invariant_probabilityMeasure_reflectingBirthDeathKernel_iff`,
  `ProbabilityTheory.Kernel.existsUnique_invariant_probabilityMeasure_reflectingBirthDeathKernel`:
  reflecting birth–death kernel, period-2 cyclic classes, and stationarity criterion on `ℕ`.
* `ProbabilityTheory.Kernel.witness_reflectingBirthDeath_positive`,
  `ProbabilityTheory.Kernel.witness_reflectingBirthDeath_negative`: concrete positive-recurrent
  and non-stationary benchmark witnesses on `ℕ`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  §6.6–6.7 (Lemma 6.7.1, Theorem 6.6.4, and p. 304).
* Maximilian Engel, Guillermo Olicón-Méndez, Nathalie Unger, Stefanie Winkelmann,
  *Synchronization and random attractors for reaction jump processes*, arXiv:2207.00602 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Irreducible period positivity and cyclic classes -/

section PeriodAndClasses

variable {α : Type*} [MeasurableSpace α]

/-- Every state of a Markov kernel that is irreducible with respect to counting measure on a space
with measurable singletons has strictly positive period. -/
theorem period_pos_of_isIrreducible [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] (x₀ : α) : 0 < κ.period x₀ := by
  by_cases hsub : Subsingleton α
  · have huniv : ({x₀} : Set α) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x₀
    have hpos : 0 < κ x₀ {x₀} := by rw [huniv, measure_univ]; exact zero_lt_one
    rw [period_eq_one_of_pos_apply hpos]; exact zero_lt_one
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨y, hy⟩ := exists_ne x₀
    obtain ⟨a, ha⟩ := exists_pos_pow_apply_singleton (κ := κ) x₀ y
    obtain ⟨b, hb⟩ := exists_pos_pow_apply_singleton (κ := κ) y x₀
    have ha0 : a ≠ 0 := by
      intro h0; subst h0
      rw [show (κ ^ 0 : Kernel α α) = Kernel.id from rfl, Kernel.id_apply,
        Measure.dirac_apply, Set.indicator_of_notMem (by simpa [eq_comm] using hy)] at ha
      exact lt_irrefl 0 ha
    have hmem : a + b ∈ κ.returnLengths x₀ :=
      mem_returnLengths.mpr ⟨Nat.add_pos_left (Nat.pos_of_ne_zero ha0) b, pow_add_apply_pos ha hb⟩
    refine Nat.pos_of_ne_zero fun hper ↦ ?_
    have hemp := period_eq_zero_iff.mp hper
    rw [hemp] at hmem; exact Set.notMem_empty (a + b) hmem

/-- The `i`-th **cyclic class** of a kernel `κ` relative to base state `x₀`: all states `y`
reachable from `x₀` in a number of steps congruent to `i` modulo `κ.period x₀`. -/
def cyclicClass (κ : Kernel α α) (x₀ : α) (i : ℕ) : Set α :=
  {y | ∃ n : ℕ, n % κ.period x₀ = i % κ.period x₀ ∧ 0 < (κ ^ n) x₀ {y}}

/-- Definitional unfolding of `ProbabilityTheory.Kernel.cyclicClass`. -/
theorem cyclicClass_def (κ : Kernel α α) (x₀ : α) (i : ℕ) :
    κ.cyclicClass x₀ i =
      {y | ∃ n : ℕ, n % κ.period x₀ = i % κ.period x₀ ∧ 0 < (κ ^ n) x₀ {y}} := rfl

/-- Membership characterization of `ProbabilityTheory.Kernel.cyclicClass`. -/
@[simp, grind =]
theorem mem_cyclicClass_iff (κ : Kernel α α) (x₀ y : α) (i : ℕ) :
    y ∈ κ.cyclicClass x₀ i ↔ ∃ n : ℕ, n % κ.period x₀ = i % κ.period x₀ ∧ 0 < (κ ^ n) x₀ {y} :=
  Iff.rfl

/-- Cyclic classes depend only on the residue of `i` modulo `κ.period x₀`. -/
theorem cyclicClass_eq_of_mod_eq (κ : Kernel α α) (x₀ : α) {i j : ℕ}
    (hij : i % κ.period x₀ = j % κ.period x₀) :
    κ.cyclicClass x₀ i = κ.cyclicClass x₀ j := by ext y; simp only [mem_cyclicClass_iff, hij]

/-- Reducing the cyclic index modulo `κ.period x₀` preserves the cyclic class. -/
theorem cyclicClass_mod_eq (κ : Kernel α α) (x₀ : α) (i : ℕ) :
    κ.cyclicClass x₀ (i % κ.period x₀) = κ.cyclicClass x₀ i :=
  cyclicClass_eq_of_mod_eq κ x₀ (Nat.mod_mod i (κ.period x₀))

/-- Shifting the cyclic index by `κ.period x₀` preserves the cyclic class. -/
theorem cyclicClass_add_period (κ : Kernel α α) (x₀ : α) (i : ℕ) :
    κ.cyclicClass x₀ (i + κ.period x₀) = κ.cyclicClass x₀ i :=
  cyclicClass_eq_of_mod_eq κ x₀ (Nat.add_mod_right i (κ.period x₀))

/-- The base state `x₀` belongs to its own `0`-th cyclic class. -/
theorem mem_cyclicClass_self (κ : Kernel α α) (x₀ : α) : x₀ ∈ κ.cyclicClass x₀ 0 := by
  refine (mem_cyclicClass_iff κ x₀ x₀ 0).mpr ⟨0, rfl, ?_⟩
  rw [show (κ ^ 0 : Kernel α α) = Kernel.id from rfl, Kernel.id_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton x₀)]
  exact zero_lt_one

/-- Reaching `z` from `y ∈ κ.cyclicClass x₀ i` in `r` steps with positive probability places `z` in
`κ.cyclicClass x₀ (i + r)`. -/
theorem mem_cyclicClass_of_pos_pow {κ : Kernel α α} {x₀ y z : α} {i r : ℕ}
    (hy : y ∈ κ.cyclicClass x₀ i) (hyz : 0 < (κ ^ r) y {z}) :
    z ∈ κ.cyclicClass x₀ (i + r) := by
  obtain ⟨n, hnmod, hn⟩ := (mem_cyclicClass_iff κ x₀ y i).mp hy
  refine (mem_cyclicClass_iff κ x₀ z (i + r)).mpr ⟨n + r, ?_, pow_add_apply_pos hn hyz⟩
  rw [Nat.add_mod, hnmod, ← Nat.add_mod]

/-- Every cyclic class of an s-finite kernel on a space with measurable singletons is countable. -/
theorem countable_cyclicClass [MeasurableSingletonClass α] (κ : Kernel α α) [IsSFiniteKernel κ]
    (x₀ : α) (i : ℕ) : (κ.cyclicClass x₀ i).Countable := by
  have hc : (⋃ n : ℕ, {y | 0 < (κ ^ n) x₀ {y}}).Countable :=
    Set.countable_iUnion fun n ↦ Measure.countable_meas_pos_of_disjoint_iUnion
      (fun y ↦ measurableSet_singleton y) fun _ _ h ↦ Set.disjoint_singleton.mpr h
  refine hc.mono fun y hy ↦ ?_
  obtain ⟨n, _, hn⟩ := (mem_cyclicClass_iff κ x₀ y i).mp hy
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- Every cyclic class of an s-finite kernel on a space with measurable singletons is measurable. -/
@[measurability]
theorem measurableSet_cyclicClass [MeasurableSingletonClass α] (κ : Kernel α α) [IsSFiniteKernel κ]
    (x₀ : α) (i : ℕ) : MeasurableSet (κ.cyclicClass x₀ i) :=
  (countable_cyclicClass κ x₀ i).measurableSet

end PeriodAndClasses

section CyclicPartition

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {κ : Kernel α α} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]

/-- Every cyclic class `κ.cyclicClass x₀ i` of an irreducible Markov kernel is nonempty. -/
theorem cyclicClass_nonempty (x₀ : α) (i : ℕ) : (κ.cyclicClass x₀ i).Nonempty := by
  have hcnt : Countable α := countable_of_isIrreducible_count (κ := κ)
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have hall : ∀ y : α, (κ ^ i) x₀ {y} = 0 := by
    intro y; by_contra hy0
    have hy : y ∈ κ.cyclicClass x₀ i :=
      (mem_cyclicClass_iff κ x₀ y i).mpr ⟨i, rfl, pos_iff_ne_zero.mpr hy0⟩
    rw [hne] at hy; exact Set.notMem_empty y hy
  have huniv : (κ ^ i) x₀ Set.univ = 0 :=
    (measure_null_iff_singleton (Set.to_countable Set.univ)).mpr fun y _ ↦ hall y
  rw [measure_univ] at huniv; exact one_ne_zero huniv

/-- Every state `y : α` belongs to `κ.cyclicClass x₀ i` for some `i < κ.period x₀`. -/
theorem exists_mem_cyclicClass (x₀ y : α) : ∃ i < κ.period x₀, y ∈ κ.cyclicClass x₀ i := by
  have hd : 0 < κ.period x₀ := κ.period_pos_of_isIrreducible x₀
  obtain ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) x₀ y
  exact ⟨n % κ.period x₀, Nat.mod_lt n hd,
    (mem_cyclicClass_iff κ x₀ y _).mpr ⟨n, (Nat.mod_mod n (κ.period x₀)).symm, hn⟩⟩

/-- The cyclic classes indexed by `i < κ.period x₀` cover the entire state space. -/
theorem biUnion_cyclicClass (x₀ : α) : (⋃ i < κ.period x₀, κ.cyclicClass x₀ i) = Set.univ := by
  ext y; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
  exact exists_mem_cyclicClass x₀ y

omit [MeasurableSingletonClass α] [IsMarkovKernel κ] in
private lemma period_dvd_of_pos_pow_self (κ : Kernel α α) {x₀ : α} {m : ℕ}
    (hm : 0 < (κ ^ m) x₀ {x₀}) : κ.period x₀ ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact dvd_zero _
  · exact period_dvd_of_mem_returnLengths (mem_returnLengths.mpr ⟨hm_pos, hm⟩)

omit [MeasurableSingletonClass α] [IsMarkovKernel κ] in
/-- Cyclic classes with distinct residues modulo `κ.period x₀` are disjoint. -/
theorem disjoint_cyclicClass {x₀ : α} {i j : ℕ}
    (hij : i % κ.period x₀ ≠ j % κ.period x₀) :
    Disjoint (κ.cyclicClass x₀ i) (κ.cyclicClass x₀ j) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  obtain ⟨n₁, hn₁_mod, hn₁⟩ := (mem_cyclicClass_iff κ x₀ y i).mp hyi
  obtain ⟨n₂, hn₂_mod, hn₂⟩ := (mem_cyclicClass_iff κ x₀ y j).mp hyj
  obtain ⟨m, hm⟩ := exists_pos_pow_apply_singleton (κ := κ) y x₀
  have hd₁ : κ.period x₀ ∣ n₁ + m := period_dvd_of_pos_pow_self κ (pow_add_apply_pos hn₁ hm)
  have hd₂ : κ.period x₀ ∣ n₂ + m := period_dvd_of_pos_pow_self κ (pow_add_apply_pos hn₂ hm)
  have hmod_add : (n₁ + m) % κ.period x₀ = (n₂ + m) % κ.period x₀ := by
    rw [Nat.dvd_iff_mod_eq_zero.mp hd₁, Nat.dvd_iff_mod_eq_zero.mp hd₂]
  have hn_eq : n₁ % κ.period x₀ = n₂ % κ.period x₀ := Nat.ModEq.add_right_cancel' m hmod_add
  exact hij (hn₁_mod.symm.trans (hn_eq.trans hn₂_mod))

omit [MeasurableSingletonClass α] [IsMarkovKernel κ] in
/-- Any positive-probability `r`-step transition from `x ∈ κ.cyclicClass x₀ i` to
`y ∈ κ.cyclicClass x₀ j` satisfies `(i + r) % κ.period x₀ = j % κ.period x₀`. -/
theorem mod_eq_of_mem_cyclicClass_of_pos_pow {x₀ x y : α} {i j r : ℕ}
    (hx : x ∈ κ.cyclicClass x₀ i) (hy : y ∈ κ.cyclicClass x₀ j)
    (hxy : 0 < (κ ^ r) x {y}) :
    (i + r) % κ.period x₀ = j % κ.period x₀ := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_cyclicClass hne) (mem_cyclicClass_of_pos_pow hx hxy) hy

omit [MeasurableSingletonClass α] [IsMarkovKernel κ] in
/-- Re-basing cyclic classes at `x₁ ∈ κ.cyclicClass x₀ k` shifts indices by `k`. -/
theorem cyclicClass_basepoint_eq {x₀ x₁ : α} {k : ℕ} (hx₁ : x₁ ∈ κ.cyclicClass x₀ k) (j : ℕ) :
    κ.cyclicClass x₁ j = κ.cyclicClass x₀ (k + j) := by
  have hper : κ.period x₁ = κ.period x₀ := period_eq_period x₁ x₀
  ext y
  constructor
  · intro hy
    obtain ⟨n, hnmod, hn⟩ := (mem_cyclicClass_iff κ x₁ y j).mp hy
    rw [hper] at hnmod
    have hy0 : y ∈ κ.cyclicClass x₀ (k + n) := mem_cyclicClass_of_pos_pow hx₁ hn
    have hmod : (k + n) % κ.period x₀ = (k + j) % κ.period x₀ := by
      rw [Nat.add_mod, hnmod, ← Nat.add_mod]
    rwa [cyclicClass_eq_of_mod_eq κ x₀ hmod] at hy0
  · intro hy
    obtain ⟨m, hm⟩ := exists_pos_pow_apply_singleton (κ := κ) x₁ y
    refine (mem_cyclicClass_iff κ x₁ y j).mpr ⟨m, ?_, hm⟩
    rw [hper]
    exact Nat.ModEq.add_left_cancel' k (mod_eq_of_mem_cyclicClass_of_pos_pow hx₁ hy hm)

end CyclicPartition

/-! ### 2. Cyclic dynamics, restricted period-step kernel, and TV convergence -/

section CyclicDynamics

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {κ : Kernel α α} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]

/-- From any state `y ∈ κ.cyclicClass x₀ i`, the `r`-step transition kernel assigns probability `1`
to `κ.cyclicClass x₀ (i + r)`. -/
theorem pow_apply_cyclicClass_add {x₀ y : α} {i r : ℕ} (hy : y ∈ κ.cyclicClass x₀ i) :
    (κ ^ r) y (κ.cyclicClass x₀ (i + r)) = 1 := by
  have hcnt : Countable α := countable_of_isIrreducible_count (κ := κ)
  rw [← prob_compl_eq_zero_iff (κ.measurableSet_cyclicClass x₀ (i + r))]
  refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun z hz ↦ ?_
  by_contra hz0
  exact hz (mem_cyclicClass_of_pos_pow hy (pos_iff_ne_zero.mpr hz0))

/-- From `y ∈ κ.cyclicClass x₀ i`, a single step enters `κ.cyclicClass x₀ (i + 1)` almost surely. -/
theorem apply_cyclicClass_succ {x₀ y : α} {i : ℕ} (hy : y ∈ κ.cyclicClass x₀ i) :
    κ y (κ.cyclicClass x₀ (i + 1)) = 1 := by
  simpa only [pow_one] using pow_apply_cyclicClass_add (r := 1) hy

/-- From `y ∈ κ.cyclicClass x₀ i`, a single step assigns probability `0` to every cyclic class
with residue distinct from `(i + 1) % κ.period x₀`. -/
theorem apply_cyclicClass_eq_zero {x₀ y : α} {i j : ℕ} (hy : y ∈ κ.cyclicClass x₀ i)
    (hij : j % κ.period x₀ ≠ (i + 1) % κ.period x₀) :
    κ y (κ.cyclicClass x₀ j) = 0 := by
  have hcompl : κ y (κ.cyclicClass x₀ (i + 1))ᶜ = 0 :=
    (prob_compl_eq_zero_iff (κ.measurableSet_cyclicClass x₀ (i + 1))).mpr
      (apply_cyclicClass_succ hy)
  exact measure_mono_null (disjoint_cyclicClass hij).subset_compl_right hcompl

/-- Each cyclic class `κ.cyclicClass x₀ i` is closed under `κ ^ κ.period x₀`. -/
theorem isClosedSet_pow_period_cyclicClass (x₀ : α) (i : ℕ) :
    (κ ^ κ.period x₀).IsClosedSet (κ.cyclicClass x₀ i) := by
  rw [isClosedSet_iff_forall_apply_eq_one (κ.measurableSet_cyclicClass x₀ i)]
  intro y hy
  have h := pow_apply_cyclicClass_add (r := κ.period x₀) hy
  rwa [cyclicClass_add_period] at h

/-- Restricting `κ ^ κ.period x₀` to a cyclic class yields a Markov kernel. -/
theorem isMarkovKernel_subtype_pow_period_cyclicClass (x₀ : α) (i : ℕ) :
    IsMarkovKernel ((κ ^ κ.period x₀).subtype (κ.measurableSet_cyclicClass x₀ i)) :=
  (isMarkovKernel_subtype_iff_isClosedSet (κ.measurableSet_cyclicClass x₀ i)).mpr
    (isClosedSet_pow_period_cyclicClass x₀ i)

/-- Restricting `κ ^ κ.period x₀` to a cyclic class `κ.cyclicClass x₀ i` yields an irreducible
kernel with respect to counting measure. -/
theorem isIrreducible_subtype_pow_period_cyclicClass (x₀ : α) (i : ℕ) :
    IsIrreducible Measure.count
      ((κ ^ κ.period x₀).subtype (κ.measurableSet_cyclicClass x₀ i)) := by
  rw [isIrreducible_count_iff_forall_reaches]
  intro y z
  obtain ⟨n₁, hn₁_mod, hn₁⟩ := (mem_cyclicClass_iff κ x₀ y.val i).mp y.property
  obtain ⟨n₂, hn₂_mod, hn₂⟩ := (mem_cyclicClass_iff κ x₀ z.val i).mp z.property
  obtain ⟨a, ha⟩ := exists_pos_pow_apply_singleton (κ := κ) y.val x₀
  have hd₁ : κ.period x₀ ∣ n₁ + a := period_dvd_of_pos_pow_self κ (pow_add_apply_pos hn₁ ha)
  have hd₂ : κ.period x₀ ∣ a + n₂ := by
    refine Nat.dvd_of_mod_eq_zero ?_
    calc (a + n₂) % κ.period x₀ = (a + n₁) % κ.period x₀ := by
          rw [Nat.add_mod, hn₂_mod, ← hn₁_mod, ← Nat.add_mod]
      _ = (n₁ + a) % κ.period x₀ := by rw [Nat.add_comm]
      _ = 0 := Nat.dvd_iff_mod_eq_zero.mp hd₁
  obtain ⟨k, hk⟩ := hd₂
  refine (reaches_def y z).mpr ⟨k, ?_⟩
  rw [subtype_pow_apply _ (κ.measurableSet_cyclicClass x₀ i)
    (isClosedSet_pow_period_cyclicClass x₀ i), Set.image_singleton, ← pow_mul, ← hk]
  exact pow_add_apply_pos ha hn₂

/-- Restricting `κ ^ κ.period x₀` to a cyclic class `κ.cyclicClass x₀ i` yields an aperiodic
kernel. -/
theorem isAperiodic_subtype_pow_period_cyclicClass (x₀ : α) (i : ℕ) :
    ((κ ^ κ.period x₀).subtype (κ.measurableSet_cyclicClass x₀ i)).IsAperiodic := by
  rw [isAperiodic_iff]
  intro y
  have hper : κ.period y.val = κ.period x₀ := period_eq_period y.val x₀
  have hev := eventually_pos_pow_period_mul_apply_singleton κ y.val
  rw [hper, eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let m : ℕ := max K 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hm_mem :
      m ∈ ((κ ^ κ.period x₀).subtype (κ.measurableSet_cyclicClass x₀ i)).returnLengths y := by
    rw [returnLengths_subtype (κ.measurableSet_cyclicClass x₀ i)
      (isClosedSet_pow_period_cyclicClass x₀ i) y, mem_returnLengths, ← pow_mul]
    exact ⟨hm_pos, hK m (le_max_left K 1)⟩
  have hm1_mem : m + 1 ∈ ((κ ^ κ.period x₀).subtype
      (κ.measurableSet_cyclicClass x₀ i)).returnLengths y := by
    rw [returnLengths_subtype (κ.measurableSet_cyclicClass x₀ i)
      (isClosedSet_pow_period_cyclicClass x₀ i) y, mem_returnLengths, ← pow_mul]
    exact ⟨Nat.succ_pos m, hK (m + 1) (le_trans (le_max_left K 1) (Nat.le_succ m))⟩
  have h1 := period_dvd_of_mem_returnLengths hm_mem
  have h2 := period_dvd_of_mem_returnLengths hm1_mem
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

/-- Any two states in the same cyclic class `κ.cyclicClass x₀ i` have positive transition mass
at every sufficiently large multiple of `κ.period x₀`. -/
theorem eventually_pos_pow_period_mul_apply_singleton_of_mem {x₀ x y : α} {i : ℕ}
    (hx : x ∈ κ.cyclicClass x₀ i) (hy : y ∈ κ.cyclicClass x₀ i) :
    ∀ᶠ n in atTop, 0 < (κ ^ (κ.period x₀ * n)) x {y} := by
  have hirr := isIrreducible_subtype_pow_period_cyclicClass (κ := κ) x₀ i
  have haper := isAperiodic_subtype_pow_period_cyclicClass (κ := κ) x₀ i
  filter_upwards [haper.eventually_pos_pow_apply_singleton ⟨x, hx⟩ ⟨y, hy⟩] with n hn
  rwa [subtype_pow_apply _ (κ.measurableSet_cyclicClass x₀ i)
    (isClosedSet_pow_period_cyclicClass x₀ i), Set.image_singleton, ← pow_mul] at hn

end CyclicDynamics

section CyclicStationaryAndMixing

/-- Conditional stationary measure obtained by restricting `ρ` to a set `W` and normalizing by
`(ρ W)⁻¹`. -/
noncomputable def cyclicStationaryMeasure {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) (W : Set α) : Measure α := (ρ W)⁻¹ • ρ.restrict W

/-- Definitional unfolding of `ProbabilityTheory.Kernel.cyclicStationaryMeasure`. -/
theorem cyclicStationaryMeasure_def {α : Type*} [MeasurableSpace α] (ρ : Measure α) (W : Set α) :
    cyclicStationaryMeasure ρ W = (ρ W)⁻¹ • ρ.restrict W := rfl

/-- Evaluation of `ProbabilityTheory.Kernel.cyclicStationaryMeasure` on any set `A`. -/
@[simp, grind =]
theorem cyclicStationaryMeasure_apply {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) (W A : Set α) :
    cyclicStationaryMeasure ρ W A = (ρ W)⁻¹ * ρ.restrict W A := by
  rw [cyclicStationaryMeasure_def, smul_apply, smul_eq_mul]

/-- Evaluation of `ProbabilityTheory.Kernel.cyclicStationaryMeasure` on a measurable set `A`. -/
theorem cyclicStationaryMeasure_apply_of_measurable {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) (W : Set α) {A : Set α} (hA : MeasurableSet A) :
    cyclicStationaryMeasure ρ W A = (ρ W)⁻¹ * ρ (A ∩ W) := by
  rw [cyclicStationaryMeasure_apply, Measure.restrict_apply hA]

/-- When `0 < ρ W < ∞`, `cyclicStationaryMeasure ρ W` is a probability measure. -/
theorem isProbabilityMeasure_cyclicStationaryMeasure {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) (W : Set α) (hpos : ρ W ≠ 0) (htop : ρ W ≠ ⊤) :
    IsProbabilityMeasure (cyclicStationaryMeasure ρ W) := by
  refine ⟨?_⟩
  rw [cyclicStationaryMeasure_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel hpos htop

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {κ : Kernel α α} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]

/-- A `κ`-invariant measure assigns equal mass to adjacent cyclic classes. -/
theorem Invariant.measure_cyclicClass_succ {ρ : Measure α} (hρ : κ.Invariant ρ)
    (x₀ : α) (i : ℕ) :
    ρ (κ.cyclicClass x₀ (i + 1)) = ρ (κ.cyclicClass x₀ i) := by
  have hind : (fun x ↦ κ x (κ.cyclicClass x₀ (i + 1))) =
      (κ.cyclicClass x₀ i).indicator 1 := by
    funext x
    by_cases hx : x ∈ κ.cyclicClass x₀ i
    · rw [Set.indicator_of_mem hx, Pi.one_apply, apply_cyclicClass_succ hx]
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨j, _, hxj⟩ := exists_mem_cyclicClass (κ := κ) x₀ x
      have hj_ne : j % κ.period x₀ ≠ i % κ.period x₀ := fun heq ↦
        hx ((cyclicClass_eq_of_mod_eq κ x₀ heq) ▸ hxj)
      have hj_succ : (j + 1) % κ.period x₀ ≠ (i + 1) % κ.period x₀ := fun heq ↦
        hj_ne (Nat.ModEq.add_right_cancel' 1 heq)
      exact apply_cyclicClass_eq_zero hxj hj_succ.symm
  calc ρ (κ.cyclicClass x₀ (i + 1))
      = (κ ∘ₘ ρ) (κ.cyclicClass x₀ (i + 1)) := by rw [hρ.def]
    _ = ∫⁻ x, κ x (κ.cyclicClass x₀ (i + 1)) ∂ρ :=
        Measure.bind_apply (κ.measurableSet_cyclicClass x₀ (i + 1)) κ.aemeasurable
    _ = ∫⁻ x, (κ.cyclicClass x₀ i).indicator 1 x ∂ρ := by rw [hind]
    _ = ρ (κ.cyclicClass x₀ i) := lintegral_indicator_one (κ.measurableSet_cyclicClass x₀ i)

/-- Every `κ`-invariant probability measure assigns mass `(κ.period x₀ : ℝ≥0∞)⁻¹` to each cyclic
class `κ.cyclicClass x₀ i`. -/
theorem Invariant.measure_cyclicClass_eq {ρ : Measure α} [IsProbabilityMeasure ρ]
    (hρ : κ.Invariant ρ) (x₀ : α) (i : ℕ) :
    ρ (κ.cyclicClass x₀ i) = (κ.period x₀ : ℝ≥0∞)⁻¹ := by
  have hconst : ∀ j : ℕ, ρ (κ.cyclicClass x₀ j) = ρ (κ.cyclicClass x₀ 0) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [hρ.measure_cyclicClass_succ x₀ j, ih]
  have hsum : ρ (κ.cyclicClass x₀ 0) * (κ.period x₀ : ℝ≥0∞) = 1 := by
    have hdisj : Set.Pairwise (Finset.range (κ.period x₀) : Set ℕ) fun a b ↦
        Disjoint (κ.cyclicClass x₀ a) (κ.cyclicClass x₀ b) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      refine disjoint_cyclicClass ?_
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      exact hab
    have hbi : (⋃ j ∈ Finset.range (κ.period x₀), κ.cyclicClass x₀ j) = Set.univ := by
      simpa only [Finset.mem_range] using biUnion_cyclicClass (κ := κ) x₀
    calc ρ (κ.cyclicClass x₀ 0) * (κ.period x₀ : ℝ≥0∞)
        = (κ.period x₀ : ℝ≥0∞) * ρ (κ.cyclicClass x₀ 0) := mul_comm _ _
      _ = ∑ _ ∈ Finset.range (κ.period x₀), ρ (κ.cyclicClass x₀ 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range (κ.period x₀), ρ (κ.cyclicClass x₀ j) :=
          Finset.sum_congr rfl fun j _ ↦ (hconst j).symm
      _ = ρ (⋃ j ∈ Finset.range (κ.period x₀), κ.cyclicClass x₀ j) :=
          (measure_biUnion_finset hdisj (fun j _ ↦ κ.measurableSet_cyclicClass x₀ j)).symm
      _ = ρ Set.univ := by rw [hbi]
      _ = 1 := measure_univ
  rw [hconst i]
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

/-- Every cyclic class has strictly positive mass under any `κ`-invariant probability measure. -/
theorem Invariant.measure_cyclicClass_pos {ρ : Measure α} [IsProbabilityMeasure ρ]
    (hρ : κ.Invariant ρ) (x₀ : α) (i : ℕ) :
    0 < ρ (κ.cyclicClass x₀ i) := by
  rw [hρ.measure_cyclicClass_eq x₀ i]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (κ.period x₀))

/-- Conditioning a `κ`-invariant probability measure `ρ` onto a cyclic class `κ.cyclicClass x₀ i`
produces a probability measure. -/
theorem Invariant.isProbabilityMeasure_cyclicStationaryMeasure {ρ : Measure α}
    [IsProbabilityMeasure ρ] (hρ : κ.Invariant ρ) (x₀ : α) (i : ℕ) :
    IsProbabilityMeasure (cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)) :=
  ProbabilityTheory.Kernel.isProbabilityMeasure_cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)
    (hρ.measure_cyclicClass_pos x₀ i).ne' (measure_ne_top ρ _)

/-- Restricting a `κ`-invariant measure `ρ` to `κ.cyclicClass x₀ i` yields a
`(κ ^ κ.period x₀)`-invariant measure. -/
theorem Invariant.pow_period_restrict_cyclicClass {ρ : Measure α} (hρ : κ.Invariant ρ)
    (x₀ : α) (i : ℕ) :
    (κ ^ κ.period x₀).Invariant (ρ.restrict (κ.cyclicClass x₀ i)) := by
  have hcnt : Countable α := countable_of_isIrreducible_count (κ := κ)
  have hW : MeasurableSet (κ.cyclicClass x₀ i) := κ.measurableSet_cyclicClass x₀ i
  have hpow : (κ ^ κ.period x₀).Invariant ρ := hρ.pow (κ.period x₀)
  rw [invariant_iff_singleton]
  intro z
  by_cases hz : z ∈ κ.cyclicClass x₀ i
  · have hterm : ∀ y : α,
        (ρ.restrict (κ.cyclicClass x₀ i)) {y} * (κ ^ κ.period x₀) y {z} =
          ρ {y} * (κ ^ κ.period x₀) y {z} := by
      intro y
      by_cases hy : y ∈ κ.cyclicClass x₀ i
      · rw [Measure.restrict_apply (measurableSet_singleton y), Set.singleton_inter_of_mem hy]
      · obtain ⟨j, _, hyj⟩ := exists_mem_cyclicClass (κ := κ) x₀ y
        have hij : i % κ.period x₀ ≠ j % κ.period x₀ := fun heq ↦
          hy ((cyclicClass_eq_of_mod_eq κ x₀ heq) ▸ hyj)
        have hstep : (κ ^ κ.period x₀) y (κ.cyclicClass x₀ j) = 1 := by
          simpa only [cyclicClass_add_period] using
            pow_apply_cyclicClass_add (r := κ.period x₀) hyj
        have hcompl : (κ ^ κ.period x₀) y (κ.cyclicClass x₀ j)ᶜ = 0 :=
          (prob_compl_eq_zero_iff (κ.measurableSet_cyclicClass x₀ j)).mpr hstep
        have h0 : (κ ^ κ.period x₀) y {z} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr
            ((disjoint_cyclicClass hij).subset_compl_right hz)) hcompl
        rw [h0, mul_zero, mul_zero]
    simp_rw [hterm]
    rw [invariant_iff_singleton.mp hpow z, Measure.restrict_apply (measurableSet_singleton z),
      Set.singleton_inter_of_mem hz]
  · have hclosed := isClosedSet_pow_period_cyclicClass (κ := κ) x₀ i
    have hterm : ∀ y : α,
        (ρ.restrict (κ.cyclicClass x₀ i)) {y} * (κ ^ κ.period x₀) y {z} = 0 := by
      intro y
      by_cases hy : y ∈ κ.cyclicClass x₀ i
      · have h0 : (κ ^ κ.period x₀) y {z} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hz)
            ((isClosedSet_def _ _).mp hclosed y hy)
        rw [h0, mul_zero]
      · rw [Measure.restrict_apply (measurableSet_singleton y),
          Set.singleton_inter_of_notMem hy, measure_empty, zero_mul]
    simp_rw [hterm, tsum_zero]
    rw [Measure.restrict_apply (measurableSet_singleton z), Set.singleton_inter_of_notMem hz,
      measure_empty]

/-- The conditional stationary measure `cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)` is
invariant under `κ ^ κ.period x₀`. -/
theorem Invariant.pow_period_cyclicStationaryMeasure {ρ : Measure α} (hρ : κ.Invariant ρ)
    (x₀ : α) (i : ℕ) :
    (κ ^ κ.period x₀).Invariant (cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)) := by
  rw [Invariant, cyclicStationaryMeasure_def, Measure.comp_smul,
    (hρ.pow_period_restrict_cyclicClass x₀ i).def]

private lemma etvDist_map_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : β → γ} (hf : Measurable f) (μ ν : Measure β) [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  have hmap : (μ.map f) Set.univ = (ν.map f) Set.univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ, h]
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  rw [etvDist_eq_two_mul_iSup_sub hmap, etvDist_eq_two_mul_iSup_sub h]
  gcongr
  refine iSup₂_le fun A hA ↦ ?_
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact le_iSup₂ (f := fun (B : Set β) (_ : MeasurableSet B) ↦ μ B - ν B) (f ⁻¹' A) (hf hA)

private lemma tvDist_map_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : β → γ} (hf : Measurable f) (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ Set.univ = ν Set.univ) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_map_le hf μ ν h)

/-- **Periodic total-variation convergence from any law concentrated on a cyclic class.**
For any `κ`-invariant probability measure `ρ` and any initial probability measure `ν` supported on
`κ.cyclicClass x₀ i`, `(κ ^ (κ.period x₀ * n)) ∘ₘ ν` converges in total variation to
`cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)`. -/
theorem Invariant.tendsto_tvDist_pow_period_mul_comp {ρ : Measure α} [IsProbabilityMeasure ρ]
    (hρ : κ.Invariant ρ) {x₀ : α} {i : ℕ} {ν : Measure α} [IsProbabilityMeasure ν]
    (hν : ν (κ.cyclicClass x₀ i)ᶜ = 0) :
    Tendsto (fun n : ℕ ↦
      tvDist ((κ ^ (κ.period x₀ * n)) ∘ₘ ν) (cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)))
      atTop (𝓝 0) := by
  let W := κ.cyclicClass x₀ i
  have hW : MeasurableSet W := κ.measurableSet_cyclicClass x₀ i
  have hclosed : (κ ^ κ.period x₀).IsClosedSet W := isClosedSet_pow_period_cyclicClass x₀ i
  let η : Kernel W W := (κ ^ κ.period x₀).subtype hW
  have : IsMarkovKernel η := isMarkovKernel_subtype_pow_period_cyclicClass x₀ i
  have : IsIrreducible Measure.count η := isIrreducible_subtype_pow_period_cyclicClass x₀ i
  have haper : η.IsAperiodic := isAperiodic_subtype_pow_period_cyclicClass x₀ i
  let μW : Measure α := cyclicStationaryMeasure ρ W
  have : IsProbabilityMeasure μW := hρ.isProbabilityMeasure_cyclicStationaryMeasure x₀ i
  have hμW_compl : μW Wᶜ = 0 := by
    rw [cyclicStationaryMeasure_apply, Measure.restrict_apply hW.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  have hμW_inv : (κ ^ κ.period x₀).Invariant μW :=
    hρ.pow_period_cyclicStationaryMeasure x₀ i
  let πW : Measure W := μW.comap Subtype.val
  have hπW_ae : ∀ᵐ x ∂μW, x ∈ Set.range (Subtype.val : W → α) := by
    simpa only [Subtype.range_coe] using (ae_iff.mpr hμW_compl : ∀ᵐ x ∂μW, x ∈ W)
  have : IsProbabilityMeasure πW :=
    (MeasurableEmbedding.subtypeVal hW).isProbabilityMeasure_comap hπW_ae
  have hπW_inv : η.Invariant πW :=
    (invariant_comap_subtype_iff (κ ^ κ.period x₀) hW hclosed μW hμW_compl).mpr hμW_inv
  have hπW_map : πW.map Subtype.val = μW := by
    rw [map_comap_subtypeVal hW, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμW_compl)]
  let νW : Measure W := ν.comap Subtype.val
  have hνW_ae : ∀ᵐ x ∂ν, x ∈ Set.range (Subtype.val : W → α) := by
    simpa only [Subtype.range_coe] using (ae_iff.mpr hν : ∀ᵐ x ∂ν, x ∈ W)
  have : IsProbabilityMeasure νW :=
    (MeasurableEmbedding.subtypeVal hW).isProbabilityMeasure_comap hνW_ae
  have hνW_map : νW.map Subtype.val = ν := by
    rw [map_comap_subtypeVal hW, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)]
  have hlim : Tendsto (fun n : ℕ ↦ tvDist ((η ^ n : Kernel W W) ∘ₘ νW) πW) atTop (𝓝 0) :=
    hπW_inv.tendsto_tvDist_pow_comp haper νW
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hlim
  have hmap_lhs : ((η ^ n : Kernel W W) ∘ₘ νW).map Subtype.val =
      (κ ^ (κ.period x₀ * n)) ∘ₘ ν := by
    rw [Measure.map_comp _ _ measurable_subtypeVal,
      map_subtype_pow (κ ^ κ.period x₀) hW hclosed n, ← comp_deterministic_eq_comap,
      ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, hνW_map, ← pow_mul]
  calc tvDist ((κ ^ (κ.period x₀ * n)) ∘ₘ ν) μW
      = tvDist (((η ^ n : Kernel W W) ∘ₘ νW).map Subtype.val) (πW.map Subtype.val) := by
        rw [hmap_lhs, hπW_map]
    _ ≤ tvDist ((η ^ n : Kernel W W) ∘ₘ νW) πW :=
        tvDist_map_le measurable_subtypeVal _ _ (by simp)

/-- **Periodic total-variation convergence from a point in a cyclic class.**
For any `κ`-invariant probability measure `ρ` and any state `x ∈ κ.cyclicClass x₀ i`,
`(κ ^ (κ.period x₀ * n)) x` converges in total variation to
`cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)`. -/
theorem Invariant.tendsto_tvDist_pow_period_mul {ρ : Measure α} [IsProbabilityMeasure ρ]
    (hρ : κ.Invariant ρ) {x₀ x : α} {i : ℕ} (hx : x ∈ κ.cyclicClass x₀ i) :
    Tendsto (fun n : ℕ ↦
      tvDist ((κ ^ (κ.period x₀ * n)) x) (cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i)))
      atTop (𝓝 0) := by
  have hdirac : (Measure.dirac x) (κ.cyclicClass x₀ i)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (κ.measurableSet_cyclicClass x₀ i).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
  have hlim := hρ.tendsto_tvDist_pow_period_mul_comp hdirac
  simpa only [Measure.dirac_bind (κ ^ _).measurable] using hlim

/-- **Eventwise periodic convergence.** Under the hypotheses of
`Invariant.tendsto_tvDist_pow_period_mul`, for any set `A : Set α`, the real transition
probabilities `((κ ^ (κ.period x₀ * n)) x A).toReal` converge to
`(cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i) A).toReal`. -/
theorem Invariant.tendsto_pow_period_mul_apply {ρ : Measure α} [IsProbabilityMeasure ρ]
    (hρ : κ.Invariant ρ) {x₀ x : α} {i : ℕ} (hx : x ∈ κ.cyclicClass x₀ i) (A : Set α) :
    Tendsto (fun n : ℕ ↦ ((κ ^ (κ.period x₀ * n)) x A).toReal) atTop
      (𝓝 ((cyclicStationaryMeasure ρ (κ.cyclicClass x₀ i) A).toReal)) := by
  have hcnt : Countable α := countable_of_isIrreducible_count (κ := κ)
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have := hρ.isProbabilityMeasure_cyclicStationaryMeasure x₀ i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hρ.tendsto_tvDist_pow_period_mul hx)
  rw [Real.norm_eq_abs, ← Measure.real_def, ← Measure.real_def]
  exact abs_measureReal_sub_le_tvDist hA

/-- **Shifted periodic total-variation convergence.** From `x ∈ κ.cyclicClass x₀ i` and any offset
`r : ℕ`, `(κ ^ (κ.period x₀ * n + r)) x` converges in total variation to
`cyclicStationaryMeasure ρ (κ.cyclicClass x₀ (i + r))`. -/
theorem Invariant.tendsto_tvDist_pow_period_mul_add {ρ : Measure α} [IsProbabilityMeasure ρ]
    (hρ : κ.Invariant ρ) {x₀ x : α} {i : ℕ} (hx : x ∈ κ.cyclicClass x₀ i) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
      tvDist ((κ ^ (κ.period x₀ * n + r)) x)
        (cyclicStationaryMeasure ρ (κ.cyclicClass x₀ (i + r))))
      atTop (𝓝 0) := by
  have hcompl : ((κ ^ r) x) (κ.cyclicClass x₀ (i + r))ᶜ = 0 :=
    (prob_compl_eq_zero_iff (κ.measurableSet_cyclicClass x₀ (i + r))).mpr
      (pow_apply_cyclicClass_add hx)
  refine (hρ.tendsto_tvDist_pow_period_mul_comp hcompl).congr fun n ↦ ?_
  rw [pow_add, comp_apply]

end CyclicStationaryAndMixing

/-! ### 3. Reflecting birth–death chains on `ℕ` -/

section ReflectingBirthDeath

/-- One-step transition PMF on `ℕ` for a reflecting birth–death chain with upward jump
probabilities `p : ℕ → ℝ` satisfying `p 0 = 1` and `p x ∈ [0, 1]`. -/
noncomputable def reflectingBirthDeathPMF (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) : PMF ℕ :=
  ⟨fun y ↦ (if y = x + 1 then ENNReal.ofReal (p x) else 0) +
      (if x = y + 1 then ENNReal.ofReal (1 - p x) else 0), by
    cases x with
    | zero =>
      have h0 : (fun y : ℕ ↦ (if y = 0 + 1 then ENNReal.ofReal (p 0) else 0) +
          (if 0 = y + 1 then ENNReal.ofReal (1 - p 0) else 0)) =
          fun y ↦ if y = 1 then 1 else 0 := by
        funext y
        simp [hp0]
      rw [h0]
      exact hasSum_single (1 : ℕ) fun y hy ↦ ite_eq_right (fun h ↦ (hy h).elim)
    | succ k =>
      have hp_lo : 0 ≤ p (k + 1) := (hp (k + 1)).1
      have hp_hi : 0 ≤ 1 - p (k + 1) := sub_nonneg.mpr (hp (k + 1)).2
      have hsum : ENNReal.ofReal (p (k + 1)) + ENNReal.ofReal (1 - p (k + 1)) = 1 := by
        rw [← ENNReal.ofReal_add hp_lo hp_hi, add_sub_cancel, ENNReal.ofReal_one]
      have h1 : HasSum (fun y : ℕ ↦ if y = k + 2 then ENNReal.ofReal (p (k + 1)) else 0)
          (ENNReal.ofReal (p (k + 1))) :=
        hasSum_ite_eq (k + 2) (ENNReal.ofReal (p (k + 1)))
      have h2 : HasSum
          (fun y : ℕ ↦ if k + 1 = y + 1 then ENNReal.ofReal (1 - p (k + 1)) else 0)
          (ENNReal.ofReal (1 - p (k + 1))) := by
        have hiff :
            (fun y : ℕ ↦ if k + 1 = y + 1 then ENNReal.ofReal (1 - p (k + 1)) else 0) =
              fun y ↦ if y = k then ENNReal.ofReal (1 - p (k + 1)) else 0 := by
          funext y
          simp [eq_comm]
        rw [hiff]
        exact hasSum_ite_eq k (ENNReal.ofReal (1 - p (k + 1)))
      simpa only [hsum] using h1.add h2⟩

/-- Nearest-neighbor **reflecting birth–death kernel** on `ℕ`: from `0` it moves deterministically
to `1`, and from `x ≥ 1` it jumps to `x + 1` with probability `p x` and to `x - 1` with
probability `1 - p x`. -/
noncomputable def reflectingBirthDeathKernel (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) : Kernel ℕ ℕ :=
  Kernel.ofPMF (reflectingBirthDeathPMF p hp0 hp)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.reflectingBirthDeathKernel`. -/
theorem reflectingBirthDeathKernel_def (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    reflectingBirthDeathKernel p hp0 hp = Kernel.ofPMF (reflectingBirthDeathPMF p hp0 hp) := rfl

instance instIsMarkovKernelReflectingBirthDeathKernel (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (reflectingBirthDeathKernel p hp0 hp) := by
  rw [reflectingBirthDeathKernel_def]; infer_instance

/-- Singleton transition probability of `reflectingBirthDeathKernel`. -/
@[simp, grind =]
theorem reflectingBirthDeathKernel_apply_singleton (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (x y : ℕ) :
    reflectingBirthDeathKernel p hp0 hp x {y} =
      (if y = x + 1 then ENNReal.ofReal (p x) else 0) +
        (if x = y + 1 then ENNReal.ofReal (1 - p x) else 0) := by
  rw [reflectingBirthDeathKernel_def, Kernel.ofPMF_apply_singleton]; rfl

/-- From `0`, `reflectingBirthDeathKernel` moves deterministically to `1`. -/
@[simp, grind =]
theorem reflectingBirthDeathKernel_apply_zero (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    reflectingBirthDeathKernel p hp0 hp 0 = Measure.dirac 1 := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [reflectingBirthDeathKernel_apply_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases hy : y = 1
  · subst hy; simp [hp0]
  · simp [hy, eq_comm]

/-- From `x + 1`, `reflectingBirthDeathKernel` moves to `x + 2` with probability `p (x + 1)` and to
`x` with probability `1 - p (x + 1)`. -/
@[simp, grind =]
theorem reflectingBirthDeathKernel_apply_succ (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    reflectingBirthDeathKernel p hp0 hp (x + 1) =
      ENNReal.ofReal (p (x + 1)) • Measure.dirac (x + 2) +
        ENNReal.ofReal (1 - p (x + 1)) • Measure.dirac x := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [reflectingBirthDeathKernel_apply_singleton, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases hy1 : y = x + 2 <;> by_cases hy2 : y = x <;> simp [hy1, hy2] <;> omega

/-- For `x ≥ 1`, `reflectingBirthDeathKernel` moves to `x + 1` with probability `p x` and to
`x - 1` with probability `1 - p x`. -/
theorem reflectingBirthDeathKernel_apply_of_pos (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) {x : ℕ} (hx : 1 ≤ x) :
    reflectingBirthDeathKernel p hp0 hp x =
      ENNReal.ofReal (p x) • Measure.dirac (x + 1) +
        ENNReal.ofReal (1 - p x) • Measure.dirac (x - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hx); simp

/-- Forward one-step transition mass `κ x {x + 1} = ENNReal.ofReal (p x)`. -/
theorem reflectingBirthDeathKernel_apply_singleton_succ_right (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    reflectingBirthDeathKernel p hp0 hp x {x + 1} = ENNReal.ofReal (p x) := by
  rw [reflectingBirthDeathKernel_apply_singleton]; simp [show x ≠ x + 2 by omega]

/-- Backward one-step transition mass `κ (x + 1) {x} = ENNReal.ofReal (1 - p (x + 1))`. -/
theorem reflectingBirthDeathKernel_apply_singleton_succ_left (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    reflectingBirthDeathKernel p hp0 hp (x + 1) {x} = ENNReal.ofReal (1 - p (x + 1)) := by
  rw [reflectingBirthDeathKernel_apply_singleton]; simp [show x ≠ x + 2 by omega]

/-- Non-adjacent states have zero one-step transition mass under `reflectingBirthDeathKernel`. -/
theorem reflectingBirthDeathKernel_apply_singleton_eq_zero (p : ℕ → ℝ) (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) {x y : ℕ} (h1 : y ≠ x + 1) (h2 : x ≠ y + 1) :
    reflectingBirthDeathKernel p hp0 hp x {y} = 0 := by
  rw [reflectingBirthDeathKernel_apply_singleton, ite_eq_right (fun h ↦ (h1 h).elim),
    ite_eq_right (fun h ↦ (h2 h).elim), zero_add]

section BirthDeathPeriodic

variable {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
  (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1)

include hp_pos in
private lemma birthDeath_pos_up (x : ℕ) :
    0 < reflectingBirthDeathKernel p hp0 hp x {x + 1} := by
  rw [reflectingBirthDeathKernel_apply_singleton_succ_right, ENNReal.ofReal_pos]
  cases x with
  | zero => rw [hp0]; exact zero_lt_one
  | succ k => exact (hp_pos (k + 1) (Nat.succ_pos k)).1

include hp_pos in
private lemma birthDeath_pos_down (x : ℕ) :
    0 < reflectingBirthDeathKernel p hp0 hp (x + 1) {x} := by
  rw [reflectingBirthDeathKernel_apply_singleton_succ_left, ENNReal.ofReal_pos, sub_pos]
  exact (hp_pos (x + 1) (Nat.succ_pos x)).2

include hp_pos in
/-- When `0 < p x < 1` for all `x ≥ 1`, `reflectingBirthDeathKernel p hp0 hp` is irreducible with
respect to counting measure on `ℕ`. -/
theorem isIrreducible_reflectingBirthDeathKernel :
    IsIrreducible Measure.count (reflectingBirthDeathKernel p hp0 hp) := by
  rw [isIrreducible_count_iff_forall_reaches]
  have hup (x : ℕ) : (reflectingBirthDeathKernel p hp0 hp).Reaches x (x + 1) :=
    reaches_of_pos (birthDeath_pos_up hp0 hp hp_pos x)
  have hdown (x : ℕ) : (reflectingBirthDeathKernel p hp0 hp).Reaches (x + 1) x :=
    reaches_of_pos (birthDeath_pos_down hp0 hp hp_pos x)
  intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Reaches.refl a
    | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Reaches.refl b
    | succ k _ ih => exact (hdown k).trans ih

/-- Every positive-probability `n`-step transition of `reflectingBirthDeathKernel` satisfies
`y % 2 = (x + n) % 2`. -/
theorem mod_two_eq_of_pos_pow_reflectingBirthDeathKernel :
    ∀ {n x y : ℕ}, 0 < ((reflectingBirthDeathKernel p hp0 hp) ^ n) x {y} →
      y % 2 = (x + n) % 2 := by
  intro n
  induction n with
  | zero =>
    intro x y h
    rw [show (reflectingBirthDeathKernel p hp0 hp ^ 0 : Kernel ℕ ℕ) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)] at h
    have hxy : x = y := by
      by_contra hne
      rw [Set.indicator_of_notMem (by simpa [eq_comm] using hne)] at h
      exact lt_irrefl 0 h
    rw [hxy, add_zero]
  | succ n ih =>
    intro x y h
    rw [Nat.add_comm n 1, pow_add_apply_eq_tsum] at h
    have hne0 : (∑' z : ℕ, (reflectingBirthDeathKernel p hp0 hp ^ 1) x {z} *
        (reflectingBirthDeathKernel p hp0 hp ^ n) z {y}) ≠ 0 := h.ne'
    rw [ne_eq, tsum_eq_zero_iff, not_forall] at hne0
    obtain ⟨z, hz⟩ := hne0
    rw [pow_one] at hz
    have hz1 : 0 < reflectingBirthDeathKernel p hp0 hp x {z} :=
      pos_iff_ne_zero.mpr (left_ne_zero_of_mul hz)
    have hz2 : 0 < (reflectingBirthDeathKernel p hp0 hp ^ n) z {y} :=
      pos_iff_ne_zero.mpr (right_ne_zero_of_mul hz)
    have hz_mod : z % 2 = (x + 1) % 2 := by
      by_cases hzx : z = x + 1
      · rw [hzx]
      · by_cases hxz : x = z + 1
        · rw [hxz]
          omega
        · exact absurd hz1 (by
            rw [reflectingBirthDeathKernel_apply_singleton_eq_zero p hp0 hp hzx hxz]
            exact lt_irrefl 0)
    rw [ih hz2, Nat.add_mod, hz_mod, ← Nat.add_mod, show x + 1 + n = x + (n + 1) by omega]

include hp_pos in
private lemma pos_pow_reflectingBirthDeathKernel_zero_self (y : ℕ) :
    0 < ((reflectingBirthDeathKernel p hp0 hp) ^ y) 0 {y} := by
  induction y with
  | zero =>
    rw [show (reflectingBirthDeathKernel p hp0 hp ^ 0 : Kernel ℕ ℕ) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton 0)]; exact zero_lt_one
  | succ y ih =>
    exact pow_add_apply_pos ih (by simpa only [pow_one] using birthDeath_pos_up hp0 hp hp_pos y)

include hp_pos in
/-- Every state `x : ℕ` has period `2` under `reflectingBirthDeathKernel p hp0 hp`. -/
theorem period_reflectingBirthDeathKernel (x : ℕ) :
    (reflectingBirthDeathKernel p hp0 hp).period x = 2 := by
  have hirr := isIrreducible_reflectingBirthDeathKernel hp0 hp hp_pos
  have hper0 : (reflectingBirthDeathKernel p hp0 hp).period 0 = 2 := by
    refine Nat.dvd_antisymm ?_ (dvd_period_iff.mpr fun n hn ↦ ?_)
    · refine period_dvd_of_mem_returnLengths (mem_returnLengths.mpr ⟨by decide, ?_⟩)
      exact pow_add_apply_pos (m := 1) (n := 1)
        (by simpa only [pow_one] using birthDeath_pos_up hp0 hp hp_pos 0)
        (by simpa only [pow_one] using birthDeath_pos_down hp0 hp hp_pos 0)
    · rw [mem_returnLengths] at hn
      have hmod := mod_two_eq_of_pos_pow_reflectingBirthDeathKernel hp0 hp hn.2
      rw [zero_add] at hmod; exact Nat.dvd_of_mod_eq_zero hmod.symm
  exact (period_eq_period x 0).trans hper0

include hp_pos in
/-- The `0`-th cyclic class based at `0` of `reflectingBirthDeathKernel` is `{x : ℕ | Even x}`. -/
theorem cyclicClass_reflectingBirthDeathKernel_zero :
    (reflectingBirthDeathKernel p hp0 hp).cyclicClass 0 0 = {x : ℕ | Even x} := by
  have hper0 : (reflectingBirthDeathKernel p hp0 hp).period 0 = 2 :=
    period_reflectingBirthDeathKernel hp0 hp hp_pos 0
  ext y
  rw [mem_cyclicClass_iff, hper0, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hnmod, hn⟩
    have hmod := mod_two_eq_of_pos_pow_reflectingBirthDeathKernel hp0 hp hn
    rw [zero_add, hnmod] at hmod; exact Nat.even_iff.mpr hmod
  · intro hy
    refine ⟨y, ?_, pos_pow_reflectingBirthDeathKernel_zero_self hp0 hp hp_pos y⟩
    simpa [Nat.zero_mod] using Nat.even_iff.mp hy

include hp_pos in
/-- The `1`-st cyclic class based at `0` of `reflectingBirthDeathKernel` is `{x : ℕ | Odd x}`. -/
theorem cyclicClass_reflectingBirthDeathKernel_one :
    (reflectingBirthDeathKernel p hp0 hp).cyclicClass 0 1 = {x : ℕ | Odd x} := by
  have hper0 : (reflectingBirthDeathKernel p hp0 hp).period 0 = 2 :=
    period_reflectingBirthDeathKernel hp0 hp hp_pos 0
  ext y; rw [mem_cyclicClass_iff, hper0, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hnmod, hn⟩
    have hmod := mod_two_eq_of_pos_pow_reflectingBirthDeathKernel hp0 hp hn
    rw [zero_add, hnmod] at hmod; exact Nat.odd_iff.mpr hmod
  · intro hy
    refine ⟨y, ?_, pos_pow_reflectingBirthDeathKernel_zero_self hp0 hp hp_pos y⟩
    simpa [Nat.mod_eq_of_lt (by decide : 1 < 2)] using Nat.odd_iff.mp hy

end BirthDeathPeriodic

/-! ### 4. Detailed-balance weights and stationarity criterion -/

section BirthDeathStationary

/-- **Detailed-balance equilibrium weight** `∏_{j=0}^{x-1} p(j) / (1 - p(j + 1))` of a reflecting
birth–death chain on `ℕ`. -/
noncomputable def birthDeathWeight (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∏ j ∈ Finset.range x, (p j / (1 - p (j + 1)))

/-- Definitional unfolding of `ProbabilityTheory.Kernel.birthDeathWeight`. -/
theorem birthDeathWeight_def (p : ℕ → ℝ) (x : ℕ) :
    birthDeathWeight p x = ∏ j ∈ Finset.range x, (p j / (1 - p (j + 1))) := rfl

/-- At `x = 0`, the birth–death weight is `1`. -/
@[simp, grind =]
theorem birthDeathWeight_zero (p : ℕ → ℝ) : birthDeathWeight p 0 = 1 := by
  rw [birthDeathWeight_def, Finset.range_zero, Finset.prod_empty]

/-- Step recurrence for `ProbabilityTheory.Kernel.birthDeathWeight`. -/
theorem birthDeathWeight_succ (p : ℕ → ℝ) (x : ℕ) :
    birthDeathWeight p (x + 1) = birthDeathWeight p x * (p x / (1 - p (x + 1))) := by
  rw [birthDeathWeight_def, Finset.prod_range_succ, birthDeathWeight_def]

/-- Positivity of `birthDeathWeight p x` when `p 0 = 1` and `0 < p j < 1` for `j ≥ 1`. -/
theorem birthDeathWeight_pos {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1)
    (x : ℕ) : 0 < birthDeathWeight p x := by
  rw [birthDeathWeight_def]
  refine Finset.prod_pos fun j _ ↦ div_pos ?_ (sub_pos.mpr (hp_pos (j + 1) (Nat.succ_pos j)).2)
  cases j with
  | zero => rw [hp0]; exact zero_lt_one
  | succ k => exact (hp_pos (k + 1) (Nat.succ_pos k)).1

/-- Flux-balance identity for `birthDeathWeight`:
`birthDeathWeight p x * p x = birthDeathWeight p (x + 1) * (1 - p (x + 1))`. -/
theorem birthDeathWeight_mul_eq {p : ℕ → ℝ} (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) (x : ℕ) :
    birthDeathWeight p x * p x = birthDeathWeight p (x + 1) * (1 - p (x + 1)) := by
  have hne : 1 - p (x + 1) ≠ 0 := (sub_pos.mpr (hp_pos (x + 1) (Nat.succ_pos x)).2).ne'
  rw [birthDeathWeight_succ, mul_assoc, div_mul_cancel₀ _ hne]

/-- Unnormalized reversible measure on `ℕ` induced by `birthDeathWeight p`. -/
noncomputable def birthDeathMeasure (p : ℕ → ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun x ↦ ENNReal.ofReal (birthDeathWeight p x))

/-- Definitional unfolding of `ProbabilityTheory.Kernel.birthDeathMeasure`. -/
theorem birthDeathMeasure_def (p : ℕ → ℝ) :
    birthDeathMeasure p =
      Measure.count.withDensity (fun x ↦ ENNReal.ofReal (birthDeathWeight p x)) := rfl

/-- Singleton mass of `birthDeathMeasure p`. -/
@[simp, grind =]
theorem birthDeathMeasure_apply_singleton (p : ℕ → ℝ) (x : ℕ) :
    birthDeathMeasure p {x} = ENNReal.ofReal (birthDeathWeight p x) := by
  rw [birthDeathMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _),
    Measure.count_singleton' (measurableSet_singleton x), smul_eq_mul, one_mul]

/-- Normalized stationary probability measure candidate `birthDeathProbMeasure p` for a summable
birth–death chain on `ℕ`. -/
noncomputable def birthDeathProbMeasure (p : ℕ → ℝ) : Measure ℕ :=
  (ENNReal.ofReal (∑' y : ℕ, birthDeathWeight p y))⁻¹ • birthDeathMeasure p

/-- Definitional unfolding of `ProbabilityTheory.Kernel.birthDeathProbMeasure`. -/
theorem birthDeathProbMeasure_def (p : ℕ → ℝ) :
    birthDeathProbMeasure p =
      (ENNReal.ofReal (∑' y : ℕ, birthDeathWeight p y))⁻¹ • birthDeathMeasure p := rfl

/-- Singleton mass of `birthDeathProbMeasure p` when `p 0 = 1`, `0 < p x < 1` (`x ≥ 1`), and
`Summable (birthDeathWeight p)`. -/
theorem birthDeathProbMeasure_apply_singleton {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) (hsum : Summable (birthDeathWeight p)) (x : ℕ) :
    birthDeathProbMeasure p {x} =
      ENNReal.ofReal (birthDeathWeight p x / ∑' y : ℕ, birthDeathWeight p y) := by
  have hZ_pos : 0 < ∑' y : ℕ, birthDeathWeight p y :=
    lt_of_lt_of_le zero_lt_one
      ((birthDeathWeight_zero p) ▸ hsum.le_tsum 0 fun y _ ↦ (birthDeathWeight_pos hp0 hp_pos y).le)
  rw [birthDeathProbMeasure_def, smul_apply, smul_eq_mul, birthDeathMeasure_apply_singleton,
    ← ENNReal.ofReal_inv_of_pos hZ_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
    mul_comm, ← div_eq_mul_inv]

/-- Detailed balance of `reflectingBirthDeathKernel p hp0 hp` with respect to
`birthDeathMeasure p`. -/
theorem isReversible_reflectingBirthDeathKernel_birthDeathMeasure {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) :
    (reflectingBirthDeathKernel p hp0 hp).IsReversible (birthDeathMeasure p) := by
  rw [isReversible_iff_singleton]
  intro x y
  by_cases hyx : y = x + 1
  · subst hyx
    rw [birthDeathMeasure_apply_singleton, birthDeathMeasure_apply_singleton,
      reflectingBirthDeathKernel_apply_singleton_succ_right,
      reflectingBirthDeathKernel_apply_singleton_succ_left,
      ← ENNReal.ofReal_mul (birthDeathWeight_pos hp0 hp_pos x).le,
      ← ENNReal.ofReal_mul (birthDeathWeight_pos hp0 hp_pos (x + 1)).le,
      birthDeathWeight_mul_eq hp_pos x]
  · by_cases hxy : x = y + 1
    · subst hxy
      rw [birthDeathMeasure_apply_singleton, birthDeathMeasure_apply_singleton,
        reflectingBirthDeathKernel_apply_singleton_succ_left,
        reflectingBirthDeathKernel_apply_singleton_succ_right,
        ← ENNReal.ofReal_mul (birthDeathWeight_pos hp0 hp_pos (y + 1)).le,
        ← ENNReal.ofReal_mul (birthDeathWeight_pos hp0 hp_pos y).le,
        birthDeathWeight_mul_eq hp_pos y]
    · rw [reflectingBirthDeathKernel_apply_singleton_eq_zero p hp0 hp hyx hxy,
        reflectingBirthDeathKernel_apply_singleton_eq_zero p hp0 hp hxy hyx, mul_zero, mul_zero]

/-- `birthDeathMeasure p` is invariant for `reflectingBirthDeathKernel p hp0 hp`. -/
theorem invariant_reflectingBirthDeathKernel_birthDeathMeasure {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) :
    (reflectingBirthDeathKernel p hp0 hp).Invariant (birthDeathMeasure p) :=
  (isReversible_reflectingBirthDeathKernel_birthDeathMeasure hp0 hp hp_pos).invariant

/-- When `Summable (birthDeathWeight p)`, `birthDeathProbMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_birthDeathProbMeasure {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) (hsum : Summable (birthDeathWeight p)) :
    IsProbabilityMeasure (birthDeathProbMeasure p) := by
  refine ⟨?_⟩
  have hZ_pos : 0 < ∑' y : ℕ, birthDeathWeight p y :=
    lt_of_lt_of_le zero_lt_one
      ((birthDeathWeight_zero p) ▸ hsum.le_tsum 0 fun y _ ↦ (birthDeathWeight_pos hp0 hp_pos y).le)
  have htsum : birthDeathMeasure p Set.univ = ENNReal.ofReal (∑' y : ℕ, birthDeathWeight p y) := by
    rw [← Measure.tsum_indicator_apply_singleton (birthDeathMeasure p) Set.univ MeasurableSet.univ]
    simp_rw [Set.indicator_univ, birthDeathMeasure_apply_singleton]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun y ↦ (birthDeathWeight_pos hp0 hp_pos y).le) hsum).symm
  rw [birthDeathProbMeasure_def, smul_apply, smul_eq_mul, htsum]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_ne_top

/-- When `Summable (birthDeathWeight p)`, `reflectingBirthDeathKernel` is reversible with respect to
`birthDeathProbMeasure p`. -/
theorem isReversible_reflectingBirthDeathKernel_birthDeathProbMeasure {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) :
    (reflectingBirthDeathKernel p hp0 hp).IsReversible (birthDeathProbMeasure p) := by
  rw [isReversible_iff_singleton]
  intro x y
  rw [birthDeathProbMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc, mul_assoc]
  congr 1
  exact isReversible_iff_singleton.mp
    (isReversible_reflectingBirthDeathKernel_birthDeathMeasure hp0 hp hp_pos) x y

/-- When `Summable (birthDeathWeight p)`, `birthDeathProbMeasure p` is invariant for
`reflectingBirthDeathKernel p hp0 hp`. -/
theorem invariant_reflectingBirthDeathKernel_birthDeathProbMeasure {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) :
    (reflectingBirthDeathKernel p hp0 hp).Invariant (birthDeathProbMeasure p) :=
  (isReversible_reflectingBirthDeathKernel_birthDeathProbMeasure hp0 hp hp_pos).invariant

/-- Every finite invariant measure `ρ` of `reflectingBirthDeathKernel` satisfies detailed balance
`ρ {x} * ENNReal.ofReal (p x) = ρ {x + 1} * ENNReal.ofReal (1 - p (x + 1))` at every `x : ℕ`. -/
theorem Invariant.reflectingBirthDeathKernel_singleton_balance {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) {ρ : Measure ℕ} [IsFiniteMeasure ρ]
    (hρ : (reflectingBirthDeathKernel p hp0 hp).Invariant ρ) (x : ℕ) :
    ρ {x} * ENNReal.ofReal (p x) = ρ {x + 1} * ENNReal.ofReal (1 - p (x + 1)) := by
  have hinv := invariant_iff_singleton.mp hρ
  induction x with
  | zero =>
    have hinv0 := hinv 0
    have h0 : ∑' z : ℕ, ρ {z} * reflectingBirthDeathKernel p hp0 hp z {0} =
        ρ {1} * reflectingBirthDeathKernel p hp0 hp 1 {0} := by
      refine tsum_eq_single 1 fun z hz ↦ ?_
      rw [reflectingBirthDeathKernel_apply_singleton_eq_zero p hp0 hp
        (Nat.succ_ne_zero z).symm hz, mul_zero]
    rw [h0, reflectingBirthDeathKernel_apply_singleton_succ_left] at hinv0
    simpa [hp0] using hinv0.symm
  | succ k ih =>
    have hsucc := hinv (k + 1)
    have hsum : (∑' z : ℕ, ρ {z} * reflectingBirthDeathKernel p hp0 hp z {k + 1}) =
        ρ {k} * ENNReal.ofReal (p k) + ρ {k + 2} * ENNReal.ofReal (1 - p (k + 2)) := by
      have hf : ∀ z ∉ ({k, k + 2} : Finset ℕ),
          ρ {z} * reflectingBirthDeathKernel p hp0 hp z {k + 1} = 0 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rw [reflectingBirthDeathKernel_apply_singleton_eq_zero p hp0 hp
          (fun h ↦ hz.1 (by omega)) (fun h ↦ hz.2 (by omega)), mul_zero]
      rw [tsum_eq_sum hf, Finset.sum_pair (by omega),
        reflectingBirthDeathKernel_apply_singleton_succ_right,
        reflectingBirthDeathKernel_apply_singleton_succ_left]
    have hsplit : ρ {k + 1} = ρ {k + 1} * ENNReal.ofReal (p (k + 1)) +
        ρ {k + 1} * ENNReal.ofReal (1 - p (k + 1)) := by
      rw [← mul_add, ← ENNReal.ofReal_add (hp (k + 1)).1 (sub_nonneg.mpr (hp (k + 1)).2),
        add_sub_cancel, ENNReal.ofReal_one, mul_one]
    have hfin : ρ {k} * ENNReal.ofReal (p k) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top ρ {k}) ENNReal.ofReal_ne_top
    have heq : ρ {k} * ENNReal.ofReal (p k) + ρ {k + 2} * ENNReal.ofReal (1 - p (k + 2)) =
        ρ {k} * ENNReal.ofReal (p k) + ρ {k + 1} * ENNReal.ofReal (p (k + 1)) := by
      calc ρ {k} * ENNReal.ofReal (p k) + ρ {k + 2} * ENNReal.ofReal (1 - p (k + 2))
          = ρ {k + 1} := by rw [← hsum, hsucc]
        _ = ρ {k + 1} * ENNReal.ofReal (p (k + 1)) +
              ρ {k + 1} * ENNReal.ofReal (1 - p (k + 1)) := hsplit
        _ = ρ {k} * ENNReal.ofReal (p k) + ρ {k + 1} * ENNReal.ofReal (p (k + 1)) := by
            rw [← ih, add_comm]
    exact ((ENNReal.add_right_inj hfin).mp heq).symm

/-- Every finite invariant measure `ρ` of `reflectingBirthDeathKernel` is reversible. -/
theorem Invariant.isReversible_reflectingBirthDeathKernel {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) {ρ : Measure ℕ} [IsFiniteMeasure ρ]
    (hρ : (reflectingBirthDeathKernel p hp0 hp).Invariant ρ) :
    (reflectingBirthDeathKernel p hp0 hp).IsReversible ρ := by
  rw [isReversible_iff_singleton]
  intro x y
  by_cases hyx : y = x + 1
  · subst hyx
    rw [reflectingBirthDeathKernel_apply_singleton_succ_right,
      reflectingBirthDeathKernel_apply_singleton_succ_left]
    exact hρ.reflectingBirthDeathKernel_singleton_balance hp0 hp x
  · by_cases hxy : x = y + 1
    · subst hxy
      rw [reflectingBirthDeathKernel_apply_singleton_succ_left,
        reflectingBirthDeathKernel_apply_singleton_succ_right]
      exact (hρ.reflectingBirthDeathKernel_singleton_balance hp0 hp y).symm
    · rw [reflectingBirthDeathKernel_apply_singleton_eq_zero p hp0 hp hyx hxy,
        reflectingBirthDeathKernel_apply_singleton_eq_zero p hp0 hp hxy hyx, mul_zero, mul_zero]

/-- For every finite invariant measure `ρ` of `reflectingBirthDeathKernel` with `0 < p x < 1` for
`x ≥ 1`, the singleton masses satisfy `ρ {x} = ρ {0} * ENNReal.ofReal (birthDeathWeight p x)`. -/
theorem Invariant.reflectingBirthDeathKernel_apply_singleton_eq_mul {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1)
    {ρ : Measure ℕ} [IsFiniteMeasure ρ]
    (hρ : (reflectingBirthDeathKernel p hp0 hp).Invariant ρ) (x : ℕ) :
    ρ {x} = ρ {0} * ENNReal.ofReal (birthDeathWeight p x) := by
  induction x with
  | zero => simp
  | succ k ih =>
    have hbal := hρ.reflectingBirthDeathKernel_singleton_balance hp0 hp k
    have hq_pos : 0 < ENNReal.ofReal (1 - p (k + 1)) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr (hp_pos (k + 1) (Nat.succ_pos k)).2)
    have hq_top : ENNReal.ofReal (1 - p (k + 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ih, mul_assoc, ← ENNReal.ofReal_mul (birthDeathWeight_pos hp0 hp_pos k).le,
      birthDeathWeight_mul_eq hp_pos k,
      ENNReal.ofReal_mul (birthDeathWeight_pos hp0 hp_pos (k + 1)).le, ← mul_assoc] at hbal
    exact ((ENNReal.mul_left_inj hq_pos.ne' hq_top).mp hbal).symm

/-- **Stationary-distribution equivalence for reflecting birth–death chains.** When `p 0 = 1` and
`0 < p x < 1` for all `x ≥ 1`, `reflectingBirthDeathKernel p hp0 hp` admits an invariant
probability measure if and only if `Summable (birthDeathWeight p)`. -/
theorem exists_invariant_probabilityMeasure_reflectingBirthDeathKernel_iff
    {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) :
    (∃ ρ : Measure ℕ, IsProbabilityMeasure ρ ∧
        (reflectingBirthDeathKernel p hp0 hp).Invariant ρ) ↔
      Summable (birthDeathWeight p) := by
  constructor
  · rintro ⟨ρ, hprob, hinv⟩
    have := hprob
    have hirr := isIrreducible_reflectingBirthDeathKernel hp0 hp hp_pos
    have h0_pos : 0 < ρ {0} := hinv.apply_singleton_pos 0
    have hsum_univ : (∑' x : ℕ, ENNReal.ofReal (birthDeathWeight p x)) = (ρ {0})⁻¹ := by
      have h1 : (∑' x : ℕ, ENNReal.ofReal (birthDeathWeight p x)) * ρ {0} = 1 := by
        calc (∑' x : ℕ, ENNReal.ofReal (birthDeathWeight p x)) * ρ {0}
            = ρ {0} * ∑' x : ℕ, ENNReal.ofReal (birthDeathWeight p x) := mul_comm _ _
          _ = ∑' x : ℕ, ρ {0} * ENNReal.ofReal (birthDeathWeight p x) :=
              ENNReal.tsum_mul_left.symm
          _ = ∑' x : ℕ, ρ {x} := tsum_congr fun x ↦
              (hinv.reflectingBirthDeathKernel_apply_singleton_eq_mul hp0 hp hp_pos x).symm
          _ = ρ Set.univ := by
              rw [← Measure.tsum_indicator_apply_singleton ρ Set.univ MeasurableSet.univ]
              simp only [Set.indicator_univ]
          _ = 1 := measure_univ
      exact ENNReal.eq_inv_of_mul_eq_one_left h1
    have hne_top : (∑' x : ℕ, ENNReal.ofReal (birthDeathWeight p x)) ≠ ⊤ := by
      rw [hsum_univ]
      exact ENNReal.inv_ne_top.mpr h0_pos.ne'
    have hnn_sum : Summable (fun x : ℕ ↦ (birthDeathWeight p x).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ENNReal.ofReal] using hne_top)
    have hcoe : Summable (fun x : ℕ ↦ ((birthDeathWeight p x).toNNReal : ℝ)) :=
      NNReal.summable_coe.mpr hnn_sum
    refine hcoe.congr fun x ↦ Real.coe_toNNReal _ (birthDeathWeight_pos hp0 hp_pos x).le
  · intro hsum
    exact ⟨birthDeathProbMeasure p, isProbabilityMeasure_birthDeathProbMeasure hp0 hp_pos hsum,
      invariant_reflectingBirthDeathKernel_birthDeathProbMeasure hp0 hp hp_pos⟩

/-- When `Summable (birthDeathWeight p)`, `reflectingBirthDeathKernel p hp0 hp` admits a unique
invariant probability measure, given explicitly by `birthDeathProbMeasure p`. -/
theorem existsUnique_invariant_probabilityMeasure_reflectingBirthDeathKernel
    {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) (hsum : Summable (birthDeathWeight p)) :
    ∃! ρ : Measure ℕ, IsProbabilityMeasure ρ ∧
      (reflectingBirthDeathKernel p hp0 hp).Invariant ρ ∧
      (∀ x : ℕ, ρ {x} = ENNReal.ofReal (birthDeathWeight p x / ∑' y, birthDeathWeight p y)) := by
  have hirr := isIrreducible_reflectingBirthDeathKernel hp0 hp hp_pos
  have hprob : IsProbabilityMeasure (birthDeathProbMeasure p) :=
    isProbabilityMeasure_birthDeathProbMeasure hp0 hp_pos hsum
  have hinv : (reflectingBirthDeathKernel p hp0 hp).Invariant (birthDeathProbMeasure p) :=
    invariant_reflectingBirthDeathKernel_birthDeathProbMeasure hp0 hp hp_pos
  refine ⟨birthDeathProbMeasure p, ⟨hprob, hinv,
    birthDeathProbMeasure_apply_singleton hp0 hp_pos hsum⟩, fun ρ ⟨hprob', hinv', _⟩ ↦ ?_⟩
  have := hprob'; exact invariant_eq_of_isProbabilityMeasure hinv' hinv

/-- Every state `x : ℕ` is positive recurrent under `reflectingBirthDeathKernel` whenever
`Summable (birthDeathWeight p)`. -/
theorem isPositiveRecurrent_reflectingBirthDeathKernel {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1)
    (hsum : Summable (birthDeathWeight p)) (x : ℕ) :
    (reflectingBirthDeathKernel p hp0 hp).IsPositiveRecurrent x := by
  have hirr := isIrreducible_reflectingBirthDeathKernel hp0 hp hp_pos
  have := isProbabilityMeasure_birthDeathProbMeasure hp0 hp_pos hsum
  exact (invariant_reflectingBirthDeathKernel_birthDeathProbMeasure hp0 hp
    hp_pos).isPositiveRecurrent x

/-- Every state `x : ℕ` is recurrent under `reflectingBirthDeathKernel` whenever
`Summable (birthDeathWeight p)`. -/
theorem isRecurrent_reflectingBirthDeathKernel {p : ℕ → ℝ} (hp0 : p 0 = 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1)
    (hsum : Summable (birthDeathWeight p)) (x : ℕ) :
    (reflectingBirthDeathKernel p hp0 hp).IsRecurrent x :=
  (isPositiveRecurrent_reflectingBirthDeathKernel hp0 hp hp_pos hsum x).isRecurrent

/-- Period-2 total-variation convergence for a summable reflecting birth–death chain: from any
even (respectively odd) state `x`, the `2n`-step transition law converges in total variation to the
conditional stationary distribution on `{y | Even y}` (respectively `{y | Odd y}`). -/
theorem Invariant.tendsto_tvDist_pow_two_mul_reflectingBirthDeathKernel
    {p : ℕ → ℝ} (hp0 : p 0 = 1) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hp_pos : ∀ x ≥ 1, 0 < p x ∧ p x < 1) {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : (reflectingBirthDeathKernel p hp0 hp).Invariant ρ) (x : ℕ) :
    Tendsto (fun n : ℕ ↦
      tvDist (((reflectingBirthDeathKernel p hp0 hp) ^ (2 * n)) x)
        (cyclicStationaryMeasure ρ (if Even x then {y | Even y} else {y | Odd y})))
      atTop (𝓝 0) := by
  have hirr := isIrreducible_reflectingBirthDeathKernel hp0 hp hp_pos
  have hper := period_reflectingBirthDeathKernel hp0 hp hp_pos 0
  by_cases hx : Even x
  · have hmem : x ∈ (reflectingBirthDeathKernel p hp0 hp).cyclicClass 0 0 := by
      rwa [cyclicClass_reflectingBirthDeathKernel_zero hp0 hp hp_pos]
    have hif : (if Even x then ({y | Even y} : Set ℕ) else {y | Odd y}) = {y | Even y} := by
      simp [hx]
    simpa only [hif, hper, cyclicClass_reflectingBirthDeathKernel_zero hp0 hp hp_pos] using
      hρ.tendsto_tvDist_pow_period_mul hmem
  · have hmem : x ∈ (reflectingBirthDeathKernel p hp0 hp).cyclicClass 0 1 := by
      rw [cyclicClass_reflectingBirthDeathKernel_one hp0 hp hp_pos]
      exact Nat.not_even_iff_odd.mp hx
    have hif : (if Even x then ({y | Even y} : Set ℕ) else {y | Odd y}) = {y | Odd y} := by
      simp [hx]
    simpa only [hif, hper, cyclicClass_reflectingBirthDeathKernel_one hp0 hp hp_pos] using
      hρ.tendsto_tvDist_pow_period_mul hmem

end BirthDeathStationary

end ReflectingBirthDeath

/-! ### 5. Concrete positive and negative birth–death witnesses on `ℕ` -/

section Witnesses

/-- Poisson-type upward probability sequence `p x = 1 / (1 + x)` on `ℕ`. -/
noncomputable def birthDeathPosProb (x : ℕ) : ℝ := 1 / (1 + (x : ℝ))

/-- At `x = 0`, `birthDeathPosProb 0 = 1`. -/
@[simp, grind =]
theorem birthDeathPosProb_zero : birthDeathPosProb 0 = 1 := by simp [birthDeathPosProb]

/-- Every value `birthDeathPosProb x` lies in `[0, 1]`. -/
theorem birthDeathPosProb_mem_Icc (x : ℕ) : birthDeathPosProb x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
  rw [birthDeathPosProb, div_le_one (by linarith)]; linarith

/-- For `x ≥ 1`, `0 < birthDeathPosProb x < 1`. -/
theorem birthDeathPosProb_pos_lt_one {x : ℕ} (hx : 1 ≤ x) :
    0 < birthDeathPosProb x ∧ birthDeathPosProb x < 1 := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  refine ⟨div_pos one_pos (by linarith), ?_⟩
  rw [birthDeathPosProb, div_lt_one (by linarith)]; linarith

/-- Closed form `birthDeathWeight birthDeathPosProb x = (x + 1) / x!`. -/
theorem birthDeathWeight_birthDeathPosProb (x : ℕ) :
    birthDeathWeight birthDeathPosProb x = ((x : ℝ) + 1) / (x.factorial : ℝ) := by
  induction x with
  | zero => simp
  | succ k ih =>
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hstep : birthDeathPosProb k / (1 - birthDeathPosProb (k + 1)) =
        ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 := by
      simp only [birthDeathPosProb, Nat.cast_add, Nat.cast_one]
      field_simp [hk_ne, hk2_ne]; ring
    rw [birthDeathWeight_succ, ih, hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [hk_ne, hfac_ne]; ring

/-- The Poisson-type weights `birthDeathWeight birthDeathPosProb` are summable. -/
theorem summable_birthDeathWeight_birthDeathPosProb :
    Summable (birthDeathWeight birthDeathPosProb) := by
  have hinv : Summable (fun n : ℕ ↦ ((n.factorial : ℝ))⁻¹) := by
    simpa only [one_pow, one_div] using Real.summable_pow_div_factorial 1
  have hshift : Summable (fun n : ℕ ↦ (((n + 1).factorial : ℝ))⁻¹) :=
    (summable_nat_add_iff 1).mpr hinv
  have hsucc : Summable (fun k : ℕ ↦ birthDeathWeight birthDeathPosProb (k + 1)) := by
    have heq : (fun k : ℕ ↦ birthDeathWeight birthDeathPosProb (k + 1)) =
        fun k : ℕ ↦ ((k.factorial : ℝ))⁻¹ + (((k + 1).factorial : ℝ))⁻¹ := by
      funext k
      rw [birthDeathWeight_birthDeathPosProb, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hfac_ne]
    rw [heq]; exact hinv.add hshift
  exact (summable_nat_add_iff 1).mp hsucc

/-- Exact normalizing sum `∑' x : ℕ, birthDeathWeight birthDeathPosProb x = 2 * Real.exp 1`. -/
theorem tsum_birthDeathWeight_birthDeathPosProb :
    ∑' x : ℕ, birthDeathWeight birthDeathPosProb x = 2 * Real.exp 1 := by
  have hfac : Summable (fun n : ℕ ↦ ((n.factorial : ℝ))⁻¹) := by
    simpa only [one_pow, one_div] using Real.summable_pow_div_factorial 1
  have hexp : ∑' n : ℕ, ((n.factorial : ℝ))⁻¹ = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; simp only [one_pow, one_div]
  have hshift_eq : (fun k : ℕ ↦ birthDeathWeight birthDeathPosProb (k + 1)) =
      fun k : ℕ ↦ ((k.factorial : ℝ))⁻¹ + (((k + 1).factorial : ℝ))⁻¹ := by
    funext k
    rw [birthDeathWeight_birthDeathPosProb, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hfac_ne]
  have h1 : ∑' k : ℕ, birthDeathWeight birthDeathPosProb (k + 1) =
      (∑' k : ℕ, ((k.factorial : ℝ))⁻¹) + ∑' k : ℕ, (((k + 1).factorial : ℝ))⁻¹ := by
    rw [hshift_eq]; exact hfac.tsum_add ((summable_nat_add_iff 1).mpr hfac)
  have h0 : ∑' n : ℕ, ((n.factorial : ℝ))⁻¹ = 1 + ∑' k : ℕ, (((k + 1).factorial : ℝ))⁻¹ := by
    simpa using hfac.tsum_eq_zero_add
  rw [summable_birthDeathWeight_birthDeathPosProb.tsum_eq_zero_add, birthDeathWeight_zero, h1]
  linarith [hexp, h0]

/-- **Positive infinite-state birth–death witness (`p x = 1 / (1 + x)`):** irreducible of period
`2` on `ℕ`, positive recurrent everywhere, admitting a unique stationary probability measure with
mass `ENNReal.ofReal ((x + 1) / (2 * Real.exp 1 * x!))`, and converging in total variation along
even steps to the conditional stationary measure on `{y | Even y}`. -/
theorem witness_reflectingBirthDeath_positive :
    let κ := reflectingBirthDeathKernel birthDeathPosProb birthDeathPosProb_zero
      birthDeathPosProb_mem_Icc
    Infinite ℕ ∧ Nontrivial ℕ ∧ IsIrreducible Measure.count κ ∧ (∀ x : ℕ, κ.period x = 2) ∧
      (∃! ρ : Measure ℕ, IsProbabilityMeasure ρ ∧ κ.Invariant ρ) ∧
      (∀ x : ℕ, κ.IsPositiveRecurrent x) ∧
      (∀ x : ℕ, birthDeathProbMeasure birthDeathPosProb {x} =
        ENNReal.ofReal (((x : ℝ) + 1) / (2 * Real.exp 1 * (x.factorial : ℝ)))) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((κ ^ (2 * n)) 0)
        (cyclicStationaryMeasure (birthDeathProbMeasure birthDeathPosProb) {y | Even y}))
        atTop (𝓝 0) := by
  intro κ
  have hp_pos : ∀ x ≥ 1, 0 < birthDeathPosProb x ∧ birthDeathPosProb x < 1 := fun _ hx ↦
    birthDeathPosProb_pos_lt_one hx
  have hirr := isIrreducible_reflectingBirthDeathKernel birthDeathPosProb_zero
    birthDeathPosProb_mem_Icc hp_pos
  have hsum := summable_birthDeathWeight_birthDeathPosProb
  have := isProbabilityMeasure_birthDeathProbMeasure birthDeathPosProb_zero hp_pos hsum
  have hinv := invariant_reflectingBirthDeathKernel_birthDeathProbMeasure birthDeathPosProb_zero
    birthDeathPosProb_mem_Icc hp_pos
  refine ⟨inferInstance, inferInstance, hirr,
    period_reflectingBirthDeathKernel birthDeathPosProb_zero birthDeathPosProb_mem_Icc hp_pos,
    ⟨birthDeathProbMeasure birthDeathPosProb, ⟨inferInstance, hinv⟩,
      fun ρ ⟨hprob, hρ⟩ ↦ by have := hprob; exact invariant_eq_of_isProbabilityMeasure hρ hinv⟩,
    isPositiveRecurrent_reflectingBirthDeathKernel birthDeathPosProb_zero
      birthDeathPosProb_mem_Icc hp_pos hsum,
    fun x ↦ ?_, ?_⟩
  · rw [birthDeathProbMeasure_apply_singleton birthDeathPosProb_zero hp_pos hsum x,
      birthDeathWeight_birthDeathPosProb, tsum_birthDeathWeight_birthDeathPosProb, div_div,
      mul_comm (x.factorial : ℝ) _]
  · have hev0 : Even (0 : ℕ) := Nat.even_iff.mpr rfl
    have hif :
        (if Even (0 : ℕ) then ({y | Even y} : Set ℕ) else {y | Odd y}) = {y | Even y} := by
      simp [hev0]
    simpa only [hif] using
      hinv.tendsto_tvDist_pow_two_mul_reflectingBirthDeathKernel birthDeathPosProb_zero
        birthDeathPosProb_mem_Icc hp_pos 0

/-- Constant upward-drift probability sequence `p 0 = 1`, `p x = 2 / 3` (`x ≥ 1`) on `ℕ`. -/
noncomputable def birthDeathNegProb (x : ℕ) : ℝ := if x = 0 then 1 else 2 / 3

/-- At `x = 0`, `birthDeathNegProb 0 = 1`. -/
@[simp, grind =]
theorem birthDeathNegProb_zero : birthDeathNegProb 0 = 1 := by simp [birthDeathNegProb]

/-- Every value `birthDeathNegProb x` lies in `[0, 1]`. -/
theorem birthDeathNegProb_mem_Icc (x : ℕ) : birthDeathNegProb x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [birthDeathNegProb]; split_ifs <;> norm_num

/-- For `x ≥ 1`, `0 < birthDeathNegProb x < 1`. -/
theorem birthDeathNegProb_pos_lt_one {x : ℕ} (hx : 1 ≤ x) :
    0 < birthDeathNegProb x ∧ birthDeathNegProb x < 1 := by
  rw [birthDeathNegProb, ite_eq_right (fun h ↦ (Nat.pos_iff_ne_zero.mp hx h).elim)]; norm_num

/-- Every weight `birthDeathWeight birthDeathNegProb x` is at least `1`. -/
theorem one_le_birthDeathWeight_birthDeathNegProb (x : ℕ) :
    1 ≤ birthDeathWeight birthDeathNegProb x := by
  rw [birthDeathWeight_def]
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine one_le_mul_of_one_le_of_one_le ih ?_
    rw [birthDeathNegProb, birthDeathNegProb, ite_eq_right (fun h ↦ (Nat.succ_ne_zero k h).elim)]
    split_ifs <;> norm_num

/-- The weights `birthDeathWeight birthDeathNegProb` are not summable. -/
theorem not_summable_birthDeathWeight_birthDeathNegProb :
    ¬ Summable (birthDeathWeight birthDeathNegProb) := by
  intro hsum; have h0 := hsum.tendsto_atTop_zero; rw [Metric.tendsto_atTop] at h0
  obtain ⟨N, hN⟩ := h0 (1 / 2) (by norm_num)
  have hle := one_le_birthDeathWeight_birthDeathNegProb N
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt; linarith

/-- **Negative infinite-state birth–death witness (`p x = 2 / 3` for `x ≥ 1`):** irreducible of
period `2` on `ℕ` with `birthDeathWeight` bounded below by `1`, hence admitting no invariant
probability measure and no positive recurrent state. -/
theorem witness_reflectingBirthDeath_negative :
    let κ := reflectingBirthDeathKernel birthDeathNegProb birthDeathNegProb_zero
      birthDeathNegProb_mem_Icc
    Infinite ℕ ∧ Nontrivial ℕ ∧ IsIrreducible Measure.count κ ∧ (∀ x : ℕ, κ.period x = 2) ∧
      (¬ ∃ ρ : Measure ℕ, IsProbabilityMeasure ρ ∧ κ.Invariant ρ) ∧
      (∀ x : ℕ, ¬ κ.IsPositiveRecurrent x) := by
  intro κ
  have hp_pos : ∀ x ≥ 1, 0 < birthDeathNegProb x ∧ birthDeathNegProb x < 1 := fun _ hx ↦
    birthDeathNegProb_pos_lt_one hx
  have hirr := isIrreducible_reflectingBirthDeathKernel birthDeathNegProb_zero
    birthDeathNegProb_mem_Icc hp_pos
  have hno : ¬ ∃ ρ : Measure ℕ, IsProbabilityMeasure ρ ∧ κ.Invariant ρ := by
    rw [exists_invariant_probabilityMeasure_reflectingBirthDeathKernel_iff
      birthDeathNegProb_zero birthDeathNegProb_mem_Icc hp_pos]
    exact not_summable_birthDeathWeight_birthDeathNegProb
  refine ⟨inferInstance, inferInstance, hirr,
    period_reflectingBirthDeathKernel birthDeathNegProb_zero birthDeathNegProb_mem_Icc hp_pos,
    hno, fun x hx ↦ hno ⟨(κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x,
      hx.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation,
      hx.invariant_inv_meanReturnTime_smul_cycleOccupation⟩⟩

end Witnesses

end ProbabilityTheory.Kernel
