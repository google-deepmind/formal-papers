module

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Probability.Independence.InfinitePi

public import PaperLib.Probability.BranchingProcess.TreeMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bellman–Harris Branching Trees, Population Counts, and Nonexplosion

This module constructs age-dependent Bellman–Harris branching trees on the canonical Ulam–Harris
configuration space `List ℕ → ℕ × ℝ≥0`, where each node `u` carries an offspring count
`(ω u).1 : ℕ` and a lifetime `(ω u).2 : ℝ≥0`, equipped with the product probability measure
`ProbabilityTheory.bhTreeMeasure` `ν μ = Measure.infinitePi (fun _ ↦ ν.prod μ)`:

1. **Offspring/lifetime projections, subtree shifts, and birth/death times**:
   `ProbabilityTheory.bhOffspring`, `ProbabilityTheory.bhLifetime`, `ProbabilityTheory.bhShift`,
   `ProbabilityTheory.bhBirthTime`, and `ProbabilityTheory.bhDeathTime`, with concatenation
   additivity and product measurability.
2. **Born-by-$t$ and alive-at-$t$ sets, extended/natural counts, and root branching**:
   `ProbabilityTheory.bhBornBySet`, `ProbabilityTheory.bhAliveAtSet`,
   `ProbabilityTheory.bhBornCount`, `ProbabilityTheory.bhPopCount`, `ProbabilityTheory.bhBornSize`,
   `ProbabilityTheory.bhPopSize`, and `ProbabilityTheory.bhAliveFinset`, with joint
   $(ω, t)$-measurability via `Measurable.tsum` and exact root-subtree decompositions.
3. **Product tree measure and root–subtree disintegration**:
   `ProbabilityTheory.bhTreeMeasure`, coordinate evaluation, shift invariance, Galton–Watson
   genealogy bridge (`ProbabilityTheory.bhTreeMeasure_map_bhOffspring`), and root disintegration
   (`ProbabilityTheory.bhTreeMeasure_map_root_shift`).
4. **Nonexplosion, finite moments, right continuity, and separating witnesses**:
   under `[HasFiniteOffspringMean ν] [IsProbabilityMeasure μ]` and
   `offspringMean ν * μ.real {0} < 1`, dominated convergence selects `θ > 0` with
   `offspringMean ν * ∫ exp (-θ * t) dμ < 1`, yielding geometric generation-weight decay,
   almost-sure finiteness simultaneously for all times `t : ℝ≥0`, integrability of `bhBornSize` and
   `bhPopSize`, right continuity of `t ↦ bhPopSize ω t`, and the root-lifetime offspring law under
   `μ {0} = 0`, together with explicit nonexplosive and instantaneous-explosion witnesses.

## Main declarations

- `ProbabilityTheory.bhOffspring`, `ProbabilityTheory.bhLifetime`, `ProbabilityTheory.bhShift`,
  `ProbabilityTheory.bhBirthTime`, `ProbabilityTheory.bhDeathTime`.
- `ProbabilityTheory.bhBornBySet`, `ProbabilityTheory.bhAliveAtSet`,
  `ProbabilityTheory.bhBornCount`, `ProbabilityTheory.bhPopCount`,
  `ProbabilityTheory.bhBornSize`, `ProbabilityTheory.bhPopSize`, `ProbabilityTheory.bhAliveFinset`.
- `ProbabilityTheory.bhTreeMeasure`, `ProbabilityTheory.measurePreserving_bhShift_bhTreeMeasure`,
  `ProbabilityTheory.bhTreeMeasure_map_bhOffspring`,
  `ProbabilityTheory.bhTreeMeasure_map_root_shift`.
- `ProbabilityTheory.exists_exp_decay_lt_one`, `ProbabilityTheory.bhExpGenWeight`,
  `ProbabilityTheory.lintegral_bhExpGenWeight`, `ProbabilityTheory.ae_forall_bhBornCount_lt_top`,
  `ProbabilityTheory.ae_forall_bhPopCount_lt_top`, `ProbabilityTheory.integrable_bhBornSize`,
  `ProbabilityTheory.integrable_bhPopSize`, `ProbabilityTheory.ae_continuousWithinAt_bhPopSize_Ici`,
  `ProbabilityTheory.hasLaw_bhPopSize_rootLifetime`.
- `ProbabilityTheory.exists_nonexplosive_bhTreeMeasure_witness`,
  `ProbabilityTheory.exists_explosive_bhTreeMeasure_witness`.

## References

* Jan Lukas Igelbrink, Jasper Ischebeck, *Ancestral reproductive bias in continuous time
  branching trees under various sampling schemes*, arXiv:2309.05998 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Offspring, lifetimes, subtree shifts, and birth/death times -/

section TreeKinematics

/-- The offspring-count configuration `List ℕ → ℕ` extracted from a Bellman–Harris configuration
`ω : List ℕ → ℕ × ℝ≥0`. -/
def bhOffspring (ω : List ℕ → ℕ × ℝ≥0) : List ℕ → ℕ := fun u ↦ (ω u).1

/-- Definitional unfolding of `ProbabilityTheory.bhOffspring`. -/
theorem bhOffspring_def (ω : List ℕ → ℕ × ℝ≥0) :
    bhOffspring ω = fun u ↦ (ω u).1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bhOffspring`. -/
@[simp, grind =]
theorem bhOffspring_apply (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhOffspring ω u = (ω u).1 := rfl

/-- Measurability of `ProbabilityTheory.bhOffspring` in the product σ-algebra. -/
@[fun_prop]
theorem measurable_bhOffspring : Measurable bhOffspring :=
  measurable_pi_iff.mpr fun u ↦ measurable_fst.comp (measurable_pi_apply u)

/-- The individual lifetime configuration `List ℕ → ℝ≥0` extracted from `ω`. -/
def bhLifetime (ω : List ℕ → ℕ × ℝ≥0) : List ℕ → ℝ≥0 := fun u ↦ (ω u).2

/-- Definitional unfolding of `ProbabilityTheory.bhLifetime`. -/
theorem bhLifetime_def (ω : List ℕ → ℕ × ℝ≥0) :
    bhLifetime ω = fun u ↦ (ω u).2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bhLifetime`. -/
@[simp, grind =]
theorem bhLifetime_apply (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhLifetime ω u = (ω u).2 := rfl

/-- Measurability of `ProbabilityTheory.bhLifetime` in the product σ-algebra. -/
@[fun_prop]
theorem measurable_bhLifetime : Measurable bhLifetime :=
  measurable_pi_iff.mpr fun u ↦ measurable_snd.comp (measurable_pi_apply u)

/-- Subtree shift of a Bellman–Harris configuration at an Ulam–Harris word `v`. -/
def bhShift (v : List ℕ) (ω : List ℕ → ℕ × ℝ≥0) : List ℕ → ℕ × ℝ≥0 := fun u ↦ ω (v ++ u)

/-- Definitional unfolding of `ProbabilityTheory.bhShift`. -/
theorem bhShift_def (v : List ℕ) (ω : List ℕ → ℕ × ℝ≥0) :
    bhShift v ω = fun u ↦ ω (v ++ u) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bhShift`. -/
@[simp, grind =]
theorem bhShift_apply (v : List ℕ) (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhShift v ω u = ω (v ++ u) := rfl

@[simp, grind =]
theorem bhShift_nil (ω : List ℕ → ℕ × ℝ≥0) : bhShift [] ω = ω := rfl

@[simp, grind =]
theorem bhShift_append (v w : List ℕ) (ω : List ℕ → ℕ × ℝ≥0) :
    bhShift (v ++ w) ω = bhShift w (bhShift v ω) := by
  ext <;> simp [List.append_assoc]

/-- Measurability of `ProbabilityTheory.bhShift`. -/
@[fun_prop]
theorem measurable_bhShift (v : List ℕ) : Measurable (bhShift v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)

@[simp, grind =]
theorem bhOffspring_bhShift (v : List ℕ) (ω : List ℕ → ℕ × ℝ≥0) :
    bhOffspring (bhShift v ω) = ulamHarrisShift v (bhOffspring ω) := rfl

@[simp, grind =]
theorem bhLifetime_bhShift (v : List ℕ) (ω : List ℕ → ℕ × ℝ≥0) :
    bhLifetime (bhShift v ω) = fun u ↦ bhLifetime ω (v ++ u) := rfl

/-- Birth time $B_u(\omega)$ of Ulam–Harris node $u$ in configuration $\omega$, obtained by
summing the lifetimes along all strict ancestors of $u$. -/
def bhBirthTime (ω : List ℕ → ℕ × ℝ≥0) : List ℕ → ℝ≥0
  | [] => 0
  | i :: u => (ω []).2 + bhBirthTime (bhShift [i] ω) u

@[simp, grind =]
theorem bhBirthTime_nil (ω : List ℕ → ℕ × ℝ≥0) : bhBirthTime ω [] = 0 := rfl

@[simp, grind =]
theorem bhBirthTime_cons (ω : List ℕ → ℕ × ℝ≥0) (i : ℕ) (u : List ℕ) :
    bhBirthTime ω (i :: u) = (ω []).2 + bhBirthTime (bhShift [i] ω) u := rfl

@[simp, grind =]
theorem bhBirthTime_append (ω : List ℕ → ℕ × ℝ≥0) (v u : List ℕ) :
    bhBirthTime ω (v ++ u) = bhBirthTime ω v + bhBirthTime (bhShift v ω) u := by
  induction v generalizing ω with
  | nil => simp
  | cons i w ih =>
    simp only [List.cons_append, bhBirthTime_cons, add_assoc]
    rw [ih (bhShift [i] ω), ← bhShift_append, List.singleton_append]

@[grind =]
theorem bhBirthTime_snoc (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) (i : ℕ) :
    bhBirthTime ω (u ++ [i]) = bhBirthTime ω u + (ω u).2 := by
  rw [bhBirthTime_append, bhBirthTime_cons, bhBirthTime_nil, add_zero, bhShift_apply,
    List.append_nil]

/-- Measurability of `ProbabilityTheory.bhBirthTime · u` on `List ℕ → ℕ × ℝ≥0`. -/
@[fun_prop]
theorem measurable_bhBirthTime (u : List ℕ) : Measurable (fun ω ↦ bhBirthTime ω u) := by
  induction u with
  | nil => simp only [bhBirthTime_nil]; exact measurable_const
  | cons i v ih =>
    simp only [bhBirthTime_cons]
    exact (measurable_snd.comp (measurable_pi_apply [])).add (ih.comp (measurable_bhShift [i]))

/-- Death time $D_u(\omega) = B_u(\omega) + \tau_u(\omega)$ of Ulam–Harris node $u$. -/
def bhDeathTime (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) : ℝ≥0 :=
  bhBirthTime ω u + (ω u).2

/-- Definitional unfolding of `ProbabilityTheory.bhDeathTime`. -/
theorem bhDeathTime_def (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhDeathTime ω u = bhBirthTime ω u + (ω u).2 := rfl

@[simp, grind =]
theorem bhDeathTime_nil (ω : List ℕ → ℕ × ℝ≥0) : bhDeathTime ω [] = (ω []).2 := by
  simp [bhDeathTime_def]

@[simp, grind =]
theorem bhDeathTime_cons (ω : List ℕ → ℕ × ℝ≥0) (i : ℕ) (u : List ℕ) :
    bhDeathTime ω (i :: u) = (ω []).2 + bhDeathTime (bhShift [i] ω) u := by
  simp [bhDeathTime_def, add_assoc]

@[simp, grind =]
theorem bhDeathTime_append (ω : List ℕ → ℕ × ℝ≥0) (v u : List ℕ) :
    bhDeathTime ω (v ++ u) = bhBirthTime ω v + bhDeathTime (bhShift v ω) u := by
  simp [bhDeathTime_def, add_assoc]

/-- The birth time of any node is at most its death time. -/
theorem bhBirthTime_le_bhDeathTime (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhBirthTime ω u ≤ bhDeathTime ω u :=
  le_self_add

/-- Measurability of `ProbabilityTheory.bhDeathTime · u` on `List ℕ → ℕ × ℝ≥0`. -/
@[fun_prop]
theorem measurable_bhDeathTime (u : List ℕ) : Measurable (fun ω ↦ bhDeathTime ω u) :=
  (measurable_bhBirthTime u).add (measurable_snd.comp (measurable_pi_apply u))

end TreeKinematics

/-! ### 2. Born/alive sets, population counts, and root branching decompositions -/

section AliveSetsAndCounts

/-- Measurability of `ProbabilityTheory.ulamHarrisAlive · u` for each fixed Ulam–Harris word
`u`. -/
@[fun_prop]
theorem measurable_ulamHarrisAlive (u : List ℕ) :
    Measurable (fun τ : List ℕ → ℕ ↦ ulamHarrisAlive τ u) := by
  induction u with
  | nil => simp only [ulamHarrisAlive_nil]; exact measurable_const
  | cons i v ih =>
    simp only [ulamHarrisAlive_cons]
    have h1 : Measurable (fun τ : List ℕ → ℕ ↦ decide (i < τ [])) :=
      (measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp (measurable_pi_apply [])
    have h2 : Measurable (fun τ : List ℕ → ℕ ↦ ulamHarrisAlive (ulamHarrisShift [i] τ) v) :=
      ih.comp (measurable_ulamHarrisShift [i])
    exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp (h1.prodMk h2)

/-- The set of Ulam–Harris nodes in the genealogical tree born at or before time `t`. -/
def bhBornBySet (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : Set (List ℕ) :=
  {u | ulamHarrisAlive (bhOffspring ω) u = true ∧ bhBirthTime ω u ≤ t}

/-- Definitional unfolding of `ProbabilityTheory.bhBornBySet`. -/
theorem bhBornBySet_def (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhBornBySet ω t = {u | ulamHarrisAlive (bhOffspring ω) u = true ∧ bhBirthTime ω u ≤ t} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.bhBornBySet`. -/
theorem mem_bhBornBySet_iff {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} {u : List ℕ} :
    u ∈ bhBornBySet ω t ↔ ulamHarrisAlive (bhOffspring ω) u = true ∧ bhBirthTime ω u ≤ t :=
  Iff.rfl

/-- The root word `[]` is always in `ProbabilityTheory.bhBornBySet ω t`. -/
@[simp]
theorem nil_mem_bhBornBySet (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : [] ∈ bhBornBySet ω t := by
  simp [bhBornBySet_def]

/-- Membership characterization for `i :: u` in `ProbabilityTheory.bhBornBySet ω t`. -/
@[simp, grind =]
theorem cons_mem_bhBornBySet_iff {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} {i : ℕ} {u : List ℕ} :
    i :: u ∈ bhBornBySet ω t ↔
      i < (ω []).1 ∧ (ω []).2 ≤ t ∧ u ∈ bhBornBySet (bhShift [i] ω) (t - (ω []).2) := by
  rw [mem_bhBornBySet_iff, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]
  simp only [mem_bhBornBySet_iff, bhOffspring_apply, bhOffspring_bhShift, bhBirthTime_cons]
  constructor
  · rintro ⟨⟨hi, hu⟩, hle⟩
    have h0 : (ω []).2 ≤ t := le_trans le_self_add hle
    exact ⟨hi, h0, hu, le_tsub_of_add_le_left hle⟩
  · rintro ⟨hi, h0, hu, hle⟩
    exact ⟨⟨hi, hu⟩, add_le_of_le_tsub_left_of_le h0 hle⟩

/-- Monotonicity of `ProbabilityTheory.bhBornBySet` in time. -/
theorem bhBornBySet_mono {ω : List ℕ → ℕ × ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t) :
    bhBornBySet ω s ⊆ bhBornBySet ω t := fun _ ⟨ha, hb⟩ ↦ ⟨ha, hb.trans hst⟩

/-- The set of Ulam–Harris nodes alive at time `t`, requiring right-continuous lifetime
membership $B_u(\omega) \le t < D_u(\omega)$. -/
def bhAliveAtSet (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : Set (List ℕ) :=
  {u | ulamHarrisAlive (bhOffspring ω) u = true ∧ bhBirthTime ω u ≤ t ∧ t < bhDeathTime ω u}

/-- Definitional unfolding of `ProbabilityTheory.bhAliveAtSet`. -/
theorem bhAliveAtSet_def (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhAliveAtSet ω t =
      {u | ulamHarrisAlive (bhOffspring ω) u = true ∧ bhBirthTime ω u ≤ t ∧ t < bhDeathTime ω u} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.bhAliveAtSet`. -/
theorem mem_bhAliveAtSet_iff {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} {u : List ℕ} :
    u ∈ bhAliveAtSet ω t ↔
      ulamHarrisAlive (bhOffspring ω) u = true ∧ bhBirthTime ω u ≤ t ∧ t < bhDeathTime ω u :=
  Iff.rfl

/-- Every node alive at time `t` was born at or before time `t`. -/
theorem bhAliveAtSet_subset_bhBornBySet (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhAliveAtSet ω t ⊆ bhBornBySet ω t := fun _ hu ↦ ⟨hu.1, hu.2.1⟩

/-- Membership characterization for the root `[]` in `ProbabilityTheory.bhAliveAtSet ω t`. -/
@[simp, grind =]
theorem nil_mem_bhAliveAtSet_iff {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} :
    [] ∈ bhAliveAtSet ω t ↔ t < (ω []).2 := by
  simp [bhAliveAtSet_def]

/-- Membership characterization for `i :: u` in `ProbabilityTheory.bhAliveAtSet ω t`. -/
@[simp, grind =]
theorem cons_mem_bhAliveAtSet_iff {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} {i : ℕ} {u : List ℕ} :
    i :: u ∈ bhAliveAtSet ω t ↔
      i < (ω []).1 ∧ (ω []).2 ≤ t ∧ u ∈ bhAliveAtSet (bhShift [i] ω) (t - (ω []).2) := by
  rw [mem_bhAliveAtSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]
  simp only [mem_bhAliveAtSet_iff, bhOffspring_apply, bhOffspring_bhShift, bhBirthTime_cons,
    bhDeathTime_cons]
  constructor
  · rintro ⟨⟨hi, hu⟩, hle, hlt⟩
    have h0 : (ω []).2 ≤ t := le_trans le_self_add hle
    exact ⟨hi, h0, hu, le_tsub_of_add_le_left hle, (tsub_lt_iff_left h0).mpr hlt⟩
  · rintro ⟨hi, h0, hu, hle, hlt⟩
    exact ⟨⟨hi, hu⟩, add_le_of_le_tsub_left_of_le h0 hle, (tsub_lt_iff_left h0).mp hlt⟩

/-- Before the root's death, only the root `[]` is alive. -/
theorem bhAliveAtSet_of_lt_rootLifetime {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (ht : t < (ω []).2) :
    bhAliveAtSet ω t = {[]} := by
  ext u
  cases u with
  | nil => simp [ht]
  | cons i v =>
    rw [cons_mem_bhAliveAtSet_iff]
    simp [ht.not_ge]

/-- If every first-generation child has positive lifetime, then at the root's death time
`t = (ω []).2` the alive set consists precisely of the children `[i]` ($i < \omega([]).1$). -/
theorem bhAliveAtSet_rootLifetime_eq {ω : List ℕ → ℕ × ℝ≥0}
    (hpos : ∀ i < (ω []).1, 0 < (ω [i]).2) :
    bhAliveAtSet ω (ω []).2 = (fun i : ℕ ↦ [i]) '' {i : ℕ | i < (ω []).1} := by
  ext u
  cases u with
  | nil => simp
  | cons i v =>
    rw [cons_mem_bhAliveAtSet_iff, tsub_self]
    cases v with
    | nil =>
      simp only [nil_mem_bhAliveAtSet_iff, bhShift_apply, List.append_nil, le_rfl, true_and,
        mem_image, mem_ofPred_eq, List.singleton_inj]
      exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨i, hi, rfl⟩,
        fun ⟨j, hj, heq⟩ ↦ heq ▸ ⟨hj, hpos j hj⟩⟩
    | cons j w =>
      rw [cons_mem_bhAliveAtSet_iff, nonpos_iff_eq_zero]
      refine iff_of_false ?_ ?_
      · rintro ⟨hi, _, _, hj0, _⟩
        exact (hpos i hi).ne' (by simpa [bhShift_apply] using hj0)
      · rintro ⟨_, _, hne⟩
        simp at hne

/-- Extended count of nodes born at or before time `t`. -/
def bhBornCount (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' u : List ℕ, (bhBornBySet ω t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u

/-- Definitional unfolding of `ProbabilityTheory.bhBornCount`. -/
theorem bhBornCount_def (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhBornCount ω t = ∑' u : List ℕ, (bhBornBySet ω t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := rfl

/-- Joint product measurability of `(ω, t) ↦ bhBornCount ω t`. -/
@[fun_prop]
theorem measurable_uncurry_bhBornCount :
    Measurable (fun p : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 ↦ bhBornCount p.1 p.2) := by
  have hfun : (fun p : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 ↦ bhBornCount p.1 p.2) =
      fun p ↦ ∑' u : List ℕ, {q : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 |
        ulamHarrisAlive (bhOffspring q.1) u = true ∧ bhBirthTime q.1 u ≤ q.2}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p := by
    classical
    funext p
    rw [bhBornCount_def]
    refine tsum_congr fun u ↦ ?_
    simp [Set.indicator_apply, bhBornBySet_def]
  rw [hfun]
  refine Measurable.tsum fun u ↦ measurable_const.indicator ?_
  exact ((measurable_ulamHarrisAlive u).comp (measurable_bhOffspring.comp measurable_fst)
      (measurableSet_singleton true)).inter
    (measurableSet_le ((measurable_bhBirthTime u).comp measurable_fst) measurable_snd)

/-- Measurability of `bhBornCount · t` for fixed `t : ℝ≥0`. -/
@[fun_prop]
theorem measurable_bhBornCount (t : ℝ≥0) : Measurable (fun ω ↦ bhBornCount ω t) :=
  measurable_uncurry_bhBornCount.comp (measurable_id.prodMk (measurable_const (a := t)))

/-- Extended population count at time `t`. -/
def bhPopCount (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' u : List ℕ, (bhAliveAtSet ω t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u

/-- Definitional unfolding of `ProbabilityTheory.bhPopCount`. -/
theorem bhPopCount_def (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhPopCount ω t = ∑' u : List ℕ, (bhAliveAtSet ω t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := rfl

/-- Joint product measurability of `(ω, t) ↦ bhPopCount ω t`. -/
@[fun_prop]
theorem measurable_uncurry_bhPopCount :
    Measurable (fun p : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 ↦ bhPopCount p.1 p.2) := by
  have hfun : (fun p : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 ↦ bhPopCount p.1 p.2) =
      fun p ↦ ∑' u : List ℕ, {q : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 |
        (ulamHarrisAlive (bhOffspring q.1) u = true ∧ bhBirthTime q.1 u ≤ q.2) ∧
          q.2 < bhDeathTime q.1 u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
    classical
    funext p
    rw [bhPopCount_def]
    refine tsum_congr fun u ↦ ?_
    simp [Set.indicator_apply, bhAliveAtSet_def, and_assoc]
  rw [hfun]
  refine Measurable.tsum fun u ↦ measurable_const.indicator ?_
  exact (((measurable_ulamHarrisAlive u).comp (measurable_bhOffspring.comp measurable_fst)
      (measurableSet_singleton true)).inter
    (measurableSet_le ((measurable_bhBirthTime u).comp measurable_fst) measurable_snd)).inter
    (measurableSet_lt measurable_snd ((measurable_bhDeathTime u).comp measurable_fst))

/-- Measurability of `bhPopCount · t` for fixed `t : ℝ≥0`. -/
@[fun_prop]
theorem measurable_bhPopCount (t : ℝ≥0) : Measurable (fun ω ↦ bhPopCount ω t) :=
  measurable_uncurry_bhPopCount.comp (measurable_id.prodMk (measurable_const (a := t)))

/-- The extended alive count at time `t` never exceeds the extended born count up to `t`. -/
theorem bhPopCount_le_bhBornCount (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhPopCount ω t ≤ bhBornCount ω t := by
  refine tsum_le_tsum fun u ↦ ?_
  by_cases hu : u ∈ bhAliveAtSet ω t
  · simp [hu, bhAliveAtSet_subset_bhBornBySet ω t hu]
  · simp [hu]

/-- Monotonicity of `ProbabilityTheory.bhBornCount` in time. -/
theorem bhBornCount_mono (ω : List ℕ → ℕ × ℝ≥0) : Monotone (bhBornCount ω) := fun s _ hst ↦ by
  refine tsum_le_tsum fun u ↦ ?_
  by_cases hu : u ∈ bhBornBySet ω s
  · simp [hu, bhBornBySet_mono hst hu]
  · simp [hu]

private lemma tsum_indicator_one_lt_top_iff_finite {α : Type*} (S : Set α) :
    (∑' x : α, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) < ⊤ ↔ S.Finite := by
  classical
  refine ⟨fun hlt ↦ ?_, fun hfin ↦ ?_⟩
  · by_contra hinf
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    obtain ⟨F, hFS, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq n
    have hsum_le : (n : ℝ≥0∞) ≤ ∑' x : α, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
      calc (n : ℝ≥0∞) = ∑ _ ∈ F, (1 : ℝ≥0∞) := by simp [hcard]
        _ = ∑ x ∈ F, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
          Finset.sum_congr rfl fun x hx ↦
            (Set.indicator_of_mem (hFS hx) (fun _ ↦ (1 : ℝ≥0∞))).symm
        _ ≤ ∑' x : α, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := sum_le_tsum F
    exact hsum_le.not_gt hn
  · rw [tsum_eq_sum (s := hfin.toFinset) fun x hx ↦
      Set.indicator_of_notMem (by simpa [hfin] using hx) _]
    calc ∑ x ∈ hfin.toFinset, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
        ≤ ∑ _ ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun x _ ↦ Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le) x
      _ < ⊤ := by simp

private lemma tsum_indicator_one_eq_ncard_of_finite {α : Type*} {S : Set α} (hfin : S.Finite) :
    (∑' x : α, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = S.ncard := by
  classical
  rw [tsum_eq_sum (s := hfin.toFinset) fun x hx ↦
      Set.indicator_of_notMem (by simpa [hfin] using hx) _,
    Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem ((hfin.mem_toFinset).mp hx) _,
    Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_def, hfin.encard_eq_coe_toFinset_card,
    ENat.toNat_natCast]

/-- `bhBornCount ω t < ⊤` if and only if `bhBornBySet ω t` is finite. -/
theorem bhBornCount_lt_top_iff_finite (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhBornCount ω t < ⊤ ↔ (bhBornBySet ω t).Finite :=
  tsum_indicator_one_lt_top_iff_finite (bhBornBySet ω t)

/-- `bhPopCount ω t < ⊤` if and only if `bhAliveAtSet ω t` is finite. -/
theorem bhPopCount_lt_top_iff_finite (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhPopCount ω t < ⊤ ↔ (bhAliveAtSet ω t).Finite :=
  tsum_indicator_one_lt_top_iff_finite (bhAliveAtSet ω t)

private lemma tsum_list_eq_nil_add_sum (f : List ℕ → ℝ≥0∞) :
    (∑' u : List ℕ, f u) = f [] + ∑' i : ℕ, ∑' v : List ℕ, f (i :: v) := by
  let e : ℕ × List ℕ ≃ ↑((↑({[]} : Finset (List ℕ)) : Set (List ℕ))ᶜ) :=
    { toFun := fun p ↦ ⟨p.1 :: p.2, by simp⟩
      invFun := fun ⟨u, hu⟩ ↦ match u, hu with | i :: v, _ => (i, v)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ by cases u with | nil => simp at hu | cons _ _ => rfl }
  have hsplit := sum_add_tsum_compl (s := ({[]} : Finset (List ℕ))) f
  rw [Finset.sum_singleton, ← e.tsum_eq, tsum_prod'] at hsplit
  exact hsplit.symm

/-- Before the root dies (`t < (ω []).2`), the extended population count equals `1`. -/
theorem bhPopCount_of_lt_rootLifetime {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (ht : t < (ω []).2) :
    bhPopCount ω t = 1 := by
  rw [bhPopCount_def, bhAliveAtSet_of_lt_rootLifetime ht, tsum_eq_single ([] : List ℕ)]
  · simp
  · intro u hu; simp [hu]

/-- At or after the root's death time (`(ω []).2 ≤ t`), `bhPopCount ω t` decomposes as the sum
over the root's children of their shifted subtrees at remaining time `t - (ω []).2`. -/
theorem bhPopCount_of_rootLifetime_le {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (ht : (ω []).2 ≤ t) :
    bhPopCount ω t = ∑ i ∈ Finset.range (ω []).1, bhPopCount (bhShift [i] ω) (t - (ω []).2) := by
  rw [bhPopCount_def, tsum_list_eq_nil_add_sum]
  have hnil : (bhAliveAtSet ω t).indicator (fun _ ↦ (1 : ℝ≥0∞)) [] = 0 :=
    Set.indicator_of_notMem (by simp [ht.not_gt]) _
  rw [hnil, zero_add, tsum_eq_sum (s := Finset.range (ω []).1)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [bhPopCount_def]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : v ∈ bhAliveAtSet (bhShift [i] ω) (t - (ω []).2)
    · rw [Set.indicator_of_mem hv,
        Set.indicator_of_mem (cons_mem_bhAliveAtSet_iff.mpr ⟨Finset.mem_range.mp hi, ht, hv⟩)]
    · rw [Set.indicator_of_notMem hv,
        Set.indicator_of_notMem fun h ↦ hv (cons_mem_bhAliveAtSet_iff.mp h).2.2]
  · intro i hi
    refine tsum_eq_zero_iff.mpr fun v ↦ Set.indicator_of_notMem ?_ _
    simp [Finset.mem_range.not.mp hi]

/-- At or after the root's death time, `bhBornCount ω t` satisfies the branching recursion. -/
theorem bhBornCount_of_rootLifetime_le {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (ht : (ω []).2 ≤ t) :
    bhBornCount ω t =
      1 + ∑ i ∈ Finset.range (ω []).1, bhBornCount (bhShift [i] ω) (t - (ω []).2) := by
  rw [bhBornCount_def, tsum_list_eq_nil_add_sum]
  have hnil : (bhBornBySet ω t).indicator (fun _ ↦ (1 : ℝ≥0∞)) [] = 1 :=
    Set.indicator_of_mem (nil_mem_bhBornBySet ω t) _
  rw [hnil, tsum_eq_sum (s := Finset.range (ω []).1)]
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [bhBornCount_def]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : v ∈ bhBornBySet (bhShift [i] ω) (t - (ω []).2)
    · rw [Set.indicator_of_mem hv,
        Set.indicator_of_mem (cons_mem_bhBornBySet_iff.mpr ⟨Finset.mem_range.mp hi, ht, hv⟩)]
    · rw [Set.indicator_of_notMem hv,
        Set.indicator_of_notMem fun h ↦ hv (cons_mem_bhBornBySet_iff.mp h).2.2]
  · intro i hi
    refine tsum_eq_zero_iff.mpr fun v ↦ Set.indicator_of_notMem ?_ _
    simp [Finset.mem_range.not.mp hi]

/-- Natural-valued count of nodes born at or before time `t` (`0` on explosive paths). -/
def bhBornSize (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : ℕ := ⌊(bhBornCount ω t).toReal⌋₊

/-- Definitional unfolding of `ProbabilityTheory.bhBornSize`. -/
theorem bhBornSize_def (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhBornSize ω t = ⌊(bhBornCount ω t).toReal⌋₊ := rfl

@[fun_prop]
theorem measurable_uncurry_bhBornSize :
    Measurable (fun p : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 ↦ bhBornSize p.1 p.2) :=
  measurable_uncurry_bhBornCount.ennreal_toReal.nat_floor

@[fun_prop]
theorem measurable_bhBornSize (t : ℝ≥0) : Measurable (fun ω ↦ bhBornSize ω t) :=
  measurable_uncurry_bhBornSize.comp (measurable_id.prodMk measurable_const)

/-- When `bhBornCount ω t < ⊤`, `(bhBornSize ω t : ℝ≥0∞) = bhBornCount ω t`. -/
theorem natCast_bhBornSize_of_lt_top {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (h : bhBornCount ω t < ⊤) :
    (bhBornSize ω t : ℝ≥0∞) = bhBornCount ω t := by
  have hfin := (bhBornCount_lt_top_iff_finite ω t).mp h
  have hcard : bhBornCount ω t = ((bhBornBySet ω t).ncard : ℝ≥0∞) := by
    simpa [bhBornCount_def] using tsum_indicator_one_eq_ncard_of_finite hfin
  simp [bhBornSize_def, hcard]

/-- Natural-valued population size $N_t(\omega)$ at time `t` (`0` on explosive paths). -/
def bhPopSize (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : ℕ := ⌊(bhPopCount ω t).toReal⌋₊

/-- Definitional unfolding of `ProbabilityTheory.bhPopSize`. -/
theorem bhPopSize_def (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhPopSize ω t = ⌊(bhPopCount ω t).toReal⌋₊ := rfl

@[fun_prop]
theorem measurable_uncurry_bhPopSize :
    Measurable (fun p : (List ℕ → ℕ × ℝ≥0) × ℝ≥0 ↦ bhPopSize p.1 p.2) :=
  measurable_uncurry_bhPopCount.ennreal_toReal.nat_floor

@[fun_prop]
theorem measurable_bhPopSize (t : ℝ≥0) : Measurable (fun ω ↦ bhPopSize ω t) :=
  measurable_uncurry_bhPopSize.comp (measurable_id.prodMk measurable_const)

/-- When `bhPopCount ω t < ⊤`, `(bhPopSize ω t : ℝ≥0∞) = bhPopCount ω t`. -/
theorem natCast_bhPopSize_of_lt_top {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (h : bhPopCount ω t < ⊤) :
    (bhPopSize ω t : ℝ≥0∞) = bhPopCount ω t := by
  have hfin := (bhPopCount_lt_top_iff_finite ω t).mp h
  have hcard : bhPopCount ω t = ((bhAliveAtSet ω t).ncard : ℝ≥0∞) := by
    simpa [bhPopCount_def] using tsum_indicator_one_eq_ncard_of_finite hfin
  simp [bhPopSize_def, hcard]

/-- When `bhPopCount ω t < ⊤`, `bhPopSize ω t` equals `(bhAliveAtSet ω t).ncard`. -/
theorem bhPopSize_eq_ncard_of_lt_top {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (h : bhPopCount ω t < ⊤) :
    bhPopSize ω t = (bhAliveAtSet ω t).ncard := by
  have hfin := (bhPopCount_lt_top_iff_finite ω t).mp h
  have hcard : bhPopCount ω t = ((bhAliveAtSet ω t).ncard : ℝ≥0∞) := by
    simpa [bhPopCount_def] using tsum_indicator_one_eq_ncard_of_finite hfin
  simp [bhPopSize_def, hcard]

/-- Before the root dies (`t < (ω []).2`), the natural population size equals `1`. -/
theorem bhPopSize_of_lt_rootLifetime {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (ht : t < (ω []).2) :
    bhPopSize ω t = 1 := by
  simp [bhPopSize_def, bhPopCount_of_lt_rootLifetime ht]

/-- At or after the root's death time on a nonexplosive path, `bhPopSize ω t` equals the sum of the
child subtree population sizes at time `t - (ω []).2`. -/
theorem bhPopSize_of_rootLifetime_le_of_lt_top {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (ht : (ω []).2 ≤ t) (hfin : bhPopCount ω t < ⊤) :
    bhPopSize ω t = ∑ i ∈ Finset.range (ω []).1, bhPopSize (bhShift [i] ω) (t - (ω []).2) := by
  have hsum := bhPopCount_of_rootLifetime_le ht
  have hsub : ∀ i ∈ Finset.range (ω []).1, bhPopCount (bhShift [i] ω) (t - (ω []).2) < ⊤ :=
    fun i hi ↦ lt_of_le_of_lt (by
      rw [hsum]
      exact Finset.single_le_sum (f := fun j ↦ bhPopCount (bhShift [j] ω) (t - (ω []).2))
        (fun _ _ ↦ zero_le) hi) hfin
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [natCast_bhPopSize_of_lt_top hfin, hsum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (natCast_bhPopSize_of_lt_top (hsub i hi)).symm

/-- When every first-generation child has positive lifetime, `bhPopSize ω (ω []).2 = (ω []).1`. -/
theorem bhPopSize_rootLifetime_eq {ω : List ℕ → ℕ × ℝ≥0} (hpos : ∀ i < (ω []).1, 0 < (ω [i]).2) :
    bhPopSize ω (ω []).2 = (ω []).1 := by
  have halive := bhAliveAtSet_rootLifetime_eq hpos
  have hfin : (bhAliveAtSet ω (ω []).2).Finite := by
    rw [halive]
    exact (Set.finite_lt_nat (ω []).1).image _
  rw [bhPopSize_eq_ncard_of_lt_top ((bhPopCount_lt_top_iff_finite ω (ω []).2).mpr hfin), halive,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ List.singleton_inj.mp h)]
  have hrange : {i : ℕ | i < (ω []).1} = (Finset.range (ω []).1 : Set ℕ) := by ext; simp
  rw [hrange, Set.ncard_coe_finset, Finset.card_range]

/-- Finite set of Ulam–Harris nodes alive at time `t` (`∅` if infinite). -/
def bhAliveFinset (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) : Finset (List ℕ) := by
  classical exact if h : (bhAliveAtSet ω t).Finite then h.toFinset else ∅

/-- On finite-population paths (`bhPopCount ω t < ⊤`), `bhAliveFinset ω t` matches
`bhAliveAtSet ω t` exactly. -/
theorem mem_bhAliveFinset {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0} (hfin : bhPopCount ω t < ⊤)
    {u : List ℕ} : u ∈ bhAliveFinset ω t ↔ u ∈ bhAliveAtSet ω t := by
  classical
  have hf : (bhAliveAtSet ω t).Finite := (bhPopCount_lt_top_iff_finite ω t).mp hfin
  simp [bhAliveFinset, hf]

/-- On finite-population paths (`bhPopCount ω t < ⊤`),
`(bhAliveFinset ω t).card = bhPopSize ω t`. -/
theorem card_bhAliveFinset_eq_bhPopSize {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hfin : bhPopCount ω t < ⊤) : (bhAliveFinset ω t).card = bhPopSize ω t := by
  classical
  have hf : (bhAliveAtSet ω t).Finite := (bhPopCount_lt_top_iff_finite ω t).mp hfin
  rw [bhPopSize_eq_ncard_of_lt_top hfin, Set.ncard_eq_toFinset_card (bhAliveAtSet ω t) hf]
  simp [bhAliveFinset, hf]

/-- Root-subtree decomposition of `ProbabilityTheory.bhAliveFinset` when `(ω []).2 ≤ t`. -/
theorem bhAliveFinset_of_rootLifetime_le {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (ht : (ω []).2 ≤ t) (hfin : bhPopCount ω t < ⊤) :
    bhAliveFinset ω t = (Finset.range (ω []).1).biUnion fun i ↦
      (bhAliveFinset (bhShift [i] ω) (t - (ω []).2)).map
        ⟨fun u ↦ i :: u, List.cons_injective⟩ := by
  have hsum := bhPopCount_of_rootLifetime_le ht
  have hsub : ∀ i ∈ Finset.range (ω []).1, bhPopCount (bhShift [i] ω) (t - (ω []).2) < ⊤ :=
    fun i hi ↦ lt_of_le_of_lt (by
      rw [hsum]
      exact Finset.single_le_sum (f := fun j ↦ bhPopCount (bhShift [j] ω) (t - (ω []).2))
        (fun _ _ ↦ zero_le) hi) hfin
  ext u
  simp only [mem_bhAliveFinset hfin, Finset.mem_biUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  cases u with
  | nil => simp [ht.not_gt]
  | cons i v =>
    rw [cons_mem_bhAliveAtSet_iff]
    constructor
    · rintro ⟨hi, _, hv⟩
      exact ⟨i, Finset.mem_range.mpr hi, v,
        (mem_bhAliveFinset (hsub i (Finset.mem_range.mpr hi))).mpr hv, rfl⟩
    · rintro ⟨j, hj, w, hw, heq⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact ⟨Finset.mem_range.mp hj, ht, (mem_bhAliveFinset (hsub j hj)).mp hw⟩

end AliveSetsAndCounts

/-! ### 3. Product tree measure and root–subtree disintegration -/

section TreeMeasure

/-- Homogeneous Bellman–Harris product tree measure `⊗_u (ν.prod μ)` on
`List ℕ → ℕ × ℝ≥0`. -/
def bhTreeMeasure (ν : Measure ℕ) (μ : Measure ℝ≥0) : Measure (List ℕ → ℕ × ℝ≥0) :=
  Measure.infinitePi fun _ : List ℕ ↦ ν.prod μ

/-- Definitional unfolding of `ProbabilityTheory.bhTreeMeasure`. -/
theorem bhTreeMeasure_def (ν : Measure ℕ) (μ : Measure ℝ≥0) :
    bhTreeMeasure ν μ = Measure.infinitePi fun _ : List ℕ ↦ ν.prod μ := rfl

instance instIsProbabilityMeasureBhTreeMeasure (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (bhTreeMeasure ν μ) := by
  rw [bhTreeMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω u` pushes `bhTreeMeasure ν μ` onto `ν.prod μ`. -/
theorem measurePreserving_eval_bhTreeMeasure (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (u : List ℕ) :
    MeasurePreserving (fun ω : List ℕ → ℕ × ℝ≥0 ↦ ω u) (bhTreeMeasure ν μ) (ν.prod μ) :=
  measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ ν.prod μ) u

@[simp]
theorem bhTreeMeasure_map_eval (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (u : List ℕ) :
    (bhTreeMeasure ν μ).map (fun ω : List ℕ → ℕ × ℝ≥0 ↦ ω u) = ν.prod μ :=
  (measurePreserving_eval_bhTreeMeasure ν μ u).map_eq

/-- Coordinate pairs `(ω u)` are mutually independent under `bhTreeMeasure ν μ`. -/
theorem iIndepFun_eval_bhTreeMeasure (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    iIndepFun (fun u (ω : List ℕ → ℕ × ℝ≥0) ↦ ω u) (bhTreeMeasure ν μ) :=
  iIndepFun_infinitePi (P := fun _ : List ℕ ↦ ν.prod μ) (X := fun _ z ↦ z)
    (fun _ ↦ measurable_id)

/-- Subtree shift `bhShift v` preserves `ProbabilityTheory.bhTreeMeasure`. -/
theorem measurePreserving_bhShift_bhTreeMeasure (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (v : List ℕ) :
    MeasurePreserving (bhShift v) (bhTreeMeasure ν μ) (bhTreeMeasure ν μ) where
  measurable := measurable_bhShift v
  map_eq := by
    rw [show bhShift v = fun ω u ↦ ω (v ++ u) from rfl, bhTreeMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ ν.prod μ)
      (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)

@[simp, grind =]
theorem bhTreeMeasure_map_bhShift (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (v : List ℕ) :
    (bhTreeMeasure ν μ).map (bhShift v) = bhTreeMeasure ν μ :=
  (measurePreserving_bhShift_bhTreeMeasure ν μ v).map_eq

/-- Pushing `bhTreeMeasure ν μ` forward along `bhOffspring` yields `gwTreeMeasure ν`. -/
@[simp, grind =]
theorem bhTreeMeasure_map_bhOffspring (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    (bhTreeMeasure ν μ).map bhOffspring = gwTreeMeasure ν := by
  have hbo : bhOffspring = fun ω u ↦ (ω u).1 := rfl
  rw [bhTreeMeasure_def, gwTreeMeasure_def, hbo,
    Measure.infinitePi_map_pi (fun _ : List ℕ ↦ ν.prod μ) (f := fun _ z ↦ z.1)
      (fun _ ↦ measurable_fst)]
  simp [Measure.map_fst_prod]

private def bhRootSubtreeCons (p : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0)) :
    List ℕ → ℕ × ℝ≥0
  | [] => p.1
  | i :: u => p.2 i u

private lemma measurable_bhRootSubtreeCons : Measurable bhRootSubtreeCons :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_bhRootSubtreeCons (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    ((ν.prod μ).prod (Measure.infinitePi (fun _ : ℕ ↦ bhTreeMeasure ν μ))).map
      bhRootSubtreeCons = bhTreeMeasure ν μ := by
  rw [bhTreeMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let sC : Finset (List ℕ) := s.erase []
  let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set (ℕ × ℝ≥0) := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
    rintro ⟨w, ⟨hw, hh⟩, rfl⟩
    cases w with
    | nil => simp at hh
    | cons j v => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
  have hpre : bhRootSubtreeCons ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨k, g⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, bhRootSubtreeCons] using hk
    | cons i u =>
      have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  rw [Measure.map_apply measurable_bhRootSubtreeCons
      (MeasurableSet.pi s.countable_toSet fun u hu ↦ ht u hu),
    hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ ↦
      MeasurableSet.pi (J i).countable_toSet fun u hu ↦
        ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu)),
    Finset.prod_congr rfl fun i _ ↦
      Measure.infinitePi_pi (fun _ : List ℕ ↦ ν.prod μ) fun u hu ↦
        ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩
      exact (List.cons.inj heq).1.symm
  rw [show (∏ i ∈ I, ∏ u ∈ J i, (ν.prod μ) (t (i :: u))) = ∏ w ∈ sC, (ν.prod μ) (t w) by
    rw [hU, Finset.prod_biUnion hD]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2]]
  by_cases h0 : [] ∈ s
  · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ (ν.prod μ) (t w)) h0
  · simp [S₀, h0, sC]

/-- Root–subtree disintegration for `ProbabilityTheory.bhTreeMeasure`:
$(\omega([]), (\theta_{[i]} \omega)_{i \in \mathbb{N}}) \sim (\nu \otimes \mu) \otimes
\bigotimes_{i} \mathrm{BH}(\nu, \mu)$. -/
theorem bhTreeMeasure_map_root_shift (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    (bhTreeMeasure ν μ).map (fun ω ↦ (ω [], fun i : ℕ ↦ bhShift [i] ω)) =
      (ν.prod μ).prod (Measure.infinitePi fun _ : ℕ ↦ bhTreeMeasure ν μ) := by
  have hm : Measurable (fun ω : List ℕ → ℕ × ℝ≥0 ↦ (ω [], fun i : ℕ ↦ bhShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_bhShift [i])
  nth_rw 1 [← map_bhRootSubtreeCons ν μ]
  rw [Measure.map_map hm measurable_bhRootSubtreeCons,
    show (fun ω : List ℕ → ℕ × ℝ≥0 ↦ (ω [], fun i : ℕ ↦ bhShift [i] ω)) ∘ bhRootSubtreeCons = id
      from funext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ rfl), Measure.map_id]

end TreeMeasure

/-! ### 4. Exponential generation bound, nonexplosion, moments, and right continuity -/

section NonexplosionAndMoments

/-- Whenever $m \cdot \mu(\{0\}) < 1$, dominated convergence provides $\theta > 0$
with $m \int_{\mathbb{R}_{\ge 0}} e^{-\theta t}\,\mathrm{d}\mu(t) < 1$. -/
theorem exists_exp_decay_lt_one (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {m : ℝ}
    (h0 : m * μ.real {0} < 1) :
    ∃ θ : ℝ, 0 < θ ∧ m * (∫ t : ℝ≥0, Real.exp (-θ * (t : ℝ)) ∂μ) < 1 := by
  let g : ℝ → ℝ≥0 → ℝ := fun θ t ↦ Real.exp (-θ * (t : ℝ))
  let lim : ℝ≥0 → ℝ := ({0} : Set ℝ≥0).indicator (fun _ ↦ 1)
  have hbound : ∀ᶠ θ : ℝ in atTop, ∀ᵐ t : ℝ≥0 ∂μ, ‖g θ t‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
    filter_upwards with t
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) t.coe_nonneg
  have hlim : ∀ᵐ t : ℝ≥0 ∂μ, Tendsto (fun θ ↦ g θ t) atTop (𝓝 (lim t)) := by
    filter_upwards with t
    by_cases ht : t = 0
    · subst ht; simp [g, lim]
    · have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      have hneg : Tendsto (fun θ : ℝ ↦ -θ * (t : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_mul_const htpos
      rw [show (fun θ ↦ g θ t) = Real.exp ∘ fun θ ↦ -θ * (t : ℝ) from rfl,
        show lim t = 0 by simp [lim, ht]]
      exact Real.tendsto_exp_atBot.comp hneg
  have htend_int : Tendsto (fun θ : ℝ ↦ ∫ t : ℝ≥0, g θ t ∂μ) atTop (𝓝 (∫ t : ℝ≥0, lim t ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ≥0 ↦ (1 : ℝ))
      (Eventually.of_forall fun θ ↦ (by fun_prop : Measurable (g θ)).aestronglyMeasurable)
      hbound (integrable_const (1 : ℝ)) hlim
  have hval : ∫ t : ℝ≥0, lim t ∂μ = μ.real {0} := by
    rw [show lim = ({0} : Set ℝ≥0).indicator 1 from rfl,
      integral_indicator_one (measurableSet_singleton (0 : ℝ≥0))]
  rw [hval] at htend_int
  obtain ⟨θ, hpos, hlt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((htend_int.const_mul m).eventually (Iio_mem_nhds h0))).exists
  exact ⟨θ, hpos, hlt⟩

/-- Exponentially weighted generation-$n$ sum $\sum_{u \in L_n(\omega)} e^{-\theta B_u(\omega)}$. -/
def bhExpGenWeight (θ : ℝ) (ω : List ℕ → ℕ × ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑ u ∈ ulamHarrisGenFinset (bhOffspring ω) n,
    ENNReal.ofReal (Real.exp (-θ * (bhBirthTime ω u : ℝ)))

theorem bhExpGenWeight_def (θ : ℝ) (ω : List ℕ → ℕ × ℝ≥0) (n : ℕ) :
    bhExpGenWeight θ ω n = ∑ u ∈ ulamHarrisGenFinset (bhOffspring ω) n,
      ENNReal.ofReal (Real.exp (-θ * (bhBirthTime ω u : ℝ))) := rfl

@[simp, grind =]
theorem bhExpGenWeight_zero (θ : ℝ) (ω : List ℕ → ℕ × ℝ≥0) : bhExpGenWeight θ ω 0 = 1 := by
  simp [bhExpGenWeight_def]

@[simp, grind =]
theorem bhExpGenWeight_succ (θ : ℝ) (ω : List ℕ → ℕ × ℝ≥0) (n : ℕ) :
    bhExpGenWeight θ ω (n + 1) =
      ENNReal.ofReal (Real.exp (-θ * ((ω []).2 : ℝ))) *
        ∑ i ∈ Finset.range (ω []).1, bhExpGenWeight θ (bhShift [i] ω) n := by
  rw [bhExpGenWeight_def, ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_map, Function.Embedding.coeFn_mk, bhExpGenWeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, bhBirthTime_cons]
    congr 2; push_cast; ring
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hwi hwj
    rcases hwi with ⟨u, _, rfl⟩
    rcases hwj with ⟨v, _, heq⟩
    exact (List.cons.inj heq).1.symm

/-- Measurability of `ProbabilityTheory.bhExpGenWeight θ · n` for every `θ` and `n`. -/
@[fun_prop]
theorem measurable_bhExpGenWeight (θ : ℝ) (n : ℕ) :
    Measurable (fun ω ↦ bhExpGenWeight θ ω n) := by
  induction n with
  | zero => simp only [bhExpGenWeight_zero]; exact measurable_const
  | succ n ih =>
    have hcomp : (fun ω : List ℕ → ℕ × ℝ≥0 ↦ bhExpGenWeight θ ω (n + 1)) =
        fun ω ↦ ENNReal.ofReal (Real.exp (-θ * ((ω []).2 : ℝ))) *
          ∑' i : ℕ, if i < (ω []).1 then bhExpGenWeight θ (bhShift [i] ω) n else 0 := by
      funext ω
      rw [bhExpGenWeight_succ]
      congr 1
      rw [tsum_eq_sum (s := Finset.range (ω []).1) fun i hi ↦ by simp [Finset.mem_range.not.mp hi]]
      exact (Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]).symm
    rw [hcomp]
    refine (((measurable_snd.comp (measurable_pi_apply [])).coe_nnreal_real.const_mul
      (-θ)).exp.ennreal_ofReal).mul (Measurable.tsum fun i ↦ Measurable.ite ?_
      (ih.comp (measurable_bhShift [i])) measurable_const)
    exact measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply []))

/-- Expected exponential generation weight equals `(ENNReal.ofReal r) ^ n`, where
`r = offspringMean ν * ∫ exp (-θ * t) dμ`. -/
theorem lintegral_bhExpGenWeight (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    ∫⁻ ω, bhExpGenWeight θ ω n ∂bhTreeMeasure ν μ =
      (ENNReal.ofReal (offspringMean ν * ∫ t : ℝ≥0, Real.exp (-θ * (t : ℝ)) ∂μ)) ^ n := by
  set r : ℝ := offspringMean ν * ∫ t : ℝ≥0, Real.exp (-θ * (t : ℝ)) ∂μ
  have hint_exp : Integrable (fun t : ℝ≥0 ↦ Real.exp (-θ * (t : ℝ))) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) t.coe_nonneg)
  have hr_eq : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
      (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-θ * (t : ℝ))) ∂μ) = ENNReal.ofReal r := by
    simp_rw [← ENNReal.ofReal_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal (HasFiniteOffspringMean.integrable_natCast (μ := ν))
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_exp
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← offspringMean_def ν, ← ENNReal.ofReal_mul (offspringMean_nonneg ν)]
  induction n with
  | zero => simp
  | succ n ih =>
    let P := bhTreeMeasure ν μ
    let f : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (Real.exp (-θ * (z.1.2 : ℝ))) *
        ∑ i ∈ Finset.range z.1.1, bhExpGenWeight θ (z.2 i) n
    have hm1 : Measurable (fun ω : List ℕ → ℕ × ℝ≥0 ↦ (ω [], fun i : ℕ ↦ bhShift [i] ω)) :=
      (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_bhShift [i])
    have hf : Measurable f := by
      have hf_eq : f = fun z ↦ ENNReal.ofReal (Real.exp (-θ * (z.1.2 : ℝ))) *
          ∑' i : ℕ, if i < z.1.1 then bhExpGenWeight θ (z.2 i) n else 0 := by
        funext z
        dsimp [f]
        congr 1
        rw [tsum_eq_sum (s := Finset.range z.1.1) fun i hi ↦ by simp [Finset.mem_range.not.mp hi]]
        exact (Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]).symm
      rw [hf_eq]
      refine ((measurable_snd.comp measurable_fst).coe_nnreal_real.const_mul
        (-θ)).exp.ennreal_ofReal.mul (Measurable.tsum fun i ↦ Measurable.ite ?_
        ((measurable_bhExpGenWeight θ n).comp ((measurable_pi_apply i).comp measurable_snd))
        measurable_const)
      exact measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    have hcomp : (fun ω ↦ bhExpGenWeight θ ω (n + 1)) =
        fun ω ↦ f (ω [], fun i : ℕ ↦ bhShift [i] ω) := funext fun ω ↦ bhExpGenWeight_succ θ ω n
    rw [hcomp, ← lintegral_map hf hm1, bhTreeMeasure_map_root_shift ν μ]
    have hinner : ∀ p : ℕ × ℝ≥0,
        (∫⁻ g : ℕ → List ℕ → ℕ × ℝ≥0,
          ENNReal.ofReal (Real.exp (-θ * (p.2 : ℝ))) *
            ∑ i ∈ Finset.range p.1, bhExpGenWeight θ (g i) n
          ∂Measure.infinitePi fun _ : ℕ ↦ P) =
          ENNReal.ofReal (Real.exp (-θ * (p.2 : ℝ))) * ((p.1 : ℝ≥0∞) * (ENNReal.ofReal r) ^ n) := by
      intro p
      have hmeas_sum : ∀ i, Measurable fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦
          bhExpGenWeight θ (g i) n :=
        fun i ↦ (measurable_bhExpGenWeight θ n).comp (measurable_pi_apply i)
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hmeas_sum i),
        lintegral_finsetSum _ fun i _ ↦ hmeas_sum i]
      congr 1
      have hterm : ∀ i : ℕ, (∫⁻ g, bhExpGenWeight θ (g i) n ∂Measure.infinitePi fun _ : ℕ ↦ P) =
          (ENNReal.ofReal r) ^ n := fun i ↦ by
        rw [← lintegral_map (measurable_bhExpGenWeight θ n) (measurable_pi_apply i),
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).map_eq, ih]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [lintegral_prod _ hf.aemeasurable]
    have hprod_eq :
        (∫⁻ p : ℕ × ℝ≥0, ∫⁻ g : ℕ → List ℕ → ℕ × ℝ≥0, f (p, g)
          ∂Measure.infinitePi fun _ : ℕ ↦ P ∂ν.prod μ) =
        ∫⁻ p : ℕ × ℝ≥0,
          ENNReal.ofReal (Real.exp (-θ * (p.2 : ℝ))) * ((p.1 : ℝ≥0∞) * (ENNReal.ofReal r) ^ n)
          ∂ν.prod μ := lintegral_congr fun p ↦ hinner p
    rw [hprod_eq]
    have hp_meas : Measurable (fun p : ℕ × ℝ≥0 ↦
        ENNReal.ofReal (Real.exp (-θ * (p.2 : ℝ))) * ((p.1 : ℝ≥0∞) * (ENNReal.ofReal r) ^ n)) :=
      (measurable_snd.coe_nnreal_real.const_mul (-θ) |>.exp |>.ennreal_ofReal).mul
        (((measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp measurable_fst).mul
          measurable_const)
    rw [lintegral_prod _ hp_meas.aemeasurable]
    calc ∫⁻ k : ℕ, ∫⁻ τ : ℝ≥0,
          ENNReal.ofReal (Real.exp (-θ * (τ : ℝ))) * ((k : ℝ≥0∞) * (ENNReal.ofReal r) ^ n) ∂μ ∂ν
        = ∫⁻ k : ℕ, ((k : ℝ≥0∞) * (ENNReal.ofReal r) ^ n) *
            ∫⁻ τ : ℝ≥0, ENNReal.ofReal (Real.exp (-θ * (τ : ℝ))) ∂μ ∂ν := by
          refine lintegral_congr fun k ↦ ?_
          rw [lintegral_mul_const _ (by fun_prop), mul_comm]
      _ = ((∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
            ∫⁻ τ : ℝ≥0, ENNReal.ofReal (Real.exp (-θ * (τ : ℝ))) ∂μ) * (ENNReal.ofReal r) ^ n := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop)]
          ring
      _ = (ENNReal.ofReal r) ^ (n + 1) := by rw [hr_eq, pow_succ']

/-- Pointwise exponential domination of `bhBornCount ω t` by `∑' n, bhExpGenWeight θ ω n`. -/
theorem bhBornCount_le_exp_mul_tsum_bhExpGenWeight {θ : ℝ} (hθ : 0 ≤ θ)
    (ω : List ℕ → ℕ × ℝ≥0) (t : ℝ≥0) :
    bhBornCount ω t ≤
      ENNReal.ofReal (Real.exp (θ * (t : ℝ))) * ∑' n : ℕ, bhExpGenWeight θ ω n := by
  have hpt : ∀ u : List ℕ, (bhBornBySet ω t).indicator (fun _ ↦ (1 : ℝ≥0∞)) u ≤
      ENNReal.ofReal (Real.exp (θ * (t : ℝ))) * ∑' n : ℕ,
        if u ∈ ulamHarrisGenFinset (bhOffspring ω) n then
          ENNReal.ofReal (Real.exp (-θ * (bhBirthTime ω u : ℝ))) else 0 := by
    intro u
    by_cases hu : u ∈ bhBornBySet ω t
    · rw [Set.indicator_of_mem hu]
      rw [bhBornBySet_def, mem_ofPred_eq] at hu
      have hgen : u ∈ ulamHarrisGenFinset (bhOffspring ω) u.length :=
        mem_ulamHarrisGenFinset.mpr ⟨rfl, hu.1⟩
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (θ * (t : ℝ))) *
          ENNReal.ofReal (Real.exp (-θ * (bhBirthTime ω u : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.one_le_exp_iff]
        have hle : (bhBirthTime ω u : ℝ) ≤ (t : ℝ) := hu.2
        nlinarith
      refine h1.trans (mul_le_mul_right ?_ _)
      refine le_trans ?_ (le_tsum _ u.length)
      simp [hgen]
    · rw [Set.indicator_of_notMem hu]
      exact zero_le
  rw [bhBornCount_def]
  refine (tsum_le_tsum hpt).trans_eq ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_comm]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_eq_sum (s := ulamHarrisGenFinset (bhOffspring ω) n) fun u hu ↦ by simp [hu]]
  exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]

/-- Under `HasFiniteOffspringMean ν` and `offspringMean ν * μ.real {0} < 1`, if `θ > 0` satisfies
`r = offspringMean ν * ∫ exp (-θ * t) dμ < 1`, then
`∫⁻ bhBornCount · t ≤ ofReal (exp (θ t) / (1 - r))`. -/
theorem lintegral_bhBornCount_le (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : offspringMean ν * (∫ t : ℝ≥0, Real.exp (-θ * (t : ℝ)) ∂μ) < 1) (t : ℝ≥0) :
    ∫⁻ ω, bhBornCount ω t ∂bhTreeMeasure ν μ ≤
      ENNReal.ofReal (Real.exp (θ * (t : ℝ)) /
        (1 - offspringMean ν * ∫ t : ℝ≥0, Real.exp (-θ * (t : ℝ)) ∂μ)) := by
  set r : ℝ := offspringMean ν * ∫ t : ℝ≥0, Real.exp (-θ * (t : ℝ)) ∂μ
  have hr_nn : 0 ≤ r := mul_nonneg (offspringMean_nonneg ν)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hsum_w : ∫⁻ ω, (∑' n : ℕ, bhExpGenWeight θ ω n) ∂bhTreeMeasure ν μ =
      ENNReal.ofReal (1 / (1 - r)) := by
    rw [lintegral_tsum fun n ↦ (measurable_bhExpGenWeight θ n).aemeasurable]
    simp_rw [lintegral_bhExpGenWeight ν μ hθ]
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_nn,
      one_div, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr)]
  calc ∫⁻ ω, bhBornCount ω t ∂bhTreeMeasure ν μ
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (t : ℝ))) *
          ∑' n : ℕ, bhExpGenWeight θ ω n ∂bhTreeMeasure ν μ :=
        lintegral_mono (bhBornCount_le_exp_mul_tsum_bhExpGenWeight hθ · t)
    _ = ENNReal.ofReal (Real.exp (θ * (t : ℝ))) * ENNReal.ofReal (1 / (1 - r)) := by
        rw [lintegral_const_mul _ (Measurable.tsum fun n ↦ measurable_bhExpGenWeight θ n), hsum_w]
    _ = ENNReal.ofReal (Real.exp (θ * (t : ℝ)) / (1 - r)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, one_div, div_eq_mul_inv]

/-- Simultaneous almost-sure nonexplosion for all times `t : ℝ≥0`: under finite offspring mean
`m` and `m * μ.real {0} < 1`, almost every tree has finite `bhBornCount ω t` for all `t`. -/
theorem ae_forall_bhBornCount_lt_top (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    ∀ᵐ ω ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0, bhBornCount ω t < ⊤ := by
  obtain ⟨θ, hθ, hr⟩ := exists_exp_decay_lt_one μ h0
  set r : ℝ := offspringMean ν * ∫ t : ℝ≥0, Real.exp (-θ * (t : ℝ)) ∂μ
  have hr_nn : 0 ≤ r := mul_nonneg (offspringMean_nonneg ν)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hsum_w : ∫⁻ ω, (∑' n : ℕ, bhExpGenWeight θ ω n) ∂bhTreeMeasure ν μ =
      ENNReal.ofReal (1 / (1 - r)) := by
    rw [lintegral_tsum fun n ↦ (measurable_bhExpGenWeight θ n).aemeasurable]
    simp_rw [lintegral_bhExpGenWeight ν μ hθ.le]
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_nn,
      one_div, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr)]
  have hae : ∀ᵐ ω ∂bhTreeMeasure ν μ, (∑' n : ℕ, bhExpGenWeight θ ω n) < ⊤ :=
    ae_lt_top (Measurable.tsum fun n ↦ measurable_bhExpGenWeight θ n)
      (hsum_w ▸ ENNReal.ofReal_lt_top).ne
  filter_upwards [hae] with ω hω t
  exact (bhBornCount_le_exp_mul_tsum_bhExpGenWeight hθ.le ω t).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω)

/-- Simultaneous almost-sure finiteness of `bhBornBySet ω t` for all `t : ℝ≥0`. -/
theorem ae_forall_bhBornBySet_finite (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    ∀ᵐ ω ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0, (bhBornBySet ω t).Finite := by
  filter_upwards [ae_forall_bhBornCount_lt_top ν μ h0] with ω hω t
  exact (bhBornCount_lt_top_iff_finite ω t).mp (hω t)

/-- Simultaneous almost-sure finiteness of `bhPopCount ω t` for all `t : ℝ≥0`. -/
theorem ae_forall_bhPopCount_lt_top (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    ∀ᵐ ω ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0, bhPopCount ω t < ⊤ := by
  filter_upwards [ae_forall_bhBornCount_lt_top ν μ h0] with ω hω t
  exact (bhPopCount_le_bhBornCount ω t).trans_lt (hω t)

/-- Simultaneous almost-sure finiteness of `bhAliveAtSet ω t` for all `t : ℝ≥0`. -/
theorem ae_forall_bhAliveAtSet_finite (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    ∀ᵐ ω ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0, (bhAliveAtSet ω t).Finite := by
  filter_upwards [ae_forall_bhPopCount_lt_top ν μ h0] with ω hω t
  exact (bhPopCount_lt_top_iff_finite ω t).mp (hω t)

/-- Simultaneous almost-sure agreement `(bhPopSize ω t : ℝ≥0∞) = bhPopCount ω t`. -/
theorem ae_forall_natCast_bhPopSize_eq (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    ∀ᵐ ω ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0, (bhPopSize ω t : ℝ≥0∞) = bhPopCount ω t := by
  filter_upwards [ae_forall_bhPopCount_lt_top ν μ h0] with ω hω t
  exact natCast_bhPopSize_of_lt_top (hω t)

/-- Integrability of `(bhBornSize · t : ℝ)` at every time `t : ℝ≥0` under the nonexplosion
condition. -/
theorem integrable_bhBornSize (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) (t : ℝ≥0) :
    Integrable (fun ω ↦ (bhBornSize ω t : ℝ)) (bhTreeMeasure ν μ) := by
  obtain ⟨θ, hθ, hr⟩ := exists_exp_decay_lt_one μ h0
  have hmeas : Measurable (fun ω ↦ (bhBornSize ω t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_bhBornSize t)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ ω, ‖(bhBornSize ω t : ℝ)‖ₑ ∂bhTreeMeasure ν μ
      = ∫⁻ ω, (bhBornSize ω t : ℝ≥0∞) ∂bhTreeMeasure ν μ := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∫⁻ ω, bhBornCount ω t ∂bhTreeMeasure ν μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_forall_bhBornCount_lt_top ν μ h0] with ω hω
        rw [natCast_bhBornSize_of_lt_top (hω t)]
    _ < ⊤ := (lintegral_bhBornCount_le ν μ hθ.le hr t).trans_lt ENNReal.ofReal_lt_top

/-- Integrability of `(bhPopSize · t : ℝ)` at every time `t : ℝ≥0` under the nonexplosion
condition. -/
theorem integrable_bhPopSize (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) (t : ℝ≥0) :
    Integrable (fun ω ↦ (bhPopSize ω t : ℝ)) (bhTreeMeasure ν μ) := by
  have hmeas : Measurable (fun ω ↦ (bhPopSize ω t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_bhPopSize t)
  refine (integrable_bhBornSize ν μ h0 t).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_forall_bhBornCount_lt_top ν μ h0,
    ae_forall_bhPopCount_lt_top ν μ h0] with ω hb hp
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  norm_cast
  rw [← Nat.cast_le (α := ℝ≥0∞), natCast_bhPopSize_of_lt_top (hp t),
    natCast_bhBornSize_of_lt_top (hb t)]
  exact bhPopCount_le_bhBornCount ω t

private lemma eventuallyEq_bhAliveAtSet_nhdsGE_of_finite {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hfin : (bhBornBySet ω (t + 1)).Finite) :
    ∀ᶠ s in 𝓝[≥] t, bhPopSize ω s = bhPopSize ω t := by
  let S : Finset (List ℕ) := hfin.toFinset
  let births : Finset ℝ≥0 := (S.image (bhBirthTime ω)).filter (t < ·)
  let deaths : Finset ℝ≥0 := (S.image (bhDeathTime ω)).filter (t < ·)
  let upper : Finset ℝ≥0 := insert (t + 1) (births ∪ deaths)
  have hup_gt : ∀ x ∈ upper, t < x := fun x hx ↦ by
    simp only [upper, births, deaths, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter] at hx
    rcases hx with rfl | ⟨_, h⟩ | ⟨_, h⟩
    · exact lt_add_one t
    · exact h
    · exact h
  have hmin_gt : t < upper.min' (Finset.insert_nonempty _ _) :=
    (Finset.lt_min'_iff _ _).mpr hup_gt
  filter_upwards [Ico_mem_nhdsGE hmin_gt] with s ⟨hts, hsup⟩
  have hlt1 : s < t + 1 := hsup.trans_le (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  have halive_eq : bhAliveAtSet ω s = bhAliveAtSet ω t := by
    ext u
    refine ⟨fun hus ↦ ?_, fun hut ↦ ?_⟩
    · have huS : u ∈ S := (hfin.mem_toFinset).mpr
        (bhBornBySet_mono hlt1.le (bhAliveAtSet_subset_bhBornBySet ω s hus))
      have hb_not : ¬ t < bhBirthTime ω u := by
        intro hgt
        have hlt_b : s < bhBirthTime ω u := hsup.trans_le (Finset.min'_le _ _
          (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huS, hgt⟩))))
        exact hlt_b.not_ge hus.2.1
      have hd_gt : t < bhDeathTime ω u := hts.trans_lt hus.2.2
      exact ⟨hus.1, not_lt.mp hb_not, hd_gt⟩
    · have huS : u ∈ S := (hfin.mem_toFinset).mpr
        (bhBornBySet_mono (le_of_lt (lt_add_one t)) (bhAliveAtSet_subset_bhBornBySet ω t hut))
      have hb_le : bhBirthTime ω u ≤ s := hut.2.1.trans hts
      have hd_gt : s < bhDeathTime ω u := hsup.trans_le (Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huS, hut.2.2⟩))))
      exact ⟨hut.1, hb_le, hd_gt⟩
  simp only [bhPopSize_def, bhPopCount_def, halive_eq]

/-- Almost every Bellman–Harris sample path $t \mapsto N_t(\omega)$ is right-continuous
everywhere on $\mathbb{R}_{\ge 0}$. -/
theorem ae_continuousWithinAt_bhPopSize_Ici (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν * μ.real {0} < 1) :
    ∀ᵐ ω ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s ↦ bhPopSize ω s) (Ici t) t := by
  filter_upwards [ae_forall_bhBornBySet_finite ν μ h0] with ω hω t
  exact tendsto_const_nhds.congr' ((eventuallyEq_bhAliveAtSet_nhdsGE_of_finite (hω (t + 1))).mono
    fun _ hs ↦ hs.symm)

/-- When $\mu(\{0\}) = 0$, the population size immediately at the root's death time
`T₁(ω) = (ω []).2` has law `ν`. -/
theorem hasLaw_bhPopSize_rootLifetime (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hμ0 : μ {0} = 0) :
    HasLaw (fun ω : List ℕ → ℕ × ℝ≥0 ↦ bhPopSize ω (ω []).2) ν (bhTreeMeasure ν μ) := by
  have hpos_all : ∀ u : List ℕ, ∀ᵐ ω ∂bhTreeMeasure ν μ, 0 < (ω u).2 := fun u ↦ by
    rw [ae_iff]
    have hpre : {ω : List ℕ → ℕ × ℝ≥0 | ¬ 0 < (ω u).2} =
        (fun ω : List ℕ → ℕ × ℝ≥0 ↦ ω u) ⁻¹' (Prod.snd ⁻¹' {0}) := by
      ext ω; simp [pos_iff_ne_zero]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply u)
        (measurable_snd (measurableSet_singleton 0)),
      bhTreeMeasure_map_eval ν μ u,
      ← Measure.map_apply measurable_snd (measurableSet_singleton 0), Measure.map_snd_prod]
    simp [hμ0]
  have hmeas : Measurable (fun ω : List ℕ → ℕ × ℝ≥0 ↦ bhPopSize ω (ω []).2) :=
    measurable_uncurry_bhPopSize.comp
      (measurable_id.prodMk (measurable_snd.comp (measurable_pi_apply [])))
  have hlaw_root : HasLaw (fun ω : List ℕ → ℕ × ℝ≥0 ↦ (ω []).1) ν (bhTreeMeasure ν μ) := by
    refine ⟨measurable_fst.comp (measurable_pi_apply []) |>.aemeasurable, ?_⟩
    rw [show (fun ω : List ℕ → ℕ × ℝ≥0 ↦ (ω []).1) = Prod.fst ∘ (fun ω ↦ ω []) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply []), bhTreeMeasure_map_eval ν μ [],
      Measure.map_fst_prod]
    simp
  refine hlaw_root.congr ?_
  filter_upwards [ae_all_iff.mpr hpos_all] with ω hpos
  exact bhPopSize_rootLifetime_eq fun i _ ↦ hpos [i]

/-- Non-vacuity witness for nonexplosion: binary offspring $\pi_{1/4, 0, 3/4}$ ($m = 3/2$) and
lifetime $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ satisfy $m \cdot \mu(\{0\}) = 3/4 < 1$,
giving a nonexplosive Bellman–Harris process with nonzero probability of zero lifetimes. -/
theorem exists_nonexplosive_bhTreeMeasure_witness :
    ∃ (ν : Measure ℕ) (μ : Measure ℝ≥0),
      HasFiniteOffspringMean ν ∧ IsProbabilityMeasure μ ∧
      0 < μ.real {0} ∧ offspringMean ν * μ.real {0} < 1 ∧
      ∀ᵐ ω ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0, bhPopCount ω t < ⊤ := by
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 :=
    ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1
  have hν : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hμ0 : μ.real {0} = 1 / 2 := by
    simp [μ, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
  have hm : offspringMean ν = 3 / 2 := by
    simp [ν]; norm_num
  refine ⟨ν, μ, hν, hμ, by rw [hμ0]; norm_num, by rw [hm, hμ0]; norm_num,
    ae_forall_bhPopCount_lt_top ν μ (by rw [hm, hμ0]; norm_num)⟩

private lemma mem_bhBornBySet_zero_of_zeroTree {ω : List ℕ → ℕ × ℝ≥0} {u : List ℕ}
    (hu : u ∈ ulamHarrisAliveSet (fun w ↦ if (ω w).2 = 0 then (ω w).1 else 0)) :
    u ∈ bhBornBySet ω 0 := by
  induction u generalizing ω with
  | nil => exact nil_mem_bhBornBySet ω 0
  | cons i v ih =>
    rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hzero : (ω []).2 = 0 := by
      by_contra hne
      simp [hne] at hu
    have hi : i < (ω []).1 := by simpa [hzero] using hu.1
    rw [cons_mem_bhBornBySet_iff, hzero, tsub_zero]
    exact ⟨hi, le_rfl, ih (ω := bhShift [i] ω) hu.2⟩

/-- Instantaneous-explosion sharpness witness: deterministic binary offspring $\delta_2$ ($m = 2$)
and lifetime $\frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$ violate $m \cdot \mu(\{0\}) < 1$ and
have probability $2/3 > 0$ of infinitely many individuals born at time $0$. -/
theorem exists_explosive_bhTreeMeasure_witness :
    ∃ (ν : Measure ℕ) (μ : Measure ℝ≥0),
      HasFiniteOffspringMean ν ∧ IsProbabilityMeasure μ ∧
      1 < offspringMean ν * μ.real {0} ∧
      0 < (bhTreeMeasure ν μ).real {ω | bhBornCount ω 0 = ⊤} := by
  let ν : Measure ℕ := Measure.dirac 2
  let μ : Measure ℝ≥0 :=
    ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hμ0 : μ.real {0} = 3 / 4 := by
    simp [μ, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
    norm_num
  have hcond : 1 < offspringMean ν * μ.real {0} := by
    simp [ν, hμ0]; norm_num
  let g : ℕ × ℝ≥0 → ℕ := fun p ↦ if p.2 = 0 then p.1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_fst
      measurable_const
  let f : (List ℕ → ℕ × ℝ≥0) → (List ℕ → ℕ) := fun ω w ↦ g (ω w)
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun w ↦ hg_meas.comp (measurable_pi_apply w)
  have hξ : (ν.prod μ).map g = binaryOffspringMeasure (1 / 4) 0 (3 / 4) := by
    ext S _
    have hind : Measurable (fun p : ℕ × ℝ≥0 ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g p)) :=
      (measurable_const.indicator MeasurableSet.of_discrete).comp hg_meas
    have h0_eval : (g ⁻¹' S).indicator (1 : ℕ × ℝ≥0 → ℝ≥0∞) =
        fun p ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g p) := rfl
    rw [Measure.map_apply hg_meas MeasurableSet.of_discrete,
      ← lintegral_indicator_one (MeasurableSet.of_discrete.preimage hg_meas), h0_eval,
      lintegral_prod _ hind.aemeasurable]
    dsimp only [ν]
    rw [lintegral_dirac' _ hind.lintegral_prod_right']
    have hμ_int : Measurable (fun x : ℝ≥0 ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g (2, x))) :=
      (measurable_const.indicator MeasurableSet.of_discrete).comp
        (hg_meas.comp (measurable_const.prodMk measurable_id))
    rw [show (∫⁻ τ : ℝ≥0, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g (2, τ)) ∂μ) =
        ENNReal.ofReal (3 / 4) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) 2 +
        ENNReal.ofReal (1 / 4) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) 0 by
      dsimp [μ]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hμ_int, lintegral_dirac' _ hμ_int]
      simp [g]]
    simp [binaryOffspringMeasure_apply, add_comm]
    rfl
  have _ : IsProbabilityMeasure (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hf_map : (bhTreeMeasure ν μ).map f =
      gwTreeMeasure (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) := by
    rw [bhTreeMeasure_def, gwTreeMeasure_def, ← hξ]
    exact Measure.infinitePi_map_pi (fun _ : List ℕ ↦ ν.prod μ) (f := fun _ ↦ g)
      (fun _ ↦ hg_meas)
  have hsub : f ⁻¹' {ω₀ | HasInfiniteUlamHarrisRay ω₀} ⊆ {ω | bhBornCount ω 0 = ⊤} := by
    intro ω hω
    have hinf : (ulamHarrisAliveSet (f ω)).Infinite :=
      (hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet (f ω)).mp hω
    have hborn_inf : (bhBornBySet ω 0).Infinite :=
      hinf.mono fun u hu ↦ mem_bhBornBySet_zero_of_zeroTree hu
    have hnot_lt : ¬ bhBornCount ω 0 < ⊤ := (bhBornCount_lt_top_iff_finite ω 0).not.mpr hborn_inf
    exact top_le_iff.mp (not_lt.mp hnot_lt)
  have hray_pos : 0 < (bhTreeMeasure ν μ).real (f ⁻¹' {ω₀ | HasInfiniteUlamHarrisRay ω₀}) := by
    rw [Measure.real, ← Measure.map_apply hf_meas measurableSet_hasInfiniteUlamHarrisRay,
      ← Measure.real_def, hf_map, gwTreeMeasure_real_hasInfiniteUlamHarrisRay,
      gwSurvivalProb_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)]
    norm_num
  exact ⟨ν, μ, inferInstance, hμ, hcond, lt_of_lt_of_le hray_pos (measureReal_mono hsub)⟩

end NonexplosionAndMoments

end ProbabilityTheory
