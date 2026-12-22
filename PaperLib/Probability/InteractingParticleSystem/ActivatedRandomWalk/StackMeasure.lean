/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeBox
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.State
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Product Probability Measure on Activated Random Walk Instruction Stacks

Canonical product probability law `arwStackMeasure` on `ARWStack V` built from `Measure.infinitePi`,
`uniformOn`, and `geometricMeasure`, with marginals, exact step probabilities and expectations,
independence APIs, block-shift invariance and prefix-suffix independence under `shiftStack`, and
spatial shift invariance via `arwStackIncrementEquiv`.

## Main declarations

- **Parameter & measures**: `sleepSuccessProb`, `siteMoveStepMeasure`, `siteMoveStackMeasure`,
  `moveStackMeasure`, `siteSleepStackMeasure`, `sleepStackMeasure`, `arwStackMeasure`, and their
  `IsProbabilityMeasure` results.
- **Marginals & probabilities**: `map_arwStackEquiv_arwStackMeasure`, `map_move_arwStackMeasure`,
  `map_sleep_arwStackMeasure`, `indepFun_move_sleep_arwStackMeasure`, `measure_move_eq_inv_card`,
  `measure_move_eq_zero_of_notMem`, `measureReal_move_eq`, `ae_move_mem_adj`,
  `ae_forall_move_mem_adj_finset`, `ae_forall_move_mem_adj`, `measure_sleep_eq`,
  `measure_sleep_zero`, `measureReal_sleepInd_eq_one`, `integral_sleepInd_eq`.
- **Independence**: `iIndepFun_move_site_step`, `iIndepFun_move_sites`, `iIndepFun_move_uncurry`,
  `iIndepFun_sleep_sites`, `iIndepFun_sleep_site_step`, `iIndepFun_sleepInd_at`,
  `indep_comap_move_restrict_of_disjoint`, `indep_comap_move_finset_restrict_of_disjoint`.
- **Shift & prefix-suffix**: `movePrefix`, `measurable_movePrefix`, `measurable_shiftStack`,
  `measurePreserving_shiftStack`, `indepFun_movePrefix_shiftStack`.
- **Lattice shift & increments**: `arwStackIncrementEquiv`, `arwLatticeShift`,
  `map_arwStackIncrementEquiv_eq_infinitePi`, `measurePreserving_arwStackIncrementEquiv`,
  `arwStackIncrementEquiv_arwLatticeShift`, `measurable_arwLatticeShift`,
  `measurePreserving_arwLatticeShift`, `measurePreserving_arwStackIncrementEquiv_latticeNeighbors`,
  `measurePreserving_arwLatticeShift_latticeNeighbors`.
- **Witness**: `exists_nontrivial_arwStackMeasure_witness`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Sleep success probability parameter -/
section SleepParam
/-- Geometric success probability `1 / (1 + max lam 0) ∈ (0, 1]` for sleep counts at rate `lam : ℝ`.
Totalized to `1` for `lam ≤ 0` (Dirac at `0` under `geometricMeasure`) so `arwStackMeasure` stays a
probability measure; every theorem evaluating `sleepSuccessProb` or sleep laws guards `0 ≤ lam`. -/
noncomputable def sleepSuccessProb (lam : ℝ) : unitInterval :=
  ⟨1 / (1 + max lam 0),
    div_nonneg zero_le_one (by linarith [le_max_right lam 0]),
    (div_le_one (by linarith [le_max_right lam 0])).mpr (by linarith [le_max_right lam 0])⟩

/-- Real value of `sleepSuccessProb lam` when `0 ≤ lam`. -/
theorem sleepSuccessProb_coe {lam : ℝ} (hlam : 0 ≤ lam) :
    (sleepSuccessProb lam : ℝ) = 1 / (1 + lam) := by simp [sleepSuccessProb, max_eq_left hlam]

/-- `sleepSuccessProb lam` is strictly positive as a real number for every `lam : ℝ`. -/
theorem sleepSuccessProb_pos (lam : ℝ) : 0 < (sleepSuccessProb lam : ℝ) :=
  div_pos zero_lt_one (by linarith [le_max_right lam 0])

/-- `sleepSuccessProb lam` is nonzero in `unitInterval` for every `lam : ℝ`. -/
@[simp] theorem sleepSuccessProb_ne_zero (lam : ℝ) : sleepSuccessProb lam ≠ 0 := fun h ↦
  ne_of_gt (sleepSuccessProb_pos lam) (congrArg Subtype.val h)

/-- Complement probability `1 - p = lam / (1 + lam)` for `0 ≤ lam`. -/
theorem one_sub_sleepSuccessProb_coe {lam : ℝ} (hlam : 0 ≤ lam) :
    1 - (sleepSuccessProb lam : ℝ) = lam / (1 + lam) := by
  rw [sleepSuccessProb_coe hlam]
  have : (1 : ℝ) + lam ≠ 0 := by linarith
  field_simp; ring

/-- At sleep rate `0`, the geometric success probability is `1`. -/
@[simp] theorem sleepSuccessProb_zero : sleepSuccessProb 0 = 1 := by ext; simp [sleepSuccessProb]
end SleepParam

/-! ### 2. Stack product measures and probability instances -/
section StackMeasureDefs
variable {V : Type*} [MeasurableSpace V]
/-- Single-step movement distribution at site `x`: the uniform measure on `adj x`. -/
noncomputable def siteMoveStepMeasure (adj : V → Finset V) (x : V) : Measure V :=
  uniformOn (adj x : Set V)

/-- Site-wise i.i.d. movement stack measure on `ℕ → V` at site `x`. -/
noncomputable def siteMoveStackMeasure (adj : V → Finset V) (x : V) : Measure (ℕ → V) :=
  Measure.infinitePi (fun _ : ℕ ↦ siteMoveStepMeasure adj x)

/-- Product movement stack measure on `V → ℕ → V`. -/
noncomputable def moveStackMeasure (adj : V → Finset V) : Measure (V → ℕ → V) :=
  Measure.infinitePi (fun x : V ↦ siteMoveStackMeasure adj x)

/-- Site-wise i.i.d. geometric sleep-count stack measure on `ℕ → ℕ` at rate `lam`. -/
noncomputable def siteSleepStackMeasure (lam : ℝ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ geometricMeasure (sleepSuccessProb lam))

/-- Product sleep-count stack measure on `V → ℕ → ℕ` at rate `lam`. -/
noncomputable def sleepStackMeasure (V : Type*) (lam : ℝ) : Measure (V → ℕ → ℕ) :=
  Measure.infinitePi (fun _ : V ↦ siteSleepStackMeasure lam)

/-- Canonical product measure on `ARWStack V` pushed forward along `(arwStackEquiv V).symm`. -/
noncomputable def arwStackMeasure (adj : V → Finset V) (lam : ℝ) : Measure (ARWStack V) :=
  ((moveStackMeasure adj).prod (sleepStackMeasure V lam)).map (arwStackEquiv V).symm

/-- `siteSleepStackMeasure lam` is always a probability measure. -/
instance instIsProbabilityMeasureSiteSleepStackMeasure (lam : ℝ) :
    IsProbabilityMeasure (siteSleepStackMeasure lam) := by
  unfold siteSleepStackMeasure; infer_instance

/-- `sleepStackMeasure V lam` is always a probability measure. -/
instance instIsProbabilityMeasureSleepStackMeasure (V : Type*) (lam : ℝ) :
    IsProbabilityMeasure (sleepStackMeasure V lam) := by unfold sleepStackMeasure; infer_instance

private lemma measurable_arwStackEquiv : Measurable (arwStackEquiv V) :=
  (arwStackMeasurableEquiv V).measurable

private lemma measurable_arwStackEquiv_symm : Measurable (arwStackEquiv V).symm :=
  (arwStackMeasurableEquiv V).symm.measurable

private lemma measurable_move_site (x : V) : Measurable (fun ω : ARWStack V ↦ ω.move x) :=
  (measurable_pi_apply x).comp measurable_move

private lemma measurable_move_eval (x : V) (k : ℕ) :
    Measurable (fun ω : ARWStack V ↦ ω.move x k) :=
  (measurable_pi_apply k).comp (measurable_move_site x)

private lemma measurable_sleep_site (x : V) : Measurable (fun ω : ARWStack V ↦ ω.sleep x) :=
  (measurable_pi_apply x).comp measurable_sleep

private lemma measurable_sleep_eval (x : V) (k : ℕ) :
    Measurable (fun ω : ARWStack V ↦ ω.sleep x k) :=
  (measurable_pi_apply k).comp (measurable_sleep_site x)

/-- Pushing `arwStackMeasure adj lam` along `arwStackEquiv V` recovers the product law. -/
theorem map_arwStackEquiv_arwStackMeasure (adj : V → Finset V) (lam : ℝ) :
    (arwStackMeasure adj lam).map (arwStackEquiv V) =
      (moveStackMeasure adj).prod (sleepStackMeasure V lam) := by
  rw [arwStackMeasure, Measure.map_map measurable_arwStackEquiv measurable_arwStackEquiv_symm,
    Equiv.self_comp_symm, Measure.map_id]

/-- `arwStackEquiv V` is measure-preserving from `arwStackMeasure adj lam` to the product law. -/
theorem measurePreserving_arwStackEquiv (adj : V → Finset V) (lam : ℝ) :
    MeasurePreserving (arwStackEquiv V) (arwStackMeasure adj lam)
      ((moveStackMeasure adj).prod (sleepStackMeasure V lam)) :=
  ⟨measurable_arwStackEquiv, map_arwStackEquiv_arwStackMeasure adj lam⟩
variable [MeasurableSingletonClass V]
/-- `siteMoveStepMeasure adj x` is a probability measure whenever `adj x` is nonempty. -/
theorem isProbabilityMeasure_siteMoveStepMeasure {adj : V → Finset V} {x : V}
    (hx : (adj x).Nonempty) : IsProbabilityMeasure (siteMoveStepMeasure adj x) :=
  isProbabilityMeasure_uniformOn (adj x).finite_toSet (Finset.coe_nonempty.mpr hx)

/-- `siteMoveStackMeasure adj x` is a probability measure whenever `adj x` is nonempty. -/
theorem isProbabilityMeasure_siteMoveStackMeasure {adj : V → Finset V} {x : V}
    (hx : (adj x).Nonempty) : IsProbabilityMeasure (siteMoveStackMeasure adj x) := by
  have _ := isProbabilityMeasure_siteMoveStepMeasure hx; unfold siteMoveStackMeasure; infer_instance

/-- `moveStackMeasure adj` is a probability measure whenever every `adj x` is nonempty. -/
theorem isProbabilityMeasure_moveStackMeasure {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) : IsProbabilityMeasure (moveStackMeasure adj) := by
  have _ := fun x ↦ isProbabilityMeasure_siteMoveStackMeasure (hadj x)
  unfold moveStackMeasure; infer_instance

/-- `arwStackMeasure adj lam` is a probability measure whenever every `adj x` is nonempty. -/
theorem isProbabilityMeasure_arwStackMeasure {adj : V → Finset V}
    (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ) :
    IsProbabilityMeasure (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_moveStackMeasure hadj; unfold arwStackMeasure; infer_instance
end StackMeasureDefs

/-! ### 3. Marginals, exact probabilities, and expectations -/
private lemma sleepInd_eq_ite {V : Type*} (g : V → ℕ → ℕ) (x : V) (k : ℕ) :
    sleepInd g x k = if 0 < g x k then 1 else 0 := by
  by_cases h : 0 < g x k
  · simp [(sleepInd_eq_one_iff g x k).mpr h, h]
  · have hne : sleepInd g x k ≠ 1 := fun h1 ↦ h ((sleepInd_eq_one_iff g x k).mp h1)
    have hle := sleepInd_le_one g x k; simp [h]; omega
section MarginalsAndProbs
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
variable {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
include hadj
section ArbitraryLam
variable (lam : ℝ)
/-- The movement marginal of `arwStackMeasure adj lam` is `moveStackMeasure adj`. -/
theorem map_move_arwStackMeasure :
    (arwStackMeasure adj lam).map ARWStack.move = moveStackMeasure adj := by
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  change (arwStackMeasure adj lam).map (Prod.fst ∘ arwStackEquiv V) = _
  rw [← Measure.map_map measurable_fst measurable_arwStackEquiv,
    map_arwStackEquiv_arwStackMeasure, Measure.map_fst_prod, measure_univ, one_smul]

/-- The sleep-count marginal of `arwStackMeasure adj lam` is `sleepStackMeasure V lam`. -/
theorem map_sleep_arwStackMeasure :
    (arwStackMeasure adj lam).map ARWStack.sleep = sleepStackMeasure V lam := by
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  change (arwStackMeasure adj lam).map (Prod.snd ∘ arwStackEquiv V) = _
  rw [← Measure.map_map measurable_snd measurable_arwStackEquiv,
    map_arwStackEquiv_arwStackMeasure, Measure.map_snd_prod, measure_univ, one_smul]

/-- Movement stacks and sleep-count stacks are independent under `arwStackMeasure adj lam`. -/
theorem indepFun_move_sleep_arwStackMeasure :
    IndepFun ARWStack.move ARWStack.sleep (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_move.aemeasurable
    measurable_sleep.aemeasurable, map_move_arwStackMeasure hadj lam,
    map_sleep_arwStackMeasure hadj lam]
  exact map_arwStackEquiv_arwStackMeasure adj lam

/-- Single-site movement stack marginal at site `x`. -/
theorem map_move_site_arwStackMeasure (x : V) :
    (arwStackMeasure adj lam).map (fun ω ↦ ω.move x) = siteMoveStackMeasure adj x := by
  have _ := fun y ↦ isProbabilityMeasure_siteMoveStackMeasure (hadj y)
  change (arwStackMeasure adj lam).map ((fun ξ : V → ℕ → V ↦ ξ x) ∘ ARWStack.move) = _
  rw [← Measure.map_map (measurable_pi_apply x) measurable_move,
    map_move_arwStackMeasure hadj lam, moveStackMeasure, Measure.infinitePi_map_eval]

/-- Single-step movement marginal at `(x, k)`. -/
theorem map_move_eval_arwStackMeasure (x : V) (k : ℕ) :
    (arwStackMeasure adj lam).map (fun ω ↦ ω.move x k) = siteMoveStepMeasure adj x := by
  have _ := isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  change (arwStackMeasure adj lam).map ((fun s : ℕ → V ↦ s k) ∘ fun ω ↦ ω.move x) = _
  rw [← Measure.map_map (measurable_pi_apply k) (measurable_move_site x),
    map_move_site_arwStackMeasure hadj lam x, siteMoveStackMeasure, Measure.infinitePi_map_eval]

/-- Single-site sleep-count stack marginal at site `x`. -/
theorem map_sleep_site_arwStackMeasure (x : V) :
    (arwStackMeasure adj lam).map (fun ω ↦ ω.sleep x) = siteSleepStackMeasure lam := by
  change (arwStackMeasure adj lam).map ((fun g : V → ℕ → ℕ ↦ g x) ∘ ARWStack.sleep) = _
  rw [← Measure.map_map (measurable_pi_apply x) measurable_sleep,
    map_sleep_arwStackMeasure hadj lam, sleepStackMeasure, Measure.infinitePi_map_eval]

/-- Single-step sleep-count marginal at `(x, k)`. -/
theorem map_sleep_eval_arwStackMeasure (x : V) (k : ℕ) :
    (arwStackMeasure adj lam).map (fun ω ↦ ω.sleep x k) =
      geometricMeasure (sleepSuccessProb lam) := by
  change (arwStackMeasure adj lam).map ((fun s : ℕ → ℕ ↦ s k) ∘ fun ω ↦ ω.sleep x) = _
  rw [← Measure.map_map (measurable_pi_apply k) (measurable_sleep_site x),
    map_sleep_site_arwStackMeasure hadj lam x, siteSleepStackMeasure, Measure.infinitePi_map_eval]

private lemma measure_move_eq_uniformOn (x y : V) (k : ℕ) :
    arwStackMeasure adj lam {ω | ω.move x k = y} = uniformOn (adj x : Set V) {y} := by
  rw [show {ω : ARWStack V | ω.move x k = y} = (fun ω ↦ ω.move x k) ⁻¹' {y} from rfl,
    ← Measure.map_apply (measurable_move_eval x k) (measurableSet_singleton y),
    map_move_eval_arwStackMeasure hadj lam x k, siteMoveStepMeasure]

/-- Exact probability that the `k`-th movement from `x` hits a neighbor `y ∈ adj x`. -/
theorem measure_move_eq_inv_card {x y : V} (hy : y ∈ adj x) (k : ℕ) :
    arwStackMeasure adj lam {ω | ω.move x k = y} = ((adj x).card : ℝ≥0∞)⁻¹ := by
  classical
  rw [measure_move_eq_uniformOn hadj lam x y k, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left hy]

/-- Probability `0` that the `k`-th movement from `x` hits a non-neighbor `y ∉ adj x`. -/
theorem measure_move_eq_zero_of_notMem {x y : V} (hy : y ∉ adj x) (k : ℕ) :
    arwStackMeasure adj lam {ω | ω.move x k = y} = 0 := by
  classical
  rw [measure_move_eq_uniformOn hadj lam x y k, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_right hy]

/-- Real-valued probability that the `k`-th movement from `x` hits `y ∈ adj x`. -/
theorem measureReal_move_eq {x y : V} (hy : y ∈ adj x) (k : ℕ) :
    (arwStackMeasure adj lam).real {ω | ω.move x k = y} = 1 / ((adj x).card : ℝ) := by
  rw [measureReal_def, measure_move_eq_inv_card hadj lam hy k, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- Almost surely under `arwStackMeasure`, the `k`-th movement from `x` lands in `adj x`. -/
theorem ae_move_mem_adj (x : V) (k : ℕ) :
    ∀ᵐ ω ∂arwStackMeasure adj lam, ω.move x k ∈ adj x := by
  have _ := isProbabilityMeasure_uniformOn (adj x).finite_toSet (Finset.coe_nonempty.mpr (hadj x))
  rw [ae_iff, show {ω : ARWStack V | ¬ω.move x k ∈ adj x} =
      (fun ω ↦ ω.move x k) ⁻¹' (adj x : Set V)ᶜ from rfl,
    ← Measure.map_apply (measurable_move_eval x k) (adj x).measurableSet.compl,
    map_move_eval_arwStackMeasure hadj lam x k, siteMoveStepMeasure,
    measure_compl (adj x).measurableSet (measure_ne_top _ _),
    uniformOn_self (adj x).finite_toSet (Finset.coe_nonempty.mpr (hadj x)),
    measure_univ, tsub_self]

/-- For any finite `Λ`, almost every stack satisfies `ω.move x k ∈ adj x` for `x ∈ Λ, k : ℕ`. -/
theorem ae_forall_move_mem_adj_finset (Λ : Finset V) :
    ∀ᵐ ω ∂arwStackMeasure adj lam, ∀ x ∈ Λ, ∀ k : ℕ, ω.move x k ∈ adj x :=
  (ae_ball_iff Λ.countable_toSet).mpr fun x _ ↦ ae_all_iff.mpr fun k ↦
    ae_move_mem_adj hadj lam x k

/-- When `V` is countable, almost every stack satisfies `ω.move x k ∈ adj x` for all `x, k`. -/
theorem ae_forall_move_mem_adj [Countable V] :
    ∀ᵐ ω ∂arwStackMeasure adj lam, ∀ x : V, ∀ k : ℕ, ω.move x k ∈ adj x :=
  ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun k ↦ ae_move_mem_adj hadj lam x k
end ArbitraryLam

section NonnegLam
variable {lam : ℝ} (hlam : 0 ≤ lam)
include hlam
/-- Exact probability that the sleep count `ω.sleep x k` equals `n` for `0 ≤ lam`. -/
theorem measure_sleep_eq (x : V) (k n : ℕ) :
    arwStackMeasure adj lam {ω | ω.sleep x k = n} =
      ENNReal.ofReal ((lam / (1 + lam)) ^ n * (1 / (1 + lam))) := by
  rw [show {ω : ARWStack V | ω.sleep x k = n} = (fun ω ↦ ω.sleep x k) ⁻¹' {n} from rfl,
    ← Measure.map_apply (measurable_sleep_eval x k) (measurableSet_singleton n),
    map_sleep_eval_arwStackMeasure hadj lam x k,
    geometricMeasure_singleton (sleepSuccessProb_ne_zero lam) n,
    one_sub_sleepSuccessProb_coe hlam, sleepSuccessProb_coe hlam]

/-- Probability that no sleep instructions precede the `k`-th movement at `x`, for `0 ≤ lam`. -/
theorem measure_sleep_zero (x : V) (k : ℕ) :
    arwStackMeasure adj lam {ω | ω.sleep x k = 0} = ENNReal.ofReal (1 / (1 + lam)) := by
  simpa using measure_sleep_eq hadj hlam x k 0

/-- Real-valued probability that `sleepInd ω.sleep x k = 1`, for `0 ≤ lam`. -/
theorem measureReal_sleepInd_eq_one (x : V) (k : ℕ) :
    (arwStackMeasure adj lam).real {ω | sleepInd ω.sleep x k = 1} = lam / (1 + lam) := by
  have hset : {ω : ARWStack V | sleepInd ω.sleep x k = 1} =
      (fun ω ↦ ω.sleep x k) ⁻¹' {n : ℕ | 1 ≤ n} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, sleepInd_eq_one_iff]; omega
  rw [hset, measureReal_def,
    ← Measure.map_apply (measurable_sleep_eval x k)
      (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | 1 ≤ n}),
    map_sleep_eval_arwStackMeasure hadj lam x k, ← measureReal_def,
    TauCeti.Probability.geometricMeasure_real_Ici (sleepSuccessProb_ne_zero lam) 1,
    pow_one, one_sub_sleepSuccessProb_coe hlam]

/-- Expectation of the real-valued sleep indicator `sleepInd ω.sleep x k`, for `0 ≤ lam`. -/
theorem integral_sleepInd_eq (x : V) (k : ℕ) :
    ∫ ω, (sleepInd ω.sleep x k : ℝ) ∂arwStackMeasure adj lam = lam / (1 + lam) := by
  let s : Set (ARWStack V) := {ω | sleepInd ω.sleep x k = 1}
  have hs : MeasurableSet s := by
    rw [show s = (fun ω ↦ ω.sleep x k) ⁻¹' {n : ℕ | 0 < n} by ext ω; simp [s, sleepInd_eq_one_iff]]
    exact measurable_sleep_eval x k MeasurableSet.of_discrete
  have hfun : (fun ω : ARWStack V ↦ (sleepInd ω.sleep x k : ℝ)) =
      s.indicator (1 : ARWStack V → ℝ) := by
    ext ω; rw [sleepInd_eq_ite]
    by_cases h : 0 < ω.sleep x k <;> simp [s, Set.indicator, sleepInd_eq_one_iff, h]
  rw [hfun, integral_indicator_one hs, measureReal_sleepInd_eq_one hadj hlam x k]
end NonnegLam
end MarginalsAndProbs

/-! ### 4. Independence APIs -/
private lemma iIndepFun_comp_of_measurePreserving {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν) {X : ∀ i, Ω' → β i}
    (mX : ∀ i, Measurable (X i)) (hX : iIndepFun X ν) : iIndepFun (fun i ω ↦ X i (φ ω)) μ := by
  have hm : ∀ i, Measurable (fun ω ↦ X i (φ ω)) := fun i ↦ (mX i).comp hφ.measurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  change μ.map ((fun y i ↦ X i y) ∘ φ) = _
  rw [← Measure.map_map (by fun_prop) hφ.measurable, hφ.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map mX).mp hX]
  congr 1; funext i; rw [← hφ.map_eq, Measure.map_map (mX i) hφ.measurable]; rfl

private lemma indepFun_comp_of_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν) {X : Ω' → α} {Y : Ω' → β}
    (mX : Measurable X) (mY : Measurable Y) (hXY : IndepFun X Y ν) :
    IndepFun (X ∘ φ) (Y ∘ φ) μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (mX.comp hφ.measurable).aemeasurable
    (mY.comp hφ.measurable).aemeasurable]
  change μ.map ((fun y ↦ (X y, Y y)) ∘ φ) = _
  rw [← Measure.map_map (mX.prodMk mY) hφ.measurable, hφ.map_eq,
    hXY.map_prod_eq_prod_map_map mX.aemeasurable mY.aemeasurable,
    ← Measure.map_map mX hφ.measurable, ← Measure.map_map mY hφ.measurable, hφ.map_eq]
section Independence
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
variable {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty) (lam : ℝ)
include hadj
/-- For fixed `x`, movement targets `ω.move x k` (`k : ℕ`) are mutually independent. -/
theorem iIndepFun_move_site_step (x : V) :
    iIndepFun (fun k (ω : ARWStack V) ↦ ω.move x k) (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have _ := isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  have _ := isProbabilityMeasure_siteMoveStackMeasure (hadj x)
  exact iIndepFun_comp_of_measurePreserving
    ⟨measurable_move_site x, map_move_site_arwStackMeasure hadj lam x⟩
    (fun k ↦ measurable_pi_apply k)
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ siteMoveStepMeasure adj x))

/-- The site-wise movement stacks `ω.move x` (`x : V`) are mutually independent. -/
theorem iIndepFun_move_sites :
    iIndepFun (fun x (ω : ARWStack V) ↦ ω.move x) (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have _ := fun x ↦ isProbabilityMeasure_siteMoveStackMeasure (hadj x)
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  exact iIndepFun_comp_of_measurePreserving ⟨measurable_move, map_move_arwStackMeasure hadj lam⟩
    (fun x ↦ measurable_pi_apply x)
    (TauCeti.Probability.iIndepFun_eval_infinitePi (siteMoveStackMeasure adj))

/-- The doubly indexed movement field `(x, k) ↦ ω.move x k` is mutually independent. -/
theorem iIndepFun_move_uncurry :
    iIndepFun (fun p : V × ℕ ↦ fun ω : ARWStack V ↦ ω.move p.1 p.2) (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have _ := fun x ↦ isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  exact iIndepFun_comp_of_measurePreserving ⟨measurable_move, map_move_arwStackMeasure hadj lam⟩
    (fun p ↦ by fun_prop) (iIndepFun_uncurry_infinitePi'
      (μ := fun x _ ↦ siteMoveStepMeasure adj x) (X := fun _ _ ↦ id) (fun _ _ ↦ measurable_id))

/-- The site-wise sleep-count stacks `ω.sleep x` (`x : V`) are mutually independent. -/
theorem iIndepFun_sleep_sites :
    iIndepFun (fun x (ω : ARWStack V) ↦ ω.sleep x) (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  exact iIndepFun_comp_of_measurePreserving ⟨measurable_sleep, map_sleep_arwStackMeasure hadj lam⟩
    (fun x ↦ measurable_pi_apply x)
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : V ↦ siteSleepStackMeasure lam))

/-- The doubly indexed sleep counts `(x, k) ↦ ω.sleep x k` are mutually independent. -/
theorem iIndepFun_sleep_site_step :
    iIndepFun (fun p : V × ℕ ↦ fun ω : ARWStack V ↦ ω.sleep p.1 p.2) (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  exact iIndepFun_comp_of_measurePreserving ⟨measurable_sleep, map_sleep_arwStackMeasure hadj lam⟩
    (fun p ↦ by fun_prop) (iIndepFun_uncurry_infinitePi'
      (μ := fun (_ : V) (_ : ℕ) ↦ geometricMeasure (sleepSuccessProb lam))
      (X := fun _ _ ↦ id) (fun _ _ ↦ measurable_id))

/-- For deterministic `m : V → ℕ`, `(sleepInd ω.sleep x (m x) : ℝ)` (`x : V`) are independent. -/
theorem iIndepFun_sleepInd_at (m : V → ℕ) :
    iIndepFun (fun x (ω : ARWStack V) ↦ (sleepInd ω.sleep x (m x) : ℝ))
      (arwStackMeasure adj lam) := by
  let f : V → (ℕ → ℕ) → ℝ := fun x s ↦ if 0 < s (m x) then 1 else 0
  have hf : ∀ x, Measurable (f x) := fun x ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦ if 0 < n then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (m x))
  have heq : (fun x (ω : ARWStack V) ↦ f x (ω.sleep x)) =
      fun x (ω : ARWStack V) ↦ (sleepInd ω.sleep x (m x) : ℝ) := by
    funext x ω; rw [sleepInd_eq_ite]; by_cases h : 0 < ω.sleep x (m x) <;> simp [f, h]
  simpa only [Function.comp_def, heq] using (iIndepFun_sleep_sites hadj lam).comp f hf

/-- For disjoint `S, T : Set V`, restricted movement σ-algebras on `S` and `T` are independent. -/
theorem indep_comap_move_restrict_of_disjoint {S T : Set V} (hST : Disjoint S T) :
    Indep (MeasurableSpace.comap (fun ω : ARWStack V ↦ fun x : S ↦ ω.move x) inferInstance)
      (MeasurableSpace.comap (fun ω : ARWStack V ↦ fun x : T ↦ ω.move x) inferInstance)
      (arwStackMeasure adj lam) := by
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_move_sites hadj lam)
    measurable_move_site hST
  rwa [TauCeti.Probability.blockSigma_eq_comap_restrict,
    TauCeti.Probability.blockSigma_eq_comap_restrict] at hind

/-- For disjoint `S, T : Finset V`, the restricted movement σ-algebras are independent. -/
theorem indep_comap_move_finset_restrict_of_disjoint {S T : Finset V} (hST : Disjoint S T) :
    Indep (MeasurableSpace.comap (fun ω : ARWStack V ↦ fun x : S ↦ ω.move x) inferInstance)
      (MeasurableSpace.comap (fun ω : ARWStack V ↦ fun x : T ↦ ω.move x) inferInstance)
      (arwStackMeasure adj lam) :=
  indep_comap_move_restrict_of_disjoint hadj lam (Finset.disjoint_coe.mpr hST)
end Independence

/-! ### 5. Block-shift invariance and prefix-suffix independence -/
section MovePrefix
variable {V : Type*}
/-- Finite prefix of movement targets on `Λ : Finset V` up to counts `m : V → ℕ`. -/
def movePrefix (Λ : Finset V) (m : V → ℕ) (ω : ARWStack V) : (x : Λ) → Fin (m x) → V :=
  fun x k ↦ ω.move x k

/-- Pointwise evaluation of `movePrefix`. -/
@[simp] theorem movePrefix_apply (Λ : Finset V) (m : V → ℕ) (ω : ARWStack V)
    (x : Λ) (k : Fin (m x)) : movePrefix Λ m ω x k = ω.move x k := rfl
end MovePrefix
private lemma measurable_pi_of_mem {Ω α : Type*} {γ : α → Type*} {mΩ : MeasurableSpace Ω}
    [∀ a, MeasurableSpace (γ a)] {f : Ω → ∀ a, γ a}
    (hf : ∀ a, Measurable[mΩ] (fun ω ↦ f ω a)) : Measurable[mΩ] f := by
  rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  exact iSup_le fun a ↦ by rw [MeasurableSpace.comap_comp]; exact (hf a).comap_le

private lemma measurePreserving_shiftCoord {V α : Type*} [MeasurableSpace α]
    (ρ : V → Measure α) [∀ x, IsProbabilityMeasure (ρ x)] (m : V → ℕ) :
    MeasurePreserving (fun (ξ : V → ℕ → α) x k ↦ ξ x (m x + k))
      (Measure.infinitePi fun x ↦ Measure.infinitePi fun _ : ℕ ↦ ρ x)
      (Measure.infinitePi fun x ↦ Measure.infinitePi fun _ : ℕ ↦ ρ x) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.infinitePi_map_pi (f := fun x (s : ℕ → α) k ↦ s (m x + k)) _ (fun x ↦ by fun_prop)]
  congr 1; funext x; exact Measure.map_infinitePi_infinitePi_of_inj (add_right_injective (m x))
section ShiftStack
variable {V : Type*} [MeasurableSpace V]
/-- `movePrefix Λ m` is measurable on `ARWStack V`. -/
@[fun_prop] theorem measurable_movePrefix (Λ : Finset V) (m : V → ℕ) :
    Measurable (movePrefix Λ m) :=
  Measurable.of_eval fun x ↦ Measurable.of_eval fun k ↦ measurable_move_eval (x : V) (k : ℕ)

/-- Shifting each site stack forward by `m x` movement blocks is measurable. -/
@[fun_prop] theorem measurable_shiftStack (m : V → ℕ) : Measurable (shiftStack m) := by
  have hm : Measurable (fun ω : ARWStack V ↦ (shiftStack m ω).move) :=
    Measurable.of_eval fun x ↦ Measurable.of_eval fun k ↦ by
      simp only [shiftStack_move]; exact measurable_move_eval x (m x + k)
  have hs : Measurable (fun ω : ARWStack V ↦ (shiftStack m ω).sleep) :=
    Measurable.of_eval fun x ↦ Measurable.of_eval fun k ↦ by
      simp only [shiftStack_sleep]; exact measurable_sleep_eval x (m x + k)
  rw [show shiftStack m = (arwStackEquiv V).symm ∘
      fun ω ↦ ((shiftStack m ω).move, (shiftStack m ω).sleep) by ext ω x k <;> rfl]
  exact measurable_arwStackEquiv_symm.comp (hm.prodMk hs)

variable [MeasurableSingletonClass V]
/-- `shiftStack m` preserves `arwStackMeasure adj lam` for every deterministic `m : V → ℕ`. -/
theorem measurePreserving_shiftStack {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
    (lam : ℝ) (m : V → ℕ) :
    MeasurePreserving (shiftStack m) (arwStackMeasure adj lam) (arwStackMeasure adj lam) := by
  have _ : ∀ x, IsProbabilityMeasure (siteMoveStepMeasure adj x) :=
    fun x ↦ isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  have hM := measurePreserving_shiftCoord (siteMoveStepMeasure adj) m
  have hS := measurePreserving_shiftCoord (fun _ : V ↦ geometricMeasure (sleepSuccessProb lam)) m
  refine ⟨measurable_shiftStack m, ?_⟩
  have hcomm : shiftStack m ∘ (arwStackEquiv V).symm = (arwStackEquiv V).symm ∘
      Prod.map (fun (ξ : V → ℕ → V) x k ↦ ξ x (m x + k))
        (fun (g : V → ℕ → ℕ) x k ↦ g x (m x + k)) := by ext ⟨ξ, g⟩ x k <;> rfl
  rw [arwStackMeasure, Measure.map_map (measurable_shiftStack m) measurable_arwStackEquiv_symm,
    hcomm, ← Measure.map_map measurable_arwStackEquiv_symm (hM.measurable.prodMap hS.measurable)]
  exact congrArg (Measure.map (arwStackEquiv V).symm) (hM.prod hS).map_eq

/-- Prefix-suffix independence: `movePrefix Λ m` is independent of `shiftStack m` under
`arwStackMeasure adj lam`. -/
theorem indepFun_movePrefix_shiftStack {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
    (lam : ℝ) (Λ : Finset V) (m : V → ℕ) :
    IndepFun (movePrefix Λ m) (shiftStack m) (arwStackMeasure adj lam) := by
  have _ : ∀ x, IsProbabilityMeasure (siteMoveStepMeasure adj x) :=
    fun x ↦ isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  have _ := isProbabilityMeasure_moveStackMeasure hadj
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  let A : (V → ℕ → V) → (x : Λ) → Fin (m x) → V := fun ξ x k ↦ ξ x k
  let B₁ : (V → ℕ → V) → V → ℕ → V := fun ξ x k ↦ ξ x (m x + k)
  let B₂ : (V → ℕ → ℕ) → V → ℕ → ℕ := fun g x k ↦ g x (m x + k)
  have hmA : Measurable A := by fun_prop
  have hmB₁ : Measurable B₁ := by fun_prop
  have hmB₂ : Measurable B₂ := by fun_prop
  have hind_AB₁ : IndepFun A B₁ (moveStackMeasure adj) := by
    let Z : V × ℕ → (V → ℕ → V) → V := fun p ξ ↦ ξ p.1 p.2
    have hZ : iIndepFun Z (moveStackMeasure adj) := iIndepFun_uncurry_infinitePi'
      (μ := fun x _ ↦ siteMoveStepMeasure adj x) (X := fun _ _ ↦ id) (fun _ _ ↦ measurable_id)
    have hdisj : Disjoint ({p : V × ℕ | p.2 < m p.1}) ({p : V × ℕ | m p.1 ≤ p.2}) :=
      Set.disjoint_left.mpr fun p hS hT ↦ by
        change p.2 < m p.1 at hS; change m p.1 ≤ p.2 at hT; omega
    refine TauCeti.Probability.indepFun_of_measurable_blockSigma (Z := Z)
      (hZ.precomp Subtype.val_injective) (fun p _ ↦ by fun_prop) hdisj
      (measurable_pi_of_mem fun x ↦ measurable_pi_of_mem fun k ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := (x.val, k.val)) k.isLt)
      (measurable_pi_of_mem fun x ↦ measurable_pi_of_mem fun k ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := (x, m x + k))
          (Nat.le_add_right (m x) k))
  let μ := moveStackMeasure adj; let ν := sleepStackMeasure V lam
  have hind_prod : IndepFun (A ∘ Prod.fst) (Prod.map B₁ B₂) (μ.prod ν) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hmA.comp measurable_fst).aemeasurable
      (hmB₁.prodMap hmB₂).aemeasurable]
    have h1 : (μ.prod ν).map (A ∘ Prod.fst) = μ.map A := by
      rw [← Measure.map_map hmA measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have h2 : (μ.prod ν).map (Prod.map B₁ B₂) = (μ.map B₁).prod (ν.map B₂) :=
      (Measure.map_prod_map μ ν hmB₁ hmB₂).symm
    change (μ.prod ν).map (MeasurableEquiv.prodAssoc ∘ Prod.map (fun ξ ↦ (A ξ, B₁ ξ)) B₂) = _
    rw [h1, h2, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hmA.prodMk hmB₁).prodMap hmB₂), ← Measure.map_prod_map μ ν (hmA.prodMk hmB₁) hmB₂,
      hind_AB₁.map_prod_eq_prod_map_map hmA.aemeasurable hmB₁.aemeasurable, Measure.prodAssoc_prod]
  have hback := indepFun_comp_of_measurePreserving (measurePreserving_arwStackEquiv adj lam)
    (hmA.comp measurable_fst) (measurable_arwStackEquiv_symm.comp (hmB₁.prodMap hmB₂))
    (hind_prod.comp measurable_id measurable_arwStackEquiv_symm)
  have hL : (A ∘ Prod.fst) ∘ arwStackEquiv V = movePrefix Λ m := rfl
  have hR : ((arwStackEquiv V).symm ∘ Prod.map B₁ B₂) ∘ arwStackEquiv V = shiftStack m := by
    funext ω; exact ARWStack.ext rfl rfl
  rwa [hL, hR] at hback
end ShiftStack

/-! ### 6. Increment equivalence and lattice shift invariance -/
section LatticeShiftInvariance

private lemma map_zip_prod_infinitePi {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi (fun i ↦ (μ i).prod (ν i)) := by
  let Q := (Measure.infinitePi μ).prod (Measure.infinitePi ν)
  let f : ι → (ι → α) × (ι → β) → α × β := fun i p ↦ (p.1 i, p.2 i)
  have hf : ∀ i, Measurable (f i) := fun i ↦ by fun_prop
  have hmarg : ∀ i, Q.map (f i) = (μ i).prod (ν i) := fun i ↦ by
    change Q.map (Prod.map (fun x : ι → α ↦ x i) (fun y : ι → β ↦ y i)) = _
    rw [← Measure.map_prod_map (Measure.infinitePi μ) (Measure.infinitePi ν)
      (measurable_pi_apply i) (measurable_pi_apply i),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hind : iIndepFun f Q := by
    let R : Set (Set (α × β)) :=
      Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}
    let π (i : ι) : Set (Set ((ι → α) × (ι → β))) := (fun s ↦ f i ⁻¹' s) '' R
    refine iIndepSets.iIndep (fun i ↦ (hf i).comap_le) π (fun i ↦ isPiSystem_prod.comap (f i))
      (fun i ↦ by rw [← MeasurableSpace.comap_generateFrom, generateFrom_prod]) ?_
    rw [iIndepSets_iff]; intro s E hE
    classical
    have hex : ∀ i, ∃ A : Set α, ∃ B : Set β, MeasurableSet A ∧ MeasurableSet B ∧
        (i ∈ s → E i = f i ⁻¹' (A ×ˢ B)) := fun i ↦ by
      by_cases hi : i ∈ s
      · rcases hE i hi with ⟨_, ⟨A, hA, B, hB, rfl⟩, ht⟩; exact ⟨A, B, hA, hB, fun _ ↦ ht.symm⟩
      · exact ⟨Set.univ, Set.univ, .univ, .univ, fun h ↦ (hi h).elim⟩
    choose A B hA hB hEq using hex
    have hinter : (⋂ i ∈ s, E i) = ((s : Set ι).pi A) ×ˢ ((s : Set ι).pi B) := by
      ext ⟨x, y⟩; simp only [Set.mem_iInter, Set.mem_prod, Set.mem_pi, Finset.mem_coe]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (hEq i hi ▸ h i hi).1, fun i hi ↦ (hEq i hi ▸ h i hi).2⟩,
        fun ⟨hx, hy⟩ i hi ↦ by rw [hEq i hi]; exact ⟨hx i hi, hy i hi⟩⟩
    rw [hinter, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ ↦ hA i),
      Measure.infinitePi_pi _ (fun i _ ↦ hB i), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hEq i hi, ← Measure.map_apply (hf i) ((hA i).prod (hB i)), hmarg i, Measure.prod_prod]
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hf).mp hind]; congr 1; funext i; exact hmarg i

/-- Measurable equivalence identifying `ARWStack V` with `V → (ℕ → V) × (ℕ → ℕ)` via increments. -/
def arwStackIncrementEquiv (V : Type*) [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V] :
    ARWStack V ≃ᵐ (V → (ℕ → V) × (ℕ → ℕ)) where
  toFun ω x := (fun k ↦ ω.move x k - x, ω.sleep x)
  invFun f := ⟨fun x k ↦ (f x).1 k + x, fun x k ↦ (f x).2 k⟩
  left_inv ω := by ext x k <;> simp
  right_inv f := by ext x k <;> simp
  measurable_toFun := Measurable.of_eval fun x ↦
    (Measurable.of_eval fun k ↦
      (show Measurable (fun y : V ↦ y - x) by
        simpa only [sub_eq_add_neg] using measurable_add_const (-x)).comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_move))).prodMk
      ((measurable_pi_apply x).comp measurable_sleep)
  measurable_invFun := by
    have h1 : Measurable (fun (f : V → (ℕ → V) × (ℕ → ℕ)) x k ↦ (f x).1 k + x) := by fun_prop
    have h2 : Measurable (fun (f : V → (ℕ → V) × (ℕ → ℕ)) x k ↦ (f x).2 k) := by fun_prop
    exact (arwStackMeasurableEquiv V).symm.measurable.comp (h1.prodMk h2)
section IncrementEquiv
variable {V : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]
/-- Forward evaluation of `arwStackIncrementEquiv`. -/
@[simp] theorem arwStackIncrementEquiv_apply (ω : ARWStack V) (x : V) :
    arwStackIncrementEquiv V ω x = (fun k ↦ ω.move x k - x, ω.sleep x) := rfl

/-- Movement entry of `(arwStackIncrementEquiv V).symm`. -/
@[simp] theorem arwStackIncrementEquiv_symm_move (f : V → (ℕ → V) × (ℕ → ℕ)) (x : V) (k : ℕ) :
    ((arwStackIncrementEquiv V).symm f).move x k = (f x).1 k + x := rfl

/-- Sleep-count entry of `(arwStackIncrementEquiv V).symm`. -/
@[simp] theorem arwStackIncrementEquiv_symm_sleep (f : V → (ℕ → V) × (ℕ → ℕ)) (x : V) (k : ℕ) :
    ((arwStackIncrementEquiv V).symm f).sleep x k = (f x).2 k := rfl

/-- Pushing `arwStackMeasure adj lam` along `arwStackIncrementEquiv V` gives an i.i.d. product. -/
theorem map_arwStackIncrementEquiv_eq_infinitePi [DecidableEq V] [MeasurableSingletonClass V]
    {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
    (htrans : ∀ x h, adj (x + h) = (adj x).image (· + h)) (lam : ℝ) :
    (arwStackMeasure adj lam).map (arwStackIncrementEquiv V) =
      Measure.infinitePi (fun _ : V ↦
        (siteMoveStackMeasure adj 0).prod (siteSleepStackMeasure lam)) := by
  have _ := fun x ↦ isProbabilityMeasure_siteMoveStepMeasure (hadj x)
  have _ := fun x ↦ isProbabilityMeasure_siteMoveStackMeasure (hadj x)
  have hsub (x : V) : Measurable (fun y : V ↦ y - x) := by
    simpa only [sub_eq_add_neg] using measurable_add_const (-x)
  let shiftSite (x : V) (s : ℕ → V) : ℕ → V := fun k ↦ s k - x
  have hmShiftSite (x : V) : Measurable (shiftSite x) :=
    Measurable.of_eval fun k ↦ (hsub x).comp (measurable_pi_apply k)
  have hmove_shift (x : V) :
      (siteMoveStackMeasure adj x).map (shiftSite x) = siteMoveStackMeasure adj 0 := by
    rw [siteMoveStackMeasure, siteMoveStackMeasure, Measure.infinitePi_map_pi _ (fun _ ↦ hsub x)]
    congr 1; funext _
    have hx : adj x = (adj 0).image (· + x) := by simpa using htrans 0 x
    refine (Set.BijOn.map_uniformOn ⟨fun y hy ↦ ?_, fun _ _ _ _ hab ↦ sub_left_inj.mp hab,
      fun z hz ↦ ⟨z + x, by rw [Finset.mem_coe, hx, Finset.mem_image]; exact ⟨z, hz, rfl⟩,
        by simp⟩⟩)
    rw [Finset.mem_coe, hx, Finset.mem_image] at hy; rcases hy with ⟨z, hz, rfl⟩; simpa using hz
  let shiftInc : (V → ℕ → V) → V → ℕ → V := fun ξ x ↦ shiftSite x (ξ x)
  have hmShiftInc : Measurable shiftInc :=
    Measurable.of_eval fun x ↦ (hmShiftSite x).comp (measurable_pi_apply x)
  have hmap_move : (moveStackMeasure adj).map shiftInc =
      Measure.infinitePi (fun _ : V ↦ siteMoveStackMeasure adj 0) := by
    rw [moveStackMeasure, Measure.infinitePi_map_pi _ hmShiftSite]
    congr 1; funext x; exact hmove_shift x
  let zip (p : (V → ℕ → V) × (V → ℕ → ℕ)) (x : V) := (p.1 x, p.2 x)
  have hmZip : Measurable zip := by fun_prop
  change (arwStackMeasure adj lam).map ((zip ∘ Prod.map shiftInc id) ∘ arwStackEquiv V) = _
  rw [← Measure.map_map (hmZip.comp (hmShiftInc.prodMap measurable_id)) measurable_arwStackEquiv,
    map_arwStackEquiv_arwStackMeasure, ← Measure.map_map hmZip (hmShiftInc.prodMap measurable_id),
    ← Measure.map_prod_map (moveStackMeasure adj) (sleepStackMeasure V lam)
      hmShiftInc measurable_id, Measure.map_id, hmap_move, sleepStackMeasure,
    map_zip_prod_infinitePi]

/-- `arwStackIncrementEquiv V` preserves `arwStackMeasure adj lam` into the i.i.d. product law. -/
theorem measurePreserving_arwStackIncrementEquiv [DecidableEq V] [MeasurableSingletonClass V]
    {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
    (htrans : ∀ x h, adj (x + h) = (adj x).image (· + h)) (lam : ℝ) :
    MeasurePreserving (arwStackIncrementEquiv V) (arwStackMeasure adj lam)
      (Measure.infinitePi fun _ : V ↦
        (siteMoveStackMeasure adj 0).prod (siteSleepStackMeasure lam)) :=
  ⟨(arwStackIncrementEquiv V).measurable, map_arwStackIncrementEquiv_eq_infinitePi hadj htrans lam⟩
end IncrementEquiv
section LatticeShift
variable {d : ℕ}
/-- Spatial lattice shift by `h : Fin d → ℤ` on `ARWStack (Fin d → ℤ)`. -/
def arwLatticeShift (h : Fin d → ℤ) (ω : ARWStack (Fin d → ℤ)) : ARWStack (Fin d → ℤ) :=
  ⟨fun x k ↦ ω.move (x + h) k - h, fun x k ↦ ω.sleep (x + h) k⟩

/-- Movement entry of `arwLatticeShift h ω`. -/
@[simp] theorem arwLatticeShift_move (h : Fin d → ℤ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) (k : ℕ) : (arwLatticeShift h ω).move x k = ω.move (x + h) k - h := rfl

/-- Sleep-count entry of `arwLatticeShift h ω`. -/
@[simp] theorem arwLatticeShift_sleep (h : Fin d → ℤ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) (k : ℕ) : (arwLatticeShift h ω).sleep x k = ω.sleep (x + h) k := rfl

/-- Shifting an ARW stack by `0` is the identity. -/
@[simp] theorem arwLatticeShift_zero (ω : ARWStack (Fin d → ℤ)) :
    arwLatticeShift (0 : Fin d → ℤ) ω = ω :=
  ARWStack.ext (funext fun _ ↦ funext fun _ ↦ by simp) (funext fun _ ↦ funext fun _ ↦ by simp)

/-- Additive shift law for `arwLatticeShift`. -/
theorem arwLatticeShift_add (h₁ h₂ : Fin d → ℤ) (ω : ARWStack (Fin d → ℤ)) :
    arwLatticeShift (h₁ + h₂) ω = arwLatticeShift h₁ (arwLatticeShift h₂ ω) := by
  refine ARWStack.ext (funext fun x ↦ funext fun k ↦ ?_) (funext fun x ↦ funext fun k ↦ ?_)
  · simp only [arwLatticeShift_move, ← add_assoc, sub_sub, add_comm h₂ h₁]
  · simp only [arwLatticeShift_sleep, add_assoc]

/-- Composing two lattice shifts adds their offsets. -/
@[simp] theorem arwLatticeShift_arwLatticeShift (h₁ h₂ : Fin d → ℤ) (ω : ARWStack (Fin d → ℤ)) :
    arwLatticeShift h₁ (arwLatticeShift h₂ ω) = arwLatticeShift (h₁ + h₂) ω :=
  (arwLatticeShift_add h₁ h₂ ω).symm

/-- `arwStackIncrementEquiv` intertwines `arwLatticeShift h` with `fun f x ↦ f (x + h)`. -/
theorem arwStackIncrementEquiv_arwLatticeShift (h : Fin d → ℤ) (ω : ARWStack (Fin d → ℤ)) :
    arwStackIncrementEquiv (Fin d → ℤ) (arwLatticeShift h ω) =
      fun x ↦ arwStackIncrementEquiv (Fin d → ℤ) ω (x + h) := by
  funext x; refine Prod.ext (funext fun k ↦ ?_) rfl
  simp only [arwStackIncrementEquiv_apply, arwLatticeShift_move]; abel

private lemma arwLatticeShift_eq_conj (h : Fin d → ℤ) :
    arwLatticeShift h = (arwStackIncrementEquiv (Fin d → ℤ)).symm ∘
      (fun (f : (Fin d → ℤ) → (ℕ → Fin d → ℤ) × (ℕ → ℕ)) x ↦ f (x + h)) ∘
      arwStackIncrementEquiv (Fin d → ℤ) := by
  funext ω; exact (arwStackIncrementEquiv (Fin d → ℤ)).injective (by
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    exact arwStackIncrementEquiv_arwLatticeShift h ω)

/-- `arwLatticeShift h` is measurable on `ARWStack (Fin d → ℤ)`. -/
@[fun_prop] theorem measurable_arwLatticeShift (h : Fin d → ℤ) :
    Measurable (arwLatticeShift h) := by
  rw [arwLatticeShift_eq_conj h]
  exact (arwStackIncrementEquiv (Fin d → ℤ)).symm.measurable.comp
    ((Measurable.of_eval fun x ↦ measurable_pi_apply (x + h)).comp
      (arwStackIncrementEquiv (Fin d → ℤ)).measurable)

/-- Spatial shift invariance of `arwStackMeasure adj lam` for translation-equivariant `adj`. -/
theorem measurePreserving_arwLatticeShift {adj : (Fin d → ℤ) → Finset (Fin d → ℤ)}
    (hadj : ∀ x, (adj x).Nonempty) (htrans : ∀ x h, adj (x + h) = (adj x).image (· + h))
    (lam : ℝ) (h : Fin d → ℤ) :
    MeasurePreserving (arwLatticeShift h) (arwStackMeasure adj lam) (arwStackMeasure adj lam) := by
  have _ := isProbabilityMeasure_siteMoveStackMeasure (hadj 0)
  let ρ := (siteMoveStackMeasure adj 0).prod (siteSleepStackMeasure lam)
  have hmp_e := measurePreserving_arwStackIncrementEquiv hadj htrans lam
  have hmp_shift : MeasurePreserving
      (fun (f : (Fin d → ℤ) → (ℕ → Fin d → ℤ) × (ℕ → ℕ)) x ↦ f (x + h))
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) :=
    ⟨Measurable.of_eval fun x ↦ measurable_pi_apply (x + h),
      Measure.map_infinitePi_infinitePi_of_inj (add_left_injective h)⟩
  rw [arwLatticeShift_eq_conj h]; exact hmp_e.symm.comp (hmp_shift.comp hmp_e)
end LatticeShift
/-- Specialization of `measurePreserving_arwStackIncrementEquiv` to `latticeNeighbors d`. -/
theorem measurePreserving_arwStackIncrementEquiv_latticeNeighbors (d : ℕ) [NeZero d] (lam : ℝ) :
    MeasurePreserving (arwStackIncrementEquiv (Fin d → ℤ))
      (arwStackMeasure (latticeNeighbors d) lam)
      (Measure.infinitePi fun _ : Fin d → ℤ ↦
        (siteMoveStackMeasure (latticeNeighbors d) 0).prod (siteSleepStackMeasure lam)) :=
  measurePreserving_arwStackIncrementEquiv (latticeNeighbors_nonempty d) (latticeNeighbors_add d)
    lam

/-- Specialization of `measurePreserving_arwLatticeShift` to `latticeNeighbors d` (`d ≥ 1`). -/
theorem measurePreserving_arwLatticeShift_latticeNeighbors (d : ℕ) [NeZero d] (lam : ℝ)
    (h : Fin d → ℤ) :
    MeasurePreserving (arwLatticeShift h)
      (arwStackMeasure (latticeNeighbors d) lam) (arwStackMeasure (latticeNeighbors d) lam) :=
  measurePreserving_arwLatticeShift (latticeNeighbors_nonempty d) (latticeNeighbors_add d) lam h
end LatticeShiftInvariance

/-! ### 7. Non-vacuity witness on `Fin 2` -/
/-- Non-vacuity witness on `Fin 2`: with `adj x = Finset.univ` and `lam = 1`, `arwStackMeasure` is
a probability measure with move probability `1 / 2`, sleep-indicator probability and mean `1 / 2`,
preserved by `shiftStack (fun _ ↦ 1)`, and with `movePrefix` independent of `shiftStack`. -/
theorem exists_nontrivial_arwStackMeasure_witness :
    ∃ (adj : Fin 2 → Finset (Fin 2)) (lam : ℝ), 0 ≤ lam ∧ (∀ x, (adj x).Nonempty) ∧
      IsProbabilityMeasure (arwStackMeasure adj lam) ∧
      (arwStackMeasure adj lam).real {ω | ω.move 0 0 = 1} = 1 / 2 ∧
      (arwStackMeasure adj lam).real {ω | sleepInd ω.sleep 0 0 = 1} = 1 / 2 ∧
      ∫ ω, (sleepInd ω.sleep 0 0 : ℝ) ∂arwStackMeasure adj lam = 1 / 2 ∧
      MeasurePreserving (shiftStack (fun _ ↦ 1))
        (arwStackMeasure adj lam) (arwStackMeasure adj lam) ∧
      IndepFun (movePrefix Finset.univ (fun _ ↦ 1)) (shiftStack (fun _ ↦ 1))
        (arwStackMeasure adj lam) := by
  let adj : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  have hadj : ∀ x : Fin 2, (adj x).Nonempty := fun _ ↦ Finset.univ_nonempty
  refine ⟨adj, 1, zero_le_one, hadj, isProbabilityMeasure_arwStackMeasure hadj 1, ?_, ?_, ?_,
    measurePreserving_shiftStack hadj 1 (fun _ ↦ 1),
    indepFun_movePrefix_shiftStack hadj 1 Finset.univ (fun _ ↦ 1)⟩
  · simpa [adj] using measureReal_move_eq hadj 1 (x := (0 : Fin 2)) (y := (1 : Fin 2))
      (Finset.mem_univ 1) 0
  · rw [measureReal_sleepInd_eq_one hadj zero_le_one (x := (0 : Fin 2)) 0]; norm_num
  · rw [integral_sleepInd_eq hadj zero_le_one (x := (0 : Fin 2)) 0]; norm_num
end ProbabilityTheory
