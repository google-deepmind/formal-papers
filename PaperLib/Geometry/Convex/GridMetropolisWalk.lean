module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.Geometry.Convex.GaussianGridDiscretization
public import PaperLib.Probability.MarkovChain.CheegerMixing
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Kernel.Invariance

/-!
# Finite-Grid Metropolis Walk, Mixing, Quantization, and Decision-Tree Realization

This module develops the nearest-neighbor Metropolis Markov chain on the finite grid
`Fin m → Fin N` with strictly positive weights `w : (Fin m → Fin N) → ℝ`, proves its
Markov property, reversibility with respect to the normalized grid measure, a Dirichlet
energy comparison against nearest-neighbor squared differences, and an explicit
spectral-gap total-variation mixing bound for the standard lazy chain.

It also constructs a finite-randomness quantized lazy Metropolis walk with resolution `Q`,
proves a `t / Q` total-variation perturbation bound over `t` steps, and realizes the
quantized walk for annealed log-concave weights as an adaptive query decision tree
(`QueryComplexity.DTree`) with at most `2 * t` oracle evaluations.

All results are proved under standard Lean axioms.
-/

public section

namespace MeasureTheory

open ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem ofFunOfCountable_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (f : α → Measure β) (a : α) :
    Kernel.ofFunOfCountable f a = f a := rfl

private theorem ite_ofReal_ne_top (p : Prop) [Decidable p] (x : ℝ) :
    (if p then ENNReal.ofReal x else 0) ≠ ⊤ := by
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-! ### Section 1: Nearest-neighbor moves on the finite grid -/

/-- Nearest-neighbor step on the grid `Fin m → Fin N` along coordinate `i` in direction
`dir` (`true` increments by `1`, `false` decrements by `1`), reflecting at the boundary by
staying at `k`. -/
def gridNeighbor {m N : ℕ} (k : Fin m → Fin N) (i : Fin m) (dir : Bool) : Fin m → Fin N :=
  if dir then
    if h : (k i : ℕ) + 1 < N then Function.update k i ⟨(k i : ℕ) + 1, h⟩ else k
  else
    if h : 0 < (k i : ℕ) then Function.update k i ⟨(k i : ℕ) - 1, by omega⟩ else k

/-- Definitional unfolding of `gridNeighbor`. -/
theorem gridNeighbor_def {m N : ℕ} (k : Fin m → Fin N) (i : Fin m) (dir : Bool) :
    gridNeighbor k i dir =
      if dir then
        if h : (k i : ℕ) + 1 < N then Function.update k i ⟨(k i : ℕ) + 1, h⟩ else k
      else
        if h : 0 < (k i : ℕ) then Function.update k i ⟨(k i : ℕ) - 1, by omega⟩ else k := by
  rfl

/-- Stepping forward along coordinate `i` when `(k i : ℕ) + 1 < N` increments `k i`. -/
theorem gridNeighbor_true_of_lt {m N : ℕ} (k : Fin m → Fin N) (i : Fin m)
    (h : (k i : ℕ) + 1 < N) : gridNeighbor k i true = Function.update k i ⟨(k i : ℕ) + 1, h⟩ := by
  simp [gridNeighbor_def, h]

/-- Stepping forward along coordinate `i` at the upper boundary stays at `k`. -/
theorem gridNeighbor_true_of_not_lt {m N : ℕ} (k : Fin m → Fin N) (i : Fin m)
    (h : ¬ (k i : ℕ) + 1 < N) : gridNeighbor k i true = k := by simp [gridNeighbor_def, h]

/-- Stepping backward along coordinate `i` when `0 < (k i : ℕ)` decrements `k i`. -/
theorem gridNeighbor_false_of_pos {m N : ℕ} (k : Fin m → Fin N) (i : Fin m) (h : 0 < (k i : ℕ)) :
    gridNeighbor k i false = Function.update k i ⟨(k i : ℕ) - 1, by omega⟩ := by
  simp [gridNeighbor_def, h]

/-- Stepping backward along coordinate `i` at the lower boundary stays at `k`. -/
theorem gridNeighbor_false_of_eq_zero {m N : ℕ} (k : Fin m → Fin N) (i : Fin m)
    (h : (k i : ℕ) = 0) : gridNeighbor k i false = k := by simp [gridNeighbor_def, h]

/-- A nearest-neighbor step moves away from `k` iff it does not hit a grid boundary. -/
theorem gridNeighbor_ne_self_iff {m N : ℕ} (k : Fin m → Fin N) (i : Fin m) (dir : Bool) :
    gridNeighbor k i dir ≠ k ↔
      (dir = true ∧ (k i : ℕ) + 1 < N) ∨ (dir = false ∧ 0 < (k i : ℕ)) := by
  cases dir
  · simp only [Bool.false_eq_true, false_and, true_and, false_or]
    by_cases h : 0 < (k i : ℕ)
    · rw [gridNeighbor_false_of_pos k i h]
      refine ⟨fun _ ↦ h, fun _ hEq ↦ ?_⟩
      have hval := congrArg (fun f : Fin m → Fin N ↦ (f i : ℕ)) hEq
      simp only [Function.update_self] at hval; omega
    · rw [gridNeighbor_false_of_eq_zero k i (by omega)]
      exact ⟨fun hne ↦ absurd rfl hne, fun hpos ↦ absurd hpos h⟩
  · simp only [true_and, Bool.true_eq_false, false_and, or_false]
    by_cases h : (k i : ℕ) + 1 < N
    · rw [gridNeighbor_true_of_lt k i h]
      refine ⟨fun _ ↦ h, fun _ hEq ↦ ?_⟩
      have hval := congrArg (fun f : Fin m → Fin N ↦ (f i : ℕ)) hEq
      simp only [Function.update_self] at hval; omega
    · rw [gridNeighbor_true_of_not_lt k i h]
      exact ⟨fun hne ↦ absurd rfl hne, fun hlt ↦ absurd hlt h⟩

/-- Any non-trivial nearest-neighbor move is inverted by stepping in the opposite direction. -/
theorem gridNeighbor_involution {m N : ℕ} {k : Fin m → Fin N} {i : Fin m} {dir : Bool}
    (h : gridNeighbor k i dir ≠ k) :
    gridNeighbor (gridNeighbor k i dir) i (!dir) = k := by
  have hcond := (gridNeighbor_ne_self_iff k i dir).mp h
  cases dir
  · rcases hcond with ⟨hF, _⟩ | ⟨_, hpos⟩
    · cases hF
    · rw [gridNeighbor_false_of_pos k i hpos, Bool.not_false,
        gridNeighbor_true_of_lt _ i (by simp only [Function.update_self]; omega)]
      ext j; by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; omega
      · simp [Function.update_of_ne hj]
  · rcases hcond with ⟨_, hlt⟩ | ⟨hT, _⟩
    · rw [gridNeighbor_true_of_lt k i hlt, Bool.not_true,
        gridNeighbor_false_of_pos _ i (by simp only [Function.update_self]; omega)]
      ext j; by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; omega
      · simp [Function.update_of_ne hj]
    · cases hT

/-- For distinct grid points `k ≠ k'`, stepping from `k` to `k'` along `(i, dir)` is equivalent
to stepping from `k'` to `k` along `(i, !dir)`. -/
theorem gridNeighbor_eq_iff_rev {m N : ℕ} {k k' : Fin m → Fin N} (hk : k' ≠ k)
    (i : Fin m) (dir : Bool) :
    gridNeighbor k i dir = k' ↔ gridNeighbor k' i (!dir) = k := by
  constructor
  · intro h; have hinv := gridNeighbor_involution (k := k) (i := i) (dir := dir) (by rwa [h])
    rwa [h] at hinv
  · intro h; have hinv := gridNeighbor_involution (k := k') (i := i) (dir := !dir)
      (by rwa [h, ne_comm])
    rw [Bool.not_not, h] at hinv; exact hinv

/-! ### Section 2: Target grid measure and Metropolis transition kernel -/

/-- Normalized discrete probability measure on `Fin m → Fin N` with unnormalized weights `w`. -/
def gridWeightMeasure {m N : ℕ} (w : (Fin m → Fin N) → ℝ) : Measure (Fin m → Fin N) :=
  ∑ k : Fin m → Fin N, ENNReal.ofReal (w k / ∑ k', w k') • Measure.dirac k

/-- Definitional unfolding of `gridWeightMeasure`. -/
theorem gridWeightMeasure_def {m N : ℕ} (w : (Fin m → Fin N) → ℝ) :
    gridWeightMeasure w =
      ∑ k : Fin m → Fin N, ENNReal.ofReal (w k / ∑ k', w k') • Measure.dirac k := by
  rfl

private theorem sum_weights_pos {m N : ℕ} (hN : 0 < N) {w : (Fin m → Fin N) → ℝ}
    (hw : ∀ k, 0 < w k) : 0 < ∑ k : Fin m → Fin N, w k := by
  have : Nonempty (Fin m → Fin N) := ⟨fun _ ↦ ⟨0, hN⟩⟩
  exact Finset.sum_pos (fun k _ ↦ hw k) Finset.univ_nonempty

private theorem gridWeightMeasure_singleton {m N : ℕ} (w : (Fin m → Fin N) → ℝ)
    (k : Fin m → Fin N) :
    gridWeightMeasure w {k} = ENNReal.ofReal (w k / ∑ k', w k') := by
  rw [gridWeightMeasure_def, measure_finset_sum_apply, Finset.sum_eq_single k]
  · simp [Measure.dirac_apply' k (measurableSet_singleton k)]
  · intro j _ hjk; simp [Measure.dirac_apply' j (measurableSet_singleton k), hjk]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Point mass of `gridWeightMeasure w` at `k` in `ℝ`. -/
theorem gridWeightMeasure_real_singleton {m N : ℕ} (hN : 0 < N) {w : (Fin m → Fin N) → ℝ}
    (hw : ∀ k, 0 < w k) (k : Fin m → Fin N) :
    (gridWeightMeasure w).real {k} = w k / ∑ k', w k' := by
  rw [Measure.real_def, gridWeightMeasure_singleton]
  exact ENNReal.toReal_ofReal (div_nonneg (hw k).le (sum_weights_pos hN hw).le)

/-- `gridWeightMeasure w` is a probability measure whenever `0 < N` and `w` is strictly
positive. -/
theorem isProbabilityMeasure_gridWeightMeasure {m N : ℕ} (hN : 0 < N)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) :
    IsProbabilityMeasure (gridWeightMeasure w) := by
  refine ⟨?_⟩
  have hZ : 0 < ∑ k', w k' := sum_weights_pos hN hw
  rw [gridWeightMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (hw k).le hZ.le),
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- Nearest-neighbor Metropolis Markov kernel on `Fin m → Fin N` with target weights `w`:
from state `k`, it proposes a uniformly random coordinate `i : Fin m` and direction
`dir : Bool`, moves to `k' = gridNeighbor k i dir` with probability `min 1 (w k' / w k)`,
and stays at `k` otherwise. -/
def gridMetropolisKernel (m N : ℕ) (w : (Fin m → Fin N) → ℝ) :
    Kernel (Fin m → Fin N) (Fin m → Fin N) :=
  Kernel.ofFunOfCountable fun k ↦
    ∑ i : Fin m, ∑ dir : Bool,
      (ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k i dir) / w k)) •
          Measure.dirac (gridNeighbor k i dir) +
        ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * (1 - min 1 (w (gridNeighbor k i dir) / w k))) •
          Measure.dirac k)

/-- Definitional unfolding of `gridMetropolisKernel`. -/
theorem gridMetropolisKernel_def (m N : ℕ) (w : (Fin m → Fin N) → ℝ) :
    gridMetropolisKernel m N w =
      Kernel.ofFunOfCountable fun k ↦
        ∑ i : Fin m, ∑ dir : Bool,
          (ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k i dir) / w k)) •
              Measure.dirac (gridNeighbor k i dir) +
            ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * (1 - min 1 (w (gridNeighbor k i dir) / w k))) •
              Measure.dirac k) := by
  rfl

private theorem gridMetropolisKernel_apply_singleton {m N : ℕ} (w : (Fin m → Fin N) → ℝ)
    (k k' : Fin m → Fin N) :
    gridMetropolisKernel m N w k {k'} =
      ∑ i : Fin m, ∑ dir : Bool,
        ((if k' = gridNeighbor k i dir then
            ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k i dir) / w k))
          else 0) +
          if k' = k then
            ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * (1 - min 1 (w (gridNeighbor k i dir) / w k)))
          else 0) := by
  rw [gridMetropolisKernel_def, ofFunOfCountable_apply, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun dir _ ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton k'), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, eq_comm]

private theorem gridMetropolisKernel_real_singleton {m N : ℕ} (hm : 0 < m)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) (k k' : Fin m → Fin N) :
    (gridMetropolisKernel m N w k).real {k'} =
      ∑ i : Fin m, ∑ dir : Bool,
        ((if k' = gridNeighbor k i dir then
            (2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k i dir) / w k)
          else 0) +
          if k' = k then
            (2 * (m : ℝ))⁻¹ * (1 - min 1 (w (gridNeighbor k i dir) / w k))
          else 0) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [Measure.real_def, gridMetropolisKernel_apply_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.add_ne_top.mpr ⟨ite_ofReal_ne_top _ _, ite_ofReal_ne_top _ _⟩)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_sum (fun _ _ ↦
    ENNReal.add_ne_top.mpr ⟨ite_ofReal_ne_top _ _, ite_ofReal_ne_top _ _⟩)]
  refine Finset.sum_congr rfl fun dir _ ↦ ?_
  rw [ENNReal.toReal_add (ite_ofReal_ne_top _ _) (ite_ofReal_ne_top _ _)]
  have hα0 : 0 ≤ min 1 (w (gridNeighbor k i dir) / w k) :=
    le_min zero_le_one (div_nonneg (hw _).le (hw _).le)
  have hα1 : 0 ≤ 1 - min 1 (w (gridNeighbor k i dir) / w k) := sub_nonneg.mpr (min_le_left _ _)
  congr 1 <;> split_ifs
  · exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hm_pos.le) hα0)
  · simp
  · exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hm_pos.le) hα1)
  · simp

/-- `gridMetropolisKernel m N w` is a Markov kernel whenever `0 < m` and `w` is strictly
positive. -/
theorem isMarkovKernel_gridMetropolisKernel {m N : ℕ} (hm : 0 < m)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) :
    IsMarkovKernel (gridMetropolisKernel m N w) := by
  refine ⟨fun k ↦ ⟨?_⟩⟩
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [gridMetropolisKernel_def, ofFunOfCountable_apply, measure_finset_sum_apply]
  have hdir : ∀ (i : Fin m) (dir : Bool),
      (ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k i dir) / w k)) •
          Measure.dirac (gridNeighbor k i dir) +
        ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * (1 - min 1 (w (gridNeighbor k i dir) / w k))) •
          Measure.dirac k) Set.univ = ENNReal.ofReal (2 * (m : ℝ))⁻¹ := fun i dir ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    have hα0 : 0 ≤ min 1 (w (gridNeighbor k i dir) / w k) :=
      le_min zero_le_one (div_nonneg (hw _).le (hw _).le)
    have hα1 : 0 ≤ 1 - min 1 (w (gridNeighbor k i dir) / w k) := sub_nonneg.mpr (min_le_left _ _)
    rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hm_pos.le) hα0)
      (mul_nonneg (inv_nonneg.mpr hm_pos.le) hα1)]
    congr 1; ring
  simp_rw [measure_finset_sum_apply, hdir, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    show (m : ℝ) * (2 * (2 * (m : ℝ))⁻¹) = 1 by field_simp [hm_pos.ne'], ENNReal.ofReal_one]

/-- `gridMetropolisKernel m N w` is reversible with respect to `gridWeightMeasure w`. -/
theorem isReversible_gridMetropolisKernel {m N : ℕ} (hN : 0 < N)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) :
    (gridMetropolisKernel m N w).IsReversible (gridWeightMeasure w) := by
  rw [Kernel.isReversible_iff_singleton]
  intro k k'
  by_cases hEq : k' = k
  · subst hEq; rfl
  · have hZ : 0 < ∑ j, w j := sum_weights_pos hN hw
    rw [gridWeightMeasure_singleton, gridWeightMeasure_singleton,
      gridMetropolisKernel_apply_singleton, gridMetropolisKernel_apply_singleton]
    simp only [hEq, Ne.symm hEq, ↓reduceIte, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpair : ∀ dir : Bool,
        ENNReal.ofReal (w k / ∑ j, w j) *
            (if k' = gridNeighbor k i dir then
              ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k i dir) / w k))
            else 0) =
          ENNReal.ofReal (w k' / ∑ j, w j) *
            (if k = gridNeighbor k' i (!dir) then
              ENNReal.ofReal ((2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k' i (!dir)) / w k'))
            else 0) := fun dir ↦ by
      have hiff : k' = gridNeighbor k i dir ↔ k = gridNeighbor k' i (!dir) := by
        simpa only [eq_comm] using gridNeighbor_eq_iff_rev hEq i dir
      by_cases h : k' = gridNeighbor k i dir
      · have h' : k = gridNeighbor k' i (!dir) := hiff.mp h
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), ← h, ← h',
          ← ENNReal.ofReal_mul (div_nonneg (hw k).le hZ.le),
          ← ENNReal.ofReal_mul (div_nonneg (hw k').le hZ.le)]
        congr 1
        have hL : w k * min 1 (w k' / w k) = min (w k) (w k') := by
          rw [mul_min_of_nonneg _ _ (hw k).le, mul_one, mul_div_cancel₀ _ (hw k).ne']
        have hR : w k' * min 1 (w k / w k') = min (w k') (w k) := by
          rw [mul_min_of_nonneg _ _ (hw k').le, mul_one, mul_div_cancel₀ _ (hw k').ne']
        calc
          (w k / ∑ j, w j) * ((2 * (m : ℝ))⁻¹ * min 1 (w k' / w k))
              = (∑ j, w j)⁻¹ * (2 * (m : ℝ))⁻¹ * (w k * min 1 (w k' / w k)) := by ring
          _ = (∑ j, w j)⁻¹ * (2 * (m : ℝ))⁻¹ * (w k' * min 1 (w k / w k')) := by
                rw [hL, min_comm, hR]
          _ = (w k' / ∑ j, w j) * ((2 * (m : ℝ))⁻¹ * min 1 (w k / w k')) := by ring
      · have h' : ¬ k = gridNeighbor k' i (!dir) := mt hiff.mpr h
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), mul_zero, mul_zero]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have hT := hpair true; have hF := hpair false
    simp only [Bool.not_true, Bool.not_false] at hT hF
    rw [hT, hF, add_comm]

/-! ### Section 3: Stationary variance, Dirichlet energy comparison, and TV mixing -/

/-- Explicit weighted-average formula for the stationary variance under `gridWeightMeasure w`. -/
theorem stationaryVar_gridWeightMeasure_eq {m N : ℕ} (hN : 0 < N)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) (f : (Fin m → Fin N) → ℝ) :
    Kernel.stationaryVar (gridWeightMeasure w) f =
      (∑ k, w k)⁻¹ * ∑ k, w k * (f k - (∑ k, w k)⁻¹ * ∑ k', w k' * f k') ^ 2 := by
  have hmean : Kernel.stationaryMean (gridWeightMeasure w) f =
      (∑ k, w k)⁻¹ * ∑ k', w k' * f k' := by
    rw [Kernel.stationaryMean_def]
    simp_rw [gridWeightMeasure_real_singleton hN hw, div_eq_inv_mul, mul_assoc]
    rw [← Finset.mul_sum]
  rw [Kernel.stationaryVar_def, hmean]
  simp_rw [gridWeightMeasure_real_singleton hN hw, div_eq_inv_mul, mul_assoc]
  rw [← Finset.mul_sum]

private theorem sum_backward_eq_sum_forward {m N : ℕ} (i : Fin m)
    (F : (Fin m → Fin N) → (Fin m → Fin N) → ℝ)
    (hF_symm : ∀ a b, F a b = F b a) (hF_diag : ∀ a, F a a = 0) :
    (∑ k : Fin m → Fin N, F k (gridNeighbor k i false)) =
      ∑ k : Fin m → Fin N,
        if h : (k i : ℕ) + 1 < N then F k (Function.update k i ⟨(k i : ℕ) + 1, h⟩) else 0 := by
  classical
  have hL : (∑ k : Fin m → Fin N, F k (gridNeighbor k i false)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m → Fin N ↦ 0 < (k i : ℕ)),
        F k (gridNeighbor k i false) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m → Fin N ↦ 0 < (k i : ℕ))]
    suffices ∑ k ∈ Finset.univ.filter (fun k : Fin m → Fin N ↦ ¬ 0 < (k i : ℕ)),
        F k (gridNeighbor k i false) = 0 by rw [this, add_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [gridNeighbor_false_of_eq_zero k i (by have := (Finset.mem_filter.mp hk).2; omega),
        hF_diag]
  have hR : (∑ k : Fin m → Fin N,
      if h : (k i : ℕ) + 1 < N then F k (Function.update k i ⟨(k i : ℕ) + 1, h⟩) else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m → Fin N ↦ (k i : ℕ) + 1 < N),
        F k (gridNeighbor k i true) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : (k i : ℕ) + 1 < N
    · simp only [h, ↓reduceDIte, ↓reduceIte, gridNeighbor_true_of_lt k i h]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
  rw [hL, hR]
  refine Finset.sum_bij (fun k _ ↦ gridNeighbor k i false) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [gridNeighbor_false_of_pos k i hk, Function.update_self]; dsimp only; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := gridNeighbor_involution ((gridNeighbor_ne_self_iff k₁ i false).mpr
      (Or.inr ⟨rfl, (Finset.mem_filter.mp hk₁).2⟩))
    have h2 := gridNeighbor_involution ((gridNeighbor_ne_self_iff k₂ i false).mpr
      (Or.inr ⟨rfl, (Finset.mem_filter.mp hk₂).2⟩))
    rw [heq] at h1; exact h1.symm.trans h2
  · intro k hk
    have hlt := (Finset.mem_filter.mp hk).2
    refine ⟨gridNeighbor k i true, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [gridNeighbor_true_of_lt k i hlt, Function.update_self]; dsimp only; omega
    · simpa using gridNeighbor_involution ((gridNeighbor_ne_self_iff k i true).mpr
        (Or.inl ⟨rfl, hlt⟩))
  · intro k hk
    have hinv : gridNeighbor (gridNeighbor k i false) i true = k := by
      simpa using gridNeighbor_involution ((gridNeighbor_ne_self_iff k i false).mpr
        (Or.inr ⟨rfl, (Finset.mem_filter.mp hk).2⟩))
    rw [hinv, hF_symm]

private theorem dirichletEnergy_gridMetropolisKernel_eq {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) (f : (Fin m → Fin N) → ℝ) :
    (gridMetropolisKernel m N w).dirichletEnergy (gridWeightMeasure w) f =
      (2 * (m : ℝ))⁻¹ * ((∑ j, w j)⁻¹ *
        ∑ i : Fin m, ∑ k : Fin m → Fin N,
          if h : (k i : ℕ) + 1 < N then
            min (w k) (w (Function.update k i ⟨(k i : ℕ) + 1, h⟩)) *
              (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
          else 0) := by
  have : IsMarkovKernel (gridMetropolisKernel m N w) := isMarkovKernel_gridMetropolisKernel hm hw
  have : IsProbabilityMeasure (gridWeightMeasure w) := isProbabilityMeasure_gridWeightMeasure hN hw
  let F : (Fin m → Fin N) → (Fin m → Fin N) → ℝ := fun a b ↦ min (w a) (w b) * (f a - f b) ^ 2
  rw [(isReversible_gridMetropolisKernel hN hw).invariant.dirichletEnergy_eq_half_sum_sq_sub]
  have hinner : ∀ k : Fin m → Fin N,
      (∑ k' : Fin m → Fin N,
        (gridWeightMeasure w).real {k} * (gridMetropolisKernel m N w k).real {k'} *
          (f k - f k') ^ 2) =
        (∑ j, w j)⁻¹ * (2 * (m : ℝ))⁻¹ *
          ∑ i : Fin m, ∑ dir : Bool, F k (gridNeighbor k i dir) := fun k ↦ by
    simp_rw [gridWeightMeasure_real_singleton hN hw, gridMetropolisKernel_real_singleton hm hw,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    have hstay : (∑ x : Fin m → Fin N,
        (w k / ∑ j, w j) *
          (if x = k then (2 * (m : ℝ))⁻¹ * (1 - min 1 (w (gridNeighbor k i dir) / w k))
            else 0) * (f k - f x) ^ 2) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = k <;> simp [hx]
    rw [hstay, add_zero, Finset.sum_eq_single (gridNeighbor k i dir)]
    · simp only [↓reduceIte, F]
      have hmin : w k * min 1 (w (gridNeighbor k i dir) / w k) =
          min (w k) (w (gridNeighbor k i dir)) := by
        rw [mul_min_of_nonneg _ _ (hw k).le, mul_one, mul_div_cancel₀ _ (hw k).ne']
      calc
        (w k / ∑ j, w j) * ((2 * (m : ℝ))⁻¹ * min 1 (w (gridNeighbor k i dir) / w k)) *
            (f k - f (gridNeighbor k i dir)) ^ 2
            = (∑ j, w j)⁻¹ * (2 * (m : ℝ))⁻¹ * (w k * min 1 (w (gridNeighbor k i dir) / w k)) *
                (f k - f (gridNeighbor k i dir)) ^ 2 := by ring
        _ = _ := by rw [hmin]; ring
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin m,
      (∑ k : Fin m → Fin N, ∑ dir : Bool, F k (gridNeighbor k i dir)) =
      2 * ∑ k : Fin m → Fin N,
        if h : (k i : ℕ) + 1 < N then
          min (w k) (w (Function.update k i ⟨(k i : ℕ) + 1, h⟩)) *
            (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
        else 0 := fun i ↦ by
    simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
    have htrue : (∑ k : Fin m → Fin N, F k (gridNeighbor k i true)) =
        ∑ k : Fin m → Fin N,
          if h : (k i : ℕ) + 1 < N then F k (Function.update k i ⟨(k i : ℕ) + 1, h⟩) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : (k i : ℕ) + 1 < N
        · simp only [h, ↓reduceDIte, gridNeighbor_true_of_lt k i h]
        · simp only [h, ↓reduceDIte, gridNeighbor_true_of_not_lt k i h, F, sub_self, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have hfalse := sum_backward_eq_sum_forward i F
      (fun a b ↦ by simp only [F, min_comm (w a) (w b)]; congr 1; ring) (fun a ↦ by simp [F])
    rw [htrue, hfalse, ← two_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · simp only [F]; congr 1; ring
    · rfl
  simp_rw [hcoord, ← Finset.mul_sum]; ring

/-- Dirichlet energy lower bound for `gridMetropolisKernel` in terms of nearest-neighbor
squared differences when adjacent weights vary by at most a factor `C_osc`. -/
theorem dirichletEnergy_gridMetropolisKernel_ge {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {C_osc : ℝ} (hCosc : 1 ≤ C_osc) {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k)
    (hadj : ∀ (i : Fin m) (k : Fin m → Fin N) (h : (k i : ℕ) + 1 < N),
      C_osc⁻¹ * w k ≤ w (Function.update k i ⟨(k i : ℕ) + 1, h⟩))
    (f : (Fin m → Fin N) → ℝ) :
    (2 * (m : ℝ) * C_osc)⁻¹ * ((∑ k, w k)⁻¹ *
        ∑ i : Fin m, ∑ k : Fin m → Fin N,
          if h : (k i : ℕ) + 1 < N then
            w k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
          else 0) ≤
      (gridMetropolisKernel m N w).dirichletEnergy (gridWeightMeasure w) f := by
  rw [dirichletEnergy_gridMetropolisKernel_eq hm hN hw f]
  have hZ : 0 < ∑ k, w k := sum_weights_pos hN hw
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hsum_le :
      C_osc⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
          (if h : (k i : ℕ) + 1 < N then
            w k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
          else 0) ≤
        ∑ i : Fin m, ∑ k : Fin m → Fin N,
          if h : (k i : ℕ) + 1 < N then
            min (w k) (w (Function.update k i ⟨(k i : ℕ) + 1, h⟩)) *
              (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
          else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with h
    · have hmin_ge := le_min (mul_le_of_le_one_left (hw k).le (inv_le_one_of_one_le₀ hCosc))
        (hadj i k h)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg _)
    · simp
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg (inv_nonneg.mpr hm_pos.le) (inv_nonneg.mpr hZ.le))
  calc
    (2 * (m : ℝ) * C_osc)⁻¹ * ((∑ k, w k)⁻¹ * _)
        = (2 * (m : ℝ))⁻¹ * (∑ k, w k)⁻¹ * (C_osc⁻¹ * _) := by rw [mul_inv]; ring
    _ ≤ (2 * (m : ℝ))⁻¹ * (∑ k, w k)⁻¹ * _ := hmul_le
    _ = (2 * (m : ℝ))⁻¹ * ((∑ k, w k)⁻¹ * _) := by ring

private theorem exists_stationaryVar_pos_gridWeightMeasure {m N : ℕ} (hm : 0 < m) (hN : 2 ≤ N)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) :
    ∃ f : (Fin m → Fin N) → ℝ, 0 < Kernel.stationaryVar (gridWeightMeasure w) f := by
  have hN0 : 0 < N := by omega
  let k₁ : Fin m → Fin N := fun _ ↦ ⟨0, hN0⟩
  let k₂ : Fin m → Fin N := fun _ ↦ ⟨1, by omega⟩
  have hne : k₁ ≠ k₂ := fun hEq ↦ by
    have h0 := congrArg (fun g : Fin m → Fin N ↦ (g ⟨0, hm⟩ : ℕ)) hEq; simp [k₁, k₂] at h0
  let f : (Fin m → Fin N) → ℝ := fun k ↦ if k = k₁ then 1 else 0
  refine ⟨f, ?_⟩
  have hmean : Kernel.stationaryMean (gridWeightMeasure w) f = (gridWeightMeasure w).real {k₁} := by
    rw [Kernel.stationaryMean_def, Finset.sum_eq_single k₁]
    · simp [f]
    · intro k _ hk; simp [f, hk]
    · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
  have hp₁ : 0 < (gridWeightMeasure w).real {k₁} := by
    rw [gridWeightMeasure_real_singleton hN0 hw]; exact div_pos (hw k₁) (sum_weights_pos hN0 hw)
  have hp₂ : 0 < (gridWeightMeasure w).real {k₂} := by
    rw [gridWeightMeasure_real_singleton hN0 hw]; exact div_pos (hw k₂) (sum_weights_pos hN0 hw)
  have hsum_le_one : (gridWeightMeasure w).real {k₁} + (gridWeightMeasure w).real {k₂} ≤ 1 := by
    calc
      (gridWeightMeasure w).real {k₁} + (gridWeightMeasure w).real {k₂}
          = ∑ k ∈ ({k₁, k₂} : Finset (Fin m → Fin N)), (gridWeightMeasure w).real {k} := by
              rw [Finset.sum_pair hne]
      _ ≤ ∑ k : Fin m → Fin N, (gridWeightMeasure w).real {k} :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ measureReal_nonneg)
      _ = 1 := by
            simp_rw [gridWeightMeasure_real_singleton hN0 hw]
            rw [← Finset.sum_div, div_self (sum_weights_pos hN0 hw).ne']
  rw [Kernel.stationaryVar_def, hmean]
  have hsingle := Finset.single_le_sum
    (f := fun k : Fin m → Fin N ↦
      (gridWeightMeasure w).real {k} * (f k - (gridWeightMeasure w).real {k₁}) ^ 2)
    (fun k _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) (Finset.mem_univ k₁)
  have hpos : 0 < (gridWeightMeasure w).real {k₁} *
      (f k₁ - (gridWeightMeasure w).real {k₁}) ^ 2 := by
    simp only [f, ↓reduceIte]
    exact mul_pos hp₁ (sq_pos_of_pos (by linarith))
  exact lt_of_lt_of_le hpos hsingle

/-- Exponential total-variation mixing bound for the standard lazy nearest-neighbor Metropolis
walk on `Fin m → Fin N`, given a discrete Poincaré inequality with constant `C_P` and adjacent
weight oscillation bound `C_osc`. -/
theorem tvDist_gridMetropolis_stdLazy_pow_le {m N : ℕ} (hm : 0 < m) (hN : 2 ≤ N)
    {C_P C_osc : ℝ} (hCP : 0 < C_P) (hCosc : 1 ≤ C_osc)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k)
    (hadj : ∀ (i : Fin m) (k : Fin m → Fin N) (h : (k i : ℕ) + 1 < N),
      C_osc⁻¹ * w k ≤ w (Function.update k i ⟨(k i : ℕ) + 1, h⟩))
    (hPoinc : ∀ f : (Fin m → Fin N) → ℝ,
      (∑ k, w k)⁻¹ * ∑ k, w k * (f k - (∑ k, w k)⁻¹ * ∑ k', w k' * f k') ^ 2 ≤
        C_P * ((∑ k, w k)⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
          if h : (k i : ℕ) + 1 < N then
            w k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
          else 0))
    (k₀ : Fin m → Fin N) (t : ℕ) :
    tvDist (((gridMetropolisKernel m N w).stdLazyKernel ^ t) k₀) (gridWeightMeasure w) ≤
      (1 / Real.sqrt ((gridWeightMeasure w).real {k₀})) *
        Real.exp (-(4 * (m : ℝ) * C_osc * C_P)⁻¹ * (t : ℝ)) := by
  have hN0 : 0 < N := by omega
  have : IsMarkovKernel (gridMetropolisKernel m N w) := isMarkovKernel_gridMetropolisKernel hm hw
  have : IsProbabilityMeasure (gridWeightMeasure w) := isProbabilityMeasure_gridWeightMeasure hN0 hw
  have hrev := isReversible_gridMetropolisKernel hN0 hw
  have hinv := hrev.invariant
  have hex := exists_stationaryVar_pos_gridWeightMeasure hm hN hw
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hCosc_pos : 0 < C_osc := lt_of_lt_of_le zero_lt_one hCosc
  have hPoinc_const :
      (gridMetropolisKernel m N w).IsPoincareConstant (gridWeightMeasure w)
        (2 * (m : ℝ) * C_osc * C_P)⁻¹ := by
    rw [Kernel.isPoincareConstant_iff]
    intro f
    let E : ℝ := (∑ k, w k)⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
      if h : (k i : ℕ) + 1 < N then
        w k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2 else 0
    have hP' : C_P⁻¹ * Kernel.stationaryVar (gridWeightMeasure w) f ≤ E := by
      rw [stationaryVar_gridWeightMeasure_eq hN0 hw f]
      exact (mul_le_mul_of_nonneg_left (hPoinc f) (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hCP.ne' E)
    calc
      (2 * (m : ℝ) * C_osc * C_P)⁻¹ * Kernel.stationaryVar (gridWeightMeasure w) f
          = (2 * (m : ℝ) * C_osc)⁻¹ * (C_P⁻¹ * Kernel.stationaryVar (gridWeightMeasure w) f) := by
              rw [mul_inv]; ring
      _ ≤ (2 * (m : ℝ) * C_osc)⁻¹ * E := mul_le_mul_of_nonneg_left hP' (by positivity)
      _ ≤ (gridMetropolisKernel m N w).dirichletEnergy (gridWeightMeasure w) f :=
            dirichletEnergy_gridMetropolisKernel_ge hm hN0 hCosc hw hadj f
  have hgap : (2 * (m : ℝ) * C_osc * C_P)⁻¹ ≤
      (gridMetropolisKernel m N w).spectralGap (gridWeightMeasure w) :=
    (hinv.le_spectralGap_iff_isPoincareConstant hex _).mpr hPoinc_const
  have hgap_lazy : (4 * (m : ℝ) * C_osc * C_P)⁻¹ ≤
      (gridMetropolisKernel m N w).stdLazyKernel.spectralGap (gridWeightMeasure w) := by
    rw [hinv.spectralGap_stdLazyKernel_of_exists_stationaryVar_pos hex,
      show (4 * (m : ℝ) * C_osc * C_P)⁻¹ = (1 / 2 : ℝ) * (2 * (m : ℝ) * C_osc * C_P)⁻¹ by
        field_simp [hm_pos.ne', hCosc_pos.ne', hCP.ne']; ring]
    exact mul_le_mul_of_nonneg_left hgap (by norm_num)
  have hk₀ : 0 < (gridWeightMeasure w).real {k₀} := by
    rw [gridWeightMeasure_real_singleton hN0 hw]; exact div_pos (hw k₀) (sum_weights_pos hN0 hw)
  have hk₀_le1 : (gridWeightMeasure w).real {k₀} ≤ 1 := by
    have h := measureReal_mono (Set.subset_univ {k₀}) (μ := gridWeightMeasure w)
    rwa [probReal_univ] at h
  have hsqrt : Real.sqrt ((1 - (gridWeightMeasure w).real {k₀}) /
      (gridWeightMeasure w).real {k₀}) ≤ 1 / Real.sqrt ((gridWeightMeasure w).real {k₀}) := by
    rw [Real.sqrt_div (by linarith), div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hk₀)]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hbase_nonneg : 0 ≤
      1 - (gridMetropolisKernel m N w).stdLazyKernel.spectralGap (gridWeightMeasure w) := by
    linarith [hinv.spectralGap_stdLazyKernel_mem_Icc.2]
  have hpow :
      (1 - (gridMetropolisKernel m N w).stdLazyKernel.spectralGap (gridWeightMeasure w)) ^ t ≤
        Real.exp (-(4 * (m : ℝ) * C_osc * C_P)⁻¹ * (t : ℝ)) := by
    have hbase_le :
        1 - (gridMetropolisKernel m N w).stdLazyKernel.spectralGap (gridWeightMeasure w) ≤
          Real.exp (-(4 * (m : ℝ) * C_osc * C_P)⁻¹) :=
      (by linarith : _ ≤ -(4 * (m : ℝ) * C_osc * C_P)⁻¹ + 1).trans (Real.add_one_le_exp _)
    exact (pow_le_pow_left₀ hbase_nonneg hbase_le t).trans_eq
      (by rw [← Real.exp_natCast_mul]; ring_nf)
  exact (hrev.tvDist_stdLazyKernel_pow_le hk₀ t).trans
    (mul_le_mul hsqrt hpow (pow_nonneg hbase_nonneg t) (by positivity))

/-! ### Section 4: Quantized finite-randomness lazy Metropolis walk and TV perturbation -/

/-- One step of the quantized lazy Metropolis walk on `Fin m → Fin N` with acceptance
resolution `Q`: `r.1` is the lazy coin (`false` stays at `k`), `(r.2.1, r.2.2.1)` proposes a
neighbor `k'`, and `r.2.2.2 : Fin Q` accepts iff `(r.2.2.2 : ℝ) / Q < w k' / w k`. -/
def quantizedLazyStep {m N Q : ℕ} (w : (Fin m → Fin N) → ℝ) (k : Fin m → Fin N)
    (r : Bool × Fin m × Bool × Fin Q) : Fin m → Fin N :=
  if !r.1 then k
  else
    let k' := gridNeighbor k r.2.1 r.2.2.1
    if ((r.2.2.2 : ℕ) : ℝ) / (Q : ℝ) < w k' / w k then k' else k

/-- Definitional unfolding of `quantizedLazyStep`. -/
theorem quantizedLazyStep_def {m N Q : ℕ} (w : (Fin m → Fin N) → ℝ) (k : Fin m → Fin N)
    (r : Bool × Fin m × Bool × Fin Q) :
    quantizedLazyStep w k r =
      if !r.1 then k
      else
        let k' := gridNeighbor k r.2.1 r.2.2.1
        if ((r.2.2.2 : ℕ) : ℝ) / (Q : ℝ) < w k' / w k then k' else k := by
  rfl

/-- `t`-step quantized lazy Metropolis walk driven by a sequence of finite random inputs
`rs : Fin t → Bool × Fin m × Bool × Fin Q`, applied in order `rs 0, rs 1, ..., rs (t - 1)`. -/
def quantizedLazyWalk {m N Q : ℕ} (w : (Fin m → Fin N) → ℝ) :
    (t : ℕ) → (Fin m → Fin N) → (Fin t → Bool × Fin m × Bool × Fin Q) → (Fin m → Fin N)
  | 0, k₀, _ => k₀
  | t + 1, k₀, rs =>
      quantizedLazyWalk w t (quantizedLazyStep w k₀ (rs 0)) (fun s ↦ rs s.succ)

/-- Zero steps of `quantizedLazyWalk` returns the initial state `k₀`. -/
@[simp]
theorem quantizedLazyWalk_zero {m N Q : ℕ} (w : (Fin m → Fin N) → ℝ)
    (k₀ : Fin m → Fin N) (rs : Fin 0 → Bool × Fin m × Bool × Fin Q) :
    quantizedLazyWalk w 0 k₀ rs = k₀ := by
  rfl

/-- One-step unfolding of `quantizedLazyWalk` from the front. -/
@[simp]
theorem quantizedLazyWalk_succ {m N Q : ℕ} (w : (Fin m → Fin N) → ℝ) (t : ℕ)
    (k₀ : Fin m → Fin N) (rs : Fin (t + 1) → Bool × Fin m × Bool × Fin Q) :
    quantizedLazyWalk w (t + 1) k₀ rs =
      quantizedLazyWalk w t (quantizedLazyStep w k₀ (rs 0)) (fun s ↦ rs s.succ) := by
  rfl

private theorem card_stepRand_pos {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) :
    0 < Fintype.card (Bool × Fin m × Bool × Fin Q) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; positivity

private theorem card_walkRand_pos {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) (t : ℕ) :
    0 < Fintype.card (Fin t → Bool × Fin m × Bool × Fin Q) := by
  rw [Fintype.card_fun, Fintype.card_fin]; exact pow_pos (card_stepRand_pos hm hQ) t

/-- Distribution (`PMF`) of the `t`-step quantized lazy Metropolis walk starting at `k₀` under
uniform finite randomness `Fin t → Bool × Fin m × Bool × Fin Q`. -/
def quantizedLazyWalkPMF {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) (w : (Fin m → Fin N) → ℝ)
    (t : ℕ) (k₀ : Fin m → Fin N) : PMF (Fin m → Fin N) :=
  (PMF.ofFintype
    (fun _ : Fin t → Bool × Fin m × Bool × Fin Q ↦
      (Fintype.card (Fin t → Bool × Fin m × Bool × Fin Q) : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (card_walkRand_pos hm hQ t).ne')
        (ENNReal.natCast_ne_top _))).map (quantizedLazyWalk w t k₀)

/-- Pointwise evaluation of `quantizedLazyWalkPMF`. -/
theorem quantizedLazyWalkPMF_apply {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (w : (Fin m → Fin N) → ℝ) (t : ℕ) (k₀ y : Fin m → Fin N) :
    quantizedLazyWalkPMF hm hQ w t k₀ y =
      ∑ _rs ∈ Finset.univ.filter (fun rs : Fin t → Bool × Fin m × Bool × Fin Q ↦
          quantizedLazyWalk w t k₀ rs = y),
        (Fintype.card (Fin t → Bool × Fin m × Bool × Fin Q) : ℝ≥0∞)⁻¹ := by
  classical
  change ((PMF.ofFintype _ _).map (quantizedLazyWalk w t k₀)) y = _
  rw [PMF.map_ofFintype, PMF.ofFintype_apply]
  congr 1; ext rs; simp

private def quantizedStepProb {m N : ℕ} (Q : ℕ) (w : (Fin m → Fin N) → ℝ)
    (k k' : Fin m → Fin N) : ℝ :=
  ((Finset.univ.filter fun r : Bool × Fin m × Bool × Fin Q ↦
      quantizedLazyStep w k r = k').card : ℝ) /
    (Fintype.card (Bool × Fin m × Bool × Fin Q) : ℝ)

private theorem quantizedStepProb_nonneg {m N : ℕ} (Q : ℕ) (w : (Fin m → Fin N) → ℝ)
    (k k' : Fin m → Fin N) : 0 ≤ quantizedStepProb Q w k k' := by
  unfold quantizedStepProb; positivity

private theorem sum_quantizedStepProb {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (w : (Fin m → Fin N) → ℝ) (k : Fin m → Fin N) :
    ∑ k' : Fin m → Fin N, quantizedStepProb Q w k k' = 1 := by
  unfold quantizedStepProb; rw [← Finset.sum_div]
  have hcard : (∑ k' : Fin m → Fin N,
      ((Finset.univ.filter fun r : Bool × Fin m × Bool × Fin Q ↦
        quantizedLazyStep w k r = k').card : ℝ)) =
      (Fintype.card (Bool × Fin m × Bool × Fin Q) : ℝ) := by
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1; ext r; simp
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun r hra hrb ↦
        hab ((Finset.mem_filter.mp hra).2.symm.trans (Finset.mem_filter.mp hrb).2)
  rw [hcard, div_self (Nat.cast_pos.mpr (card_stepRand_pos hm hQ)).ne']

private theorem quantizedLazyWalkPMF_real_singleton {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (w : (Fin m → Fin N) → ℝ) (t : ℕ) (k₀ y : Fin m → Fin N) :
    (quantizedLazyWalkPMF hm hQ w t k₀).toMeasure.real {y} =
      ((Finset.univ.filter fun rs : Fin t → Bool × Fin m × Bool × Fin Q ↦
          quantizedLazyWalk w t k₀ rs = y).card : ℝ) /
        (Fintype.card (Fin t → Bool × Fin m × Bool × Fin Q) : ℝ) := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    quantizedLazyWalkPMF_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

private theorem quantizedLazyWalkPMF_real_singleton_succ {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (w : (Fin m → Fin N) → ℝ) (t : ℕ) (k₀ y : Fin m → Fin N) :
    (quantizedLazyWalkPMF hm hQ w (t + 1) k₀).toMeasure.real {y} =
      ∑ k₁ : Fin m → Fin N,
        quantizedStepProb Q w k₀ k₁ * (quantizedLazyWalkPMF hm hQ w t k₁).toMeasure.real {y} := by
  let R := Bool × Fin m × Bool × Fin Q
  have hcardR : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr (card_stepRand_pos hm hQ)
  have hcardT : (0 : ℝ) < (Fintype.card (Fin t → R) : ℝ) :=
    Nat.cast_pos.mpr (card_walkRand_pos hm hQ t)
  rw [quantizedLazyWalkPMF_real_singleton]
  simp_rw [quantizedLazyWalkPMF_real_singleton, quantizedStepProb]
  have hcard_prod : (Fintype.card (Fin (t + 1) → R) : ℝ) =
      (Fintype.card R : ℝ) * (Fintype.card (Fin t → R) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul]
  have hcount :
      ((Finset.univ.filter fun rs : Fin (t + 1) → R ↦
          quantizedLazyWalk w (t + 1) k₀ rs = y).card : ℝ) =
        ∑ k₁ : Fin m → Fin N,
          ((Finset.univ.filter fun r : R ↦ quantizedLazyStep w k₀ r = k₁).card : ℝ) *
            ((Finset.univ.filter fun rs' : Fin t → R ↦
              quantizedLazyWalk w t k₁ rs' = y).card : ℝ) := by
    norm_cast
    let e : R × (Fin t → R) ≃ (Fin (t + 1) → R) := Fin.consEquiv (fun _ ↦ R)
    rw [show (Finset.univ.filter fun rs : Fin (t + 1) → R ↦
        quantizedLazyWalk w (t + 1) k₀ rs = y).card =
        ∑ rs : Fin (t + 1) → R, if quantizedLazyWalk w (t + 1) k₀ rs = y then 1 else 0 by
      simp [Finset.sum_boole], ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
    have he_walk : ∀ p : R × (Fin t → R),
        quantizedLazyWalk w (t + 1) k₀ (e p) =
          quantizedLazyWalk w t (quantizedLazyStep w k₀ p.1) p.2 := fun p ↦ by
      simp only [quantizedLazyWalk_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [he_walk, Fintype.sum_prod_type]
    have hsplit : ∀ r : R,
        (∑ rs' : Fin t → R, if quantizedLazyWalk w t (quantizedLazyStep w k₀ r) rs' = y
            then (1 : ℕ) else 0) =
          ∑ k₁ : Fin m → Fin N,
            (if quantizedLazyStep w k₀ r = k₁ then 1 else 0) *
              ∑ rs' : Fin t → R, if quantizedLazyWalk w t k₁ rs' = y then 1 else 0 := fun r ↦ by
      rw [Finset.sum_eq_single (quantizedLazyStep w k₀ r)]
      · simp
      · intro k₁ _ hk₁; simp [Ne.symm hk₁]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ by rw [← Finset.sum_mul]; simp [Finset.sum_boole]
  change _ / (Fintype.card (Fin (t + 1) → R) : ℝ) = _
  rw [hcard_prod, hcount, Finset.sum_div]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  change _ / ((Fintype.card R : ℝ) * (Fintype.card (Fin t → R) : ℝ)) =
    (_ / (Fintype.card R : ℝ)) * (_ / (Fintype.card (Fin t → R) : ℝ))
  field_simp [hcardR.ne', hcardT.ne']; rfl

private theorem abs_quantized_accept_sub_le {Q : ℕ} (hQ : 0 < Q) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |((Finset.univ.filter fun q : Fin Q ↦ ((q : ℕ) : ℝ) / (Q : ℝ) < α).card : ℝ) / (Q : ℝ) - α|
      ≤ (Q : ℝ)⁻¹ := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  set c : ℕ := ⌈(Q : ℝ) * α⌉₊
  have hc_le : c ≤ Q := by rw [Nat.ceil_le]; nlinarith
  have hcard : (Finset.univ.filter fun q : Fin Q ↦ ((q : ℕ) : ℝ) / (Q : ℝ) < α).card = c := by
    have hset : (Finset.univ.filter fun q : Fin Q ↦ ((q : ℕ) : ℝ) / (Q : ℝ) < α) =
        Finset.univ.filter fun q : Fin Q ↦ (q : ℕ) < c := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [div_lt_iff₀ hQ_pos, mul_comm α (Q : ℝ)]; exact (Nat.lt_ceil).symm
    rw [hset]
    trans (Finset.range c).card
    · refine Finset.card_bij (fun q _ ↦ (q : ℕ)) (fun q hq ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hq).2) (fun _ _ _ _ h ↦ Fin.ext h) fun n hn ↦ ?_
      have hnc := Finset.mem_range.mp hn
      exact ⟨⟨n, lt_of_lt_of_le hnc hc_le⟩, by simp [Finset.mem_filter, hnc], rfl⟩
    · exact Finset.card_range c
  rw [hcard]
  have hge : (Q : ℝ) * α ≤ (c : ℝ) := Nat.le_ceil _
  have hlt : (c : ℝ) ≤ (Q : ℝ) * α + 1 := (Nat.ceil_lt_add_one (mul_nonneg hQ_pos.le hα0)).le
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hQ_pos).mpr (by linarith))),
    div_sub' hQ_pos.ne', div_le_iff₀ hQ_pos, inv_mul_cancel₀ hQ_pos.ne']
  linarith

private theorem quantizedStepProb_eq {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (w : (Fin m → Fin N) → ℝ) (k y : Fin m → Fin N) :
    let αQ : Fin m → Bool → ℝ := fun i dir ↦
      ((Finset.univ.filter fun q : Fin Q ↦
          ((q : ℕ) : ℝ) / (Q : ℝ) < w (gridNeighbor k i dir) / w k).card : ℝ) / (Q : ℝ)
    quantizedStepProb Q w k y =
      (if y = k then (1 / 2 : ℝ) else 0) +
        (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ dir : Bool,
          ((if y = gridNeighbor k i dir then αQ i dir else 0) +
            if y = k then 1 - αQ i dir else 0) := by
  intro αQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  unfold quantizedStepProb
  rw [show (Fintype.card (Bool × Fin m × Bool × Fin Q) : ℝ) = 2 * (2 * (m : ℝ)) * (Q : ℝ) by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat]; ring]
  have hcnt :
      ((Finset.univ.filter fun r : Bool × Fin m × Bool × Fin Q ↦
          quantizedLazyStep w k r = y).card : ℝ) =
        (if y = k then (2 * (m : ℝ)) * (Q : ℝ) else 0) +
          ∑ i : Fin m, ∑ dir : Bool,
            ((if y = gridNeighbor k i dir then (Q : ℝ) * αQ i dir else 0) +
              if y = k then (Q : ℝ) * (1 - αQ i dir) else 0) := by
    rw [show ((Finset.univ.filter fun r : Bool × Fin m × Bool × Fin Q ↦
        quantizedLazyStep w k r = y).card : ℝ) =
        ∑ r : Bool × Fin m × Bool × Fin Q, if quantizedLazyStep w k r = y then (1 : ℝ) else 0 by
      simp [Finset.sum_boole], Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1
    · simp only [quantizedLazyStep_def, Bool.not_false, ↓reduceIte, eq_comm (a := k) (b := y)]
      by_cases hyk : y = k
      · simp [hyk, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
      · simp [hyk]
    · simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun dir _ ↦ ?_
      let P : Fin Q → Prop := fun q ↦ ((q : ℕ) : ℝ) / (Q : ℝ) < w (gridNeighbor k i dir) / w k
      have hstep : ∀ q : Fin Q,
          (if quantizedLazyStep w k (true, i, dir, q) = y then (1 : ℝ) else 0) =
            (if P q then (if y = gridNeighbor k i dir then (1 : ℝ) else 0)
            else if y = k then (1 : ℝ) else 0) := fun q ↦ by
        simp only [quantizedLazyStep_def, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : P q
        · have hlt' : ((q : ℕ) : ℝ) / (Q : ℝ) < w (gridNeighbor k i dir) / w k := hlt
          simp only [hlt, hlt', ↓reduceIte, eq_comm]
        · have hlt' : ¬ ((q : ℕ) : ℝ) / (Q : ℝ) < w (gridNeighbor k i dir) / w k := hlt
          simp only [hlt, hlt', ↓reduceIte, eq_comm]
      simp_rw [hstep]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      have hA : ∑ q ∈ Finset.univ.filter P,
          (if P q then (if y = gridNeighbor k i dir then (1 : ℝ) else 0)
            else if y = k then 1 else 0) =
          ((Finset.univ.filter P).card : ℝ) * (if y = gridNeighbor k i dir then 1 else 0) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ if y = gridNeighbor k i dir then (1 : ℝ) else 0)
          (fun q hq ↦ by have hp : P q := (Finset.mem_filter.mp hq).2; simp only [hp, ↓reduceIte]),
          Finset.sum_const, nsmul_eq_mul]
      have hB : ∑ q ∈ Finset.univ.filter (fun q ↦ ¬ P q),
          (if P q then (if y = gridNeighbor k i dir then (1 : ℝ) else 0)
            else if y = k then 1 else 0) =
          ((Q : ℝ) - ((Finset.univ.filter P).card : ℝ)) * (if y = k then 1 else 0) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ if y = k then (1 : ℝ) else 0)
          (fun q hq ↦ by
            have hp : ¬ P q := (Finset.mem_filter.mp hq).2; simp only [hp, ↓reduceIte]),
          Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcompl : ((Finset.univ.filter P).card : ℝ) +
            ((Finset.univ.filter (fun q ↦ ¬ P q)).card : ℝ) = (Q : ℝ) := by
          norm_cast
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
        linarith
      have hQα : (Q : ℝ) * αQ i dir = ((Finset.univ.filter P).card : ℝ) :=
        mul_div_cancel₀ _ hQ_pos.ne'
      rw [hA, hB, hQα, mul_sub, mul_one, hQα]; split_ifs <;> ring
  rw [hcnt, add_div]
  congr 1
  · split_ifs
    · field_simp [h2m_pos.ne', hQ_pos.ne']
    · simp
  · rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dir _ ↦ by
      split_ifs <;> field_simp [h2m_pos.ne', hQ_pos.ne'] <;> ring

private theorem sum_abs_quantizedStep_sub_stdLazy_le {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) (k : Fin m → Fin N) :
    ∑ y : Fin m → Fin N,
        |quantizedStepProb Q w k y - ((gridMetropolisKernel m N w).stdLazyKernel k).real {y}| ≤
      (Q : ℝ)⁻¹ := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let αQ : Fin m → Bool → ℝ := fun i dir ↦
    ((Finset.univ.filter fun q : Fin Q ↦
        ((q : ℕ) : ℝ) / (Q : ℝ) < w (gridNeighbor k i dir) / w k).card : ℝ) / (Q : ℝ)
  let α : Fin m → Bool → ℝ := fun i dir ↦ min 1 (w (gridNeighbor k i dir) / w k)
  let mix (a : Fin m → Bool → ℝ) (y : Fin m → Fin N) : ℝ :=
    ∑ i : Fin m, ∑ dir : Bool,
      ((if y = gridNeighbor k i dir then a i dir else 0) + if y = k then 1 - a i dir else 0)
  have hP : ∀ y : Fin m → Fin N,
      ((gridMetropolisKernel m N w).stdLazyKernel k).real {y} =
        (if y = k then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * mix α y := fun y ↦ by
    have : IsMarkovKernel (gridMetropolisKernel m N w) := isMarkovKernel_gridMetropolisKernel hm hw
    rw [Measure.real_def, Kernel.stdLazyKernel_apply_singleton,
      ENNReal.toReal_add (by split_ifs <;> simp)
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
      ← Measure.real_def, gridMetropolisKernel_real_singleton hm hw]
    congr 1
    · by_cases hyk : y = k
      · subst hyk; simp
      · simp [hyk, Ne.symm hyk]
    · simp only [mix, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun dir _ ↦ by
        simp only [α]; split_ifs <;> ring
  let δ : Fin m → Bool → ℝ := fun i dir ↦ |αQ i dir - α i dir|
  have hdiff : ∀ y : Fin m → Fin N,
      |quantizedStepProb Q w k y - ((gridMetropolisKernel m N w).stdLazyKernel k).real {y}| ≤
        (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ dir : Bool,
          ((if y = gridNeighbor k i dir then δ i dir else 0) + if y = k then δ i dir else 0) :=
    fun y ↦ by
      have hPQ : quantizedStepProb Q w k y =
          (if y = k then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * mix αQ y :=
        quantizedStepProb_eq hm hQ w k y
      rw [hPQ, hP y, show ((if y = k then (1 / 2 : ℝ) else 0) +
          (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * mix αQ y) -
          ((if y = k then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * mix α y) =
          (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * (mix αQ y - mix α y) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinner : mix αQ y - mix α y = ∑ i : Fin m, ∑ dir : Bool,
          ((if y = gridNeighbor k i dir then αQ i dir - α i dir else 0) +
            if y = k then -(αQ i dir - α i dir) else 0) := by
        simp only [mix]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun dir _ ↦ by split_ifs <;> ring
      rw [hinner]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun dir _ ↦ ?_)
      refine (abs_add_le _ _).trans (add_le_add (by simp only [δ]; split_ifs <;> simp) ?_)
      simp only [δ]; split_ifs
      · rw [abs_neg]
      · simp
  calc
    ∑ y, |quantizedStepProb Q w k y - ((gridMetropolisKernel m N w).stdLazyKernel k).real {y}|
        ≤ ∑ y, (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ dir : Bool,
            ((if y = gridNeighbor k i dir then δ i dir else 0) + if y = k then δ i dir else 0) :=
          Finset.sum_le_sum fun y _ ↦ hdiff y
    _ = (1 / 2 : ℝ) * (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ dir : Bool, ∑ y : Fin m → Fin N,
          ((if y = gridNeighbor k i dir then δ i dir else 0) + if y = k then δ i dir else 0) := by
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ dir : Bool, δ i dir := by
          have hy : ∀ (i : Fin m) (dir : Bool), (∑ y : Fin m → Fin N,
              ((if y = gridNeighbor k i dir then δ i dir else 0) +
                if y = k then δ i dir else 0)) = 2 * δ i dir := fun i dir ↦ by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [two_mul]
          simp_rw [hy, ← Finset.mul_sum]; ring
    _ ≤ (2 * (m : ℝ))⁻¹ * ∑ _i : Fin m, ∑ _dir : Bool, (Q : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun dir _ ↦ ?_) (by positivity)
          have hfilter :
              (Finset.univ.filter fun q : Fin Q ↦
                  ((q : ℕ) : ℝ) / (Q : ℝ) < w (gridNeighbor k i dir) / w k) =
                Finset.univ.filter fun q : Fin Q ↦ ((q : ℕ) : ℝ) / (Q : ℝ) < α i dir := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, α, lt_min_iff]
            exact ⟨fun h ↦ ⟨(div_lt_one hQ_pos).mpr (Nat.cast_lt.mpr q.isLt), h⟩, fun h ↦ h.2⟩
          simp only [δ, αQ, hfilter]
          exact abs_quantized_accept_sub_le hQ
            (le_min zero_le_one (div_nonneg (hw _).le (hw _).le)) (min_le_left _ _)
    _ = (Q : ℝ)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_ofNat]
          field_simp [h2m_pos.ne']

private theorem stdLazyKernel_pow_succ_real_singleton {m N : ℕ} (hm : 0 < m)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) (t : ℕ) (k₀ y : Fin m → Fin N) :
    (((gridMetropolisKernel m N w).stdLazyKernel ^ (t + 1)) k₀).real {y} =
      ∑ k₁ : Fin m → Fin N,
        ((gridMetropolisKernel m N w).stdLazyKernel k₀).real {k₁} *
          (((gridMetropolisKernel m N w).stdLazyKernel ^ t) k₁).real {y} := by
  have : IsMarkovKernel (gridMetropolisKernel m N w) := isMarkovKernel_gridMetropolisKernel hm hw
  let κ := (gridMetropolisKernel m N w).stdLazyKernel
  have h1 : (κ ^ (t + 1)) k₀ {y} = ∫⁻ k₁, (κ ^ t) k₁ {y} ∂(κ k₀) := by
    have hadd := Kernel.pow_add_apply_eq_lintegral κ 1 t k₀ (measurableSet_singleton y)
    rwa [Nat.add_comm 1 t, pow_one] at hadd
  rw [Measure.real_def, h1, lintegral_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun k₁ _ ↦ by
    rw [ENNReal.toReal_mul, Measure.real_def, Measure.real_def, mul_comm]

/-- Total-variation perturbation bound for `t` steps of the `Q`-quantized lazy Metropolis walk
against the exact `t`-step standard lazy Metropolis kernel. -/
theorem tvDist_quantizedLazyWalkPMF_le {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k) (t : ℕ) (k₀ : Fin m → Fin N) :
    tvDist (quantizedLazyWalkPMF hm hQ w t k₀).toMeasure
        (((gridMetropolisKernel m N w).stdLazyKernel ^ t) k₀) ≤
      (t : ℝ) / (Q : ℝ) := by
  have : IsMarkovKernel (gridMetropolisKernel m N w) := isMarkovKernel_gridMetropolisKernel hm hw
  let κ := (gridMetropolisKernel m N w).stdLazyKernel
  induction t generalizing k₀ with
  | zero =>
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Nat.cast_zero, zero_div]
    refine le_of_eq (Finset.sum_eq_zero fun y _ ↦ ?_)
    rw [quantizedLazyWalkPMF_real_singleton]
    have hpow0 : ((κ ^ 0) k₀).real {y} = if y = k₀ then 1 else 0 := by
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real_def,
        Measure.dirac_apply' k₀ (measurableSet_singleton y)]
      by_cases hy : y = k₀
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    have hcard0 : Fintype.card (Fin 0 → Bool × Fin m × Bool × Fin Q) = 1 := by simp
    have hfilt : (Finset.univ.filter fun rs : Fin 0 → Bool × Fin m × Bool × Fin Q ↦
        quantizedLazyWalk w 0 k₀ rs = y).card = if y = k₀ then 1 else 0 := by
      simp only [quantizedLazyWalk_zero, eq_comm (a := k₀) (b := y)]
      by_cases hy : y = k₀ <;> simp [hy]
    rw [hpow0, hcard0, hfilt, Nat.cast_one, div_one]; split_ifs <;> simp
  | succ t ih =>
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
    let pQ : (Fin m → Fin N) → (Fin m → Fin N) → ℝ := quantizedStepProb Q w
    let q : ℕ → (Fin m → Fin N) → (Fin m → Fin N) → ℝ :=
      fun s k y ↦ (quantizedLazyWalkPMF hm hQ w s k).toMeasure.real {y}
    let p : ℕ → (Fin m → Fin N) → (Fin m → Fin N) → ℝ := fun s k y ↦ ((κ ^ s) k).real {y}
    have hsplit : ∀ y : Fin m → Fin N,
        |q (t + 1) k₀ y - p (t + 1) k₀ y| ≤
          (∑ k₁, pQ k₀ k₁ * |q t k₁ y - p t k₁ y|) +
            ∑ k₁, |pQ k₀ k₁ - (κ k₀).real {k₁}| * p t k₁ y := fun y ↦ by
      have hdecomp : q (t + 1) k₀ y - p (t + 1) k₀ y =
          (∑ k₁, pQ k₀ k₁ * (q t k₁ y - p t k₁ y)) +
            ∑ k₁, (pQ k₀ k₁ - (κ k₀).real {k₁}) * p t k₁ y := by
        simp only [q, p, pQ]
        rw [quantizedLazyWalkPMF_real_singleton_succ, stdLazyKernel_pow_succ_real_singleton hm hw,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₁ _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (quantizedStepProb_nonneg Q w k₀ k₁)]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₁ _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    have hsum : (∑ y, |q (t + 1) k₀ y - p (t + 1) k₀ y|) ≤
        (∑ k₁, pQ k₀ k₁ * ∑ y, |q t k₁ y - p t k₁ y|) +
          ∑ k₁, |pQ k₀ k₁ - (κ k₀).real {k₁}| * ∑ y, p t k₁ y := by
      refine (Finset.sum_le_sum fun y _ ↦ hsplit y).trans_eq ?_
      rw [Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        (Finset.mul_sum _ _ _).symm)
    have hpart1 : (∑ k₁, pQ k₀ k₁ * ∑ y, |q t k₁ y - p t k₁ y|) ≤ (t : ℝ) / (Q : ℝ) := by
      calc
        _ ≤ ∑ k₁, pQ k₀ k₁ * ((t : ℝ) / (Q : ℝ)) := Finset.sum_le_sum fun k₁ _ ↦
              mul_le_mul_of_nonneg_left (by have h := ih k₁; rwa [tvDist_eq_tsum_abs_singleton,
                tsum_fintype] at h) (quantizedStepProb_nonneg Q w k₀ k₁)
        _ = (∑ k₁, pQ k₀ k₁) * ((t : ℝ) / (Q : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = (t : ℝ) / (Q : ℝ) := by rw [sum_quantizedStepProb hm hQ w k₀, one_mul]
    have hpart2 : (∑ k₁, |pQ k₀ k₁ - (κ k₀).real {k₁}| * ∑ y, p t k₁ y) ≤ (Q : ℝ)⁻¹ := by
      have hprob : ∀ k₁, ∑ y, p t k₁ y = 1 := fun k₁ ↦ by
        have : IsProbabilityMeasure ((κ ^ t) k₁) := inferInstance
        simp [p, MeasureTheory.sum_measureReal_singleton]
      simp_rw [hprob, mul_one]
      exact sum_abs_quantizedStep_sub_stdLazy_le hm hQ hw k₀
    calc
      ∑ y, |q (t + 1) k₀ y - p (t + 1) k₀ y|
          ≤ (t : ℝ) / (Q : ℝ) + (Q : ℝ)⁻¹ := hsum.trans (add_le_add hpart1 hpart2)
      _ = ((t + 1 : ℕ) : ℝ) / (Q : ℝ) := by rw [Nat.cast_add, Nat.cast_one, add_div, one_div]

/-- Total-variation distance from the `t`-step `Q`-quantized lazy Metropolis walk to the target
grid measure `gridWeightMeasure w`, combining spectral-gap mixing with the quantization
perturbation bound. -/
theorem tvDist_quantizedLazyWalkPMF_target_le {m N Q : ℕ} (hm : 0 < m) (hN : 2 ≤ N) (hQ : 0 < Q)
    {C_P C_osc : ℝ} (hCP : 0 < C_P) (hCosc : 1 ≤ C_osc)
    {w : (Fin m → Fin N) → ℝ} (hw : ∀ k, 0 < w k)
    (hadj : ∀ (i : Fin m) (k : Fin m → Fin N) (h : (k i : ℕ) + 1 < N),
      C_osc⁻¹ * w k ≤ w (Function.update k i ⟨(k i : ℕ) + 1, h⟩))
    (hPoinc : ∀ f : (Fin m → Fin N) → ℝ,
      (∑ k, w k)⁻¹ * ∑ k, w k * (f k - (∑ k, w k)⁻¹ * ∑ k', w k' * f k') ^ 2 ≤
        C_P * ((∑ k, w k)⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
          if h : (k i : ℕ) + 1 < N then
            w k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
          else 0))
    (k₀ : Fin m → Fin N) (t : ℕ) :
    tvDist (quantizedLazyWalkPMF hm hQ w t k₀).toMeasure (gridWeightMeasure w) ≤
      (t : ℝ) / (Q : ℝ) +
        (1 / Real.sqrt ((gridWeightMeasure w).real {k₀})) *
          Real.exp (-(4 * (m : ℝ) * C_osc * C_P)⁻¹ * (t : ℝ)) := by
  have : IsMarkovKernel (gridMetropolisKernel m N w) := isMarkovKernel_gridMetropolisKernel hm hw
  exact (tvDist_triangle (quantizedLazyWalkPMF hm hQ w t k₀).toMeasure
    (((gridMetropolisKernel m N w).stdLazyKernel ^ t) k₀) (gridWeightMeasure w)).trans
    (add_le_add (tvDist_quantizedLazyWalkPMF_le hm hQ hw t k₀)
      (tvDist_gridMetropolis_stdLazy_pow_le hm hN hCP hCosc hw hadj hPoinc k₀ t))

/-! ### Section 5: Adaptive decision-tree realization for annealed densities -/

/-- Adaptive decision tree realizing `t` steps of the `Q`-quantized lazy Metropolis walk for
the annealed log-concave weights `k ↦ annealedLogConcave β g (centeredGridPoint m L N k)`
given oracle access to `g : EuclideanSpace ℝ (Fin m) → ℝ`. -/
def quantizedWalkDTree (m N Q : ℕ) (L β : ℝ) :
    (t : ℕ) → (Fin m → Fin N) → (Fin t → Bool × Fin m × Bool × Fin Q) →
      QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ (Fin m → Fin N)
  | 0, k₀, _ => .leaf k₀
  | t + 1, k₀, rs =>
      let r := rs 0
      let rs' : Fin t → Bool × Fin m × Bool × Fin Q := fun s ↦ rs s.succ
      if !r.1 then
        quantizedWalkDTree m N Q L β t k₀ rs'
      else
        let k' := gridNeighbor k₀ r.2.1 r.2.2.1
        .node (centeredGridPoint m L N k₀) fun a ↦
          .node (centeredGridPoint m L N k') fun a' ↦
            let wk := a ^ β * Real.exp (-(1 - β) * ‖centeredGridPoint m L N k₀‖ ^ 2 / 2)
            let wk' := a' ^ β * Real.exp (-(1 - β) * ‖centeredGridPoint m L N k'‖ ^ 2 / 2)
            let kNext := if ((r.2.2.2 : ℕ) : ℝ) / (Q : ℝ) < wk' / wk then k' else k₀
            quantizedWalkDTree m N Q L β t kNext rs'

/-- Base case of `quantizedWalkDTree`. -/
@[simp]
theorem quantizedWalkDTree_zero (m N Q : ℕ) (L β : ℝ) (k₀ : Fin m → Fin N)
    (rs : Fin 0 → Bool × Fin m × Bool × Fin Q) :
    quantizedWalkDTree m N Q L β 0 k₀ rs = .leaf k₀ := by
  rfl

/-- Recursive unfolding of `quantizedWalkDTree`. -/
theorem quantizedWalkDTree_succ (m N Q : ℕ) (L β : ℝ) (t : ℕ) (k₀ : Fin m → Fin N)
    (rs : Fin (t + 1) → Bool × Fin m × Bool × Fin Q) :
    quantizedWalkDTree m N Q L β (t + 1) k₀ rs =
      let r := rs 0
      let rs' : Fin t → Bool × Fin m × Bool × Fin Q := fun s ↦ rs s.succ
      if !r.1 then
        quantizedWalkDTree m N Q L β t k₀ rs'
      else
        let k' := gridNeighbor k₀ r.2.1 r.2.2.1
        .node (centeredGridPoint m L N k₀) fun a ↦
          .node (centeredGridPoint m L N k') fun a' ↦
            let wk := a ^ β * Real.exp (-(1 - β) * ‖centeredGridPoint m L N k₀‖ ^ 2 / 2)
            let wk' := a' ^ β * Real.exp (-(1 - β) * ‖centeredGridPoint m L N k'‖ ^ 2 / 2)
            let kNext := if ((r.2.2.2 : ℕ) : ℝ) / (Q : ℝ) < wk' / wk then k' else k₀
            quantizedWalkDTree m N Q L β t kNext rs' := by
  rfl

/-- The decision tree `quantizedWalkDTree` makes at most `2 * t` oracle queries on every input
function `g`. -/
theorem cost_quantizedWalkDTree_le (m N Q : ℕ) (L β : ℝ) (t : ℕ) (k₀ : Fin m → Fin N)
    (rs : Fin t → Bool × Fin m × Bool × Fin Q) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (quantizedWalkDTree m N Q L β t k₀ rs).cost g ≤ 2 * t := by
  induction t generalizing k₀ with
  | zero => simp [QueryComplexity.DTree.cost_leaf]
  | succ t ih =>
    rw [quantizedWalkDTree_succ]; dsimp only
    cases hlazy : (rs 0).1
    · simp only [Bool.not_false, ↓reduceIte]
      exact (ih k₀ (fun s ↦ rs s.succ)).trans (by omega)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryComplexity.DTree.cost_node]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _) 1) 1).trans (by omega)

/-- Evaluating `quantizedWalkDTree` on oracle `g` reproduces `quantizedLazyWalk` with the
annealed grid weights `k ↦ annealedLogConcave β g (centeredGridPoint m L N k)`. -/
theorem eval_quantizedWalkDTree (m N Q : ℕ) (L β : ℝ) (t : ℕ) (k₀ : Fin m → Fin N)
    (rs : Fin t → Bool × Fin m × Bool × Fin Q) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (quantizedWalkDTree m N Q L β t k₀ rs).eval g =
      quantizedLazyWalk (fun k ↦ annealedLogConcave β g (centeredGridPoint m L N k)) t k₀ rs := by
  induction t generalizing k₀ with
  | zero => simp [QueryComplexity.DTree.eval_leaf]
  | succ t ih =>
    rw [quantizedWalkDTree_succ, quantizedLazyWalk_succ]; dsimp only
    cases hlazy : (rs 0).1
    · simp only [Bool.not_false, ↓reduceIte, ih, quantizedLazyStep_def, hlazy]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryComplexity.DTree.eval_node,
        ih, quantizedLazyStep_def, hlazy, annealedLogConcave_def]

end

end MeasureTheory
