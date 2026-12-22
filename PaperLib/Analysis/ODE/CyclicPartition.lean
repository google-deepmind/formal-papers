/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Equitable Cyclic Workload-Balancing ODEs on the Circle

This module develops the general theory of equitable cyclic workload-balancing ordinary
differential equations on the circle `ℝ / Lℤ` for `N` agents (`[NeZero N]`), a continuous
`L`-periodic density `ρ : ℝ → ℝ`, and a scalar feedback gain `κ : ℝ`:

1. **Cyclic indexing and lifted arc workloads**: we define `ODE.cyclicNext`, `ODE.cyclicPrev`,
   their equivalence `ODE.cyclicNextEquiv`, the lifted upper boundary `ODE.liftedUpper`, the
   arc workload `ODE.cyclicWorkload`, the mean workload `ODE.meanCyclicWorkload`, the quadratic
   workload-imbalance Lyapunov functional `ODE.cyclicPartitionLyapunov`, and the solution predicate
   `ODE.IsCyclicPartitionSol`.
2. **Conservation and discrete cycle Poincaré inequality**: we prove total workload conservation
   `ODE.sum_cyclicWorkload` (hence zero-sum deviation `ODE.sum_cyclicWorkload_sub_mean`) and the
   discrete cycle-graph Poincaré inequality `ODE.sum_sq_le_cycle_diff_sq` bounding `∑ i, y i ^ 2`
   by `((N : ℝ) ^ 2 / 2) * ∑ i, (y i - y (cyclicPrev i)) ^ 2` for zero-sum vectors `y`.
3. **Lyapunov dissipation and global exponential equilibration**: we differentiate
   `ODE.cyclicWorkload` (`ODE.hasDerivAt_cyclicWorkload`) and `ODE.cyclicPartitionLyapunov` along
   solutions (`ODE.hasDerivAt_cyclicPartitionLyapunov`), characterize equilibria
   (`ODE.cyclicPartition_equilibrium_iff`), and under `0 < κ` and a uniform positive lower bound
   `0 < ρ_min ≤ ρ θ` prove global exponential Lyapunov decay
   (`ODE.cyclicPartitionLyapunov_le_exp`), convergence of every arc workload to the mean
   (`ODE.tendsto_cyclicWorkload_mean`), and explicit exponential decay of adjacent workload
   differences (`ODE.abs_cyclicWorkload_sub_prev_le_exp`,
   `ODE.exists_exp_decay_cyclicWorkload_diff`).
4. **Non-vacuity and sharpness witnesses**: on the nontrivial index space `Fin 2` with
   `L = 2 * Real.pi`, `ρ = fun _ ↦ 1`, and `κ = 1`, we exhibit the constant equitable partition
   and an explicit non-equilibrium exponentially decaying solution satisfying
   `ODE.IsCyclicPartitionSol`, alongside the rigid-rotation drift failing
   `ODE.IsCyclicPartitionSol`.

## Main declarations

* `ODE.cyclicNext`, `ODE.cyclicPrev`, `ODE.cyclicNextEquiv`, `ODE.sum_cyclicNext`,
  `ODE.sum_cyclicPrev`.
* `ODE.liftedUpper`, `ODE.cyclicWorkload`, `ODE.meanCyclicWorkload`,
  `ODE.cyclicPartitionLyapunov`, `ODE.IsCyclicPartitionSol`.
* `ODE.sum_cyclicWorkload`, `ODE.sum_cyclicWorkload_sub_mean`, `ODE.sum_sq_le_cycle_diff_sq`.
* `ODE.hasDerivAt_cyclicWorkload`, `ODE.hasDerivAt_cyclicPartitionLyapunov`,
  `ODE.cyclicPartition_equilibrium_iff`, `ODE.cyclicPartitionLyapunov_le_exp`,
  `ODE.tendsto_cyclicWorkload_mean`, `ODE.abs_cyclicWorkload_sub_prev_le_exp`,
  `ODE.exists_exp_decay_cyclicWorkload_diff`.
* `ODE.isCyclicPartitionSol_equitable_witness`, `ODE.isCyclicPartitionSol_decay_witness`,
  `ODE.not_isCyclicPartitionSol_drift_witness`.

## References

* Mengmeng Gao, Dun Zhou, *Dynamics of a class of time-period strongly 2-cooperative system:
  Integer-valued Lyapunov function and embedding property of limit sets*, arXiv:2401.08137
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Topology

namespace ODE

/-! ## Cyclic Indexing and Sum Reindexing -/

section CyclicIndexing

variable {N : ℕ} [NeZero N]

/-- Cyclic successor on `Fin N`: `i ↦ (i + 1) mod N`. -/
def cyclicNext (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Defining equality for `ODE.cyclicNext`. -/
theorem cyclicNext_def (i : Fin N) :
    cyclicNext i = ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := rfl

@[simp, grind =]
theorem cyclicNext_val (i : Fin N) : (cyclicNext i).val = (i.val + 1) % N := rfl

/-- When `i.val + 1 < N`, `ODE.cyclicNext i` has value `i.val + 1`. -/
theorem cyclicNext_of_lt {i : Fin N} (h : i.val + 1 < N) :
    cyclicNext i = ⟨i.val + 1, h⟩ := by
  ext
  simp [Nat.mod_eq_of_lt h]

/-- When `i.val + 1 = N`, `ODE.cyclicNext i` wraps around to `0`. -/
theorem cyclicNext_of_eq {i : Fin N} (h : i.val + 1 = N) :
    cyclicNext i = ⟨0, NeZero.pos N⟩ := by
  ext
  simp [h]

/-- Cyclic predecessor on `Fin N`: `i ↦ (i + N - 1) mod N`. -/
def cyclicPrev (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Defining equality for `ODE.cyclicPrev`. -/
theorem cyclicPrev_def (i : Fin N) :
    cyclicPrev i = ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := rfl

@[simp, grind =]
theorem cyclicPrev_val (i : Fin N) : (cyclicPrev i).val = (i.val + N - 1) % N := rfl

@[simp, grind =]
theorem cyclicPrev_cyclicNext (i : Fin N) : cyclicPrev (cyclicNext i) = i := by
  ext
  have hN : 1 ≤ N := NeZero.pos N
  have hi : i.val < N := i.isLt
  have hmod : ((i.val + 1) % N + N - 1) = (i.val + 1) % N + (N - 1) := by omega
  rw [cyclicPrev_val, cyclicNext_val, hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : i.val + 1 + (N - 1) = i.val + N := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

@[simp, grind =]
theorem cyclicNext_cyclicPrev (i : Fin N) : cyclicNext (cyclicPrev i) = i := by
  ext
  have hN : 1 ≤ N := NeZero.pos N
  have hi : i.val < N := i.isLt
  have hsub : i.val + N - 1 = i.val + (N - 1) := by omega
  rw [cyclicNext_val, cyclicPrev_val, hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : i.val + (N - 1) + 1 = i.val + N := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- `ODE.cyclicNext` is injective on `Fin N`. -/
theorem cyclicNext_injective : Injective (cyclicNext (N := N)) :=
  fun _ _ h ↦ by simpa using congrArg cyclicPrev h

/-- `ODE.cyclicPrev` is injective on `Fin N`. -/
theorem cyclicPrev_injective : Injective (cyclicPrev (N := N)) :=
  fun _ _ h ↦ by simpa using congrArg cyclicNext h

end CyclicIndexing

/-- Equivalence on `Fin N` given by the cyclic shift `ODE.cyclicNext` and its inverse
`ODE.cyclicPrev`. -/
def cyclicNextEquiv (N : ℕ) [NeZero N] : Fin N ≃ Fin N where
  toFun := cyclicNext
  invFun := cyclicPrev
  left_inv := cyclicPrev_cyclicNext
  right_inv := cyclicNext_cyclicPrev

section CyclicEquivLemmas

variable {N : ℕ} [NeZero N]

@[simp, grind =]
theorem cyclicNextEquiv_apply (i : Fin N) : cyclicNextEquiv N i = cyclicNext i := rfl

@[simp, grind =]
theorem cyclicNextEquiv_symm_apply (i : Fin N) : (cyclicNextEquiv N).symm i = cyclicPrev i := rfl

/-- Reindexing a finite sum over `Fin N` by `ODE.cyclicNext`. -/
theorem sum_cyclicNext {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    (∑ i : Fin N, f (cyclicNext i)) = ∑ i : Fin N, f i :=
  Equiv.sum_comp (cyclicNextEquiv N) f

/-- Reindexing a finite sum over `Fin N` by `ODE.cyclicPrev`. -/
theorem sum_cyclicPrev {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    (∑ i : Fin N, f (cyclicPrev i)) = ∑ i : Fin N, f i :=
  Equiv.sum_comp (cyclicNextEquiv N).symm f

end CyclicEquivLemmas

/-! ## Lifted Arcs, Cyclic Workloads, Lyapunov Energy, and Solution Predicate -/

section Definitions

/-- Lifted upper endpoint of the `i`-th cyclic arc on the circle of period `L`: for `i + 1 < N`
this is `s (i + 1)`, and for the final index `i = N - 1` it wraps to `s 0 + L`. -/
def liftedUpper {N : ℕ} [NeZero N] (L : ℝ) (s : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : i.val + 1 < N then s ⟨i.val + 1, h⟩ else s ⟨0, NeZero.pos N⟩ + L

/-- Defining equality for `ODE.liftedUpper`. -/
theorem liftedUpper_def {N : ℕ} [NeZero N] (L : ℝ) (s : Fin N → ℝ) (i : Fin N) :
    liftedUpper L s i =
      if h : i.val + 1 < N then s ⟨i.val + 1, h⟩ else s ⟨0, NeZero.pos N⟩ + L := rfl

@[simp, grind =]
theorem liftedUpper_of_lt {N : ℕ} [NeZero N] (L : ℝ) (s : Fin N → ℝ) {i : Fin N}
    (h : i.val + 1 < N) : liftedUpper L s i = s ⟨i.val + 1, h⟩ := by
  simp [liftedUpper_def, h]

@[simp, grind =]
theorem liftedUpper_of_not_lt {N : ℕ} [NeZero N] (L : ℝ) (s : Fin N → ℝ) {i : Fin N}
    (h : ¬ i.val + 1 < N) : liftedUpper L s i = s ⟨0, NeZero.pos N⟩ + L := by
  simp [liftedUpper_def, h]

/-- Workload on the `i`-th cyclic arc `[s i, liftedUpper L s i]` for density `ρ`. -/
noncomputable def cyclicWorkload {N : ℕ} [NeZero N] (L : ℝ) (ρ : ℝ → ℝ) (s : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ∫ θ in s i..liftedUpper L s i, ρ θ

/-- Defining equality for `ODE.cyclicWorkload`. -/
theorem cyclicWorkload_def {N : ℕ} [NeZero N] (L : ℝ) (ρ : ℝ → ℝ) (s : Fin N → ℝ) (i : Fin N) :
    cyclicWorkload L ρ s i = ∫ θ in s i..liftedUpper L s i, ρ θ := rfl

@[simp]
theorem cyclicWorkload_const {N : ℕ} [NeZero N] (L c : ℝ) (s : Fin N → ℝ) (i : Fin N) :
    cyclicWorkload L (fun _ ↦ c) s i = (liftedUpper L s i - s i) * c := by
  simp [cyclicWorkload_def]

@[simp]
theorem cyclicWorkload_smul {N : ℕ} [NeZero N] (L c : ℝ) (ρ : ℝ → ℝ) (s : Fin N → ℝ)
    (i : Fin N) :
    cyclicWorkload L (fun θ ↦ c * ρ θ) s i = c * cyclicWorkload L ρ s i := by
  simp [cyclicWorkload_def, intervalIntegral.integral_const_mul]

/-- Mean cyclic workload per agent over one period `L` for `N` agents. -/
noncomputable def meanCyclicWorkload (L : ℝ) (ρ : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∫ θ in (0 : ℝ)..L, ρ θ) / (N : ℝ)

/-- Defining equality for `ODE.meanCyclicWorkload`. -/
theorem meanCyclicWorkload_def (L : ℝ) (ρ : ℝ → ℝ) (N : ℕ) :
    meanCyclicWorkload L ρ N = (∫ θ in (0 : ℝ)..L, ρ θ) / (N : ℝ) := rfl

@[simp]
theorem meanCyclicWorkload_const (L c : ℝ) (N : ℕ) :
    meanCyclicWorkload L (fun _ ↦ c) N = L * c / (N : ℝ) := by
  simp [meanCyclicWorkload_def]

@[simp]
theorem meanCyclicWorkload_smul (L c : ℝ) (ρ : ℝ → ℝ) (N : ℕ) :
    meanCyclicWorkload L (fun θ ↦ c * ρ θ) N = c * meanCyclicWorkload L ρ N := by
  simp [meanCyclicWorkload_def, intervalIntegral.integral_const_mul, mul_div_assoc']

@[simp, grind =]
theorem meanCyclicWorkload_zero_period (ρ : ℝ → ℝ) (N : ℕ) :
    meanCyclicWorkload 0 ρ N = 0 := by
  simp [meanCyclicWorkload_def]

@[simp, grind =]
theorem meanCyclicWorkload_zero_count (L : ℝ) (ρ : ℝ → ℝ) :
    meanCyclicWorkload L ρ 0 = 0 := by
  simp [meanCyclicWorkload_def]

/-- Quadratic Lyapunov energy measuring the `L²` workload imbalance across the `N` cyclic arcs. -/
noncomputable def cyclicPartitionLyapunov {N : ℕ} [NeZero N] (L : ℝ) (ρ : ℝ → ℝ)
    (s : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (cyclicWorkload L ρ s i - meanCyclicWorkload L ρ N) ^ 2

/-- Defining equality for `ODE.cyclicPartitionLyapunov`. -/
theorem cyclicPartitionLyapunov_def {N : ℕ} [NeZero N] (L : ℝ) (ρ : ℝ → ℝ) (s : Fin N → ℝ) :
    cyclicPartitionLyapunov L ρ s =
      (1 / 2 : ℝ) * ∑ i : Fin N, (cyclicWorkload L ρ s i - meanCyclicWorkload L ρ N) ^ 2 := rfl

/-- `ODE.cyclicPartitionLyapunov` is always nonnegative. -/
theorem cyclicPartitionLyapunov_nonneg {N : ℕ} [NeZero N] (L : ℝ) (ρ : ℝ → ℝ) (s : Fin N → ℝ) :
    0 ≤ cyclicPartitionLyapunov L ρ s := by
  rw [cyclicPartitionLyapunov_def]
  positivity

@[simp]
theorem cyclicPartitionLyapunov_smul {N : ℕ} [NeZero N] (L c : ℝ) (ρ : ℝ → ℝ)
    (s : Fin N → ℝ) :
    cyclicPartitionLyapunov L (fun θ ↦ c * ρ θ) s =
      c ^ 2 * cyclicPartitionLyapunov L ρ s := by
  simp only [cyclicPartitionLyapunov_def, cyclicWorkload_smul, meanCyclicWorkload_smul]
  have hsq : ∀ i : Fin N, (c * cyclicWorkload L ρ s i - c * meanCyclicWorkload L ρ N) ^ 2 =
      c ^ 2 * (cyclicWorkload L ρ s i - meanCyclicWorkload L ρ N) ^ 2 := fun i ↦ by ring
  simp_rw [hsq, ← Finset.mul_sum]
  ring

@[simp, grind =]
theorem cyclicPartitionLyapunov_eq_zero_iff {N : ℕ} [NeZero N] (L : ℝ) (ρ : ℝ → ℝ)
    (s : Fin N → ℝ) :
    cyclicPartitionLyapunov L ρ s = 0 ↔
      ∀ i : Fin N, cyclicWorkload L ρ s i = meanCyclicWorkload L ρ N := by
  rw [cyclicPartitionLyapunov_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- A trajectory `s : ℝ → Fin N → ℝ` solves the equitable cyclic workload-balancing ODE with
period `L`, gain `κ`, and density `ρ` if for all `t ≥ 0` and `i : Fin N`,
`d/dt (s t i) = κ * (cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i))`. -/
def IsCyclicPartitionSol {N : ℕ} [NeZero N] (L κ : ℝ) (ρ : ℝ → ℝ)
    (s : ℝ → Fin N → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ s τ i)
      (κ * (cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i))) t

/-- Defining equality for `ODE.IsCyclicPartitionSol`. -/
theorem isCyclicPartitionSol_def {N : ℕ} [NeZero N] (L κ : ℝ) (ρ : ℝ → ℝ)
    (s : ℝ → Fin N → ℝ) :
    IsCyclicPartitionSol L κ ρ s =
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ s τ i)
          (κ * (cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i))) t) :=
  rfl

@[simp, grind =]
theorem isCyclicPartitionSol_iff {N : ℕ} [NeZero N] {L κ : ℝ} {ρ : ℝ → ℝ}
    {s : ℝ → Fin N → ℝ} :
    IsCyclicPartitionSol L κ ρ s ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ s τ i)
          (κ * (cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i))) t :=
  Iff.rfl

end Definitions

/-! ## Total Workload Conservation and Discrete Cycle Poincaré Inequality -/

section ConservationAndPoincare

/-- For any continuous `L`-periodic density `ρ`, the sum of all `N` cyclic workloads equals the
total integral `∫ θ in (0 : ℝ)..L, ρ θ`, regardless of the ordering of the points `s i`. -/
theorem sum_cyclicWorkload {N : ℕ} [NeZero N] {L : ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L) (s : Fin N → ℝ) :
    ∑ i : Fin N, cyclicWorkload L ρ s i = ∫ θ in (0 : ℝ)..L, ρ θ := by
  let endpt : ℕ → ℝ := fun k ↦ if h : k < N then s ⟨k, h⟩ else s ⟨0, NeZero.pos N⟩ + L
  have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, ∫ θ in endpt j..endpt (j + 1), ρ θ =
      ∫ θ in endpt 0..endpt k, ρ θ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hρ_cont.intervalIntegrable _ _) (hρ_cont.intervalIntegrable _ _)
  have hterm : ∀ i : Fin N,
      cyclicWorkload L ρ s i = ∫ θ in endpt i.val..endpt (i.val + 1), ρ θ := fun i ↦ by
    rw [cyclicWorkload_def, liftedUpper_def]
    have hendpt : endpt i.val = s i := by simp [endpt, i.isLt]
    rw [hendpt]
  have hsum_eq : ∑ i : Fin N, cyclicWorkload L ρ s i =
      ∑ j ∈ Finset.range N, ∫ θ in endpt j..endpt (j + 1), ρ θ := by
    simp_rw [hterm]
    exact (Finset.sum_range (fun j ↦ ∫ θ in endpt j..endpt (j + 1), ρ θ)).symm
  rw [hsum_eq, htel N]
  have h0 : endpt 0 = s ⟨0, NeZero.pos N⟩ := by simp [endpt, NeZero.pos N]
  have hN : endpt N = s ⟨0, NeZero.pos N⟩ + L := by simp [endpt]
  rw [h0, hN]
  simpa using hρ_per.intervalIntegral_add_eq (s ⟨0, NeZero.pos N⟩) 0

/-- For any continuous `L`-periodic density `ρ`, the deviations of the cyclic workloads from
`ODE.meanCyclicWorkload L ρ N` sum to zero. -/
theorem sum_cyclicWorkload_sub_mean {N : ℕ} [NeZero N] {L : ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L) (s : Fin N → ℝ) :
    ∑ i : Fin N, (cyclicWorkload L ρ s i - meanCyclicWorkload L ρ N) = 0 := by
  rw [Finset.sum_sub_distrib, sum_cyclicWorkload hρ_cont hρ_per s, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, meanCyclicWorkload_def]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mul_div_cancel₀ _ hN, sub_self]

private lemma iterate_cyclicNext_val {N : ℕ} [NeZero N] (a : Fin N) (r : ℕ) :
    (cyclicNext^[r] a).val = (a.val + r) % N := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ r ih =>
      rw [Function.iterate_succ_apply', cyclicNext_val, ih, Nat.add_mod, Nat.mod_mod,
        ← Nat.add_mod, add_assoc]

private lemma abs_sub_le_sum_abs_cycle_diff {N : ℕ} [NeZero N] (y : Fin N → ℝ)
    (i j : Fin N) :
    |y i - y j| ≤ ∑ k : Fin N, |y k - y (cyclicPrev k)| := by
  let m : ℕ := (i.val + N - j.val) % N
  have hm_lt : m < N := Nat.mod_lt _ (NeZero.pos N)
  have hj_reach : cyclicNext^[m] j = i := by
    ext
    rw [iterate_cyclicNext_val]
    have h1 : (j.val + ((i.val + N - j.val) % N)) % N =
        (j.val + (i.val + N - j.val)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : j.val + (i.val + N - j.val) = i.val + N := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have htel_gen : ∀ k : ℕ,
      y (cyclicNext^[k] j) - y j =
        ∑ r ∈ Finset.range k, (y (cyclicNext^[r + 1] j) - y (cyclicNext^[r] j)) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply']
        ring
  have htel : y i - y j =
      ∑ r ∈ Finset.range m, (y (cyclicNext^[r + 1] j) - y (cyclicNext^[r] j)) := by
    simpa [hj_reach] using htel_gen m
  have hrew : ∀ r : ℕ, y (cyclicNext^[r + 1] j) - y (cyclicNext^[r] j) =
      y (cyclicNext^[r + 1] j) - y (cyclicPrev (cyclicNext^[r + 1] j)) := fun r ↦ by
    rw [Function.iterate_succ_apply', cyclicPrev_cyclicNext]
  rw [htel]
  calc
    |∑ r ∈ Finset.range m, (y (cyclicNext^[r + 1] j) - y (cyclicNext^[r] j))|
        ≤ ∑ r ∈ Finset.range m, |y (cyclicNext^[r + 1] j) - y (cyclicNext^[r] j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range m,
          |y (cyclicNext^[r + 1] j) - y (cyclicPrev (cyclicNext^[r + 1] j))| := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hrew r]
    _ = ∑ k ∈ (Finset.range m).image (fun r ↦ cyclicNext^[r + 1] j),
          |y k - y (cyclicPrev k)| := by
      symm
      refine Finset.sum_image fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_
      have hr₁_lt : r₁ < N := lt_trans (Finset.mem_range.mp hr₁) hm_lt
      have hr₂_lt : r₂ < N := lt_trans (Finset.mem_range.mp hr₂) hm_lt
      have hmod1 : j.val + 1 + r₁ ≡ j.val + 1 + r₂ [MOD N] := by
        have hval := congrArg Fin.val hEq
        simp only [iterate_cyclicNext_val] at hval
        rw [Nat.ModEq]
        simpa [add_assoc, add_comm, add_left_comm] using hval
      have hmod2 : r₁ ≡ r₂ [MOD N] := Nat.ModEq.add_left_cancel' (j.val + 1) hmod1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hmod2
    _ ≤ ∑ k : Fin N, |y k - y (cyclicPrev k)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- **Discrete cycle-graph Poincaré inequality**: for any `[NeZero N]` and zero-sum vector
`y : Fin N → ℝ` (`∑ i, y i = 0`),
`∑ i : Fin N, y i ^ 2 ≤ ((N : ℝ) ^ 2 / 2) * ∑ i : Fin N, (y i - y (cyclicPrev i)) ^ 2`. -/
theorem sum_sq_le_cycle_diff_sq {N : ℕ} [NeZero N] {y : Fin N → ℝ}
    (hy : ∑ i : Fin N, y i = 0) :
    ∑ i : Fin N, y i ^ 2 ≤ ((N : ℝ) ^ 2 / 2) * ∑ i : Fin N, (y i - y (cyclicPrev i)) ^ 2 := by
  let S : ℝ := ∑ k : Fin N, (y k - y (cyclicPrev k)) ^ 2
  have hpair : ∀ i j : Fin N, (y i - y j) ^ 2 ≤ (N : ℝ) * S := fun i j ↦ by
    have h1 := abs_sub_le_sum_abs_cycle_diff y i j
    have h2 : (y i - y j) ^ 2 ≤ (∑ k : Fin N, |y k - y (cyclicPrev k)|) ^ 2 := by
      rw [← sq_abs (y i - y j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (∑ k ∈ Finset.univ, |y k - y (cyclicPrev k)|) ^ 2 ≤
        ((Finset.univ : Finset (Fin N)).card : ℝ) *
          ∑ k ∈ Finset.univ, |y k - y (cyclicPrev k)| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h3
    exact h2.trans h3
  have hsum_pair : ∑ i : Fin N, ∑ j : Fin N, (y i - y j) ^ 2 ≤ (N : ℝ) ^ 3 * S := by
    calc
      ∑ i : Fin N, ∑ j : Fin N, (y i - y j) ^ 2
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, (N : ℝ) * S := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ = (N : ℝ) ^ 3 * S := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsum_expand : ∑ i : Fin N, ∑ j : Fin N, (y i - y j) ^ 2 =
      2 * (N : ℝ) * ∑ i : Fin N, y i ^ 2 := by
    have hinner : ∀ i : Fin N,
        ∑ j : Fin N, (y i - y j) ^ 2 = (N : ℝ) * y i ^ 2 + ∑ j : Fin N, y j ^ 2 := fun i ↦ by
      have hterm : ∀ j : Fin N, (y i - y j) ^ 2 = y i ^ 2 - 2 * y i * y j + y j ^ 2 :=
        fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hy, mul_zero, sub_zero]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    ring
  have hle : 2 * (N : ℝ) * ∑ i : Fin N, y i ^ 2 ≤ (N : ℝ) ^ 3 * S := by
    simpa [hsum_expand] using hsum_pair
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  nlinarith

end ConservationAndPoincare

/-! ## Derivatives, Equilibria, and Exponential Decay -/

section Dynamics

private lemma hasDerivAt_liftedUpper {N : ℕ} [NeZero N] {L : ℝ} {s : ℝ → Fin N → ℝ}
    {ds : Fin N → ℝ} {t : ℝ} (hs : ∀ j : Fin N, HasDerivAt (fun τ ↦ s τ j) (ds j) t)
    (i : Fin N) :
    HasDerivAt (fun τ ↦ liftedUpper L (s τ) i) (ds (cyclicNext i)) t := by
  by_cases h : i.val + 1 < N
  · have hfn : (fun τ ↦ liftedUpper L (s τ) i) = fun τ ↦ s τ (cyclicNext i) := by
      funext τ
      rw [liftedUpper_of_lt _ _ h, cyclicNext_of_lt h]
    rw [hfn]
    exact hs (cyclicNext i)
  · have heq : i.val + 1 = N := by omega
    have hfn : (fun τ ↦ liftedUpper L (s τ) i) = fun τ ↦ s τ (cyclicNext i) + L := by
      funext τ
      rw [liftedUpper_of_not_lt _ _ h, cyclicNext_of_eq heq]
    rw [hfn]
    exact (hs (cyclicNext i)).add_const L

private lemma rho_liftedUpper_eq {N : ℕ} [NeZero N] {L : ℝ} {ρ : ℝ → ℝ}
    (hρ_per : Function.Periodic ρ L) (s : Fin N → ℝ) (i : Fin N) :
    ρ (liftedUpper L s i) = ρ (s (cyclicNext i)) := by
  by_cases h : i.val + 1 < N
  · rw [liftedUpper_of_lt _ _ h, cyclicNext_of_lt h]
  · have heq : i.val + 1 = N := by omega
    rw [liftedUpper_of_not_lt _ _ h, cyclicNext_of_eq heq, hρ_per]

/-- Derivative of the `i`-th cyclic workload along differentiable trajectories `s τ`. -/
theorem hasDerivAt_cyclicWorkload {N : ℕ} [NeZero N] {L : ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L)
    {s : ℝ → Fin N → ℝ} {ds : Fin N → ℝ} {t : ℝ}
    (hs : ∀ j : Fin N, HasDerivAt (fun τ ↦ s τ j) (ds j) t) (i : Fin N) :
    HasDerivAt (fun τ ↦ cyclicWorkload L ρ (s τ) i)
      (ρ (s t (cyclicNext i)) * ds (cyclicNext i) - ρ (s t i) * ds i) t := by
  let F : ℝ → ℝ := fun u ↦ ∫ θ in (0 : ℝ)..u, ρ θ
  have hF : ∀ u : ℝ, HasDerivAt F (ρ u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable 0 u)
      hρ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hρ_cont.continuousAt
  have hcomp_eq : (fun τ ↦ cyclicWorkload L ρ (s τ) i) =
      fun τ ↦ F (liftedUpper L (s τ) i) - F (s τ i) := by
    funext τ
    rw [cyclicWorkload_def]
    have hsplit : (∫ θ in (0 : ℝ)..s τ i, ρ θ) +
        (∫ θ in s τ i..liftedUpper L (s τ) i, ρ θ) =
        ∫ θ in (0 : ℝ)..liftedUpper L (s τ) i, ρ θ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hρ_cont.intervalIntegrable 0 (s τ i))
        (hρ_cont.intervalIntegrable (s τ i) (liftedUpper L (s τ) i))
    dsimp only [F]
    linarith [hsplit]
  rw [hcomp_eq]
  have hu : HasDerivAt (fun τ ↦ F (liftedUpper L (s τ) i))
      (ρ (s t (cyclicNext i)) * ds (cyclicNext i)) t := by
    have h1 := HasDerivAt.comp (h₂ := F) t (hF (liftedUpper L (s t) i))
      (hasDerivAt_liftedUpper hs i)
    rwa [rho_liftedUpper_eq hρ_per (s t) i] at h1
  have hl : HasDerivAt (fun τ ↦ F (s τ i)) (ρ (s t i) * ds i) t :=
    HasDerivAt.comp (h₂ := F) t (hF (s t i)) (hs i)
  exact hu.sub hl

/-- Exact Lyapunov dissipation identity along any solution of `ODE.IsCyclicPartitionSol`. -/
theorem hasDerivAt_cyclicPartitionLyapunov {N : ℕ} [NeZero N] {L κ : ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L)
    {s : ℝ → Fin N → ℝ} (hs : IsCyclicPartitionSol L κ ρ s) {t : ℝ} (ht : t ≥ 0) :
    HasDerivAt (fun τ ↦ cyclicPartitionLyapunov L ρ (s τ))
      (-κ * ∑ i : Fin N, ρ (s t i) *
        (cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i)) ^ 2) t := by
  let ds : Fin N → ℝ := fun i ↦
    κ * (cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i))
  have hs_t : ∀ j : Fin N, HasDerivAt (fun τ ↦ s τ j) (ds j) t := fun j ↦ hs t ht j
  have hw_deriv : ∀ i : Fin N,
      HasDerivAt (fun τ ↦ (cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N) ^ 2)
        (2 * (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
          (ρ (s t (cyclicNext i)) * ds (cyclicNext i) - ρ (s t i) * ds i)) t := fun i ↦ by
    have hsub : HasDerivAt (fun τ ↦ cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N)
        (ρ (s t (cyclicNext i)) * ds (cyclicNext i) - ρ (s t i) * ds i) t :=
      (hasDerivAt_cyclicWorkload hρ_cont hρ_per hs_t i).sub_const _
    have hsq : (fun τ ↦ (cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N) ^ 2) =
        fun τ ↦ (cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N) *
          (cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N) := by
      funext τ; rw [pow_two]
    rw [hsq]
    exact (hsub.mul hsub).congr_deriv (by ring)
  have hsum_deriv : HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) *
        ∑ i : Fin N, (cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N) ^ 2)
      ((1 / 2 : ℝ) * ∑ i : Fin N,
        2 * (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
          (ρ (s t (cyclicNext i)) * ds (cyclicNext i) - ρ (s t i) * ds i)) t :=
    (HasDerivAt.fun_sum fun i _ ↦ hw_deriv i).const_mul (1 / 2 : ℝ)
  have hV_eq : (fun τ ↦ cyclicPartitionLyapunov L ρ (s τ)) = fun τ ↦
      (1 / 2 : ℝ) * ∑ i : Fin N, (cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N) ^ 2 :=
    rfl
  rw [hV_eq]
  refine hsum_deriv.congr_deriv ?_
  have hhalf : (1 / 2 : ℝ) * ∑ i : Fin N,
      2 * (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
        (ρ (s t (cyclicNext i)) * ds (cyclicNext i) - ρ (s t i) * ds i) =
      ∑ i : Fin N, (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
        (ρ (s t (cyclicNext i)) * ds (cyclicNext i)) -
      ∑ i : Fin N, (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
        (ρ (s t i) * ds i) := by
    have h2 : ∀ i : Fin N,
        2 * (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
          (ρ (s t (cyclicNext i)) * ds (cyclicNext i) - ρ (s t i) * ds i) =
        2 * ((cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
          (ρ (s t (cyclicNext i)) * ds (cyclicNext i)) -
          (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
            (ρ (s t i) * ds i)) := fun i ↦ by ring
    simp_rw [h2, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hhalf]
  have hshift :
      ∑ i : Fin N, (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
        (ρ (s t (cyclicNext i)) * ds (cyclicNext i)) =
      ∑ i : Fin N, (cyclicWorkload L ρ (s t) (cyclicPrev i) - meanCyclicWorkload L ρ N) *
        (ρ (s t i) * ds i) := by
    rw [← sum_cyclicPrev (fun i ↦
      (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) *
        (ρ (s t (cyclicNext i)) * ds (cyclicNext i)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cyclicNext_cyclicPrev]
  rw [hshift, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [ds]
  ring

/-- Characterization of equilibria of the cyclic workload-balancing ODE: when `κ ≠ 0` and `ρ` is
continuous and `L`-periodic, vanishing of the right-hand side is equivalent to every cyclic arc
having workload equal to `ODE.meanCyclicWorkload L ρ N`. -/
theorem cyclicPartition_equilibrium_iff {N : ℕ} [NeZero N] {L κ : ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L) (hκ : κ ≠ 0) (s : Fin N → ℝ) :
    (∀ i : Fin N, κ * (cyclicWorkload L ρ s i - cyclicWorkload L ρ s (cyclicPrev i)) = 0) ↔
      ∀ i : Fin N, cyclicWorkload L ρ s i = meanCyclicWorkload L ρ N := by
  constructor
  · intro h i
    let y : Fin N → ℝ := fun j ↦ cyclicWorkload L ρ s j - meanCyclicWorkload L ρ N
    have hy_sum : ∑ j : Fin N, y j = 0 := sum_cyclicWorkload_sub_mean hρ_cont hρ_per s
    have hdiff0 : ∀ j : Fin N, y j - y (cyclicPrev j) = 0 := fun j ↦ by
      have hj := mul_eq_zero.mp (h j)
      rcases hj with rfl | hsub
      · exact absurd rfl hκ
      · simpa [y] using hsub
    have hpoinc := sum_sq_le_cycle_diff_sq hy_sum
    have hrhs0 : ((N : ℝ) ^ 2 / 2) * ∑ j : Fin N, (y j - y (cyclicPrev j)) ^ 2 = 0 := by
      simp [hdiff0]
    rw [hrhs0] at hpoinc
    have hsum0 : ∑ j : Fin N, y j ^ 2 = 0 :=
      le_antisymm hpoinc (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    have hyi0 : y i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hyi0)
  · intro h i
    rw [h i, h (cyclicPrev i), sub_self, mul_zero]

/-- **Global exponential Lyapunov decay**: for `0 < κ`, continuous `L`-periodic `ρ` bounded below
by `0 < ρ_min`, and any `ODE.IsCyclicPartitionSol L κ ρ s`, the Lyapunov functional satisfies
`V(s(t)) ≤ V(s(0)) * exp(-(4 * κ * ρ_min / N^2) * t)` for all `t ≥ 0`. -/
theorem cyclicPartitionLyapunov_le_exp {N : ℕ} [NeZero N] {L κ ρ_min : ℝ} {ρ : ℝ → ℝ}
    (hκ : 0 < κ) (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L)
    (hρ_min : 0 < ρ_min) (hρ_lb : ∀ θ : ℝ, ρ_min ≤ ρ θ)
    {s : ℝ → Fin N → ℝ} (hs : IsCyclicPartitionSol L κ ρ s) {t : ℝ} (ht : 0 ≤ t) :
    cyclicPartitionLyapunov L ρ (s t) ≤
      cyclicPartitionLyapunov L ρ (s 0) *
        Real.exp (-(4 * κ * ρ_min / (N : ℝ) ^ 2) * t) := by
  let lam : ℝ := 4 * κ * ρ_min / (N : ℝ) ^ 2
  let g : ℝ → ℝ := fun τ ↦ Real.exp (lam * τ) * cyclicPartitionLyapunov L ρ (s τ)
  let V' : ℝ → ℝ := fun τ ↦ -κ * ∑ i : Fin N, ρ (s τ i) *
    (cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i)) ^ 2
  let g' : ℝ → ℝ := fun τ ↦
    Real.exp (lam * τ) * (lam * cyclicPartitionLyapunov L ρ (s τ) + V' τ)
  have hg_deriv : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (lam * Real.exp (lam * τ)) τ :=
      ((Real.hasDerivAt_exp (lam * τ)).comp τ ((hasDerivAt_id' τ).const_mul lam)).congr_deriv
        (by ring)
    have hV : HasDerivAt (fun u ↦ cyclicPartitionLyapunov L ρ (s u)) (V' τ) τ :=
      hasDerivAt_cyclicPartitionLyapunov hρ_cont hρ_per hs hτ
    exact (hexp.mul hV).congr_deriv (by dsimp only [g']; ring)
  have hg'_nonpos : ∀ τ ∈ Set.Ici (0 : ℝ), g' τ ≤ 0 := fun τ _ ↦ by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    let y : Fin N → ℝ := fun i ↦ cyclicWorkload L ρ (s τ) i - meanCyclicWorkload L ρ N
    have hy_sum : ∑ i : Fin N, y i = 0 := sum_cyclicWorkload_sub_mean hρ_cont hρ_per (s τ)
    have hpoinc := sum_sq_le_cycle_diff_sq hy_sum
    have hdiff : ∀ i : Fin N, y i - y (cyclicPrev i) =
        cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i) := fun i ↦ by
      dsimp only [y]; ring
    simp_rw [hdiff] at hpoinc
    have hV_le : cyclicPartitionLyapunov L ρ (s τ) ≤
        ((N : ℝ) ^ 2 / 4) *
          ∑ i : Fin N,
            (cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i)) ^ 2 := by
      rw [cyclicPartitionLyapunov_def]
      linarith
    have hlam_nonneg : 0 ≤ lam := by
      dsimp only [lam]
      positivity
    have hlamV_le : lam * cyclicPartitionLyapunov L ρ (s τ) ≤
        κ * ρ_min * ∑ i : Fin N,
          (cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i)) ^ 2 := by
      calc
        lam * cyclicPartitionLyapunov L ρ (s τ)
            ≤ lam * (((N : ℝ) ^ 2 / 4) *
              ∑ i : Fin N,
                (cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hV_le hlam_nonneg
        _ = κ * ρ_min * ∑ i : Fin N,
              (cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i)) ^ 2 := by
          dsimp only [lam]
          field_simp [hN.ne']
    have hlb_sum :
        κ * ρ_min * ∑ i : Fin N,
          (cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i)) ^ 2 ≤
        κ * ∑ i : Fin N, ρ (s τ i) *
          (cyclicWorkload L ρ (s τ) i - cyclicWorkload L ρ (s τ) (cyclicPrev i)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hρ_lb (s τ i)) hκ.le) (sq_nonneg _)
    have hbracket : lam * cyclicPartitionLyapunov L ρ (s τ) + V' τ ≤ 0 := by
      dsimp only [V']
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbracket
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun τ hτ ↦ (hg_deriv τ hτ).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
      (fun τ hτ ↦ (hg_deriv τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hg'_nonpos τ (interior_subset hτ))
  have hgt_le : g t ≤ g 0 := hg_anti Set.self_mem_Ici ht ht
  have h0 : g 0 = cyclicPartitionLyapunov L ρ (s 0) := by simp [g]
  rw [h0] at hgt_le
  have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
  calc
    cyclicPartitionLyapunov L ρ (s t)
        = (Real.exp (lam * t))⁻¹ * g t := by
      dsimp only [g]
      rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
    _ ≤ (Real.exp (lam * t))⁻¹ * cyclicPartitionLyapunov L ρ (s 0) :=
      mul_le_mul_of_nonneg_left hgt_le (inv_nonneg.mpr hexp_pos.le)
    _ = cyclicPartitionLyapunov L ρ (s 0) * Real.exp (-(4 * κ * ρ_min / (N : ℝ) ^ 2) * t) := by
      rw [← Real.exp_neg, neg_mul, mul_comm]

/-- Under `0 < κ` and a uniform positive density lower bound `0 < ρ_min ≤ ρ θ`, every arc
workload `ODE.cyclicWorkload L ρ (s t) i` converges to `ODE.meanCyclicWorkload L ρ N` as
`t → +∞`. -/
theorem tendsto_cyclicWorkload_mean {N : ℕ} [NeZero N] {L κ ρ_min : ℝ} {ρ : ℝ → ℝ}
    (hκ : 0 < κ) (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L)
    (hρ_min : 0 < ρ_min) (hρ_lb : ∀ θ : ℝ, ρ_min ≤ ρ θ)
    {s : ℝ → Fin N → ℝ} (hs : IsCyclicPartitionSol L κ ρ s) (i : Fin N) :
    Tendsto (fun t ↦ cyclicWorkload L ρ (s t) i) atTop (nhds (meanCyclicWorkload L ρ N)) := by
  let lam : ℝ := 4 * κ * ρ_min / (N : ℝ) ^ 2
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hexp_tendsto : Tendsto (fun t ↦ 2 * cyclicPartitionLyapunov L ρ (s 0) *
      Real.exp (-lam * t)) atTop (nhds 0) := by
    have ht : Tendsto (fun t ↦ Real.exp (-lam * t)) atTop (nhds 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
      simpa [Function.comp_def, neg_mul] using hcomp
    simpa using ht.const_mul (2 * cyclicPartitionLyapunov L ρ (s 0))
  have hsq_le : ∀ᶠ t in atTop,
      (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) ^ 2 ≤
        2 * cyclicPartitionLyapunov L ρ (s 0) * Real.exp (-lam * t) := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    have hsingle : (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) ^ 2 ≤
        ∑ j : Fin N, (cyclicWorkload L ρ (s t) j - meanCyclicWorkload L ρ N) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (cyclicWorkload L ρ (s t) j -
        meanCyclicWorkload L ρ N) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hV : ∑ j : Fin N, (cyclicWorkload L ρ (s t) j - meanCyclicWorkload L ρ N) ^ 2 =
        2 * cyclicPartitionLyapunov L ρ (s t) := by
      rw [cyclicPartitionLyapunov_def]
      ring
    have hdecay := cyclicPartitionLyapunov_le_exp hκ hρ_cont hρ_per hρ_min hρ_lb hs ht
    calc
      (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) ^ 2
          ≤ 2 * cyclicPartitionLyapunov L ρ (s t) := hV ▸ hsingle
      _ ≤ 2 * (cyclicPartitionLyapunov L ρ (s 0) * Real.exp (-lam * t)) := by
          gcongr
      _ = 2 * cyclicPartitionLyapunov L ρ (s 0) * Real.exp (-lam * t) := by ring
  have hsq_tendsto :
      Tendsto (fun t ↦ (cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N) ^ 2)
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le
  have habs_tendsto :
      Tendsto (fun t ↦ |cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N|)
        atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  have hsub_tendsto :
      Tendsto (fun t ↦ cyclicWorkload L ρ (s t) i - meanCyclicWorkload L ρ N)
        atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tendsto)
  simpa using hsub_tendsto.add_const (meanCyclicWorkload L ρ N)

/-- Explicit exponential decay bound on adjacent cyclic workload differences along any solution
of `ODE.IsCyclicPartitionSol` when `0 < κ` and `0 < ρ_min ≤ ρ θ`. -/
theorem abs_cyclicWorkload_sub_prev_le_exp {N : ℕ} [NeZero N] {L κ ρ_min : ℝ} {ρ : ℝ → ℝ}
    (hκ : 0 < κ) (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L)
    (hρ_min : 0 < ρ_min) (hρ_lb : ∀ θ : ℝ, ρ_min ≤ ρ θ)
    {s : ℝ → Fin N → ℝ} (hs : IsCyclicPartitionSol L κ ρ s)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i)| ≤
      2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0)) *
        Real.exp (-(2 * κ * ρ_min / (N : ℝ) ^ 2) * t) := by
  by_cases hi : i = cyclicPrev i
  · rw [← hi, sub_self, abs_zero]
    positivity
  · let y : Fin N → ℝ := fun j ↦ cyclicWorkload L ρ (s t) j - meanCyclicWorkload L ρ N
    have hdiff_eq : cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i) =
        y i - y (cyclicPrev i) := by
      dsimp only [y]; ring
    have hpair_sum : y i ^ 2 + y (cyclicPrev i) ^ 2 ≤ ∑ j : Fin N, y j ^ 2 := by
      have hsub : ({i, cyclicPrev i} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ sq_nonneg (y j)
      rwa [Finset.sum_pair hi] at hle
    have hsq_bound :
        |cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i)| ^ 2 ≤
          (2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0)) *
            Real.exp (-(2 * κ * ρ_min / (N : ℝ) ^ 2) * t)) ^ 2 := by
      have hsum_V : ∑ j : Fin N, y j ^ 2 = 2 * cyclicPartitionLyapunov L ρ (s t) := by
        rw [cyclicPartitionLyapunov_def]
        ring
      have h2ab : (y i - y (cyclicPrev i)) ^ 2 ≤ 2 * (y i ^ 2 + y (cyclicPrev i) ^ 2) := by
        nlinarith [sq_nonneg (y i + y (cyclicPrev i))]
      have hV0_nonneg : 0 ≤ cyclicPartitionLyapunov L ρ (s 0) :=
        cyclicPartitionLyapunov_nonneg L ρ (s 0)
      have hdecay := cyclicPartitionLyapunov_le_exp hκ hρ_cont hρ_per hρ_min hρ_lb hs ht
      have hexp_sq : (Real.exp (-(2 * κ * ρ_min / (N : ℝ) ^ 2) * t)) ^ 2 =
          Real.exp (-(4 * κ * ρ_min / (N : ℝ) ^ 2) * t) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      calc
        |cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i)| ^ 2
            = (y i - y (cyclicPrev i)) ^ 2 := by rw [hdiff_eq, sq_abs]
        _ ≤ 2 * (y i ^ 2 + y (cyclicPrev i) ^ 2) := h2ab
        _ ≤ 2 * (2 * cyclicPartitionLyapunov L ρ (s t)) := by
            gcongr
            exact hpair_sum.trans_eq hsum_V
        _ ≤ 4 * (cyclicPartitionLyapunov L ρ (s 0) *
              Real.exp (-(4 * κ * ρ_min / (N : ℝ) ^ 2) * t)) := by
            linarith
        _ = (2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0)) *
              Real.exp (-(2 * κ * ρ_min / (N : ℝ) ^ 2) * t)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hV0_nonneg, hexp_sq]
            ring
    exact (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2

/-- Existential exponential decay of adjacent cyclic workload differences with strictly positive
constants `c₁ > 0` and `c₂ > 0`. -/
theorem exists_exp_decay_cyclicWorkload_diff {N : ℕ} [NeZero N] {L κ ρ_min : ℝ} {ρ : ℝ → ℝ}
    (hκ : 0 < κ) (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ L)
    (hρ_min : 0 < ρ_min) (hρ_lb : ∀ θ : ℝ, ρ_min ≤ ρ θ)
    {s : ℝ → Fin N → ℝ} (hs : IsCyclicPartitionSol L κ ρ s) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ≥ 0, ∀ i : Fin N,
      |cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i)| ≤
        c₁ * Real.exp (-c₂ * t) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨max (2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0))) 1, by positivity,
    2 * κ * ρ_min / (N : ℝ) ^ 2, by positivity, fun t ht i ↦ ?_⟩
  have hbd := abs_cyclicWorkload_sub_prev_le_exp hκ hρ_cont hρ_per hρ_min hρ_lb hs ht i
  have hmax : 2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0)) ≤
      max (2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0))) 1 := le_max_left _ _
  calc
    |cyclicWorkload L ρ (s t) i - cyclicWorkload L ρ (s t) (cyclicPrev i)|
        ≤ 2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0)) *
            Real.exp (-(2 * κ * ρ_min / (N : ℝ) ^ 2) * t) := hbd
    _ ≤ max (2 * Real.sqrt (cyclicPartitionLyapunov L ρ (s 0))) 1 *
          Real.exp (-(2 * κ * ρ_min / (N : ℝ) ^ 2) * t) := by
      gcongr

end Dynamics

/-! ## Nontrivial Positive and Negative Witnesses on `Fin 2` -/

section Witnesses

/-- Positive equitable-equilibrium witness on the nontrivial index space `Fin 2`: with
`L = 2 * Real.pi`, `ρ = fun _ ↦ 1`, and `κ = 1`, the constant equitable partition
`s(t) = ![0, Real.pi]` solves `ODE.IsCyclicPartitionSol`. -/
theorem isCyclicPartitionSol_equitable_witness :
    IsCyclicPartitionSol (2 * Real.pi) 1 (fun _ ↦ 1) (fun _ ↦ ![0, Real.pi]) := by
  intro t _ i
  have hrhs : 1 * (cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, Real.pi] i -
      cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, Real.pi] (cyclicPrev i)) = 0 := by
    fin_cases i <;> dsimp
    · change 1 * (cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, Real.pi] 0 -
        cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, Real.pi] 1) = 0
      simp; ring
    · change 1 * (cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, Real.pi] 1 -
        cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, Real.pi] 0) = 0
      simp; ring
  rw [hrhs]
  exact hasDerivAt_const t _

/-- Active non-equilibrium exponential-decay witness on `Fin 2`: with `L = 2 * Real.pi`,
`ρ = fun _ ↦ 1`, and `κ = 1`,
`s(t) = ![(Real.pi / 4) * Real.exp (-4 * t), Real.pi - (Real.pi / 4) * Real.exp (-4 * t)]`
is a non-equilibrium solution of `ODE.IsCyclicPartitionSol` with strictly positive initial
Lyapunov energy. -/
theorem isCyclicPartitionSol_decay_witness :
    let s : ℝ → Fin 2 → ℝ := fun t ↦
      ![(Real.pi / 4) * Real.exp (-4 * t), Real.pi - (Real.pi / 4) * Real.exp (-4 * t)]
    IsCyclicPartitionSol (2 * Real.pi) 1 (fun _ ↦ 1) s ∧
      0 < cyclicPartitionLyapunov (2 * Real.pi) (fun _ ↦ 1) (s 0) := by
  intro s
  refine ⟨fun t _ i ↦ ?_, ?_⟩
  · have hexp : HasDerivAt (fun τ ↦ (Real.pi / 4) * Real.exp (-4 * τ))
        (-4 * ((Real.pi / 4) * Real.exp (-4 * t))) t :=
      (((Real.hasDerivAt_exp (-4 * t)).comp t
        ((hasDerivAt_id' t).const_mul (-4))).const_mul (Real.pi / 4)).congr_deriv (by ring)
    fin_cases i <;> dsimp
    · refine hexp.congr_deriv ?_
      change -4 * ((Real.pi / 4) * Real.exp (-4 * t)) =
        1 * (cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) (s t) 0 -
          cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) (s t) 1)
      simp [s]; ring
    · refine (hexp.const_sub Real.pi).congr_deriv ?_
      change -(-4 * ((Real.pi / 4) * Real.exp (-4 * t))) =
        1 * (cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) (s t) 1 -
          cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) (s t) 0)
      simp [s]; ring
  · have hw0 : cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) (s 0) 0 = Real.pi / 2 := by
      simp [s]; ring
    have hw1 : cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) (s 0) 1 = 3 * Real.pi / 2 := by
      simp [s]; ring
    rw [cyclicPartitionLyapunov_def, Fin.sum_univ_two, hw0, hw1, meanCyclicWorkload_const]
    have hval : (1 / 2 : ℝ) *
        ((Real.pi / 2 - 2 * Real.pi * 1 / (2 : ℕ)) ^ 2 +
          (3 * Real.pi / 2 - 2 * Real.pi * 1 / (2 : ℕ)) ^ 2) = Real.pi ^ 2 / 4 := by
      norm_num; ring
    rw [hval]
    positivity [Real.pi_pos]

/-- Negative witness on `Fin 2`: with `L = 2 * Real.pi`, `ρ = fun _ ↦ 1`, and `κ = 1`, the
uniformly drifting partition `s(t) = ![t, t + Real.pi]` does not satisfy
`ODE.IsCyclicPartitionSol`, since its workloads are balanced (`s₀' = 0` is required) whereas its
coordinates move at speed `1`. -/
theorem not_isCyclicPartitionSol_drift_witness :
    ¬ IsCyclicPartitionSol (2 * Real.pi) 1 (fun _ ↦ 1) (fun t ↦ ![t, t + Real.pi]) := by
  intro h
  have hd := h 0 le_rfl 0
  have hid : HasDerivAt (fun τ : ℝ ↦ (![τ, τ + Real.pi] : Fin 2 → ℝ) 0) 1 0 := by
    simpa using hasDerivAt_id' (0 : ℝ)
  have heq := hid.unique hd
  have hzero : 1 * (cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, 0 + Real.pi] 0 -
      cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, 0 + Real.pi] (cyclicPrev 0)) = 0 := by
    change 1 * (cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, 0 + Real.pi] 0 -
      cyclicWorkload (2 * Real.pi) (fun _ ↦ 1) ![0, 0 + Real.pi] 1) = 0
    simp; ring
  rw [hzero] at heq
  exact one_ne_zero heq

end Witnesses

end ODE
