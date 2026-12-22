/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import PaperLib.Optimization.QuasiFejer.QuasiFejer
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Boyle–Dykstra Alternating Projection Theorem

This module formalizes the Boyle–Dykstra alternating projection algorithm for computing the
nearest-point metric projection onto the intersection `A ∩ B` of two closed convex sets in an
arbitrary real Hilbert space `H` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Optimization.dykstraX`, `Optimization.dykstraP`, `Optimization.dykstraQ`: primary iterate `x_k`
  and dual normal-cone increments `p_k`, `q_k`.
- `Optimization.dykstraA`, `Optimization.dykstraAPrev`: intermediate `A`-step iterate
  `a_k = metricProj A (x_k + p_k)` and shifted sequence `a'_k`.
- `Optimization.dykstraLyapunov`: primal–dual Lyapunov energy
  `(1 / 2) * ‖x_k‖ ^ 2 + ⟪p_k, a'_k⟫_ℝ + ⟪q_k, x_k⟫_ℝ`.

## Main results

- **Recurrence & conservation laws**: `@[simp, grind =]` recurrence identities, additive
  conservation `x_k + p_k + q_k = x₀` (`Optimization.dykstra_add_conservation`) and
  `a_k + p_{k+1} + q_k = x₀` (`Optimization.dykstraA_add_conservation`), telescoping
  representations, feasibility in `A` and `B`, fixed-point invariance on `A ∩ B`, and
  normal-cone inclusions `Optimization.dykstraP_succ_mem_normalCone` and
  `Optimization.dykstraQ_succ_mem_normalCone`.
- **Lyapunov descent & residual summability**: exact step difference
  `Optimization.dykstraLyapunov_sub_succ_eq`, monotonicity
  `Optimization.dykstraLyapunov_antitone`, anchor lower bound
  `Optimization.dykstraLyapunov_ge_of_mem`, boundedness
  `Optimization.isBounded_range_dykstraX`, square-summability of step residuals, and vanishing
  residuals `Optimization.tendsto_dykstraX_sub_dykstraA` and
  `Optimization.tendsto_dykstraA_sub_dykstraX_succ`.
- **Strong convergence**: Cauchy–Schwarz dual bound `Optimization.norm_dykstraP_sq_le`,
  harmonic-series subsequence extraction
  `Optimization.exists_strictMono_dykstra_subseq_tendsto_zero`, and strong convergence
  `Optimization.tendsto_dykstraX`, `Optimization.tendsto_dykstraA`, and
  `Optimization.tendsto_dykstraLyapunov` to `metricProj (A ∩ B) x₀`.

## References

- J. P. Boyle and R. L. Dykstra, "A method for finding projections onto the intersection of
  convex sets in Hilbert spaces", in *Advances in Order Restricted Statistical Inference*,
  Lecture Notes in Statistics, Vol. 37, Springer, 1986, pp. 28–47.
-/

open Filter Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Boyle–Dykstra Iterates and Recurrence API -/

section DykstraDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def dykstraTriple (A B : Set H) (x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, 0, 0)
  | k + 1 =>
    let (x, p, q) := dykstraTriple A B x₀ k
    let a := metricProj A (x + p)
    let x' := metricProj B (a + q)
    (x', x + p - a, a + q - x')

private lemma dykstraTriple_eq_natRec (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraTriple A B x₀ k =
      Nat.rec (motive := fun _ ↦ H × H × H) (x₀, (0 : H), (0 : H))
        (fun _ s ↦
          let a := metricProj A (s.1 + s.2.1)
          let x' := metricProj B (a + s.2.2)
          (x', s.1 + s.2.1 - a, a + s.2.2 - x')) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let (x, p, q) := dykstraTriple A B x₀ k
      let a := metricProj A (x + p)
      let x' := metricProj B (a + q)
      (x', x + p - a, a + q - x')) = _
    rw [ih]

public section

/-- Primary Boyle–Dykstra iterate `x_k` projecting back onto `B` at each cycle, starting from
`x₀`. -/
noncomputable def dykstraX (A B : Set H) (x₀ : H) (k : ℕ) : H :=
  (dykstraTriple A B x₀ k).1

/-- Dual normal-cone increment `p_k` accumulated from projections onto `A` in the Boyle–Dykstra
algorithm. -/
noncomputable def dykstraP (A B : Set H) (x₀ : H) (k : ℕ) : H :=
  (dykstraTriple A B x₀ k).2.1

/-- Dual normal-cone increment `q_k` accumulated from projections onto `B` in the Boyle–Dykstra
algorithm. -/
noncomputable def dykstraQ (A B : Set H) (x₀ : H) (k : ℕ) : H :=
  (dykstraTriple A B x₀ k).2.2

/-- Definitional unfolding of `Optimization.dykstraX` as the first coordinate of the
Boyle–Dykstra state recursion. -/
theorem dykstraX_def (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraX A B x₀ k =
      (Nat.rec (motive := fun _ ↦ H × H × H) (x₀, (0 : H), (0 : H))
        (fun _ s ↦
          let a := metricProj A (s.1 + s.2.1)
          let x' := metricProj B (a + s.2.2)
          (x', s.1 + s.2.1 - a, a + s.2.2 - x')) k).1 := by
  rw [dykstraX, dykstraTriple_eq_natRec]

/-- Definitional unfolding of `Optimization.dykstraP` as the second coordinate of the
Boyle–Dykstra state recursion. -/
theorem dykstraP_def (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraP A B x₀ k =
      (Nat.rec (motive := fun _ ↦ H × H × H) (x₀, (0 : H), (0 : H))
        (fun _ s ↦
          let a := metricProj A (s.1 + s.2.1)
          let x' := metricProj B (a + s.2.2)
          (x', s.1 + s.2.1 - a, a + s.2.2 - x')) k).2.1 := by
  rw [dykstraP, dykstraTriple_eq_natRec]

/-- Definitional unfolding of `Optimization.dykstraQ` as the third coordinate of the
Boyle–Dykstra state recursion. -/
theorem dykstraQ_def (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraQ A B x₀ k =
      (Nat.rec (motive := fun _ ↦ H × H × H) (x₀, (0 : H), (0 : H))
        (fun _ s ↦
          let a := metricProj A (s.1 + s.2.1)
          let x' := metricProj B (a + s.2.2)
          (x', s.1 + s.2.1 - a, a + s.2.2 - x')) k).2.2 := by
  rw [dykstraQ, dykstraTriple_eq_natRec]

/-- Intermediate Boyle–Dykstra iterate `a_k = metricProj A (x_k + p_k)` projecting onto `A`. -/
@[expose] noncomputable def dykstraA (A B : Set H) (x₀ : H) (k : ℕ) : H :=
  metricProj A (dykstraX A B x₀ k + dykstraP A B x₀ k)

/-- Definitional unfolding of `Optimization.dykstraA`. -/
theorem dykstraA_def (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraA A B x₀ k = metricProj A (dykstraX A B x₀ k + dykstraP A B x₀ k) := rfl

/-- Evaluation equation for `Optimization.dykstraA`. -/
@[simp, grind =]
theorem dykstraA_eq (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraA A B x₀ k = metricProj A (dykstraX A B x₀ k + dykstraP A B x₀ k) := rfl

/-- Initial primary iterate `dykstraX A B x₀ 0 = x₀`. -/
@[simp, grind =]
theorem dykstraX_zero (A B : Set H) (x₀ : H) : dykstraX A B x₀ 0 = x₀ := by
  dsimp [dykstraX, dykstraTriple]

/-- Initial `A`-dual increment `dykstraP A B x₀ 0 = 0`. -/
@[simp, grind =]
theorem dykstraP_zero (A B : Set H) (x₀ : H) : dykstraP A B x₀ 0 = 0 := by
  dsimp [dykstraP, dykstraTriple]

/-- Initial `B`-dual increment `dykstraQ A B x₀ 0 = 0`. -/
@[simp, grind =]
theorem dykstraQ_zero (A B : Set H) (x₀ : H) : dykstraQ A B x₀ 0 = 0 := by
  dsimp [dykstraQ, dykstraTriple]

/-- Successor update for the primary iterate `dykstraX A B x₀ (k + 1)`. -/
@[simp, grind =]
theorem dykstraX_succ (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraX A B x₀ (k + 1) = metricProj B (dykstraA A B x₀ k + dykstraQ A B x₀ k) := by
  dsimp [dykstraX, dykstraA, dykstraP, dykstraQ, dykstraTriple]

/-- Successor update for the `A`-dual increment `dykstraP A B x₀ (k + 1)`. -/
@[simp, grind =]
theorem dykstraP_succ (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraP A B x₀ (k + 1) =
      dykstraX A B x₀ k + dykstraP A B x₀ k - dykstraA A B x₀ k := by
  dsimp [dykstraP, dykstraX, dykstraA, dykstraTriple]

/-- Successor update for the `B`-dual increment `dykstraQ A B x₀ (k + 1)`. -/
@[simp, grind =]
theorem dykstraQ_succ (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraQ A B x₀ (k + 1) =
      dykstraA A B x₀ k + dykstraQ A B x₀ k - dykstraX A B x₀ (k + 1) := by
  dsimp [dykstraQ, dykstraA, dykstraX, dykstraP, dykstraTriple]

/-- Shifted intermediate sequence `a'_k` equal to `x₀` at `0` and `dykstraA A B x₀ k` at `k + 1`,
used in the Boyle–Dykstra Lyapunov energy. -/
@[expose] noncomputable def dykstraAPrev (A B : Set H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => dykstraA A B x₀ k

/-- Definitional unfolding of `Optimization.dykstraAPrev`. -/
theorem dykstraAPrev_def (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraAPrev A B x₀ k = Nat.rec (motive := fun _ ↦ H) x₀ (fun j _ ↦ dykstraA A B x₀ j) k := by
  cases k <;> rfl

/-- Base case `dykstraAPrev A B x₀ 0 = x₀`. -/
@[simp, grind =]
theorem dykstraAPrev_zero (A B : Set H) (x₀ : H) : dykstraAPrev A B x₀ 0 = x₀ := rfl

/-- Successor case `dykstraAPrev A B x₀ (k + 1) = dykstraA A B x₀ k`. -/
@[simp, grind =]
theorem dykstraAPrev_succ (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraAPrev A B x₀ (k + 1) = dykstraA A B x₀ k := rfl

/-- Boyle–Dykstra primal–dual Lyapunov energy
`(1 / 2) * ‖x_k‖ ^ 2 + ⟪p_k, a'_k⟫_ℝ + ⟪q_k, x_k⟫_ℝ`. -/
@[expose] noncomputable def dykstraLyapunov (A B : Set H) (x₀ : H) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖dykstraX A B x₀ k‖ ^ 2 +
    ⟪dykstraP A B x₀ k, dykstraAPrev A B x₀ k⟫_ℝ +
    ⟪dykstraQ A B x₀ k, dykstraX A B x₀ k⟫_ℝ

/-- Definitional unfolding of `Optimization.dykstraLyapunov`. -/
theorem dykstraLyapunov_def (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraLyapunov A B x₀ k =
      (1 / 2 : ℝ) * ‖dykstraX A B x₀ k‖ ^ 2 +
        ⟪dykstraP A B x₀ k, dykstraAPrev A B x₀ k⟫_ℝ +
        ⟪dykstraQ A B x₀ k, dykstraX A B x₀ k⟫_ℝ := rfl

/-- Initial value of the Boyle–Dykstra Lyapunov energy at `k = 0`. -/
@[simp, grind =]
theorem dykstraLyapunov_zero (A B : Set H) (x₀ : H) :
    dykstraLyapunov A B x₀ 0 = (1 / 2 : ℝ) * ‖x₀‖ ^ 2 := by
  simp [dykstraLyapunov_def]

end
end DykstraDefs

/-! ### Conservation Laws, Feasibility, Fixed Points, and Normal-Cone Inequalities -/

public section

section Invariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Additive conservation along the Boyle–Dykstra trajectory: `x_k + p_k + q_k = x₀` for every
`k`. -/
theorem dykstra_add_conservation (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraX A B x₀ k + dykstraP A B x₀ k + dykstraQ A B x₀ k = x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dykstraX_succ, dykstraP_succ, dykstraQ_succ]
    calc
      metricProj B (dykstraA A B x₀ k + dykstraQ A B x₀ k) +
          (dykstraX A B x₀ k + dykstraP A B x₀ k - dykstraA A B x₀ k) +
          (dykstraA A B x₀ k + dykstraQ A B x₀ k -
            metricProj B (dykstraA A B x₀ k + dykstraQ A B x₀ k))
          = dykstraX A B x₀ k + dykstraP A B x₀ k + dykstraQ A B x₀ k := by abel
      _ = x₀ := ih

/-- Mid-step additive conservation along the Boyle–Dykstra trajectory:
`a_k + p_{k+1} + q_k = x₀` for every `k`. -/
theorem dykstraA_add_conservation (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraA A B x₀ k + dykstraP A B x₀ (k + 1) + dykstraQ A B x₀ k = x₀ := by
  rw [dykstraP_succ]
  calc
    dykstraA A B x₀ k + (dykstraX A B x₀ k + dykstraP A B x₀ k - dykstraA A B x₀ k) +
        dykstraQ A B x₀ k
        = dykstraX A B x₀ k + dykstraP A B x₀ k + dykstraQ A B x₀ k := by abel
    _ = x₀ := dykstra_add_conservation A B x₀ k

/-- Telescoping representation of the `A`-dual increment:
`p_k = ∑ j ∈ Finset.range k, (x_j - a_j)`. -/
theorem dykstraP_eq_sum (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraP A B x₀ k = ∑ j ∈ Finset.range k, (dykstraX A B x₀ j - dykstraA A B x₀ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, dykstraP_succ]
    abel

/-- Telescoping representation of the `B`-dual increment:
`q_k = ∑ j ∈ Finset.range k, (a_j - x_{j+1})`. -/
theorem dykstraQ_eq_sum (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraQ A B x₀ k =
      ∑ j ∈ Finset.range k, (dykstraA A B x₀ j - dykstraX A B x₀ (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, dykstraQ_succ]
    abel

/-- Every intermediate Boyle–Dykstra iterate `dykstraA A B x₀ k` lies in `A` when `A` is
nonempty, closed, and convex. -/
theorem dykstraA_mem {A : Set H} (hAne : A.Nonempty) (hAc : IsClosed A) (hAconv : Convex ℝ A)
    (B : Set H) (x₀ : H) (k : ℕ) : dykstraA A B x₀ k ∈ A := by
  rw [dykstraA_def]
  exact metricProj_mem hAne hAc hAconv _

/-- Every successor primary iterate `dykstraX A B x₀ (k + 1)` lies in `B` when `B` is nonempty,
closed, and convex. -/
theorem dykstraX_succ_mem (A : Set H) {B : Set H} (hBne : B.Nonempty) (hBc : IsClosed B)
    (hBconv : Convex ℝ B) (x₀ : H) (k : ℕ) : dykstraX A B x₀ (k + 1) ∈ B := by
  rw [dykstraX_succ]
  exact metricProj_mem hBne hBc hBconv _

private lemma dykstra_const_of_mem {A B : Set H} {x₀ : H} (hx₀ : x₀ ∈ A ∩ B) (k : ℕ) :
    dykstraX A B x₀ k = x₀ ∧ dykstraP A B x₀ k = 0 ∧ dykstraQ A B x₀ k = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hx, hp, hq⟩
    have ha : dykstraA A B x₀ k = x₀ := by
      rw [dykstraA_def, hx, hp, add_zero]
      exact metricProj_eq_self hx₀.1
    have hx' : dykstraX A B x₀ (k + 1) = x₀ := by
      rw [dykstraX_succ, ha, hq, add_zero]
      exact metricProj_eq_self hx₀.2
    refine ⟨hx', ?_, ?_⟩
    · rw [dykstraP_succ, hx, hp, ha]; abel
    · rw [dykstraQ_succ, ha, hq, hx']; abel

/-- Fixed-point invariance of `dykstraX` when `x₀ ∈ A ∩ B`. -/
theorem dykstraX_eq_const_of_mem {A B : Set H} {x₀ : H} (hx₀ : x₀ ∈ A ∩ B) (k : ℕ) :
    dykstraX A B x₀ k = x₀ :=
  (dykstra_const_of_mem hx₀ k).1

/-- Fixed-point invariance of `dykstraP` when `x₀ ∈ A ∩ B`. -/
theorem dykstraP_eq_zero_of_mem {A B : Set H} {x₀ : H} (hx₀ : x₀ ∈ A ∩ B) (k : ℕ) :
    dykstraP A B x₀ k = 0 :=
  (dykstra_const_of_mem hx₀ k).2.1

/-- Fixed-point invariance of `dykstraQ` when `x₀ ∈ A ∩ B`. -/
theorem dykstraQ_eq_zero_of_mem {A B : Set H} {x₀ : H} (hx₀ : x₀ ∈ A ∩ B) (k : ℕ) :
    dykstraQ A B x₀ k = 0 :=
  (dykstra_const_of_mem hx₀ k).2.2

/-- Fixed-point invariance of `dykstraA` when `x₀ ∈ A ∩ B`. -/
theorem dykstraA_eq_const_of_mem {A B : Set H} {x₀ : H} (hx₀ : x₀ ∈ A ∩ B) (k : ℕ) :
    dykstraA A B x₀ k = x₀ := by
  rw [dykstraA_def, dykstraX_eq_const_of_mem hx₀ k, dykstraP_eq_zero_of_mem hx₀ k, add_zero]
  exact metricProj_eq_self hx₀.1

/-- Variational inequality for the `A`-dual increment `dykstraP A B x₀ (k + 1)` at
`dykstraA A B x₀ k`. -/
theorem inner_dykstraP_succ_le_zero {A : Set H} (hAne : A.Nonempty) (hAc : IsClosed A)
    (hAconv : Convex ℝ A) (B : Set H) (x₀ : H) (k : ℕ) {y : H} (hy : y ∈ A) :
    ⟪dykstraP A B x₀ (k + 1), y - dykstraA A B x₀ k⟫_ℝ ≤ 0 := by
  rw [dykstraP_succ, dykstraA_def]
  exact inner_sub_metricProj_le_zero hAne hAc hAconv _ hy

/-- Normal-cone inclusion `dykstraP A B x₀ (k + 1) ∈ normalCone A (dykstraA A B x₀ k)`. -/
theorem dykstraP_succ_mem_normalCone {A : Set H} (hAne : A.Nonempty) (hAc : IsClosed A)
    (hAconv : Convex ℝ A) (B : Set H) (x₀ : H) (k : ℕ) :
    dykstraP A B x₀ (k + 1) ∈ normalCone A (dykstraA A B x₀ k) :=
  ⟨dykstraA_mem hAne hAc hAconv B x₀ k,
    fun _ hy ↦ inner_dykstraP_succ_le_zero hAne hAc hAconv B x₀ k hy⟩

/-- Variational inequality for the `B`-dual increment `dykstraQ A B x₀ (k + 1)` at
`dykstraX A B x₀ (k + 1)`. -/
theorem inner_dykstraQ_succ_le_zero (A : Set H) {B : Set H} (hBne : B.Nonempty)
    (hBc : IsClosed B) (hBconv : Convex ℝ B) (x₀ : H) (k : ℕ) {y : H} (hy : y ∈ B) :
    ⟪dykstraQ A B x₀ (k + 1), y - dykstraX A B x₀ (k + 1)⟫_ℝ ≤ 0 := by
  rw [dykstraQ_succ, dykstraX_succ]
  exact inner_sub_metricProj_le_zero hBne hBc hBconv _ hy

/-- Normal-cone inclusion `dykstraQ A B x₀ (k + 1) ∈ normalCone B (dykstraX A B x₀ (k + 1))`. -/
theorem dykstraQ_succ_mem_normalCone (A : Set H) {B : Set H} (hBne : B.Nonempty)
    (hBc : IsClosed B) (hBconv : Convex ℝ B) (x₀ : H) (k : ℕ) :
    dykstraQ A B x₀ (k + 1) ∈ normalCone B (dykstraX A B x₀ (k + 1)) :=
  ⟨dykstraX_succ_mem A hBne hBc hBconv x₀ k,
    fun _ hy ↦ inner_dykstraQ_succ_le_zero A hBne hBc hBconv x₀ k hy⟩

/-- Unified variational inequality for `dykstraP A B x₀ k` against `y - dykstraAPrev A B x₀ k`
for all `k : ℕ` and `y ∈ A`. -/
theorem inner_dykstraP_sub_dykstraAPrev_le_zero {A : Set H} (hAne : A.Nonempty) (hAc : IsClosed A)
    (hAconv : Convex ℝ A) (B : Set H) (x₀ : H) (k : ℕ) {y : H} (hy : y ∈ A) :
    ⟪dykstraP A B x₀ k, y - dykstraAPrev A B x₀ k⟫_ℝ ≤ 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [dykstraAPrev_succ]
    exact inner_dykstraP_succ_le_zero hAne hAc hAconv B x₀ k hy

/-- Unified variational inequality for `dykstraQ A B x₀ k` against `y - dykstraX A B x₀ k`
for all `k : ℕ` and `y ∈ B`. -/
theorem inner_dykstraQ_sub_dykstraX_le_zero (A : Set H) {B : Set H} (hBne : B.Nonempty)
    (hBc : IsClosed B) (hBconv : Convex ℝ B) (x₀ : H) (k : ℕ) {y : H} (hy : y ∈ B) :
    ⟪dykstraQ A B x₀ k, y - dykstraX A B x₀ k⟫_ℝ ≤ 0 := by
  cases k with
  | zero => simp
  | succ k => exact inner_dykstraQ_succ_le_zero A hBne hBc hBconv x₀ k hy

end Invariants

/-! ### Lyapunov Monotonicity, Anchor Bounds, and Residual Summability -/

section LyapunovAndSummability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact algebraic decomposition of the one-step Lyapunov difference `F_k - F_{k+1}`. -/
theorem dykstraLyapunov_sub_succ_eq (A B : Set H) (x₀ : H) (k : ℕ) :
    dykstraLyapunov A B x₀ k - dykstraLyapunov A B x₀ (k + 1) =
      (1 / 2 : ℝ) * ‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
        (1 / 2 : ℝ) * ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2 -
        ⟪dykstraP A B x₀ k, dykstraA A B x₀ k - dykstraAPrev A B x₀ k⟫_ℝ -
        ⟪dykstraQ A B x₀ k, dykstraX A B x₀ (k + 1) - dykstraX A B x₀ k⟫_ℝ := by
  set x := dykstraX A B x₀ k
  set p := dykstraP A B x₀ k
  set q := dykstraQ A B x₀ k
  set a := dykstraA A B x₀ k
  set a' := dykstraAPrev A B x₀ k
  set x' := dykstraX A B x₀ (k + 1)
  have hL : dykstraLyapunov A B x₀ k =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪p, a'⟫_ℝ + ⟪q, x⟫_ℝ := rfl
  have hR : dykstraLyapunov A B x₀ (k + 1) =
      (1 / 2 : ℝ) * ‖x'‖ ^ 2 + ⟪x + p - a, a⟫_ℝ + ⟪a + q - x', x'⟫_ℝ := by
    simp [dykstraLyapunov_def, x, p, q, a, x']
  rw [hL, hR]
  rw [inner_sub_left (x + p) a a, inner_add_left x p a, real_inner_self_eq_norm_sq]
  rw [inner_sub_left (a + q) x' x', inner_add_left a q x', real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real x a, norm_sub_sq_real a x']
  rw [inner_sub_right p a a', inner_sub_right q x' x]
  linarith

/-- One-step descent inequality for `dykstraLyapunov` when `A` and `B` are nonempty, closed, and
convex. -/
theorem dykstraLyapunov_step_descent {A B : Set H} (hAne : A.Nonempty) (hAc : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) (k : ℕ) :
    (1 / 2 : ℝ) * ‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
        (1 / 2 : ℝ) * ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2 ≤
      dykstraLyapunov A B x₀ k - dykstraLyapunov A B x₀ (k + 1) := by
  have hp : ⟪dykstraP A B x₀ k, dykstraA A B x₀ k - dykstraAPrev A B x₀ k⟫_ℝ ≤ 0 :=
    inner_dykstraP_sub_dykstraAPrev_le_zero hAne hAc hAconv B x₀ k
      (dykstraA_mem hAne hAc hAconv B x₀ k)
  have hq : ⟪dykstraQ A B x₀ k, dykstraX A B x₀ (k + 1) - dykstraX A B x₀ k⟫_ℝ ≤ 0 :=
    inner_dykstraQ_sub_dykstraX_le_zero A hBne hBc hBconv x₀ k
      (dykstraX_succ_mem A hBne hBc hBconv x₀ k)
  rw [dykstraLyapunov_sub_succ_eq]
  linarith

/-- Monotonicity (antitonicity) of `dykstraLyapunov A B x₀` when `A` and `B` are nonempty, closed,
and convex. -/
theorem dykstraLyapunov_antitone {A B : Set H} (hAne : A.Nonempty) (hAc : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) : Antitone (dykstraLyapunov A B x₀) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h := dykstraLyapunov_step_descent hAne hAc hAconv hBne hBc hBconv x₀ k
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
      (1 / 2 : ℝ) * ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2 := by positivity
  linarith

/-- Anchor lower bound on the Lyapunov energy: for every `z ∈ A ∩ B` and `k : ℕ`,
`F_k ≥ (1 / 2) * ‖x₀‖ ^ 2 - (1 / 2) * ‖x₀ - z‖ ^ 2 + (1 / 2) * ‖x_k - z‖ ^ 2`. -/
theorem dykstraLyapunov_ge_of_mem {A B : Set H} (hAc : IsClosed A) (hAconv : Convex ℝ A)
    (hBc : IsClosed B) (hBconv : Convex ℝ B) (x₀ : H) {z : H} (hz : z ∈ A ∩ B) (k : ℕ) :
    (1 / 2 : ℝ) * ‖x₀‖ ^ 2 - (1 / 2 : ℝ) * ‖x₀ - z‖ ^ 2 +
        (1 / 2 : ℝ) * ‖dykstraX A B x₀ k - z‖ ^ 2 ≤
      dykstraLyapunov A B x₀ k := by
  have hp : ⟪dykstraP A B x₀ k, z - dykstraAPrev A B x₀ k⟫_ℝ ≤ 0 :=
    inner_dykstraP_sub_dykstraAPrev_le_zero ⟨z, hz.1⟩ hAc hAconv B x₀ k hz.1
  have hq : ⟪dykstraQ A B x₀ k, z - dykstraX A B x₀ k⟫_ℝ ≤ 0 :=
    inner_dykstraQ_sub_dykstraX_le_zero A ⟨z, hz.2⟩ hBc hBconv x₀ k hz.2
  have hcons : x₀ = dykstraX A B x₀ k + dykstraP A B x₀ k + dykstraQ A B x₀ k :=
    (dykstra_add_conservation A B x₀ k).symm
  have hinner_cons : ⟪x₀, z⟫_ℝ =
      ⟪dykstraX A B x₀ k, z⟫_ℝ + ⟪dykstraP A B x₀ k, z⟫_ℝ + ⟪dykstraQ A B x₀ k, z⟫_ℝ := by
    conv_lhs => rw [hcons, inner_add_left, inner_add_left]
  rw [inner_sub_right] at hp hq
  rw [dykstraLyapunov_def, norm_sub_sq_real x₀ z, norm_sub_sq_real (dykstraX A B x₀ k) z]
  linarith

/-- Every iterate `dykstraX A B x₀ k` stays within distance `‖x₀ - z‖` of every `z ∈ A ∩ B`. -/
theorem norm_dykstraX_sub_le {A B : Set H} (hAc : IsClosed A) (hAconv : Convex ℝ A)
    (hBc : IsClosed B) (hBconv : Convex ℝ B) (x₀ : H) {z : H} (hz : z ∈ A ∩ B) (k : ℕ) :
    ‖dykstraX A B x₀ k - z‖ ≤ ‖x₀ - z‖ := by
  have hanti : dykstraLyapunov A B x₀ k ≤ dykstraLyapunov A B x₀ 0 :=
    dykstraLyapunov_antitone ⟨z, hz.1⟩ hAc hAconv ⟨z, hz.2⟩ hBc hBconv x₀ (Nat.zero_le k)
  rw [dykstraLyapunov_zero] at hanti
  have hlow := dykstraLyapunov_ge_of_mem hAc hAconv hBc hBconv x₀ hz k
  have hsq : ‖dykstraX A B x₀ k - z‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Boundedness of the primary Boyle–Dykstra sequence `dykstraX A B x₀` whenever
`(A ∩ B).Nonempty`. -/
theorem isBounded_range_dykstraX {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) : Bornology.IsBounded (Set.range (dykstraX A B x₀)) := by
  obtain ⟨z, hz⟩ := hAB
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖x₀ - z‖ + ‖z‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  calc
    ‖dykstraX A B x₀ k‖ = ‖(dykstraX A B x₀ k - z) + z‖ := by abel_nf
    _ ≤ ‖dykstraX A B x₀ k - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖x₀ - z‖ + ‖z‖ := add_le_add_left (norm_dykstraX_sub_le hAc hAconv hBc hBconv x₀ hz k) _

private lemma sum_range_dykstra_step_sq_le {A B : Set H} (hAc : IsClosed A)
    (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B) (x₀ : H) {z : H}
    (hz : z ∈ A ∩ B) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        (‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
          ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) ≤
      ‖x₀ - z‖ ^ 2 := by
  have hsum :
      ∑ k ∈ Finset.range N,
          ((1 / 2 : ℝ) * ‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
            (1 / 2 : ℝ) * ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) ≤
        dykstraLyapunov A B x₀ 0 - dykstraLyapunov A B x₀ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep :=
        dykstraLyapunov_step_descent ⟨z, hz.1⟩ hAc hAconv ⟨z, hz.2⟩ hBc hBconv x₀ N
      linarith
  have hlow := dykstraLyapunov_ge_of_mem hAc hAconv hBc hBconv x₀ hz N
  rw [dykstraLyapunov_zero] at hsum
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖dykstraX A B x₀ N - z‖ ^ 2 := by positivity
  have hhalf :
      (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range N,
            (‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
              ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) ≤
        (1 / 2 : ℝ) * ‖x₀ - z‖ ^ 2 := by
    rw [Finset.mul_sum]
    have heq :
        ∑ k ∈ Finset.range N,
            (1 / 2 : ℝ) *
              (‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
                ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) =
          ∑ k ∈ Finset.range N,
            ((1 / 2 : ℝ) * ‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
              (1 / 2 : ℝ) * ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    linarith
  linarith

/-- Square-summability of `‖x_k - a_k‖` when `A ∩ B` is nonempty. -/
theorem summable_norm_dykstraX_sub_dykstraA_sq {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) : Summable (fun k ↦ ‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2) := by
  obtain ⟨z, hz⟩ := hAB
  refine summable_of_sum_range_le (c := ‖x₀ - z‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  calc
    ∑ k ∈ Finset.range N, ‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N,
            (‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
              ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) :=
          Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ ‖x₀ - z‖ ^ 2 := sum_range_dykstra_step_sq_le hAc hAconv hBc hBconv x₀ hz N

/-- Square-summability of `‖a_k - x_{k+1}‖` when `A ∩ B` is nonempty. -/
theorem summable_norm_dykstraA_sub_dykstraX_succ_sq {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) : Summable (fun k ↦ ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) := by
  obtain ⟨z, hz⟩ := hAB
  refine summable_of_sum_range_le (c := ‖x₀ - z‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  calc
    ∑ k ∈ Finset.range N, ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2
        ≤ ∑ k ∈ Finset.range N,
            (‖dykstraX A B x₀ k - dykstraA A B x₀ k‖ ^ 2 +
              ‖dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)‖ ^ 2) :=
          Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ ‖x₀ - z‖ ^ 2 := sum_range_dykstra_step_sq_le hAc hAconv hBc hBconv x₀ hz N

private lemma tendsto_zero_of_tendsto_norm_sq {α : Type*} [NormedAddCommGroup α] {f : ℕ → α}
    (hf : Tendsto (fun k ↦ ‖f k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hf
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Strong convergence `x_k - a_k → 0` when `A ∩ B` is nonempty. -/
theorem tendsto_dykstraX_sub_dykstraA {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) :
    Tendsto (fun k ↦ dykstraX A B x₀ k - dykstraA A B x₀ k) atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_norm_sq
    (summable_norm_dykstraX_sub_dykstraA_sq hAB hAc hAconv hBc hBconv x₀).tendsto_atTop_zero

/-- Strong convergence `a_k - x_{k+1} → 0` when `A ∩ B` is nonempty. -/
theorem tendsto_dykstraA_sub_dykstraX_succ {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) :
    Tendsto (fun k ↦ dykstraA A B x₀ k - dykstraX A B x₀ (k + 1)) atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_norm_sq
    (summable_norm_dykstraA_sub_dykstraX_succ_sq hAB hAc hAconv hBc hBconv x₀).tendsto_atTop_zero

end LyapunovAndSummability

/-! ### Subsequence Selection, Weak Closedness, and Boyle–Dykstra Strong Convergence -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Cauchy–Schwarz bound on the accumulated `A`-dual increment:
`‖p_k‖ ^ 2 ≤ k * ∑ j ∈ Finset.range k, ‖x_j - a_j‖ ^ 2`. -/
theorem norm_dykstraP_sq_le (A B : Set H) (x₀ : H) (k : ℕ) :
    ‖dykstraP A B x₀ k‖ ^ 2 ≤
      (k : ℝ) * ∑ j ∈ Finset.range k, ‖dykstraX A B x₀ j - dykstraA A B x₀ j‖ ^ 2 := by
  have htri : ‖dykstraP A B x₀ k‖ ≤
      ∑ j ∈ Finset.range k, ‖dykstraX A B x₀ j - dykstraA A B x₀ j‖ := by
    rw [dykstraP_eq_sum]
    exact norm_sum_le _ _
  have hsq : ‖dykstraP A B x₀ k‖ ^ 2 ≤
      (∑ j ∈ Finset.range k, ‖dykstraX A B x₀ j - dykstraA A B x₀ j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs :=
    sq_sum_le_card_mul_sum_sq (s := Finset.range k)
      (f := fun j ↦ ‖dykstraX A B x₀ j - dykstraA A B x₀ j‖)
  rw [Finset.card_range] at hcs
  exact hsq.trans hcs

/-- Harmonic-series subsequence extraction: there exists a strictly increasing `ψ : ℕ → ℕ` with
`1 ≤ ψ n` and `‖p_{ψ n}‖ * ‖a_{ψ n - 1} - x_{ψ n}‖ → 0`. -/
theorem exists_strictMono_dykstra_subseq_tendsto_zero {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ n : ℕ, 1 ≤ ψ n) ∧
      Tendsto
        (fun n ↦ ‖dykstraP A B x₀ (ψ n)‖ * ‖dykstraA A B x₀ (ψ n - 1) - dykstraX A B x₀ (ψ n)‖)
        atTop (𝓝 0) := by
  let c : ℕ → ℝ :=
    fun k ↦ ‖dykstraP A B x₀ k‖ * ‖dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k‖
  let S : ℝ := ∑' j : ℕ, ‖dykstraX A B x₀ j - dykstraA A B x₀ j‖ ^ 2
  have hS_sum : Summable (fun j ↦ ‖dykstraX A B x₀ j - dykstraA A B x₀ j‖ ^ 2) :=
    summable_norm_dykstraX_sub_dykstraA_sq hAB hAc hAconv hBc hBconv x₀
  have hQ_sum : Summable (fun j ↦ ‖dykstraA A B x₀ j - dykstraX A B x₀ (j + 1)‖ ^ 2) :=
    summable_norm_dykstraA_sub_dykstraX_succ_sq hAB hAc hAconv hBc hBconv x₀
  -- Step 1: prove `liminf c k = 0` by contradiction against divergence of the harmonic series.
  have hfreq : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ c k < ε := by
    intro ε hε N
    by_contra hnone
    push Not at hnone
    let M : ℕ := max N 1
    have hM1 : 1 ≤ M := le_max_right N 1
    have hbound : ∀ m : ℕ,
        ε ^ 2 * ((m + M : ℕ) : ℝ)⁻¹ ≤
          S * ‖dykstraA A B x₀ (m + M - 1) - dykstraX A B x₀ (m + M)‖ ^ 2 := by
      intro m
      have hmM : M ≤ m + M := Nat.le_add_left M m
      have hmN : N ≤ m + M := (le_max_left N 1).trans hmM
      have hm1 : 1 ≤ m + M := hM1.trans hmM
      have hpos : (0 : ℝ) < (m + M : ℕ) := by positivity
      have hc_ge : ε ≤ c (m + M) := hnone (m + M) hmN hm1
      have hc_sq : ε ^ 2 ≤ c (m + M) ^ 2 := pow_le_pow_left₀ hε.le hc_ge 2
      have hp_le : ‖dykstraP A B x₀ (m + M)‖ ^ 2 ≤ ((m + M : ℕ) : ℝ) * S := by
        refine (norm_dykstraP_sq_le A B x₀ (m + M)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (hS_sum.sum_le_tsum (Finset.range (m + M)) fun j _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _)
      have hc_eq : c (m + M) ^ 2 =
          ‖dykstraP A B x₀ (m + M)‖ ^ 2 *
            ‖dykstraA A B x₀ (m + M - 1) - dykstraX A B x₀ (m + M)‖ ^ 2 := by
        dsimp only [c]; ring
      calc
        ε ^ 2 * ((m + M : ℕ) : ℝ)⁻¹
            ≤ c (m + M) ^ 2 * ((m + M : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hc_sq (inv_nonneg.mpr hpos.le)
        _ = (‖dykstraP A B x₀ (m + M)‖ ^ 2 * ((m + M : ℕ) : ℝ)⁻¹) *
              ‖dykstraA A B x₀ (m + M - 1) - dykstraX A B x₀ (m + M)‖ ^ 2 := by
              rw [hc_eq]; ring
        _ ≤ S * ‖dykstraA A B x₀ (m + M - 1) - dykstraX A B x₀ (m + M)‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [mul_inv_le_iff₀ hpos]
              simpa [mul_comm] using hp_le
    have hshift_sum :
        Summable (fun m : ℕ ↦ S * ‖dykstraA A B x₀ (m + M - 1) - dykstraX A B x₀ (m + M)‖ ^ 2) := by
      have h1 :
          Summable (fun m : ℕ ↦
            ‖dykstraA A B x₀ (m + (M - 1)) - dykstraX A B x₀ (m + (M - 1) + 1)‖ ^ 2) :=
        (summable_nat_add_iff (M - 1)).mpr hQ_sum
      refine (h1.mul_left S).congr fun m ↦ ?_
      rw [show m + M - 1 = m + (M - 1) by omega, show m + M = m + (M - 1) + 1 by omega]
    have hinv_eps : Summable (fun m : ℕ ↦ ε ^ 2 * ((m + M : ℕ) : ℝ)⁻¹) :=
      hshift_sum.of_nonneg_of_le (fun _ ↦ by positivity) hbound
    have hinv_shift : Summable (fun m : ℕ ↦ ((m + M : ℕ) : ℝ)⁻¹) := by
      have hdiv := hinv_eps.mul_left (ε ^ 2)⁻¹
      have heps_ne : ε ^ 2 ≠ 0 := (pow_pos hε 2).ne'
      simpa [← mul_assoc, inv_mul_cancel₀ heps_ne] using hdiv
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff M).mp hinv_shift)
  -- Step 2: construct a strictly increasing subsequence with `c (ψ n) < 1 / (n + 1)`.
  choose next hnext_ge hnext_one hnext_lt using hfreq
  let ψ : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (next 1 one_pos 1) fun n prev ↦
    next (1 / ((n : ℝ) + 2)) (by positivity) (prev + 1)
  have hψ_strict : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hnext_ge _ _ (ψ n + 1))
  have hψ_one : ∀ n : ℕ, 1 ≤ ψ n := by
    intro n
    cases n with
    | zero => exact hnext_one 1 one_pos 1
    | succ n => exact hnext_one _ _ (ψ n + 1)
  have hψ_lt : ∀ n : ℕ, c (ψ n) < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      dsimp only [ψ]
      simpa using hnext_lt 1 one_pos 1
    | succ n =>
      dsimp only [ψ]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        hnext_lt (1 / ((n : ℝ) + 2)) (by positivity) (ψ n + 1)
  refine ⟨ψ, hψ_strict, hψ_one,
    squeeze_zero (fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ (hψ_lt n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

private lemma mem_of_tendsto_toWeakSpace_of_isClosed_convex {C : Set H} (hCne : C.Nonempty)
    (hCc : IsClosed C) (hCconv : Convex ℝ C) {u : ℕ → H} {w : H}
    (hu_mem : ∀ n : ℕ, u n ∈ C)
    (hu_lim : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H w))) :
    w ∈ C := by
  set p := metricProj C w
  have hle : ∀ n : ℕ, ⟪w - p, u n - p⟫_ℝ ≤ 0 := fun n ↦
    inner_sub_metricProj_le_zero hCne hCc hCconv w (hu_mem n)
  have hweak : Tendsto (fun n ↦ ⟪w - p, u n⟫_ℝ) atTop (𝓝 ⟪w - p, w⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_lim) (innerSL ℝ (w - p))
  have hsub : Tendsto (fun n ↦ ⟪w - p, u n - p⟫_ℝ) atTop (𝓝 ⟪w - p, w - p⟫_ℝ) := by
    have hfun : (fun n ↦ ⟪w - p, u n - p⟫_ℝ) = fun n ↦ ⟪w - p, u n⟫_ℝ - ⟪w - p, p⟫_ℝ := by
      funext n; rw [inner_sub_right]
    rw [hfun, inner_sub_right]
    exact hweak.sub tendsto_const_nhds
  have hself : ⟪w - p, w - p⟫_ℝ ≤ 0 := le_of_tendsto hsub (Eventually.of_forall hle)
  have hwp : w = p := sub_eq_zero.mp (real_inner_self_nonpos.mp hself)
  exact hwp ▸ metricProj_mem hCne hCc hCconv w

private lemma dykstraLyapunov_eq_of_one_le (A B : Set H) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    dykstraLyapunov A B x₀ k =
      (1 / 2 : ℝ) * ‖x₀‖ ^ 2 - (1 / 2 : ℝ) * ‖x₀ - dykstraX A B x₀ k‖ ^ 2 +
        ⟪dykstraP A B x₀ k, dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k⟫_ℝ := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    have hcons : dykstraP A B x₀ (m + 1) + dykstraQ A B x₀ (m + 1) =
        x₀ - dykstraX A B x₀ (m + 1) := by
      have h := dykstra_add_conservation A B x₀ (m + 1)
      rw [add_assoc] at h
      exact eq_sub_of_add_eq' h
    have hpair :
        ⟪dykstraP A B x₀ (m + 1), dykstraA A B x₀ m⟫_ℝ +
            ⟪dykstraQ A B x₀ (m + 1), dykstraX A B x₀ (m + 1)⟫_ℝ =
          ⟪dykstraP A B x₀ (m + 1), dykstraA A B x₀ m - dykstraX A B x₀ (m + 1)⟫_ℝ +
            ⟪x₀ - dykstraX A B x₀ (m + 1), dykstraX A B x₀ (m + 1)⟫_ℝ := by
      rw [inner_sub_right, ← hcons, inner_add_left]
      ring
    rw [dykstraLyapunov_def, dykstraAPrev_succ, Nat.add_sub_cancel]
    rw [add_assoc ((1 / 2 : ℝ) * ‖dykstraX A B x₀ (m + 1)‖ ^ 2), hpair]
    rw [norm_sub_sq_real x₀ (dykstraX A B x₀ (m + 1)), inner_sub_left, real_inner_self_eq_norm_sq]
    ring

private lemma dykstraLyapunov_le_of_one_le (A B : Set H) (x₀ w : H) {k : ℕ} (hk : 1 ≤ k) :
    dykstraLyapunov A B x₀ k ≤
      (1 / 2 : ℝ) * ‖x₀‖ ^ 2 - (1 / 2 : ℝ) * ‖x₀ - w‖ ^ 2 -
        ⟪x₀ - w, w - dykstraX A B x₀ k⟫_ℝ +
        ‖dykstraP A B x₀ k‖ * ‖dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k‖ := by
  rw [dykstraLyapunov_eq_of_one_le A B x₀ hk]
  have hcs :
      ⟪dykstraP A B x₀ k, dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k⟫_ℝ ≤
        ‖dykstraP A B x₀ k‖ * ‖dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k‖ :=
    real_inner_le_norm _ _
  have hnorm :
      ‖x₀ - w‖ ^ 2 + 2 * ⟪x₀ - w, w - dykstraX A B x₀ k⟫_ℝ ≤
        ‖x₀ - dykstraX A B x₀ k‖ ^ 2 := by
    have hsplit : x₀ - dykstraX A B x₀ k = (x₀ - w) + (w - dykstraX A B x₀ k) := by abel
    rw [hsplit, norm_add_sq_real]
    linarith [sq_nonneg ‖w - dykstraX A B x₀ k‖]
  linarith

private lemma inner_sub_dykstraX_le {A B : Set H} (hAne : A.Nonempty) (hAc : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) {z : H} (hz : z ∈ A ∩ B) {k : ℕ} (hk : 1 ≤ k) :
    ⟪x₀ - dykstraX A B x₀ k, z - dykstraX A B x₀ k⟫_ℝ ≤
      ‖dykstraP A B x₀ k‖ * ‖dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k‖ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hcons : x₀ - dykstraX A B x₀ k = dykstraP A B x₀ k + dykstraQ A B x₀ k := by
    have h := (dykstra_add_conservation A B x₀ k).symm
    rw [add_assoc] at h
    exact (eq_sub_of_add_eq' h.symm).symm
  have hp_le : ⟪dykstraP A B x₀ k, z - dykstraA A B x₀ (k - 1)⟫_ℝ ≤ 0 := by
    rw [hm, Nat.succ_sub_one]
    exact inner_dykstraP_succ_le_zero hAne hAc hAconv B x₀ m hz.1
  have hq_le : ⟪dykstraQ A B x₀ k, z - dykstraX A B x₀ k⟫_ℝ ≤ 0 :=
    inner_dykstraQ_sub_dykstraX_le_zero A hBne hBc hBconv x₀ k hz.2
  have hsplit : z - dykstraX A B x₀ k =
      (z - dykstraA A B x₀ (k - 1)) + (dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k) := by abel
  calc
    ⟪x₀ - dykstraX A B x₀ k, z - dykstraX A B x₀ k⟫_ℝ
        = ⟪dykstraP A B x₀ k, z - dykstraX A B x₀ k⟫_ℝ +
            ⟪dykstraQ A B x₀ k, z - dykstraX A B x₀ k⟫_ℝ := by
          rw [hcons, inner_add_left]
    _ ≤ ⟪dykstraP A B x₀ k, z - dykstraX A B x₀ k⟫_ℝ :=
          add_le_of_nonpos_right hq_le
    _ = ⟪dykstraP A B x₀ k, z - dykstraA A B x₀ (k - 1)⟫_ℝ +
          ⟪dykstraP A B x₀ k, dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k⟫_ℝ := by
          rw [hsplit, inner_add_right]
    _ ≤ ⟪dykstraP A B x₀ k, dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k⟫_ℝ :=
          add_le_of_nonpos_left hp_le
    _ ≤ ‖dykstraP A B x₀ k‖ * ‖dykstraA A B x₀ (k - 1) - dykstraX A B x₀ k‖ :=
          real_inner_le_norm _ _

/-- **Boyle–Dykstra Strong Convergence Theorem**: for closed convex subsets `A, B : Set H` of a
real Hilbert space `H` with `(A ∩ B).Nonempty` and any initial point `x₀ : H`, the primary
sequence `dykstraX A B x₀` converges strongly in `H` to `metricProj (A ∩ B) x₀`. -/
theorem tendsto_dykstraX {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) :
    Tendsto (dykstraX A B x₀) atTop (𝓝 (metricProj (A ∩ B) x₀)) := by
  have hAne : A.Nonempty := ⟨hAB.choose, hAB.choose_spec.1⟩
  have hBne : B.Nonempty := ⟨hAB.choose, hAB.choose_spec.2⟩
  have hABc : IsClosed (A ∩ B) := hAc.inter hBc
  have hABconv : Convex ℝ (A ∩ B) := hAconv.inter hBconv
  -- Step 1: extract a weakly convergent subsequence `x_{χ n} ⇀ w` with
  -- `‖p_{χ n}‖ * ‖a_{χ n - 1} - x_{χ n}‖ → 0`.
  obtain ⟨ψ, hψ_mono, hψ_one, hψ_lim⟩ :=
    exists_strictMono_dykstra_subseq_tendsto_zero hAB hAc hAconv hBc hBconv x₀
  have hbdd_sub : Bornology.IsBounded (Set.range (fun n ↦ dykstraX A B x₀ (ψ n))) :=
    (isBounded_range_dykstraX hAB hAc hAconv hBc hBconv x₀).subset
      (Set.range_comp_subset_range ψ (dykstraX A B x₀))
  obtain ⟨w, φ, hφ_mono, hw_weak⟩ :=
    weakSeqClusterSet_nonempty_of_isBounded hbdd_sub
  let χ : ℕ → ℕ := fun n ↦ ψ (φ n)
  have hχ_one : ∀ n : ℕ, 1 ≤ χ n := fun n ↦ hψ_one (φ n)
  have hχ_c :
      Tendsto
        (fun n ↦ ‖dykstraP A B x₀ (χ n)‖ * ‖dykstraA A B x₀ (χ n - 1) - dykstraX A B x₀ (χ n)‖)
        atTop (𝓝 0) :=
    hψ_lim.comp hφ_mono.tendsto_atTop
  -- Step 2: deduce `w ∈ A ∩ B` from weak sequential closedness of `A` and `B`.
  have hχ_x_mem : ∀ n : ℕ, dykstraX A B x₀ (χ n) ∈ B := fun n ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hχ_one n))
    rw [hm]
    exact dykstraX_succ_mem A hBne hBc hBconv x₀ m
  have hwB : w ∈ B := mem_of_tendsto_toWeakSpace_of_isClosed_convex hBne hBc hBconv hχ_x_mem hw_weak
  have hxa_sub :
      Tendsto (fun n ↦ dykstraA A B x₀ (χ n) - dykstraX A B x₀ (χ n)) atTop (𝓝 0) := by
    have h0 := (tendsto_dykstraX_sub_dykstraA hAB hAc hAconv hBc hBconv x₀).comp
      (hψ_mono.comp hφ_mono).tendsto_atTop
    simpa [Function.comp_def, neg_sub] using h0.neg
  have ha_weak :
      Tendsto (fun n ↦ toWeakSpace ℝ H (dykstraA A B x₀ (χ n))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hfx : Tendsto (fun n ↦ f (dykstraX A B x₀ (χ n))) atTop (𝓝 (f w)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak) f
    have hfdiff :
        Tendsto (fun n ↦ f (dykstraA A B x₀ (χ n)) - f (dykstraX A B x₀ (χ n))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_sub, map_zero] using (f.continuous.tendsto 0).comp hxa_sub
    have hsum : Tendsto
        (fun n ↦ f (dykstraX A B x₀ (χ n)) +
          (f (dykstraA A B x₀ (χ n)) - f (dykstraX A B x₀ (χ n))))
        atTop (𝓝 (f w + 0)) := hfx.add hfdiff
    simpa only [add_sub_cancel, add_zero] using hsum
  have hwA : w ∈ A :=
    mem_of_tendsto_toWeakSpace_of_isClosed_convex hAne hAc hAconv
      (fun n ↦ dykstraA_mem hAne hAc hAconv B x₀ (χ n)) ha_weak
  have hwAB : w ∈ A ∩ B := ⟨hwA, hwB⟩
  -- Step 3: identify `w = metricProj (A ∩ B) x₀` via the variational inequality.
  have hvi : ∀ z ∈ A ∩ B, ⟪x₀ - w, z - w⟫_ℝ ≤ 0 := by
    intro z hz
    have hlow_le : ∀ n : ℕ,
        ⟪x₀, z⟫_ℝ - ⟪x₀ + z - (2 : ℝ) • w, dykstraX A B x₀ (χ n)⟫_ℝ - ‖w‖ ^ 2 ≤
          ⟪x₀ - dykstraX A B x₀ (χ n), z - dykstraX A B x₀ (χ n)⟫_ℝ := fun n ↦ by
      set x := dykstraX A B x₀ (χ n)
      have hsq : 0 ≤ ‖x - w‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, real_inner_comm w x] at hsq
      have hid :
          ⟪x₀ - x, z - x⟫_ℝ - (⟪x₀, z⟫_ℝ - ⟪x₀ + z - (2 : ℝ) • w, x⟫_ℝ - ‖w‖ ^ 2) =
            ‖x‖ ^ 2 - 2 * ⟪w, x⟫_ℝ + ‖w‖ ^ 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm z x, inner_sub_left, inner_add_left, real_inner_smul_left]
        ring
      linarith
    have hweak_lin :
        Tendsto (fun n ↦ ⟪x₀, z⟫_ℝ - ⟪x₀ + z - (2 : ℝ) • w, dykstraX A B x₀ (χ n)⟫_ℝ - ‖w‖ ^ 2)
          atTop (𝓝 (⟪x₀ - w, z - w⟫_ℝ)) := by
      have hlin := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak)
        (innerSL ℝ (x₀ + z - (2 : ℝ) • w))
      have hlim_eq : ⟪x₀, z⟫_ℝ - ⟪x₀ + z - (2 : ℝ) • w, w⟫_ℝ - ‖w‖ ^ 2 = ⟪x₀ - w, z - w⟫_ℝ := by
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm w z]
        ring
      rw [← hlim_eq]
      exact (tendsto_const_nhds.sub hlin).sub tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hweak_lin hχ_c fun n ↦
      (hlow_le n).trans (inner_sub_dykstraX_le hAne hAc hAconv hBne hBc hBconv x₀ hz (hχ_one n))
  have hw_proj : w = metricProj (A ∩ B) x₀ :=
    (eq_metricProj_iff hAB hABc hABconv).mpr ⟨hwAB, hvi⟩
  rw [← hw_proj]
  -- Step 4: upgrade weak subsequence convergence to strong convergence via Lyapunov monotonicity.
  let E : ℕ → ℝ := fun n ↦
    -⟪x₀ - w, w - dykstraX A B x₀ (χ n)⟫_ℝ +
      ‖dykstraP A B x₀ (χ n)‖ * ‖dykstraA A B x₀ (χ n - 1) - dykstraX A B x₀ (χ n)‖
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ -⟪x₀ - w, w - dykstraX A B x₀ (χ n)⟫_ℝ) atTop (𝓝 0) := by
      have hfx := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak)
        (innerSL ℝ (x₀ - w))
      have hsub : Tendsto (fun n ↦ -⟪x₀ - w, w - dykstraX A B x₀ (χ n)⟫_ℝ)
          atTop (𝓝 (-(⟪x₀ - w, w⟫_ℝ - ⟪x₀ - w, w⟫_ℝ))) := by
        have hfun : (fun n ↦ -⟪x₀ - w, w - dykstraX A B x₀ (χ n)⟫_ℝ) =
            fun n ↦ -(⟪x₀ - w, w⟫_ℝ - ⟪x₀ - w, dykstraX A B x₀ (χ n)⟫_ℝ) := by
          funext n; rw [inner_sub_right]
        rw [hfun]
        exact (tendsto_const_nhds.sub hfx).neg
      simpa using hsub
    simpa [E] using h1.add hχ_c
  have hnorm_lim : Tendsto (fun k ↦ ‖dykstraX A B x₀ k - w‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE_lim (ε / 2) (half_pos hε)
    refine ⟨χ N, fun k hk ↦ ?_⟩
    have hlow := dykstraLyapunov_ge_of_mem hAc hAconv hBc hBconv x₀ hwAB k
    have hanti : dykstraLyapunov A B x₀ k ≤ dykstraLyapunov A B x₀ (χ N) :=
      dykstraLyapunov_antitone hAne hAc hAconv hBne hBc hBconv x₀ hk
    have hup := dykstraLyapunov_le_of_one_le A B x₀ w (hχ_one N)
    have hsq_le : (1 / 2 : ℝ) * ‖dykstraX A B x₀ k - w‖ ^ 2 ≤ E N := by
      dsimp only [E]; linarith
    have hEN_lt : E N < ε / 2 := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_lt] at hd
      exact hd.2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    linarith [hsq_le, hEN_lt]
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_of_tendsto_norm_sq hnorm_lim)

/-- Strong convergence of the intermediate Boyle–Dykstra sequence `dykstraA A B x₀` to
`metricProj (A ∩ B) x₀`. -/
theorem tendsto_dykstraA {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) :
    Tendsto (dykstraA A B x₀) atTop (𝓝 (metricProj (A ∩ B) x₀)) := by
  have hx := tendsto_dykstraX hAB hAc hAconv hBc hBconv x₀
  have hdiff := tendsto_dykstraX_sub_dykstraA hAB hAc hAconv hBc hBconv x₀
  have hsub :
      dykstraA A B x₀ = fun k ↦ dykstraX A B x₀ k - (dykstraX A B x₀ k - dykstraA A B x₀ k) := by
    funext k; abel
  rw [hsub]
  simpa only [sub_zero] using hx.sub hdiff

/-- Convergence of the Boyle–Dykstra Lyapunov energy `dykstraLyapunov A B x₀` to
`(1 / 2) * ‖x₀‖ ^ 2 - (1 / 2) * ‖x₀ - metricProj (A ∩ B) x₀‖ ^ 2`. -/
theorem tendsto_dykstraLyapunov {A B : Set H} (hAB : (A ∩ B).Nonempty)
    (hAc : IsClosed A) (hAconv : Convex ℝ A) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    (x₀ : H) :
    Tendsto (dykstraLyapunov A B x₀) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖x₀‖ ^ 2 - (1 / 2 : ℝ) * ‖x₀ - metricProj (A ∩ B) x₀‖ ^ 2)) := by
  set w := metricProj (A ∩ B) x₀
  have hAne : A.Nonempty := ⟨hAB.choose, hAB.choose_spec.1⟩
  have hBne : B.Nonempty := ⟨hAB.choose, hAB.choose_spec.2⟩
  have hABc : IsClosed (A ∩ B) := hAc.inter hBc
  have hABconv : Convex ℝ (A ∩ B) := hAconv.inter hBconv
  have hwAB : w ∈ A ∩ B := metricProj_mem hAB hABc hABconv x₀
  obtain ⟨ψ, hψ_mono, hψ_one, hψ_lim⟩ :=
    exists_strictMono_dykstra_subseq_tendsto_zero hAB hAc hAconv hBc hBconv x₀
  have hx_lim := (tendsto_dykstraX hAB hAc hAconv hBc hBconv x₀).comp hψ_mono.tendsto_atTop
  let E : ℕ → ℝ := fun n ↦
    -⟪x₀ - w, w - dykstraX A B x₀ (ψ n)⟫_ℝ +
      ‖dykstraP A B x₀ (ψ n)‖ * ‖dykstraA A B x₀ (ψ n - 1) - dykstraX A B x₀ (ψ n)‖
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hinner : Tendsto (fun n ↦ -⟪x₀ - w, w - dykstraX A B x₀ (ψ n)⟫_ℝ) atTop (𝓝 0) := by
      have hcont : Continuous (fun y : H ↦ -⟪x₀ - w, w - y⟫_ℝ) :=
        (continuous_const.inner (continuous_const.sub continuous_id)).neg
      simpa only [Function.comp_def, sub_self, inner_zero_right, neg_zero] using
        (hcont.tendsto w).comp hx_lim
    simpa [E] using hinner.add hψ_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE_lim ε hε
  refine ⟨ψ N, fun k hk ↦ ?_⟩
  have hlow := dykstraLyapunov_ge_of_mem hAc hAconv hBc hBconv x₀ hwAB k
  have hanti : dykstraLyapunov A B x₀ k ≤ dykstraLyapunov A B x₀ (ψ N) :=
    dykstraLyapunov_antitone hAne hAc hAconv hBne hBc hBconv x₀ hk
  have hup := dykstraLyapunov_le_of_one_le A B x₀ w (hψ_one N)
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖dykstraX A B x₀ k - w‖ ^ 2 := by positivity
  have hEN : E N < ε := by
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_lt] at hd
    exact hd.2
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith, by dsimp only [E] at hup hEN; linarith⟩

end Convergence

end

/-! ### Non-Orthogonal Wedge and Disjointness Sharpness Witnesses -/

public section

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma isClosed_halfplane_le {a b c : ℝ} :
    IsClosed {u : EuclideanSpace ℝ (Fin 2) | a * u 0 + b * u 1 ≤ c} := by
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ a * u 0 + b * u 1 :=
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
  exact isClosed_le hcont continuous_const

private lemma convex_halfplane_le {a b c : ℝ} :
    Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | a * u 0 + b * u 1 ≤ c} := by
  intro u hu v hv s t hs ht hst
  change a * (s • u + t • v) 0 + b * (s • u + t • v) 1 ≤ c
  change a * u 0 + b * u 1 ≤ c at hu
  change a * v 0 + b * v 1 ≤ c at hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcomb :
      a * (s * u 0 + t * v 0) + b * (s * u 1 + t * v 1) =
        s * (a * u 0 + b * u 1) + t * (a * v 0 + b * v 1) := by ring
  have h1 : s * (a * u 0 + b * u 1) ≤ s * c := mul_le_mul_of_nonneg_left hu hs
  have h2 : t * (a * v 0 + b * v 1) ≤ t * c := mul_le_mul_of_nonneg_left hv ht
  have hsc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  linarith only [hcomb, h1, h2, hsc]

private lemma metricProj_fin2_eq {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hCne : C.Nonempty) (hCc : IsClosed C) (hCconv : Convex ℝ C)
    {x p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ C)
    (hvi : ∀ y ∈ C, (x 0 - p 0) * (y 0 - p 0) + (x 1 - p 1) * (y 1 - p 1) ≤ 0) :
    metricProj C x = p := by
  symm
  rw [eq_metricProj_iff hCne hCc hCconv]
  refine ⟨hp, fun y hy ↦ ?_⟩
  simpa only [inner_fin2, PiLp.sub_apply] using hvi y hy

/-- Non-orthogonal two-dimensional wedge witness in `EuclideanSpace ℝ (Fin 2)`:
for `A = {u | u 1 ≤ 1}`, `B = {u | u 0 + u 1 ≤ 0}`, and `x₀ = !₂[0, 2]`, plain alternating
projection yields `metricProj B (metricProj A x₀) = !₂[-(1 / 2), 1 / 2] ≠ metricProj (A ∩ B) x₀`
and stalls inside `A ∩ B`, whereas Boyle–Dykstra produces `x₁ = !₂[-(1 / 2), 1 / 2]`,
`x₂ = !₂[-(3 / 4), 3 / 4]`, and converges strongly to `!₂[-1, 1] = metricProj (A ∩ B) x₀`. -/
theorem dykstra_nonorthogonal_wedge_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 1 ≤ 1}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 + u 1 ≤ 0}
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 2]
    (A ∩ B).Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧
      metricProj (A ∩ B) x₀ = !₂[(-1 : ℝ), 1] ∧
      metricProj B (metricProj A x₀) = !₂[(-(1 / 2 : ℝ)), 1 / 2] ∧
      metricProj B (metricProj A x₀) ≠ metricProj (A ∩ B) x₀ ∧
      dykstraX A B x₀ 1 = !₂[(-(1 / 2 : ℝ)), 1 / 2] ∧
      dykstraX A B x₀ 2 = !₂[(-(3 / 4 : ℝ)), 3 / 4] ∧
      Tendsto (dykstraX A B x₀) atTop (𝓝 !₂[(-1 : ℝ), 1]) := by
  intro A B x₀
  have hA_eq : A = {u : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) * u 0 + 1 * u 1 ≤ 1} := by
    ext u; simp [A]
  have hB_eq : B = {u : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) * u 0 + 1 * u 1 ≤ 0} := by
    ext u; simp [B]
  have hAc : IsClosed A := hA_eq ▸ isClosed_halfplane_le
  have hAconv : Convex ℝ A := hA_eq ▸ convex_halfplane_le
  have hBc : IsClosed B := hB_eq ▸ isClosed_halfplane_le
  have hBconv : Convex ℝ B := hB_eq ▸ convex_halfplane_le
  have h00 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ B :=
    ⟨by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) + 0 ≤ 0; norm_num⟩
  have hAB : (A ∩ B).Nonempty := ⟨!₂[0, 0], h00⟩
  have hAne : A.Nonempty := ⟨!₂[0, 0], h00.1⟩
  have hBne : B.Nonempty := ⟨!₂[0, 0], h00.2⟩
  have hABc : IsClosed (A ∩ B) := hAc.inter hBc
  have hABconv : Convex ℝ (A ∩ B) := hAconv.inter hBconv
  have hProjAB : metricProj (A ∩ B) x₀ = !₂[(-1 : ℝ), 1] := by
    refine metricProj_fin2_eq hAB hABc hABconv
      ⟨by change (1 : ℝ) ≤ 1; norm_num, by change (-1 : ℝ) + 1 ≤ 0; norm_num⟩ fun y hy ↦ ?_
    have hyB : y 0 + y 1 ≤ 0 := hy.2
    change (0 - (-1 : ℝ)) * (y 0 - (-1)) + (2 - 1) * (y 1 - 1) ≤ 0
    linarith
  have hProjA0 : metricProj A x₀ = !₂[(0 : ℝ), 1] := by
    refine metricProj_fin2_eq hAne hAc hAconv (by change (1 : ℝ) ≤ 1; norm_num) fun y hy ↦ ?_
    have hyA : y 1 ≤ 1 := hy
    change (0 - (0 : ℝ)) * (y 0 - 0) + (2 - 1) * (y 1 - 1) ≤ 0
    linarith
  have hProjB1 : metricProj B !₂[(0 : ℝ), 1] = !₂[(-(1 / 2 : ℝ)), 1 / 2] := by
    refine metricProj_fin2_eq hBne hBc hBconv (by change -(1 / 2 : ℝ) + 1 / 2 ≤ 0; norm_num)
      fun y hy ↦ ?_
    have hyB : y 0 + y 1 ≤ 0 := hy
    change (0 - (-(1 / 2 : ℝ))) * (y 0 - (-(1 / 2 : ℝ))) + (1 - 1 / 2) * (y 1 - 1 / 2) ≤ 0
    linarith
  have hAP_eq : metricProj B (metricProj A x₀) = !₂[(-(1 / 2 : ℝ)), 1 / 2] := by
    rw [hProjA0, hProjB1]
  have hAP_ne : metricProj B (metricProj A x₀) ≠ metricProj (A ∩ B) x₀ := by
    rw [hAP_eq, hProjAB]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    change -(1 / 2 : ℝ) = -1 at h0
    norm_num at h0
  have ha0 : dykstraA A B x₀ 0 = !₂[(0 : ℝ), 1] := by
    rw [dykstraA_eq, dykstraX_zero, dykstraP_zero, add_zero, hProjA0]
  have hx1 : dykstraX A B x₀ 1 = !₂[(-(1 / 2 : ℝ)), 1 / 2] := by
    rw [dykstraX_succ, ha0, dykstraQ_zero, add_zero, hProjB1]
  have hp1 : dykstraP A B x₀ 1 = !₂[(0 : ℝ), 1] := by
    rw [dykstraP_succ, dykstraX_zero, dykstraP_zero, ha0, add_zero]
    ext i; fin_cases i <;> norm_num [x₀]
  have hq1 : dykstraQ A B x₀ 1 = !₂[(1 / 2 : ℝ), 1 / 2] := by
    rw [dykstraQ_succ, ha0, dykstraQ_zero, hx1, add_zero]
    ext i; fin_cases i <;> norm_num
  have ha1 : dykstraA A B x₀ 1 = !₂[(-(1 / 2 : ℝ)), 1] := by
    rw [dykstraA_eq, hx1, hp1]
    have hsum : (!₂[(-(1 / 2 : ℝ)), 1 / 2] : EuclideanSpace ℝ (Fin 2)) + !₂[(0 : ℝ), 1] =
        !₂[(-(1 / 2 : ℝ)), 3 / 2] := by ext i; fin_cases i <;> norm_num
    rw [hsum]
    refine metricProj_fin2_eq hAne hAc hAconv (by change (1 : ℝ) ≤ 1; norm_num) fun y hy ↦ ?_
    have hyA : y 1 ≤ 1 := hy
    change (-(1 / 2 : ℝ) - (-(1 / 2 : ℝ))) * (y 0 - (-(1 / 2 : ℝ))) +
      (3 / 2 - 1) * (y 1 - 1) ≤ 0
    linarith
  have hx2 : dykstraX A B x₀ 2 = !₂[(-(3 / 4 : ℝ)), 3 / 4] := by
    rw [dykstraX_succ, ha1, hq1]
    have hsum : (!₂[(-(1 / 2 : ℝ)), 1] : EuclideanSpace ℝ (Fin 2)) + !₂[(1 / 2 : ℝ), 1 / 2] =
        !₂[(0 : ℝ), 3 / 2] := by ext i; fin_cases i <;> norm_num
    rw [hsum]
    refine metricProj_fin2_eq hBne hBc hBconv (by change -(3 / 4 : ℝ) + 3 / 4 ≤ 0; norm_num)
      fun y hy ↦ ?_
    have hyB : y 0 + y 1 ≤ 0 := hy
    change (0 - (-(3 / 4 : ℝ))) * (y 0 - (-(3 / 4 : ℝ))) +
      (3 / 2 - 3 / 4) * (y 1 - 3 / 4) ≤ 0
    linarith
  have hlim : Tendsto (dykstraX A B x₀) atTop (𝓝 !₂[(-1 : ℝ), 1]) := by
    rw [← hProjAB]
    exact tendsto_dykstraX hAB hAc hAconv hBc hBconv x₀
  exact ⟨hAB, hAc, hAconv, hBc, hBconv, hProjAB, hAP_eq, hAP_ne, hx1, hx2, hlim⟩

/-- Disjointness sharpness witness in `EuclideanSpace ℝ (Fin 2)`: for the nonempty closed convex
half-planes `A = {u | u 0 ≤ 0}` and `B = {u | 1 ≤ u 0}`, one has `A ∩ B = ∅` and
`1 ≤ ‖dykstraX A B x₀ (k + 1) - dykstraA A B x₀ k‖` for every `x₀` and `k`. -/
theorem dykstra_disjoint_sharpness_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ≤ 0}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {u | 1 ≤ u 0}
    A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧
      B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧ A ∩ B = ∅ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        1 ≤ ‖dykstraX A B x₀ (k + 1) - dykstraA A B x₀ k‖ ∧
        ¬ Tendsto (fun j ↦ dykstraA A B x₀ j - dykstraX A B x₀ (j + 1)) atTop (𝓝 0) := by
  intro A B
  have hA_eq : A = {u : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) * u 0 + 0 * u 1 ≤ 0} := by
    ext u; simp [A]
  have hB_eq : B = {u : EuclideanSpace ℝ (Fin 2) | (-1 : ℝ) * u 0 + 0 * u 1 ≤ -1} := by
    ext u
    change (1 ≤ u 0) ↔ (-1 : ℝ) * u 0 + 0 * u 1 ≤ -1
    constructor <;> intro h <;> linarith
  have hAne : A.Nonempty := ⟨!₂[0, 0], by change (0 : ℝ) ≤ 0; norm_num⟩
  have hBne : B.Nonempty := ⟨!₂[1, 0], by change (1 : ℝ) ≤ 1; norm_num⟩
  have hAc : IsClosed A := hA_eq ▸ isClosed_halfplane_le
  have hAconv : Convex ℝ A := hA_eq ▸ convex_halfplane_le
  have hBc : IsClosed B := hB_eq ▸ isClosed_halfplane_le
  have hBconv : Convex ℝ B := hB_eq ▸ convex_halfplane_le
  have hdisj : A ∩ B = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨huA, huB⟩
    change u 0 ≤ 0 at huA
    change 1 ≤ u 0 at huB
    linarith
  refine ⟨hAne, hAc, hAconv, hBne, hBc, hBconv, hdisj, fun x₀ k ↦ ?_⟩
  have hge : ∀ j : ℕ, 1 ≤ ‖dykstraX A B x₀ (j + 1) - dykstraA A B x₀ j‖ := fun j ↦ by
    have haA : dykstraA A B x₀ j 0 ≤ 0 := dykstraA_mem hAne hAc hAconv B x₀ j
    have hxB : 1 ≤ dykstraX A B x₀ (j + 1) 0 := dykstraX_succ_mem A hBne hBc hBconv x₀ j
    have hcoord : (1 : ℝ) ≤ ‖(dykstraX A B x₀ (j + 1) - dykstraA A B x₀ j) 0‖ := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    exact hcoord.trans (PiLp.norm_apply_le _ 0)
  refine ⟨hge k, fun hlim ↦ ?_⟩
  have hnorm : Tendsto (fun j ↦ ‖dykstraA A B x₀ j - dykstraX A B x₀ (j + 1)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm (1 / 2 : ℝ) (by norm_num)
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev] at h1
  linarith [hge N]

end Witnesses

end

end Optimization
