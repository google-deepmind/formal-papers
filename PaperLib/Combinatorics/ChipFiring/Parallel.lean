/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Chip-Firing on Directed and Simple Graphs

This module develops synchronous (parallel) chip-firing dynamics on finite directed graphs
`D : Digraph V` and finite simple graphs `G : SimpleGraph V` (cf. Erich Prisner, *Parallel
chip-firing on digraphs*, Complex Systems 8 (1994), 367–383):

1. **Parallel firing step and orbit**: `Digraph.parallelStep` fires simultaneously every vertex
   `v` with `D.outDegree v ≤ c v`, sending one chip along each outgoing arc; `Digraph.parallelOrbit`
   iterates `D.parallelStep`, conserving the total chip sum (`Digraph.sum_parallelStep`,
   `Digraph.sum_parallelOrbit`).
2. **Eventual periodicity and firing counts**: pigeonhole on bounded-sum configurations yields
   `Digraph.exists_preperiod_period_parallelOrbit`, giving the minimal preperiod
   `Digraph.parallelPreperiod`, minimal positive period `Digraph.parallelPeriod`, periodic orbit
   `Digraph.parallelPeriodicOrbit`, firing predicates `Digraph.parallelFire`, firing counts
   `Digraph.parallelFireCountWindow` and `Digraph.parallelFireCount`, the integer balance law
   `Digraph.parallelFireCount_mul_outDegree_eq_sum_inNeighbors`, and minimum period
   `Digraph.convergentPeriod`.
3. **Isomorphism equivariance**: `Digraph.Iso.parallelStep_comp`, `Digraph.Iso.parallelOrbit_comp`,
   `Digraph.Iso.parallelPreperiod_eq`, `Digraph.Iso.parallelPeriod_eq`,
   `Digraph.Iso.parallelPeriodicOrbit_comp`, `Digraph.Iso.parallelFire_iff`,
   `Digraph.Iso.parallelFireCount_eq`, and `Digraph.Iso.convergentPeriod_eq`.
4. **Non-sink inactivity and acyclicity**: every vertex outside a sink strongly connected
   component never fires in the periodic regime (`Digraph.parallelFireCount_eq_zero_of_not_isSink`,
   `Digraph.parallelFire_false_of_not_isSink`), whence every finite acyclic digraph stabilizes to
   period `1` (`Digraph.IsAcyclic.parallelPeriod_eq_one`); moreover, any orientation of an acyclic
   simple graph is acyclic (`Digraph.IsOrientationOf.isAcyclic_of_simpleGraph_isAcyclic`).
5. **Simple-graph specialization and Laplacian kernel criterion**: wrappers
   `SimpleGraph.parallelStep`, `SimpleGraph.parallelOrbit`, `SimpleGraph.parallelPreperiod`,
   `SimpleGraph.parallelPeriod`, `SimpleGraph.parallelPeriodicOrbit`, `SimpleGraph.parallelFire`,
   `SimpleGraph.parallelFireCountWindow`, and `SimpleGraph.parallelFireCount` around `G.toDigraph`,
   the integer Laplacian relation `SimpleGraph.coe_parallelPeriodicOrbit_eq_chipFire`, and the
   constant-firing-count return criteria on connected graphs
   (`SimpleGraph.parallelOrbit_eq_iff_const_fireCount_of_zero`,
   `SimpleGraph.Connected.parallelPeriodicOrbit_eq_iff_const_fireCountWindow`).
6. **Concrete witnesses**: periods `3` and `1` on `Digraph.cycleFinThree`, and vanishing non-sink
   firing count with preperiod `1` and period `2` on `Digraph.twoCycleWithTailFinThree`.

All results are proved under standard Lean axioms.

## Main declarations

- `Digraph.parallelStep`, `Digraph.parallelOrbit`, `Digraph.exists_preperiod_period_parallelOrbit`
- `Digraph.parallelPreperiod`, `Digraph.parallelPeriod`, `Digraph.parallelPeriodicOrbit`
- `Digraph.parallelFire`, `Digraph.parallelFireCountWindow`, `Digraph.parallelFireCount`
- `Digraph.parallelFireCount_mul_outDegree_eq_sum_inNeighbors`, `Digraph.convergentPeriod`
- `Digraph.Iso.parallelStep_comp`, `Digraph.Iso.parallelOrbit_comp`,
  `Digraph.Iso.parallelPreperiod_eq`, `Digraph.Iso.parallelPeriod_eq`,
  `Digraph.Iso.parallelPeriodicOrbit_comp`, `Digraph.Iso.parallelFire_iff`,
  `Digraph.Iso.parallelFireCount_eq`, `Digraph.Iso.convergentPeriod_eq`
- `Digraph.parallelFireCount_eq_zero_of_not_isSink`, `Digraph.parallelFire_false_of_not_isSink`,
  `Digraph.IsAcyclic.parallelPeriod_eq_one`,
  `Digraph.IsOrientationOf.isAcyclic_of_simpleGraph_isAcyclic`
- `SimpleGraph.parallelStep`, `SimpleGraph.parallelOrbit`, `SimpleGraph.parallelPreperiod`,
  `SimpleGraph.parallelPeriod`, `SimpleGraph.parallelPeriodicOrbit`, `SimpleGraph.parallelFire`,
  `SimpleGraph.parallelFireCountWindow`, `SimpleGraph.parallelFireCount`,
  `SimpleGraph.toDigraph_outDegree_eq_degree`, `SimpleGraph.coe_parallelPeriodicOrbit_eq_chipFire`,
  `SimpleGraph.Connected.parallelPeriodicOrbit_eq_iff_const_fireCountWindow`,
  `SimpleGraph.parallelOrbit_eq_iff_const_fireCount_of_zero`

## References

* David Ji, Michael Li, Daniel Wang, *Periods and atomic firing sequences of parallel
  chip-firing games on directed graphs*, arXiv:2407.15889 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Parallel Firing Step, Orbit, and Chip Conservation -/

section ParallelStep

variable {V : Type*}

/-- One synchronous parallel chip-firing step on `D`: every vertex `v` satisfying
`D.outDegree v ≤ c v` fires simultaneously, losing `D.outDegree v` chips and sending `1` chip
to each out-neighbor. -/
noncomputable def parallelStep [Fintype V] (D : Digraph V) (c : V → ℕ) : V → ℕ :=
  fun v ↦
    (if D.outDegree v ≤ c v then c v - D.outDegree v else c v) +
      ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
        if D.outDegree u ≤ c u then 1 else 0

/-- Definitional unfolding of `Digraph.parallelStep`. -/
theorem parallelStep_def [Fintype V] (D : Digraph V) (c : V → ℕ) :
    D.parallelStep c = fun v ↦
      (if D.outDegree v ≤ c v then c v - D.outDegree v else c v) +
        ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
          if D.outDegree u ≤ c u then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `Digraph.parallelStep`. -/
@[simp]
theorem parallelStep_apply [Fintype V] (D : Digraph V) (c : V → ℕ) (v : V) :
    D.parallelStep c v =
      (if D.outDegree v ≤ c v then c v - D.outDegree v else c v) +
        ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
          if D.outDegree u ≤ c u then 1 else 0 := by
  rfl

private lemma sum_inNeighbors_fire [Fintype V] (D : Digraph V) (c : V → ℕ) :
    (∑ v : V, ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
        if D.outDegree u ≤ c u then 1 else 0) =
      ∑ u : V, if D.outDegree u ≤ c u then D.outDegree u else 0 := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : D.outDegree u ≤ c u
  · simp only [hu, ↓reduceIte]
    rw [D.outDegree_eq_card_filter, Finset.card_filter]
  · simp [hu]

/-- A parallel chip-firing step conserves the total number of chips across `V`. -/
theorem sum_parallelStep [Fintype V] (D : Digraph V) (c : V → ℕ) :
    ∑ v : V, D.parallelStep c v = ∑ v : V, c v := by
  classical
  simp_rw [parallelStep_apply]
  rw [Finset.sum_add_distrib, D.sum_inNeighbors_fire, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : D.outDegree v ≤ c v
  · simp [hv, Nat.sub_add_cancel hv]
  · simp [hv]

/-- Every coordinate after one parallel firing step is bounded by the initial total chip sum. -/
theorem parallelStep_apply_le_sum [Fintype V] (D : Digraph V) (c : V → ℕ) (v : V) :
    D.parallelStep c v ≤ ∑ w : V, c w := by
  rw [← D.sum_parallelStep c]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

end ParallelStep

/-! ### 2. Parallel Orbit and Eventual Periodicity -/

section ParallelOrbit

variable {V : Type*}

/-- The configuration at time `t` along the synchronous parallel chip-firing orbit of `D` from
initial configuration `c₀`. -/
noncomputable def parallelOrbit [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) : V → ℕ :=
  (D.parallelStep)^[t] c₀

/-- Definitional unfolding of `Digraph.parallelOrbit`. -/
theorem parallelOrbit_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) :
    D.parallelOrbit c₀ t = (D.parallelStep)^[t] c₀ := by
  rfl

/-- At time `0`, the parallel orbit equals the initial configuration `c₀`. -/
@[simp]
theorem parallelOrbit_zero [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    D.parallelOrbit c₀ 0 = c₀ := by
  rfl

/-- Time `t + 1` of the parallel orbit is obtained by applying `D.parallelStep` to time `t`. -/
@[simp]
theorem parallelOrbit_succ [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) :
    D.parallelOrbit c₀ (t + 1) = D.parallelStep (D.parallelOrbit c₀ t) := by
  rw [parallelOrbit_def, parallelOrbit_def, Function.iterate_succ_apply']

/-- Semigroup property of the parallel chip-firing orbit. -/
theorem parallelOrbit_add [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t₁ t₂ : ℕ) :
    D.parallelOrbit c₀ (t₁ + t₂) = D.parallelOrbit (D.parallelOrbit c₀ t₁) t₂ := by
  rw [parallelOrbit_def, parallelOrbit_def, parallelOrbit_def, Nat.add_comm t₁ t₂,
    Function.iterate_add_apply]

/-- The total chip sum is invariant along the entire parallel firing orbit. -/
theorem sum_parallelOrbit [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) :
    ∑ v : V, D.parallelOrbit c₀ t v = ∑ v : V, c₀ v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [parallelOrbit_succ, D.sum_parallelStep, ih]

/-- Every vertex chip count along the parallel orbit is bounded by the initial total chip sum. -/
theorem parallelOrbit_apply_le_sum [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) :
    D.parallelOrbit c₀ t v ≤ ∑ w : V, c₀ w := by
  rw [← D.sum_parallelOrbit c₀ t]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- **Pigeonhole eventual periodicity**: on any finite digraph, every parallel chip-firing orbit
is eventually periodic with some preperiod `t₀` and positive period `T`. -/
theorem exists_preperiod_period_parallelOrbit [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    ∃ t₀ T : ℕ, 0 < T ∧ ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t := by
  let S : ℕ := ∑ w : V, c₀ w
  let f : ℕ → (V → Fin (S + 1)) := fun t v ↦
    ⟨D.parallelOrbit c₀ t v, Nat.lt_succ_of_le (D.parallelOrbit_apply_le_sum c₀ t v)⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hlt_eq : ∀ {i j : ℕ}, i < j → f i = f j →
      ∃ t₀ T : ℕ, 0 < T ∧ ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t := by
    intro i j hij hfij
    refine ⟨i, j - i, Nat.sub_pos_of_lt hij, fun t ht ↦ ?_⟩
    have hbase : D.parallelOrbit c₀ (i + (j - i)) = D.parallelOrbit c₀ i := by
      rw [Nat.add_sub_of_le hij.le]
      ext v
      exact congrArg Fin.val (congrFun hfij v).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show i + k + (j - i) = i + (j - i) + k by omega, D.parallelOrbit_add, hbase,
      ← D.parallelOrbit_add]
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt_eq h hfab
  · exact hlt_eq h hfab.symm

end ParallelOrbit

/-! ### 3. Minimal Preperiod, Minimal Period, and Periodic Orbit -/

section Periodicity

variable {V : Type*}

/-- The minimal preperiod of the parallel chip-firing orbit starting from `c₀` on `D`. -/
noncomputable def parallelPreperiod [Fintype V] (D : Digraph V) (c₀ : V → ℕ) : ℕ :=
  sInf {t₀ : ℕ | ∃ T : ℕ, 0 < T ∧ ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t}

/-- Definitional unfolding of `Digraph.parallelPreperiod`. -/
theorem parallelPreperiod_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    D.parallelPreperiod c₀ =
      sInf {t₀ : ℕ | ∃ T : ℕ, 0 < T ∧
        ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t} := by
  rfl

private lemma exists_period_from_parallelPreperiod [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    ∃ T : ℕ, 0 < T ∧
      ∀ t ≥ D.parallelPreperiod c₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t := by
  obtain ⟨t₀, T, hT, hper⟩ := D.exists_preperiod_period_parallelOrbit c₀
  exact Nat.sInf_mem (s := {t₀ : ℕ | ∃ T : ℕ, 0 < T ∧
    ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t}) ⟨t₀, T, hT, hper⟩

/-- The minimal positive period of the parallel chip-firing orbit starting from `c₀` on `D`. -/
noncomputable def parallelPeriod [Fintype V] (D : Digraph V) (c₀ : V → ℕ) : ℕ :=
  sInf {T : ℕ | 0 < T ∧
    ∀ t ≥ D.parallelPreperiod c₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t}

/-- Definitional unfolding of `Digraph.parallelPeriod`. -/
theorem parallelPeriod_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    D.parallelPeriod c₀ =
      sInf {T : ℕ | 0 < T ∧
        ∀ t ≥ D.parallelPreperiod c₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t} := by
  rfl

private lemma parallelPeriod_mem [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    0 < D.parallelPeriod c₀ ∧
      ∀ t ≥ D.parallelPreperiod c₀,
        D.parallelOrbit c₀ (t + D.parallelPeriod c₀) = D.parallelOrbit c₀ t :=
  Nat.sInf_mem (s := {T : ℕ | 0 < T ∧
    ∀ t ≥ D.parallelPreperiod c₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t})
    (D.exists_period_from_parallelPreperiod c₀)

/-- The parallel firing period is always strictly positive. -/
theorem parallelPeriod_pos [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    0 < D.parallelPeriod c₀ :=
  (D.parallelPeriod_mem c₀).1

/-- For `t ≥ D.parallelPreperiod c₀`, shifting by `D.parallelPeriod c₀` preserves the orbit. -/
theorem parallelOrbit_add_parallelPeriod_of_le [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {t : ℕ} (ht : D.parallelPreperiod c₀ ≤ t) :
    D.parallelOrbit c₀ (t + D.parallelPeriod c₀) = D.parallelOrbit c₀ t :=
  (D.parallelPeriod_mem c₀).2 t ht

/-- Shifting the preperiod entry by `D.parallelPeriod c₀` returns to the same configuration. -/
theorem parallelOrbit_add_parallelPeriod [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    D.parallelOrbit c₀ (D.parallelPreperiod c₀ + D.parallelPeriod c₀) =
      D.parallelOrbit c₀ (D.parallelPreperiod c₀) :=
  D.parallelOrbit_add_parallelPeriod_of_le c₀ le_rfl

/-- Any preperiod `t₀` witnessing eventual periodicity upper-bounds `D.parallelPreperiod c₀`. -/
theorem parallelPreperiod_le_of_periodic [Fintype V] {D : Digraph V} {c₀ : V → ℕ} {t₀ T : ℕ}
    (hT : 0 < T) (hper : ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t) :
    D.parallelPreperiod c₀ ≤ t₀ :=
  Nat.sInf_le ⟨T, hT, hper⟩

private lemma parallelOrbit_add_mul_parallelPeriod_of_le [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {t : ℕ} (ht : D.parallelPreperiod c₀ ≤ t) (k : ℕ) :
    D.parallelOrbit c₀ (t + k * D.parallelPeriod c₀) = D.parallelOrbit c₀ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc,
      D.parallelOrbit_add_parallelPeriod_of_le c₀ (ht.trans (Nat.le_add_right t _)), ih]

private lemma periodic_from_preperiod_of_periodic [Fintype V] {D : Digraph V} {c₀ : V → ℕ}
    {t₀ T : ℕ} (hper : ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t) :
    ∀ t ≥ D.parallelPreperiod c₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t := by
  intro t ht
  have hP := D.parallelPeriod_pos c₀
  have hmul : t₀ ≤ t + t₀ * D.parallelPeriod c₀ := by
    have hk : t₀ ≤ t₀ * D.parallelPeriod c₀ := Nat.le_mul_of_pos_right t₀ hP
    omega
  calc
    D.parallelOrbit c₀ (t + T)
        = D.parallelOrbit c₀ (t + T + t₀ * D.parallelPeriod c₀) :=
          (D.parallelOrbit_add_mul_parallelPeriod_of_le c₀ (ht.trans (Nat.le_add_right t T))
            t₀).symm
    _ = D.parallelOrbit c₀ (t + t₀ * D.parallelPeriod c₀ + T) := by ring_nf
    _ = D.parallelOrbit c₀ (t + t₀ * D.parallelPeriod c₀) := hper _ hmul
    _ = D.parallelOrbit c₀ t := D.parallelOrbit_add_mul_parallelPeriod_of_le c₀ ht t₀

/-- Every positive eventual period `T` of `D.parallelOrbit c₀` is a multiple of
`D.parallelPeriod c₀`. -/
theorem parallelPeriod_dvd_of_periodic [Fintype V] {D : Digraph V} {c₀ : V → ℕ} {t₀ T : ℕ}
    (_hT : 0 < T) (hper : ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t) :
    D.parallelPeriod c₀ ∣ T := by
  have hper' := periodic_from_preperiod_of_periodic hper
  set P := D.parallelPeriod c₀
  have hP := D.parallelPeriod_pos c₀
  set q := T / P
  set r := T % P
  by_cases hr : r = 0
  · exact Nat.dvd_of_mod_eq_zero hr
  · exfalso
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    have hr_lt : r < P := Nat.mod_lt T hP
    have hr_per : ∀ t ≥ D.parallelPreperiod c₀,
        D.parallelOrbit c₀ (t + r) = D.parallelOrbit c₀ t := by
      intro t ht
      have hdiv : r + q * P = T := by
        rw [add_comm, Nat.mul_comm q P]
        exact Nat.div_add_mod T P
      calc
        D.parallelOrbit c₀ (t + r)
            = D.parallelOrbit c₀ (t + r + q * P) :=
              (D.parallelOrbit_add_mul_parallelPeriod_of_le c₀
                (ht.trans (Nat.le_add_right t r)) q).symm
        _ = D.parallelOrbit c₀ (t + T) := by rw [Nat.add_assoc, hdiv]
        _ = D.parallelOrbit c₀ t := hper' t ht
    have hle : P ≤ r := Nat.sInf_le ⟨hr_pos, hr_per⟩
    omega

/-- Any positive eventual period `T` with no smaller positive eventual period from `t₀` equals
`D.parallelPeriod c₀`. -/
theorem parallelPeriod_eq_of_periodic [Fintype V] {D : Digraph V} {c₀ : V → ℕ} {t₀ T : ℕ}
    (hT : 0 < T) (hper : ∀ t ≥ t₀, D.parallelOrbit c₀ (t + T) = D.parallelOrbit c₀ t)
    (hmin : ∀ T' : ℕ, 0 < T' → (∀ t ≥ t₀, D.parallelOrbit c₀ (t + T') = D.parallelOrbit c₀ t) →
      T ≤ T') :
    D.parallelPeriod c₀ = T := by
  have hdvd : D.parallelPeriod c₀ ∣ T := parallelPeriod_dvd_of_periodic hT hper
  have hle₁ : D.parallelPeriod c₀ ≤ T := Nat.le_of_dvd hT hdvd
  have ht₀ : D.parallelPreperiod c₀ ≤ t₀ := parallelPreperiod_le_of_periodic hT hper
  have hle₂ : T ≤ D.parallelPeriod c₀ :=
    hmin (D.parallelPeriod c₀) (D.parallelPeriod_pos c₀)
      fun t ht ↦ D.parallelOrbit_add_parallelPeriod_of_le c₀ (ht₀.trans ht)
  exact le_antisymm hle₁ hle₂

/-- The `t`-th configuration inside the periodic regime of `D.parallelOrbit c₀`. -/
noncomputable def parallelPeriodicOrbit [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) :
    V → ℕ :=
  D.parallelOrbit c₀ (D.parallelPreperiod c₀ + t)

/-- Definitional unfolding of `Digraph.parallelPeriodicOrbit`. -/
theorem parallelPeriodicOrbit_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) :
    D.parallelPeriodicOrbit c₀ t = D.parallelOrbit c₀ (D.parallelPreperiod c₀ + t) := by
  rfl

/-- At `t = 0`, `D.parallelPeriodicOrbit c₀ 0` is the preperiod entry configuration. -/
theorem parallelPeriodicOrbit_zero [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    D.parallelPeriodicOrbit c₀ 0 = D.parallelOrbit c₀ (D.parallelPreperiod c₀) := by
  rfl

/-- Advancing `D.parallelPeriodicOrbit` by `1` applies `D.parallelStep`. -/
theorem parallelPeriodicOrbit_succ [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) :
    D.parallelPeriodicOrbit c₀ (t + 1) = D.parallelStep (D.parallelPeriodicOrbit c₀ t) := by
  rw [parallelPeriodicOrbit_def, ← Nat.add_assoc, D.parallelOrbit_succ, parallelPeriodicOrbit_def]

/-- `D.parallelPeriodicOrbit` is strictly periodic with period `D.parallelPeriod c₀`. -/
theorem parallelPeriodicOrbit_add_parallelPeriod [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (t : ℕ) :
    D.parallelPeriodicOrbit c₀ (t + D.parallelPeriod c₀) = D.parallelPeriodicOrbit c₀ t := by
  rw [parallelPeriodicOrbit_def, parallelPeriodicOrbit_def, ← Nat.add_assoc]
  exact D.parallelOrbit_add_parallelPeriod_of_le c₀ (Nat.le_add_right _ _)

/-- A parallel chip-firing orbit has minimal period `1` if and only if its periodic entry point
is fixed by `D.parallelStep`. -/
theorem parallelPeriod_eq_one_iff_step_eq [Fintype V] (D : Digraph V) (c₀ : V → ℕ) :
    D.parallelPeriod c₀ = 1 ↔
      D.parallelStep (D.parallelPeriodicOrbit c₀ 0) = D.parallelPeriodicOrbit c₀ 0 := by
  constructor
  · intro h
    rw [← D.parallelPeriodicOrbit_succ c₀ 0, zero_add, ← h,
      ← zero_add (D.parallelPeriod c₀), D.parallelPeriodicOrbit_add_parallelPeriod c₀ 0]
  · intro hstep
    have hconst : ∀ t ≥ D.parallelPreperiod c₀,
        D.parallelOrbit c₀ (t + 1) = D.parallelOrbit c₀ t := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hfix : ∀ m : ℕ,
          D.parallelOrbit c₀ (D.parallelPreperiod c₀ + m) = D.parallelPeriodicOrbit c₀ 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [← Nat.add_assoc, D.parallelOrbit_succ, ih, hstep]
      rw [Nat.add_assoc, hfix (k + 1), hfix k]
    exact D.parallelPeriod_eq_of_periodic Nat.one_pos hconst fun T' hT' _ ↦ hT'

end Periodicity

/-! ### 4. Periodic Firing Predicate, Firing Counts, and Convergent Period -/

section FireCount

variable {V : Type*}

/-- Predicate asserting that vertex `v` fires at step `t` inside the periodic regime of
`D.parallelOrbit c₀`. -/
def parallelFire [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) : Prop :=
  D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v

/-- Definitional unfolding of `Digraph.parallelFire`. -/
theorem parallelFire_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) :
    D.parallelFire c₀ t v = (D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v) := by
  rfl

/-- Characterization of `Digraph.parallelFire`. -/
@[simp]
theorem parallelFire_iff [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) :
    D.parallelFire c₀ t v ↔ D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v := by
  rfl

/-- Periodic firing is invariant under shifting time by `D.parallelPeriod c₀`. -/
theorem parallelFire_add_parallelPeriod [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (t : ℕ) (v : V) :
    D.parallelFire c₀ (t + D.parallelPeriod c₀) v ↔ D.parallelFire c₀ t v := by
  simp only [parallelFire_iff, D.parallelPeriodicOrbit_add_parallelPeriod]

/-- Number of times vertex `v` fires during the first `k` steps `{0, …, k - 1}` of the
periodic regime of `D.parallelOrbit c₀`. -/
noncomputable def parallelFireCountWindow [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (k : ℕ) (v : V) : ℕ :=
  ∑ t ∈ Finset.range k, if D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v then 1 else 0

/-- Definitional unfolding of `Digraph.parallelFireCountWindow`. -/
theorem parallelFireCountWindow_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (k : ℕ) (v : V) :
    D.parallelFireCountWindow c₀ k v =
      ∑ t ∈ Finset.range k, if D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v then 1 else 0 := by
  rfl

/-- Over an empty window `k = 0`, every vertex has firing count `0`. -/
@[simp]
theorem parallelFireCountWindow_zero [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    D.parallelFireCountWindow c₀ 0 v = 0 := by
  simp [parallelFireCountWindow_def]

/-- Recurrence for `Digraph.parallelFireCountWindow` upon extending the window by `1`. -/
@[simp]
theorem parallelFireCountWindow_succ [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (k : ℕ) (v : V) :
    D.parallelFireCountWindow c₀ (k + 1) v =
      D.parallelFireCountWindow c₀ k v +
        if D.outDegree v ≤ D.parallelPeriodicOrbit c₀ k v then 1 else 0 := by
  rw [parallelFireCountWindow_def, parallelFireCountWindow_def, Finset.sum_range_succ]

/-- The window firing count over `k` steps is at most `k`. -/
theorem parallelFireCountWindow_le [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (k : ℕ) (v : V) :
    D.parallelFireCountWindow c₀ k v ≤ k := by
  rw [parallelFireCountWindow_def]
  calc
    ∑ t ∈ Finset.range k, (if D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v then 1 else 0)
        ≤ ∑ _ ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = k := by simp

/-- A vertex has zero firing count over `[0, k)` iff it never fires at any `t < k`. -/
theorem parallelFireCountWindow_eq_zero_iff [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (k : ℕ) (v : V) :
    D.parallelFireCountWindow c₀ k v = 0 ↔ ∀ t < k, ¬ D.parallelFire c₀ t v := by
  rw [parallelFireCountWindow_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_range, parallelFire_iff]
  exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ by split_ifs <;> simp [*]

/-- Number of times vertex `v` fires in one full period `D.parallelPeriod c₀` of the periodic
regime. -/
noncomputable def parallelFireCount [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) : ℕ :=
  D.parallelFireCountWindow c₀ (D.parallelPeriod c₀) v

/-- Definitional unfolding of `Digraph.parallelFireCount`. -/
theorem parallelFireCount_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    D.parallelFireCount c₀ v = D.parallelFireCountWindow c₀ (D.parallelPeriod c₀) v := by
  rfl

/-- The periodic firing count of any vertex is at most the period `D.parallelPeriod c₀`. -/
theorem parallelFireCount_le_parallelPeriod [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    D.parallelFireCount c₀ v ≤ D.parallelPeriod c₀ :=
  D.parallelFireCountWindow_le c₀ (D.parallelPeriod c₀) v

private lemma parallelPeriodicOrbit_mod_parallelPeriod [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    (t : ℕ) :
    D.parallelPeriodicOrbit c₀ (t % D.parallelPeriod c₀) = D.parallelPeriodicOrbit c₀ t := by
  have hper : ∀ k : ℕ,
      D.parallelPeriodicOrbit c₀ (t % D.parallelPeriod c₀ + k * D.parallelPeriod c₀) =
        D.parallelPeriodicOrbit c₀ (t % D.parallelPeriod c₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc,
        D.parallelPeriodicOrbit_add_parallelPeriod, ih]
  have hdiv :
      t % D.parallelPeriod c₀ + (t / D.parallelPeriod c₀) * D.parallelPeriod c₀ = t := by
    rw [add_comm, Nat.mul_comm]
    exact Nat.div_add_mod t (D.parallelPeriod c₀)
  have hp := hper (t / D.parallelPeriod c₀)
  rw [hdiv] at hp
  exact hp.symm

/-- A vertex has periodic firing count `0` iff it never fires at any step in the periodic regime.
-/
theorem parallelFireCount_eq_zero_iff [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    D.parallelFireCount c₀ v = 0 ↔ ∀ t : ℕ, ¬ D.parallelFire c₀ t v := by
  rw [parallelFireCount_def, D.parallelFireCountWindow_eq_zero_iff]
  constructor
  · intro h t
    have hlt : t % D.parallelPeriod c₀ < D.parallelPeriod c₀ :=
      Nat.mod_lt t (D.parallelPeriod_pos c₀)
    have ht := h (t % D.parallelPeriod c₀) hlt
    simpa [parallelFire_iff, D.parallelPeriodicOrbit_mod_parallelPeriod] using ht
  · intro h t _
    exact h t

private lemma coe_parallelStep_apply [Fintype V] (D : Digraph V) (c : V → ℕ) (v : V) :
    (D.parallelStep c v : ℤ) =
      (c v : ℤ) - (if D.outDegree v ≤ c v then (D.outDegree v : ℤ) else 0) +
        ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
          if D.outDegree u ≤ c u then (1 : ℤ) else 0 := by
  rw [parallelStep_apply, Nat.cast_add]
  congr 1
  · split_ifs with hv
    · rw [Nat.cast_sub hv]
    · ring
  · push_cast
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp

/-- Integer evolution identity over `k` steps of `D.parallelOrbit` from an arbitrary `c₀`. -/
theorem parallelOrbit_coe_eq [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (k : ℕ) (v : V) :
    (D.parallelOrbit c₀ k v : ℤ) =
      (c₀ v : ℤ) -
        (∑ t ∈ Finset.range k,
          if D.outDegree v ≤ D.parallelOrbit c₀ t v then (1 : ℤ) else 0) *
          (D.outDegree v : ℤ) +
        ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
          ∑ t ∈ Finset.range k,
            if D.outDegree u ≤ D.parallelOrbit c₀ t u then (1 : ℤ) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [D.parallelOrbit_succ, D.coe_parallelStep_apply, ih]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    have hstep :
        (if D.outDegree v ≤ D.parallelOrbit c₀ k v then (D.outDegree v : ℤ) else 0) =
          (if D.outDegree v ≤ D.parallelOrbit c₀ k v then (1 : ℤ) else 0) *
            (D.outDegree v : ℤ) := by
      split_ifs <;> ring
    rw [hstep]
    ring

/-- Integer evolution identity over `k` steps of `D.parallelPeriodicOrbit` in terms of
`D.parallelFireCountWindow`. -/
theorem parallelPeriodicOrbit_coe_eq [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (k : ℕ) (v : V) :
    (D.parallelPeriodicOrbit c₀ k v : ℤ) =
      (D.parallelPeriodicOrbit c₀ 0 v : ℤ) -
        (D.parallelFireCountWindow c₀ k v : ℤ) * (D.outDegree v : ℤ) +
        ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
          (D.parallelFireCountWindow c₀ k u : ℤ) := by
  have horb : ∀ t : ℕ,
      D.parallelPeriodicOrbit c₀ t =
        D.parallelOrbit (D.parallelPeriodicOrbit c₀ 0) t := by
    intro t
    rw [parallelPeriodicOrbit_def, parallelPeriodicOrbit_zero, D.parallelOrbit_add]
  have h1 := D.parallelOrbit_coe_eq (D.parallelPeriodicOrbit c₀ 0) k v
  rw [← horb k] at h1
  have hfc : ∀ w : V,
      (D.parallelFireCountWindow c₀ k w : ℤ) =
        ∑ t ∈ Finset.range k,
          if D.outDegree w ≤ D.parallelOrbit (D.parallelPeriodicOrbit c₀ 0) t w then
            (1 : ℤ) else 0 := by
    intro w
    rw [parallelFireCountWindow_def]
    push_cast
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← horb t]
  simp only [hfc]
  exact h1

/-- **Periodic chip-flow balance**: over one full period, chips lost by `v` equal chips received
from its in-neighbors. -/
theorem parallelFireCount_mul_outDegree_eq_sum_inNeighbors [Fintype V] (D : Digraph V)
    (c₀ : V → ℕ) (v : V) :
    D.parallelFireCount c₀ v * D.outDegree v =
      ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
        D.parallelFireCount c₀ u := by
  have h := D.parallelPeriodicOrbit_coe_eq c₀ (D.parallelPeriod c₀) v
  have hper := D.parallelPeriodicOrbit_add_parallelPeriod c₀ 0
  rw [zero_add] at hper
  rw [hper] at h
  simp only [← D.parallelFireCount_def] at h
  have hint : (D.parallelFireCount c₀ v : ℤ) * (D.outDegree v : ℤ) =
      ∑ u ∈ @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ,
        (D.parallelFireCount c₀ u : ℤ) := by
    linarith
  exact_mod_cast hint

/-- Minimum parallel firing period among all initial configurations on `D` with total chip sum at
least `c`. -/
@[nolint unusedArguments]
noncomputable def convergentPeriod [Fintype V] [Nonempty V] (D : Digraph V) (c : ℕ) : ℕ :=
  sInf {T : ℕ | ∃ c₀ : V → ℕ, c ≤ ∑ v : V, c₀ v ∧ D.parallelPeriod c₀ = T}

/-- Definitional unfolding of `Digraph.convergentPeriod`. -/
theorem convergentPeriod_def [Fintype V] [Nonempty V] (D : Digraph V) (c : ℕ) :
    D.convergentPeriod c =
      sInf {T : ℕ | ∃ c₀ : V → ℕ, c ≤ ∑ v : V, c₀ v ∧ D.parallelPeriod c₀ = T} := by
  rfl

private lemma convergentPeriod_set_nonempty [Fintype V] [Nonempty V] (D : Digraph V) (c : ℕ) :
    {T : ℕ | ∃ c₀ : V → ℕ, c ≤ ∑ v : V, c₀ v ∧ D.parallelPeriod c₀ = T}.Nonempty := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c₀ : V → ℕ := fun v ↦ if v = v₀ then c else 0
  have hsum : ∑ v : V, c₀ v = c := by simp [c₀]
  exact ⟨D.parallelPeriod c₀, c₀, hsum.ge, rfl⟩

/-- There exists an initial configuration with at least `c` chips achieving
`D.convergentPeriod c`. -/
theorem exists_convergentPeriod_witness [Fintype V] [Nonempty V] (D : Digraph V) (c : ℕ) :
    ∃ c₀ : V → ℕ, c ≤ ∑ v : V, c₀ v ∧ D.parallelPeriod c₀ = D.convergentPeriod c :=
  Nat.sInf_mem (D.convergentPeriod_set_nonempty c)

/-- The convergent period is always strictly positive. -/
theorem convergentPeriod_pos [Fintype V] [Nonempty V] (D : Digraph V) (c : ℕ) :
    0 < D.convergentPeriod c := by
  obtain ⟨c₀, -, hc₀⟩ := D.exists_convergentPeriod_witness c
  rw [← hc₀]
  exact D.parallelPeriod_pos c₀

/-- Any configuration with at least `c` chips has period at least `D.convergentPeriod c`. -/
theorem convergentPeriod_le [Fintype V] [Nonempty V] {D : Digraph V} {c : ℕ} {c₀ : V → ℕ}
    (hc : c ≤ ∑ v : V, c₀ v) :
    D.convergentPeriod c ≤ D.parallelPeriod c₀ :=
  Nat.sInf_le ⟨c₀, hc, rfl⟩

/-- `D.convergentPeriod` is monotone in the minimum total chip threshold `c`. -/
theorem convergentPeriod_mono [Fintype V] [Nonempty V] (D : Digraph V) {c₁ c₂ : ℕ}
    (hle : c₁ ≤ c₂) :
    D.convergentPeriod c₁ ≤ D.convergentPeriod c₂ := by
  obtain ⟨c₀, hc₀, hT⟩ := D.exists_convergentPeriod_witness c₂
  exact hT ▸ D.convergentPeriod_le (hle.trans hc₀)

end FireCount

/-! ### 5. Digraph Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*}

/-- Digraph isomorphisms intertwine `parallelStep` via pullback along `φ`. -/
theorem Iso.parallelStep_comp [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c : W → ℕ) :
    D.parallelStep (c ∘ φ) = E.parallelStep c ∘ φ := by
  classical
  ext v
  simp only [Function.comp_apply, parallelStep_apply, φ.outDegree_eq v]
  congr 1
  simp_rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (φ.toEquiv.sum_comp fun x ↦
    if E.Adj x (φ v) then if E.outDegree x ≤ c x then 1 else 0 else 0)
  simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff, φ.outDegree_eq u]

/-- Digraph isomorphisms intertwine `parallelOrbit` via pullback along `φ`. -/
theorem Iso.parallelOrbit_comp [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c₀ : W → ℕ) (t : ℕ) :
    D.parallelOrbit (c₀ ∘ φ) t = E.parallelOrbit c₀ t ∘ φ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [D.parallelOrbit_succ, ih, φ.parallelStep_comp, E.parallelOrbit_succ]

private lemma Iso.parallelOrbit_add_eq_iff [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (c₀ : W → ℕ) (t T : ℕ) :
    D.parallelOrbit (c₀ ∘ φ) (t + T) = D.parallelOrbit (c₀ ∘ φ) t ↔
      E.parallelOrbit c₀ (t + T) = E.parallelOrbit c₀ t := by
  rw [φ.parallelOrbit_comp, φ.parallelOrbit_comp]
  exact ⟨fun h ↦ funext fun w ↦ by simpa using congrFun h (φ.symm w),
    fun h ↦ congrArg (· ∘ φ) h⟩

/-- Digraph isomorphisms preserve `parallelPreperiod` under pullback. -/
theorem Iso.parallelPreperiod_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c₀ : W → ℕ) :
    D.parallelPreperiod (c₀ ∘ φ) = E.parallelPreperiod c₀ := by
  simp only [parallelPreperiod_def, φ.parallelOrbit_add_eq_iff]

/-- Digraph isomorphisms preserve `parallelPeriod` under pullback. -/
theorem Iso.parallelPeriod_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c₀ : W → ℕ) :
    D.parallelPeriod (c₀ ∘ φ) = E.parallelPeriod c₀ := by
  simp only [parallelPeriod_def, φ.parallelPreperiod_eq, φ.parallelOrbit_add_eq_iff]

/-- Digraph isomorphisms intertwine `parallelPeriodicOrbit` via pullback along `φ`. -/
theorem Iso.parallelPeriodicOrbit_comp [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c₀ : W → ℕ) (t : ℕ) :
    D.parallelPeriodicOrbit (c₀ ∘ φ) t = E.parallelPeriodicOrbit c₀ t ∘ φ := by
  rw [parallelPeriodicOrbit_def, φ.parallelPreperiod_eq, φ.parallelOrbit_comp,
    E.parallelPeriodicOrbit_def]

/-- Digraph isomorphisms preserve and reflect `parallelFire`. -/
theorem Iso.parallelFire_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c₀ : W → ℕ) (t : ℕ) (v : V) :
    D.parallelFire (c₀ ∘ φ) t v ↔ E.parallelFire c₀ t (φ v) := by
  simp only [Digraph.parallelFire_iff, φ.outDegree_eq v, φ.parallelPeriodicOrbit_comp,
    Function.comp_apply]

/-- Digraph isomorphisms preserve `parallelFireCountWindow`. -/
theorem Iso.parallelFireCountWindow_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c₀ : W → ℕ) (k : ℕ) (v : V) :
    D.parallelFireCountWindow (c₀ ∘ φ) k v = E.parallelFireCountWindow c₀ k (φ v) := by
  simp only [parallelFireCountWindow_def, φ.outDegree_eq v, φ.parallelPeriodicOrbit_comp,
    Function.comp_apply]

/-- Digraph isomorphisms preserve `parallelFireCount`. -/
theorem Iso.parallelFireCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (c₀ : W → ℕ) (v : V) :
    D.parallelFireCount (c₀ ∘ φ) v = E.parallelFireCount c₀ (φ v) := by
  rw [parallelFireCount_def, φ.parallelPeriod_eq, φ.parallelFireCountWindow_eq,
    E.parallelFireCount_def]

/-- Digraph isomorphisms preserve `convergentPeriod`. -/
theorem Iso.convergentPeriod_eq [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (c : ℕ) :
    D.convergentPeriod c = E.convergentPeriod c := by
  have hset :
      {T : ℕ | ∃ c₀ : V → ℕ, c ≤ ∑ v : V, c₀ v ∧ D.parallelPeriod c₀ = T} =
        {T : ℕ | ∃ c₀ : W → ℕ, c ≤ ∑ w : W, c₀ w ∧ E.parallelPeriod c₀ = T} := by
    ext T
    constructor
    · rintro ⟨c₀, hc₀, rfl⟩
      refine ⟨c₀ ∘ φ.symm, ?_, ?_⟩
      · have hsum : ∑ w : W, (c₀ ∘ φ.symm) w = ∑ v : V, c₀ v :=
          φ.symm.toEquiv.sum_comp c₀
        exact hsum ▸ hc₀
      · have hcomp : (c₀ ∘ φ.symm) ∘ φ = c₀ := by ext v; simp
        rw [← φ.parallelPeriod_eq (c₀ ∘ φ.symm), hcomp]
    · rintro ⟨c₀, hc₀, rfl⟩
      refine ⟨c₀ ∘ φ, ?_, φ.parallelPeriod_eq c₀⟩
      have hsum : ∑ v : V, (c₀ ∘ φ) v = ∑ w : W, c₀ w := φ.toEquiv.sum_comp c₀
      exact hsum ▸ hc₀
  rw [convergentPeriod_def, convergentPeriod_def, hset]

end IsoInvariance

/-! ### 6. Non-Sink Inactivity, Acyclicity, and Orientation Bridge -/

section PrisnerAndAcyclicity

variable {V : Type*}

private lemma parallelFireCount_pos_of_adj [Fintype V] {D : Digraph V} {c₀ : V → ℕ}
    {x y : V} (hx : 0 < D.parallelFireCount c₀ x) (hxy : D.Adj x y) :
    0 < D.parallelFireCount c₀ y := by
  classical
  have hbal := D.parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀ y
  have hle : D.parallelFireCount c₀ x ≤ ∑ u with D.Adj u y, D.parallelFireCount c₀ u :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  have hmul : 0 < D.parallelFireCount c₀ y * D.outDegree y := hbal ▸ hx.trans_le hle
  exact Nat.pos_of_mul_pos_right hmul

private lemma parallelFireCount_pos_of_reflTransGen [Fintype V] {D : Digraph V} {c₀ : V → ℕ}
    {x y : V} (hx : 0 < D.parallelFireCount c₀ x) (hxy : ReflTransGen D.Adj x y) :
    0 < D.parallelFireCount c₀ y := by
  induction hxy with
  | refl => exact hx
  | tail _ hadj ih => exact parallelFireCount_pos_of_adj ih hadj

/-- **Prisner (1994), Proposition 2.2**: every vertex whose strongly connected component is not
a sink has periodic firing count `0`. -/
theorem parallelFireCount_eq_zero_of_not_isSink [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {v : V} (hv : ¬ (D.toSCC v).IsSink) :
    D.parallelFireCount c₀ v = 0 := by
  classical
  by_contra hne
  let f : V → ℕ := D.parallelFireCount c₀
  let S : Set D.SCC := {C : D.SCC | ¬ C.IsSink ∧ ∃ x ∈ C.carrier, 0 < f x}
  have hS : S.Nonempty := ⟨D.toSCC v, hv, v, rfl, Nat.pos_of_ne_zero hne⟩
  have hfinSCC : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  have htrans : IsTrans D.SCC (· < ·) := ⟨fun _ _ _ ↦ lt_trans⟩
  have hirrefl : @Std.Irrefl D.SCC (· < ·) := ⟨lt_irrefl⟩
  obtain ⟨C, ⟨hC_ns, x, hxC, hfx⟩, hC_min⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (· < ·)).has_min S hS
  have hposC : ∀ u ∈ C.carrier, 0 < f u :=
    fun u hu ↦ parallelFireCount_pos_of_reflTransGen hfx (SCC.reflTransGen_of_mem_carrier hxC hu)
  have hzero_pred : ∀ u : V, u ∉ C.carrier → ∀ w ∈ C.carrier, D.Adj u w → f u = 0 := by
    intro u hu w hw huw
    have hle : D.toSCC u ≤ C := (hw ▸ toSCC_le_of_adj huw)
    have hlt : D.toSCC u < C := lt_of_le_of_ne hle hu
    have hns_u : ¬ (D.toSCC u).IsSink := fun hs ↦ hlt.ne (hs.eq_of_le hlt.le).symm
    by_contra hfu
    exact hC_min (D.toSCC u) ⟨hns_u, u, rfl, Nat.pos_of_ne_zero hfu⟩ hlt
  have hsum_eq : ∑ w ∈ C.finset, f w * D.outDegree w =
      ∑ w ∈ C.finset, ∑ u ∈ C.finset, (if D.Adj u w then f u else 0) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [D.parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀ w, Finset.sum_filter,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C.finset)]
    have hnot : ∑ u ∈ Finset.univ.filter (· ∉ C.finset), (if D.Adj u w then f u else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu' : u ∉ C.carrier := by simpa [SCC.mem_finset] using hu
      split_ifs with huw
      · exact hzero_pred u hu' w (SCC.mem_finset.mp hw) huw
      · rfl
    rw [hnot, add_zero]
    congr 1
    ext u
    simp
  have hlhs : ∑ w ∈ C.finset, f w * D.outDegree w =
      (∑ u ∈ C.finset, ∑ w ∈ C.finset, (if D.Adj u w then f u else 0)) +
        ∑ u ∈ C.finset, ∑ w ∈ Finset.univ.filter (· ∉ C.finset),
          (if D.Adj u w then f u else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdeg : D.outDegree u =
        (∑ w ∈ C.finset, if D.Adj u w then 1 else 0) +
          ∑ w ∈ Finset.univ.filter (· ∉ C.finset), if D.Adj u w then 1 else 0 := by
      have hfil : Finset.univ.filter (· ∈ C.finset) = C.finset := by ext w; simp
      rw [D.outDegree_eq_card_filter, Finset.card_filter,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C.finset), hfil]
    rw [hdeg, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
  have hrhs : (∑ w ∈ C.finset, ∑ u ∈ C.finset, (if D.Adj u w then f u else 0)) =
      ∑ u ∈ C.finset, ∑ w ∈ C.finset, (if D.Adj u w then f u else 0) := Finset.sum_comm
  have hout_zero : ∑ u ∈ C.finset, ∑ w ∈ Finset.univ.filter (· ∉ C.finset),
      (if D.Adj u w then f u else 0) = 0 := by
    omega
  rw [SCC.isSink_iff_forall_adj] at hC_ns
  push Not at hC_ns
  obtain ⟨u, hu, w, huw, hw⟩ := hC_ns
  have hu_fin : u ∈ C.finset := SCC.mem_finset.mpr hu
  have hw_fin : w ∈ Finset.univ.filter (· ∉ C.finset) := by simpa [SCC.mem_finset] using hw
  have hterm : (if D.Adj u w then f u else 0) = 0 :=
    Finset.sum_eq_zero_iff.mp
      (Finset.sum_eq_zero_iff.mp hout_zero u hu_fin) w hw_fin
  simp only [huw, ↓reduceIte] at hterm
  exact (hposC u hu).ne' hterm

/-- Every vertex whose strongly connected component is not a sink never fires at any step in the
periodic regime. -/
theorem parallelFire_false_of_not_isSink [Fintype V] (D : Digraph V) (c₀ : V → ℕ)
    {v : V} (hv : ¬ (D.toSCC v).IsSink) (t : ℕ) :
    ¬ D.parallelFire c₀ t v :=
  (D.parallelFireCount_eq_zero_iff c₀ v).mp (D.parallelFireCount_eq_zero_of_not_isSink c₀ hv) t

/-- **Prisner (1994), Corollary 2.3**: every parallel chip-firing orbit on a finite acyclic digraph
stabilizes to period `1`. -/
theorem IsAcyclic.parallelPeriod_eq_one [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    (c₀ : V → ℕ) :
    D.parallelPeriod c₀ = 1 := by
  classical
  have hout_zero : ∀ u : V, (D.toSCC u).IsSink → D.outDegree u = 0 := by
    intro u hs
    rw [D.outDegree_eq_zero_iff]
    intro w huw
    have hw : w ∈ (D.toSCC u).carrier := hs.mem_carrier_of_adj rfl huw
    have hwu : ReflTransGen D.Adj w u := (toSCC_eq_iff.mp hw).1
    exact hD.not_transGen_self u (TransGen.head' huw hwu)
  have hno_fire : ∀ u w : V, D.Adj u w → ¬ (D.outDegree u ≤ D.parallelPeriodicOrbit c₀ 0 u) := by
    intro u w huw
    have hns : ¬ (D.toSCC u).IsSink := by
      intro hs
      have hz := hout_zero u hs
      rw [D.outDegree_eq_zero_iff] at hz
      exact hz w huw
    simpa [parallelFire_iff] using D.parallelFire_false_of_not_isSink c₀ hns 0
  rw [D.parallelPeriod_eq_one_iff_step_eq]
  funext v
  rw [D.parallelStep_apply]
  have hsum : ∑ u with D.Adj u v,
      (if D.outDegree u ≤ D.parallelPeriodicOrbit c₀ 0 u then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huv : D.Adj u v := (Finset.mem_filter.mp hu).2
    simp [hno_fire u v huv]
  rw [hsum, add_zero]
  by_cases hvs : (D.toSCC v).IsSink
  · simp [hout_zero v hvs]
  · have hnf : ¬ D.outDegree v ≤ D.parallelPeriodicOrbit c₀ 0 v := by
      simpa [parallelFire_iff] using D.parallelFire_false_of_not_isSink c₀ hvs 0
    simp [hnf]

private def arrowWalkToSimpleGraphWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) : ∀ {x y : V}, TauCeti.ArrowWalk D.AdjHom x y → G.Walk x y
  | _, _, .nil _ => .nil
  | _, _, .cons p e => (arrowWalkToSimpleGraphWalk hDG p).concat (hDG.adj_of_adj e.down)

private lemma support_arrowWalkToSimpleGraphWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) {x y : V} (p : TauCeti.ArrowWalk D.AdjHom x y) :
    (arrowWalkToSimpleGraphWalk hDG p).support = p.vertices := by
  induction p with
  | nil => simp [arrowWalkToSimpleGraphWalk]
  | cons p e ih =>
    simp only [arrowWalkToSimpleGraphWalk, SimpleGraph.Walk.support_concat, ih,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

private lemma length_arrowWalkToSimpleGraphWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) {x y : V} (p : TauCeti.ArrowWalk D.AdjHom x y) :
    (arrowWalkToSimpleGraphWalk hDG p).length = p.length := by
  induction p with
  | nil => simp [arrowWalkToSimpleGraphWalk]
  | cons p e ih =>
    simp only [arrowWalkToSimpleGraphWalk, SimpleGraph.Walk.length_concat, ih, Quiver.Path.length]

private lemma three_le_length_isCycle_of_isOriented {D : Digraph V} (hD : D.IsOriented)
    {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    3 ≤ c.length := by
  have hpos := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  cases c with
  | nil => simp at hpos
  | @cons u _ p e =>
    cases p with
    | nil => exact (hD.isLoopless v e.down).elim
    | @cons w _ q e' =>
      cases q with
      | nil => exact (hD.not_adj_symm e'.down e.down).elim
      | cons _ _ =>
        dsimp [TauCeti.ArrowWalk.length]
        omega

/-- Every orientation of an acyclic simple graph (forest) is an acyclic digraph. -/
theorem IsOrientationOf.isAcyclic_of_simpleGraph_isAcyclic {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) (hG : G.IsAcyclic) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  let w : G.Walk v v := arrowWalkToSimpleGraphWalk hDG c
  have hlen : 3 ≤ w.length := by
    rw [length_arrowWalkToSimpleGraphWalk]
    exact three_le_length_isCycle_of_isOriented hDG.isOriented hc
  have hnot_nil : ¬ w.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have htail_nodup : w.tail.support.Nodup := by
    rw [SimpleGraph.Walk.support_tail_of_not_nil w hnot_nil, support_arrowWalkToSimpleGraphWalk]
    exact ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2
  have hcyc : w.IsCycle :=
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨(SimpleGraph.Walk.isPath_def w.tail).mpr htail_nodup, hlen⟩
  exact hG w hcyc

end PrisnerAndAcyclicity

end Digraph

/-! ### 7. Simple-Graph Specialization and Laplacian Kernel Criterion -/

namespace SimpleGraph

section ParallelSimpleGraph

variable {V : Type*}

/-- One synchronous parallel chip-firing step on a finite simple graph `G`, defined via its
bidirected digraph `G.toDigraph`. -/
noncomputable def parallelStep [Fintype V] (G : SimpleGraph V) (c : V → ℕ) : V → ℕ :=
  G.toDigraph.parallelStep c

/-- Definitional unfolding of `SimpleGraph.parallelStep`. -/
theorem parallelStep_def [Fintype V] (G : SimpleGraph V) (c : V → ℕ) :
    G.parallelStep c = G.toDigraph.parallelStep c := by
  rfl

/-- Coordinatewise unfolding of `SimpleGraph.parallelStep` to `G.toDigraph`. -/
@[simp]
theorem parallelStep_apply [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (v : V) :
    G.parallelStep c v = G.toDigraph.parallelStep c v := by
  rfl

/-- Synchronous parallel chip-firing orbit on a finite simple graph `G`. -/
noncomputable def parallelOrbit [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) : V → ℕ :=
  G.toDigraph.parallelOrbit c₀ t

/-- Definitional unfolding of `SimpleGraph.parallelOrbit`. -/
theorem parallelOrbit_def [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) :
    G.parallelOrbit c₀ t = G.toDigraph.parallelOrbit c₀ t := by
  rfl

/-- Coordinatewise unfolding of `SimpleGraph.parallelOrbit` to `G.toDigraph`. -/
@[simp]
theorem parallelOrbit_apply [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) :
    G.parallelOrbit c₀ t v = G.toDigraph.parallelOrbit c₀ t v := by
  rfl

/-- Minimal preperiod of `G.parallelOrbit c₀`. -/
noncomputable def parallelPreperiod [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) : ℕ :=
  G.toDigraph.parallelPreperiod c₀

/-- Definitional unfolding of `SimpleGraph.parallelPreperiod`. -/
theorem parallelPreperiod_def [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) :
    G.parallelPreperiod c₀ = G.toDigraph.parallelPreperiod c₀ := by
  rfl

/-- Simplification of `SimpleGraph.parallelPreperiod` to `G.toDigraph`. -/
@[simp]
theorem parallelPreperiod_eq_toDigraph [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) :
    G.parallelPreperiod c₀ = G.toDigraph.parallelPreperiod c₀ := by
  rfl

/-- Minimal positive period of `G.parallelOrbit c₀`. -/
noncomputable def parallelPeriod [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) : ℕ :=
  G.toDigraph.parallelPeriod c₀

/-- Definitional unfolding of `SimpleGraph.parallelPeriod`. -/
theorem parallelPeriod_def [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) :
    G.parallelPeriod c₀ = G.toDigraph.parallelPeriod c₀ := by
  rfl

/-- Simplification of `SimpleGraph.parallelPeriod` to `G.toDigraph`. -/
@[simp]
theorem parallelPeriod_eq_toDigraph [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) :
    G.parallelPeriod c₀ = G.toDigraph.parallelPeriod c₀ := by
  rfl

/-- Periodic-regime orbit of `G.parallelOrbit c₀`. -/
noncomputable def parallelPeriodicOrbit [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) :
    V → ℕ :=
  G.toDigraph.parallelPeriodicOrbit c₀ t

/-- Definitional unfolding of `SimpleGraph.parallelPeriodicOrbit`. -/
theorem parallelPeriodicOrbit_def [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) :
    G.parallelPeriodicOrbit c₀ t = G.toDigraph.parallelPeriodicOrbit c₀ t := by
  rfl

/-- Coordinatewise unfolding of `SimpleGraph.parallelPeriodicOrbit` to `G.toDigraph`. -/
@[simp]
theorem parallelPeriodicOrbit_apply [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ)
    (t : ℕ) (v : V) :
    G.parallelPeriodicOrbit c₀ t v = G.toDigraph.parallelPeriodicOrbit c₀ t v := by
  rfl

/-- Firing predicate in the periodic regime of `G.parallelOrbit c₀`. -/
def parallelFire [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) : Prop :=
  G.toDigraph.parallelFire c₀ t v

/-- Definitional unfolding of `SimpleGraph.parallelFire`. -/
theorem parallelFire_def [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) :
    G.parallelFire c₀ t v = G.toDigraph.parallelFire c₀ t v := by
  rfl

/-- Characterization of `SimpleGraph.parallelFire`. -/
@[simp]
theorem parallelFire_iff [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (t : ℕ) (v : V) :
    G.parallelFire c₀ t v ↔ G.toDigraph.outDegree v ≤ G.toDigraph.parallelPeriodicOrbit c₀ t v := by
  rw [parallelFire_def, Digraph.parallelFire_iff]

/-- Number of firings of `v` in the first `k` steps of the periodic regime on `G`. -/
noncomputable def parallelFireCountWindow [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ)
    (k : ℕ) (v : V) : ℕ :=
  G.toDigraph.parallelFireCountWindow c₀ k v

/-- Definitional unfolding of `SimpleGraph.parallelFireCountWindow`. -/
theorem parallelFireCountWindow_def [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ)
    (k : ℕ) (v : V) :
    G.parallelFireCountWindow c₀ k v = G.toDigraph.parallelFireCountWindow c₀ k v := by
  rfl

/-- Simplification of `SimpleGraph.parallelFireCountWindow` to `G.toDigraph`. -/
@[simp]
theorem parallelFireCountWindow_eq_toDigraph [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ)
    (k : ℕ) (v : V) :
    G.parallelFireCountWindow c₀ k v = G.toDigraph.parallelFireCountWindow c₀ k v := by
  rfl

/-- Number of firings of `v` in one full period of `G.parallelOrbit c₀`. -/
noncomputable def parallelFireCount [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (v : V) : ℕ :=
  G.toDigraph.parallelFireCount c₀ v

/-- Definitional unfolding of `SimpleGraph.parallelFireCount`. -/
theorem parallelFireCount_def [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (v : V) :
    G.parallelFireCount c₀ v = G.toDigraph.parallelFireCount c₀ v := by
  rfl

/-- Simplification of `SimpleGraph.parallelFireCount` to `G.toDigraph`. -/
@[simp]
theorem parallelFireCount_eq_toDigraph [Fintype V] (G : SimpleGraph V) (c₀ : V → ℕ) (v : V) :
    G.parallelFireCount c₀ v = G.toDigraph.parallelFireCount c₀ v := by
  rfl

/-- Outdegree in `G.toDigraph` coincides with the simple-graph degree `G.degree v`. -/
theorem toDigraph_outDegree_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    G.toDigraph.outDegree v = G.degree v := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

private lemma coe_parallelOrbit_eq_chipFire [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c₀ : V → ℕ) (k : ℕ) :
    (fun v ↦ (G.parallelOrbit c₀ k v : ℤ)) =
      G.chipFire (fun v ↦ (c₀ v : ℤ))
        (fun v ↦ ((∑ t ∈ Finset.range k,
          if G.toDigraph.outDegree v ≤ G.parallelOrbit c₀ t v then 1 else 0 : ℕ) : ℤ)) := by
  classical
  ext v
  rw [parallelOrbit_apply, G.toDigraph.parallelOrbit_coe_eq c₀ k v, G.chipFire_apply]
  have hself :
      ((∑ t ∈ Finset.range k,
          if G.toDigraph.outDegree v ≤ G.toDigraph.parallelOrbit c₀ t v then (1 : ℤ) else 0) *
        (G.toDigraph.outDegree v : ℤ)) =
      (G.degree v : ℤ) *
        ((∑ t ∈ Finset.range k,
          if G.toDigraph.outDegree v ≤ G.parallelOrbit c₀ t v then 1 else 0 : ℕ) : ℤ) := by
    rw [mul_comm, G.toDigraph_outDegree_eq_degree v]
    congr 1
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, parallelOrbit_apply]
  have hnb :
      (∑ u with G.toDigraph.Adj u v, ∑ t ∈ Finset.range k,
          if G.toDigraph.outDegree u ≤ G.toDigraph.parallelOrbit c₀ t u then (1 : ℤ) else 0) =
        ∑ u ∈ G.neighborFinset v,
          ((∑ t ∈ Finset.range k,
            if G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ t u then 1 else 0 : ℕ) : ℤ) := by
    have hfil : G.neighborFinset v = Finset.univ.filter (· ∈ G.neighborFinset v) := by
      ext u; simp
    rw [Finset.sum_filter, hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huv : G.Adj u v
    · have hvu : G.Adj v u := huv.symm
      simp only [toDigraph_adj, huv, ↓reduceIte, mem_neighborFinset, hvu, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, parallelOrbit_apply]
    · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
      simp [huv, hvu]
  rw [hself, hnb]

private lemma parallelPeriodicOrbit_eq_parallelOrbit_zero [Fintype V] (G : SimpleGraph V)
    (c₀ : V → ℕ) (t : ℕ) :
    G.parallelPeriodicOrbit c₀ t = G.parallelOrbit (G.parallelPeriodicOrbit c₀ 0) t := by
  ext v
  rw [parallelPeriodicOrbit_apply, parallelOrbit_apply]
  change G.toDigraph.parallelPeriodicOrbit c₀ t v =
    G.toDigraph.parallelOrbit (G.toDigraph.parallelPeriodicOrbit c₀ 0) t v
  rw [Digraph.parallelPeriodicOrbit_def, Digraph.parallelPeriodicOrbit_zero,
    Digraph.parallelOrbit_add]

private lemma parallelFireCountWindow_eq_sum_zero [Fintype V] (G : SimpleGraph V)
    (c₀ : V → ℕ) (k : ℕ) (u : V) :
    G.parallelFireCountWindow c₀ k u =
      ∑ t ∈ Finset.range k,
        if G.toDigraph.outDegree u ≤ G.parallelOrbit (G.parallelPeriodicOrbit c₀ 0) t u then 1
        else 0 := by
  rw [parallelFireCountWindow_eq_toDigraph, Digraph.parallelFireCountWindow_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← G.parallelPeriodicOrbit_eq_parallelOrbit_zero c₀ t, parallelPeriodicOrbit_apply]

/-- Coercing `G.parallelPeriodicOrbit c₀ k` to `ℤ` coincides with the graph Laplacian firing
action `G.chipFire` along `G.parallelFireCountWindow c₀ k`. -/
theorem coe_parallelPeriodicOrbit_eq_chipFire [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c₀ : V → ℕ) (k : ℕ) :
    (fun v ↦ (G.parallelPeriodicOrbit c₀ k v : ℤ)) =
      G.chipFire (fun v ↦ (G.parallelPeriodicOrbit c₀ 0 v : ℤ))
        (fun v ↦ (G.parallelFireCountWindow c₀ k v : ℤ)) := by
  simp_rw [G.parallelPeriodicOrbit_eq_parallelOrbit_zero c₀ k,
    G.parallelFireCountWindow_eq_sum_zero c₀ k]
  exact G.coe_parallelOrbit_eq_chipFire (G.parallelPeriodicOrbit c₀ 0) k

/-- On a connected simple graph, `G.parallelOrbit c₀ k = c₀` iff every vertex fires the exact
same number of times during rounds `0, …, k - 1`. -/
theorem parallelOrbit_eq_iff_const_fireCount_of_zero [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (c₀ : V → ℕ) (k : ℕ) :
    G.parallelOrbit c₀ k = c₀ ↔
      ∀ u v : V,
        (∑ t ∈ Finset.range k,
          if G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ t u then 1 else 0) =
          ∑ t ∈ Finset.range k,
            if G.toDigraph.outDegree v ≤ G.parallelOrbit c₀ t v then 1 else 0 := by
  classical
  let w : V → ℕ := fun u ↦
    ∑ t ∈ Finset.range k, if G.toDigraph.outDegree u ≤ G.parallelOrbit c₀ t u then 1 else 0
  have hcoe : G.parallelOrbit c₀ k = c₀ ↔
      (fun v ↦ (G.parallelOrbit c₀ k v : ℤ)) = (fun v ↦ (c₀ v : ℤ)) :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun v ↦ by exact_mod_cast congrFun h v⟩
  rw [hcoe, G.coe_parallelOrbit_eq_chipFire c₀ k]
  conv_lhs =>
    rhs
    rw [← G.chipFire_zero (fun v ↦ (c₀ v : ℤ))]
  rw [hG.chipFire_eq_iff]
  simp only [zero_add]
  constructor
  · rintro ⟨c, hc⟩ u v
    exact_mod_cast (congrFun hc u).trans (congrFun hc v).symm
  · intro hall
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨(w v₀ : ℤ), funext fun u ↦ by exact_mod_cast hall u v₀⟩

/-- On a connected simple graph, `G.parallelPeriodicOrbit c₀ k = G.parallelPeriodicOrbit c₀ 0`
iff all vertices have the same periodic window firing count `G.parallelFireCountWindow c₀ k`. -/
theorem Connected.parallelPeriodicOrbit_eq_iff_const_fireCountWindow [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (c₀ : V → ℕ) (k : ℕ) :
    G.parallelPeriodicOrbit c₀ k = G.parallelPeriodicOrbit c₀ 0 ↔
      ∀ u v : V, G.parallelFireCountWindow c₀ k u = G.parallelFireCountWindow c₀ k v := by
  rw [G.parallelPeriodicOrbit_eq_parallelOrbit_zero c₀ k]
  simp_rw [G.parallelFireCountWindow_eq_sum_zero c₀ k]
  exact G.parallelOrbit_eq_iff_const_fireCount_of_zero hG (G.parallelPeriodicOrbit c₀ 0) k

end ParallelSimpleGraph

end SimpleGraph

/-! ### 8. Concrete Finite-Digraph Witnesses -/

namespace Digraph

section Witnesses

private lemma outDegree_cycleFinThree (v : Fin 3) : cycleFinThree.outDegree v = 1 := by
  classical
  rw [outDegree_eq_card_filter, Finset.card_eq_one]
  fin_cases v
  · exact ⟨1, by ext w; fin_cases w <;> simp⟩
  · exact ⟨2, by ext w; fin_cases w <;> simp⟩
  · exact ⟨0, by ext w; fin_cases w <;> simp⟩

private lemma parallelStep_cycleFinThree (c : Fin 3 → ℕ) :
    cycleFinThree.parallelStep c =
      ![(if 1 ≤ c 0 then c 0 - 1 else c 0) + (if 1 ≤ c 2 then 1 else 0),
        (if 1 ≤ c 1 then c 1 - 1 else c 1) + (if 1 ≤ c 0 then 1 else 0),
        (if 1 ≤ c 2 then c 2 - 1 else c 2) + (if 1 ≤ c 1 then 1 else 0)] := by
  classical
  ext v
  rw [parallelStep_apply, outDegree_cycleFinThree v, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases v <;> simp [outDegree_cycleFinThree]

/-- On the directed 3-cycle `cycleFinThree`, the initial configuration `![1, 0, 0]` enters
immediately (`parallelPreperiod = 0`) into a rotating cycle of minimal period `3`. -/
theorem cycleFinThree_parallelPeriod_one_zero_zero :
    cycleFinThree.parallelPreperiod ![1, 0, 0] = 0 ∧
      cycleFinThree.parallelPeriod ![1, 0, 0] = 3 := by
  have h1 : cycleFinThree.parallelOrbit ![1, 0, 0] 1 = ![0, 1, 0] := by
    rw [parallelOrbit_succ, parallelOrbit_zero, parallelStep_cycleFinThree]
    ext v; fin_cases v <;> simp
  have h2 : cycleFinThree.parallelOrbit ![1, 0, 0] 2 = ![0, 0, 1] := by
    rw [parallelOrbit_succ, h1, parallelStep_cycleFinThree]
    ext v; fin_cases v <;> simp
  have h3 : cycleFinThree.parallelOrbit ![1, 0, 0] 3 = ![1, 0, 0] := by
    rw [parallelOrbit_succ, h2, parallelStep_cycleFinThree]
    ext v; fin_cases v <;> simp
  have hper : ∀ t ≥ 0,
      cycleFinThree.parallelOrbit ![1, 0, 0] (t + 3) =
        cycleFinThree.parallelOrbit ![1, 0, 0] t := by
    intro t _; rw [Nat.add_comm t 3, parallelOrbit_add, h3]
  refine ⟨Nat.eq_zero_of_le_zero (parallelPreperiod_le_of_periodic (by omega) hper), ?_⟩
  refine parallelPeriod_eq_of_periodic (by omega) hper fun T' hT' hper' ↦ ?_
  by_contra hlt
  have h0 := hper' 0 (Nat.le_refl 0)
  rw [zero_add, parallelOrbit_zero] at h0
  interval_cases T'
  · have := congrFun (h1.symm.trans h0) 0; simp at this
  · have := congrFun (h2.symm.trans h0) 0; simp at this

/-- On `cycleFinThree`, the balanced configuration `![1, 1, 1]` is a fixed point of
`parallelStep`, giving preperiod `0` and minimal period `1`. -/
theorem cycleFinThree_parallelPeriod_one_one_one :
    cycleFinThree.parallelPreperiod ![1, 1, 1] = 0 ∧
      cycleFinThree.parallelPeriod ![1, 1, 1] = 1 := by
  have hfix : cycleFinThree.parallelStep ![1, 1, 1] = ![1, 1, 1] := by
    rw [parallelStep_cycleFinThree]; ext v; fin_cases v <;> simp
  have horb : ∀ t : ℕ, cycleFinThree.parallelOrbit ![1, 1, 1] t = ![1, 1, 1] := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [parallelOrbit_succ, ih, hfix]
  have hper : ∀ t ≥ 0,
      cycleFinThree.parallelOrbit ![1, 1, 1] (t + 1) =
        cycleFinThree.parallelOrbit ![1, 1, 1] t := fun t _ ↦ by rw [horb, horb]
  exact ⟨Nat.eq_zero_of_le_zero (parallelPreperiod_le_of_periodic Nat.one_pos hper),
    parallelPeriod_eq_of_periodic Nat.one_pos hper fun _ hT' _ ↦ hT'⟩

private lemma outDegree_twoCycleWithTailFinThree (v : Fin 3) :
    twoCycleWithTailFinThree.outDegree v = 1 := by
  classical
  rw [outDegree_eq_card_filter, Finset.card_eq_one]
  fin_cases v
  · exact ⟨1, by ext w; fin_cases w <;> simp⟩
  · exact ⟨0, by ext w; fin_cases w <;> simp⟩
  · exact ⟨0, by ext w; fin_cases w <;> simp⟩

private lemma parallelStep_twoCycleWithTailFinThree (c : Fin 3 → ℕ) :
    twoCycleWithTailFinThree.parallelStep c =
      ![(if 1 ≤ c 0 then c 0 - 1 else c 0) +
          ((if 1 ≤ c 1 then 1 else 0) + (if 1 ≤ c 2 then 1 else 0)),
        (if 1 ≤ c 1 then c 1 - 1 else c 1) + (if 1 ≤ c 0 then 1 else 0),
        if 1 ≤ c 2 then c 2 - 1 else c 2] := by
  classical
  ext v
  rw [parallelStep_apply, outDegree_twoCycleWithTailFinThree v, Finset.sum_filter,
    Fin.sum_univ_three]
  fin_cases v <;> simp [outDegree_twoCycleWithTailFinThree]

private lemma not_isSink_twoCycleWithTailFinThree_two :
    ¬ (twoCycleWithTailFinThree.toSCC 2).IsSink := by
  intro hs
  have h20 : twoCycleWithTailFinThree.Adj 2 0 := by simp
  have h0mem : (0 : Fin 3) ∈ (twoCycleWithTailFinThree.toSCC 2).carrier :=
    hs.mem_carrier_of_adj rfl h20
  have h02 : ReflTransGen twoCycleWithTailFinThree.Adj 0 2 := (toSCC_eq_iff.mp h0mem).1
  cases h02 with
  | tail _ hadj => simp at hadj

/-- On `twoCycleWithTailFinThree`, the non-sink vertex `2` has periodic firing count `0` for
every initial configuration `c₀`. -/
theorem twoCycleWithTailFinThree_parallelFireCount_two (c₀ : Fin 3 → ℕ) :
    twoCycleWithTailFinThree.parallelFireCount c₀ 2 = 0 :=
  twoCycleWithTailFinThree.parallelFireCount_eq_zero_of_not_isSink c₀
    not_isSink_twoCycleWithTailFinThree_two

/-- On `twoCycleWithTailFinThree`, starting from `![0, 0, 1]`, the non-sink vertex `2` fires
once at time `0` before the orbit enters a period-`2` oscillation between `![1, 0, 0]` and
`![0, 1, 0]`, giving preperiod `1`, period `2`, and firing counts `(1, 1, 0)`. -/
theorem twoCycleWithTailFinThree_witness_zero_zero_one :
    twoCycleWithTailFinThree.parallelPreperiod ![0, 0, 1] = 1 ∧
      twoCycleWithTailFinThree.parallelPeriod ![0, 0, 1] = 2 ∧
      twoCycleWithTailFinThree.parallelFireCount ![0, 0, 1] 0 = 1 ∧
      twoCycleWithTailFinThree.parallelFireCount ![0, 0, 1] 1 = 1 ∧
      twoCycleWithTailFinThree.parallelFireCount ![0, 0, 1] 2 = 0 := by
  have h1 : twoCycleWithTailFinThree.parallelOrbit ![0, 0, 1] 1 = ![1, 0, 0] := by
    rw [parallelOrbit_succ, parallelOrbit_zero, parallelStep_twoCycleWithTailFinThree]
    ext v; fin_cases v <;> simp
  have h2 : twoCycleWithTailFinThree.parallelOrbit ![0, 0, 1] 2 = ![0, 1, 0] := by
    rw [parallelOrbit_succ, h1, parallelStep_twoCycleWithTailFinThree]
    ext v; fin_cases v <;> simp
  have h3 : twoCycleWithTailFinThree.parallelOrbit ![0, 0, 1] 3 = ![1, 0, 0] := by
    rw [parallelOrbit_succ, h2, parallelStep_twoCycleWithTailFinThree]
    ext v; fin_cases v <;> simp
  have hper : ∀ t ≥ 1,
      twoCycleWithTailFinThree.parallelOrbit ![0, 0, 1] (t + 2) =
        twoCycleWithTailFinThree.parallelOrbit ![0, 0, 1] t := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 1 + k + 2 = 3 + k by omega, parallelOrbit_add, h3, ← h1, ← parallelOrbit_add]
  have hcoord2 : ∀ t ≥ 1,
      twoCycleWithTailFinThree.parallelOrbit ![0, 0, 1] t 2 = 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rw [h1]; rfl
    | succ t _ ih =>
      rw [parallelOrbit_succ, parallelStep_twoCycleWithTailFinThree]
      simp [ih]
  have hpre : twoCycleWithTailFinThree.parallelPreperiod ![0, 0, 1] = 1 := by
    refine le_antisymm (parallelPreperiod_le_of_periodic (by omega) hper) ?_
    by_contra hlt
    have hzero : twoCycleWithTailFinThree.parallelPreperiod ![0, 0, 1] = 0 := by omega
    obtain ⟨T, hT, hper0⟩ := twoCycleWithTailFinThree.exists_period_from_parallelPreperiod
      ![0, 0, 1]
    rw [hzero] at hper0
    have hT0 := congrFun (hper0 0 (Nat.le_refl 0)) 2
    rw [zero_add, parallelOrbit_zero, hcoord2 T hT] at hT0
    simp at hT0
  have hperiod : twoCycleWithTailFinThree.parallelPeriod ![0, 0, 1] = 2 := by
    refine parallelPeriod_eq_of_periodic (by omega) hper fun T' hT' hper' ↦ ?_
    by_contra hlt
    have hT1 : T' = 1 := by omega
    subst hT1
    have := congrFun (hper' 1 (Nat.le_refl 1)) 0
    rw [show (1 : ℕ) + 1 = 2 by rfl, h1, h2] at this
    simp at this
  have hpo0 : twoCycleWithTailFinThree.parallelPeriodicOrbit ![0, 0, 1] 0 = ![1, 0, 0] := by
    rw [parallelPeriodicOrbit_zero, hpre, h1]
  have hpo1 : twoCycleWithTailFinThree.parallelPeriodicOrbit ![0, 0, 1] 1 = ![0, 1, 0] := by
    rw [parallelPeriodicOrbit_def, hpre, show (1 : ℕ) + 1 = 2 by rfl, h2]
  have hfc0 : twoCycleWithTailFinThree.parallelFireCount ![0, 0, 1] 0 = 1 := by
    rw [parallelFireCount_def, hperiod, parallelFireCountWindow_succ, parallelFireCountWindow_succ,
      parallelFireCountWindow_zero, zero_add, hpo0, hpo1, outDegree_twoCycleWithTailFinThree]
    simp
  have hfc1 : twoCycleWithTailFinThree.parallelFireCount ![0, 0, 1] 1 = 1 := by
    rw [parallelFireCount_def, hperiod, parallelFireCountWindow_succ, parallelFireCountWindow_succ,
      parallelFireCountWindow_zero, zero_add, hpo0, hpo1, outDegree_twoCycleWithTailFinThree]
    simp
  exact ⟨hpre, hperiod, hfc0, hfc1, twoCycleWithTailFinThree_parallelFireCount_two _⟩

end Witnesses

end Digraph
