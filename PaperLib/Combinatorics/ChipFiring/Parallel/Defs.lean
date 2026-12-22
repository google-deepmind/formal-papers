module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Parallel Chip-Firing Dynamics on Finite Simple Graphs

This module develops the foundational theory of deterministic parallel chip-firing dynamics on a
finite simple graph `G : SimpleGraph V`:

1. **Firing indicators and single-step parallel evolution**: the vertex firing indicator
   `SimpleGraph.chipFireInd`, single-step parallel update `SimpleGraph.chipStep`, degree-threshold
   branching formulas, integer-cast identities, and matrix-vector representation via the integral
   graph Laplacian `SimpleGraph.lapMatrix`.
2. **Total chip count and conservation**: total chip count `SimpleGraph.chipCount` and its
   invariance under single and iterated parallel chip-firing steps.
3. **Cumulative firings and Laplacian telescoping**: cumulative firing counts
   `SimpleGraph.chipCumFire` over `t` parallel steps and telescoping expressions for
   `G.chipStep^[t] σ` via `SimpleGraph.lapMatrix`.
4. **Eventual periodicity, minimal period, and preperiod**: finiteness-driven eventual periodicity
   (Bitar–Goles), minimal positive period `SimpleGraph.chipPeriod`, minimal preperiod
   `SimpleGraph.chipPreperiod`, period divisibility, and periodic configurations
   `SimpleGraph.IsChipPeriodic`.
5. **Common firing count and rational activity**: Laplacian kernel characterization of periodic
   return on connected components and connected graphs (Jiang), common periodic firing count
   `SimpleGraph.chipCommonFire`, rational firing activity `SimpleGraph.chipActivity`, invariance
   along orbits on connected graphs, and comparisons with `0`, `1 / 2`, and `1`.
6. **Non-abundance and involution by complementation**: non-abundant configurations
   `SimpleGraph.IsChipNonAbundant` (`∀ v, σ v < 2 * G.degree v`), forward invariance, activity
   characterizations on periodic orbits, and the Kominers–Kominers / Jiang complement configuration
   `SimpleGraph.chipComplement` (`2 * G.degree v - 1 - σ v`) equivariantly intertwining parallel
   evolution and sending activity `a` to `1 - a`.

## Main declarations

- `SimpleGraph.chipFireInd`, `SimpleGraph.chipStep`, `SimpleGraph.chipStep_eq_sub_lapMatrix_mulVec`
- `SimpleGraph.chipCount`, `SimpleGraph.chipCount_chipStep`,
  `SimpleGraph.chipCount_chipStep_iterate`, `SimpleGraph.chipStep_iterate_apply_le_chipCount`
- `SimpleGraph.chipCumFire`, `SimpleGraph.natCast_chipStep_iterate`,
  `SimpleGraph.chipStep_iterate_eq_sub_lapMatrix_mulVec`
- `SimpleGraph.exists_chipStep_periodic`, `SimpleGraph.chipPeriod`,
  `SimpleGraph.chipPeriod_dvd_of_eq`, `SimpleGraph.chipPreperiod`, `SimpleGraph.IsChipPeriodic`
- `SimpleGraph.chipStep_iterate_eq_self_iff_chipCumFire_eq_of_reachable`,
  `SimpleGraph.chipStep_iterate_eq_self_iff_forall_chipCumFire_eq`,
  `SimpleGraph.chipCommonFire`, `SimpleGraph.chipActivity`
- `SimpleGraph.IsChipNonAbundant`, `SimpleGraph.lt_two_mul_degree_of_chipCumFire_lt`,
  `SimpleGraph.IsChipPeriodic.isChipNonAbundant_of_chipActivity_lt_one`,
  `SimpleGraph.IsChipPeriodic.degree_le_of_chipActivity_eq_one`,
  `SimpleGraph.IsChipPeriodic.chipPeriod_eq_one_of_chipActivity_eq_one`
- `SimpleGraph.chipComplement`, `SimpleGraph.IsChipNonAbundant.chipComplement_chipComplement`,
  `SimpleGraph.IsChipNonAbundant.chipCount_chipComplement_add`,
  `SimpleGraph.IsChipNonAbundant.chipStep_chipComplement`,
  `SimpleGraph.IsChipNonAbundant.chipPeriod_chipComplement`,
  `SimpleGraph.IsChipNonAbundant.chipCommonFire_chipComplement`,
  `SimpleGraph.IsChipNonAbundant.chipActivity_chipComplement`

## References

* Daniel Wang, Nathan Lannan, *All parallel chip-firing games with $2|E|-|V|<|σ|<2|E|$ have
  period $2$*, arXiv:2608.04153 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix

namespace SimpleGraph

/-! ### Dynamics and Firing Indicators -/

section Dynamics

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Firing indicator of vertex `v` in chip configuration `σ` on `G`: equal to `1` when
`G.degree v ≤ σ v` and `0` otherwise. -/
def chipFireInd (σ : V → ℕ) (v : V) : ℕ :=
  if G.degree v ≤ σ v then 1 else 0

/-- Unfolding equation for `SimpleGraph.chipFireInd`. -/
theorem chipFireInd_def (σ : V → ℕ) (v : V) :
    G.chipFireInd σ v = if G.degree v ≤ σ v then 1 else 0 := by rfl

@[simp, grind =]
theorem chipFireInd_eq_one_iff (σ : V → ℕ) (v : V) :
    G.chipFireInd σ v = 1 ↔ G.degree v ≤ σ v := by
  simp [chipFireInd_def]

@[simp, grind =]
theorem chipFireInd_eq_zero_iff (σ : V → ℕ) (v : V) :
    G.chipFireInd σ v = 0 ↔ σ v < G.degree v := by
  simp [chipFireInd_def]

/-- The firing indicator `G.chipFireInd σ v` is at most `1`. -/
theorem chipFireInd_le_one (σ : V → ℕ) (v : V) : G.chipFireInd σ v ≤ 1 := by
  rw [chipFireInd_def]
  split_ifs <;> omega

/-- At every vertex `v`, the firing indicator `G.chipFireInd σ v` is either `0` or `1`. -/
theorem chipFireInd_eq_zero_or_one (σ : V → ℕ) (v : V) :
    G.chipFireInd σ v = 0 ∨ G.chipFireInd σ v = 1 := by
  rw [chipFireInd_def]
  split_ifs <;> simp

private lemma degree_mul_chipFire_le (σ : V → ℕ) (v : V) :
    G.degree v * G.chipFireInd σ v ≤ σ v := by
  rw [chipFireInd_def]
  split_ifs with h
  · simpa using h
  · simp

private lemma sum_neighborFinset_chipFire_le_degree (σ : V → ℕ) (v : V) :
    ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w ≤ G.degree v := by
  calc
    ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w
      ≤ ∑ _w ∈ G.neighborFinset v, 1 := Finset.sum_le_sum fun w _ ↦ G.chipFireInd_le_one σ w
    _ = G.degree v := by simp [card_neighborFinset_eq_degree]

/-- Single parallel chip-firing step on `G`: every vertex `v` with at least `G.degree v` chips
sends one chip along each incident edge, while simultaneously receiving one chip from each firing
neighbor. -/
def chipStep (σ : V → ℕ) (v : V) : ℕ :=
  σ v - G.degree v * G.chipFireInd σ v + ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w

/-- Unfolding equation for `SimpleGraph.chipStep`. -/
theorem chipStep_def (σ : V → ℕ) (v : V) :
    G.chipStep σ v =
      σ v - G.degree v * G.chipFireInd σ v + ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w := by rfl

/-- Integer-cast formula for a single parallel chip-firing step at vertex `v`. -/
theorem natCast_chipStep (σ : V → ℕ) (v : V) :
    (G.chipStep σ v : ℤ) =
      (σ v : ℤ) - (G.degree v : ℤ) * (G.chipFireInd σ v : ℤ) +
        ∑ w ∈ G.neighborFinset v, (G.chipFireInd σ w : ℤ) := by
  rw [chipStep_def, Nat.cast_add, Nat.cast_sub (G.degree_mul_chipFire_le σ v), Nat.cast_mul,
    Nat.cast_sum]

/-- Edge-difference integer-cast formula for a single parallel chip-firing step at vertex `v`. -/
theorem natCast_chipStep_eq_add_sum (σ : V → ℕ) (v : V) :
    (G.chipStep σ v : ℤ) =
      (σ v : ℤ) +
        ∑ w ∈ G.neighborFinset v, ((G.chipFireInd σ w : ℤ) - (G.chipFireInd σ v : ℤ)) := by
  rw [G.natCast_chipStep, Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree,
    nsmul_eq_mul]
  ring

/-- Matrix-vector representation of one parallel chip-firing step via the integral Laplacian matrix
`G.lapMatrix ℤ`. -/
theorem chipStep_eq_sub_lapMatrix_mulVec [DecidableEq V] (σ : V → ℕ) :
    (fun v ↦ (G.chipStep σ v : ℤ)) =
      (fun v ↦ (σ v : ℤ)) - G.lapMatrix ℤ *ᵥ (fun v ↦ (G.chipFireInd σ v : ℤ)) := by
  funext v
  rw [Pi.sub_apply, G.lapMatrix_mulVec_apply, G.natCast_chipStep]
  ring

end Dynamics

section DynamicsBranch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- When `v` has at least `G.degree v` chips, `G.chipStep σ v` subtracts `G.degree v` and adds the
number of firing neighbors of `v`. -/
theorem chipStep_of_degree_le {σ : V → ℕ} {v : V} (h : G.degree v ≤ σ v) :
    G.chipStep σ v = σ v - G.degree v + ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w := by
  have hf : G.chipFireInd σ v = 1 := (G.chipFireInd_eq_one_iff σ v).mpr h
  rw [G.chipStep_def, hf, mul_one]

/-- When `v` has fewer than `G.degree v` chips, `v` does not fire and only receives chips from its
firing neighbors. -/
theorem chipStep_of_lt_degree {σ : V → ℕ} {v : V} (h : σ v < G.degree v) :
    G.chipStep σ v = σ v + ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w := by
  have hf : G.chipFireInd σ v = 0 := (G.chipFireInd_eq_zero_iff σ v).mpr h
  rw [G.chipStep_def, hf, mul_zero, Nat.sub_zero]

end DynamicsBranch

/-! ### Total Chip Count and Conservation -/

section ChipCountBasic

variable {V : Type*} [Fintype V]

/-- Total number of chips across all vertices in configuration `σ : V → ℕ`. -/
def chipCount (σ : V → ℕ) : ℕ :=
  ∑ v : V, σ v

/-- Unfolding equation for `SimpleGraph.chipCount`. -/
theorem chipCount_def (σ : V → ℕ) : chipCount σ = ∑ v : V, σ v := by rfl

/-- The chip count at any vertex `v` is bounded above by the total chip count `chipCount σ`. -/
theorem le_chipCount (σ : V → ℕ) (v : V) : σ v ≤ chipCount σ :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

end ChipCountBasic

section ChipCountConservation

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Parallel chip-firing preserves the total number of chips on `G`. -/
@[simp, grind =]
theorem chipCount_chipStep (σ : V → ℕ) : chipCount (G.chipStep σ) = chipCount σ := by
  classical
  apply Nat.cast_inj (R := ℤ) |>.mp
  simp only [chipCount_def, Nat.cast_sum]
  have hstep := congrArg (fun f : V → ℤ ↦ ∑ v : V, f v) (G.chipStep_eq_sub_lapMatrix_mulVec σ)
  simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hstep
  have hlap : ∑ v : V, (G.lapMatrix ℤ *ᵥ fun w ↦ (G.chipFireInd σ w : ℤ)) v = 0 := by
    rw [← one_dotProduct (G.lapMatrix ℤ *ᵥ fun w ↦ (G.chipFireInd σ w : ℤ)), dotProduct_mulVec,
      ← mulVec_transpose, (G.isSymm_lapMatrix ℤ).eq, G.lapMatrix_mulVec_one_eq_zero ℤ,
      zero_dotProduct]
  linarith

/-- Iterated parallel chip-firing preserves the total number of chips on `G`. -/
@[simp, grind =]
theorem chipCount_chipStep_iterate (σ : V → ℕ) (t : ℕ) :
    chipCount (G.chipStep^[t] σ) = chipCount σ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', G.chipCount_chipStep, ih]

/-- At every time `t` and vertex `v`, the chip count `G.chipStep^[t] σ v` is bounded above by the
initial total chip count `chipCount σ`. -/
theorem chipStep_iterate_apply_le_chipCount (σ : V → ℕ) (t : ℕ) (v : V) :
    G.chipStep^[t] σ v ≤ chipCount σ :=
  (le_chipCount (G.chipStep^[t] σ) v).trans_eq (G.chipCount_chipStep_iterate σ t)

end ChipCountConservation

/-! ### Cumulative Firings and Laplacian Telescoping -/

section CumulativeFirings

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cumulative number of times vertex `v` fires during the first `t` parallel chip-firing steps
starting from configuration `σ`. -/
def chipCumFire (σ : V → ℕ) (t : ℕ) (v : V) : ℕ :=
  ∑ s ∈ Finset.range t, G.chipFireInd (G.chipStep^[s] σ) v

/-- Unfolding equation for `SimpleGraph.chipCumFire`. -/
theorem chipCumFire_def (σ : V → ℕ) (t : ℕ) (v : V) :
    G.chipCumFire σ t v = ∑ s ∈ Finset.range t, G.chipFireInd (G.chipStep^[s] σ) v := by rfl

@[simp, grind =]
theorem chipCumFire_zero (σ : V → ℕ) (v : V) : G.chipCumFire σ 0 v = 0 := by
  simp [chipCumFire_def]

@[simp, grind =]
theorem chipCumFire_succ (σ : V → ℕ) (t : ℕ) (v : V) :
    G.chipCumFire σ (t + 1) v = G.chipCumFire σ t v + G.chipFireInd (G.chipStep^[t] σ) v := by
  simp [chipCumFire_def, Finset.sum_range_succ]

/-- Cocycle additivity of cumulative firing counts across `s + t` steps. -/
theorem chipCumFire_add (σ : V → ℕ) (s t : ℕ) (v : V) :
    G.chipCumFire σ (s + t) v =
      G.chipCumFire σ s v + G.chipCumFire (G.chipStep^[s] σ) t v := by
  simp only [chipCumFire_def, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm s i, Function.iterate_add_apply]

/-- Over `t` parallel steps, each vertex fires at most `t` times. -/
theorem chipCumFire_le (σ : V → ℕ) (t : ℕ) (v : V) : G.chipCumFire σ t v ≤ t := by
  calc
    G.chipCumFire σ t v
      ≤ ∑ _s ∈ Finset.range t, 1 :=
        Finset.sum_le_sum fun s _ ↦ G.chipFireInd_le_one (G.chipStep^[s] σ) v
    _ = t := by simp

/-- Telescoped integer-cast formula for `t` parallel chip-firing steps in terms of cumulative
firing counts. -/
theorem natCast_chipStep_iterate (σ : V → ℕ) (t : ℕ) (v : V) :
    (G.chipStep^[t] σ v : ℤ) =
      (σ v : ℤ) -
        ((G.degree v : ℤ) * (G.chipCumFire σ t v : ℤ) -
          ∑ w ∈ G.neighborFinset v, (G.chipCumFire σ t w : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', G.natCast_chipStep, ih]
    simp only [G.chipCumFire_succ, Nat.cast_add, Finset.sum_add_distrib]
    ring

/-- Edge-difference integer-cast formula for `t` parallel chip-firing steps in terms of cumulative
firing counts. -/
theorem natCast_chipStep_iterate_eq_sub_sum (σ : V → ℕ) (t : ℕ) (v : V) :
    (G.chipStep^[t] σ v : ℤ) =
      (σ v : ℤ) -
        ∑ w ∈ G.neighborFinset v, ((G.chipCumFire σ t v : ℤ) - (G.chipCumFire σ t w : ℤ)) := by
  rw [G.natCast_chipStep_iterate, Finset.sum_sub_distrib, Finset.sum_const,
    card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- Matrix-vector telescoping formula for `t` parallel chip-firing steps via the integral Laplacian
matrix `G.lapMatrix ℤ` and cumulative firing vector `G.chipCumFire σ t`. -/
theorem chipStep_iterate_eq_sub_lapMatrix_mulVec [DecidableEq V] (σ : V → ℕ) (t : ℕ) :
    (fun v ↦ (G.chipStep^[t] σ v : ℤ)) =
      (fun v ↦ (σ v : ℤ)) - G.lapMatrix ℤ *ᵥ (fun v ↦ (G.chipCumFire σ t v : ℤ)) := by
  funext v
  rw [Pi.sub_apply, G.lapMatrix_mulVec_apply, G.natCast_chipStep_iterate]

end CumulativeFirings

/-! ### Eventual Periodicity, Minimal Period, and Preperiod -/

section Periodicity

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma iterate_add_eq_of_ge {α : Type*} {f : α → α} {x : α} {t T m : ℕ}
    (h : f^[t + T] x = f^[t] x) (hm : t ≤ m) : f^[m + T] x = f^[m] x := by
  have hm' : m + T = m - t + (t + T) := by omega
  have hm'' : m = m - t + t := by omega
  rw [hm', Function.iterate_add_apply, h, ← Function.iterate_add_apply, ← hm'']

private lemma iterate_add_mul_eq_of_ge {α : Type*} {f : α → α} {x : α} {t T m : ℕ}
    (h : f^[t + T] x = f^[t] x) (hm : t ≤ m) (k : ℕ) : f^[m + k * T] x = f^[m] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : m + (k + 1) * T = m + k * T + T := by ring
    rw [hk, iterate_add_eq_of_ge h (by omega), ih]

/-- Every chip configuration on a finite simple graph is eventually periodic under parallel
chip-firing: there exist `T > 0` and `t : ℕ` with `G.chipStep^[t + T] σ = G.chipStep^[t] σ`. -/
theorem exists_chipStep_periodic (σ : V → ℕ) :
    ∃ T > 0, ∃ t, G.chipStep^[t + T] σ = G.chipStep^[t] σ := by
  let f : ℕ → V → Fin (chipCount σ + 1) := fun t v ↦
    ⟨G.chipStep^[t] σ v, Nat.lt_succ_of_le (G.chipStep_iterate_apply_le_chipCount σ t v)⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : G.chipStep^[a] σ = G.chipStep^[b] σ := by
    funext v
    exact congrArg Fin.val (congrFun hfab v)
  rcases hab.lt_or_gt with hlt | hgt
  · refine ⟨b - a, Nat.sub_pos_of_lt hlt, a, ?_⟩
    rw [Nat.add_sub_of_le hlt.le, heq]
  · refine ⟨a - b, Nat.sub_pos_of_lt hgt, b, ?_⟩
    rw [Nat.add_sub_of_le hgt.le, heq]

/-- Minimal positive period of the parallel chip-firing orbit starting from `σ`. -/
noncomputable def chipPeriod (σ : V → ℕ) : ℕ := by
  classical exact Nat.find (G.exists_chipStep_periodic σ)

/-- The minimal chip-firing period `G.chipPeriod σ` is strictly positive. -/
theorem chipPeriod_pos (σ : V → ℕ) : 0 < G.chipPeriod σ := by
  classical
  unfold chipPeriod
  exact (Nat.find_spec (G.exists_chipStep_periodic σ)).1

/-- There exists a time `t` after which the orbit of `σ` repeats with period `G.chipPeriod σ`. -/
theorem exists_chipStep_eq_chipPeriod (σ : V → ℕ) :
    ∃ t, G.chipStep^[t + G.chipPeriod σ] σ = G.chipStep^[t] σ := by
  classical
  unfold chipPeriod
  exact (Nat.find_spec (G.exists_chipStep_periodic σ)).2

/-- Minimal preperiod `t` at which the orbit of `σ` enters its periodic cycle of length
`G.chipPeriod σ`. -/
noncomputable def chipPreperiod (σ : V → ℕ) : ℕ := by
  classical exact Nat.find (G.exists_chipStep_eq_chipPeriod σ)

/-- Starting at `G.chipPreperiod σ`, advancing by `G.chipPeriod σ` steps returns to the same
configuration. -/
theorem chipStep_chipPreperiod_add_chipPeriod (σ : V → ℕ) :
    G.chipStep^[G.chipPreperiod σ + G.chipPeriod σ] σ = G.chipStep^[G.chipPreperiod σ] σ := by
  classical
  unfold chipPreperiod
  exact Nat.find_spec (G.exists_chipStep_eq_chipPeriod σ)

/-- Predicate stating that configuration `σ` lies directly on its periodic parallel chip-firing
attractor (`G.chipStep^[G.chipPeriod σ] σ = σ`). -/
def IsChipPeriodic (σ : V → ℕ) : Prop :=
  G.chipStep^[G.chipPeriod σ] σ = σ

/-- Unfolding equivalence for `SimpleGraph.IsChipPeriodic`. -/
theorem isChipPeriodic_def (σ : V → ℕ) :
    G.IsChipPeriodic σ ↔ G.chipStep^[G.chipPeriod σ] σ = σ := by rfl

@[simp, grind =]
theorem isChipPeriodic_iff (σ : V → ℕ) :
    G.IsChipPeriodic σ ↔ G.chipStep^[G.chipPeriod σ] σ = σ := by rfl

end Periodicity

section PeriodicityAPI

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Minimality of `G.chipPeriod σ` among all positive eventual periods `T` of `σ`. -/
theorem chipPeriod_le_of_eq {σ : V → ℕ} {T t : ℕ} (hT : 0 < T)
    (h : G.chipStep^[t + T] σ = G.chipStep^[t] σ) : G.chipPeriod σ ≤ T := by
  classical
  unfold chipPeriod
  exact Nat.find_min' (G.exists_chipStep_periodic σ) ⟨hT, t, h⟩

/-- Every eventual period `T` satisfying `G.chipStep^[t + T] σ = G.chipStep^[t] σ` is divisible by
the minimal period `G.chipPeriod σ`. -/
theorem chipPeriod_dvd_of_eq {σ : V → ℕ} {T t : ℕ}
    (h : G.chipStep^[t + T] σ = G.chipStep^[t] σ) : G.chipPeriod σ ∣ T := by
  set P := G.chipPeriod σ
  have hP : 0 < P := G.chipPeriod_pos σ
  have hpre : G.chipStep^[G.chipPreperiod σ + P] σ = G.chipStep^[G.chipPreperiod σ] σ :=
    G.chipStep_chipPreperiod_add_chipPeriod σ
  set M := max t (G.chipPreperiod σ)
  set r := T % P
  set q := T / P
  have hMT : G.chipStep^[M + T] σ = G.chipStep^[M] σ :=
    iterate_add_eq_of_ge h (le_max_left t _)
  have hMrP : G.chipStep^[M + r + q * P] σ = G.chipStep^[M + r] σ :=
    iterate_add_mul_eq_of_ge hpre ((le_max_right t _).trans (Nat.le_add_right M r)) q
  have hdiv : r + q * P = T := by
    dsimp [r, q]
    rw [add_comm, mul_comm]
    exact Nat.div_add_mod T P
  have hMr : G.chipStep^[M + r] σ = G.chipStep^[M] σ := by
    rw [← hMrP, add_assoc, hdiv, hMT]
  have hr0 : r = 0 := by
    by_contra hr0
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hle : P ≤ r := chipPeriod_le_of_eq hrpos hMr
    exact absurd hle (not_le_of_gt (Nat.mod_lt T hP))
  exact Nat.dvd_of_mod_eq_zero hr0

variable (G) in
/-- Advancing by one parallel chip-firing step preserves the minimal period `G.chipPeriod`. -/
@[simp, grind =]
theorem chipPeriod_chipStep (σ : V → ℕ) :
    G.chipPeriod (G.chipStep σ) = G.chipPeriod σ := by
  apply le_antisymm
  · have hpre := G.chipStep_chipPreperiod_add_chipPeriod σ
    apply chipPeriod_le_of_eq (G.chipPeriod_pos σ) (t := G.chipPreperiod σ)
    calc
      G.chipStep^[G.chipPreperiod σ + G.chipPeriod σ] (G.chipStep σ)
        = G.chipStep (G.chipStep^[G.chipPreperiod σ + G.chipPeriod σ] σ) := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      _ = G.chipStep (G.chipStep^[G.chipPreperiod σ] σ) := by rw [hpre]
      _ = G.chipStep^[G.chipPreperiod σ] (G.chipStep σ) :=
          (Function.iterate_succ_apply' G.chipStep (G.chipPreperiod σ) σ).symm.trans
            (Function.iterate_succ_apply G.chipStep (G.chipPreperiod σ) σ)
  · set P' := G.chipPeriod (G.chipStep σ)
    have hpre := G.chipStep_chipPreperiod_add_chipPeriod (G.chipStep σ)
    apply chipPeriod_le_of_eq (G.chipPeriod_pos (G.chipStep σ))
      (t := G.chipPreperiod (G.chipStep σ) + 1)
    have h1 : G.chipPreperiod (G.chipStep σ) + 1 + P' =
        G.chipPreperiod (G.chipStep σ) + P' + 1 := by omega
    rw [h1, Function.iterate_succ_apply, Function.iterate_succ_apply, hpre]

variable (G) in
/-- Advancing by `t` parallel chip-firing steps preserves the minimal period `G.chipPeriod`. -/
@[simp, grind =]
theorem chipPeriod_chipStep_iterate (σ : V → ℕ) (t : ℕ) :
    G.chipPeriod (G.chipStep^[t] σ) = G.chipPeriod σ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', G.chipPeriod_chipStep, ih]

variable (G) in
/-- After `G.chipPreperiod σ` steps, the configuration `G.chipStep^[G.chipPreperiod σ] σ` is
periodic under parallel chip-firing. -/
theorem isChipPeriodic_chipStep_chipPreperiod (σ : V → ℕ) :
    G.IsChipPeriodic (G.chipStep^[G.chipPreperiod σ] σ) := by
  rw [G.isChipPeriodic_iff, G.chipPeriod_chipStep_iterate, ← Function.iterate_add_apply,
    add_comm, G.chipStep_chipPreperiod_add_chipPeriod]

/-- The periodic locus `SimpleGraph.IsChipPeriodic` is invariant under a single parallel
chip-firing step. -/
theorem IsChipPeriodic.chipStep {σ : V → ℕ} (h : G.IsChipPeriodic σ) :
    G.IsChipPeriodic (G.chipStep σ) := by
  rw [G.isChipPeriodic_iff, G.chipPeriod_chipStep, ← Function.iterate_succ_apply,
    Function.iterate_succ_apply', h]

/-- The periodic locus `SimpleGraph.IsChipPeriodic` is invariant under `t` parallel chip-firing
steps. -/
theorem IsChipPeriodic.chipStep_iterate {σ : V → ℕ} (h : G.IsChipPeriodic σ) (t : ℕ) :
    G.IsChipPeriodic (G.chipStep^[t] σ) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.chipStep

private lemma IsChipPeriodic.chipPreperiod_eq_zero {σ : V → ℕ} (h : G.IsChipPeriodic σ) :
    G.chipPreperiod σ = 0 := by
  classical
  unfold chipPreperiod
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min' (G.exists_chipStep_eq_chipPeriod σ)
  simpa using h

end PeriodicityAPI

/-! ### Common Firing Count and Rational Activity -/

section CommonFiringDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A configuration `σ` returns to itself after `T` parallel steps if and only if every pair of
mutually reachable vertices in `G` fires the same number of times during those `T` steps. -/
theorem chipStep_iterate_eq_self_iff_chipCumFire_eq_of_reachable (σ : V → ℕ) (T : ℕ) :
    G.chipStep^[T] σ = σ ↔
      ∀ u v : V, G.Reachable u v → G.chipCumFire σ T u = G.chipCumFire σ T v := by
  classical
  have hcast : G.chipStep^[T] σ = σ ↔
      (fun v ↦ (G.chipStep^[T] σ v : ℤ)) = fun v ↦ (σ v : ℤ) := by
    simp [funext_iff]
  rw [hcast, G.chipStep_iterate_eq_sub_lapMatrix_mulVec, sub_eq_self]
  have hreal : G.lapMatrix ℤ *ᵥ (fun v ↦ (G.chipCumFire σ T v : ℤ)) = 0 ↔
      G.lapMatrix ℝ *ᵥ (fun v ↦ (G.chipCumFire σ T v : ℝ)) = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine forall_congr' fun v ↦ ?_
    rw [← Int.cast_eq_zero (α := ℝ)]
    simp [G.lapMatrix_mulVec_apply]
  rw [hreal, G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  simp [Nat.cast_inj]

/-- Common cumulative firing count per minimal period along the periodic attractor of `σ` (equal to
`0` when `V` is empty). -/
noncomputable def chipCommonFire (σ : V → ℕ) : ℕ := by
  classical
  exact if hV : Nonempty V then
    G.chipCumFire (G.chipStep^[G.chipPreperiod σ] σ) (G.chipPeriod σ) (Classical.choice hV)
  else 0

/-- Asymptotic rational firing activity `(G.chipCommonFire σ : ℚ) / (G.chipPeriod σ : ℚ)` of a
configuration `σ`. -/
noncomputable def chipActivity (σ : V → ℕ) : ℚ :=
  (G.chipCommonFire σ : ℚ) / (G.chipPeriod σ : ℚ)

/-- Unfolding equation for `SimpleGraph.chipActivity`. -/
theorem chipActivity_def (σ : V → ℕ) :
    G.chipActivity σ = (G.chipCommonFire σ : ℚ) / (G.chipPeriod σ : ℚ) := by rfl

/-- The common firing count `G.chipCommonFire σ` is at most the minimal period `G.chipPeriod σ`. -/
theorem chipCommonFire_le_chipPeriod (σ : V → ℕ) :
    G.chipCommonFire σ ≤ G.chipPeriod σ := by
  classical
  unfold chipCommonFire
  split_ifs with hV
  · exact G.chipCumFire_le _ _ _
  · exact Nat.zero_le _

/-- The firing activity `G.chipActivity σ` is nonnegative. -/
theorem chipActivity_nonneg (σ : V → ℕ) : 0 ≤ G.chipActivity σ := by
  rw [G.chipActivity_def]
  positivity

/-- The firing activity `G.chipActivity σ` is at most `1`. -/
theorem chipActivity_le_one (σ : V → ℕ) : G.chipActivity σ ≤ 1 := by
  have hP : (0 : ℚ) < G.chipPeriod σ := Nat.cast_pos.mpr (G.chipPeriod_pos σ)
  rw [G.chipActivity_def, div_le_one hP, Nat.cast_le]
  exact G.chipCommonFire_le_chipPeriod σ

/-- Characterization of `G.chipActivity σ < 1` in terms of `G.chipCommonFire σ` and
`G.chipPeriod σ`. -/
theorem chipActivity_lt_one_iff (σ : V → ℕ) :
    G.chipActivity σ < 1 ↔ G.chipCommonFire σ < G.chipPeriod σ := by
  have hP : (0 : ℚ) < G.chipPeriod σ := Nat.cast_pos.mpr (G.chipPeriod_pos σ)
  rw [G.chipActivity_def, div_lt_one hP, Nat.cast_lt]

/-- Characterization of `G.chipActivity σ < 1 / 2` in terms of `2 * G.chipCommonFire σ` and
`G.chipPeriod σ`. -/
theorem chipActivity_lt_half_iff (σ : V → ℕ) :
    G.chipActivity σ < 1 / 2 ↔ 2 * G.chipCommonFire σ < G.chipPeriod σ := by
  have hP : (0 : ℚ) < G.chipPeriod σ := Nat.cast_pos.mpr (G.chipPeriod_pos σ)
  rw [G.chipActivity_def, div_lt_div_iff₀ hP zero_lt_two, one_mul, mul_comm _ (2 : ℚ)]
  norm_cast

/-- Characterization of `1 / 2 < G.chipActivity σ` in terms of `G.chipPeriod σ` and
`2 * G.chipCommonFire σ`. -/
theorem half_lt_chipActivity_iff (σ : V → ℕ) :
    1 / 2 < G.chipActivity σ ↔ G.chipPeriod σ < 2 * G.chipCommonFire σ := by
  have hP : (0 : ℚ) < G.chipPeriod σ := Nat.cast_pos.mpr (G.chipPeriod_pos σ)
  rw [G.chipActivity_def, div_lt_div_iff₀ zero_lt_two hP, one_mul, mul_comm _ (2 : ℚ)]
  norm_cast

/-- Characterization of `G.chipActivity σ = 1 / 2` in terms of `2 * G.chipCommonFire σ` and
`G.chipPeriod σ`. -/
theorem chipActivity_eq_half_iff (σ : V → ℕ) :
    G.chipActivity σ = 1 / 2 ↔ 2 * G.chipCommonFire σ = G.chipPeriod σ := by
  have hP : (G.chipPeriod σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (G.chipPeriod_pos σ).ne'
  rw [G.chipActivity_def, div_eq_div_iff hP two_ne_zero, one_mul, mul_comm _ (2 : ℚ)]
  norm_cast

end CommonFiringDefs

section CommonFiringConnected

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma chipCumFire_chipStep_of_iterate_eq_self {τ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] τ = τ) (v : V) :
    G.chipCumFire (G.chipStep τ) T v = G.chipCumFire τ T v := by
  have h1 : G.chipCumFire τ (T + 1) v = G.chipCumFire τ T v + G.chipFireInd τ v := by
    rw [G.chipCumFire_succ, hper]
  have h2 : G.chipCumFire τ (1 + T) v =
      G.chipFireInd τ v + G.chipCumFire (G.chipStep τ) T v := by
    simpa [G.chipCumFire_succ] using G.chipCumFire_add τ 1 T v
  rw [add_comm T 1] at h1
  omega

private lemma chipCumFire_chipStep_iterate_of_iterate_eq_self {τ : V → ℕ} {T : ℕ}
    (hper : G.chipStep^[T] τ = τ) (k : ℕ) (v : V) :
    G.chipCumFire (G.chipStep^[k] τ) T v = G.chipCumFire τ T v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : G.chipStep^[T] (G.chipStep^[k] τ) = G.chipStep^[k] τ := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
    rw [Function.iterate_succ_apply', chipCumFire_chipStep_of_iterate_eq_self hk, ih]

/-- On a connected graph `G`, `G.chipStep^[T] σ = σ` holds if and only if every vertex fires the
same total number of times over those `T` steps. -/
theorem chipStep_iterate_eq_self_iff_forall_chipCumFire_eq (hG : G.Connected) (σ : V → ℕ)
    (T : ℕ) :
    G.chipStep^[T] σ = σ ↔ ∀ u v : V, G.chipCumFire σ T u = G.chipCumFire σ T v := by
  rw [G.chipStep_iterate_eq_self_iff_chipCumFire_eq_of_reachable]
  exact ⟨fun h u v ↦ h u v (hG u v), fun h u v _ ↦ h u v⟩

/-- On a connected graph `G`, starting from `G.chipStep^[G.chipPreperiod σ] σ`, every vertex `v`
fires exactly `G.chipCommonFire σ` times over one minimal period `G.chipPeriod σ`. -/
theorem chipCumFire_chipPreperiod_chipPeriod_eq (hG : G.Connected) (σ : V → ℕ) (v : V) :
    G.chipCumFire (G.chipStep^[G.chipPreperiod σ] σ) (G.chipPeriod σ) v = G.chipCommonFire σ := by
  classical
  have hper : G.chipStep^[G.chipPeriod σ] (G.chipStep^[G.chipPreperiod σ] σ) =
      G.chipStep^[G.chipPreperiod σ] σ := by
    have := G.isChipPeriodic_chipStep_chipPreperiod σ
    rwa [G.isChipPeriodic_iff, G.chipPeriod_chipStep_iterate] at this
  have hall := (chipStep_iterate_eq_self_iff_forall_chipCumFire_eq hG _ _).mp hper
  have hne : Nonempty V := hG.nonempty
  unfold chipCommonFire
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact hall v (Classical.choice hne)

/-- On a connected graph `G`, for any periodic configuration `σ`, every vertex `v` fires exactly
`G.chipCommonFire σ` times over one minimal period `G.chipPeriod σ`. -/
theorem IsChipPeriodic.chipCumFire_chipPeriod_eq {σ : V → ℕ} (hG : G.Connected)
    (hper : G.IsChipPeriodic σ) (v : V) :
    G.chipCumFire σ (G.chipPeriod σ) v = G.chipCommonFire σ := by
  have h0 : G.chipPreperiod σ = 0 := hper.chipPreperiod_eq_zero
  simpa [h0] using chipCumFire_chipPreperiod_chipPeriod_eq hG σ v

/-- On a connected graph `G`, advancing by one parallel chip-firing step preserves
`G.chipCommonFire`. -/
theorem chipCommonFire_chipStep (hG : G.Connected) (σ : V → ℕ) :
    G.chipCommonFire (G.chipStep σ) = G.chipCommonFire σ := by
  obtain ⟨v⟩ := hG.nonempty
  set P := G.chipPeriod σ
  set t₀ := G.chipPreperiod σ
  set t₁ := G.chipPreperiod (G.chipStep σ)
  set M := max t₀ (t₁ + 1)
  have hper₀ : G.chipStep^[P] (G.chipStep^[t₀] σ) = G.chipStep^[t₀] σ := by
    have := G.isChipPeriodic_chipStep_chipPreperiod σ
    rwa [G.isChipPeriodic_iff, G.chipPeriod_chipStep_iterate] at this
  have hper₁ : G.chipStep^[P] (G.chipStep^[t₁] (G.chipStep σ)) =
      G.chipStep^[t₁] (G.chipStep σ) := by
    have := G.isChipPeriodic_chipStep_chipPreperiod (G.chipStep σ)
    rwa [G.isChipPeriodic_iff, G.chipPeriod_chipStep_iterate, G.chipPeriod_chipStep] at this
  have hM₀ : G.chipStep^[M] σ = G.chipStep^[M - t₀] (G.chipStep^[t₀] σ) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_max_left _ _)]
  have hM₁ : G.chipStep^[M] σ = G.chipStep^[M - (t₁ + 1)] (G.chipStep^[t₁] (G.chipStep σ)) := by
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (le_max_right _ _)]
  have hc₀ : G.chipCumFire (G.chipStep^[M] σ) P v = G.chipCommonFire σ := by
    rw [hM₀, chipCumFire_chipStep_iterate_of_iterate_eq_self hper₀,
      chipCumFire_chipPreperiod_chipPeriod_eq hG σ v]
  have hc₁ : G.chipCumFire (G.chipStep^[M] σ) P v = G.chipCommonFire (G.chipStep σ) := by
    rw [hM₁, chipCumFire_chipStep_iterate_of_iterate_eq_self hper₁]
    simpa [P, G.chipPeriod_chipStep] using
      chipCumFire_chipPreperiod_chipPeriod_eq hG (G.chipStep σ) v
  exact hc₁.symm.trans hc₀

/-- On a connected graph `G`, advancing by `t` parallel chip-firing steps preserves
`G.chipCommonFire`. -/
theorem chipCommonFire_chipStep_iterate (hG : G.Connected) (σ : V → ℕ) (t : ℕ) :
    G.chipCommonFire (G.chipStep^[t] σ) = G.chipCommonFire σ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', chipCommonFire_chipStep hG, ih]

/-- On a connected graph `G`, advancing by one parallel chip-firing step preserves
`G.chipActivity`. -/
theorem chipActivity_chipStep (hG : G.Connected) (σ : V → ℕ) :
    G.chipActivity (G.chipStep σ) = G.chipActivity σ := by
  rw [G.chipActivity_def, G.chipActivity_def, chipCommonFire_chipStep hG, G.chipPeriod_chipStep]

/-- On a connected graph `G`, advancing by `t` parallel chip-firing steps preserves
`G.chipActivity`. -/
theorem chipActivity_chipStep_iterate (hG : G.Connected) (σ : V → ℕ) (t : ℕ) :
    G.chipActivity (G.chipStep^[t] σ) = G.chipActivity σ := by
  rw [G.chipActivity_def, G.chipActivity_def, chipCommonFire_chipStep_iterate hG,
    G.chipPeriod_chipStep_iterate]

end CommonFiringConnected

/-! ### Non-Abundance and Complement Configuration -/

section NonAbundantDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A chip configuration `σ` on `G` is non-abundant if `σ v < 2 * G.degree v` at every vertex
`v : V`. -/
def IsChipNonAbundant (σ : V → ℕ) : Prop :=
  ∀ v : V, σ v < 2 * G.degree v

/-- Unfolding equivalence for `SimpleGraph.IsChipNonAbundant`. -/
theorem isChipNonAbundant_def (σ : V → ℕ) :
    G.IsChipNonAbundant σ ↔ ∀ v : V, σ v < 2 * G.degree v := by rfl

@[simp, grind =]
theorem isChipNonAbundant_iff (σ : V → ℕ) :
    G.IsChipNonAbundant σ ↔ ∀ v : V, σ v < 2 * G.degree v := by rfl

/-- Complement chip configuration `(G.chipComplement σ) v = 2 * G.degree v - 1 - σ v`. -/
def chipComplement (σ : V → ℕ) (v : V) : ℕ :=
  2 * G.degree v - 1 - σ v

/-- Unfolding equation for `SimpleGraph.chipComplement`. -/
theorem chipComplement_def (σ : V → ℕ) :
    G.chipComplement σ = fun v ↦ 2 * G.degree v - 1 - σ v := by rfl

@[simp, grind =]
theorem chipComplement_apply (σ : V → ℕ) (v : V) :
    G.chipComplement σ v = 2 * G.degree v - 1 - σ v := by rfl

end NonAbundantDefs

section NonAbundantAndComplement

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If vertex `v` does not fire at configuration `σ` (`σ v < G.degree v`), then after one parallel
step `G.chipStep σ v < 2 * G.degree v`. -/
theorem chipStep_lt_two_mul_degree_of_lt_degree {σ : V → ℕ} {v : V} (hv : σ v < G.degree v) :
    G.chipStep σ v < 2 * G.degree v := by
  have hsum := G.sum_neighborFinset_chipFire_le_degree σ v
  rw [chipStep_of_lt_degree hv]; omega

/-- Pointwise forward invariance of `σ v < 2 * G.degree v` under a parallel chip-firing step. -/
theorem chipStep_lt_two_mul_degree {σ : V → ℕ} {v : V} (hv : σ v < 2 * G.degree v) :
    G.chipStep σ v < 2 * G.degree v := by
  rcases le_or_gt (G.degree v) (σ v) with hle | hlt
  · have hsum := G.sum_neighborFinset_chipFire_le_degree σ v
    rw [chipStep_of_degree_le hle]; omega
  · exact chipStep_lt_two_mul_degree_of_lt_degree hlt

private lemma chipStep_iterate_lt_two_mul_degree {σ : V → ℕ} {v : V}
    (hv : σ v < 2 * G.degree v) (k : ℕ) : G.chipStep^[k] σ v < 2 * G.degree v := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact chipStep_lt_two_mul_degree ih

/-- If `G.chipStep^[T] σ = σ` and vertex `v` fails to fire at least once during those `T` steps
(`G.chipCumFire σ T v < T`), then `σ v < 2 * G.degree v`. -/
theorem lt_two_mul_degree_of_chipCumFire_lt {σ : V → ℕ} {T : ℕ} (hper : G.chipStep^[T] σ = σ)
    {v : V} (hv : G.chipCumFire σ T v < T) : σ v < 2 * G.degree v := by
  have hex : ∃ s ∈ Finset.range T, G.chipStep^[s] σ v < G.degree v := by
    by_contra! hall
    have hsum : G.chipCumFire σ T v = T := by
      rw [G.chipCumFire_def]
      calc ∑ s ∈ Finset.range T, G.chipFireInd (G.chipStep^[s] σ) v
          = ∑ _s ∈ Finset.range T, 1 :=
            Finset.sum_congr rfl fun s hs ↦ (G.chipFireInd_eq_one_iff _ _).mpr (hall s hs)
        _ = T := by simp
    exact hv.ne hsum
  obtain ⟨s, hs, hslt⟩ := hex
  have hsT : s < T := Finset.mem_range.mp hs
  have hs1 : G.chipStep^[s + 1] σ v < 2 * G.degree v := by
    rw [Function.iterate_succ_apply']; exact chipStep_lt_two_mul_degree_of_lt_degree hslt
  have hiter := chipStep_iterate_lt_two_mul_degree hs1 (T - (s + 1))
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hsT), hper] at hiter

/-- Non-abundance is preserved by a single parallel chip-firing step. -/
theorem IsChipNonAbundant.chipStep {σ : V → ℕ} (h : G.IsChipNonAbundant σ) :
    G.IsChipNonAbundant (G.chipStep σ) :=
  fun v ↦ chipStep_lt_two_mul_degree (h v)

/-- Non-abundance is preserved by `t` parallel chip-firing steps. -/
theorem IsChipNonAbundant.chipStep_iterate {σ : V → ℕ} (h : G.IsChipNonAbundant σ) (t : ℕ) :
    G.IsChipNonAbundant (G.chipStep^[t] σ) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.chipStep

/-- On a connected graph `G`, every periodic configuration with activity `< 1` is non-abundant. -/
theorem IsChipPeriodic.isChipNonAbundant_of_chipActivity_lt_one {σ : V → ℕ} (hG : G.Connected)
    (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1) : G.IsChipNonAbundant σ := by
  intro v
  have hlt : G.chipCommonFire σ < G.chipPeriod σ := (G.chipActivity_lt_one_iff σ).mp ha
  rw [← hper.chipCumFire_chipPeriod_eq hG v] at hlt
  exact lt_two_mul_degree_of_chipCumFire_lt hper hlt

/-- On a connected graph `G`, if a periodic configuration `σ` has activity `1`, then every vertex
`v` satisfies `G.degree v ≤ σ v`. -/
theorem IsChipPeriodic.degree_le_of_chipActivity_eq_one {σ : V → ℕ} (hG : G.Connected)
    (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ = 1) (v : V) : G.degree v ≤ σ v := by
  have hPpos : 0 < G.chipPeriod σ := G.chipPeriod_pos σ
  have hPne : (G.chipPeriod σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
  have hcf : G.chipCommonFire σ = G.chipPeriod σ := by
    rwa [G.chipActivity_def, div_eq_one_iff_eq hPne, Nat.cast_inj] at ha
  have hcum : G.chipCumFire σ (G.chipPeriod σ) v = G.chipPeriod σ :=
    (hper.chipCumFire_chipPeriod_eq hG v).trans hcf
  by_contra! hlt
  have hf0 : G.chipFireInd σ v = 0 := (G.chipFireInd_eq_zero_iff σ v).mpr hlt
  have hmem : 0 ∈ Finset.range (G.chipPeriod σ) := Finset.mem_range.mpr hPpos
  have hsum_lt : G.chipCumFire σ (G.chipPeriod σ) v < G.chipPeriod σ := by
    rw [G.chipCumFire_def]
    calc ∑ s ∈ Finset.range (G.chipPeriod σ), G.chipFireInd (G.chipStep^[s] σ) v
        < ∑ _s ∈ Finset.range (G.chipPeriod σ), 1 :=
          Finset.sum_lt_sum (fun s _ ↦ G.chipFireInd_le_one _ v) ⟨0, hmem, by simp [hf0]⟩
      _ = G.chipPeriod σ := by simp
  exact hsum_lt.ne hcum

/-- On a connected graph `G`, every periodic configuration `σ` with activity `1` is a fixed point
and therefore has minimal period `1`. -/
theorem IsChipPeriodic.chipPeriod_eq_one_of_chipActivity_eq_one {σ : V → ℕ} (hG : G.Connected)
    (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ = 1) : G.chipPeriod σ = 1 := by
  have hfix : G.chipStep σ = σ := by
    funext v
    have hv : G.degree v ≤ σ v := hper.degree_le_of_chipActivity_eq_one hG ha v
    rw [chipStep_of_degree_le hv]
    have hsum : ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w = G.degree v := by
      calc ∑ w ∈ G.neighborFinset v, G.chipFireInd σ w
          = ∑ _w ∈ G.neighborFinset v, 1 := Finset.sum_congr rfl fun w _ ↦
              (G.chipFireInd_eq_one_iff σ w).mpr (hper.degree_le_of_chipActivity_eq_one hG ha w)
        _ = G.degree v := by simp [card_neighborFinset_eq_degree]
    rw [hsum, Nat.sub_add_cancel hv]
  have hle : G.chipPeriod σ ≤ 1 := chipPeriod_le_of_eq zero_lt_one (t := 0) (by simpa using hfix)
  exact le_antisymm hle (G.chipPeriod_pos σ)

/-- The complement of a non-abundant chip configuration is again non-abundant. -/
theorem IsChipNonAbundant.isChipNonAbundant_chipComplement {σ : V → ℕ}
    (h : G.IsChipNonAbundant σ) : G.IsChipNonAbundant (G.chipComplement σ) := by
  intro v; have hv := h v; rw [G.chipComplement_apply]; omega

/-- Taking `G.chipComplement` twice on a non-abundant configuration `σ` recovers `σ`. -/
theorem IsChipNonAbundant.chipComplement_chipComplement {σ : V → ℕ}
    (h : G.IsChipNonAbundant σ) : G.chipComplement (G.chipComplement σ) = σ := by
  funext v; have hv := h v; simp only [G.chipComplement_apply]; omega

/-- Sum of total chip counts of a non-abundant configuration `σ` and its complement
`G.chipComplement σ` in terms of `#G.edgeFinset` and `Fintype.card V`. -/
theorem IsChipNonAbundant.chipCount_chipComplement_add {σ : V → ℕ} (h : G.IsChipNonAbundant σ) :
    (chipCount (G.chipComplement σ) : ℤ) + (chipCount σ : ℤ) =
      4 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
  simp only [chipCount_def, Nat.cast_sum, ← Finset.sum_add_distrib]
  have hpt : ∀ v : V, (G.chipComplement σ v : ℤ) + (σ v : ℤ) = 2 * (G.degree v : ℤ) - 1 := by
    intro v; have hv := h v; rw [G.chipComplement_apply]; omega
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdeg : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- For a non-abundant configuration `σ`, vertex `v` fires in `G.chipComplement σ` if and only if
`v` does not fire in `σ`. -/
theorem IsChipNonAbundant.chipFireInd_chipComplement {σ : V → ℕ}
    (h : G.IsChipNonAbundant σ) (v : V) :
    G.chipFireInd (G.chipComplement σ) v = 1 - G.chipFireInd σ v := by
  have hv := h v
  rw [G.chipFireInd_def, G.chipFireInd_def, G.chipComplement_apply]
  split_ifs <;> omega

/-- Complementation commutes with a single parallel chip-firing step on non-abundant
configurations. -/
theorem IsChipNonAbundant.chipStep_chipComplement {σ : V → ℕ} (h : G.IsChipNonAbundant σ) :
    G.chipStep (G.chipComplement σ) = G.chipComplement (G.chipStep σ) := by
  funext v
  apply Nat.cast_inj (R := ℤ) |>.mp
  rw [G.natCast_chipStep]
  have hv : σ v < 2 * G.degree v := h v
  have hv' : G.chipStep σ v < 2 * G.degree v := h.chipStep v
  have hcomp_v : (G.chipComplement σ v : ℤ) = 2 * (G.degree v : ℤ) - 1 - (σ v : ℤ) := by
    rw [G.chipComplement_apply]; omega
  have hcomp_step : (G.chipComplement (G.chipStep σ) v : ℤ) =
      2 * (G.degree v : ℤ) - 1 - (G.chipStep σ v : ℤ) := by
    rw [G.chipComplement_apply]; omega
  have hfire :
      ∀ u : V, (G.chipFireInd (G.chipComplement σ) u : ℤ) = 1 - (G.chipFireInd σ u : ℤ) := by
    intro u; have hle := G.chipFireInd_le_one σ u; rw [h.chipFireInd_chipComplement u]; omega
  have hsum : (∑ w ∈ G.neighborFinset v, (G.chipFireInd (G.chipComplement σ) w : ℤ)) =
      (G.degree v : ℤ) - ∑ w ∈ G.neighborFinset v, (G.chipFireInd σ w : ℤ) := by
    simp_rw [hfire, Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_one]
  rw [hcomp_v, hfire v, hsum, hcomp_step, G.natCast_chipStep]; ring

/-- Complementation commutes with `t` parallel chip-firing steps on non-abundant configurations. -/
theorem IsChipNonAbundant.chipStep_iterate_chipComplement {σ : V → ℕ}
    (h : G.IsChipNonAbundant σ) (t : ℕ) :
    G.chipStep^[t] (G.chipComplement σ) = G.chipComplement (G.chipStep^[t] σ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      (h.chipStep_iterate t).chipStep_chipComplement]

/-- At every step `t` and vertex `v`, the firing indicator along the complement orbit of a
non-abundant configuration `σ` equals `1 - G.chipFireInd (G.chipStep^[t] σ) v`. -/
theorem IsChipNonAbundant.chipFireInd_chipStep_iterate_chipComplement {σ : V → ℕ}
    (h : G.IsChipNonAbundant σ) (t : ℕ) (v : V) :
    G.chipFireInd (G.chipStep^[t] (G.chipComplement σ)) v =
      1 - G.chipFireInd (G.chipStep^[t] σ) v := by
  rw [h.chipStep_iterate_chipComplement, (h.chipStep_iterate t).chipFireInd_chipComplement]

/-- Cumulative firing counts of `G.chipComplement σ` over `t` steps satisfy
`G.chipCumFire (G.chipComplement σ) t v = t - G.chipCumFire σ t v` for non-abundant `σ`. -/
theorem IsChipNonAbundant.chipCumFire_chipComplement {σ : V → ℕ}
    (h : G.IsChipNonAbundant σ) (t : ℕ) (v : V) :
    G.chipCumFire (G.chipComplement σ) t v = t - G.chipCumFire σ t v := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hcum := G.chipCumFire_le σ t v
    have hfire := G.chipFireInd_le_one (G.chipStep^[t] σ) v
    rw [G.chipCumFire_succ, G.chipCumFire_succ, ih, h.chipFireInd_chipStep_iterate_chipComplement]
    omega

private lemma IsChipNonAbundant.chipPeriod_chipComplement_le {τ : V → ℕ}
    (hτ : G.IsChipNonAbundant τ) : G.chipPeriod (G.chipComplement τ) ≤ G.chipPeriod τ := by
  apply chipPeriod_le_of_eq (G.chipPeriod_pos τ) (t := G.chipPreperiod τ)
  rw [hτ.chipStep_iterate_chipComplement, hτ.chipStep_iterate_chipComplement,
    G.chipStep_chipPreperiod_add_chipPeriod]

/-- Complementation preserves `G.chipPeriod` on non-abundant configurations. -/
theorem IsChipNonAbundant.chipPeriod_chipComplement {σ : V → ℕ} (h : G.IsChipNonAbundant σ) :
    G.chipPeriod (G.chipComplement σ) = G.chipPeriod σ := by
  apply le_antisymm h.chipPeriod_chipComplement_le
  simpa [h.chipComplement_chipComplement] using
    h.isChipNonAbundant_chipComplement.chipPeriod_chipComplement_le

/-- Complementation preserves periodicity among non-abundant configurations. -/
theorem IsChipNonAbundant.isChipPeriodic_chipComplement {σ : V → ℕ}
    (h : G.IsChipNonAbundant σ) (hper : G.IsChipPeriodic σ) :
    G.IsChipPeriodic (G.chipComplement σ) := by
  rw [G.isChipPeriodic_iff, h.chipPeriod_chipComplement, h.chipStep_iterate_chipComplement, hper]

/-- On a connected graph `G`, complementing a non-abundant configuration `σ` replaces its common
firing count `G.chipCommonFire σ` by `G.chipPeriod σ - G.chipCommonFire σ`. -/
theorem IsChipNonAbundant.chipCommonFire_chipComplement {σ : V → ℕ} (hG : G.Connected)
    (h : G.IsChipNonAbundant σ) :
    G.chipCommonFire (G.chipComplement σ) = G.chipPeriod σ - G.chipCommonFire σ := by
  obtain ⟨v⟩ := hG.nonempty
  set t₀ := G.chipPreperiod σ
  set τ := G.chipStep^[t₀] σ
  have hτ : G.IsChipNonAbundant τ := h.chipStep_iterate t₀
  have hper_comp : G.IsChipPeriodic (G.chipComplement τ) :=
    hτ.isChipPeriodic_chipComplement (G.isChipPeriodic_chipStep_chipPreperiod σ)
  calc G.chipCommonFire (G.chipComplement σ)
      = G.chipCommonFire (G.chipStep^[t₀] (G.chipComplement σ)) :=
        (chipCommonFire_chipStep_iterate hG (G.chipComplement σ) t₀).symm
    _ = G.chipCommonFire (G.chipComplement τ) := by rw [h.chipStep_iterate_chipComplement]
    _ = G.chipCumFire (G.chipComplement τ) (G.chipPeriod (G.chipComplement τ)) v :=
        (hper_comp.chipCumFire_chipPeriod_eq hG v).symm
    _ = G.chipPeriod (G.chipComplement τ) - G.chipCumFire τ (G.chipPeriod (G.chipComplement τ)) v :=
        hτ.chipCumFire_chipComplement _ v
    _ = G.chipPeriod σ - G.chipCommonFire σ := by
        rw [hτ.chipPeriod_chipComplement, G.chipPeriod_chipStep_iterate,
          chipCumFire_chipPreperiod_chipPeriod_eq hG σ v]

/-- On a connected graph `G`, complementing a non-abundant configuration `σ` maps its firing
activity `G.chipActivity σ` to `1 - G.chipActivity σ`. -/
theorem IsChipNonAbundant.chipActivity_chipComplement {σ : V → ℕ} (hG : G.Connected)
    (h : G.IsChipNonAbundant σ) :
    G.chipActivity (G.chipComplement σ) = 1 - G.chipActivity σ := by
  have hP : (G.chipPeriod σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (G.chipPeriod_pos σ).ne'
  rw [G.chipActivity_def, G.chipActivity_def, h.chipCommonFire_chipComplement hG,
    h.chipPeriod_chipComplement, Nat.cast_sub (G.chipCommonFire_le_chipPeriod σ), sub_div,
    div_self hP]

end NonAbundantAndComplement

end SimpleGraph
