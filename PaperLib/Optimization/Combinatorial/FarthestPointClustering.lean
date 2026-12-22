/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.DiscreteCenter.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Farthest-Point Clustering and $k$-Center Approximation Bounds

This module formalizes Gonzalez's greedy farthest-point clustering algorithm on arbitrary
cost functions `d : X → Y → ℝ` and on pseudo-metric spaces `[PseudoMetricSpace X]`, bridged to
`Optimization.DiscreteCenter`:

1. **Point-to-set distance and covering radius**: `Optimization.pointSetDist` (totalized wrapper
   around `Optimization.DiscreteCenter.assignedDist`) and `Optimization.coveringRadius` (totalized
   wrapper around `Optimization.DiscreteCenter.serviceRadius`), together with `_def`,
   `@[simp, grind =]`, bridge equations (`Optimization.pointSetDist_eq_assignedDist`,
   `Optimization.coveringRadius_eq_serviceRadius`), monotonicity, antitone-in-centers, and
   attainment lemmas (`Optimization.exists_mem_pointSetDist_eq`,
   `Optimization.exists_mem_coveringRadius_eq`).
2. **Greedy farthest-point sequence and projection**: `Optimization.farthestPointStep`,
   `Optimization.farthestPointSeq`, and `Optimization.farthestPointCenters` projecting each
   greedily selected demand point `o ∈ S` to `π o ∈ Y`, with range-image characterization,
   monotonicity of the step radii `r_k ≤ ⋯ ≤ r_1`, and pairwise center separation
   (`Optimization.coveringRadius_farthestPointCenters_le_dist`).
3. **Projected Pigeonhole covering bound and Gonzalez's $2$-approximation**:
   `Optimization.coveringRadius_farthestPointCenters_le` proves that if `C_opt : Finset Y` has
   `1 ≤ C_opt.card ≤ k` and any two demand points covered within radius `r_opt` by the same
   center `c ∈ C_opt` satisfy `d o' (π o) ≤ B`, then the `k`-center greedy output has covering
   radius at most `B`; `Optimization.coveringRadius_farthestPointCenters_le_of_cover` provides the
   analogous cluster-cover bound. Specializing to `Y = X`, `π = id`, and `d = dist` yields
   Gonzalez's classic $2$-approximation theorem
   (`Optimization.coveringRadius_farthestPoint_le_two_mul` and the `DiscreteCenter.pCenterOptVal`
   bridge `Optimization.coveringRadius_farthestPoint_le_two_mul_pCenterOptVal`).
4. **Sharpness and separation witnesses**: explicit `Fin 3` witnesses demonstrating both strict
   $2$-tightness and failure when the center budget is smaller than `C_opt.card`.

## Main declarations

- `Optimization.pointSetDist`, `Optimization.pointSetDist_def`,
  `Optimization.pointSetDist_eq_assignedDist`, `Optimization.pointSetDist_of_nonempty`,
  `Optimization.pointSetDist_nonneg`, `Optimization.pointSetDist_le_of_mem`,
  `Optimization.le_pointSetDist_iff`, `Optimization.exists_mem_pointSetDist_eq`,
  `Optimization.pointSetDist_antitone`.
- `Optimization.coveringRadius`, `Optimization.coveringRadius_def`,
  `Optimization.coveringRadius_eq_serviceRadius`, `Optimization.coveringRadius_of_nonempty`,
  `Optimization.coveringRadius_nonneg`, `Optimization.pointSetDist_le_coveringRadius`,
  `Optimization.coveringRadius_le_iff`, `Optimization.exists_mem_coveringRadius_eq`,
  `Optimization.coveringRadius_antitone`.
- `Optimization.farthestPointStep`, `Optimization.farthestPointStep_mem`,
  `Optimization.pointSetDist_farthestPointStep_eq`, `Optimization.farthestPointState`,
  `Optimization.farthestPointSeq`, `Optimization.farthestPointCenters`,
  `Optimization.farthestPointCenters_eq_image_range`, `Optimization.farthestPointCenters_card_le`,
  `Optimization.farthestPointRadius_antitone`,
  `Optimization.coveringRadius_farthestPointCenters_le_dist`.
- `Optimization.coveringRadius_farthestPointCenters_le`,
  `Optimization.coveringRadius_farthestPointCenters_le_of_cover`,
  `Optimization.coveringRadius_farthestPoint_le_two_mul`,
  `Optimization.coveringRadius_farthestPoint_le_two_mul_pCenterOptVal`.
- `Optimization.finThreeFarthestWitnessDist`, `Optimization.finThree_two_approx_sharp`,
  `Optimization.finThree_insufficient_budget_sharpness`.

## References

* Si Wei Feng, Kai Gao, Jie Gong, Jingjin Yu, *Sensor Placement for Globally Optimal Coverage of
  3D-Embedded Surfaces*, arXiv:2103.10521 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

universe u v

/-! ### Point-to-Set Distance and Covering Radius -/

section DistanceAndRadius

variable {X : Type u} {Y : Type v}

/-- Minimum distance from `x : X` to a nonempty finite center set `C : Finset Y` under `d`,
defaulting to `0` when `C` is empty (bridged to `Optimization.DiscreteCenter.assignedDist`). -/
noncomputable def pointSetDist (d : X → Y → ℝ) (x : X) (C : Finset Y) : ℝ :=
  if h : C.Nonempty then DiscreteCenter.assignedDist d C h x else 0

/-- Definitional formula for `Optimization.pointSetDist`. -/
lemma pointSetDist_def (d : X → Y → ℝ) (x : X) (C : Finset Y) :
    pointSetDist d x C = if h : C.Nonempty then C.inf' h (d x) else 0 := by
  simp only [pointSetDist, DiscreteCenter.assignedDist_def]

/-- Bridge identifying `Optimization.pointSetDist` on nonempty center sets with
`Optimization.DiscreteCenter.assignedDist`. -/
theorem pointSetDist_eq_assignedDist {d : X → Y → ℝ} {x : X} {C : Finset Y} (hC : C.Nonempty) :
    pointSetDist d x C = DiscreteCenter.assignedDist d C hC x := by
  simp [pointSetDist, hC]

@[simp, grind =]
lemma pointSetDist_empty (d : X → Y → ℝ) (x : X) :
    pointSetDist d x ∅ = 0 := by
  simp [pointSetDist]

@[simp, grind =]
lemma pointSetDist_singleton (d : X → Y → ℝ) (x : X) (y : Y) :
    pointSetDist d x {y} = d x y := by
  simp [pointSetDist_def]

lemma pointSetDist_of_nonempty (d : X → Y → ℝ) (x : X) {C : Finset Y} (hC : C.Nonempty) :
    pointSetDist d x C = C.inf' hC (d x) := by
  simp [pointSetDist_def, hC]

/-- Nonnegativity of `pointSetDist` when `d` is nonnegative. -/
theorem pointSetDist_nonneg {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) (x : X) (C : Finset Y) :
    0 ≤ pointSetDist d x C := by
  by_cases hC : C.Nonempty
  · rw [pointSetDist_eq_assignedDist hC]
    exact DiscreteCenter.assignedDist_nonneg hC fun y _ ↦ hd x y
  · simp [Finset.not_nonempty_iff_eq_empty.mp hC]

/-- The point-to-set distance `pointSetDist d x C` is at most `d x y` for any `y ∈ C`. -/
theorem pointSetDist_le_of_mem {d : X → Y → ℝ} {x : X} {C : Finset Y} {y : Y} (hy : y ∈ C) :
    pointSetDist d x C ≤ d x y := by
  rw [pointSetDist_eq_assignedDist ⟨y, hy⟩]
  exact DiscreteCenter.assignedDist_le ⟨y, hy⟩ hy

/-- A lower bound `r ≤ pointSetDist d x C` holds on nonempty `C` iff `r ≤ d x y` for all
`y ∈ C`. -/
theorem le_pointSetDist_iff {d : X → Y → ℝ} {x : X} {C : Finset Y} (hC : C.Nonempty) {r : ℝ} :
    r ≤ pointSetDist d x C ↔ ∀ y ∈ C, r ≤ d x y := by
  rw [pointSetDist_eq_assignedDist hC, DiscreteCenter.le_assignedDist_iff hC]

/-- Strict inequality `pointSetDist d x C < r` holds on nonempty `C` iff some `y ∈ C` satisfies
`d x y < r`. -/
theorem pointSetDist_lt_iff {d : X → Y → ℝ} {x : X} {C : Finset Y} (hC : C.Nonempty) {r : ℝ} :
    pointSetDist d x C < r ↔ ∃ y ∈ C, d x y < r := by
  rw [pointSetDist_eq_assignedDist hC, DiscreteCenter.assignedDist_lt_iff hC]

/-- Any nonempty finite center set `C` contains a center attaining `pointSetDist d x C`. -/
theorem exists_mem_pointSetDist_eq {d : X → Y → ℝ} {x : X} {C : Finset Y} (hC : C.Nonempty) :
    ∃ y ∈ C, pointSetDist d x C = d x y := by
  rw [pointSetDist_eq_assignedDist hC]
  exact DiscreteCenter.exists_mem_assignedDist_eq d hC x

/-- `pointSetDist` is antitone with respect to enlarging a nonempty finite center set `C₁ ⊆ C₂`.
-/
theorem pointSetDist_antitone {d : X → Y → ℝ} {x : X} {C₁ C₂ : Finset Y}
    (hsub : C₁ ⊆ C₂) (hC₁ : C₁.Nonempty) :
    pointSetDist d x C₂ ≤ pointSetDist d x C₁ := by
  have hC₂ : C₂.Nonempty := hC₁.mono hsub
  rw [pointSetDist_eq_assignedDist hC₁, pointSetDist_eq_assignedDist hC₂]
  exact DiscreteCenter.assignedDist_anti_subset d hC₁ hC₂ hsub x

/-- Covering radius of a finite center set `C : Finset Y` over a finite demand set `S : Finset X`
under `d`: `max_{o ∈ S} min_{c ∈ C} d o c` when `S` and `C` are nonempty, and `0` if `S` or `C`
is empty (bridged to `Optimization.DiscreteCenter.serviceRadius`). -/
noncomputable def coveringRadius (d : X → Y → ℝ) (S : Finset X) (C : Finset Y) : ℝ :=
  if hS : S.Nonempty then
    if hC : C.Nonempty then DiscreteCenter.serviceRadius d S hS C hC else 0
  else 0

/-- Definitional formula for `Optimization.coveringRadius`. -/
lemma coveringRadius_def (d : X → Y → ℝ) (S : Finset X) (C : Finset Y) :
    coveringRadius d S C =
      if hS : S.Nonempty then S.sup' hS (fun o ↦ pointSetDist d o C) else 0 := by
  by_cases hS : S.Nonempty
  · by_cases hC : C.Nonempty
    · simp only [coveringRadius, hS, ↓reduceDIte, hC, DiscreteCenter.serviceRadius_def]
      refine Finset.sup'_congr hS rfl fun o _ ↦ ?_
      exact (pointSetDist_eq_assignedDist hC).symm
    · have hCeq : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      subst hCeq
      simp only [coveringRadius, hS, ↓reduceDIte, Finset.not_nonempty_empty, pointSetDist_empty]
      exact (le_antisymm
        (Finset.sup'_le hS _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : X ↦ (0 : ℝ)) hS.choose_spec)).symm
  · simp [coveringRadius, hS]

/-- Bridge identifying `Optimization.coveringRadius` on nonempty demand and center sets with
`Optimization.DiscreteCenter.serviceRadius`. -/
theorem coveringRadius_eq_serviceRadius {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    {C : Finset Y} (hC : C.Nonempty) :
    coveringRadius d S C = DiscreteCenter.serviceRadius d S hS C hC := by
  simp [coveringRadius, hS, hC]

@[simp, grind =]
lemma coveringRadius_empty (d : X → Y → ℝ) (C : Finset Y) :
    coveringRadius d ∅ C = 0 := by
  simp [coveringRadius]

/-- Covering radius against an empty center set is `0` by totalization convention. -/
@[simp]
lemma coveringRadius_empty_centers (d : X → Y → ℝ) (S : Finset X) :
    coveringRadius d S ∅ = 0 := by
  simp [coveringRadius]

lemma coveringRadius_of_nonempty (d : X → Y → ℝ) {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) :
    coveringRadius d S C = S.sup' hS (fun o ↦ pointSetDist d o C) := by
  rw [coveringRadius_def]
  simp [hS]

/-- Nonnegativity of `coveringRadius` when `d` is nonnegative. -/
theorem coveringRadius_nonneg {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) (S : Finset X)
    (C : Finset Y) : 0 ≤ coveringRadius d S C := by
  by_cases hS : S.Nonempty
  · by_cases hC : C.Nonempty
    · rw [coveringRadius_eq_serviceRadius hS hC]
      exact DiscreteCenter.serviceRadius_nonneg hS hC fun x _ y _ ↦ hd x y
    · simp [Finset.not_nonempty_iff_eq_empty.mp hC]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- For every `o ∈ S`, `pointSetDist d o C` is bounded above by `coveringRadius d S C`. -/
theorem pointSetDist_le_coveringRadius {d : X → Y → ℝ} {S : Finset X} {C : Finset Y}
    {o : X} (ho : o ∈ S) :
    pointSetDist d o C ≤ coveringRadius d S C := by
  by_cases hC : C.Nonempty
  · rw [pointSetDist_eq_assignedDist hC, coveringRadius_eq_serviceRadius ⟨o, ho⟩ hC]
    exact DiscreteCenter.assignedDist_le_serviceRadius ⟨o, ho⟩ hC ho
  · have hCeq : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst hCeq
    simp

/-- On nonempty `S`, `coveringRadius d S C ≤ r` holds iff `pointSetDist d o C ≤ r` for all
`o ∈ S`. -/
theorem coveringRadius_le_iff {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    {C : Finset Y} {r : ℝ} :
    coveringRadius d S C ≤ r ↔ ∀ o ∈ S, pointSetDist d o C ≤ r := by
  rw [coveringRadius_of_nonempty d hS, Finset.sup'_le_iff]

/-- On nonempty `S` and `C`, `coveringRadius d S C ≤ r` holds iff every `o ∈ S` lies within
distance `r` of some `c ∈ C`. -/
theorem coveringRadius_le_iff_exists {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    {C : Finset Y} (hC : C.Nonempty) {r : ℝ} :
    coveringRadius d S C ≤ r ↔ ∀ o ∈ S, ∃ c ∈ C, d o c ≤ r := by
  rw [coveringRadius_eq_serviceRadius hS hC, DiscreteCenter.serviceRadius_le_iff hS hC]

/-- Any nonempty finite demand set `S` attains `coveringRadius d S C` at some `o ∈ S`. -/
theorem exists_mem_coveringRadius_eq {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) :
    ∃ o ∈ S, coveringRadius d S C = pointSetDist d o C := by
  by_cases hC : C.Nonempty
  · obtain ⟨o, ho, hEq⟩ := DiscreteCenter.exists_mem_serviceRadius_eq_assignedDist d hS hC
    exact ⟨o, ho,
      by rw [coveringRadius_eq_serviceRadius hS hC, pointSetDist_eq_assignedDist hC, hEq]⟩
  · have hCeq : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst hCeq
    exact ⟨hS.choose, hS.choose_spec, by simp⟩

/-- `coveringRadius` is antitone with respect to enlarging a nonempty finite center set `C₁ ⊆ C₂`.
-/
theorem coveringRadius_antitone {d : X → Y → ℝ} (S : Finset X) {C₁ C₂ : Finset Y}
    (hsub : C₁ ⊆ C₂) (hC₁ : C₁.Nonempty) :
    coveringRadius d S C₂ ≤ coveringRadius d S C₁ := by
  by_cases hS : S.Nonempty
  · have hC₂ : C₂.Nonempty := hC₁.mono hsub
    rw [coveringRadius_eq_serviceRadius hS hC₁, coveringRadius_eq_serviceRadius hS hC₂]
    exact DiscreteCenter.serviceRadius_anti_subset d hS hC₁ hC₂ hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end DistanceAndRadius

/-! ### Greedy Farthest-Point Selection and Projected Covering Bound -/

section GreedySequence

variable {X : Type u} {Y : Type v}

/-- A choice of a point `o ∈ S` maximizing `pointSetDist d o C` over a nonempty demand set
`S : Finset X`. -/
noncomputable def farthestPointStep (d : X → Y → ℝ) {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) : X :=
  (exists_mem_coveringRadius_eq (d := d) hS C).choose

/-- Every greedy selection `farthestPointStep d hS C` belongs to the demand set `S`. -/
theorem farthestPointStep_mem {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) : farthestPointStep d hS C ∈ S :=
  (exists_mem_coveringRadius_eq (d := d) hS C).choose_spec.1

/-- `farthestPointStep d hS C` attains the covering radius `coveringRadius d S C`. -/
theorem pointSetDist_farthestPointStep_eq {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) :
    pointSetDist d (farthestPointStep d hS C) C = coveringRadius d S C :=
  (exists_mem_coveringRadius_eq (d := d) hS C).choose_spec.2.symm

/-- Recursive state `(o_n, C_{n+1})` for greedy farthest-point clustering, where `o_0 = s₀`,
`C_1 = {π s₀}`, `o_{n+1} = farthestPointStep d hS C_{n+1}`, and
`C_{n+2} = insert (π o_{n+1}) C_{n+1}`. -/
@[expose] noncomputable def farthestPointState (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) : ℕ → X × Finset Y
  | 0 => (s₀, {π s₀})
  | n + 1 => by
    classical
    let prev := farthestPointState d π hS s₀ n
    let next := farthestPointStep d hS prev.2
    exact (next, insert (π next) prev.2)

/-- The `n`-th demand point selected by greedy farthest-point clustering (`o_0 = s₀`). -/
noncomputable def farthestPointSeq (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) (n : ℕ) : X :=
  (farthestPointState d π hS s₀ n).1

/-- The cumulative finite set of projected centers after `k` greedy selections
`{π (o_0), ..., π (o_{k-1})}` (empty for `k = 0`). -/
noncomputable def farthestPointCenters (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) : ℕ → Finset Y
  | 0 => ∅
  | k + 1 => (farthestPointState d π hS s₀ k).2

lemma farthestPointSeq_zero (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) :
    farthestPointSeq d π hS s₀ 0 = s₀ := by
  simp [farthestPointSeq, farthestPointState]

lemma farthestPointSeq_succ (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) (n : ℕ) :
    farthestPointSeq d π hS s₀ (n + 1) =
      farthestPointStep d hS (farthestPointCenters d π hS s₀ (n + 1)) := by
  simp [farthestPointSeq, farthestPointCenters, farthestPointState]

@[simp, grind =]
lemma farthestPointCenters_zero (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) :
    farthestPointCenters d π hS s₀ 0 = ∅ := by
  simp [farthestPointCenters]

lemma farthestPointCenters_one (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) :
    farthestPointCenters d π hS s₀ 1 = {π s₀} := by
  simp [farthestPointCenters, farthestPointState]

lemma farthestPointCenters_succ_succ [DecidableEq Y] (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) (n : ℕ) :
    farthestPointCenters d π hS s₀ (n + 2) =
      insert (π (farthestPointSeq d π hS s₀ (n + 1)))
        (farthestPointCenters d π hS s₀ (n + 1)) := by
  ext y
  dsimp only [farthestPointCenters, farthestPointSeq, farthestPointState]
  simp only [Finset.mem_insert]

/-- Explicit `Finset.range` image characterization of `farthestPointCenters`. -/
theorem farthestPointCenters_eq_image_range [DecidableEq Y] (d : X → Y → ℝ) (π : X → Y)
    {S : Finset X} (hS : S.Nonempty) (s₀ : X) :
    ∀ k : ℕ, farthestPointCenters d π hS s₀ k =
      (Finset.range k).image (fun i ↦ π (farthestPointSeq d π hS s₀ i))
  | 0 => by simp [farthestPointCenters_zero]
  | 1 => by simp [farthestPointCenters_one, farthestPointSeq_zero]
  | n + 2 => by
    rw [farthestPointCenters_succ_succ, farthestPointCenters_eq_image_range d π hS s₀ (n + 1)]
    conv_rhs => rw [show n + 2 = (n + 1) + 1 from rfl, Finset.range_add_one, Finset.image_insert]

/-- When `s₀ ∈ S`, every point in `farthestPointSeq d π hS s₀` belongs to `S`. -/
theorem farthestPointSeq_mem {d : X → Y → ℝ} {π : X → Y} {S : Finset X} (hS : S.Nonempty)
    {s₀ : X} (hs₀ : s₀ ∈ S) :
    ∀ n : ℕ, farthestPointSeq d π hS s₀ n ∈ S
  | 0 => hs₀
  | n + 1 => by
    rw [farthestPointSeq_succ]
    exact farthestPointStep_mem hS _

/-- Every projected point `π (o_i)` with `i < k` belongs to `farthestPointCenters d π hS s₀ k`.
-/
theorem mem_farthestPointCenters_of_lt {d : X → Y → ℝ} {π : X → Y} {S : Finset X}
    (hS : S.Nonempty) {s₀ : X} :
    ∀ {k i : ℕ}, i < k → π (farthestPointSeq d π hS s₀ i) ∈ farthestPointCenters d π hS s₀ k
  | 0, _, hik => (Nat.not_lt_zero _ hik).elim
  | 1, i, hik => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hik
    subst hi0
    simp [farthestPointCenters_one, farthestPointSeq_zero]
  | n + 2, i, hik => by
    classical
    rw [farthestPointCenters_succ_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
    · exact Finset.mem_insert_of_mem (mem_farthestPointCenters_of_lt hS hlt)
    · exact Finset.mem_insert_self _ _

/-- `farthestPointCenters d π hS s₀ k` is nonempty whenever `1 ≤ k`. -/
theorem farthestPointCenters_nonempty (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) {k : ℕ} (hk : 1 ≤ k) :
    (farthestPointCenters d π hS s₀ k).Nonempty :=
  ⟨π (farthestPointSeq d π hS s₀ 0), mem_farthestPointCenters_of_lt hS hk⟩

/-- `farthestPointCenters d π hS s₀ k` contains at most `k` centers. -/
theorem farthestPointCenters_card_le (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) :
    ∀ k : ℕ, (farthestPointCenters d π hS s₀ k).card ≤ k
  | 0 => by simp
  | 1 => by simp [farthestPointCenters_one]
  | n + 2 => by
    classical
    rw [farthestPointCenters_succ_succ]
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ (farthestPointCenters_card_le d π hS s₀ (n + 1))

/-- `farthestPointCenters d π hS s₀` is monotone in the iteration count `k`. -/
theorem farthestPointCenters_mono (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) :
    ∀ {m k : ℕ}, m ≤ k →
      farthestPointCenters d π hS s₀ m ⊆ farthestPointCenters d π hS s₀ k
  | 0, _, _ => by simp
  | m + 1, 0, hmk => by omega
  | m + 1, k + 1, hmk => by
    induction k with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      exact Finset.Subset.rfl
    | succ k ih =>
      rcases Nat.le_succ_iff.mp (Nat.le_of_succ_le_succ hmk) with hle | heq
      · classical
        have hsub : farthestPointCenters d π hS s₀ (k + 1) ⊆
            farthestPointCenters d π hS s₀ (k + 2) := by
          rw [farthestPointCenters_succ_succ]
          exact Finset.subset_insert _ _
        exact (ih (Nat.succ_le_succ hle)).trans hsub
      · subst heq
        exact Finset.Subset.rfl

/-- Covering radius along `farthestPointCenters d π hS s₀` is antitone for `1 ≤ m ≤ k`. -/
theorem farthestPointRadius_antitone (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤
      coveringRadius d S (farthestPointCenters d π hS s₀ m) :=
  coveringRadius_antitone S (farthestPointCenters_mono d π hS s₀ hmk)
    (farthestPointCenters_nonempty d π hS s₀ hm)

/-- Pairwise separation of greedy selections: for `a < b ≤ k` and `1 ≤ k`,
`coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤`
`d (farthestPointSeq d π hS s₀ b) (π (farthestPointSeq d π hS s₀ a))`. -/
theorem coveringRadius_farthestPointCenters_le_dist {d : X → Y → ℝ} {π : X → Y}
    {S : Finset X} (hS : S.Nonempty) {s₀ : X} {k a b : ℕ}
    (_hk : 1 ≤ k) (hab : a < b) (hbk : b ≤ k) :
    coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤
      d (farthestPointSeq d π hS s₀ b) (π (farthestPointSeq d π hS s₀ a)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hm_pos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  calc coveringRadius d S (farthestPointCenters d π hS s₀ k)
      ≤ coveringRadius d S (farthestPointCenters d π hS s₀ (m + 1)) :=
        farthestPointRadius_antitone d π hS s₀ hm_pos hbk
    _ = pointSetDist d (farthestPointSeq d π hS s₀ (m + 1))
          (farthestPointCenters d π hS s₀ (m + 1)) := by
        rw [farthestPointSeq_succ, pointSetDist_farthestPointStep_eq]
    _ ≤ d (farthestPointSeq d π hS s₀ (m + 1)) (π (farthestPointSeq d π hS s₀ a)) :=
        pointSetDist_le_of_mem (mem_farthestPointCenters_of_lt hS hab)

/-- **Projected Farthest-Point Pigeonhole Theorem**: Let `S : Finset X` be nonempty and let
`C_opt : Finset Y` be a nonempty center set of cardinality at most `k` achieving covering radius
at most `r_opt` over `S`. Suppose any two points `o, o' ∈ S` covered within `r_opt` by a common
center `c ∈ C_opt` satisfy the projected bound `d o' (π o) ≤ B`. Then the `k`-center greedy
output `farthestPointCenters d π hS s₀ k` achieves covering radius at most `B` on `S`. -/
theorem coveringRadius_farthestPointCenters_le {d : X → Y → ℝ} {π : X → Y}
    {S : Finset X} (hS : S.Nonempty) {s₀ : X} (hs₀ : s₀ ∈ S) {k : ℕ}
    {C_opt : Finset Y} (hCopt_ne : C_opt.Nonempty) (hCopt_card : C_opt.card ≤ k)
    {r_opt B : ℝ} (hr_opt : coveringRadius d S C_opt ≤ r_opt)
    (hbridge : ∀ ⦃c : Y⦄, c ∈ C_opt → ∀ ⦃o o' : X⦄, o ∈ S → o' ∈ S →
      d o c ≤ r_opt → d o' c ≤ r_opt → d o' (π o) ≤ B) :
    coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤ B := by
  classical
  have hk : 1 ≤ k := hCopt_ne.card_pos.trans_le hCopt_card
  have hcov : ∀ o ∈ S, ∃ c ∈ C_opt, d o c ≤ r_opt :=
    (coveringRadius_le_iff_exists hS hCopt_ne).mp hr_opt
  let seq : ℕ → X := farthestPointSeq d π hS s₀
  have hseq_mem : ∀ n : ℕ, seq n ∈ S := farthestPointSeq_mem hS hs₀
  have hmap : ∀ i : Fin (k + 1), ∃ c ∈ C_opt, d (seq i.val) c ≤ r_opt :=
    fun i ↦ hcov (seq i.val) (hseq_mem i.val)
  let cOf : Fin (k + 1) → Y := fun i ↦ Classical.choose (hmap i)
  have hcOf_mem : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), cOf i ∈ C_opt :=
    fun i _ ↦ (Classical.choose_spec (hmap i)).1
  have hcOf_dist : ∀ i : Fin (k + 1), d (seq i.val) (cOf i) ≤ r_opt :=
    fun i ↦ (Classical.choose_spec (hmap i)).2
  have hlt : C_opt.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_fin]
    exact Nat.lt_succ_of_le hCopt_card
  obtain ⟨i, hi, j, hj, hij_ne, hassign⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hcOf_mem
  clear hi hj
  have hval_ne : i.val ≠ j.val := fun h ↦ hij_ne (Fin.ext h)
  wlog hij_lt : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hassign.symm hval_ne.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hij_lt) hval_ne.symm)
  have hrad : coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤
      d (seq j.val) (π (seq i.val)) :=
    coveringRadius_farthestPointCenters_le_dist hS hk hij_lt (Nat.lt_succ_iff.mp j.isLt)
  have hpair : d (seq j.val) (π (seq i.val)) ≤ B :=
    hbridge (hcOf_mem i (Finset.mem_univ i)) (hseq_mem i.val) (hseq_mem j.val)
      (hcOf_dist i) (hassign ▸ hcOf_dist j)
  exact hrad.trans hpair

/-- **Cluster-Cover Farthest-Point Pigeonhole Theorem**: If `S : Finset X` is nonempty, `s₀ ∈ S`,
`1 ≤ k`, and `P : Finset (Finset X)` is a family of at most `k` subsets covering `S` such that
every pair `o, o' ∈ S` in a common cluster `C ∈ P` satisfies `d o' (π o) ≤ B`, then the `k`-center
greedy output `farthestPointCenters d π hS s₀ k` achieves covering radius at most `B` on `S`. -/
theorem coveringRadius_farthestPointCenters_le_of_cover {d : X → Y → ℝ} {π : X → Y}
    {S : Finset X} (hS : S.Nonempty) {s₀ : X} (hs₀ : s₀ ∈ S) {k : ℕ} (hk : 1 ≤ k)
    {P : Finset (Finset X)} (hP_card : P.card ≤ k) (hP_cov : ∀ o ∈ S, ∃ C ∈ P, o ∈ C)
    {B : ℝ} (hB : ∀ C ∈ P, ∀ o ∈ C, ∀ o' ∈ C, o ∈ S → o' ∈ S → d o' (π o) ≤ B) :
    coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤ B := by
  classical
  let seq : ℕ → X := farthestPointSeq d π hS s₀
  have hseq_mem : ∀ n : ℕ, seq n ∈ S := farthestPointSeq_mem hS hs₀
  have hmap : ∀ r : Fin (k + 1), ∃ C ∈ P, seq r.val ∈ C :=
    fun r ↦ hP_cov (seq r.val) (hseq_mem r.val)
  let ψ : Fin (k + 1) → Finset X := fun r ↦ Classical.choose (hmap r)
  have hψ_mem : ∀ r ∈ (Finset.univ : Finset (Fin (k + 1))), ψ r ∈ P :=
    fun r _ ↦ (Classical.choose_spec (hmap r)).1
  have hψ_in : ∀ r : Fin (k + 1), seq r.val ∈ ψ r :=
    fun r ↦ (Classical.choose_spec (hmap r)).2
  have hlt : P.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_fin]
    exact Nat.lt_succ_of_le hP_card
  obtain ⟨r₁, hr₁, r₂, hr₂, hrne, hψeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hψ_mem
  clear hr₁ hr₂
  have hval_ne : r₁.val ≠ r₂.val := fun h ↦ hrne (Fin.ext h)
  wlog h12 : r₁.val < r₂.val generalizing r₁ r₂
  · exact this r₂ r₁ hrne.symm hψeq.symm hval_ne.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt h12) hval_ne.symm)
  have hrad : coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤
      d (seq r₂.val) (π (seq r₁.val)) :=
    coveringRadius_farthestPointCenters_le_dist hS hk h12 (Nat.lt_succ_iff.mp r₂.isLt)
  have hpair : d (seq r₂.val) (π (seq r₁.val)) ≤ B :=
    hB (ψ r₁) (hψ_mem r₁ (Finset.mem_univ r₁)) (seq r₁.val) (hψ_in r₁)
      (seq r₂.val) (hψeq ▸ hψ_in r₂) (hseq_mem r₁.val) (hseq_mem r₂.val)
  exact hrad.trans hpair

/-- **Gonzalez's (1985) Metric $k$-Center $2$-Approximation**: On any pseudo-metric space `X`,
if `C_opt : Finset X` is nonempty of size at most `k` and covers `S` with radius at most `r_opt`,
then the `k`-center greedy farthest-point set `farthestPointCenters dist id hS s₀ k` achieves
covering radius at most `2 * r_opt`. -/
theorem coveringRadius_farthestPoint_le_two_mul [PseudoMetricSpace X]
    {S : Finset X} (hS : S.Nonempty) {s₀ : X} (hs₀ : s₀ ∈ S) {k : ℕ}
    {C_opt : Finset X} (hCopt_ne : C_opt.Nonempty) (hCopt_card : C_opt.card ≤ k)
    {r_opt : ℝ} (hr_opt : coveringRadius dist S C_opt ≤ r_opt) :
    coveringRadius dist S (farthestPointCenters dist id hS s₀ k) ≤ 2 * r_opt := by
  refine coveringRadius_farthestPointCenters_le hS hs₀ hCopt_ne hCopt_card hr_opt ?_
  intro c _ o o' _ _ hoc ho'c
  calc
    dist o' o ≤ dist o' c + dist c o := dist_triangle o' c o
    _ = dist o' c + dist o c := by rw [dist_comm c o]
    _ ≤ r_opt + r_opt := add_le_add ho'c hoc
    _ = 2 * r_opt := by ring

/-- **Gonzalez's $2$-Approximation against Optimal Discrete $k$-Center Value**: On any
pseudo-metric space `X`, if `0 < k ≤ J.card` for a candidate facility set `J : Finset X`,
then `farthestPointCenters dist id hS s₀ k` achieves covering radius at most
`2 * DiscreteCenter.pCenterOptVal dist S hS J k hk hkJ`. -/
theorem coveringRadius_farthestPoint_le_two_mul_pCenterOptVal [PseudoMetricSpace X]
    {S : Finset X} (hS : S.Nonempty) {s₀ : X} (hs₀ : s₀ ∈ S) {J : Finset X}
    {k : ℕ} (hk : 0 < k) (hkJ : k ≤ J.card) :
    coveringRadius dist S (farthestPointCenters dist id hS s₀ k) ≤
      2 * DiscreteCenter.pCenterOptVal dist S hS J k hk hkJ := by
  obtain ⟨C_opt, hCopt_feas, hCopt_eq⟩ :=
    DiscreteCenter.exists_isPCenterFeasible_serviceRadius_eq dist hS hk hkJ
  have hCopt_ne : C_opt.Nonempty := hCopt_feas.nonempty hk
  have hCopt_card : C_opt.card ≤ k := hCopt_feas.card_eq.le
  have hcov : coveringRadius dist S C_opt ≤
      DiscreteCenter.pCenterOptVal dist S hS J k hk hkJ := by
    rw [coveringRadius_eq_serviceRadius hS hCopt_ne, hCopt_eq]
  exact coveringRadius_farthestPoint_le_two_mul hS hs₀ hCopt_ne hCopt_card hcov

end GreedySequence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Sharpness

/-- A `Fin 3` metric distance witness on three points (`dist 0 1 = 1`, `dist 1 2 = 1`,
`dist 0 2 = 2`) where Gonzalez's $2$-approximation is exact (`r_greedy = 2 * r_opt = 2`) for
`k = 1` with `C_opt = {1}` (`r_opt = 1`), and budget `k = 1` cannot match `C_opt = {0, 1, 2}`
(`r_opt = 0`). -/
def finThreeFarthestWitnessDist (x y : Fin 3) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 2
  else 1

/-- Sharpness witness showing Gonzalez's factor-`2` bound is attained with equality (`2 = 2 * 1`)
on `finThreeFarthestWitnessDist` for `k = 1` and `Copt = {1}`. -/
theorem finThree_two_approx_sharp :
    let S : Finset (Fin 3) := Finset.univ
    let hS : S.Nonempty := Finset.univ_nonempty
    let Copt : Finset (Fin 3) := {1}
    Copt.Nonempty ∧ Copt.card ≤ 1 ∧
      coveringRadius finThreeFarthestWitnessDist S Copt = 1 ∧
      coveringRadius finThreeFarthestWitnessDist S
        (farthestPointCenters finThreeFarthestWitnessDist id hS 0 1) = 2 := by
  classical
  dsimp only
  have hcov1 : coveringRadius finThreeFarthestWitnessDist Finset.univ ({1} : Finset (Fin 3)) =
      1 := by
    apply le_antisymm
    · rw [coveringRadius_le_iff Finset.univ_nonempty]
      intro o _
      rw [pointSetDist_singleton]
      fin_cases o <;> norm_num [finThreeFarthestWitnessDist]
    · refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
        (S := Finset.univ) (C := {1}) (Finset.mem_univ (0 : Fin 3)))
      rw [pointSetDist_singleton]
      norm_num [finThreeFarthestWitnessDist]
  have hcov2 : coveringRadius finThreeFarthestWitnessDist Finset.univ
      (farthestPointCenters finThreeFarthestWitnessDist id Finset.univ_nonempty 0 1) = 2 := by
    rw [farthestPointCenters_one]
    apply le_antisymm
    · rw [coveringRadius_le_iff Finset.univ_nonempty]
      intro o _
      rw [pointSetDist_singleton]
      fin_cases o <;> norm_num [finThreeFarthestWitnessDist]
    · refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
        (S := Finset.univ) (C := {0}) (Finset.mem_univ (2 : Fin 3)))
      rw [pointSetDist_singleton]
      norm_num [finThreeFarthestWitnessDist]
  exact ⟨⟨1, by simp⟩, by simp, hcov1, hcov2⟩

/-- Budget-sharpness witness showing `1` center cannot achieve covering radius `< 1` on
`finThreeFarthestWitnessDist`, whereas `3` centers (`Copt = {0, 1, 2}`) achieve `0`. -/
theorem finThree_insufficient_budget_sharpness :
    let S : Finset (Fin 3) := Finset.univ
    let Copt : Finset (Fin 3) := {0, 1, 2}
    coveringRadius finThreeFarthestWitnessDist S Copt = 0 ∧
      ∀ C : Finset (Fin 3), C.Nonempty → C.card ≤ 1 →
        1 ≤ coveringRadius finThreeFarthestWitnessDist S C := by
  classical
  dsimp only
  refine ⟨le_antisymm ?_ ?_, fun C hCe hC ↦ ?_⟩
  · rw [coveringRadius_le_iff_exists Finset.univ_nonempty ⟨0, by simp⟩]
    intro o _
    refine ⟨o, ?_, by simp [finThreeFarthestWitnessDist]⟩
    fin_cases o <;> simp
  · refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
      (S := Finset.univ) (C := {0, 1, 2}) (Finset.mem_univ (0 : Fin 3)))
    rw [le_pointSetDist_iff ⟨0, by simp⟩]
    intro y _
    fin_cases y <;> norm_num [finThreeFarthestWitnessDist]
  · obtain ⟨c, hc⟩ := hCe
    have hCeq : C = {c} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ Finset.card_le_one.mp hC x hx c hc, fun hx ↦ hx ▸ hc⟩
    have hex : ∃ o : Fin 3, o ≠ c := by
      fin_cases c
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨o, ho⟩ := hex
    refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
      (S := Finset.univ) (C := C) (Finset.mem_univ o))
    rw [hCeq, pointSetDist_singleton]
    fin_cases o <;> fin_cases c <;> simp_all [finThreeFarthestWitnessDist]

end Sharpness

end Optimization
