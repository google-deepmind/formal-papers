/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases

/-!
# Steepest-Descent Binary Trust-Region Optimization

Reusable optimization infrastructure for steepest-descent trust-region methods on
`{0, 1}^N ⊆ ℝ^N`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Binary $\ell_1$-distance, flip gains, and linear model decomposition**: `binaryL1Dist`,
   `binaryFlipGain`, `binaryFlipVec`, `binaryL1Dist_eq_card_filter_ne`,
   `sum_mul_sub_eq_sum_binaryFlipGain`.
2. **Closed-form greedy binary $\ell_1$ knapsack solver**: `binaryNegFlipCoords`,
   `binaryKnapsackFlipSet` (selecting the `min ⌊Δ⌋₊ negCount` indices with `binaryFlipGain < 0`
   sorted ascending via `Tuple.sort`), `binaryKnapsackMin`, `isBinaryVec_binaryKnapsackMin`,
   `binaryL1Dist_binaryKnapsackMin_le`, `binaryKnapsackMin_isMinOn`, `isMinOn_binaryKnapsackMin`,
   `binaryKnapsackMin_nonpos`, `binaryKnapsackMin_eq_self_of_nonneg_gain`,
   `lt_zero_of_exists_neg_gain`.
3. **Steepest-descent binary trust-region state machine**: `BinaryTRState`, `binaryTRPredRed`,
   `binaryTRRatio`, `binaryTRStep`, `binaryTRRun`, `isBinaryVec_binaryTRRun`,
   `antitone_obj_binaryTRRun`, `obj_binaryTRStep_lt_of_pos_ratio`,
   `exists_radius_lt_one_binaryTRRun`, `oneOpt_at_termination`, `exists_termination_step_oneOpt`.
4. **Sharpness counterexamples on `Fin 3`**: sharpness of binarity, discrete floor halving and
   `st.radius < 2`, and `0 ≤ ρBar`.

## Main definitions

Inside `PaperLib.Optimization.BinaryTrustRegion`:

* `binaryL1Dist`, `binaryFlipGain`, `binaryFlipVec`: $\ell_1$-distance, coordinate flip gains,
  and subset flip operator on `Fin N → ℝ`.
* `binaryNegFlipCoords`, `binaryKnapsackFlipSet`, `binaryKnapsackMin`: greedy closed-form solver
  for the binary $\ell_1$ trust-region linear subproblem.
* `BinaryTRState`, `binaryTRPredRed`, `binaryTRRatio`, `binaryTRStep`, `binaryTRRun`:
  steepest-descent binary trust-region state machine and trajectory.

## Main results

* `binaryL1Dist_eq_card_filter_ne`, `sum_mul_sub_eq_sum_binaryFlipGain`: Hamming distance and
  linear-model flip-gain decomposition on `{0, 1}^N`.
* `binaryL1Dist_binaryKnapsackMin_le`, `binaryKnapsackMin_isMinOn`, `isMinOn_binaryKnapsackMin`,
  `binaryKnapsackMin_eq_self_iff_forall_nonneg_gain`: feasibility, global optimality, and
  first-order stationarity characterization of the greedy knapsack solver.
* `isBinaryVec_binaryTRRun`, `lt_of_pos_binaryTRRatio`, `obj_binaryTRStep_lt_of_pos_ratio`,
  `antitone_obj_binaryTRRun`, `exists_radius_lt_one_binaryTRRun`, `oneOpt_at_termination`,
  `exists_termination_step_oneOpt`: binary invariance, predicted/actual decrease on positive
  ratio steps, antitone objective descent, unconditional finite termination, and termination
  $1$-opt stationarity dichotomy.
* `not_binaryKnapsackMin_isMinOn_of_not_isBinaryVec_fin3`,
  `discrete_floor_halving_sharpness_fin3`, `neg_acceptance_threshold_nontermination_fin3`:
  sharpness counterexamples on `Fin 3`.

## References

* A. R. Conn, N. I. M. Gould, and Ph. L. Toint, *Trust-Region Methods*, MPS-SIAM Series on
  Optimization, SIAM, Philadelphia (2000), ISBN 978-0-89871-460-9.

## Tags

trust region, binary optimization, steepest descent, knapsack subproblem, finite termination
-/

public section

open Optimization

namespace PaperLib.Optimization.BinaryTrustRegion

/-! ### Binary $\ell_1$-distance, flip gains, and linear model decomposition -/

section BinaryL1AndFlipGain

/-- The coordinatewise $\ell_1$-distance `∑ i, |u i - v i|` on `Fin N → ℝ`. -/
@[expose]
noncomputable def binaryL1Dist {N : ℕ} (u v : Fin N → ℝ) : ℝ := ∑ i : Fin N, |u i - v i|

/-- Definitional unfolding of `binaryL1Dist`. -/
lemma binaryL1Dist_def {N : ℕ} (u v : Fin N → ℝ) :
    binaryL1Dist u v = ∑ i : Fin N, |u i - v i| := rfl

/-- Symmetry of `binaryL1Dist`. -/
theorem binaryL1Dist_symm {N : ℕ} (u v : Fin N → ℝ) : binaryL1Dist u v = binaryL1Dist v u :=
  Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (u i) (v i)

/-- Every vector has zero `binaryL1Dist` to itself. -/
@[simp, grind =] theorem binaryL1Dist_self {N : ℕ} (u : Fin N → ℝ) : binaryL1Dist u u = 0 := by
  simp [binaryL1Dist_def]

/-- `binaryL1Dist` is nonnegative. -/
theorem binaryL1Dist_nonneg {N : ℕ} (u v : Fin N → ℝ) : 0 ≤ binaryL1Dist u v :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i - v i)

/-- For binary `u` and `v`, `binaryL1Dist u v` equals the cardinality of `{i | u i ≠ v i}`. -/
theorem binaryL1Dist_eq_card_filter_ne {N : ℕ} {u v : Fin N → ℝ}
    (hu : IsBinaryVec u) (hv : IsBinaryVec v) :
    binaryL1Dist u v = ((Finset.univ.filter fun i ↦ u i ≠ v i).card : ℝ) := by
  rw [binaryL1Dist_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hu i with hui | hui <;> rcases hv i with hvi | hvi <;> simp [hui, hvi]

/-- Linear-model coordinate flip gain `(1 - 2 * v i) * g i` when flipping coordinate `i` of `v`. -/
@[expose]
def binaryFlipGain {N : ℕ} (v g : Fin N → ℝ) (i : Fin N) : ℝ := (1 - 2 * v i) * g i

/-- Definitional unfolding of `binaryFlipGain`. -/
lemma binaryFlipGain_def {N : ℕ} (v g : Fin N → ℝ) :
    binaryFlipGain v g = fun i ↦ (1 - 2 * v i) * g i := rfl

/-- Coordinate evaluation of `binaryFlipGain`. -/
lemma binaryFlipGain_apply {N : ℕ} (v g : Fin N → ℝ) (i : Fin N) :
    binaryFlipGain v g i = (1 - 2 * v i) * g i := rfl

/-- When `v i = 0`, flipping coordinate `i` changes the linear model by `g i`. -/
theorem binaryFlipGain_zero {N : ℕ} {v : Fin N → ℝ} (g : Fin N → ℝ) {i : Fin N}
    (h : v i = 0) : binaryFlipGain v g i = g i := by
  rw [binaryFlipGain_apply, h]; ring

/-- When `v i = 1`, flipping coordinate `i` changes the linear model by `-g i`. -/
theorem binaryFlipGain_one {N : ℕ} {v : Fin N → ℝ} (g : Fin N → ℝ) {i : Fin N}
    (h : v i = 1) : binaryFlipGain v g i = -g i := by
  rw [binaryFlipGain_apply, h]; ring

/-- Linear model decomposition on binary vectors: for `u, v ∈ {0, 1}^N`,
`∑ i, g i * (u i - v i)` equals the sum of `binaryFlipGain v g i` over `{i | u i ≠ v i}`. -/
theorem sum_mul_sub_eq_sum_binaryFlipGain {N : ℕ} {u v : Fin N → ℝ} (g : Fin N → ℝ)
    (hu : IsBinaryVec u) (hv : IsBinaryVec v) :
    ∑ i : Fin N, g i * (u i - v i) =
      ∑ i ∈ Finset.univ.filter fun i ↦ u i ≠ v i, binaryFlipGain v g i := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hu i with hui | hui <;> rcases hv i with hvi | hvi
  · simp [hui, hvi]
  · simp [hui, hvi, binaryFlipGain_one g hvi]
  · simp [hui, hvi, binaryFlipGain_zero g hvi]
  · simp [hui, hvi]

/-- Binary flip vector obtained from `v` by toggling `x i ↦ 1 - x i` on `S : Finset (Fin N)`. -/
@[expose]
def binaryFlipVec {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ S then 1 - v i else v i

/-- Definitional unfolding of `binaryFlipVec`. -/
lemma binaryFlipVec_def {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    binaryFlipVec v S = fun i ↦ if i ∈ S then 1 - v i else v i := rfl

/-- Coordinate evaluation of `binaryFlipVec`. -/
lemma binaryFlipVec_apply {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N))
    (i : Fin N) : binaryFlipVec v S i = if i ∈ S then 1 - v i else v i := rfl

/-- Flipping the empty coordinate set leaves `v` unchanged. -/
@[simp, grind =] lemma binaryFlipVec_empty {N : ℕ} (v : Fin N → ℝ) : binaryFlipVec v ∅ = v := by
  ext i; simp [binaryFlipVec_apply]

/-- Flipping any subset of coordinates preserves binarity. -/
theorem isBinaryVec_binaryFlipVec {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (S : Finset (Fin N)) : IsBinaryVec (binaryFlipVec v S) := fun i ↦ by
  rw [binaryFlipVec_apply]
  split_ifs
  · exact (hv i).elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h]))
  · exact hv i

/-- For binary `v`, the coordinates where `binaryFlipVec v S` differs from `v` are `S`. -/
lemma filter_ne_binaryFlipVec_self {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (S : Finset (Fin N)) : (Finset.univ.filter fun i ↦ binaryFlipVec v S i ≠ v i) = S := by
  ext i; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, binaryFlipVec_apply]
  split_ifs with hi
  · exact ⟨fun _ ↦ hi, fun _ ↦ by rcases hv i with hvi | hvi <;> rw [hvi] <;> norm_num⟩
  · simp [hi]

/-- Every binary vector `u` equals `binaryFlipVec v {i | u i ≠ v i}` when `v` is binary. -/
theorem eq_binaryFlipVec_filter_ne {N : ℕ} {u v : Fin N → ℝ}
    (hu : IsBinaryVec u) (hv : IsBinaryVec v) :
    u = binaryFlipVec v (Finset.univ.filter fun i ↦ u i ≠ v i) := by
  ext i; rw [binaryFlipVec_apply]; split_ifs with hne
  · rw [Finset.mem_filter] at hne
    rcases hu i with hui | hui <;> rcases hv i with hvi | hvi <;>
      first | exact absurd (hui.trans hvi.symm) hne.2 | (rw [hui, hvi]; norm_num)
  · rw [Finset.mem_filter] at hne; exact not_ne_iff.mp fun h ↦ hne ⟨Finset.mem_univ i, h⟩

/-- For binary `v`, `binaryL1Dist (binaryFlipVec v S) v` equals `S.card`. -/
theorem binaryL1Dist_binaryFlipVec_self {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (S : Finset (Fin N)) : binaryL1Dist (binaryFlipVec v S) v = (S.card : ℝ) := by
  rw [binaryL1Dist_eq_card_filter_ne (isBinaryVec_binaryFlipVec hv S) hv,
    filter_ne_binaryFlipVec_self hv S]

/-- Flipping `S` shifts the linear model by `∑ i ∈ S, binaryFlipGain v g i`. -/
theorem sum_mul_binaryFlipVec_sub {N : ℕ} (v g : Fin N → ℝ) (S : Finset (Fin N)) :
    ∑ i : Fin N, g i * (binaryFlipVec v S i - v i) = ∑ i ∈ S, binaryFlipGain v g i := by
  calc ∑ i : Fin N, g i * (binaryFlipVec v S i - v i)
      = ∑ i : Fin N, if i ∈ S then binaryFlipGain v g i else 0 := Finset.sum_congr rfl fun i _ ↦
        by simp only [binaryFlipVec_apply, binaryFlipGain_apply]; split_ifs <;> ring
    _ = ∑ i ∈ S, binaryFlipGain v g i := by rw [Finset.sum_ite_mem, Finset.univ_inter]

end BinaryL1AndFlipGain

/-! ### Closed-form greedy solver for the binary $\ell_1$ trust-region knapsack subproblem -/

section BinaryKnapsack

/-- Finite set of coordinates with strictly negative flip gain `binaryFlipGain v g i < 0`. -/
@[expose]
noncomputable def binaryNegFlipCoords {N : ℕ} (v g : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ binaryFlipGain v g i < 0

/-- Definitional unfolding of `binaryNegFlipCoords`. -/
lemma binaryNegFlipCoords_def {N : ℕ} (v g : Fin N → ℝ) :
    binaryNegFlipCoords v g = Finset.univ.filter fun i ↦ binaryFlipGain v g i < 0 := rfl

/-- Membership characterization for `binaryNegFlipCoords`. -/
@[simp, grind =] lemma mem_binaryNegFlipCoords_iff {N : ℕ} {v g : Fin N → ℝ} {i : Fin N} :
    i ∈ binaryNegFlipCoords v g ↔ binaryFlipGain v g i < 0 := by
  rw [binaryNegFlipCoords_def, Finset.mem_filter]; simp

/-- Closed-form optimal flip set for the binary $\ell_1$ trust-region knapsack subproblem,
selecting the `min ⌊Δ⌋₊ (binaryNegFlipCoords v g).card` coordinates with strictly negative
`binaryFlipGain v g i` sorted in ascending order via `Tuple.sort` (empty when `Δ < 1`). -/
@[expose]
noncomputable def binaryKnapsackFlipSet {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) : Finset (Fin N) :=
  (Finset.univ.filter fun j : Fin N ↦
    j.val < min ⌊Δ⌋₊ (binaryNegFlipCoords v g).card).image (Tuple.sort (binaryFlipGain v g))

/-- Definitional unfolding of `binaryKnapsackFlipSet`. -/
lemma binaryKnapsackFlipSet_def {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) :
    binaryKnapsackFlipSet v g Δ = (Finset.univ.filter fun j : Fin N ↦
      j.val < min ⌊Δ⌋₊ (binaryNegFlipCoords v g).card).image
      (Tuple.sort (binaryFlipGain v g)) := rfl

private lemma card_filter_sort_lt_zero {N : ℕ} (v g : Fin N → ℝ) :
    (Finset.univ.filter fun j : Fin N ↦
      binaryFlipGain v g (Tuple.sort (binaryFlipGain v g) j) < 0).card =
      (binaryNegFlipCoords v g).card := by
  let σ := Tuple.sort (binaryFlipGain v g)
  have hbij : (Finset.univ.filter fun j : Fin N ↦ binaryFlipGain v g (σ j) < 0) =
      (binaryNegFlipCoords v g).map σ.symm.toEmbedding := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, mem_binaryNegFlipCoords_iff]
    exact ⟨fun hj ↦ ⟨σ j, hj, σ.symm_apply_apply j⟩,
      fun ⟨i, hi, heq⟩ ↦ by simpa [σ, ← heq] using hi⟩
  rw [hbij, Finset.card_map]

private lemma card_filter_fin_val_lt {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.val < k).card = k := by
  have hbij : (Finset.univ.filter fun j : Fin N ↦ j.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma mem_binaryKnapsackFlipSet_iff {N : ℕ} {v g : Fin N → ℝ} {Δ : ℝ} {i : Fin N} :
    i ∈ binaryKnapsackFlipSet v g Δ ↔ ((Tuple.sort (binaryFlipGain v g)).symm i).val <
      min ⌊Δ⌋₊ (binaryNegFlipCoords v g).card := by
  rw [binaryKnapsackFlipSet_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ by simpa [← heq] using hj,
    fun hi ↦ ⟨_, hi, (Tuple.sort (binaryFlipGain v g)).apply_symm_apply i⟩⟩

/-- When `Δ < 1` (in particular, when `Δ < 0`), `⌊Δ⌋₊ = 0` and `binaryKnapsackFlipSet` is empty. -/
theorem binaryKnapsackFlipSet_of_lt_one {N : ℕ} (v g : Fin N → ℝ) {Δ : ℝ} (hΔ : Δ < 1) :
    binaryKnapsackFlipSet v g Δ = ∅ := by
  rw [binaryKnapsackFlipSet_def, Nat.floor_eq_zero.mpr hΔ, zero_min]; simp

/-- When `Δ < 0`, `binaryKnapsackFlipSet` is empty. -/
theorem binaryKnapsackFlipSet_of_neg {N : ℕ} (v g : Fin N → ℝ) {Δ : ℝ} (hΔ : Δ < 0) :
    binaryKnapsackFlipSet v g Δ = ∅ :=
  binaryKnapsackFlipSet_of_lt_one v g (hΔ.trans zero_lt_one)

/-- Exact cardinality of `binaryKnapsackFlipSet v g Δ`. -/
theorem card_binaryKnapsackFlipSet {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) :
    (binaryKnapsackFlipSet v g Δ).card = min ⌊Δ⌋₊ (binaryNegFlipCoords v g).card := by
  rw [binaryKnapsackFlipSet_def,
    Finset.card_image_of_injective _ (Tuple.sort (binaryFlipGain v g)).injective]
  exact card_filter_fin_val_lt (min_le_of_right_le
    (by simpa [Finset.card_fin] using Finset.card_le_univ (binaryNegFlipCoords v g)))

/-- The cardinality of `binaryKnapsackFlipSet v g Δ` is at most `⌊Δ⌋₊`. -/
theorem card_binaryKnapsackFlipSet_le_floor {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) :
    (binaryKnapsackFlipSet v g Δ).card ≤ ⌊Δ⌋₊ :=
  (card_binaryKnapsackFlipSet v g Δ).symm ▸ min_le_left _ _

/-- For `0 ≤ Δ`, the real cardinality of `binaryKnapsackFlipSet v g Δ` is at most `Δ`. -/
theorem card_binaryKnapsackFlipSet_le {N : ℕ} (v g : Fin N → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ((binaryKnapsackFlipSet v g Δ).card : ℝ) ≤ Δ :=
  (Nat.cast_le.mpr (card_binaryKnapsackFlipSet_le_floor v g Δ)).trans (Nat.floor_le hΔ)

/-- Every index selected by `binaryKnapsackFlipSet` has strictly negative flip gain. -/
theorem binaryKnapsackFlipSet_subset_neg {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) :
    binaryKnapsackFlipSet v g Δ ⊆ binaryNegFlipCoords v g := by
  intro i hi; rw [mem_binaryNegFlipCoords_iff]; rw [mem_binaryKnapsackFlipSet_iff] at hi
  let σ := Tuple.sort (binaryFlipGain v g)
  have hj_lt : (σ.symm i).val <
      (Finset.univ.filter fun r : Fin N ↦ binaryFlipGain v g (σ r) < 0).card := by
    rw [card_filter_sort_lt_zero]; exact lt_of_lt_of_le hi (min_le_right _ _)
  have hneg : (binaryFlipGain v g ∘ σ) (σ.symm i) < 0 :=
    (Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort (binaryFlipGain v g))).mp hj_lt
  simpa [σ] using hneg

/-- Every coordinate in `binaryKnapsackFlipSet v g Δ` has strictly negative flip gain. -/
theorem binaryFlipGain_neg_of_mem_binaryKnapsackFlipSet {N : ℕ} {v g : Fin N → ℝ} {Δ : ℝ}
    {i : Fin N} (hi : i ∈ binaryKnapsackFlipSet v g Δ) : binaryFlipGain v g i < 0 :=
  mem_binaryNegFlipCoords_iff.mp (binaryKnapsackFlipSet_subset_neg v g Δ hi)

/-- Selected indices in `binaryKnapsackFlipSet` have flip gains at most those of unselected
indices. -/
theorem binaryFlipGain_le_of_mem_notMem_binaryKnapsackFlipSet {N : ℕ} {v g : Fin N → ℝ} {Δ : ℝ}
    {i j : Fin N} (hi : i ∈ binaryKnapsackFlipSet v g Δ)
    (hj : j ∉ binaryKnapsackFlipSet v g Δ) :
    binaryFlipGain v g i ≤ binaryFlipGain v g j := by
  rw [mem_binaryKnapsackFlipSet_iff] at hi hj
  simpa using Tuple.monotone_sort (binaryFlipGain v g)
    (Fin.le_def.mpr (le_trans hi.le (Nat.le_of_not_lt hj)))

/-- When `Δ` is at least the number of strictly negative flip-gain coordinates,
`binaryKnapsackFlipSet` selects all of `binaryNegFlipCoords v g`. -/
theorem binaryKnapsackFlipSet_eq_neg_of_le {N : ℕ} (v g : Fin N → ℝ) {Δ : ℝ}
    (hΔ : ((binaryNegFlipCoords v g).card : ℝ) ≤ Δ) :
    binaryKnapsackFlipSet v g Δ = binaryNegFlipCoords v g := by
  apply Finset.eq_of_subset_of_card_le (binaryKnapsackFlipSet_subset_neg v g Δ)
  rw [card_binaryKnapsackFlipSet, min_eq_right (Nat.le_floor hΔ)]

/-- Uniqueness characterization when a strict threshold separates `S` from the rest of
`binaryNegFlipCoords v g`. -/
theorem binaryKnapsackFlipSet_eq_of_strict_cut {N : ℕ} {v g : Fin N → ℝ} {Δ : ℝ}
    {S : Finset (Fin N)} (hCard : S.card = min ⌊Δ⌋₊ (binaryNegFlipCoords v g).card)
    (hCut : ∀ i ∈ S, ∀ j ∈ binaryNegFlipCoords v g \ S,
      binaryFlipGain v g i < binaryFlipGain v g j) :
    binaryKnapsackFlipSet v g Δ = S := by
  by_contra hne
  have hCardEq := (card_binaryKnapsackFlipSet v g Δ).trans hCard.symm
  have h1 : (S \ binaryKnapsackFlipSet v g Δ).Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE
    exact hne (Finset.eq_of_subset_of_card_le hE hCardEq.le).symm
  have h2 : (binaryKnapsackFlipSet v g Δ \ S).Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE
    exact hne (Finset.eq_of_subset_of_card_le hE hCardEq.symm.le)
  rcases h1 with ⟨i, hi⟩; rcases h2 with ⟨j, hj⟩; rw [Finset.mem_sdiff] at hi hj
  have hjNeg : j ∈ binaryNegFlipCoords v g \ S :=
    Finset.mem_sdiff.mpr ⟨binaryKnapsackFlipSet_subset_neg v g Δ hj.1, hj.2⟩
  linarith [hCut i hi.1 j hjNeg, binaryFlipGain_le_of_mem_notMem_binaryKnapsackFlipSet hj.1 hi.2]

/-- Closed-form minimizer of the binary $\ell_1$ trust-region knapsack subproblem. -/
@[expose]
noncomputable def binaryKnapsackMin {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) : Fin N → ℝ :=
  binaryFlipVec v (binaryKnapsackFlipSet v g Δ)

/-- Definitional unfolding of `binaryKnapsackMin`. -/
lemma binaryKnapsackMin_def {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) :
    binaryKnapsackMin v g Δ = binaryFlipVec v (binaryKnapsackFlipSet v g Δ) := rfl

/-- Coordinate evaluation of `binaryKnapsackMin`. -/
lemma binaryKnapsackMin_apply {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) (i : Fin N) :
    binaryKnapsackMin v g Δ i = if i ∈ binaryKnapsackFlipSet v g Δ then 1 - v i else v i := rfl

/-- `binaryKnapsackMin v g Δ` is binary whenever `v` is binary. -/
theorem isBinaryVec_binaryKnapsackMin {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (g : Fin N → ℝ) (Δ : ℝ) : IsBinaryVec (binaryKnapsackMin v g Δ) :=
  isBinaryVec_binaryFlipVec hv (binaryKnapsackFlipSet v g Δ)

/-- Exact $\ell_1$ step length of `binaryKnapsackMin v g Δ` from binary `v`. -/
theorem binaryL1Dist_binaryKnapsackMin_eq {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (g : Fin N → ℝ) (Δ : ℝ) :
    binaryL1Dist (binaryKnapsackMin v g Δ) v = ((binaryKnapsackFlipSet v g Δ).card : ℝ) :=
  binaryL1Dist_binaryFlipVec_self hv (binaryKnapsackFlipSet v g Δ)

/-- Trust-region feasibility: for binary `v` and `0 ≤ Δ`,
`binaryL1Dist (binaryKnapsackMin v g Δ) v ≤ Δ`. -/
theorem binaryL1Dist_binaryKnapsackMin_le {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (g : Fin N → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    binaryL1Dist (binaryKnapsackMin v g Δ) v ≤ Δ := by
  rw [binaryL1Dist_binaryKnapsackMin_eq hv g Δ]; exact card_binaryKnapsackFlipSet_le v g hΔ

private lemma sum_sortPrefix_le_of_subset {N : ℕ} (f : Fin N → ℝ) (T : Finset (Fin N)) :
    ∑ i ∈ (Finset.univ.filter fun j : Fin N ↦ j.val < T.card).image (Tuple.sort f), f i ≤
      ∑ i ∈ T, f i := by
  let S₀ : Finset (Fin N) :=
    (Finset.univ.filter fun j : Fin N ↦ j.val < T.card).image (Tuple.sort f)
  have hS₀_card : S₀.card = T.card := by
    rw [Finset.card_image_of_injective _ (Tuple.sort f).injective,
      card_filter_fin_val_lt (by simpa [Finset.card_fin] using Finset.card_le_univ T)]
  by_cases hEmpty : (T \ S₀).Nonempty
  · rcases hEmpty with ⟨i₀, hi₀⟩; rw [Finset.mem_sdiff] at hi₀
    have hi₀_ge : T.card ≤ ((Tuple.sort f).symm i₀).val := by
      by_contra hlt; push Not at hlt; apply hi₀.2
      simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, hlt, (Tuple.sort f).apply_symm_apply i₀⟩
    let pivot : Fin N := ⟨T.card, lt_of_le_of_lt hi₀_ge ((Tuple.sort f).symm i₀).isLt⟩
    let c : ℝ := f (Tuple.sort f pivot)
    have hCardDiff : (S₀ \ T).card = (T \ S₀).card := by
      have h1 := Finset.card_sdiff_add_card_inter S₀ T
      have h2 := Finset.card_sdiff_add_card_inter T S₀
      rw [Finset.inter_comm T S₀] at h2; omega
    have hLeft : ∑ i ∈ S₀ \ T, f i ≤ ((S₀ \ T).card : ℝ) * c := by
      calc ∑ i ∈ S₀ \ T, f i
          ≤ ∑ _i ∈ S₀ \ T, c := Finset.sum_le_sum fun i hi ↦ by
            have hiS₀ := (Finset.mem_sdiff.mp hi).1
            simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hiS₀
            rcases hiS₀ with ⟨j, hj, rfl⟩
            exact Tuple.monotone_sort f (Fin.le_def.mpr hj.le)
        _ = ((S₀ \ T).card : ℝ) * c := by simp
    have hRight : ((T \ S₀).card : ℝ) * c ≤ ∑ i ∈ T \ S₀, f i := by
      calc ((T \ S₀).card : ℝ) * c = ∑ _i ∈ T \ S₀, c := by simp
        _ ≤ ∑ i ∈ T \ S₀, f i := Finset.sum_le_sum fun i hi ↦ by
            have hge : pivot ≤ (Tuple.sort f).symm i := by
              rw [Fin.le_def]; by_contra hlt; push Not at hlt
              apply (Finset.mem_sdiff.mp hi).2
              simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨_, hlt, (Tuple.sort f).apply_symm_apply i⟩
            simpa [c] using Tuple.monotone_sort f hge
    have hDiff : ∑ i ∈ S₀ \ T, f i ≤ ∑ i ∈ T \ S₀, f i := by
      rw [hCardDiff] at hLeft; exact hLeft.trans hRight
    linarith [Finset.sum_sdiff_sub_sum_sdiff (s₁ := S₀) (s₂ := T) (f := f)]
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
    exact le_of_eq (congrArg (fun s ↦ ∑ i ∈ s, f i)
      (Finset.eq_of_subset_of_card_le hEmpty hS₀_card.le).symm)

/-- Global optimality of `binaryKnapsackMin v g Δ` over binary `u` with `binaryL1Dist u v ≤ Δ`. -/
theorem binaryKnapsackMin_isMinOn {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (g : Fin N → ℝ) (Δ : ℝ) {u : Fin N → ℝ} (hu : IsBinaryVec u) (hΔ : binaryL1Dist u v ≤ Δ) :
    ∑ i : Fin N, g i * (binaryKnapsackMin v g Δ i - v i) ≤ ∑ i : Fin N, g i * (u i - v i) := by
  let S := binaryKnapsackFlipSet v g Δ
  let T := Finset.univ.filter fun i : Fin N ↦ u i ≠ v i
  rw [show ∑ i : Fin N, g i * (binaryKnapsackMin v g Δ i - v i) = ∑ i ∈ S, binaryFlipGain v g i from
      sum_mul_binaryFlipVec_sub v g S, sum_mul_sub_eq_sum_binaryFlipGain g hu hv]
  have hT_le : T.card ≤ ⌊Δ⌋₊ := Nat.le_floor (by rwa [← binaryL1Dist_eq_card_filter_ne hu hv])
  let Tneg := T.filter fun i ↦ binaryFlipGain v g i < 0
  have hTneg_sub_T : Tneg ⊆ T := Finset.filter_subset _ _
  have hTneg_le_T : ∑ i ∈ Tneg, binaryFlipGain v g i ≤ ∑ i ∈ T, binaryFlipGain v g i := by
    rw [← Finset.sum_sdiff hTneg_sub_T]
    have hNn : 0 ≤ ∑ i ∈ T \ Tneg, binaryFlipGain v g i := Finset.sum_nonneg fun i hi ↦
      le_of_not_gt fun hlt ↦ (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hlt⟩)
    linarith
  have hm_k : Tneg.card ≤ min ⌊Δ⌋₊ (binaryNegFlipCoords v g).card := le_min
    ((Finset.card_le_card hTneg_sub_T).trans hT_le) (Finset.card_le_card fun i hi ↦
      mem_binaryNegFlipCoords_iff.mpr (Finset.mem_filter.mp hi).2)
  let S₀ : Finset (Fin N) :=
    (Finset.univ.filter fun j : Fin N ↦ j.val < Tneg.card).image (Tuple.sort (binaryFlipGain v g))
  have hS₀_sub_S : S₀ ⊆ S := fun i hi ↦ by
    simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, hj, rfl⟩
    rw [mem_binaryKnapsackFlipSet_iff]; simpa using lt_of_lt_of_le hj hm_k
  have hS_le_S₀ : ∑ i ∈ S, binaryFlipGain v g i ≤ ∑ i ∈ S₀, binaryFlipGain v g i := by
    rw [← Finset.sum_sdiff hS₀_sub_S]
    have hNp : ∑ i ∈ S \ S₀, binaryFlipGain v g i ≤ 0 := Finset.sum_nonpos fun i hi ↦
      (binaryFlipGain_neg_of_mem_binaryKnapsackFlipSet (Finset.mem_sdiff.mp hi).1).le
    linarith
  exact hS_le_S₀.trans ((sum_sortPrefix_le_of_subset (binaryFlipGain v g) Tneg).trans hTneg_le_T)

/-- Set-theoretic `IsMinOn` formulation of global optimality of `binaryKnapsackMin v g Δ`. -/
theorem isMinOn_binaryKnapsackMin {N : ℕ} {v : Fin N → ℝ} (hv : IsBinaryVec v)
    (g : Fin N → ℝ) (Δ : ℝ) :
    IsMinOn (fun u ↦ ∑ i : Fin N, g i * (u i - v i))
      {u : Fin N → ℝ | IsBinaryVec u ∧ binaryL1Dist u v ≤ Δ} (binaryKnapsackMin v g Δ) :=
  fun _ hu ↦ binaryKnapsackMin_isMinOn hv g Δ hu.1 hu.2

/-- The linear model change achieved by `binaryKnapsackMin v g Δ` is always nonpositive. -/
theorem binaryKnapsackMin_nonpos {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ) :
    ∑ i : Fin N, g i * (binaryKnapsackMin v g Δ i - v i) ≤ 0 := by
  rw [binaryKnapsackMin_def, sum_mul_binaryFlipVec_sub]
  exact Finset.sum_nonpos fun i hi ↦ (binaryFlipGain_neg_of_mem_binaryKnapsackFlipSet hi).le

/-- When every coordinate has nonnegative flip gain, `binaryKnapsackMin v g Δ` returns `v`. -/
theorem binaryKnapsackMin_eq_self_of_nonneg_gain {N : ℕ} (v g : Fin N → ℝ) (Δ : ℝ)
    (hg : ∀ i : Fin N, 0 ≤ binaryFlipGain v g i) : binaryKnapsackMin v g Δ = v := by
  have hEmpty : binaryNegFlipCoords v g = ∅ := by
    ext i; simp only [mem_binaryNegFlipCoords_iff, Finset.notMem_empty, iff_false, not_lt]
    exact hg i
  have hSub := binaryKnapsackFlipSet_subset_neg v g Δ
  rw [hEmpty, Finset.subset_empty] at hSub; rw [binaryKnapsackMin_def, hSub, binaryFlipVec_empty]

private lemma binaryKnapsackFlipSet_nonempty {N : ℕ} (v g : Fin N → ℝ) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    {i₀ : Fin N} (hi₀ : binaryFlipGain v g i₀ < 0) :
    (binaryKnapsackFlipSet v g Δ).Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [card_binaryKnapsackFlipSet]
  exact le_min (Nat.le_floor (by exact_mod_cast hΔ))
    (Finset.card_pos.mpr ⟨i₀, mem_binaryNegFlipCoords_iff.mpr hi₀⟩)

/-- For `1 ≤ Δ`, `binaryKnapsackMin v g Δ = v` iff every coordinate has nonnegative flip gain. -/
theorem binaryKnapsackMin_eq_self_iff_forall_nonneg_gain {N : ℕ} (v g : Fin N → ℝ) {Δ : ℝ}
    (hΔ : 1 ≤ Δ) :
    binaryKnapsackMin v g Δ = v ↔ ∀ i : Fin N, 0 ≤ binaryFlipGain v g i := by
  refine ⟨fun heq i ↦ ?_, binaryKnapsackMin_eq_self_of_nonneg_gain v g Δ⟩
  by_contra hlt; push Not at hlt
  rcases binaryKnapsackFlipSet_nonempty v g hΔ hlt with ⟨j, hj⟩
  have hjNeg := binaryFlipGain_neg_of_mem_binaryKnapsackFlipSet hj
  have hNe : 1 - 2 * v j ≠ 0 := fun hzero ↦ by
    rw [binaryFlipGain_apply, hzero, zero_mul] at hjNeg; exact lt_irrefl (0 : ℝ) hjNeg
  have hCoord := congrFun heq j
  rw [binaryKnapsackMin_apply, ite_eq_left_of_eq_true _ _ (eq_true hj)] at hCoord
  exact hNe (by linarith)

/-- Whenever `1 ≤ Δ` and some coordinate has strictly negative flip gain, `binaryKnapsackMin v g Δ`
achieves strictly negative linear model change. -/
theorem lt_zero_of_exists_neg_gain {N : ℕ} (v g : Fin N → ℝ) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hg : ∃ i : Fin N, binaryFlipGain v g i < 0) :
    ∑ i : Fin N, g i * (binaryKnapsackMin v g Δ i - v i) < 0 := by
  rcases hg with ⟨i₀, hi₀⟩; rw [binaryKnapsackMin_def, sum_mul_binaryFlipVec_sub]
  have hPos : 0 < ∑ i ∈ binaryKnapsackFlipSet v g Δ, -binaryFlipGain v g i :=
    Finset.sum_pos (fun i hi ↦ neg_pos.mpr (binaryFlipGain_neg_of_mem_binaryKnapsackFlipSet hi))
      (binaryKnapsackFlipSet_nonempty v g hΔ hi₀)
  rw [Finset.sum_neg_distrib] at hPos; linarith

end BinaryKnapsack

/-! ### Steepest-descent binary trust-region state machine -/

section BinaryTRMachine

/-- Pure state of the steepest-descent binary trust-region algorithm: current iterate `x` and
trust-region radius `radius`. -/
@[ext]
structure BinaryTRState (N : ℕ) where
  /-- Current iterate vector in `ℝ^N`. -/
  x : Fin N → ℝ
  /-- Current $\ell_1$ trust-region radius. -/
  radius : ℝ

instance {N : ℕ} : Inhabited (BinaryTRState N) := ⟨⟨0, 0⟩⟩

/-- Predicted linear reduction `-(∑ i, grad st.x i * (vHat i - st.x i))` at state `st`. -/
@[expose]
noncomputable def binaryTRPredRed {N : ℕ} (grad : (Fin N → ℝ) → Fin N → ℝ)
    (st : BinaryTRState N) : ℝ :=
  -(∑ i : Fin N, grad st.x i * (binaryKnapsackMin st.x (grad st.x) st.radius i - st.x i))

/-- Definitional unfolding of `binaryTRPredRed`. -/
lemma binaryTRPredRed_def {N : ℕ} (grad : (Fin N → ℝ) → Fin N → ℝ) (st : BinaryTRState N) :
    binaryTRPredRed grad st = -(∑ i : Fin N, grad st.x i *
      (binaryKnapsackMin st.x (grad st.x) st.radius i - st.x i)) := rfl

/-- `binaryTRPredRed grad st` is always nonnegative. -/
theorem binaryTRPredRed_nonneg {N : ℕ} (grad : (Fin N → ℝ) → Fin N → ℝ)
    (st : BinaryTRState N) : 0 ≤ binaryTRPredRed grad st :=
  neg_nonneg.mpr (binaryKnapsackMin_nonpos st.x (grad st.x) st.radius)

/-- Guarded actual-to-predicted reduction ratio `(J st.x - J vHat) / predRed`, defaulting to `0`
when `predRed ≤ 0`. -/
@[expose]
noncomputable def binaryTRRatio {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (st : BinaryTRState N) : ℝ :=
  if binaryTRPredRed grad st ≤ 0 then 0
  else (J st.x - J (binaryKnapsackMin st.x (grad st.x) st.radius)) / binaryTRPredRed grad st

/-- Definitional unfolding of `binaryTRRatio`. -/
lemma binaryTRRatio_def {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    (st : BinaryTRState N) : binaryTRRatio J grad st = if binaryTRPredRed grad st ≤ 0 then 0 else
      (J st.x - J (binaryKnapsackMin st.x (grad st.x) st.radius)) / binaryTRPredRed grad st := rfl

/-- One transition step of the steepest-descent binary trust-region algorithm. When
`st.radius < 1`, the state is halted (`st`). Otherwise, it solves the binary knapsack subproblem,
evaluates the reduction ratio `ρ`, accepts and optionally doubles `radius` on `ρBar < ρ`,
accepts and preserves `radius` on `0 < ρ ≤ ρBar`, and rejects while setting
`radius := Int.floor (st.radius / 2)` otherwise. -/
@[expose]
noncomputable def binaryTRStep {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) (st : BinaryTRState N) : BinaryTRState N :=
  if st.radius < 1 then st
  else
    let vHat := binaryKnapsackMin st.x (grad st.x) st.radius
    let predRed := -(∑ i : Fin N, grad st.x i * (vHat i - st.x i))
    let actRed := J st.x - J vHat
    let ρ := if predRed ≤ 0 then 0 else actRed / predRed
    if ρBar < ρ then
      ⟨vHat, if binaryL1Dist vHat st.x = st.radius then 2 * st.radius else st.radius⟩
    else if 0 < ρ then ⟨vHat, st.radius⟩ else ⟨st.x, (Int.floor (st.radius / 2) : ℝ)⟩

/-- Definitional unfolding of `binaryTRStep`. -/
lemma binaryTRStep_def {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    (ρBar : ℝ) (st : BinaryTRState N) :
    binaryTRStep J grad ρBar st = if st.radius < 1 then st else
      let vHat := binaryKnapsackMin st.x (grad st.x) st.radius
      let ρ := binaryTRRatio J grad st
      if ρBar < ρ then
        ⟨vHat, if binaryL1Dist vHat st.x = st.radius then 2 * st.radius else st.radius⟩
      else if 0 < ρ then ⟨vHat, st.radius⟩ else ⟨st.x, (Int.floor (st.radius / 2) : ℝ)⟩ := rfl

/-- Halted trust-region transition when `st.radius < 1`. -/
@[simp, grind =] lemma binaryTRStep_of_radius_lt_one {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) {st : BinaryTRState N} (h : st.radius < 1) :
    binaryTRStep J grad ρBar st = st := by
  rw [binaryTRStep_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Strong-acceptance branch of `binaryTRStep` when `1 ≤ st.radius` and `ρBar < ρ`. -/
lemma binaryTRStep_of_accept_strong {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) {ρBar : ℝ} {st : BinaryTRState N}
    (hRad : 1 ≤ st.radius) (hρ : ρBar < binaryTRRatio J grad st) :
    binaryTRStep J grad ρBar st = ⟨binaryKnapsackMin st.x (grad st.x) st.radius,
      if binaryL1Dist (binaryKnapsackMin st.x (grad st.x) st.radius) st.x = st.radius then
        2 * st.radius else st.radius⟩ := by
  rw [binaryTRStep_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hRad)),
    ite_eq_left_of_eq_true _ _ (eq_true hρ)]

/-- Weak-acceptance branch of `binaryTRStep` when `1 ≤ st.radius` and `0 < ρ ≤ ρBar`. -/
lemma binaryTRStep_of_accept_weak {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) {ρBar : ℝ} {st : BinaryTRState N}
    (hRad : 1 ≤ st.radius) (hNotStrong : ¬ ρBar < binaryTRRatio J grad st)
    (hρ : 0 < binaryTRRatio J grad st) :
    binaryTRStep J grad ρBar st = ⟨binaryKnapsackMin st.x (grad st.x) st.radius, st.radius⟩ := by
  rw [binaryTRStep_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hRad)),
    ite_eq_right_of_eq_false _ _ (eq_false hNotStrong), ite_eq_left_of_eq_true _ _ (eq_true hρ)]

/-- Reject branch of `binaryTRStep` when `1 ≤ st.radius`, `ρ ≤ ρBar`, and `ρ ≤ 0`. -/
lemma binaryTRStep_of_reject {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) {ρBar : ℝ} {st : BinaryTRState N}
    (hRad : 1 ≤ st.radius) (hNotStrong : ¬ ρBar < binaryTRRatio J grad st)
    (hNotPos : ¬ 0 < binaryTRRatio J grad st) :
    binaryTRStep J grad ρBar st = ⟨st.x, (Int.floor (st.radius / 2) : ℝ)⟩ := by
  rw [binaryTRStep_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hRad)),
    ite_eq_right_of_eq_false _ _ (eq_false hNotStrong),
    ite_eq_right_of_eq_false _ _ (eq_false hNotPos)]

/-- `k`-step iteration of `binaryTRStep J grad ρBar` from initial state `st₀`. -/
@[expose]
noncomputable def binaryTRRun {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    (ρBar : ℝ) (st₀ : BinaryTRState N) (k : ℕ) : BinaryTRState N :=
  (binaryTRStep J grad ρBar)^[k] st₀

/-- Definitional unfolding of `binaryTRRun`. -/
lemma binaryTRRun_def {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    (ρBar : ℝ) (st₀ : BinaryTRState N) (k : ℕ) :
    binaryTRRun J grad ρBar st₀ k = (binaryTRStep J grad ρBar)^[k] st₀ := rfl

/-- Zero-step evaluation of `binaryTRRun`. -/
@[simp, grind =] lemma binaryTRRun_zero {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) (st₀ : BinaryTRState N) :
    binaryTRRun J grad ρBar st₀ 0 = st₀ := rfl

/-- Successor-step evaluation of `binaryTRRun`. -/
@[simp, grind =] lemma binaryTRRun_succ {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) (st₀ : BinaryTRState N) (k : ℕ) :
    binaryTRRun J grad ρBar st₀ (k + 1) =
      binaryTRStep J grad ρBar (binaryTRRun J grad ρBar st₀ k) :=
  Function.iterate_succ_apply' _ k st₀

/-- Single-step binary invariance of `binaryTRStep`. -/
theorem isBinaryVec_binaryTRStep {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    (ρBar : ℝ) {st : BinaryTRState N} (hx : IsBinaryVec st.x) :
    IsBinaryVec (binaryTRStep J grad ρBar st).x := by
  by_cases hRad : st.radius < 1
  · rwa [binaryTRStep_of_radius_lt_one J grad ρBar hRad]
  · have hGe : 1 ≤ st.radius := le_of_not_gt hRad
    by_cases hStrong : ρBar < binaryTRRatio J grad st
    · rw [binaryTRStep_of_accept_strong J grad hGe hStrong]
      exact isBinaryVec_binaryKnapsackMin hx (grad st.x) st.radius
    · by_cases hPos : 0 < binaryTRRatio J grad st
      · rw [binaryTRStep_of_accept_weak J grad hGe hStrong hPos]
        exact isBinaryVec_binaryKnapsackMin hx (grad st.x) st.radius
      · rwa [binaryTRStep_of_reject J grad hGe hStrong hPos]

/-- Trajectory binary invariance: every iterate `binaryTRRun J grad ρBar st₀ k` is binary. -/
theorem isBinaryVec_binaryTRRun {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    (ρBar : ℝ) {st₀ : BinaryTRState N} (hx₀ : IsBinaryVec st₀.x) (k : ℕ) :
    IsBinaryVec (binaryTRRun J grad ρBar st₀ k).x := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih => rw [binaryTRRun_succ]; exact isBinaryVec_binaryTRStep J grad ρBar ih

/-- Whenever `0 < binaryTRRatio J grad st`, the predicted linear reduction is strictly positive
and the knapsack trial step strictly decreases the objective. -/
theorem lt_of_pos_binaryTRRatio {N : ℕ} {J : (Fin N → ℝ) → ℝ}
    {grad : (Fin N → ℝ) → Fin N → ℝ} {st : BinaryTRState N} (hρ : 0 < binaryTRRatio J grad st) :
    0 < binaryTRPredRed grad st ∧ J (binaryKnapsackMin st.x (grad st.x) st.radius) < J st.x := by
  rw [binaryTRRatio_def] at hρ; split_ifs at hρ with hPred
  · exact absurd hρ (lt_irrefl 0)
  · exact ⟨lt_of_not_ge hPred,
      sub_pos.mp ((div_pos_iff_of_pos_right (lt_of_not_ge hPred)).mp hρ)⟩

/-- Strict objective decrease on any active step with `0 < binaryTRRatio J grad st`. -/
theorem obj_binaryTRStep_lt_of_pos_ratio {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) {st : BinaryTRState N}
    (hRad : 1 ≤ st.radius) (hρ : 0 < binaryTRRatio J grad st) :
    J (binaryTRStep J grad ρBar st).x < J st.x := by
  have hAct := (lt_of_pos_binaryTRRatio hρ).2
  by_cases hStrong : ρBar < binaryTRRatio J grad st
  · rwa [binaryTRStep_of_accept_strong J grad hRad hStrong]
  · rwa [binaryTRStep_of_accept_weak J grad hRad hStrong hρ]

/-- Single-step objective monotonicity whenever `0 ≤ ρBar`. -/
theorem obj_binaryTRStep_le {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    {ρBar : ℝ} (hρBar : 0 ≤ ρBar) (st : BinaryTRState N) :
    J (binaryTRStep J grad ρBar st).x ≤ J st.x := by
  by_cases hRad : st.radius < 1
  · rw [binaryTRStep_of_radius_lt_one J grad ρBar hRad]
  · have hGe : 1 ≤ st.radius := le_of_not_gt hRad
    by_cases hStrong : ρBar < binaryTRRatio J grad st
    · exact (obj_binaryTRStep_lt_of_pos_ratio J grad ρBar hGe (hρBar.trans_lt hStrong)).le
    · by_cases hPos : 0 < binaryTRRatio J grad st
      · exact (obj_binaryTRStep_lt_of_pos_ratio J grad ρBar hGe hPos).le
      · rw [binaryTRStep_of_reject J grad hGe hStrong hPos]

/-- Trajectory objective monotonicity: `k ↦ J (binaryTRRun J grad ρBar st₀ k).x` is antitone. -/
theorem antitone_obj_binaryTRRun {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    {ρBar : ℝ} (hρBar : 0 ≤ ρBar) (st₀ : BinaryTRState N) :
    Antitone (fun k ↦ J (binaryTRRun J grad ρBar st₀ k).x) :=
  antitone_nat_of_succ_le fun k ↦ by rw [binaryTRRun_succ]; exact obj_binaryTRStep_le J grad hρBar _

/-- One-step objective inequality along `binaryTRRun` when `0 ≤ ρBar`. -/
theorem obj_binaryTRRun_succ_le {N : ℕ} (J : (Fin N → ℝ) → ℝ) (grad : (Fin N → ℝ) → Fin N → ℝ)
    {ρBar : ℝ} (hρBar : 0 ≤ ρBar) (st₀ : BinaryTRState N) (k : ℕ) :
    J (binaryTRRun J grad ρBar st₀ (k + 1)).x ≤ J (binaryTRRun J grad ρBar st₀ k).x :=
  antitone_obj_binaryTRRun J grad hρBar st₀ (Nat.le_succ k)

/-- Strict objective decrease on an active step along `binaryTRRun` with `0 < binaryTRRatio`. -/
theorem obj_binaryTRRun_succ_lt_of_pos_ratio {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) (st₀ : BinaryTRState N) {k : ℕ}
    (hRad : 1 ≤ (binaryTRRun J grad ρBar st₀ k).radius)
    (hρ : 0 < binaryTRRatio J grad (binaryTRRun J grad ρBar st₀ k)) :
    J (binaryTRRun J grad ρBar st₀ (k + 1)).x < J (binaryTRRun J grad ρBar st₀ k).x := by
  rw [binaryTRRun_succ]; exact obj_binaryTRStep_lt_of_pos_ratio J grad ρBar hRad hρ

/-- Once the trust-region radius drops strictly below `1`, `binaryTRRun` remains stationary. -/
theorem binaryTRRun_eq_of_radius_lt_one {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) (st₀ : BinaryTRState N) {k : ℕ}
    (hHalt : (binaryTRRun J grad ρBar st₀ k).radius < 1) {m : ℕ} (hkm : k ≤ m) :
    binaryTRRun J grad ρBar st₀ m = binaryTRRun J grad ρBar st₀ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, binaryTRRun_succ, ih (Nat.le_add_right k d),
      binaryTRStep_of_radius_lt_one J grad ρBar hHalt]

private lemma finite_binaryVec (N : ℕ) : {x : Fin N → ℝ | IsBinaryVec x}.Finite := by
  refine (Set.finite_range fun b : Fin N → Bool ↦ fun i ↦ if b i then (1 : ℝ) else 0).subset ?_
  intro x hx; refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
  rcases hx i with h | h <;> simp [h]

/-- Unconditional finite termination: whenever `0 ≤ ρBar` and `IsBinaryVec st₀.x`, there exists
`k : ℕ` with `(binaryTRRun J grad ρBar st₀ k).radius < 1`. -/
theorem exists_radius_lt_one_binaryTRRun {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) {ρBar : ℝ} (hρBar : 0 ≤ ρBar)
    {st₀ : BinaryTRState N} (hx₀ : IsBinaryVec st₀.x) :
    ∃ k : ℕ, (binaryTRRun J grad ρBar st₀ k).radius < 1 := by
  classical
  by_contra hNoHalt; push Not at hNoHalt
  -- Step 1: Objective attains a minimum on the finite binary trajectory and stabilizes from `K₀`.
  let f : ℕ → ℝ := fun k ↦ J (binaryTRRun J grad ρBar st₀ k).x
  have hRangeFin : (Set.range f).Finite := ((finite_binaryVec N).image J).subset
    fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨_, isBinaryVec_binaryTRRun J grad ρBar hx₀ k, rfl⟩
  obtain ⟨y, ⟨K₀, rfl⟩, hyMin⟩ := Set.exists_min_image (Set.range f) id hRangeFin ⟨f 0, 0, rfl⟩
  have hAnti := antitone_obj_binaryTRRun J grad hρBar st₀
  have hConst : ∀ k ≥ K₀, f (k + 1) = f k := fun k hk ↦ by
    have hGe1 : f K₀ ≤ f (k + 1) := hyMin (f (k + 1)) ⟨k + 1, rfl⟩
    linarith [hAnti (Nat.le_succ k), hGe1, hAnti hk]
  -- Step 2: Every step from `K₀` onward must take the reject branch and floor-halve `radius`.
  have hReject : ∀ k ≥ K₀, (binaryTRRun J grad ρBar st₀ (k + 1)).radius =
      (Int.floor ((binaryTRRun J grad ρBar st₀ k).radius / 2) : ℝ) := fun k hk ↦ by
    have hRad := hNoHalt k
    have hNotPos : ¬ 0 < binaryTRRatio J grad (binaryTRRun J grad ρBar st₀ k) := fun hp ↦
      ne_of_lt (obj_binaryTRRun_succ_lt_of_pos_ratio J grad ρBar st₀ hRad hp) (hConst k hk)
    rw [binaryTRRun_succ, binaryTRStep_of_reject J grad hRad
      (fun hs ↦ hNotPos (hρBar.trans_lt hs)) hNotPos]
  -- Step 3: Discrete floor halving strictly decreases a natural radius `n₀` to `0`, contradiction.
  let n₀ : ℕ := (Int.floor ((binaryTRRun J grad ρBar st₀ K₀).radius / 2)).toNat
  have hn₀ : (binaryTRRun J grad ρBar st₀ (K₀ + 1)).radius = (n₀ : ℝ) := by
    rw [hReject K₀ le_rfl]
    exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith [hNoHalt K₀]))).symm
  have hNatSeq : ∀ j : ℕ, ∃ n : ℕ,
      (binaryTRRun J grad ρBar st₀ (K₀ + 1 + j)).radius = (n : ℝ) ∧ n ≤ n₀ - j := fun j ↦ by
    induction j with
    | zero => exact ⟨n₀, hn₀, le_rfl⟩
    | succ j ih =>
      rcases ih with ⟨n, hnEq, hnLe⟩
      have hOneLeN : 1 ≤ n := by exact_mod_cast hnEq ▸ hNoHalt (K₀ + 1 + j)
      rw [← Nat.add_assoc, hReject (K₀ + 1 + j) (by omega), hnEq]
      let nNext : ℕ := (Int.floor ((n : ℝ) / 2)).toNat
      have hnNextEq : (Int.floor ((n : ℝ) / 2) : ℝ) = (nNext : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))).symm
      have hnNextLt : nNext < n := by
        refine Nat.cast_lt.mp (lt_of_le_of_lt ?_ (by
          linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hOneLeN] : (n : ℝ) / 2 < (n : ℝ)))
        rw [← hnNextEq]; exact Int.floor_le _
      exact ⟨nNext, hnNextEq, by omega⟩
  rcases hNatSeq n₀ with ⟨nEnd, hnEndEq, hnEndLe⟩
  have hZero : nEnd = 0 := Nat.eq_zero_of_le_zero (by omega)
  have hContra := hNoHalt (K₀ + 1 + n₀)
  rw [hnEndEq, hZero, Nat.cast_zero] at hContra; linarith

private lemma binaryTRStep_eq_reject_of_halting {N : ℕ} {J : (Fin N → ℝ) → ℝ}
    {grad : (Fin N → ℝ) → Fin N → ℝ} {ρBar : ℝ} {st : BinaryTRState N}
    (hRad : 1 ≤ st.radius) (hHalt : (binaryTRStep J grad ρBar st).radius < 1) :
    ¬ ρBar < binaryTRRatio J grad st ∧ ¬ 0 < binaryTRRatio J grad st ∧
      binaryTRStep J grad ρBar st = ⟨st.x, (Int.floor (st.radius / 2) : ℝ)⟩ := by
  have hNotStrong : ¬ ρBar < binaryTRRatio J grad st := fun hs ↦ by
    rw [binaryTRStep_of_accept_strong J grad hRad hs] at hHalt
    dsimp only at hHalt; split_ifs at hHalt <;> linarith
  have hNotPos : ¬ 0 < binaryTRRatio J grad st := fun hp ↦ by
    rw [binaryTRStep_of_accept_weak J grad hRad hNotStrong hp] at hHalt
    dsimp only at hHalt; linarith
  exact ⟨hNotStrong, hNotPos, binaryTRStep_of_reject J grad hRad hNotStrong hNotPos⟩

/-- One-step termination characterization: whenever `1 ≤ st.radius` and
`(binaryTRStep J grad ρBar st).radius < 1`, we have `st.radius < 2` and either every coordinate has
nonnegative flip gain or `0 < binaryTRPredRed grad st` and `J st.x ≤ J vHat`. -/
theorem oneOpt_at_termination {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) (ρBar : ℝ) {st : BinaryTRState N}
    (hRad : 1 ≤ st.radius) (hHalt : (binaryTRStep J grad ρBar st).radius < 1) :
    st.radius < 2 ∧
      ((∀ i : Fin N, 0 ≤ binaryFlipGain st.x (grad st.x) i) ∨
        (0 < binaryTRPredRed grad st ∧
          J st.x ≤ J (binaryKnapsackMin st.x (grad st.x) st.radius))) := by
  obtain ⟨_, hNotPos, hRej⟩ := binaryTRStep_eq_reject_of_halting hRad hHalt
  rw [hRej] at hHalt; dsimp only at hHalt
  have hFloorLe : (Int.floor (st.radius / 2) : ℝ) ≤ 0 := by
    have hlt : Int.floor (st.radius / 2) < 1 := by exact_mod_cast hHalt
    exact_mod_cast (by omega : Int.floor (st.radius / 2) ≤ 0)
  refine ⟨by linarith [Int.lt_floor_add_one (st.radius / 2)], ?_⟩
  by_cases hPred : binaryTRPredRed grad st ≤ 0
  · left; by_contra hExistsNeg; push Not at hExistsNeg
    have hLt := lt_zero_of_exists_neg_gain st.x (grad st.x) hRad hExistsNeg
    rw [binaryTRPredRed_def] at hPred; linarith
  · right; have hPredPos : 0 < binaryTRPredRed grad st := lt_of_not_ge hPred
    have hRatioLe : binaryTRRatio J grad st ≤ 0 := le_of_not_gt hNotPos
    rw [binaryTRRatio_def, ite_eq_right_of_eq_false _ _ (eq_false hPred)] at hRatioLe
    refine ⟨hPredPos, ?_⟩
    rcases div_nonpos_iff.mp hRatioLe with ⟨_, hDenLe⟩ | ⟨hNumLe, _⟩
    · exact absurd hDenLe (not_le.mpr hPredPos)
    · linarith

/-- Full trajectory termination theorem: starting from binary `st₀.x` with `1 ≤ st₀.radius` and
`0 ≤ ρBar`, there is a first halting transition index `k` satisfying `oneOpt_at_termination`. -/
theorem exists_termination_step_oneOpt {N : ℕ} (J : (Fin N → ℝ) → ℝ)
    (grad : (Fin N → ℝ) → Fin N → ℝ) {ρBar : ℝ} (hρBar : 0 ≤ ρBar)
    {st₀ : BinaryTRState N} (hx₀ : IsBinaryVec st₀.x) (hRad₀ : 1 ≤ st₀.radius) :
    ∃ k : ℕ,
      let stk := binaryTRRun J grad ρBar st₀ k
      let stk1 := binaryTRRun J grad ρBar st₀ (k + 1)
      IsBinaryVec stk.x ∧ 1 ≤ stk.radius ∧ stk.radius < 2 ∧ stk1.radius < 1 ∧
        stk1.x = stk.x ∧ J stk.x ≤ J st₀.x ∧
          ((∀ i : Fin N, 0 ≤ binaryFlipGain stk.x (grad stk.x) i) ∨
            (0 < binaryTRPredRed grad stk ∧
              J stk.x ≤ J (binaryKnapsackMin stk.x (grad stk.x) stk.radius))) := by
  classical
  have hEx := exists_radius_lt_one_binaryTRRun J grad hρBar hx₀
  let m : ℕ := Nat.find hEx
  have hmHalt : (binaryTRRun J grad ρBar st₀ m).radius < 1 := Nat.find_spec hEx
  have hmPos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, binaryTRRun_zero] at hmHalt; linarith
  let k : ℕ := m - 1; have hkSucc : k + 1 = m := Nat.sub_add_cancel hmPos
  have hkGe : 1 ≤ (binaryTRRun J grad ρBar st₀ k).radius := by
    by_contra hlt; exact Nat.find_min hEx (by omega : k < m) (not_le.mp hlt)
  have hHaltStep : (binaryTRStep J grad ρBar (binaryTRRun J grad ρBar st₀ k)).radius < 1 := by
    rwa [← binaryTRRun_succ, hkSucc]
  obtain ⟨hLt2, hDich⟩ := oneOpt_at_termination J grad ρBar hkGe hHaltStep
  obtain ⟨_, _, hRej⟩ := binaryTRStep_eq_reject_of_halting hkGe hHaltStep
  exact ⟨k, isBinaryVec_binaryTRRun J grad ρBar hx₀ k, hkGe, hLt2, by rwa [hkSucc],
    by rw [binaryTRRun_succ, hRej], antitone_obj_binaryTRRun J grad hρBar st₀ (Nat.zero_le k),
    hDich⟩

end BinaryTRMachine

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

private lemma vec3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma fin3_singleton_step_eval {J : (Fin 3 → ℝ) → ℝ} {grad : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x : Fin 3 → ℝ} {r : ℝ} {i₀ : Fin 3} (vHat : Fin 3 → ℝ) (pred act : ℝ)
    (hFlip : binaryKnapsackFlipSet x (grad x) r = {i₀})
    (hMin : vHat 0 = binaryFlipVec x {i₀} 0 ∧ vHat 1 = binaryFlipVec x {i₀} 1 ∧
      vHat 2 = binaryFlipVec x {i₀} 2)
    (hPred : -(grad x 0 * (vHat 0 - x 0) + grad x 1 * (vHat 1 - x 1) +
      grad x 2 * (vHat 2 - x 2)) = pred)
    (hPredPos : 0 < pred) (hAct : J x - J vHat = act) :
    binaryKnapsackMin x (grad x) r = vHat ∧ binaryTRPredRed grad ⟨x, r⟩ = pred ∧
      binaryTRRatio J grad ⟨x, r⟩ = act / pred := by
  have hMinEq : binaryKnapsackMin x (grad x) r = vHat := by
    rw [binaryKnapsackMin_def, hFlip]; exact (vec3_ext hMin.1 hMin.2.1 hMin.2.2).symm
  have hPredEq : binaryTRPredRed grad ⟨x, r⟩ = pred := by
    rw [binaryTRPredRed_def, hMinEq, Fin.sum_univ_three]; simpa [add_assoc] using hPred
  refine ⟨hMinEq, hPredEq, ?_⟩
  rw [binaryTRRatio_def, hPredEq, ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hPredPos)),
    hMinEq, hAct]

/-- Private positive multi-step descent and finite-termination witness on `Fin 3`. -/
private theorem binaryTRRun_fin3_descent_witness :
    let J : (Fin 3 → ℝ) → ℝ := fun x ↦ (x 0 + x 1 - 1) ^ 2 + x 2 ^ 2 - (5 / 4 : ℝ) * x 2 + x 0
    let grad : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x i ↦
      if i = 0 then 2 * (x 0 + x 1 - 1) + 1
      else if i = 1 then 2 * (x 0 + x 1 - 1) else 2 * x 2 - 5 / 4
    let ρBar : ℝ := 1 / 3; let st₀ : BinaryTRState 3 := ⟨0, 1⟩
    let st4 := binaryTRRun J grad ρBar st₀ 4
    IsBinaryVec st₀.x ∧ (binaryTRRun J grad ρBar st₀ 1).radius = 2 ∧
      (binaryTRRun J grad ρBar st₀ 2).x = (fun i : Fin 3 ↦ if i = 0 then 0 else 1) ∧
      st4.radius < 1 ∧ IsBinaryVec st4.x ∧
      st4.x = (fun i : Fin 3 ↦ if i = 0 then 0 else 1) ∧
      J st4.x < J st₀.x ∧ (∀ u : Fin 3 → ℝ, IsBinaryVec u → J st4.x ≤ J u) := by
  intro J grad ρBar st₀ st4
  let x1 : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let x2 : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hFlip0 : binaryKnapsackFlipSet st₀.x (grad st₀.x) 1 = {1} := by
    refine binaryKnapsackFlipSet_eq_of_strict_cut ?_ ?_
    · have hNeg : binaryNegFlipCoords st₀.x (grad st₀.x) = Finset.univ := by
        ext i; fin_cases i <;> simp [mem_binaryNegFlipCoords_iff, binaryFlipGain_apply, st₀, grad]
      rw [hNeg, Finset.card_univ, Fintype.card_fin]; norm_num
    · intro i hi j hj; obtain rfl : i = 1 := Finset.mem_singleton.mp hi
      simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_binaryNegFlipCoords_iff] at hj
      fin_cases j
      · simp [binaryFlipGain_apply, st₀, grad]
      · exact absurd rfl hj.2
      · simp only [binaryFlipGain_apply, st₀, grad, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        norm_num
  obtain ⟨hMin0, _, hRatio0⟩ := fin3_singleton_step_eval (J := J) (grad := grad) x1 2 1 hFlip0
    ⟨by simp [st₀, x1, binaryFlipVec_apply], by simp [st₀, x1, binaryFlipVec_apply],
      by simp [st₀, x1, binaryFlipVec_apply]⟩ (by simp [st₀, x1, grad])
    (by norm_num) (by simp [J, st₀, x1])
  have hStep0 : binaryTRRun J grad ρBar st₀ 1 = ⟨x1, 2⟩ := by
    have hD0 : binaryL1Dist x1 st₀.x = 1 := by
      rw [binaryL1Dist_def, Fin.sum_univ_three]; simp [st₀, x1]
    rw [binaryTRRun_succ, binaryTRRun_zero, binaryTRStep_of_accept_strong J grad
      (le_rfl : (1 : ℝ) ≤ st₀.radius) (by rw [hRatio0]; norm_num), hMin0, hD0]; simp [st₀]
  have hFlip1 : binaryKnapsackFlipSet x1 (grad x1) 2 = {2} := by
    have hNeg : binaryNegFlipCoords x1 (grad x1) = {2} := by
      ext i; fin_cases i <;> simp [mem_binaryNegFlipCoords_iff, binaryFlipGain_apply, x1, grad]
    rw [binaryKnapsackFlipSet_eq_neg_of_le _ _ (by rw [hNeg]; norm_num), hNeg]
  obtain ⟨hMin1, _, hRatio1⟩ := fin3_singleton_step_eval (J := J) (grad := grad) x2 (5 / 4) (1 / 4)
    hFlip1 ⟨by simp [x1, x2, binaryFlipVec_apply], by simp [x1, x2, binaryFlipVec_apply],
      by simp [x1, x2, binaryFlipVec_apply]⟩ (by simp [x1, x2, grad])
    (by norm_num)
    (by simp only [J, x1, x2, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num)
  have hStep1 : binaryTRRun J grad ρBar st₀ 2 = ⟨x2, 2⟩ := by
    rw [binaryTRRun_succ, hStep0, binaryTRStep_of_accept_weak J grad (by norm_num)
      (by rw [hRatio1]; norm_num) (by rw [hRatio1]; norm_num), hMin1]
  have hRatio2 : ∀ r : ℝ, 1 ≤ r → binaryTRRatio J grad ⟨x2, r⟩ = (-1 / 4) / (3 / 4) := fun r hr ↦ by
    have hNeg2 : binaryNegFlipCoords x2 (grad x2) = {2} := by
      ext i; fin_cases i <;>
        simp only [mem_binaryNegFlipCoords_iff, binaryFlipGain_apply, x2, grad, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, Finset.mem_singleton]
      · simp
      · simp
      · norm_num
    have hFlip2 : binaryKnapsackFlipSet x2 (grad x2) r = {2} := by
      rw [binaryKnapsackFlipSet_eq_neg_of_le _ _ (by rw [hNeg2]; simpa using hr), hNeg2]
    exact (fin3_singleton_step_eval (J := J) (grad := grad) x1 (3 / 4) (-1 / 4) hFlip2
      ⟨by simp [x1, x2, binaryFlipVec_apply], by simp [x1, x2, binaryFlipVec_apply],
        by simp [x1, x2, binaryFlipVec_apply]⟩
      (by simp only [x2, x1, grad, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num)
      (by norm_num)
      (by simp only [J, x2, x1, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num)).2.2
  have hStep2 : binaryTRRun J grad ρBar st₀ 3 = ⟨x2, 1⟩ := by
    rw [binaryTRRun_succ, hStep1, binaryTRStep_of_reject J grad (by norm_num)
      (by rw [hRatio2 2 (by norm_num)]; norm_num) (by rw [hRatio2 2 (by norm_num)]; norm_num)]
    norm_num
  have hStep3 : st4 = ⟨x2, 0⟩ := by
    rw [show st4 = binaryTRRun J grad ρBar st₀ 4 from rfl, binaryTRRun_succ, hStep2,
      binaryTRStep_of_reject J grad (le_rfl : (1 : ℝ) ≤ 1)
        (by rw [hRatio2 1 le_rfl]; norm_num) (by rw [hRatio2 1 le_rfl]; norm_num)]; norm_num
  have hOpt : ∀ u : Fin 3 → ℝ, IsBinaryVec u → J x2 ≤ J u := fun u hu ↦ by
    rcases hu 0 with h0 | h0 <;> rcases hu 1 with h1 | h1 <;> rcases hu 2 with h2 | h2 <;>
      simp only [J, x2, h0, h1, h2, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> norm_num
  refine ⟨isBinaryVec_zero, by rw [hStep0], by rw [hStep1], by rw [hStep3]; norm_num,
    by rw [hStep3]; exact fun i ↦ by fin_cases i <;> simp [x2], by rw [hStep3],
    by rw [hStep3]; dsimp only [J, x2, st₀]; norm_num, fun u hu ↦ by rw [hStep3]; exact hOpt u hu⟩

/-- Sharpness of `IsBinaryVec` on `Fin 3`: at `v = (1 / 2, 0, 0)` with `g = (-2, 0, 0)` and
`Δ = 1`, `binaryKnapsackMin v g 1 = v` gives zero model change while `u = (1, 0, 0)` is binary
with `binaryL1Dist u v ≤ 1` and strictly lower model value `-1 < 0`, and
`binaryL1Dist (binaryFlipVec v {0}) v ≠ ({0} : Finset (Fin 3)).card`. -/
theorem not_binaryKnapsackMin_isMinOn_of_not_isBinaryVec_fin3 :
    let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let g : Fin 3 → ℝ := fun i ↦ if i = 0 then -2 else 0
    let u : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    ¬ IsBinaryVec v ∧ IsBinaryVec u ∧ binaryL1Dist u v ≤ 1 ∧
      ∑ i : Fin 3, g i * (u i - v i) < ∑ i : Fin 3, g i * (binaryKnapsackMin v g 1 i - v i) ∧
      binaryL1Dist (binaryFlipVec v {0}) v ≠ (({0} : Finset (Fin 3)).card : ℝ) := by
  intro v g u
  have hMinSelf : binaryKnapsackMin v g 1 = v := binaryKnapsackMin_eq_self_of_nonneg_gain v g 1
    (fun i ↦ by fin_cases i <;> simp [binaryFlipGain_apply, v, g])
  refine ⟨fun h ↦ by have h0 := h 0; simp [v] at h0, fun i ↦ by fin_cases i <;> simp [u],
    by
      rw [binaryL1Dist_def, Fin.sum_univ_three]
      simp only [u, v, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      norm_num,
    by
      rw [hMinSelf, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [u, v, g, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      norm_num,
    by
      rw [binaryL1Dist_def, Fin.sum_univ_three]
      simp only [v, binaryFlipVec_apply, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      norm_num⟩

/-- Sharpness of discrete floor radius halving and `st.radius < 2` at termination:
`Int.floor (1 / 2) = 0 < 1` halts in one step while continuous halving `(1 / 2) ^ k > 0` for all
`k`; moreover on `Fin 3` with `J = 0`, `grad = 0`, `ρBar = 0`, rejecting at `radius = 2` gives
`radius = 1 ≥ 1` while `radius = 3 / 2` gives `radius = 0 < 1`. -/
theorem discrete_floor_halving_sharpness_fin3 :
    (Int.floor ((1 : ℝ) / 2) : ℝ) < 1 ∧ (∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k) ∧
      (1 : ℝ) ≤ (binaryTRStep (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) (fun _ _ ↦ 0) 0 ⟨0, 2⟩).radius ∧
      (binaryTRStep (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) (fun _ _ ↦ 0) 0 ⟨0, 3 / 2⟩).radius < 1 := by
  let J0 : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0; let g0 : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ ↦ 0
  have hR : ∀ r : ℝ, binaryTRRatio J0 g0 ⟨0, r⟩ = 0 := fun r ↦ by
    simp [binaryTRRatio_def, binaryTRPredRed_def, g0]
  refine ⟨by norm_num, fun k ↦ by positivity, ?_, ?_⟩
  · rw [binaryTRStep_of_reject J0 g0 (by norm_num : (1 : ℝ) ≤ 2) (by rw [hR]; norm_num)
      (by rw [hR]; norm_num)]; norm_num
  · rw [binaryTRStep_of_reject J0 g0 (by norm_num : (1 : ℝ) ≤ 3 / 2) (by rw [hR]; norm_num)
      (by rw [hR]; norm_num)]; norm_num

/-- Sharpness of `0 ≤ ρBar` on `Fin 3`: when `ρBar = -1`, taking `J x = (1 / 2) * x 0` and
exact flipping gradient `grad x = fun i ↦ if i = 0 then (if x 0 = 0 then -1 else 1) else 0`
from `st₀ = ⟨0, 1⟩` causes step `0` to accept an objective-increasing move and `binaryTRRun` to
oscillate forever with `1 ≤ (run k).radius` for every `k : ℕ`. -/
theorem neg_acceptance_threshold_nontermination_fin3 :
    let J : (Fin 3 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0
    let grad : (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun x i ↦ if i = 0 then (if x 0 = 0 then -1 else 1) else 0
    let st₀ : BinaryTRState 3 := ⟨0, 1⟩
    let x1 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    J st₀.x < J (binaryTRRun J grad (-1) st₀ 1).x ∧
      ∀ k : ℕ, binaryTRRun J grad (-1) st₀ (2 * k) = ⟨0, if k = 0 then 1 else 2⟩ ∧
        binaryTRRun J grad (-1) st₀ (2 * k + 1) = ⟨x1, 2⟩ ∧
        1 ≤ (binaryTRRun J grad (-1) st₀ k).radius := by
  intro J grad st₀ x1
  have hStepZero : ∀ r : ℝ, 1 ≤ r →
      binaryTRStep J grad (-1) ⟨0, r⟩ = ⟨x1, if 1 = r then 2 * r else r⟩ := fun r hr ↦ by
    have hNeg : binaryNegFlipCoords 0 (grad 0) = {0} := by
      ext i; fin_cases i <;> simp [mem_binaryNegFlipCoords_iff, binaryFlipGain_apply, grad]
    have hFlip : binaryKnapsackFlipSet 0 (grad 0) r = {0} := by
      rw [binaryKnapsackFlipSet_eq_neg_of_le _ _ (by rw [hNeg]; simpa using hr), hNeg]
    obtain ⟨hMin, _, hRatio⟩ := fin3_singleton_step_eval (J := J) (grad := grad) x1 1 (-1 / 2)
      hFlip ⟨by simp [x1, binaryFlipVec_apply], by simp [x1, binaryFlipVec_apply],
        by simp [x1, binaryFlipVec_apply]⟩ (by simp [grad, x1])
      (by norm_num)
      (by simp only [J, x1, Pi.zero_apply, ↓reduceIte]; norm_num)
    rw [binaryTRStep_of_accept_strong J grad hr (by rw [hRatio]; norm_num), hMin,
      show binaryL1Dist x1 0 = 1 by rw [binaryL1Dist_def, Fin.sum_univ_three]; simp [x1]]
  have hStepOne : binaryTRStep J grad (-1) ⟨x1, 2⟩ = ⟨0, 2⟩ := by
    have hNeg : binaryNegFlipCoords x1 (grad x1) = {0} := by
      ext i; fin_cases i <;> simp [mem_binaryNegFlipCoords_iff, binaryFlipGain_apply, grad, x1]
    have hFlip : binaryKnapsackFlipSet x1 (grad x1) 2 = {0} := by
      rw [binaryKnapsackFlipSet_eq_neg_of_le _ _ (by rw [hNeg]; norm_num), hNeg]
    obtain ⟨hMin, _, hRatio⟩ := fin3_singleton_step_eval (J := J) (grad := grad) 0 1 (1 / 2)
      hFlip ⟨by simp [x1, binaryFlipVec_apply], by simp [x1, binaryFlipVec_apply],
        by simp [x1, binaryFlipVec_apply]⟩ (by simp [grad, x1])
      (by norm_num) (by simp [J, x1])
    rw [binaryTRStep_of_accept_strong J grad (by norm_num) (by rw [hRatio]; norm_num), hMin,
      show binaryL1Dist 0 x1 = 1 by rw [binaryL1Dist_def, Fin.sum_univ_three]; simp [x1]]; simp
  have hRunPair : ∀ k : ℕ, binaryTRRun J grad (-1) st₀ (2 * k) = ⟨0, if k = 0 then 1 else 2⟩ ∧
      binaryTRRun J grad (-1) st₀ (2 * k + 1) = ⟨x1, 2⟩ := fun k ↦ by
    induction k with
    | zero => refine ⟨rfl, ?_⟩; rw [Nat.mul_zero, Nat.zero_add, binaryTRRun_succ,
        binaryTRRun_zero]; exact (hStepZero 1 le_rfl).trans (by simp)
    | succ k ih =>
      have hEven : binaryTRRun J grad (-1) st₀ (2 * (k + 1)) = ⟨0, 2⟩ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, binaryTRRun_succ, ih.2, hStepOne]
      exact ⟨by simpa [Nat.succ_ne_zero] using hEven, by
        rw [binaryTRRun_succ, hEven]; exact (hStepZero 2 (by norm_num)).trans (by norm_num)⟩
  refine ⟨?_, fun k ↦ ⟨(hRunPair k).1, (hRunPair k).2, ?_⟩⟩
  · have h1 := (hRunPair 0).2; simp only [Nat.mul_zero, Nat.zero_add] at h1
    rw [h1]; dsimp only [J, st₀, x1]; norm_num
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [(hRunPair m).1]; dsimp only; split_ifs <;> norm_num
    · rw [(hRunPair m).2]; norm_num

end Witnesses

end PaperLib.Optimization.BinaryTrustRegion
