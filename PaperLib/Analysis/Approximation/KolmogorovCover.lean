/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Lattice

/-!
# Shifted Interval Covers and Monotone Staircase Approximation

Develops the shifted interval cover of `[0, 1]`, the `d`-dimensional pigeonhole coverage bound,
continuous monotone piecewise-linear staircase approximation, and collision-free value
perturbation underlying Kolmogorov's superposition construction:

1. **Shifted Interval Cover (`coverLeft`, `coverRight`, `coverInterval`)**:
   For `d, N : ℕ` and shift `i : Fin (2 * d + 1)`, defines the family of `N + 2` closed
   intervals `[coverLeft d N i k, coverRight d N i k]` of width `2 * d / ((2 * d + 1) * N)`
   separated by gaps of width `1 / ((2 * d + 1) * N)`, proving strict separation, pairwise
   disjointness, diameter bound `≤ 1 / N`, and the exact exclusion congruence modulo `2 * d + 1`.
2. **Pigeonhole Coverage (`exists_mem_coverInterval_card_ge`)**:
   For any `x : Fin d → Set.Icc (0 : ℝ) 1` and `0 < N`, at least `d + 1` of the `2 * d + 1`
   shifts `i` satisfy `∀ q : Fin d, ∃ k : Fin (N + 2), (x q : ℝ) ∈ coverInterval d N i k`.
3. **Continuous Monotone Staircase Approximation (`coverRamp`, `monotoneStaircase`)**:
   Defines the piecewise-linear ramp `coverRamp` and staircase `monotoneStaircase`, proving
   continuity, monotonicity, convex-hull range preservation, exact plateau values on every
   `coverInterval`, and uniform approximation error `≤ δ + η` for any `x ↦ f x` on `[0, 1]`
   with `1 / N`-oscillation bound `δ` and nodal perturbation `η`.
4. **Collision-Free Value Perturbation (`exists_collisionFree_monotone_values`)**:
   Perturbs any family of monotone nodal arrays `v i q : Fin (N + 2) → [0, 1]` within `ε > 0`
   to monotone arrays `w i q` with values in `[0, 1]` whose coordinate sums
   `(i, k) ↦ ∑ q, w i q (k q)` are globally injective.

## Main declarations

* Shifted cover: `KolmogorovSuperposition.coverLeft`, `KolmogorovSuperposition.coverLeft_def`,
  `KolmogorovSuperposition.coverRight`, `KolmogorovSuperposition.coverRight_def`,
  `KolmogorovSuperposition.coverInterval`, `KolmogorovSuperposition.coverInterval_def`,
  `KolmogorovSuperposition.mem_coverInterval`,
  `KolmogorovSuperposition.instDecidableMemCoverInterval`,
  `KolmogorovSuperposition.coverLeft_le_coverRight`,
  `KolmogorovSuperposition.coverRight_le_coverLeft_succ`,
  `KolmogorovSuperposition.coverRight_lt_coverLeft_succ`,
  `KolmogorovSuperposition.coverLeft_succ_sub_coverRight`,
  `KolmogorovSuperposition.coverLeft_mono`, `KolmogorovSuperposition.coverRight_mono`,
  `KolmogorovSuperposition.coverLeft_strictMono`,
  `KolmogorovSuperposition.coverRight_strictMono`,
  `KolmogorovSuperposition.coverInterval_disjoint`,
  `KolmogorovSuperposition.coverLeft_succ_sub_coverLeft`,
  `KolmogorovSuperposition.coverRight_sub_coverLeft_le`,
  `KolmogorovSuperposition.coverInterval_diam_le`,
  `KolmogorovSuperposition.coverLeft_zero_lt`,
  `KolmogorovSuperposition.one_le_coverRight_last`,
  `KolmogorovSuperposition.eq_mod_of_not_exists_mem_coverInterval`,
  `KolmogorovSuperposition.exists_mem_coverInterval_card_ge`.
* Monotone staircase: `KolmogorovSuperposition.coverRamp`,
  `KolmogorovSuperposition.coverRamp_def`, `KolmogorovSuperposition.coverRamp_nonneg`,
  `KolmogorovSuperposition.coverRamp_le_one`, `KolmogorovSuperposition.coverRamp_mem_Icc`,
  `KolmogorovSuperposition.continuous_coverRamp`, `KolmogorovSuperposition.monotone_coverRamp`,
  `KolmogorovSuperposition.coverRamp_antitone_index`,
  `KolmogorovSuperposition.coverRamp_eq_zero_of_le`,
  `KolmogorovSuperposition.coverRamp_eq_one_of_le`,
  `KolmogorovSuperposition.monotoneStaircase`,
  `KolmogorovSuperposition.monotoneStaircase_def`,
  `KolmogorovSuperposition.monotoneStaircase_sub`,
  `KolmogorovSuperposition.continuous_monotoneStaircase`,
  `KolmogorovSuperposition.monotone_monotoneStaircase`,
  `KolmogorovSuperposition.monotoneStaircase_mem_Icc`,
  `KolmogorovSuperposition.abs_monotoneStaircase_sub_monotoneStaircase_le`,
  `KolmogorovSuperposition.monotoneStaircase_eq_of_mem_coverInterval`,
  `KolmogorovSuperposition.monotone_projIcc_coverLeft`,
  `KolmogorovSuperposition.abs_monotoneStaircase_sub_le`.
* Collision-free perturbation:
  `KolmogorovSuperposition.exists_collisionFree_monotone_values`.

## References

* Sidharth S. Menon, Ameya D. Jagtap, *FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*,
  arXiv:2602.16530 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace KolmogorovSuperposition

/-! ### 1. Shifted Interval Cover -/

section Cover

/-- Left endpoint of the `k`-th interval of the `i`-th shifted cover of `[0, 1]` at scale `N`
in dimension `d`. -/
def coverLeft (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) : ℝ :=
  (((2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) : ℤ) : ℝ) / (((2 * d + 1) * N : ℕ) : ℝ)

/-- Definitional formula for `coverLeft`. -/
theorem coverLeft_def (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) :
    coverLeft d N i k =
      (((2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) : ℤ) : ℝ) /
        (((2 * d + 1) * N : ℕ) : ℝ) := by
  unfold coverLeft; rfl

/-- Right endpoint of the `k`-th interval of the `i`-th shifted cover of `[0, 1]` at scale `N`
in dimension `d`. -/
def coverRight (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) : ℝ :=
  (((2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ) : ℤ) : ℝ) /
    (((2 * d + 1) * N : ℕ) : ℝ)

/-- Definitional formula for `coverRight`. -/
theorem coverRight_def (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) :
    coverRight d N i k =
      (((2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ) : ℤ) : ℝ) /
        (((2 * d + 1) * N : ℕ) : ℝ) := by
  unfold coverRight; rfl

/-- The `k`-th closed interval of the `i`-th shifted cover of `[0, 1]` at scale `N` in dimension
`d`. -/
def coverInterval (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) : Set ℝ :=
  Set.Icc (coverLeft d N i k) (coverRight d N i k)

/-- Definitional formula for `coverInterval`. -/
theorem coverInterval_def (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) :
    coverInterval d N i k = Set.Icc (coverLeft d N i k) (coverRight d N i k) := by
  unfold coverInterval; rfl

/-- Membership characterization for `coverInterval`. -/
@[simp]
theorem mem_coverInterval {d N : ℕ} {i : Fin (2 * d + 1)} {k : Fin (N + 2)} {t : ℝ} :
    t ∈ coverInterval d N i k ↔ coverLeft d N i k ≤ t ∧ t ≤ coverRight d N i k := by
  rw [coverInterval_def, Set.mem_Icc]

/-- Decidability of membership in `coverInterval`. -/
instance instDecidableMemCoverInterval (d N : ℕ) (i : Fin (2 * d + 1))
    (k : Fin (N + 2)) (t : ℝ) :
    Decidable (t ∈ coverInterval d N i k) :=
  decidable_of_iff (coverLeft d N i k ≤ t ∧ t ≤ coverRight d N i k) mem_coverInterval.symm

private lemma denom_pos {d N : ℕ} (hN : 0 < N) :
    (0 : ℝ) < (((2 * d + 1) * N : ℕ) : ℝ) := by
  exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hN

/-- Each shifted cover interval has `coverLeft ≤ coverRight`. -/
theorem coverLeft_le_coverRight (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) :
    coverLeft d N i k ≤ coverRight d N i k := by
  rw [coverLeft_def, coverRight_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (by omega :
    (2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) ≤
      (2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ))

/-- Exact gap width between successive shifted cover intervals: `1 / ((2 * d + 1) * N)`. -/
theorem coverLeft_succ_sub_coverRight (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) :
    coverLeft d N i k.succ - coverRight d N i k.castSucc =
      1 / (((2 * d + 1) * N : ℕ) : ℝ) := by
  rw [coverLeft_def, coverRight_def, ← sub_div]
  congr 1
  push_cast
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Consecutive shifted cover intervals satisfy `coverRight k.castSucc ≤ coverLeft k.succ`. -/
theorem coverRight_le_coverLeft_succ (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) :
    coverRight d N i k.castSucc ≤ coverLeft d N i k.succ := by
  rw [← sub_nonneg, coverLeft_succ_sub_coverRight]
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- For `0 < N`, consecutive shifted cover intervals are strictly separated:
`coverRight k.castSucc < coverLeft k.succ`. -/
theorem coverRight_lt_coverLeft_succ {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1))
    (k : Fin (N + 1)) :
    coverRight d N i k.castSucc < coverLeft d N i k.succ := by
  rw [← sub_pos, coverLeft_succ_sub_coverRight]
  exact div_pos zero_lt_one (denom_pos hN)

/-- The left endpoints `coverLeft d N i` are monotone in `k`. -/
theorem coverLeft_mono (d N : ℕ) (i : Fin (2 * d + 1)) :
    Monotone (coverLeft d N i) := by
  intro k₁ k₂ hk
  rw [coverLeft_def, coverLeft_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hk' : (k₁ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast hk
  exact_mod_cast (by nlinarith :
    (2 * d + 1 : ℤ) * ((k₁ : ℤ) - 1) + (i : ℤ) ≤
      (2 * d + 1 : ℤ) * ((k₂ : ℤ) - 1) + (i : ℤ))

/-- The right endpoints `coverRight d N i` are monotone in `k`. -/
theorem coverRight_mono (d N : ℕ) (i : Fin (2 * d + 1)) :
    Monotone (coverRight d N i) := by
  intro k₁ k₂ hk
  rw [coverRight_def, coverRight_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hk' : (k₁ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast hk
  exact_mod_cast (by nlinarith :
    (2 * d + 1 : ℤ) * ((k₁ : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ) ≤
      (2 * d + 1 : ℤ) * ((k₂ : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ))

/-- For `0 < N`, the left endpoints `coverLeft d N i` are strictly increasing in `k`. -/
theorem coverLeft_strictMono {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1)) :
    StrictMono (coverLeft d N i) := by
  intro k₁ k₂ hk
  rw [coverLeft_def, coverLeft_def]
  refine div_lt_div_of_pos_right ?_ (denom_pos hN)
  have hk' : (k₁ : ℤ) < (k₂ : ℤ) := by exact_mod_cast hk
  exact_mod_cast (by nlinarith :
    (2 * d + 1 : ℤ) * ((k₁ : ℤ) - 1) + (i : ℤ) <
      (2 * d + 1 : ℤ) * ((k₂ : ℤ) - 1) + (i : ℤ))

/-- For `0 < N`, the right endpoints `coverRight d N i` are strictly increasing in `k`. -/
theorem coverRight_strictMono {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1)) :
    StrictMono (coverRight d N i) := by
  intro k₁ k₂ hk
  rw [coverRight_def, coverRight_def]
  refine div_lt_div_of_pos_right ?_ (denom_pos hN)
  have hk' : (k₁ : ℤ) < (k₂ : ℤ) := by exact_mod_cast hk
  exact_mod_cast (by nlinarith :
    (2 * d + 1 : ℤ) * ((k₁ : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ) <
      (2 * d + 1 : ℤ) * ((k₂ : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ))

private lemma coverRight_lt_coverLeft_of_lt {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1))
    {k₁ k₂ : Fin (N + 2)} (hk : k₁ < k₂) :
    coverRight d N i k₁ < coverLeft d N i k₂ := by
  have hk1 : (k₁ : ℕ) < N + 1 := by omega
  let m : Fin (N + 1) := ⟨k₁, hk1⟩
  have hm_cast : m.castSucc = k₁ := Fin.ext rfl
  have hm_succ_le : m.succ ≤ k₂ := by
    change (k₁ : ℕ) + 1 ≤ (k₂ : ℕ)
    omega
  calc
    coverRight d N i k₁ = coverRight d N i m.castSucc := by rw [hm_cast]
    _ < coverLeft d N i m.succ := coverRight_lt_coverLeft_succ hN i m
    _ ≤ coverLeft d N i k₂ := coverLeft_mono d N i hm_succ_le

/-- For `0 < N`, distinct shifted cover intervals for the same `i` are disjoint. -/
theorem coverInterval_disjoint {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1))
    {k₁ k₂ : Fin (N + 2)} (hk : k₁ ≠ k₂) :
    Disjoint (coverInterval d N i k₁) (coverInterval d N i k₂) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rw [mem_coverInterval] at ht₁ ht₂
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact (coverRight_lt_coverLeft_of_lt hN i hlt).not_ge (ht₂.1.trans ht₁.2)
  · exact (coverRight_lt_coverLeft_of_lt hN i hgt).not_ge (ht₁.1.trans ht₂.2)

/-- Successive left endpoints of the shifted cover differ by `1 / N`. -/
theorem coverLeft_succ_sub_coverLeft (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) :
    coverLeft d N i k.succ - coverLeft d N i k.castSucc = 1 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [coverLeft_def]
  rw [coverLeft_def, coverLeft_def, ← sub_div]
  have hnum :
      (((2 * d + 1 : ℤ) * ((k.succ : ℤ) - 1) + (i : ℤ) : ℤ) : ℝ) -
        (((2 * d + 1 : ℤ) * ((k.castSucc : ℤ) - 1) + (i : ℤ) : ℤ) : ℝ) =
      ((2 * d + 1 : ℕ) : ℝ) := by
    push_cast
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  rw [hnum, Nat.cast_mul]
  have h2d : ((2 * d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [h2d, hNr]

/-- Each shifted cover interval has length at most `1 / N`. -/
theorem coverRight_sub_coverLeft_le (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 2)) :
    coverRight d N i k - coverLeft d N i k ≤ 1 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [coverLeft_def, coverRight_def]
  rw [coverRight_def, coverLeft_def, ← sub_div]
  have hnum :
      (((2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) + (2 * d : ℤ) : ℤ) : ℝ) -
        (((2 * d + 1 : ℤ) * ((k : ℤ) - 1) + (i : ℤ) : ℤ) : ℝ) =
      ((2 * d : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hnum]
  have hle : ((2 * d : ℕ) : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ (2 * d)
  calc
    ((2 * d : ℕ) : ℝ) / (((2 * d + 1) * N : ℕ) : ℝ)
        ≤ ((2 * d + 1 : ℕ) : ℝ) / (((2 * d + 1) * N : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    _ = 1 / (N : ℝ) := by
      rw [Nat.cast_mul]
      have h2d : ((2 * d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [h2d, hNr]

/-- Every shifted cover interval has diameter at most `1 / N`. -/
theorem coverInterval_diam_le {d N : ℕ} (i : Fin (2 * d + 1)) {k : Fin (N + 2)}
    {x y : ℝ} (hx : x ∈ coverInterval d N i k) (hy : y ∈ coverInterval d N i k) :
    |x - y| ≤ 1 / (N : ℝ) := by
  rw [mem_coverInterval] at hx hy
  rw [abs_le]
  have hlen := coverRight_sub_coverLeft_le d N i k
  constructor <;> linarith

/-- For `0 < N`, the zeroth left endpoint lies strictly to the left of `0`. -/
theorem coverLeft_zero_lt {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1)) :
    coverLeft d N i 0 < 0 := by
  rw [coverLeft_def]
  refine div_neg_of_neg_of_pos ?_ (denom_pos hN)
  have hi : (i : ℤ) < (2 * d + 1 : ℤ) := by exact_mod_cast i.isLt
  have h0 : ((0 : Fin (N + 2)) : ℤ) = 0 := rfl
  rw [h0]
  exact_mod_cast (by omega : (2 * d + 1 : ℤ) * ((0 : ℤ) - 1) + (i : ℤ) < 0)

/-- For `0 < N`, the final right endpoint is at least `1`. -/
theorem one_le_coverRight_last {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1)) :
    1 ≤ coverRight d N i (Fin.last (N + 1)) := by
  rw [coverRight_def, one_le_div (denom_pos hN)]
  have hlast : ((Fin.last (N + 1) : Fin (N + 2)) : ℤ) - 1 = (N : ℤ) := by
    simp [Fin.val_last]
  have hi : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
  have hle : (((2 * d + 1) * N : ℕ) : ℤ) ≤
      (2 * d + 1 : ℤ) * (((Fin.last (N + 1) : Fin (N + 2)) : ℤ) - 1) +
        (i : ℤ) + (2 * d : ℤ) := by
    rw [hlast]
    push_cast
    omega
  exact_mod_cast hle

/-! ### 2. Pigeonhole Coverage -/

/-- If `t ∈ [0, 1]` is missed by all intervals of shift `i` at scale `N > 0`, then `i` is
uniquely determined modulo `2 * d + 1` by `⌊(2 * d + 1) * N * t⌋ + 1`. -/
theorem eq_mod_of_not_exists_mem_coverInterval {d N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {i : Fin (2 * d + 1)}
    (hnot : ¬ ∃ k : Fin (N + 2), t ∈ coverInterval d N i k) :
    (i : ℤ) =
      (⌊(((2 * d + 1) * N : ℕ) : ℝ) * t⌋ + 1) % ((2 * d + 1 : ℕ) : ℤ) := by
  set M : ℤ := ((2 * d + 1 : ℕ) : ℤ)
  set D : ℕ := (2 * d + 1) * N
  set u : ℝ := (D : ℝ) * t
  set m : ℤ := ⌊u⌋
  have hD_pos : (0 : ℝ) < (D : ℝ) := denom_pos hN
  have hu_nonneg : 0 ≤ u := mul_nonneg (Nat.cast_nonneg D) ht.1
  have hu_le : u ≤ (D : ℝ) := by
    simpa [u] using mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg D)
  have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr hu_nonneg
  have hm_le : m ≤ (D : ℤ) := by
    simpa only [Int.floor_intCast] using
      Int.floor_le_floor (show u ≤ ((D : ℤ) : ℝ) by simpa using hu_le)
  have hM_def : M = 2 * (d : ℤ) + 1 := rfl
  have hM_pos : (0 : ℤ) < M := by omega
  have hM_ne : M ≠ 0 := hM_pos.ne'
  set q : ℤ := (m - (i : ℤ)) / M
  set r : ℤ := (m - (i : ℤ)) % M
  have hdiv : M * q + r = m - (i : ℤ) := Int.mul_ediv_add_emod (m - (i : ℤ)) M
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hM_ne
  have hr_lt : r < M := Int.emod_lt_of_pos _ hM_pos
  have hi_nonneg : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
  have hi_lt : (i : ℤ) < M := by dsimp [M]; exact_mod_cast i.isLt
  have hD_eq : (D : ℤ) = M * (N : ℤ) := rfl
  have hq_ge : -1 ≤ q := by
    by_contra hlt
    have hq_le' : q ≤ -2 := by omega
    have hMq : M * q ≤ M * (-2) := mul_le_mul_of_nonneg_left hq_le' hM_pos.le
    omega
  have hq_le : q ≤ (N : ℤ) := by
    by_contra hgt
    have hN_lt : (N : ℤ) + 1 ≤ q := by omega
    have hMq : M * ((N : ℤ) + 1) ≤ M * q := mul_le_mul_of_nonneg_left hN_lt hM_pos.le
    nlinarith
  let k : Fin (N + 2) := ⟨(q + 1).toNat, by omega⟩
  have hk_val : (k : ℤ) = q + 1 := by
    change ((q + 1).toNat : ℤ) = q + 1
    omega
  have hk_sub : (k : ℤ) - 1 = q := by omega
  have hk_not : ¬ t ∈ coverInterval d N i k := fun hk_mem ↦ hnot ⟨k, hk_mem⟩
  have hr_eq : r = 2 * (d : ℤ) := by
    have hr_le : r ≤ 2 * (d : ℤ) := by omega
    refine le_antisymm hr_le ?_
    by_contra hr_lt2d
    have hleft_le_m : ((M * ((k : ℤ) - 1) + (i : ℤ) : ℤ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by rw [hk_sub]; omega : M * ((k : ℤ) - 1) + (i : ℤ) ≤ m)
    have hleft_le_t : coverLeft d N i k ≤ t := by
      rw [coverLeft_def, div_le_iff₀ hD_pos, mul_comm t (D : ℝ)]
      exact hleft_le_m.trans (Int.floor_le u)
    have ht_le_right : t ≤ coverRight d N i k := by
      rw [coverRight_def, le_div_iff₀ hD_pos, mul_comm t (D : ℝ)]
      change u ≤ _
      rcases eq_or_lt_of_le (Int.floor_le u) with hum | hum
      · rw [← hum]
        exact_mod_cast (by
          rw [hk_sub]; omega : m ≤ M * ((k : ℤ) - 1) + (i : ℤ) + 2 * (d : ℤ))
      · have hu_lt : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
        have hm1_le : (m : ℝ) + 1 ≤
            ((M * ((k : ℤ) - 1) + (i : ℤ) + 2 * (d : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by
            rw [hk_sub]; omega : m + 1 ≤ M * ((k : ℤ) - 1) + (i : ℤ) + 2 * (d : ℤ))
        exact (hu_lt.trans_le hm1_le).le
    exact hk_not (mem_coverInterval.mpr ⟨hleft_le_t, ht_le_right⟩)
  have hm1_eq : m + 1 = M * (q + 1) + (i : ℤ) := by
    have hMq1 : M * (q + 1) = M * q + M := by ring
    rw [hMq1]
    omega
  rw [hm1_eq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hi_nonneg hi_lt]

/-- **Pigeonhole coverage theorem**: for any `0 < N` and any point `x` in `[0, 1]^d`, at least
`d + 1` of the `2 * d + 1` shifted covers contain all `d` coordinates of `x`. -/
theorem exists_mem_coverInterval_card_ge {d N : ℕ} (hN : 0 < N)
    (x : Fin d → Set.Icc (0 : ℝ) 1) :
    d + 1 ≤ (Finset.univ.filter fun i : Fin (2 * d + 1) ↦
      ∀ q : Fin d, ∃ k : Fin (N + 2), (x q : ℝ) ∈ coverInterval d N i k).card := by
  let good : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun i ↦
    ∀ q : Fin d, ∃ k : Fin (N + 2), (x q : ℝ) ∈ coverInterval d N i k
  let bad : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun i ↦
    ¬ ∀ q : Fin d, ∃ k : Fin (N + 2), (x q : ℝ) ∈ coverInterval d N i k
  have hunion : good ∪ bad = Finset.univ := by
    ext i
    simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Classical.em _)
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h2 h1
  have hsum : good.card + bad.card = 2 * d + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  let badIdx (q : Fin d) : Fin (2 * d + 1) :=
    ⟨((⌊(((2 * d + 1) * N : ℕ) : ℝ) * (x q : ℝ)⌋ + 1) %
        ((2 * d + 1 : ℕ) : ℤ)).toNat, by
      have hM : (0 : ℤ) < ((2 * d + 1 : ℕ) : ℤ) := by positivity
      have h0 := Int.emod_nonneg
        (⌊(((2 * d + 1) * N : ℕ) : ℝ) * (x q : ℝ)⌋ + 1) hM.ne'
      have hlt := Int.emod_lt_of_pos
        (⌊(((2 * d + 1) * N : ℕ) : ℝ) * (x q : ℝ)⌋ + 1) hM
      omega⟩
  have hsub : bad ⊆ Finset.univ.image badIdx := by
    intro i hi
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hi
    obtain ⟨q, hq⟩ := hi
    refine Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩
    have heq := eq_mod_of_not_exists_mem_coverInterval hN (x q).property hq
    apply Fin.ext
    apply Int.ofNat.inj
    change ((badIdx q : ℕ) : ℤ) = (i : ℤ)
    rw [heq]
    have hM : (0 : ℤ) < ((2 * d + 1 : ℕ) : ℤ) := by positivity
    have h0 := Int.emod_nonneg
      (⌊(((2 * d + 1) * N : ℕ) : ℝ) * (x q : ℝ)⌋ + 1) hM.ne'
    dsimp [badIdx]
    exact Int.toNat_of_nonneg h0
  have hbad_le : bad.card ≤ d := by
    calc
      bad.card ≤ (Finset.univ.image badIdx).card := Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = d := Finset.card_fin d
  change d + 1 ≤ good.card
  omega

end Cover

/-! ### 3. Continuous Monotone Staircase Ramp -/

section Staircase

/-- Piecewise-linear transition ramp across the gap
`(coverRight d N i k.castSucc, coverLeft d N i k.succ)`, taking value `0` to the left and `1`
to the right. -/
def coverRamp (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) (t : ℝ) : ℝ :=
  max 0 (min 1
    ((t - coverRight d N i k.castSucc) /
      (coverLeft d N i k.succ - coverRight d N i k.castSucc)))

/-- Definitional formula for `coverRamp`. -/
theorem coverRamp_def (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) (t : ℝ) :
    coverRamp d N i k t =
      max 0 (min 1
        ((t - coverRight d N i k.castSucc) /
          (coverLeft d N i k.succ - coverRight d N i k.castSucc))) := by
  unfold coverRamp; rfl

/-- `coverRamp` is everywhere nonnegative. -/
theorem coverRamp_nonneg (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) (t : ℝ) :
    0 ≤ coverRamp d N i k t := by
  rw [coverRamp_def]
  exact le_max_left 0 _

/-- `coverRamp` is everywhere at most `1`. -/
theorem coverRamp_le_one (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) (t : ℝ) :
    coverRamp d N i k t ≤ 1 := by
  rw [coverRamp_def]
  exact max_le zero_le_one (min_le_left 1 _)

/-- `coverRamp` takes values in `[0, 1]`. -/
theorem coverRamp_mem_Icc (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) (t : ℝ) :
    coverRamp d N i k t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨coverRamp_nonneg d N i k t, coverRamp_le_one d N i k t⟩

/-- `coverRamp` is continuous on `ℝ`. -/
theorem continuous_coverRamp (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) :
    Continuous (coverRamp d N i k) := by
  have hfn : coverRamp d N i k = fun t ↦
      max 0 (min 1
        ((t - coverRight d N i k.castSucc) /
          (coverLeft d N i k.succ - coverRight d N i k.castSucc))) := by
    funext t; exact coverRamp_def d N i k t
  rw [hfn]
  fun_prop

/-- `coverRamp` is monotone in `t : ℝ`. -/
theorem monotone_coverRamp (d N : ℕ) (i : Fin (2 * d + 1)) (k : Fin (N + 1)) :
    Monotone (coverRamp d N i k) := by
  intro s t hst
  rw [coverRamp_def, coverRamp_def]
  have hden : 0 ≤ coverLeft d N i k.succ - coverRight d N i k.castSucc :=
    sub_nonneg.mpr (coverRight_le_coverLeft_succ d N i k)
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  exact div_le_div_of_nonneg_right (sub_le_sub_right hst _) hden

/-- For fixed `t`, `coverRamp d N i k t` is antitone in the interval index `k`. -/
theorem coverRamp_antitone_index (d N : ℕ) (i : Fin (2 * d + 1)) (t : ℝ) :
    Antitone (fun k : Fin (N + 1) ↦ coverRamp d N i k t) := by
  intro k₁ k₂ hk
  dsimp only
  rw [coverRamp_def, coverRamp_def,
    coverLeft_succ_sub_coverRight d N i k₁, coverLeft_succ_sub_coverRight d N i k₂]
  have hden : (0 : ℝ) ≤ 1 / (((2 * d + 1) * N : ℕ) : ℝ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hR : coverRight d N i k₁.castSucc ≤ coverRight d N i k₂.castSucc :=
    coverRight_mono d N i (Fin.castSucc_le_castSucc_iff.mpr hk)
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  exact div_le_div_of_nonneg_right (sub_le_sub_left hR t) hden

/-- `coverRamp d N i k t = 0` for `t ≤ coverRight d N i k.castSucc`. -/
theorem coverRamp_eq_zero_of_le {d N : ℕ} {i : Fin (2 * d + 1)} {k : Fin (N + 1)} {t : ℝ}
    (ht : t ≤ coverRight d N i k.castSucc) :
    coverRamp d N i k t = 0 := by
  rw [coverRamp_def, coverLeft_succ_sub_coverRight]
  have hden : (0 : ℝ) ≤ 1 / (((2 * d + 1) * N : ℕ) : ℝ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hdiv : (t - coverRight d N i k.castSucc) /
      (1 / (((2 * d + 1) * N : ℕ) : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden
  exact max_eq_left ((min_le_right 1 _).trans hdiv)

/-- For `0 < N`, `coverRamp d N i k t = 1` whenever `coverLeft d N i k.succ ≤ t`. -/
theorem coverRamp_eq_one_of_le {d N : ℕ} (hN : 0 < N) {i : Fin (2 * d + 1)}
    {k : Fin (N + 1)} {t : ℝ} (ht : coverLeft d N i k.succ ≤ t) :
    coverRamp d N i k t = 1 := by
  rw [coverRamp_def]
  have hden : 0 < coverLeft d N i k.succ - coverRight d N i k.castSucc :=
    sub_pos.mpr (coverRight_lt_coverLeft_succ hN i k)
  have h1 : 1 ≤ (t - coverRight d N i k.castSucc) /
      (coverLeft d N i k.succ - coverRight d N i k.castSucc) := by
    rw [one_le_div hden]
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- Continuous piecewise-linear staircase taking value `v k` on `coverInterval d N i k` and
interpolating linearly across the gaps via `coverRamp`. -/
def monotoneStaircase (d N : ℕ) (i : Fin (2 * d + 1)) (v : Fin (N + 2) → ℝ)
    (t : ℝ) : ℝ :=
  v 0 + ∑ k : Fin (N + 1), (v k.succ - v k.castSucc) * coverRamp d N i k t

/-- Definitional formula for `monotoneStaircase`. -/
theorem monotoneStaircase_def (d N : ℕ) (i : Fin (2 * d + 1)) (v : Fin (N + 2) → ℝ)
    (t : ℝ) :
    monotoneStaircase d N i v t =
      v 0 + ∑ k : Fin (N + 1), (v k.succ - v k.castSucc) * coverRamp d N i k t := by
  unfold monotoneStaircase; rfl

/-- Linearity of `monotoneStaircase` under subtraction of nodal arrays. -/
theorem monotoneStaircase_sub (d N : ℕ) (i : Fin (2 * d + 1)) (w v : Fin (N + 2) → ℝ)
    (t : ℝ) :
    monotoneStaircase d N i w t - monotoneStaircase d N i v t =
      monotoneStaircase d N i (fun k ↦ w k - v k) t := by
  simp only [monotoneStaircase_def]
  have hsplit :
      w 0 + ∑ k : Fin (N + 1), (w k.succ - w k.castSucc) * coverRamp d N i k t -
        (v 0 + ∑ k : Fin (N + 1), (v k.succ - v k.castSucc) * coverRamp d N i k t) =
      (w 0 - v 0) +
        (∑ k : Fin (N + 1), (w k.succ - w k.castSucc) * coverRamp d N i k t -
          ∑ k : Fin (N + 1), (v k.succ - v k.castSucc) * coverRamp d N i k t) := by
    ring
  rw [hsplit, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `monotoneStaircase` is continuous on `ℝ`. -/
theorem continuous_monotoneStaircase (d N : ℕ) (i : Fin (2 * d + 1))
    (v : Fin (N + 2) → ℝ) :
    Continuous (monotoneStaircase d N i v) := by
  have hfn : monotoneStaircase d N i v = fun t ↦
      v 0 + ∑ k : Fin (N + 1), (v k.succ - v k.castSucc) * coverRamp d N i k t := by
    funext t; exact monotoneStaircase_def d N i v t
  rw [hfn]
  refine continuous_const.add (continuous_finsetSum _ fun k _ ↦ ?_)
  exact continuous_const.mul (continuous_coverRamp d N i k)

/-- If the nodal values `v` are monotone, then `monotoneStaircase d N i v` is monotone on `ℝ`. -/
theorem monotone_monotoneStaircase (d N : ℕ) (i : Fin (2 * d + 1))
    {v : Fin (N + 2) → ℝ} (hv : Monotone v) :
    Monotone (monotoneStaircase d N i v) := by
  intro s t hst
  simp only [monotoneStaircase_def]
  refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) (v 0)
  have hdv : 0 ≤ v k.succ - v k.castSucc :=
    sub_nonneg.mpr (hv (Fin.castSucc_le_succ k))
  exact mul_le_mul_of_nonneg_left (monotone_coverRamp d N i k hst) hdv

private lemma abel_convex_comb {n : ℕ} (v : Fin (n + 1) → ℝ) (r : Fin n → ℝ)
    (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k ≤ 1) (hr_anti : Antitone r) {a b : ℝ}
    (hv : ∀ j, v j ∈ Set.Icc a b) :
    v 0 + ∑ k : Fin n, (v k.succ - v k.castSucc) * r k ∈ Set.Icc a b := by
  let prev (j : Fin (n + 1)) : ℝ := if h : 0 < (j : ℕ) then r ⟨j - 1, by omega⟩ else 1
  let next (j : Fin (n + 1)) : ℝ := if h : (j : ℕ) < n then r ⟨j, h⟩ else 0
  let wt (j : Fin (n + 1)) : ℝ := prev j - next j
  have hwt_nonneg : ∀ j : Fin (n + 1), 0 ≤ wt j := by
    intro j
    dsimp [wt, prev, next]
    split_ifs with hj0 hjn hjn'
    · exact sub_nonneg.mpr (hr_anti (by change (j : ℕ) - 1 ≤ (j : ℕ); omega))
    · exact sub_nonneg.mpr (hr0 _)
    · exact sub_nonneg.mpr (hr1 _)
    · exact sub_nonneg.mpr zero_le_one
  have hrepr : ∀ u : Fin (n + 1) → ℝ,
      ∑ j : Fin (n + 1), wt j * u j =
        u 0 + ∑ k : Fin n, (u k.succ - u k.castSucc) * r k := by
    intro u
    have hprev : ∑ j : Fin (n + 1), prev j * u j =
        u 0 + ∑ k : Fin n, r k * u k.succ := by
      have h0 : prev 0 = 1 := by simp [prev]
      rw [Fin.sum_univ_succ, h0, one_mul]
      congr 1
    have hnext : ∑ j : Fin (n + 1), next j * u j =
        ∑ k : Fin n, r k * u k.castSucc := by
      rw [Fin.sum_univ_castSucc]
      have hlast : next (Fin.last n) = 0 := by simp [next]
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [next]
    have hsub : ∑ j : Fin (n + 1), wt j * u j =
        ∑ j : Fin (n + 1), prev j * u j - ∑ j : Fin (n + 1), next j * u j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [wt, sub_mul]
    rw [hsub, hprev, hnext, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_wt : ∑ j : Fin (n + 1), wt j = 1 := by
    have h1 := hrepr (fun _ ↦ 1)
    simpa using h1
  rw [← hrepr v]
  constructor
  · calc
      a = (∑ j : Fin (n + 1), wt j) * a := by rw [hsum_wt, one_mul]
      _ = ∑ j : Fin (n + 1), wt j * a := Finset.sum_mul ..
      _ ≤ ∑ j : Fin (n + 1), wt j * v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j).1 (hwt_nonneg j)
  · calc
      ∑ j : Fin (n + 1), wt j * v j ≤ ∑ j : Fin (n + 1), wt j * b :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j).2 (hwt_nonneg j)
      _ = (∑ j : Fin (n + 1), wt j) * b := (Finset.sum_mul ..).symm
      _ = b := by rw [hsum_wt, one_mul]

/-- If every nodal value `v k` lies in `[a, b]`, then `monotoneStaircase d N i v t ∈ [a, b]`
for all `t : ℝ`. -/
theorem monotoneStaircase_mem_Icc (d N : ℕ) (i : Fin (2 * d + 1)) {v : Fin (N + 2) → ℝ}
    {a b : ℝ} (hv : ∀ k, v k ∈ Set.Icc a b) (t : ℝ) :
    monotoneStaircase d N i v t ∈ Set.Icc a b := by
  rw [monotoneStaircase_def]
  exact abel_convex_comb v (fun k ↦ coverRamp d N i k t)
    (fun k ↦ coverRamp_nonneg d N i k t) (fun k ↦ coverRamp_le_one d N i k t)
    (coverRamp_antitone_index d N i t) hv

/-- Uniform stability of `monotoneStaircase` with respect to nodal perturbations. -/
theorem abs_monotoneStaircase_sub_monotoneStaircase_le (d N : ℕ) (i : Fin (2 * d + 1))
    {w v : Fin (N + 2) → ℝ} {η : ℝ} (hw : ∀ k, |w k - v k| ≤ η) (t : ℝ) :
    |monotoneStaircase d N i w t - monotoneStaircase d N i v t| ≤ η := by
  rw [monotoneStaircase_sub, abs_le]
  exact monotoneStaircase_mem_Icc d N i (fun k ↦ abs_le.mp (hw k)) t

private lemma telescope_fin_prefix {M : ℕ} (v : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    v 0 + ∑ j : Fin M, (if (j : ℕ) < (k : ℕ) then v j.succ - v j.castSucc else 0) = v k := by
  induction k using Fin.induction with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ j : Fin M,
        (if (j : ℕ) < (m.succ : ℕ) then v j.succ - v j.castSucc else 0) =
          (if (j : ℕ) < (m.castSucc : ℕ) then v j.succ - v j.castSucc else 0) +
            (if j = m then v m.succ - v m.castSucc else 0) := by
      intro j
      rcases lt_trichotomy (j : ℕ) (m : ℕ) with hlt | heq | hgt
      · have h1 : (j : ℕ) < (m.succ : ℕ) := by simp only [Fin.val_succ]; omega
        have h2 : (j : ℕ) < (m.castSucc : ℕ) := hlt
        have h3 : j ≠ m := fun h ↦ by subst h; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim), add_zero]
      · have hj : j = m := Fin.ext heq
        subst hj
        have h1 : (j : ℕ) < (j.succ : ℕ) := by simp only [Fin.val_succ]; omega
        have h2 : ¬ (j : ℕ) < (j.castSucc : ℕ) := by simp only [Fin.val_castSucc]; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
      · have h1 : ¬ (j : ℕ) < (m.succ : ℕ) := by simp only [Fin.val_succ]; omega
        have h2 : ¬ (j : ℕ) < (m.castSucc : ℕ) := by simp only [Fin.val_castSucc]; omega
        have h3 : j ≠ m := fun h ↦ by subst h; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim), add_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← add_assoc, ih]
    ring

/-- For `0 < N`, `monotoneStaircase d N i v` takes the constant value `v k` on
`coverInterval d N i k`. -/
theorem monotoneStaircase_eq_of_mem_coverInterval {d N : ℕ} (hN : 0 < N)
    (i : Fin (2 * d + 1)) (v : Fin (N + 2) → ℝ) {k : Fin (N + 2)} {t : ℝ}
    (ht : t ∈ coverInterval d N i k) :
    monotoneStaircase d N i v t = v k := by
  rw [mem_coverInterval] at ht
  rw [monotoneStaircase_def]
  have hsum :
      ∑ j : Fin (N + 1), (v j.succ - v j.castSucc) * coverRamp d N i j t =
        ∑ j : Fin (N + 1),
          (if (j : ℕ) < (k : ℕ) then v j.succ - v j.castSucc else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · have hj_le : j.succ ≤ k := by change (j : ℕ) + 1 ≤ (k : ℕ); omega
      have hL : coverLeft d N i j.succ ≤ t :=
        (coverLeft_mono d N i hj_le).trans ht.1
      rw [coverRamp_eq_one_of_le hN hL, mul_one]
    · have hk_le : k ≤ j.castSucc := by change (k : ℕ) ≤ (j : ℕ); omega
      have hR : t ≤ coverRight d N i j.castSucc :=
        ht.2.trans (coverRight_mono d N i hk_le)
      rw [coverRamp_eq_zero_of_le hR, mul_zero]
  rw [hsum, telescope_fin_prefix v k]

private lemma monotoneStaircase_eq_of_mem_gap {d N : ℕ} (hN : 0 < N)
    (i : Fin (2 * d + 1)) (v : Fin (N + 2) → ℝ) {m : Fin (N + 1)} {t : ℝ}
    (ht₁ : coverRight d N i m.castSucc < t) (ht₂ : t < coverLeft d N i m.succ) :
    monotoneStaircase d N i v t =
      (1 - coverRamp d N i m t) * v m.castSucc + coverRamp d N i m t * v m.succ := by
  rw [monotoneStaircase_def]
  have hsplit : ∀ j : Fin (N + 1),
      (v j.succ - v j.castSucc) * coverRamp d N i j t =
        (if (j : ℕ) < (m.castSucc : ℕ) then v j.succ - v j.castSucc else 0) +
          (if j = m then (v m.succ - v m.castSucc) * coverRamp d N i m t else 0) := by
    intro j
    rcases lt_trichotomy (j : ℕ) (m : ℕ) with hlt | heq | hgt
    · have hj_le : j.succ ≤ m.castSucc := by change (j : ℕ) + 1 ≤ (m : ℕ); omega
      have hL : coverLeft d N i j.succ ≤ t :=
        ((coverLeft_mono d N i hj_le).trans (coverLeft_le_coverRight d N i m.castSucc)).trans
          ht₁.le
      have h1 : (j : ℕ) < (m.castSucc : ℕ) := hlt
      have h2 : j ≠ m := fun h ↦ by subst h; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
        coverRamp_eq_one_of_le hN hL, mul_one, add_zero]
    · have hj : j = m := Fin.ext heq
      subst hj
      have h1 : ¬ (j : ℕ) < (j.castSucc : ℕ) := by simp only [Fin.val_castSucc]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
    · have hm_le : m.succ ≤ j.castSucc := by change (m : ℕ) + 1 ≤ (j : ℕ); omega
      have hR : t ≤ coverRight d N i j.castSucc :=
        ht₂.le.trans ((coverLeft_mono d N i hm_le).trans
          (coverLeft_le_coverRight d N i j.castSucc))
      have h1 : ¬ (j : ℕ) < (m.castSucc : ℕ) := by simp only [Fin.val_castSucc]; omega
      have h2 : j ≠ m := fun h ↦ by subst h; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
        coverRamp_eq_zero_of_le hR, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← add_assoc, telescope_fin_prefix v m.castSucc]
  ring

/-- The clamped left endpoints `k ↦ Set.projIcc 0 1 zero_le_one (coverLeft d N i k)` are
monotone in `k`. -/
theorem monotone_projIcc_coverLeft (d N : ℕ) (i : Fin (2 * d + 1)) :
    Monotone (fun k ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (coverLeft d N i k)) :=
  fun _ _ hk ↦ Set.monotone_projIcc zero_le_one (coverLeft_mono d N i hk)

/-- Uniform approximation of a function `f : Set.Icc (0 : ℝ) 1 → ℝ` with `1 / N`-oscillation
bound `δ` by `monotoneStaircase d N i w` whenever `w k` is within `η` of `f` evaluated at the
clamped left endpoint `coverLeft d N i k`. -/
theorem abs_monotoneStaircase_sub_le {d N : ℕ} (hN : 0 < N) (i : Fin (2 * d + 1))
    {f : Set.Icc (0 : ℝ) 1 → ℝ} {w : Fin (N + 2) → ℝ} {δ η : ℝ}
    (hosc : ∀ s t : Set.Icc (0 : ℝ) 1,
      |(s : ℝ) - t| ≤ 1 / (N : ℝ) → |f s - f t| ≤ δ)
    (hw : ∀ k : Fin (N + 2),
      |w k - f (Set.projIcc 0 1 zero_le_one (coverLeft d N i k))| ≤ η)
    (t : Set.Icc (0 : ℝ) 1) :
    |monotoneStaircase d N i w t - f t| ≤ δ + η := by
  let v : Fin (N + 2) → ℝ := fun k ↦ f (Set.projIcc 0 1 zero_le_one (coverLeft d N i k))
  have hpert : |monotoneStaircase d N i w t - monotoneStaircase d N i v t| ≤ η :=
    abs_monotoneStaircase_sub_monotoneStaircase_le d N i hw t
  suffices hmain : |monotoneStaircase d N i v t - f t| ≤ δ by
    calc
      |monotoneStaircase d N i w t - f t|
          = |(monotoneStaircase d N i w t - monotoneStaircase d N i v t) +
              (monotoneStaircase d N i v t - f t)| := by ring_nf
      _ ≤ |monotoneStaircase d N i w t - monotoneStaircase d N i v t| +
            |monotoneStaircase d N i v t - f t| := abs_add_le _ _
      _ ≤ η + δ := add_le_add hpert hmain
      _ = δ + η := add_comm _ _
  let S : Finset (Fin (N + 2)) := Finset.univ.filter fun k ↦ coverLeft d N i k ≤ (t : ℝ)
  have h0S : (0 : Fin (N + 2)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (coverLeft_zero_lt hN i).le.trans t.property.1
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let k₀ : Fin (N + 2) := S.max' hSne
  have hk₀_mem : coverLeft d N i k₀ ≤ (t : ℝ) := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  rcases le_or_gt (t : ℝ) (coverRight d N i k₀) with htR | hRt
  · have ht_mem : (t : ℝ) ∈ coverInterval d N i k₀ := ⟨hk₀_mem, htR⟩
    rw [monotoneStaircase_eq_of_mem_coverInterval hN i v ht_mem]
    let c : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one (coverLeft d N i k₀)
    have hc_le_t : (c : ℝ) ≤ (t : ℝ) := by
      have hproj : c ≤ t := by
        simpa [c, Set.projIcc_val zero_le_one t] using
          Set.monotone_projIcc zero_le_one hk₀_mem
      exact hproj
    have hL_le_c : coverLeft d N i k₀ ≤ (c : ℝ) := by
      rw [Set.coe_projIcc]
      exact le_max_of_le_right (le_min (hk₀_mem.trans t.property.2) le_rfl)
    have hdist : |(c : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hc_le_t), neg_sub]
      calc
        (t : ℝ) - (c : ℝ) ≤ coverRight d N i k₀ - coverLeft d N i k₀ :=
          sub_le_sub htR hL_le_c
        _ ≤ 1 / (N : ℝ) := coverRight_sub_coverLeft_le d N i k₀
    exact hosc c t hdist
  · have hk₀_ne_last : k₀ ≠ Fin.last (N + 1) := by
      intro hlast
      rw [hlast] at hRt
      exact (t.property.2.trans (one_le_coverRight_last hN i)).not_gt hRt
    have hk₀_lt : (k₀ : ℕ) < N + 1 := by
      have hle := Fin.is_le k₀
      have hne : (k₀ : ℕ) ≠ N + 1 := fun h ↦ hk₀_ne_last (Fin.ext h)
      omega
    let m : Fin (N + 1) := ⟨k₀, hk₀_lt⟩
    have hm_cast : m.castSucc = k₀ := Fin.ext rfl
    have hm_succ_not : m.succ ∉ S := by
      intro hmem
      have hle := S.le_max' m.succ hmem
      change (m.succ : ℕ) ≤ (k₀ : ℕ) at hle
      simp only [m, Fin.val_succ] at hle
      omega
    have ht_lt_L : (t : ℝ) < coverLeft d N i m.succ := by
      simpa [S, Finset.mem_filter] using hm_succ_not
    have hgap := monotoneStaircase_eq_of_mem_gap hN i v (by rw [hm_cast]; exact hRt) ht_lt_L
    rw [hgap]
    let c₁ : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one (coverLeft d N i m.castSucc)
    let c₂ : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one (coverLeft d N i m.succ)
    have hc₁_le_t : (c₁ : ℝ) ≤ (t : ℝ) := by
      have hm_le : coverLeft d N i m.castSucc ≤ (t : ℝ) := by
        rw [hm_cast]
        exact hk₀_mem
      have hproj : c₁ ≤ t := by
        simpa [c₁, Set.projIcc_val zero_le_one t] using
          Set.monotone_projIcc zero_le_one hm_le
      exact hproj
    have hL₁_le_c₁ : coverLeft d N i m.castSucc ≤ (c₁ : ℝ) := by
      rw [Set.coe_projIcc]
      have hL1 : coverLeft d N i m.castSucc ≤ 1 := by
        rw [hm_cast]
        exact hk₀_mem.trans t.property.2
      exact le_max_of_le_right (le_min hL1 le_rfl)
    have ht_le_c₂ : (t : ℝ) ≤ (c₂ : ℝ) := by
      have hproj : t ≤ c₂ := by
        simpa [c₂, Set.projIcc_val zero_le_one t] using
          Set.monotone_projIcc zero_le_one ht_lt_L.le
      exact hproj
    have hc₂_le_L₂ : (c₂ : ℝ) ≤ coverLeft d N i m.succ := by
      rw [Set.coe_projIcc]
      have hL2 : 0 ≤ coverLeft d N i m.succ := t.property.1.trans ht_lt_L.le
      exact max_le hL2 (min_le_right 1 _)
    have hc_dist : (c₂ : ℝ) - (c₁ : ℝ) ≤ 1 / (N : ℝ) := by
      calc
        (c₂ : ℝ) - (c₁ : ℝ) ≤ coverLeft d N i m.succ - coverLeft d N i m.castSucc :=
          sub_le_sub hc₂_le_L₂ hL₁_le_c₁
        _ = 1 / (N : ℝ) := coverLeft_succ_sub_coverLeft d N i m
    have hdist₁ : |(c₁ : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hc₁_le_t), neg_sub]
      linarith
    have hdist₂ : |(c₂ : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht_le_c₂)]
      linarith
    have hv₁ : |v m.castSucc - f t| ≤ δ := hosc c₁ t hdist₁
    have hv₂ : |v m.succ - f t| ≤ δ := hosc c₂ t hdist₂
    let r : ℝ := coverRamp d N i m t
    have hr0 : 0 ≤ r := coverRamp_nonneg d N i m t
    have hr1 : r ≤ 1 := coverRamp_le_one d N i m t
    calc
      |(1 - r) * v m.castSucc + r * v m.succ - f t|
          = |(1 - r) * (v m.castSucc - f t) + r * (v m.succ - f t)| := by
        congr 1; ring
      _ ≤ |(1 - r) * (v m.castSucc - f t)| + |r * (v m.succ - f t)| := abs_add_le _ _
      _ = (1 - r) * |v m.castSucc - f t| + r * |v m.succ - f t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1), abs_of_nonneg hr0]
      _ ≤ (1 - r) * δ + r * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hv₁ (sub_nonneg.mpr hr1))
          (mul_le_mul_of_nonneg_left hv₂ hr0)
      _ = δ := by ring

end Staircase

/-! ### 4. Collision-Free Value Perturbation -/

section Perturbation

private def codeNat (d N : ℕ) (i : Fin (2 * d + 1)) (q : Fin d) (k : Fin (N + 2)) : ℕ :=
  (if (q : ℕ) = 0 then (i : ℕ) * (N + 2) ^ d else 0) + (k : ℕ) * (N + 2) ^ (q : ℕ)

private lemma codeNat_mono (d N : ℕ) (i : Fin (2 * d + 1)) (q : Fin d) :
    Monotone (codeNat d N i q) := by
  intro k₁ k₂ hk
  dsimp [codeNat]
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  exact_mod_cast hk

private lemma codeNat_le (d N : ℕ) (i : Fin (2 * d + 1)) (q : Fin d) (k : Fin (N + 2)) :
    codeNat d N i q k ≤ (2 * d + 1) * (N + 2) ^ d := by
  dsimp [codeNat]
  have hd_pos : 0 < d := Fin.pos q
  have hk_lt : (k : ℕ) < N + 2 := k.isLt
  have hi_le : (i : ℕ) ≤ 2 * d := by have := i.isLt; omega
  have hq_le : (q : ℕ) ≤ d - 1 := by have := q.isLt; omega
  have hB_pos : 0 < N + 2 := by omega
  have hpow_le : (N + 2) ^ (q : ℕ) ≤ (N + 2) ^ (d - 1) :=
    Nat.pow_le_pow_right hB_pos hq_le
  have hB_pow : (N + 2) * (N + 2) ^ (d - 1) = (N + 2) ^ d := by
    calc
      (N + 2) * (N + 2) ^ (d - 1) = (N + 2) ^ ((d - 1) + 1) := (Nat.pow_succ' ..).symm
      _ = (N + 2) ^ d := by rw [Nat.sub_add_cancel hd_pos]
  have hterm_le : (k : ℕ) * (N + 2) ^ (q : ℕ) ≤ (N + 2) ^ d := by
    calc
      (k : ℕ) * (N + 2) ^ (q : ℕ) ≤ (N + 2) * (N + 2) ^ (d - 1) :=
        Nat.mul_le_mul hk_lt.le hpow_le
      _ = (N + 2) ^ d := hB_pow
  split_ifs
  · calc
      (i : ℕ) * (N + 2) ^ d + (k : ℕ) * (N + 2) ^ (q : ℕ)
          ≤ (2 * d) * (N + 2) ^ d + (N + 2) ^ d :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hi_le) hterm_le
      _ = (2 * d + 1) * (N + 2) ^ d := by ring
  · rw [zero_add]
    calc
      (k : ℕ) * (N + 2) ^ (q : ℕ) ≤ 1 * (N + 2) ^ d := by simpa using hterm_le
      _ ≤ (2 * d + 1) * (N + 2) ^ d := Nat.mul_le_mul_right _ (by omega)

private lemma sum_digits_lt (B : ℕ) :
    ∀ (n : ℕ) (f : Fin n → ℕ), (∀ q, f q < B) →
      ∑ q : Fin n, f q * B ^ (q : ℕ) < B ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun q ↦ f q.castSucc) (fun q ↦ hf q.castSucc)
    have hlast : f (Fin.last n) + 1 ≤ B := hf (Fin.last n)
    have hadd :
        (∑ q : Fin n, f q.castSucc * B ^ (q.castSucc : ℕ)) +
            f (Fin.last n) * B ^ (Fin.last n : ℕ) <
          B ^ n + f (Fin.last n) * B ^ n := by
      simp only [Fin.val_castSucc, Fin.val_last]
      exact Nat.add_lt_add_right hprev (f (Fin.last n) * B ^ n)
    calc
      (∑ q : Fin n, f q.castSucc * B ^ (q.castSucc : ℕ)) +
          f (Fin.last n) * B ^ (Fin.last n : ℕ)
          < B ^ n + f (Fin.last n) * B ^ n := hadd
      _ = (f (Fin.last n) + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ hlast
      _ = B ^ (n + 1) := by rw [Nat.pow_succ']

private lemma digits_inj (B : ℕ) :
    ∀ (n : ℕ) {f g : Fin n → ℕ}, (∀ q, f q < B) → (∀ q, g q < B) →
      ∑ q : Fin n, f q * B ^ (q : ℕ) = ∑ q : Fin n, g q * B ^ (q : ℕ) → f = g := by
  intro n
  induction n with
  | zero => intro f g _ _ _; exact Subsingleton.elim f g
  | succ n ih =>
    intro f g hf hg hsum
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hrewrite : ∀ (u : Fin (n + 1) → ℕ),
        u 0 * B ^ ((0 : Fin (n + 1)) : ℕ) +
          ∑ q : Fin n, u q.succ * B ^ (q.succ : ℕ) =
        u 0 + B * ∑ q : Fin n, u q.succ * B ^ (q : ℕ) := by
      intro u
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hrewrite f, hrewrite g] at hsum
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % B) hsum
      simp only [Nat.add_mul_mod_self_left] at hmod
      rwa [Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
    have htail_sum :
        ∑ q : Fin n, f q.succ * B ^ (q : ℕ) =
          ∑ q : Fin n, g q.succ * B ^ (q : ℕ) := by
      have hmul : B * ∑ q : Fin n, f q.succ * B ^ (q : ℕ) =
          B * ∑ q : Fin n, g q.succ * B ^ (q : ℕ) := by omega
      exact Nat.mul_left_cancel hB hmul
    have htail := ih (fun q ↦ hf q.succ) (fun q ↦ hg q.succ) htail_sum
    ext q
    refine Fin.cases ?_ ?_ q
    · exact h0
    · intro j
      exact congrFun htail j

private lemma sum_codeNat_injective (d N : ℕ) :
    Function.Injective (fun p : Fin (2 * d + 1) × (Fin d → Fin (N + 2)) ↦
      ∑ q : Fin d, codeNat d N p.1 q (p.2 q)) := by
  intro p₁ p₂ heq
  dsimp only at heq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext
    · omega
    · exact Fin.elim0 ‹_›
  have heval : ∀ p : Fin (2 * d + 1) × (Fin d → Fin (N + 2)),
      ∑ q : Fin d, codeNat d N p.1 q (p.2 q) =
        (p.1 : ℕ) * (N + 2) ^ d + ∑ q : Fin d, (p.2 q : ℕ) * (N + 2) ^ (q : ℕ) := by
    intro p
    simp only [codeNat, Finset.sum_add_distrib]
    congr 1
    have h0 : ∀ q : Fin d, ((q : ℕ) = 0 ↔ q = ⟨0, hd⟩) := by
      intro q
      simp [Fin.ext_iff]
    simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heval p₁, heval p₂] at heq
  have hR₁ : ∑ q : Fin d, (p₁.2 q : ℕ) * (N + 2) ^ (q : ℕ) < (N + 2) ^ d :=
    sum_digits_lt (N + 2) d (fun q ↦ (p₁.2 q : ℕ)) (fun q ↦ (p₁.2 q).isLt)
  have hR₂ : ∑ q : Fin d, (p₂.2 q : ℕ) * (N + 2) ^ (q : ℕ) < (N + 2) ^ d :=
    sum_digits_lt (N + 2) d (fun q ↦ (p₂.2 q : ℕ)) (fun q ↦ (p₂.2 q).isLt)
  have hi_eq : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((p₁.1 : ℕ) + 1) * (N + 2) ^ d ≤ (p₂.1 : ℕ) * (N + 2) ^ d :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at hle
      omega
    · have hle : ((p₂.1 : ℕ) + 1) * (N + 2) ^ d ≤ (p₁.1 : ℕ) * (N + 2) ^ d :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at hle
      omega
  have hsum_tail :
      ∑ q : Fin d, (p₁.2 q : ℕ) * (N + 2) ^ (q : ℕ) =
        ∑ q : Fin d, (p₂.2 q : ℕ) * (N + 2) ^ (q : ℕ) := by
    rw [hi_eq] at heq
    exact Nat.add_left_cancel heq
  have hk_nat : (fun q ↦ (p₁.2 q : ℕ)) = fun q ↦ (p₂.2 q : ℕ) :=
    digits_inj (N + 2) d (fun q ↦ (p₁.2 q).isLt) (fun q ↦ (p₂.2 q).isLt) hsum_tail
  exact Prod.ext (Fin.ext hi_eq) (funext fun q ↦ Fin.ext (congrFun hk_nat q))

private def codeStep (d N : ℕ) (i : Fin (2 * d + 1)) (q : Fin d) (k : Fin (N + 2)) : ℝ :=
  (codeNat d N i q k : ℝ) / (((2 * d + 1) * (N + 2) ^ d : ℕ) : ℝ)

private lemma codeStep_mono (d N : ℕ) (i : Fin (2 * d + 1)) (q : Fin d) :
    Monotone (codeStep d N i q) := by
  intro k₁ k₂ hk
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast codeNat_mono d N i q hk

private lemma codeStep_mem_Icc (d N : ℕ) (i : Fin (2 * d + 1)) (q : Fin d)
    (k : Fin (N + 2)) :
    codeStep d N i q k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast codeNat_le d N i q k

private lemma sum_codeStep_injective (d N : ℕ) :
    Function.Injective (fun p : Fin (2 * d + 1) × (Fin d → Fin (N + 2)) ↦
      ∑ q : Fin d, codeStep d N p.1 q (p.2 q)) := by
  intro p₁ p₂ heq
  dsimp only at heq
  have hden_pos : (0 : ℝ) < (((2 * d + 1) * (N + 2) ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) d)
  have hsum : ∀ p : Fin (2 * d + 1) × (Fin d → Fin (N + 2)),
      ∑ q : Fin d, codeStep d N p.1 q (p.2 q) =
        ((∑ q : Fin d, codeNat d N p.1 q (p.2 q) : ℕ) : ℝ) /
          (((2 * d + 1) * (N + 2) ^ d : ℕ) : ℝ) := by
    intro p
    simp only [codeStep, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
  rw [hsum p₁, hsum p₂] at heq
  have hnat_r : ((∑ q : Fin d, codeNat d N p₁.1 q (p₁.2 q) : ℕ) : ℝ) =
      ((∑ q : Fin d, codeNat d N p₂.1 q (p₂.2 q) : ℕ) : ℝ) :=
    (div_left_inj₀ hden_pos.ne').mp heq
  exact sum_codeNat_injective d N (Nat.cast_injective hnat_r)

/-- **Collision-free value perturbation**: any family `v i q : Fin (N + 2) → [0, 1]` of monotone
arrays can be perturbed by at most `ε > 0` to a family `w i q : Fin (N + 2) → [0, 1]` of
monotone arrays whose coordinate sums `(i, k) ↦ ∑ q, w i q (k q)` are pairwise distinct. -/
theorem exists_collisionFree_monotone_values {d N : ℕ}
    (v : Fin (2 * d + 1) → Fin d → Fin (N + 2) → ℝ)
    (hv_mono : ∀ i q, Monotone (v i q))
    (hv_mem : ∀ i q k, v i q k ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin (2 * d + 1) → Fin d → Fin (N + 2) → ℝ,
      (∀ i q, Monotone (w i q)) ∧
      (∀ i q k, w i q k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i q k, |w i q k - v i q k| ≤ ε) ∧
      Function.Injective (fun p : Fin (2 * d + 1) × (Fin d → Fin (N + 2)) ↦
        ∑ q : Fin d, w p.1 q (p.2 q)) := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let α : ℝ := 1 - ε' / 2
  have hα_nonneg : 0 ≤ α := by dsimp [α]; linarith
  let P := Fin (2 * d + 1) × (Fin d → Fin (N + 2))
  let V : P → ℝ := fun p ↦ α * ∑ q : Fin d, v p.1 q (p.2 q)
  let S : P → ℝ := fun p ↦ ∑ q : Fin d, codeStep d N p.1 q (p.2 q)
  let bad : Set ℝ := (fun x : P × P ↦ -(V x.1 - V x.2) / (S x.1 - S x.2)) '' Set.univ
  have hbad_fin : bad.Finite := Set.finite_univ.image _
  have hIoo_inf : (Set.Ioo (0 : ℝ) (ε' / 2)).Infinite :=
    Set.Ioo_infinite (by linarith)
  obtain ⟨η, hη_mem, hη_not⟩ := hIoo_inf.exists_notMem_finite hbad_fin
  have hη_pos : 0 < η := hη_mem.1
  have hη_lt : η < ε' / 2 := hη_mem.2
  let w : Fin (2 * d + 1) → Fin d → Fin (N + 2) → ℝ :=
    fun i q k ↦ α * v i q k + η * codeStep d N i q k
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i q k₁ k₂ hk
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hv_mono i q hk) hα_nonneg)
      (mul_le_mul_of_nonneg_left (codeStep_mono d N i q hk) hη_pos.le)
  · intro i q k
    have hv01 := hv_mem i q k
    have hc01 := codeStep_mem_Icc d N i q k
    constructor
    · exact add_nonneg (mul_nonneg hα_nonneg hv01.1) (mul_nonneg hη_pos.le hc01.1)
    · calc
        α * v i q k + η * codeStep d N i q k ≤ α * 1 + η * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hv01.2 hα_nonneg)
            (mul_le_mul_of_nonneg_left hc01.2 hη_pos.le)
        _ ≤ 1 := by dsimp [α]; linarith
  · intro i q k
    have hv01 := hv_mem i q k
    have hc01 := codeStep_mem_Icc d N i q k
    rw [abs_le]
    have hdiff : w i q k - v i q k = η * codeStep d N i q k - (ε' / 2) * v i q k := by
      dsimp [w, α]; ring
    rw [hdiff]
    have h1 : 0 ≤ η * codeStep d N i q k := mul_nonneg hη_pos.le hc01.1
    have h2 : η * codeStep d N i q k ≤ ε' / 2 :=
      (mul_le_mul_of_nonneg_left hc01.2 hη_pos.le).trans (by linarith)
    have h3 : 0 ≤ (ε' / 2) * v i q k := mul_nonneg (by linarith) hv01.1
    have h4 : (ε' / 2) * v i q k ≤ ε' / 2 := by
      simpa using mul_le_mul_of_nonneg_left hv01.2 (by linarith : 0 ≤ ε' / 2)
    constructor <;> linarith
  · intro p₁ p₂ heq
    dsimp only at heq
    by_contra hne
    have hS_ne : S p₁ - S p₂ ≠ 0 :=
      sub_ne_zero.mpr ((sum_codeStep_injective d N).ne hne)
    have hsum_w : ∀ p : P, ∑ q : Fin d, w p.1 q (p.2 q) = V p + η * S p := by
      intro p
      simp only [w, V, S, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum_w p₁, hsum_w p₂] at heq
    have hη_eq : η = -(V p₁ - V p₂) / (S p₁ - S p₂) := by
      rw [eq_div_iff hS_ne]
      linarith
    exact hη_not ⟨(p₁, p₂), Set.mem_univ _, hη_eq.symm⟩

end Perturbation

end KolmogorovSuperposition
