/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# The $R_2$ Generalized Markov Surface and Its Solution Tree

This module develops the tree structure of positive coprime solutions to Rosenberger's generalized
Markov equation `R2`: `s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 = 6 * s * t * u` with `0 < s, t, u` and
`IsCoprime s t`.

Starting from the root `(1, 1, 1)`, the three Vieta involutions `r2Phi₁`, `r2Phi₂`, and `r2Phi₃`
preserve `r2Solutions` and satisfy a strict fixed-point classification (`r2Phi₁` and `r2Phi₃` are
fixed-point-free, while `(1, 1, 1)` is the unique fixed point of `r2Phi₂`). Using the linear
height `r2Height (s, t, u) = s + t + u`, every vertex `x ≠ (1, 1, 1)` in `r2Solutions` has a
unique neighbor of strictly smaller height, proving that `r2Graph` is a connected acyclic graph (a
tree) whose root `(1, 1, 1)` has degree `2` and every other vertex has degree `3`.

Every declaration in this module uses only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Surface and coprime solutions**: `PaperLib.Rosenberger.r2Form`,
  `PaperLib.Rosenberger.r2Form_def`, `PaperLib.Rosenberger.r2Form_apply`,
  `PaperLib.Rosenberger.r2Surface`, `PaperLib.Rosenberger.r2Surface_def`,
  `PaperLib.Rosenberger.mem_r2Surface_iff`, `PaperLib.Rosenberger.r2Solutions`,
  `PaperLib.Rosenberger.r2Solutions_def`, `PaperLib.Rosenberger.mem_r2Solutions_iff`,
  `PaperLib.Rosenberger.odd_fst_and_snd_of_mem_r2Solutions`,
  `PaperLib.Rosenberger.one_mem_r2Solutions`, `PaperLib.Rosenberger.five_one_one_mem_r2Solutions`.
- **Vieta involutions**: `PaperLib.Rosenberger.r2Phi₁`, `PaperLib.Rosenberger.r2Phi₁_def`,
  `PaperLib.Rosenberger.r2Phi₂`, `PaperLib.Rosenberger.r2Phi₂_def`,
  `PaperLib.Rosenberger.r2Phi₃`, `PaperLib.Rosenberger.r2Phi₃_def`, coordinate evaluations,
  involutivity, form preservation, and solution preservation.
- **Fixed points and distinctness of neighbors**: `PaperLib.Rosenberger.r2Phi₁_ne_self_of_mem`,
  `PaperLib.Rosenberger.r2Phi₃_ne_self_of_mem`, `PaperLib.Rosenberger.r2Phi₂_eq_self_iff_of_mem`,
  `PaperLib.Rosenberger.r2Phi₁_ne_r2Phi₂_of_mem`, `PaperLib.Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem`,
  `PaperLib.Rosenberger.r2Phi₂_ne_r2Phi₃_of_mem`.
- **Height and descent**: `PaperLib.Rosenberger.r2Height`, `PaperLib.Rosenberger.r2Height_def`,
  `PaperLib.Rosenberger.r2Height_apply`, `PaperLib.Rosenberger.r2Height_r2Phi₁_lt_iff`,
  `PaperLib.Rosenberger.r2Height_r2Phi₂_lt_iff`, `PaperLib.Rosenberger.r2Height_r2Phi₃_lt_iff`,
  `PaperLib.Rosenberger.exists_r2Phi_r2Height_lt_of_ne_one`.
- **The $R_2$ tree**: `PaperLib.Rosenberger.r2Graph`, `PaperLib.Rosenberger.r2Graph_adj`,
  `PaperLib.Rosenberger.instLocallyFiniteR2Graph`, `PaperLib.Rosenberger.r2Graph_degree_one`,
  `PaperLib.Rosenberger.r2Graph_degree_of_ne`, `PaperLib.Rosenberger.r2Graph_connected`,
  `PaperLib.Rosenberger.existsUnique_r2Height_lt_adj_of_ne_one`,
  `PaperLib.Rosenberger.r2Graph_isAcyclic`, `PaperLib.Rosenberger.r2Graph_isTree`.

## References

* Christian Aebi, Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice*,
  arXiv:2401.08827 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Rosenberger

/-! ### 1. The $R_2$ surface and positive coprime solutions -/

/-- The `R2` quadratic polynomial `s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 - 6 * s * t * u` on
`ℤ × ℤ × ℤ`. -/
@[expose]
def r2Form (x : ℤ × ℤ × ℤ) : ℤ :=
  x.1 ^ 2 + 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 - 6 * x.1 * x.2.1 * x.2.2

/-- Definitional equality for `PaperLib.Rosenberger.r2Form`. -/
lemma r2Form_def (x : ℤ × ℤ × ℤ) :
    r2Form x = x.1 ^ 2 + 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 - 6 * x.1 * x.2.1 * x.2.2 :=
  rfl

/-- Coordinate evaluation of `PaperLib.Rosenberger.r2Form`. -/
@[simp, grind =]
theorem r2Form_apply (s t u : ℤ) :
    r2Form (s, t, u) = s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 - 6 * s * t * u :=
  rfl

/-- The `R2` surface: triples `(s, t, u) ∈ ℤ × ℤ × ℤ` satisfying
`s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 = 6 * s * t * u`. -/
@[expose]
def r2Surface : Set (ℤ × ℤ × ℤ) :=
  {x | x.1 ^ 2 + 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 = 6 * x.1 * x.2.1 * x.2.2}

/-- Definitional equality for `PaperLib.Rosenberger.r2Surface`. -/
lemma r2Surface_def :
    r2Surface =
      {x : ℤ × ℤ × ℤ | x.1 ^ 2 + 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 = 6 * x.1 * x.2.1 * x.2.2} :=
  rfl

/-- Membership characterization for `PaperLib.Rosenberger.r2Surface`. -/
@[grind =]
theorem mem_r2Surface_iff {x : ℤ × ℤ × ℤ} :
    x ∈ r2Surface ↔ x.1 ^ 2 + 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 = 6 * x.1 * x.2.1 * x.2.2 :=
  Iff.rfl

/-- Membership in `PaperLib.Rosenberger.r2Surface` expressed via `PaperLib.Rosenberger.r2Form`. -/
theorem mem_r2Surface_iff_r2Form_eq_zero {x : ℤ × ℤ × ℤ} : x ∈ r2Surface ↔ r2Form x = 0 := by
  rw [mem_r2Surface_iff, r2Form_def, sub_eq_zero]

/-- The positive coprime `R2` solution set: triples `(s, t, u) ∈ ℤ × ℤ × ℤ` with `0 < s`, `0 < t`,
`0 < u`, `IsCoprime s t`, and `(s, t, u) ∈ r2Surface`. -/
@[expose]
def r2Solutions : Set (ℤ × ℤ × ℤ) :=
  {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧ IsCoprime x.1 x.2.1 ∧ x ∈ r2Surface}

/-- Definitional equality for `PaperLib.Rosenberger.r2Solutions`. -/
lemma r2Solutions_def :
    r2Solutions =
      {x : ℤ × ℤ × ℤ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧ IsCoprime x.1 x.2.1 ∧ x ∈ r2Surface} :=
  rfl

/-- Membership characterization for `PaperLib.Rosenberger.r2Solutions`. -/
@[grind =]
theorem mem_r2Solutions_iff {x : ℤ × ℤ × ℤ} :
    x ∈ r2Solutions ↔ 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧ IsCoprime x.1 x.2.1 ∧ x ∈ r2Surface :=
  Iff.rfl

/-- For every triple `(s, t, u) ∈ r2Solutions`, both `s` and `t` are odd. -/
theorem odd_fst_and_snd_of_mem_r2Solutions {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    Odd x.1 ∧ Odd x.2.1 := by
  obtain ⟨-, -, -, hcop, hsurf⟩ := mem_r2Solutions_iff.mp hx
  rw [mem_r2Surface_iff] at hsurf
  have heven : Even (x.1 ^ 2 + 3 * x.2.1 ^ 2) :=
    ⟨3 * x.1 * x.2.1 * x.2.2 - x.2.2 ^ 2, by linear_combination hsurf⟩
  have hiff : Even x.1 ↔ Even x.2.1 := by
    rw [Int.even_add, Int.even_pow' (by norm_num), Int.even_mul,
      Int.even_pow' (by norm_num)] at heven
    simp only [show ¬Even (3 : ℤ) by decide, false_or] at heven
    exact heven
  have hnot : ¬Even x.1 := by
    intro h1
    have h2 : Even x.2.1 := hiff.mp h1
    have hu : IsUnit (2 : ℤ) :=
      hcop.isUnit_of_dvd' (even_iff_two_dvd.mp h1) (even_iff_two_dvd.mp h2)
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  exact ⟨Int.not_even_iff_odd.mp hnot, Int.not_even_iff_odd.mp (mt hiff.mpr hnot)⟩

/-- The root triple `(1, 1, 1)` belongs to `PaperLib.Rosenberger.r2Solutions`. -/
@[simp]
theorem one_mem_r2Solutions : ((1 : ℤ), (1 : ℤ), (1 : ℤ)) ∈ r2Solutions := by
  refine mem_r2Solutions_iff.mpr ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_left, ?_⟩
  rw [mem_r2Surface_iff]
  norm_num

/-- Non-trivial witness: `(5, 1, 1)` belongs to `PaperLib.Rosenberger.r2Solutions`. -/
theorem five_one_one_mem_r2Solutions : ((5 : ℤ), (1 : ℤ), (1 : ℤ)) ∈ r2Solutions := by
  refine mem_r2Solutions_iff.mpr ⟨by norm_num, by norm_num, by norm_num, isCoprime_one_right, ?_⟩
  rw [mem_r2Surface_iff]
  norm_num

/-! ### 2. The three Vieta involutions on $R_2$ -/

/-- First Vieta involution on `ℤ × ℤ × ℤ`: `(s, t, u) ↦ (6 * t * u - s, t, u)`. -/
@[expose]
def r2Phi₁ (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (6 * x.2.1 * x.2.2 - x.1, x.2.1, x.2.2)

/-- Second Vieta involution on `ℤ × ℤ × ℤ`: `(s, t, u) ↦ (s, 2 * s * u - t, u)`. -/
@[expose]
def r2Phi₂ (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1, 2 * x.1 * x.2.2 - x.2.1, x.2.2)

/-- Third Vieta involution on `ℤ × ℤ × ℤ`: `(s, t, u) ↦ (s, t, 3 * s * t - u)`. -/
@[expose]
def r2Phi₃ (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1, x.2.1, 3 * x.1 * x.2.1 - x.2.2)

/-- Definitional equality for `PaperLib.Rosenberger.r2Phi₁`. -/
lemma r2Phi₁_def (x : ℤ × ℤ × ℤ) :
    r2Phi₁ x = (6 * x.2.1 * x.2.2 - x.1, x.2.1, x.2.2) :=
  rfl

/-- Definitional equality for `PaperLib.Rosenberger.r2Phi₂`. -/
lemma r2Phi₂_def (x : ℤ × ℤ × ℤ) :
    r2Phi₂ x = (x.1, 2 * x.1 * x.2.2 - x.2.1, x.2.2) :=
  rfl

/-- Definitional equality for `PaperLib.Rosenberger.r2Phi₃`. -/
lemma r2Phi₃_def (x : ℤ × ℤ × ℤ) :
    r2Phi₃ x = (x.1, x.2.1, 3 * x.1 * x.2.1 - x.2.2) :=
  rfl

@[simp, grind =] theorem r2Phi₁_fst (x : ℤ × ℤ × ℤ) :
    (r2Phi₁ x).1 = 6 * x.2.1 * x.2.2 - x.1 := rfl

@[simp, grind =] theorem r2Phi₁_snd_fst (x : ℤ × ℤ × ℤ) : (r2Phi₁ x).2.1 = x.2.1 := rfl

@[simp, grind =] theorem r2Phi₁_snd_snd (x : ℤ × ℤ × ℤ) : (r2Phi₁ x).2.2 = x.2.2 := rfl

@[simp, grind =] theorem r2Phi₂_fst (x : ℤ × ℤ × ℤ) : (r2Phi₂ x).1 = x.1 := rfl

@[simp, grind =] theorem r2Phi₂_snd_fst (x : ℤ × ℤ × ℤ) :
    (r2Phi₂ x).2.1 = 2 * x.1 * x.2.2 - x.2.1 := rfl

@[simp, grind =] theorem r2Phi₂_snd_snd (x : ℤ × ℤ × ℤ) : (r2Phi₂ x).2.2 = x.2.2 := rfl

@[simp, grind =] theorem r2Phi₃_fst (x : ℤ × ℤ × ℤ) : (r2Phi₃ x).1 = x.1 := rfl

@[simp, grind =] theorem r2Phi₃_snd_fst (x : ℤ × ℤ × ℤ) : (r2Phi₃ x).2.1 = x.2.1 := rfl

@[simp, grind =] theorem r2Phi₃_snd_snd (x : ℤ × ℤ × ℤ) :
    (r2Phi₃ x).2.2 = 3 * x.1 * x.2.1 - x.2.2 := rfl

/-- `PaperLib.Rosenberger.r2Phi₁` is an involution on `ℤ × ℤ × ℤ`. -/
@[simp, grind =]
theorem r2Phi₁_r2Phi₁ (x : ℤ × ℤ × ℤ) : r2Phi₁ (r2Phi₁ x) = x :=
  Prod.ext (by simp only [r2Phi₁_fst, r2Phi₁_snd_fst, r2Phi₁_snd_snd]; ring)
    (Prod.ext rfl rfl)

/-- `PaperLib.Rosenberger.r2Phi₂` is an involution on `ℤ × ℤ × ℤ`. -/
@[simp, grind =]
theorem r2Phi₂_r2Phi₂ (x : ℤ × ℤ × ℤ) : r2Phi₂ (r2Phi₂ x) = x :=
  Prod.ext rfl
    (Prod.ext (by simp only [r2Phi₂_fst, r2Phi₂_snd_fst, r2Phi₂_snd_snd]; ring) rfl)

/-- `PaperLib.Rosenberger.r2Phi₃` is an involution on `ℤ × ℤ × ℤ`. -/
@[simp, grind =]
theorem r2Phi₃_r2Phi₃ (x : ℤ × ℤ × ℤ) : r2Phi₃ (r2Phi₃ x) = x :=
  Prod.ext rfl
    (Prod.ext rfl (by simp only [r2Phi₃_fst, r2Phi₃_snd_fst, r2Phi₃_snd_snd]; ring))

/-- `PaperLib.Rosenberger.r2Phi₁` is involutive. -/
theorem r2Phi₁_involutive : Function.Involutive r2Phi₁ := r2Phi₁_r2Phi₁

/-- `PaperLib.Rosenberger.r2Phi₂` is involutive. -/
theorem r2Phi₂_involutive : Function.Involutive r2Phi₂ := r2Phi₂_r2Phi₂

/-- `PaperLib.Rosenberger.r2Phi₃` is involutive. -/
theorem r2Phi₃_involutive : Function.Involutive r2Phi₃ := r2Phi₃_r2Phi₃

/-- `PaperLib.Rosenberger.r2Phi₁` is injective. -/
@[simp, grind =]
theorem r2Phi₁_inj {x y : ℤ × ℤ × ℤ} : r2Phi₁ x = r2Phi₁ y ↔ x = y :=
  r2Phi₁_involutive.injective.eq_iff

/-- `PaperLib.Rosenberger.r2Phi₂` is injective. -/
@[simp, grind =]
theorem r2Phi₂_inj {x y : ℤ × ℤ × ℤ} : r2Phi₂ x = r2Phi₂ y ↔ x = y :=
  r2Phi₂_involutive.injective.eq_iff

/-- `PaperLib.Rosenberger.r2Phi₃` is injective. -/
@[simp, grind =]
theorem r2Phi₃_inj {x y : ℤ × ℤ × ℤ} : r2Phi₃ x = r2Phi₃ y ↔ x = y :=
  r2Phi₃_involutive.injective.eq_iff

/-- `PaperLib.Rosenberger.r2Phi₁` preserves `PaperLib.Rosenberger.r2Form`. -/
@[simp, grind =]
theorem r2Form_r2Phi₁ (x : ℤ × ℤ × ℤ) : r2Form (r2Phi₁ x) = r2Form x := by
  simp only [r2Form_def, r2Phi₁_fst, r2Phi₁_snd_fst, r2Phi₁_snd_snd]
  ring

/-- `PaperLib.Rosenberger.r2Phi₂` preserves `PaperLib.Rosenberger.r2Form`. -/
@[simp, grind =]
theorem r2Form_r2Phi₂ (x : ℤ × ℤ × ℤ) : r2Form (r2Phi₂ x) = r2Form x := by
  simp only [r2Form_def, r2Phi₂_fst, r2Phi₂_snd_fst, r2Phi₂_snd_snd]
  ring

/-- `PaperLib.Rosenberger.r2Phi₃` preserves `PaperLib.Rosenberger.r2Form`. -/
@[simp, grind =]
theorem r2Form_r2Phi₃ (x : ℤ × ℤ × ℤ) : r2Form (r2Phi₃ x) = r2Form x := by
  simp only [r2Form_def, r2Phi₃_fst, r2Phi₃_snd_fst, r2Phi₃_snd_snd]
  ring

/-- `PaperLib.Rosenberger.r2Phi₁` preserves `PaperLib.Rosenberger.r2Surface` in both directions. -/
@[simp, grind =]
theorem r2Phi₁_mem_r2Surface_iff {x : ℤ × ℤ × ℤ} : r2Phi₁ x ∈ r2Surface ↔ x ∈ r2Surface := by
  simp only [mem_r2Surface_iff_r2Form_eq_zero, r2Form_r2Phi₁]

/-- `PaperLib.Rosenberger.r2Phi₂` preserves `PaperLib.Rosenberger.r2Surface` in both directions. -/
@[simp, grind =]
theorem r2Phi₂_mem_r2Surface_iff {x : ℤ × ℤ × ℤ} : r2Phi₂ x ∈ r2Surface ↔ x ∈ r2Surface := by
  simp only [mem_r2Surface_iff_r2Form_eq_zero, r2Form_r2Phi₂]

/-- `PaperLib.Rosenberger.r2Phi₃` preserves `PaperLib.Rosenberger.r2Surface` in both directions. -/
@[simp, grind =]
theorem r2Phi₃_mem_r2Surface_iff {x : ℤ × ℤ × ℤ} : r2Phi₃ x ∈ r2Surface ↔ x ∈ r2Surface := by
  simp only [mem_r2Surface_iff_r2Form_eq_zero, r2Form_r2Phi₃]

/-- Vieta product relation in the first coordinate on `PaperLib.Rosenberger.r2Surface`. -/
theorem r2Phi₁_fst_mul_fst {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Surface) :
    (r2Phi₁ x).1 * x.1 = 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 := by
  rw [mem_r2Surface_iff] at hx
  rw [r2Phi₁_fst]
  linear_combination -hx

/-- Vieta product relation in the second coordinate on `PaperLib.Rosenberger.r2Surface`. -/
theorem three_mul_r2Phi₂_snd_mul_snd {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Surface) :
    3 * (r2Phi₂ x).2.1 * x.2.1 = x.1 ^ 2 + 2 * x.2.2 ^ 2 := by
  rw [mem_r2Surface_iff] at hx
  rw [r2Phi₂_snd_fst]
  linear_combination -hx

/-- Vieta product relation in the third coordinate on `PaperLib.Rosenberger.r2Surface`. -/
theorem two_mul_r2Phi₃_thd_mul_thd {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Surface) :
    2 * (r2Phi₃ x).2.2 * x.2.2 = x.1 ^ 2 + 3 * x.2.1 ^ 2 := by
  rw [mem_r2Surface_iff] at hx
  rw [r2Phi₃_snd_snd]
  linear_combination -hx

private theorem r2Phi₁_mem_r2Solutions {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Phi₁ x ∈ r2Solutions := by
  obtain ⟨hx1, hx2, hx3, hcop, hsurf⟩ := mem_r2Solutions_iff.mp hx
  refine mem_r2Solutions_iff.mpr ⟨?_, hx2, hx3, ?_, r2Phi₁_mem_r2Surface_iff.mpr hsurf⟩
  · have hmul := r2Phi₁_fst_mul_fst hsurf
    have hpos : 0 < 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 := by nlinarith
    nlinarith
  · rw [r2Phi₁_fst, r2Phi₁_snd_fst]
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨-u, v + 6 * u * x.2.2, ?_⟩
    linear_combination huv

private theorem r2Phi₂_mem_r2Solutions {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Phi₂ x ∈ r2Solutions := by
  obtain ⟨hx1, hx2, hx3, hcop, hsurf⟩ := mem_r2Solutions_iff.mp hx
  refine mem_r2Solutions_iff.mpr ⟨hx1, ?_, hx3, ?_, r2Phi₂_mem_r2Surface_iff.mpr hsurf⟩
  · have hmul := three_mul_r2Phi₂_snd_mul_snd hsurf
    have hpos : 0 < x.1 ^ 2 + 2 * x.2.2 ^ 2 := by nlinarith
    nlinarith
  · rw [r2Phi₂_fst, r2Phi₂_snd_fst]
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u + 2 * v * x.2.2, -v, ?_⟩
    linear_combination huv

private theorem r2Phi₃_mem_r2Solutions {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Phi₃ x ∈ r2Solutions := by
  obtain ⟨hx1, hx2, hx3, hcop, hsurf⟩ := mem_r2Solutions_iff.mp hx
  refine mem_r2Solutions_iff.mpr ⟨hx1, hx2, ?_, hcop, r2Phi₃_mem_r2Surface_iff.mpr hsurf⟩
  have hmul := two_mul_r2Phi₃_thd_mul_thd hsurf
  have hpos : 0 < x.1 ^ 2 + 3 * x.2.1 ^ 2 := by nlinarith
  nlinarith

/-- `PaperLib.Rosenberger.r2Phi₁` preserves `PaperLib.Rosenberger.r2Solutions` in both
directions. -/
@[simp, grind =]
theorem r2Phi₁_mem_r2Solutions_iff {x : ℤ × ℤ × ℤ} :
    r2Phi₁ x ∈ r2Solutions ↔ x ∈ r2Solutions :=
  ⟨fun h ↦ r2Phi₁_r2Phi₁ x ▸ r2Phi₁_mem_r2Solutions h, r2Phi₁_mem_r2Solutions⟩

/-- `PaperLib.Rosenberger.r2Phi₂` preserves `PaperLib.Rosenberger.r2Solutions` in both
directions. -/
@[simp, grind =]
theorem r2Phi₂_mem_r2Solutions_iff {x : ℤ × ℤ × ℤ} :
    r2Phi₂ x ∈ r2Solutions ↔ x ∈ r2Solutions :=
  ⟨fun h ↦ r2Phi₂_r2Phi₂ x ▸ r2Phi₂_mem_r2Solutions h, r2Phi₂_mem_r2Solutions⟩

/-- `PaperLib.Rosenberger.r2Phi₃` preserves `PaperLib.Rosenberger.r2Solutions` in both
directions. -/
@[simp, grind =]
theorem r2Phi₃_mem_r2Solutions_iff {x : ℤ × ℤ × ℤ} :
    r2Phi₃ x ∈ r2Solutions ↔ x ∈ r2Solutions :=
  ⟨fun h ↦ r2Phi₃_r2Phi₃ x ▸ r2Phi₃_mem_r2Solutions h, r2Phi₃_mem_r2Solutions⟩

/-! ### 3. Fixed-point classification and neighbor distinctness -/

/-- `PaperLib.Rosenberger.r2Phi₁` has no fixed points in `PaperLib.Rosenberger.r2Solutions`. -/
theorem r2Phi₁_ne_self_of_mem {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) : r2Phi₁ x ≠ x := by
  intro heq
  obtain ⟨hx1, hx2, hx3, hcop, hsurf⟩ := mem_r2Solutions_iff.mp hx
  rw [mem_r2Surface_iff] at hsurf
  have hfst : 6 * x.2.1 * x.2.2 - x.1 = x.1 := congrArg Prod.fst heq
  have hs : x.1 = 3 * x.2.1 * x.2.2 := by linarith
  have ht_dvd : x.2.1 ∣ x.1 := ⟨3 * x.2.2, by linear_combination hs⟩
  have hu : IsUnit x.2.1 := hcop.symm.isUnit_of_dvd ht_dvd
  have ht1 : x.2.1 = 1 := by rcases Int.isUnit_iff.mp hu with h | h <;> omega
  rw [ht1, hs, ht1] at hsurf
  have hcontra : 7 * x.2.2 ^ 2 = 3 := by linear_combination -hsurf
  nlinarith [sq_nonneg x.2.2]

/-- `PaperLib.Rosenberger.r2Phi₃` has no fixed points in `PaperLib.Rosenberger.r2Solutions`. -/
theorem r2Phi₃_ne_self_of_mem {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) : r2Phi₃ x ≠ x := by
  intro heq
  obtain ⟨hodd1, hodd2⟩ := odd_fst_and_snd_of_mem_r2Solutions hx
  have hthd : 3 * x.1 * x.2.1 - x.2.2 = x.2.2 := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) heq
  have hmul : 2 * x.2.2 = 3 * x.1 * x.2.1 := by linarith
  have hodd_rhs : Odd (3 * x.1 * x.2.1) := ((by decide : Odd (3 : ℤ)).mul hodd1).mul hodd2
  have heven_lhs : Even (2 * x.2.2) := ⟨x.2.2, by ring⟩
  rw [hmul] at heven_lhs
  exact (Int.not_even_iff_odd.mpr hodd_rhs) heven_lhs

/-- `(1, 1, 1)` is the unique fixed point of `PaperLib.Rosenberger.r2Phi₂` in
`PaperLib.Rosenberger.r2Solutions`. -/
theorem r2Phi₂_eq_self_iff_of_mem {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Phi₂ x = x ↔ x = (1, 1, 1) := by
  constructor
  · intro heq
    obtain ⟨hx1, hx2, hx3, hcop, hsurf⟩ := mem_r2Solutions_iff.mp hx
    rw [mem_r2Surface_iff] at hsurf
    have hsnd : 2 * x.1 * x.2.2 - x.2.1 = x.2.1 := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) heq
    have ht : x.2.1 = x.1 * x.2.2 := by linarith
    have hs_dvd : x.1 ∣ x.2.1 := ⟨x.2.2, ht⟩
    have hu : IsUnit x.1 := hcop.isUnit_of_dvd hs_dvd
    have hs1 : x.1 = 1 := by rcases Int.isUnit_iff.mp hu with h | h <;> omega
    rw [hs1, ht, hs1] at hsurf
    have hu2 : x.2.2 ^ 2 = 1 := by linear_combination -hsurf
    have hu1 : x.2.2 = 1 := by nlinarith
    have ht1 : x.2.1 = 1 := by linear_combination ht + hs1 * x.2.2 + hu1
    ext <;> simp [hs1, ht1, hu1]
  · rintro rfl
    ext <;> simp

/-- For `x ∈ r2Solutions` with `x ≠ (1, 1, 1)`, `PaperLib.Rosenberger.r2Phi₂ x ≠ x`. -/
theorem r2Phi₂_ne_self_of_mem_of_ne {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions)
    (hne : x ≠ (1, 1, 1)) : r2Phi₂ x ≠ x :=
  mt (r2Phi₂_eq_self_iff_of_mem hx).mp hne

/-- For every `x ∈ r2Solutions`, `r2Phi₁ x ≠ r2Phi₂ x`. -/
theorem r2Phi₁_ne_r2Phi₂_of_mem {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Phi₁ x ≠ r2Phi₂ x := by
  intro heq
  apply r2Phi₁_ne_self_of_mem hx
  have hfst : 6 * x.2.1 * x.2.2 - x.1 = x.1 := congrArg Prod.fst heq
  ext <;> simp [hfst]

/-- For every `x ∈ r2Solutions`, `r2Phi₁ x ≠ r2Phi₃ x`. -/
theorem r2Phi₁_ne_r2Phi₃_of_mem {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Phi₁ x ≠ r2Phi₃ x := by
  intro heq
  apply r2Phi₁_ne_self_of_mem hx
  have hfst : 6 * x.2.1 * x.2.2 - x.1 = x.1 := congrArg Prod.fst heq
  ext <;> simp [hfst]

/-- For every `x ∈ r2Solutions`, `r2Phi₂ x ≠ r2Phi₃ x`. -/
theorem r2Phi₂_ne_r2Phi₃_of_mem {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Phi₂ x ≠ r2Phi₃ x := by
  intro heq
  apply r2Phi₃_ne_self_of_mem hx
  have hthd : x.2.2 = 3 * x.1 * x.2.1 - x.2.2 :=
    congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) heq
  ext <;> simp [hthd.symm]

/-! ### 4. Height function and descent along $R_2$ -/

/-- Linear height `s + t + u` of a triple `(s, t, u) ∈ ℤ × ℤ × ℤ`. -/
@[expose]
def r2Height (x : ℤ × ℤ × ℤ) : ℤ :=
  x.1 + x.2.1 + x.2.2

/-- Definitional equality for `PaperLib.Rosenberger.r2Height`. -/
lemma r2Height_def (x : ℤ × ℤ × ℤ) : r2Height x = x.1 + x.2.1 + x.2.2 :=
  rfl

/-- Coordinate evaluation of `PaperLib.Rosenberger.r2Height`. -/
@[simp, grind =]
theorem r2Height_apply (s t u : ℤ) : r2Height (s, t, u) = s + t + u :=
  rfl

/-- Every point of `PaperLib.Rosenberger.r2Solutions` has strictly positive height. -/
theorem r2Height_pos_of_mem {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) : 0 < r2Height x := by
  obtain ⟨hx1, hx2, hx3, -, -⟩ := mem_r2Solutions_iff.mp hx
  rw [r2Height_def]
  linarith

/-- `r2Phi₁` strictly lowers the height of `x ∈ r2Solutions` if and only if
`3 * t ^ 2 + 2 * u ^ 2 < s ^ 2`. -/
theorem r2Height_r2Phi₁_lt_iff {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Height (r2Phi₁ x) < r2Height x ↔ 3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 < x.1 ^ 2 := by
  obtain ⟨hx1, -, -, -, hsurf⟩ := mem_r2Solutions_iff.mp hx
  have hmul := r2Phi₁_fst_mul_fst hsurf
  rw [r2Height_def, r2Height_def, r2Phi₁_fst, r2Phi₁_snd_fst, r2Phi₁_snd_snd]
  constructor
  · intro hlt
    have hlt' : (r2Phi₁ x).1 < x.1 := by rw [r2Phi₁_fst]; linarith
    nlinarith
  · intro hsq
    have hlt' : (r2Phi₁ x).1 < x.1 := by nlinarith
    rw [r2Phi₁_fst] at hlt'
    linarith

/-- `r2Phi₂` strictly lowers the height of `x ∈ r2Solutions` if and only if
`s ^ 2 + 2 * u ^ 2 < 3 * t ^ 2`. -/
theorem r2Height_r2Phi₂_lt_iff {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Height (r2Phi₂ x) < r2Height x ↔ x.1 ^ 2 + 2 * x.2.2 ^ 2 < 3 * x.2.1 ^ 2 := by
  obtain ⟨-, hx2, -, -, hsurf⟩ := mem_r2Solutions_iff.mp hx
  have hmul := three_mul_r2Phi₂_snd_mul_snd hsurf
  rw [r2Height_def, r2Height_def, r2Phi₂_fst, r2Phi₂_snd_fst, r2Phi₂_snd_snd]
  constructor
  · intro hlt
    have hlt' : (r2Phi₂ x).2.1 < x.2.1 := by rw [r2Phi₂_snd_fst]; linarith
    nlinarith
  · intro hsq
    have hlt' : (r2Phi₂ x).2.1 < x.2.1 := by nlinarith
    rw [r2Phi₂_snd_fst] at hlt'
    linarith

/-- `r2Phi₃` strictly lowers the height of `x ∈ r2Solutions` if and only if
`s ^ 2 + 3 * t ^ 2 < 2 * u ^ 2`. -/
theorem r2Height_r2Phi₃_lt_iff {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions) :
    r2Height (r2Phi₃ x) < r2Height x ↔ x.1 ^ 2 + 3 * x.2.1 ^ 2 < 2 * x.2.2 ^ 2 := by
  obtain ⟨-, -, hx3, -, hsurf⟩ := mem_r2Solutions_iff.mp hx
  have hmul := two_mul_r2Phi₃_thd_mul_thd hsurf
  rw [r2Height_def, r2Height_def, r2Phi₃_fst, r2Phi₃_snd_fst, r2Phi₃_snd_snd]
  constructor
  · intro hlt
    have hlt' : (r2Phi₃ x).2.2 < x.2.2 := by rw [r2Phi₃_snd_snd]; linarith
    nlinarith
  · intro hsq
    have hlt' : (r2Phi₃ x).2.2 < x.2.2 := by nlinarith
    rw [r2Phi₃_snd_snd] at hlt'
    linarith

/-- Pairwise disjointness of the three height-drop inequalities. -/
theorem not_both_r2Height_lt₁₂ (x : ℤ × ℤ × ℤ) :
    ¬ (3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 < x.1 ^ 2 ∧ x.1 ^ 2 + 2 * x.2.2 ^ 2 < 3 * x.2.1 ^ 2) := by
  rintro ⟨h1, h2⟩
  nlinarith [sq_nonneg x.2.2]

/-- Pairwise disjointness of the first and third height-drop inequalities. -/
theorem not_both_r2Height_lt₁₃ (x : ℤ × ℤ × ℤ) :
    ¬ (3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 < x.1 ^ 2 ∧ x.1 ^ 2 + 3 * x.2.1 ^ 2 < 2 * x.2.2 ^ 2) := by
  rintro ⟨h1, h2⟩
  nlinarith [sq_nonneg x.2.1]

/-- Pairwise disjointness of the second and third height-drop inequalities. -/
theorem not_both_r2Height_lt₂₃ (x : ℤ × ℤ × ℤ) :
    ¬ (x.1 ^ 2 + 2 * x.2.2 ^ 2 < 3 * x.2.1 ^ 2 ∧ x.1 ^ 2 + 3 * x.2.1 ^ 2 < 2 * x.2.2 ^ 2) := by
  rintro ⟨h1, h2⟩
  nlinarith [sq_nonneg x.1]

/-- Helper for `exists_r2Phi_r2Height_lt_of_ne_one`: when `s` is largest and all three Vieta moves
fail to lower the height, `(s, t, u) = (1, 1, 1)`. -/
private lemma r2_eq_one_of_max_fst {s t u : ℤ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hts : t ≤ s) (hus : u ≤ s) (hsurf : s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 = 6 * s * t * u)
    (hs1 : s ^ 2 ≤ 3 * t ^ 2 + 2 * u ^ 2) : s = 1 ∧ t = 1 ∧ u = 1 := by
  have hs' : s ≤ 6 * t * u - s := by
    have hmul : s * (6 * t * u - s) = 3 * t ^ 2 + 2 * u ^ 2 := by linear_combination -hsurf
    nlinarith
  rcases le_total u t with hut | htu
  · have hq : 0 ≤ (t - s) * (t - (6 * t * u - s)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hid : (t - s) * (t - (6 * t * u - s)) = 4 * t ^ 2 + 2 * u ^ 2 - 6 * t ^ 2 * u := by
      linear_combination -hsurf
    have hu1 : u = 1 := by nlinarith [sq_nonneg t]
    subst hu1
    have ht1 : t = 1 := by nlinarith
    subst ht1
    have hs_eq : (s - 1) * (s - 5) = 0 := by linear_combination hsurf
    have hs1' : s = 1 := by nlinarith
    exact ⟨hs1', rfl, rfl⟩
  · have hq : 0 ≤ (u - s) * (u - (6 * t * u - s)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hid : (u - s) * (u - (6 * t * u - s)) = 3 * t ^ 2 + 3 * u ^ 2 - 6 * t * u ^ 2 := by
      linear_combination -hsurf
    have ht1 : t = 1 := by nlinarith [sq_nonneg u]
    subst ht1
    have hu1 : u = 1 := by nlinarith
    subst hu1
    have hs1' : s = 1 := by nlinarith
    exact ⟨hs1', rfl, rfl⟩

/-- Helper for `exists_r2Phi_r2Height_lt_of_ne_one`: when `t` is largest and all three Vieta moves
fail to lower the height, `(s, t, u) = (1, 1, 1)`. -/
private lemma r2_eq_one_of_max_snd {s t u : ℤ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hst : s ≤ t) (hut : u ≤ t) (hsurf : s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 = 6 * s * t * u)
    (ht1 : 3 * t ^ 2 ≤ s ^ 2 + 2 * u ^ 2) : s = 1 ∧ t = 1 ∧ u = 1 := by
  have ht' : t ≤ 2 * s * u - t := by
    have hmul : 3 * t * (2 * s * u - t) = s ^ 2 + 2 * u ^ 2 := by linear_combination -hsurf
    nlinarith
  rcases le_total u s with hus | hsu
  · have hq : 0 ≤ 3 * (s - t) * (s - (2 * s * u - t)) := by
      have h1 : 0 ≤ (s - t) * (s - (2 * s * u - t)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    have hid : 3 * (s - t) * (s - (2 * s * u - t)) = 4 * s ^ 2 + 2 * u ^ 2 - 6 * s ^ 2 * u := by
      linear_combination -hsurf
    have hu1 : u = 1 := by nlinarith [sq_nonneg s]
    subst hu1
    have hs1 : s = 1 := by nlinarith
    subst hs1
    have ht1' : 3 * (t - 1) ^ 2 = 0 := by linear_combination hsurf
    have ht1'' : t = 1 := by nlinarith
    exact ⟨rfl, ht1'', rfl⟩
  · have hq : 0 ≤ 3 * (u - t) * (u - (2 * s * u - t)) := by
      have h1 : 0 ≤ (u - t) * (u - (2 * s * u - t)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    have hid : 3 * (u - t) * (u - (2 * s * u - t)) = s ^ 2 + 5 * u ^ 2 - 6 * s * u ^ 2 := by
      linear_combination -hsurf
    have hs1 : s = 1 := by nlinarith [sq_nonneg u]
    subst hs1
    have hu1 : u = 1 := by nlinarith
    subst hu1
    have ht1' : 3 * (t - 1) ^ 2 = 0 := by linear_combination hsurf
    have ht1'' : t = 1 := by nlinarith
    exact ⟨rfl, ht1'', rfl⟩

/-- Helper for `exists_r2Phi_r2Height_lt_of_ne_one`: when `u` is largest and all three Vieta moves
fail to lower the height, `(s, t, u) = (1, 1, 1)`. -/
private lemma r2_eq_one_of_max_thd {s t u : ℤ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hsu : s ≤ u) (htu : t ≤ u) (hsurf : s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 = 6 * s * t * u)
    (hu1 : 2 * u ^ 2 ≤ s ^ 2 + 3 * t ^ 2) : s = 1 ∧ t = 1 ∧ u = 1 := by
  have hu' : u ≤ 3 * s * t - u := by
    have hmul : 2 * u * (3 * s * t - u) = s ^ 2 + 3 * t ^ 2 := by linear_combination -hsurf
    nlinarith
  rcases le_total t s with hts | hst
  · have hq : 0 ≤ 2 * (s - u) * (s - (3 * s * t - u)) := by
      have h1 : 0 ≤ (s - u) * (s - (3 * s * t - u)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    have hid : 2 * (s - u) * (s - (3 * s * t - u)) = 3 * s ^ 2 + 3 * t ^ 2 - 6 * s ^ 2 * t := by
      linear_combination -hsurf
    have ht1 : t = 1 := by nlinarith [sq_nonneg s]
    subst ht1
    have hs1 : s = 1 := by nlinarith
    subst hs1
    have hu_eq : 2 * (u - 1) * (u - 2) = 0 := by linear_combination hsurf
    have hu1' : u = 1 := by nlinarith
    exact ⟨rfl, rfl, hu1'⟩
  · have hq : 0 ≤ 2 * (t - u) * (t - (3 * s * t - u)) := by
      have h1 : 0 ≤ (t - u) * (t - (3 * s * t - u)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    have hid : 2 * (t - u) * (t - (3 * s * t - u)) = s ^ 2 + 5 * t ^ 2 - 6 * s * t ^ 2 := by
      linear_combination -hsurf
    have hs1 : s = 1 := by nlinarith [sq_nonneg t]
    subst hs1
    have ht1 : t = 1 := by nlinarith
    subst ht1
    have hu_eq : 2 * (u - 1) * (u - 2) = 0 := by linear_combination hsurf
    have hu1' : u = 1 := by nlinarith
    exact ⟨rfl, rfl, hu1'⟩

/-- Every solution `x ∈ r2Solutions` distinct from `(1, 1, 1)` satisfies at least one (hence a
unique) of the three height-drop inequalities. -/
theorem exists_r2Phi_r2Height_lt_of_ne_one {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions)
    (hne : x ≠ (1, 1, 1)) :
    3 * x.2.1 ^ 2 + 2 * x.2.2 ^ 2 < x.1 ^ 2 ∨
      x.1 ^ 2 + 2 * x.2.2 ^ 2 < 3 * x.2.1 ^ 2 ∨
      x.1 ^ 2 + 3 * x.2.1 ^ 2 < 2 * x.2.2 ^ 2 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3⟩ := hnone
  obtain ⟨hx1, hx2, hx3, -, hsurf⟩ := mem_r2Solutions_iff.mp hx
  rw [mem_r2Surface_iff] at hsurf
  rcases le_total x.2.1 x.1 with hts | hst
  · rcases le_total x.2.2 x.1 with hus | hsu
    · obtain ⟨hs, ht, hu⟩ := r2_eq_one_of_max_fst hx1 hx2 hx3 hts hus hsurf h1
      exact hne (by ext <;> simp [hs, ht, hu])
    · obtain ⟨hs, ht, hu⟩ :=
        r2_eq_one_of_max_thd hx1 hx2 hx3 hsu (hts.trans hsu) hsurf h3
      exact hne (by ext <;> simp [hs, ht, hu])
  · rcases le_total x.2.2 x.2.1 with hut | htu
    · obtain ⟨hs, ht, hu⟩ := r2_eq_one_of_max_snd hx1 hx2 hx3 hst hut hsurf h2
      exact hne (by ext <;> simp [hs, ht, hu])
    · obtain ⟨hs, ht, hu⟩ :=
        r2_eq_one_of_max_thd hx1 hx2 hx3 (hst.trans htu) htu hsurf h3
      exact hne (by ext <;> simp [hs, ht, hu])

/-- Every solution `x ∈ r2Solutions` distinct from `(1, 1, 1)` has a Vieta move strictly
decreasing its height. -/
theorem exists_r2Height_r2Phi_lt_of_ne_one {x : ℤ × ℤ × ℤ} (hx : x ∈ r2Solutions)
    (hne : x ≠ (1, 1, 1)) :
    r2Height (r2Phi₁ x) < r2Height x ∨
      r2Height (r2Phi₂ x) < r2Height x ∨
      r2Height (r2Phi₃ x) < r2Height x := by
  rcases exists_r2Phi_r2Height_lt_of_ne_one hx hne with h1 | h2 | h3
  · exact Or.inl ((r2Height_r2Phi₁_lt_iff hx).mpr h1)
  · exact Or.inr (Or.inl ((r2Height_r2Phi₂_lt_iff hx).mpr h2))
  · exact Or.inr (Or.inr ((r2Height_r2Phi₃_lt_iff hx).mpr h3))

/-! ### 5. The $R_2$ tree -/

/-- The simple graph on `PaperLib.Rosenberger.r2Solutions` joining distinct triples related by one
of the three Vieta involutions `r2Phi₁`, `r2Phi₂`, or `r2Phi₃`. -/
@[expose]
def r2Graph : SimpleGraph r2Solutions :=
  SimpleGraph.fromRel fun x y ↦ r2Phi₁ x.val = y.val ∨ r2Phi₂ x.val = y.val ∨ r2Phi₃ x.val = y.val

/-- Two vertices `x, y : r2Solutions` are adjacent in `PaperLib.Rosenberger.r2Graph` if and only if
they are distinct and `y` is obtained from `x` by `r2Phi₁`, `r2Phi₂`, or `r2Phi₃`. -/
theorem r2Graph_adj {x y : r2Solutions} :
    r2Graph.Adj x y ↔
      x ≠ y ∧ (r2Phi₁ x.val = y.val ∨ r2Phi₂ x.val = y.val ∨ r2Phi₃ x.val = y.val) := by
  rw [r2Graph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ or_iff_left_of_imp ?_
  rintro (h | h | h)
  · exact Or.inl (by rw [← h, r2Phi₁_r2Phi₁])
  · exact Or.inr (Or.inl (by rw [← h, r2Phi₂_r2Phi₂]))
  · exact Or.inr (Or.inr (by rw [← h, r2Phi₃_r2Phi₃]))

/-- `PaperLib.Rosenberger.r2Graph` is locally finite: every vertex has at most three neighbors. -/
noncomputable instance instLocallyFiniteR2Graph : r2Graph.LocallyFinite := fun x ↦
  let v₁ : r2Solutions := ⟨r2Phi₁ x.val, r2Phi₁_mem_r2Solutions_iff.mpr x.property⟩
  let v₂ : r2Solutions := ⟨r2Phi₂ x.val, r2Phi₂_mem_r2Solutions_iff.mpr x.property⟩
  let v₃ : r2Solutions := ⟨r2Phi₃ x.val, r2Phi₃_mem_r2Solutions_iff.mpr x.property⟩
  ((Set.Finite.insert v₁ (Set.Finite.insert v₂ (Set.finite_singleton v₃))).subset fun y hy ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rcases (r2Graph_adj.mp hy).2 with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr h3.symm)).fintype

/-- The root vertex `(1, 1, 1)` of `PaperLib.Rosenberger.r2Graph` has degree `2`. -/
@[simp]
theorem r2Graph_degree_one : r2Graph.degree ⟨(1, 1, 1), one_mem_r2Solutions⟩ = 2 := by
  classical
  let v₀ : r2Solutions := ⟨(1, 1, 1), one_mem_r2Solutions⟩
  let v₁ : r2Solutions := ⟨r2Phi₁ (1, 1, 1), r2Phi₁_mem_r2Solutions_iff.mpr one_mem_r2Solutions⟩
  let v₃ : r2Solutions := ⟨r2Phi₃ (1, 1, 1), r2Phi₃_mem_r2Solutions_iff.mpr one_mem_r2Solutions⟩
  have hne₁₃ : v₁ ≠ v₃ := fun h ↦
    r2Phi₁_ne_r2Phi₃_of_mem one_mem_r2Solutions (congrArg Subtype.val h)
  have hfin : r2Graph.neighborFinset v₀ = {v₁, v₃} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, r2Graph_adj, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨hxy, h1 | h2 | h3⟩
      · exact Or.inl h1.symm
      · exfalso
        have hfix : r2Phi₂ (1, 1, 1) = (1, 1, 1) :=
          (r2Phi₂_eq_self_iff_of_mem one_mem_r2Solutions).mpr rfl
        exact hxy (Subtype.ext (hfix.symm.trans h2))
      · exact Or.inr h3.symm
    · rintro (hy | hy)
      · refine ⟨fun h ↦ r2Phi₁_ne_self_of_mem one_mem_r2Solutions ?_, Or.inl hy.symm⟩
        calc r2Phi₁ (1, 1, 1) = y.val := hy.symm
          _ = (1, 1, 1) := (congrArg Subtype.val h).symm
      · refine ⟨fun h ↦ r2Phi₃_ne_self_of_mem one_mem_r2Solutions ?_, Or.inr (Or.inr hy.symm)⟩
        calc r2Phi₃ (1, 1, 1) = y.val := hy.symm
          _ = (1, 1, 1) := (congrArg Subtype.val h).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin, Finset.card_pair hne₁₃]

/-- Every vertex `x : r2Solutions` other than `(1, 1, 1)` has degree `3` in
`PaperLib.Rosenberger.r2Graph`. -/
theorem r2Graph_degree_of_ne {x : r2Solutions} (hx : x.val ≠ (1, 1, 1)) :
    r2Graph.degree x = 3 := by
  classical
  let v₁ : r2Solutions := ⟨r2Phi₁ x.val, r2Phi₁_mem_r2Solutions_iff.mpr x.property⟩
  let v₂ : r2Solutions := ⟨r2Phi₂ x.val, r2Phi₂_mem_r2Solutions_iff.mpr x.property⟩
  let v₃ : r2Solutions := ⟨r2Phi₃ x.val, r2Phi₃_mem_r2Solutions_iff.mpr x.property⟩
  have hne₁₂ : v₁ ≠ v₂ := fun h ↦ r2Phi₁_ne_r2Phi₂_of_mem x.property (congrArg Subtype.val h)
  have hne₁₃ : v₁ ≠ v₃ := fun h ↦ r2Phi₁_ne_r2Phi₃_of_mem x.property (congrArg Subtype.val h)
  have hne₂₃ : v₂ ≠ v₃ := fun h ↦ r2Phi₂_ne_r2Phi₃_of_mem x.property (congrArg Subtype.val h)
  have hfin : r2Graph.neighborFinset x = {v₁, v₂, v₃} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, r2Graph_adj, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨-, h1 | h2 | h3⟩
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h2.symm)
      · exact Or.inr (Or.inr h3.symm)
    · rintro (hy | hy | hy)
      · refine ⟨fun h ↦ r2Phi₁_ne_self_of_mem x.property ?_, Or.inl hy.symm⟩
        exact hy.symm.trans (congrArg Subtype.val h).symm
      · refine ⟨fun h ↦ r2Phi₂_ne_self_of_mem_of_ne x.property hx ?_, Or.inr (Or.inl hy.symm)⟩
        exact hy.symm.trans (congrArg Subtype.val h).symm
      · refine ⟨fun h ↦ r2Phi₃_ne_self_of_mem x.property ?_, Or.inr (Or.inr hy.symm)⟩
        exact hy.symm.trans (congrArg Subtype.val h).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin,
    Finset.card_insert_of_notMem (by simp [hne₁₂, hne₁₃]), Finset.card_pair hne₂₃]

/-- `PaperLib.Rosenberger.r2Graph` is connected: every vertex in `r2Solutions` is reachable from
`(1, 1, 1)` by height descent along Vieta moves. -/
theorem r2Graph_connected : r2Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(1, 1, 1), one_mem_r2Solutions⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  induction hn : (r2Height x).toNat using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h1 : x = (1, 1, 1)
    · subst h1
      rfl
    · have hpos := r2Height_pos_of_mem hx
      rcases exists_r2Height_r2Phi_lt_of_ne_one hx h1 with hlt | hlt | hlt
      · have hx' := r2Phi₁_mem_r2Solutions_iff.mpr hx
        have hpos' := r2Height_pos_of_mem hx'
        have hn' : (r2Height (r2Phi₁ x)).toNat < n := by omega
        have hadj : r2Graph.Adj ⟨(r2Phi₁ x), hx'⟩ ⟨x, hx⟩ :=
          r2Graph_adj.mpr ⟨fun h ↦ hlt.ne (congrArg (fun p : r2Solutions ↦ r2Height p.val) h),
            Or.inl (r2Phi₁_r2Phi₁ x)⟩
        exact (ih _ hn' _ hx' rfl).trans hadj.reachable
      · have hx' := r2Phi₂_mem_r2Solutions_iff.mpr hx
        have hpos' := r2Height_pos_of_mem hx'
        have hn' : (r2Height (r2Phi₂ x)).toNat < n := by omega
        have hadj : r2Graph.Adj ⟨(r2Phi₂ x), hx'⟩ ⟨x, hx⟩ :=
          r2Graph_adj.mpr ⟨fun h ↦ hlt.ne (congrArg (fun p : r2Solutions ↦ r2Height p.val) h),
            Or.inr (Or.inl (r2Phi₂_r2Phi₂ x))⟩
        exact (ih _ hn' _ hx' rfl).trans hadj.reachable
      · have hx' := r2Phi₃_mem_r2Solutions_iff.mpr hx
        have hpos' := r2Height_pos_of_mem hx'
        have hn' : (r2Height (r2Phi₃ x)).toNat < n := by omega
        have hadj : r2Graph.Adj ⟨(r2Phi₃ x), hx'⟩ ⟨x, hx⟩ :=
          r2Graph_adj.mpr ⟨fun h ↦ hlt.ne (congrArg (fun p : r2Solutions ↦ r2Height p.val) h),
            Or.inr (Or.inr (r2Phi₃_r2Phi₃ x))⟩
        exact (ih _ hn' _ hx' rfl).trans hadj.reachable

/-- Adjacent vertices in `PaperLib.Rosenberger.r2Graph` have distinct heights. -/
private lemma r2Height_ne_of_adj {x y : r2Solutions} (h : r2Graph.Adj x y) :
    r2Height y.val ≠ r2Height x.val := by
  obtain ⟨hxy, h1 | h2 | h3⟩ := r2Graph_adj.mp h
  · intro heq
    have h1' : y.val = r2Phi₁ x.val := h1.symm
    rw [h1', r2Height_def, r2Height_def, r2Phi₁_fst, r2Phi₁_snd_fst, r2Phi₁_snd_snd] at heq
    have hy1 : y.val.1 = x.val.1 := by
      have h1_fst : y.val.1 = 6 * x.val.2.1 * x.val.2.2 - x.val.1 := by rw [h1', r2Phi₁_fst]
      linarith
    exact hxy (Subtype.ext (Prod.ext hy1.symm (Prod.ext (by rw [h1', r2Phi₁_snd_fst])
      (by rw [h1', r2Phi₁_snd_snd]))))
  · intro heq
    have h2' : y.val = r2Phi₂ x.val := h2.symm
    rw [h2', r2Height_def, r2Height_def, r2Phi₂_fst, r2Phi₂_snd_fst, r2Phi₂_snd_snd] at heq
    have hy2 : y.val.2.1 = x.val.2.1 := by
      have h2_snd : y.val.2.1 = 2 * x.val.1 * x.val.2.2 - x.val.2.1 := by rw [h2', r2Phi₂_snd_fst]
      linarith
    exact hxy (Subtype.ext (Prod.ext (by rw [h2', r2Phi₂_fst])
      (Prod.ext hy2.symm (by rw [h2', r2Phi₂_snd_snd]))))
  · intro heq
    have h3' : y.val = r2Phi₃ x.val := h3.symm
    rw [h3', r2Height_def, r2Height_def, r2Phi₃_fst, r2Phi₃_snd_fst, r2Phi₃_snd_snd] at heq
    have hy3 : y.val.2.2 = x.val.2.2 := by
      have h3_thd : y.val.2.2 = 3 * x.val.1 * x.val.2.1 - x.val.2.2 := by rw [h3', r2Phi₃_snd_snd]
      linarith
    exact hxy (Subtype.ext (Prod.ext (by rw [h3', r2Phi₃_fst])
      (Prod.ext (by rw [h3', r2Phi₃_snd_fst]) hy3.symm)))

/-- Every vertex `v : r2Solutions` has at most one neighbor `u` with `r2Height u.1 ≤ r2Height v.1`.
-/
private lemma r2Graph_adj_height_le_unique {v u w : r2Solutions}
    (hvu : r2Graph.Adj v u) (hvw : r2Graph.Adj v w)
    (hule : r2Height u.val ≤ r2Height v.val) (hwle : r2Height w.val ≤ r2Height v.val) :
    u = w := by
  have hu_lt : r2Height u.val < r2Height v.val := hule.lt_of_ne (r2Height_ne_of_adj hvu)
  have hw_lt : r2Height w.val < r2Height v.val := hwle.lt_of_ne (r2Height_ne_of_adj hvw)
  obtain ⟨-, hu1 | hu2 | hu3⟩ := r2Graph_adj.mp hvu
  · have hdrop_u : 3 * v.val.2.1 ^ 2 + 2 * v.val.2.2 ^ 2 < v.val.1 ^ 2 :=
      (r2Height_r2Phi₁_lt_iff v.property).mp (hu1 ▸ hu_lt)
    obtain ⟨-, hw1 | hw2 | hw3⟩ := r2Graph_adj.mp hvw
    · exact Subtype.ext (hu1.symm.trans hw1)
    · exact absurd ⟨hdrop_u, (r2Height_r2Phi₂_lt_iff v.property).mp (hw2 ▸ hw_lt)⟩
        (not_both_r2Height_lt₁₂ v.val)
    · exact absurd ⟨hdrop_u, (r2Height_r2Phi₃_lt_iff v.property).mp (hw3 ▸ hw_lt)⟩
        (not_both_r2Height_lt₁₃ v.val)
  · have hdrop_u : v.val.1 ^ 2 + 2 * v.val.2.2 ^ 2 < 3 * v.val.2.1 ^ 2 :=
      (r2Height_r2Phi₂_lt_iff v.property).mp (hu2 ▸ hu_lt)
    obtain ⟨-, hw1 | hw2 | hw3⟩ := r2Graph_adj.mp hvw
    · exact absurd ⟨(r2Height_r2Phi₁_lt_iff v.property).mp (hw1 ▸ hw_lt), hdrop_u⟩
        (not_both_r2Height_lt₁₂ v.val)
    · exact Subtype.ext (hu2.symm.trans hw2)
    · exact absurd ⟨hdrop_u, (r2Height_r2Phi₃_lt_iff v.property).mp (hw3 ▸ hw_lt)⟩
        (not_both_r2Height_lt₂₃ v.val)
  · have hdrop_u : v.val.1 ^ 2 + 3 * v.val.2.1 ^ 2 < 2 * v.val.2.2 ^ 2 :=
      (r2Height_r2Phi₃_lt_iff v.property).mp (hu3 ▸ hu_lt)
    obtain ⟨-, hw1 | hw2 | hw3⟩ := r2Graph_adj.mp hvw
    · exact absurd ⟨(r2Height_r2Phi₁_lt_iff v.property).mp (hw1 ▸ hw_lt), hdrop_u⟩
        (not_both_r2Height_lt₁₃ v.val)
    · exact absurd ⟨(r2Height_r2Phi₂_lt_iff v.property).mp (hw2 ▸ hw_lt), hdrop_u⟩
        (not_both_r2Height_lt₂₃ v.val)
    · exact Subtype.ext (hu3.symm.trans hw3)

/-- Every vertex `x : r2Solutions` distinct from `(1, 1, 1)` has a unique neighbor `y` in
`PaperLib.Rosenberger.r2Graph` with strictly smaller height `r2Height y.1 < r2Height x.1`. -/
theorem existsUnique_r2Height_lt_adj_of_ne_one {x : r2Solutions} (hx : x.val ≠ (1, 1, 1)) :
    ∃! y : r2Solutions, r2Graph.Adj x y ∧ r2Height y.val < r2Height x.val := by
  rcases exists_r2Height_r2Phi_lt_of_ne_one x.property hx with hlt | hlt | hlt
  · have hadj : r2Graph.Adj x ⟨r2Phi₁ x.val, r2Phi₁_mem_r2Solutions_iff.mpr x.property⟩ :=
      r2Graph_adj.mpr ⟨fun h ↦ hlt.ne (congrArg (fun p : r2Solutions ↦ r2Height p.val) h).symm,
        Or.inl rfl⟩
    exact ⟨_, ⟨hadj, hlt⟩, fun y ⟨hy_adj, hy_lt⟩ ↦
      r2Graph_adj_height_le_unique hy_adj hadj hy_lt.le hlt.le⟩
  · have hadj : r2Graph.Adj x ⟨r2Phi₂ x.val, r2Phi₂_mem_r2Solutions_iff.mpr x.property⟩ :=
      r2Graph_adj.mpr ⟨fun h ↦ hlt.ne (congrArg (fun p : r2Solutions ↦ r2Height p.val) h).symm,
        Or.inr (Or.inl rfl)⟩
    exact ⟨_, ⟨hadj, hlt⟩, fun y ⟨hy_adj, hy_lt⟩ ↦
      r2Graph_adj_height_le_unique hy_adj hadj hy_lt.le hlt.le⟩
  · have hadj : r2Graph.Adj x ⟨r2Phi₃ x.val, r2Phi₃_mem_r2Solutions_iff.mpr x.property⟩ :=
      r2Graph_adj.mpr ⟨fun h ↦ hlt.ne (congrArg (fun p : r2Solutions ↦ r2Height p.val) h).symm,
        Or.inr (Or.inr rfl)⟩
    exact ⟨_, ⟨hadj, hlt⟩, fun y ⟨hy_adj, hy_lt⟩ ↦
      r2Graph_adj_height_le_unique hy_adj hadj hy_lt.le hlt.le⟩

/-- `PaperLib.Rosenberger.r2Graph` is acyclic: by the height criterion
`SimpleGraph.isAcyclic_of_forall_adj_le_eq`, every vertex has at most one neighbor of smaller
height. -/
theorem r2Graph_isAcyclic : r2Graph.IsAcyclic :=
  SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : r2Solutions ↦ r2Height x.val)
    fun _ _ _ hvu hvw hule hwle ↦ r2Graph_adj_height_le_unique hvu hvw hule hwle

/-- **The $R_2$ graph is a tree.** Its vertices are the positive coprime solutions `(s, t, u)` to
`s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 = 6 * s * t * u`, with root `(1, 1, 1)` of degree `2` and all
other vertices of degree `3`. -/
theorem r2Graph_isTree : r2Graph.IsTree :=
  ⟨r2Graph_connected, r2Graph_isAcyclic⟩

end PaperLib.Rosenberger
