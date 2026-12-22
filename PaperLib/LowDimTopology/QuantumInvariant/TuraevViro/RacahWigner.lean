/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Tactic
import TauCeti.QuantumGroups.QuantumInteger.Real

/-!
# Racah–Wigner Quantum 6j-Symbols and Admissible Tetrahedra

This module develops combinatorial admissibility of triples and tetrahedra, unit-circle and
root-of-unity quantum-integer properties, canonical real-to-complex square roots, Turaev–Viro
colour weights, and factorwise-root algebraic as well as single-radical complex Racah–Wigner
quantum `6j`-symbols for Turaev–Viro state-sum invariants of `3`-manifolds.

## Main declarations

* `PaperLib.TuraevViro.IsAdmissibleTriple`, `PaperLib.TuraevViro.IsAdmissibleTetrahedron`:
  level-`r` admissible face triples and tetrahedra, with computable `Decidable` instances,
  symmetric and Coxeter invariances, parity laws, denominator index bounds, and exact `ℚ`-cast
  half-spin bridges.
* `PaperLib.TuraevViro.racahAlpha`, `PaperLib.TuraevViro.racahBeta`: tetrahedral lower and upper
  summation bounds for the Racah–Wigner sum, satisfying `racahAlpha ≤ racahBeta` on admissible
  tetrahedra.
* `PaperLib.TuraevViro.turaevViroRoot`, `PaperLib.TuraevViro.realComplexSqrt`: the canonical
  `2r`-th root of unity `exp(π i / r)` and canonical complex square root of real numbers, together
  with reality and positivity of unit-circle quantum integers and quantum factorials.
* `PaperLib.TuraevViro.turaevViroWeight`, `PaperLib.TuraevViro.quantumFactorialSqrt`,
  `PaperLib.TuraevViro.racahDeltaAlg`, `PaperLib.TuraevViro.racahSumTerm`,
  `PaperLib.TuraevViro.racahSixJAlg`, `PaperLib.TuraevViro.evenRacahSixJAlg`: factorwise-root
  algebraic Racah–Wigner quantum `6j`-symbols over any field `K` and their `iUnit`-free even-colour
  specialization.
* `PaperLib.TuraevViro.racahDelta`, `PaperLib.TuraevViro.racahSixJ`,
  `PaperLib.TuraevViro.racahSixJ_eq_racahSixJAlg_of_pos`,
  `PaperLib.TuraevViro.racahSixJ_turaevViroRoot_eq_racahSixJAlg`: complex single-radical
  Racah–Wigner quantum `6j`-symbols and their exact agreement with `racahSixJAlg` on
  positive-chamber roots of unity.

## References

* V. G. Turaev and O. Ya. Viro, *State sum invariants of $3$-manifolds and quantum $6j$-symbols*,
  Topology **31** (1992), no. 4, 865–902, DOI:10.1016/0040-9383(92)90015-A.
* S. V. Matveev, *Algorithmic Topology and Classification of $3$-Manifolds*, Springer, 2003,
  DOI:10.1007/978-3-662-05102-3.
* V. G. Turaev, *Quantum Invariants of Knots and $3$-Manifolds*, 2nd rev. ed., De Gruyter, 2010,
  DOI:10.1515/9783110221848.
* Philipp Korablev, *Homologically trivial part of the Turaev-Viro invariant order 7*,
  arXiv:2310.05802 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.TuraevViro

open TauCeti

/-! ### 1. Admissible Triples, Admissible Tetrahedra, and Summation Bounds -/

section Admissibility

/-- A triple `(x, y, z)` of natural numbers is `r`-admissible if it satisfies the triangle
inequalities, has even perimeter `x + y + z`, and obeys `x + y + z + 4 ≤ 2 * r`. -/
def IsAdmissibleTriple (r x y z : ℕ) : Prop :=
  z ≤ x + y ∧ x ≤ y + z ∧ y ≤ z + x ∧ Even (x + y + z) ∧ x + y + z + 4 ≤ 2 * r

theorem isAdmissibleTriple_def (r x y z : ℕ) :
    IsAdmissibleTriple r x y z ↔
      z ≤ x + y ∧ x ≤ y + z ∧ y ≤ z + x ∧ Even (x + y + z) ∧ x + y + z + 4 ≤ 2 * r := by rfl

/-- Computable decidability of `IsAdmissibleTriple`. -/
instance instDecidableIsAdmissibleTriple (r x y z : ℕ) : Decidable (IsAdmissibleTriple r x y z) :=
  decidable_of_iff _ (isAdmissibleTriple_def r x y z).symm

variable {r x y z : ℕ}

/-- Alternative characterization of `IsAdmissibleTriple` when `2 ≤ r`. -/
@[grind =] theorem isAdmissibleTriple_iff_of_two_le (hr : 2 ≤ r) :
    IsAdmissibleTriple r x y z ↔
      z ≤ x + y ∧ x ≤ y + z ∧ y ≤ z + x ∧ Even (x + y + z) ∧ x + y + z ≤ 2 * r - 4 := by
  rw [isAdmissibleTriple_def, show (x + y + z + 4 ≤ 2 * r) ↔ (x + y + z ≤ 2 * r - 4) by omega]

/-- Swapping the first two entries preserves `IsAdmissibleTriple`. -/
theorem IsAdmissibleTriple.swap12 (h : IsAdmissibleTriple r x y z) : IsAdmissibleTriple r y x z :=
  by simp only [isAdmissibleTriple_def, Nat.even_iff] at h ⊢; omega

/-- Swapping the last two entries preserves `IsAdmissibleTriple`. -/
theorem IsAdmissibleTriple.swap23 (h : IsAdmissibleTriple r x y z) : IsAdmissibleTriple r x z y :=
  by simp only [isAdmissibleTriple_def, Nat.even_iff] at h ⊢; omega

/-- Swapping the first and third entries preserves `IsAdmissibleTriple`. -/
theorem IsAdmissibleTriple.swap13 (h : IsAdmissibleTriple r x y z) : IsAdmissibleTriple r z y x :=
  by simp only [isAdmissibleTriple_def, Nat.even_iff] at h ⊢; omega

/-- Cyclic rotation `(x, y, z) ↦ (y, z, x)` preserves `IsAdmissibleTriple`. -/
theorem IsAdmissibleTriple.rot (h : IsAdmissibleTriple r x y z) : IsAdmissibleTriple r y z x :=
  by simp only [isAdmissibleTriple_def, Nat.even_iff] at h ⊢; omega

/-- Equivalence expressing invariance of `IsAdmissibleTriple` under swapping the first two
entries. -/
theorem isAdmissibleTriple_swap12_iff : IsAdmissibleTriple r y x z ↔ IsAdmissibleTriple r x y z :=
  ⟨IsAdmissibleTriple.swap12, IsAdmissibleTriple.swap12⟩

/-- Equivalence expressing invariance of `IsAdmissibleTriple` under swapping the last two
entries. -/
theorem isAdmissibleTriple_swap23_iff : IsAdmissibleTriple r x z y ↔ IsAdmissibleTriple r x y z :=
  ⟨IsAdmissibleTriple.swap23, IsAdmissibleTriple.swap23⟩

/-- Equivalence expressing invariance of `IsAdmissibleTriple` under swapping the first and third
entries. -/
theorem isAdmissibleTriple_swap13_iff : IsAdmissibleTriple r z y x ↔ IsAdmissibleTriple r x y z :=
  ⟨IsAdmissibleTriple.swap13, IsAdmissibleTriple.swap13⟩

/-- Equivalence expressing cyclic rotation invariance of `IsAdmissibleTriple`. -/
theorem isAdmissibleTriple_rot_iff : IsAdmissibleTriple r y z x ↔ IsAdmissibleTriple r x y z :=
  ⟨fun h ↦ h.rot.rot, IsAdmissibleTriple.rot⟩

/-- Characterization of an `r`-admissible triple with first entry `0`. -/
@[grind =] theorem isAdmissibleTriple_zero_left_iff :
    IsAdmissibleTriple r 0 y z ↔ y = z ∧ y + 2 ≤ r := by
  simp only [isAdmissibleTriple_def, Nat.even_iff]; omega

/-- Characterization of an `r`-admissible triple with middle entry `0`. -/
@[grind =] theorem isAdmissibleTriple_zero_mid_iff :
    IsAdmissibleTriple r x 0 z ↔ x = z ∧ x + 2 ≤ r := by
  rw [isAdmissibleTriple_swap12_iff, isAdmissibleTriple_zero_left_iff]

/-- Characterization of an `r`-admissible triple with third entry `0`. -/
@[grind =] theorem isAdmissibleTriple_zero_right_iff :
    IsAdmissibleTriple r x y 0 ↔ x = y ∧ x + 2 ≤ r := by
  rw [isAdmissibleTriple_swap13_iff, isAdmissibleTriple_zero_left_iff]; omega

/-- Characterization of an `r`-admissible triple of even colours `(2a, 2b, 2c)`. -/
@[grind =] theorem isAdmissibleTriple_two_mul_iff {a b c : ℕ} :
    IsAdmissibleTriple r (2 * a) (2 * b) (2 * c) ↔
      c ≤ a + b ∧ a ≤ b + c ∧ b ≤ c + a ∧ a + b + c + 2 ≤ r := by
  simp only [isAdmissibleTriple_def, Nat.even_iff]; omega

namespace IsAdmissibleTriple

/-- Existence of any `r`-admissible triple forces `2 ≤ r`. -/
theorem two_le (h : IsAdmissibleTriple r x y z) : 2 ≤ r := by
  rw [isAdmissibleTriple_def] at h; omega

/-- First colour bound `x + 2 ≤ r` for an `r`-admissible triple. -/
theorem left_add_two_le (h : IsAdmissibleTriple r x y z) : x + 2 ≤ r := by
  rw [isAdmissibleTriple_def] at h; omega

/-- Second colour bound `y + 2 ≤ r` for an `r`-admissible triple. -/
theorem mid_add_two_le (h : IsAdmissibleTriple r x y z) : y + 2 ≤ r := h.swap12.left_add_two_le

/-- Third colour bound `z + 2 ≤ r` for an `r`-admissible triple. -/
theorem right_add_two_le (h : IsAdmissibleTriple r x y z) : z + 2 ≤ r := h.swap13.left_add_two_le

/-- Evenness of `x + y - z` for an `r`-admissible triple. -/
theorem even_add_sub_right (h : IsAdmissibleTriple r x y z) : Even (x + y - z) := by
  simp only [isAdmissibleTriple_def, Nat.even_iff] at h ⊢; omega

/-- Evenness of `y + z - x` for an `r`-admissible triple. -/
theorem even_add_sub_left (h : IsAdmissibleTriple r x y z) : Even (y + z - x) :=
  h.rot.even_add_sub_right

/-- Evenness of `z + x - y` for an `r`-admissible triple. -/
theorem even_add_sub_mid (h : IsAdmissibleTriple r x y z) : Even (z + x - y) :=
  h.rot.rot.even_add_sub_right

/-- Exact division identity `2 * ((x + y - z) / 2) = x + y - z` for an `r`-admissible triple. -/
theorem two_mul_add_sub_div_two (h : IsAdmissibleTriple r x y z) :
    2 * ((x + y - z) / 2) = x + y - z := by
  simp only [isAdmissibleTriple_def, Nat.even_iff] at h; omega

/-- Exact division identity `2 * ((x + y + z) / 2) = x + y + z` for an `r`-admissible triple. -/
theorem two_mul_sum_div_two (h : IsAdmissibleTriple r x y z) : 2 * ((x + y + z) / 2) = x + y + z :=
  by simp only [isAdmissibleTriple_def, Nat.even_iff] at h; omega

/-- Denominator index bound `(x + y + z) / 2 + 1 < r` for an `r`-admissible triple. -/
theorem sum_div_two_add_one_lt (h : IsAdmissibleTriple r x y z) : (x + y + z) / 2 + 1 < r := by
  simp only [isAdmissibleTriple_def, Nat.even_iff] at h; omega

/-- Numerator index bound `(x + y - z) / 2 < r` for an `r`-admissible triple. -/
theorem add_sub_div_two_lt (h : IsAdmissibleTriple r x y z) : (x + y - z) / 2 < r := by
  simp only [isAdmissibleTriple_def, Nat.even_iff] at h; omega

/-- If two entries of an `r`-admissible triple are even, then so is the third. -/
theorem even_right_of_even_left_of_even_mid (h : IsAdmissibleTriple r x y z) (hx : Even x)
    (hy : Even y) : Even z := by
  simp only [isAdmissibleTriple_def, Nat.even_iff] at h hx hy ⊢; omega

/-- Exact `ℚ`-cast half-spin bridge `(x/2 + y/2 - z/2 : ℚ) = ((x + y - z) / 2 : ℕ)`. -/
theorem half_add_half_sub_half (h : IsAdmissibleTriple r x y z) :
    (x : ℚ) / 2 + (y : ℚ) / 2 - (z : ℚ) / 2 = (((x + y - z) / 2 : ℕ) : ℚ) := by
  have hle : z ≤ x + y := ((isAdmissibleTriple_def r x y z).mp h).1
  have hcast : ((2 * ((x + y - z) / 2) : ℕ) : ℚ) = ((x + y - z : ℕ) : ℚ) :=
    congrArg Nat.cast h.two_mul_add_sub_div_two
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_add] at hcast; linarith

/-- Exact `ℚ`-cast half-spin bridge `(x/2 + y/2 + z/2 : ℚ) = ((x + y + z) / 2 : ℕ)`. -/
theorem half_add_half_add_half (h : IsAdmissibleTriple r x y z) :
    (x : ℚ) / 2 + (y : ℚ) / 2 + (z : ℚ) / 2 = (((x + y + z) / 2 : ℕ) : ℚ) := by
  have hcast : ((2 * ((x + y + z) / 2) : ℕ) : ℚ) = ((x + y + z : ℕ) : ℚ) :=
    congrArg Nat.cast h.two_mul_sum_div_two
  push_cast at hcast; linarith

end IsAdmissibleTriple

/-- Six natural numbers `(i, j, k, l, m, n)` form an `r`-admissible tetrahedron if all four face
triples `(i, j, k)`, `(k, l, m)`, `(m, n, i)`, and `(j, l, n)` are `r`-admissible. -/
def IsAdmissibleTetrahedron (r i j k l m n : ℕ) : Prop :=
  IsAdmissibleTriple r i j k ∧ IsAdmissibleTriple r k l m ∧
    IsAdmissibleTriple r m n i ∧ IsAdmissibleTriple r j l n

theorem isAdmissibleTetrahedron_def (r i j k l m n : ℕ) :
    IsAdmissibleTetrahedron r i j k l m n ↔ IsAdmissibleTriple r i j k ∧
      IsAdmissibleTriple r k l m ∧ IsAdmissibleTriple r m n i ∧ IsAdmissibleTriple r j l n := by rfl

/-- Computable decidability of `IsAdmissibleTetrahedron`. -/
instance instDecidableIsAdmissibleTetrahedron (r i j k l m n : ℕ) :
    Decidable (IsAdmissibleTetrahedron r i j k l m n) :=
  decidable_of_iff _ (isAdmissibleTetrahedron_def r i j k l m n).symm

@[simp, grind =] theorem isAdmissibleTetrahedron_zeros_iff :
    IsAdmissibleTetrahedron r 0 0 0 0 0 0 ↔ 2 ≤ r := by
  simp [isAdmissibleTetrahedron_def, isAdmissibleTriple_zero_left_iff]

variable {i j k l m n : ℕ}

/-- Column-`(2, 3)` invariance of `IsAdmissibleTetrahedron`. -/
theorem isAdmissibleTetrahedron_swap23_iff :
    IsAdmissibleTetrahedron r i k j l n m ↔ IsAdmissibleTetrahedron r i j k l m n := by
  simp only [isAdmissibleTetrahedron_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.swap23, h4, h3.swap12, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.swap23, h4, h3.swap12, h2⟩⟩

/-- Column-`(1, 3)` invariance of `IsAdmissibleTetrahedron`. -/
theorem isAdmissibleTetrahedron_swap13_iff :
    IsAdmissibleTetrahedron r k j i n m l ↔ IsAdmissibleTetrahedron r i j k l m n := by
  simp only [isAdmissibleTetrahedron_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.swap13, h3.swap13, h2.swap13, h4.swap23⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.swap13, h3.swap13, h2.swap13, h4.swap23⟩⟩

/-- Row-flip invariance of `IsAdmissibleTetrahedron` on columns `2` and `3`. -/
theorem isAdmissibleTetrahedron_flip23_iff :
    IsAdmissibleTetrahedron r i n m l k j ↔ IsAdmissibleTetrahedron r i j k l m n := by
  simp only [isAdmissibleTetrahedron_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3.swap13, h2.swap13, h1.swap13, h4.swap13⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3.swap13, h2.swap13, h1.swap13, h4.swap13⟩⟩

/-- Column-`(1, 2)` invariance of `IsAdmissibleTetrahedron`. -/
theorem isAdmissibleTetrahedron_swap12_iff :
    IsAdmissibleTetrahedron r j i k m l n ↔ IsAdmissibleTetrahedron r i j k l m n := by
  simp only [isAdmissibleTetrahedron_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.swap12, h2.swap23, h4.rot, h3.rot.rot⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.swap12, h2.swap23, h4.rot, h3.rot.rot⟩⟩

/-- Lower summation bound `α` for the Racah–Wigner quantum `6j`-symbol. -/
def racahAlpha (i j k l m n : ℕ) : ℕ :=
  max (max ((i + j + k) / 2) ((i + m + n) / 2)) (max ((j + l + n) / 2) ((k + l + m) / 2))

/-- Upper summation bound `β` for the Racah–Wigner quantum `6j`-symbol. -/
def racahBeta (i j k l m n : ℕ) : ℕ :=
  min (min ((i + j + l + m) / 2) ((i + k + l + n) / 2)) ((j + k + m + n) / 2)

theorem racahAlpha_def (i j k l m n : ℕ) : racahAlpha i j k l m n =
    max (max ((i + j + k) / 2) ((i + m + n) / 2)) (max ((j + l + n) / 2) ((k + l + m) / 2)) := by
  rfl

theorem racahBeta_def (i j k l m n : ℕ) : racahBeta i j k l m n =
    min (min ((i + j + l + m) / 2) ((i + k + l + n) / 2)) ((j + k + m + n) / 2) := by rfl

@[simp, grind =] theorem racahAlpha_zeros : racahAlpha 0 0 0 0 0 0 = 0 := by rfl

@[simp, grind =] theorem racahBeta_zeros : racahBeta 0 0 0 0 0 0 = 0 := by rfl

/-- Column-`(2, 3)` invariance of `racahAlpha`. -/
theorem racahAlpha_swap23 (i j k l m n : ℕ) : racahAlpha i k j l n m = racahAlpha i j k l m n := by
  rw [racahAlpha_def, racahAlpha_def]; omega

/-- Column-`(1, 3)` invariance of `racahAlpha`. -/
theorem racahAlpha_swap13 (i j k l m n : ℕ) : racahAlpha k j i n m l = racahAlpha i j k l m n := by
  rw [racahAlpha_def, racahAlpha_def]; omega

/-- Row-flip invariance of `racahAlpha` on columns `2` and `3`. -/
theorem racahAlpha_flip23 (i j k l m n : ℕ) : racahAlpha i n m l k j = racahAlpha i j k l m n := by
  rw [racahAlpha_def, racahAlpha_def]; omega

/-- Column-`(1, 2)` invariance of `racahAlpha`. -/
theorem racahAlpha_swap12 (i j k l m n : ℕ) : racahAlpha j i k m l n = racahAlpha i j k l m n := by
  rw [racahAlpha_def, racahAlpha_def]; omega

/-- Column-`(2, 3)` invariance of `racahBeta`. -/
theorem racahBeta_swap23 (i j k l m n : ℕ) : racahBeta i k j l n m = racahBeta i j k l m n := by
  rw [racahBeta_def, racahBeta_def]; omega

/-- Column-`(1, 3)` invariance of `racahBeta`. -/
theorem racahBeta_swap13 (i j k l m n : ℕ) : racahBeta k j i n m l = racahBeta i j k l m n := by
  rw [racahBeta_def, racahBeta_def]; omega

/-- Row-flip invariance of `racahBeta` on columns `2` and `3`. -/
theorem racahBeta_flip23 (i j k l m n : ℕ) : racahBeta i n m l k j = racahBeta i j k l m n := by
  rw [racahBeta_def, racahBeta_def]; omega

/-- Column-`(1, 2)` invariance of `racahBeta`. -/
theorem racahBeta_swap12 (i j k l m n : ℕ) : racahBeta j i k m l n = racahBeta i j k l m n := by
  rw [racahBeta_def, racahBeta_def]; omega

private lemma mem_Icc_racah_bounds
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    (i + j + k) / 2 ≤ z ∧ (i + m + n) / 2 ≤ z ∧ (j + l + n) / 2 ≤ z ∧ (k + l + m) / 2 ≤ z ∧
      z ≤ (i + j + l + m) / 2 ∧ z ≤ (i + k + l + n) / 2 ∧ z ≤ (j + k + m + n) / 2 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hz
  simp only [racahAlpha_def, racahBeta_def, max_le_iff, le_min_iff] at h1 h2
  exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1.1, h2.1.2, h2.2⟩

/-- Lower face bound `(i + j + k) / 2 ≤ z` for `z ∈ [α, β]`. -/
theorem face_ijk_le_of_mem_Icc (hz : z ∈ Finset.Icc (racahAlpha i j k l m n)
    (racahBeta i j k l m n)) : (i + j + k) / 2 ≤ z := (mem_Icc_racah_bounds hz).1

/-- Lower face bound `(i + m + n) / 2 ≤ z` for `z ∈ [α, β]`. -/
theorem face_imn_le_of_mem_Icc (hz : z ∈ Finset.Icc (racahAlpha i j k l m n)
    (racahBeta i j k l m n)) : (i + m + n) / 2 ≤ z := (mem_Icc_racah_bounds hz).2.1

/-- Lower face bound `(j + l + n) / 2 ≤ z` for `z ∈ [α, β]`. -/
theorem face_jln_le_of_mem_Icc (hz : z ∈ Finset.Icc (racahAlpha i j k l m n)
    (racahBeta i j k l m n)) : (j + l + n) / 2 ≤ z := (mem_Icc_racah_bounds hz).2.2.1

/-- Lower face bound `(k + l + m) / 2 ≤ z` for `z ∈ [α, β]`. -/
theorem face_klm_le_of_mem_Icc (hz : z ∈ Finset.Icc (racahAlpha i j k l m n)
    (racahBeta i j k l m n)) : (k + l + m) / 2 ≤ z := (mem_Icc_racah_bounds hz).2.2.2.1

/-- Upper `4`-cycle bound `z ≤ (i + j + l + m) / 2` for `z ∈ [α, β]`. -/
theorem le_quad_ijlm_of_mem_Icc (hz : z ∈ Finset.Icc (racahAlpha i j k l m n)
    (racahBeta i j k l m n)) : z ≤ (i + j + l + m) / 2 := (mem_Icc_racah_bounds hz).2.2.2.2.1

/-- Upper `4`-cycle bound `z ≤ (i + k + l + n) / 2` for `z ∈ [α, β]`. -/
theorem le_quad_ikln_of_mem_Icc (hz : z ∈ Finset.Icc (racahAlpha i j k l m n)
    (racahBeta i j k l m n)) : z ≤ (i + k + l + n) / 2 := (mem_Icc_racah_bounds hz).2.2.2.2.2.1

/-- Upper `4`-cycle bound `z ≤ (j + k + m + n) / 2` for `z ∈ [α, β]`. -/
theorem le_quad_jkmn_of_mem_Icc (hz : z ∈ Finset.Icc (racahAlpha i j k l m n)
    (racahBeta i j k l m n)) : z ≤ (j + k + m + n) / 2 := (mem_Icc_racah_bounds hz).2.2.2.2.2.2

namespace IsAdmissibleTetrahedron

/-- Evenness of the opposite `4`-cycle sum `i + j + l + m` on an admissible tetrahedron. -/
theorem even_quad_ijlm (h : IsAdmissibleTetrahedron r i j k l m n) : Even (i + j + l + m) := by
  simp only [isAdmissibleTetrahedron_def, isAdmissibleTriple_def, Nat.even_iff] at h ⊢; omega

/-- Evenness of the opposite `4`-cycle sum `i + k + l + n` on an admissible tetrahedron. -/
theorem even_quad_ikln (h : IsAdmissibleTetrahedron r i j k l m n) : Even (i + k + l + n) :=
  (isAdmissibleTetrahedron_swap23_iff.mpr h).even_quad_ijlm

/-- Evenness of the opposite `4`-cycle sum `j + k + m + n` on an admissible tetrahedron. -/
theorem even_quad_jkmn (h : IsAdmissibleTetrahedron r i j k l m n) : Even (j + k + m + n) := by
  have h' := (isAdmissibleTetrahedron_swap13_iff.mpr h).even_quad_ijlm
  simpa only [Nat.even_iff] using (by rw [Nat.even_iff] at h'; omega : (j + k + m + n) % 2 = 0)

/-- On an admissible tetrahedron, the summation interval `[α, β]` is nonempty (`α ≤ β`). -/
theorem racahAlpha_le_racahBeta (h : IsAdmissibleTetrahedron r i j k l m n) :
    racahAlpha i j k l m n ≤ racahBeta i j k l m n := by
  simp only [isAdmissibleTetrahedron_def, isAdmissibleTriple_def] at h
  rw [racahAlpha_def, racahBeta_def]; simp only [le_min_iff, max_le_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    exact Nat.div_le_div_right (by omega)

private lemma mem_Icc_denom_bounds (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    (z - (i + j + k) / 2 + 2 ≤ r ∧ z - (i + m + n) / 2 + 2 ≤ r ∧
      z - (j + l + n) / 2 + 2 ≤ r ∧ z - (k + l + m) / 2 + 2 ≤ r) ∧
      (i + j + l + m) / 2 - z + 2 ≤ r ∧ (i + k + l + n) / 2 - z + 2 ≤ r ∧
        (j + k + m + n) / 2 - z + 2 ≤ r := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := mem_Icc_racah_bounds hz
  obtain ⟨f1, f2, f3, f4⟩ := (isAdmissibleTetrahedron_def r i j k l m n).mp h
  simp only [isAdmissibleTriple_def, Nat.even_iff] at f1 f2 f3 f4
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

/-- Denominator index bound `(z - (i + j + k) / 2) + 2 ≤ r` on an admissible tetrahedron. -/
theorem sub_face_ijk_add_two_le (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    z - (i + j + k) / 2 + 2 ≤ r := (h.mem_Icc_denom_bounds hz).1.1

/-- Denominator index bound `(z - (i + m + n) / 2) + 2 ≤ r` on an admissible tetrahedron. -/
theorem sub_face_imn_add_two_le (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    z - (i + m + n) / 2 + 2 ≤ r := (h.mem_Icc_denom_bounds hz).1.2.1

/-- Denominator index bound `(z - (j + l + n) / 2) + 2 ≤ r` on an admissible tetrahedron. -/
theorem sub_face_jln_add_two_le (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    z - (j + l + n) / 2 + 2 ≤ r := (h.mem_Icc_denom_bounds hz).1.2.2.1

/-- Denominator index bound `(z - (k + l + m) / 2) + 2 ≤ r` on an admissible tetrahedron. -/
theorem sub_face_klm_add_two_le (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    z - (k + l + m) / 2 + 2 ≤ r := (h.mem_Icc_denom_bounds hz).1.2.2.2

/-- Denominator index bound `((i + j + l + m) / 2 - z) + 2 ≤ r` on an admissible tetrahedron. -/
theorem quad_ijlm_sub_add_two_le (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    (i + j + l + m) / 2 - z + 2 ≤ r := (h.mem_Icc_denom_bounds hz).2.1

/-- Denominator index bound `((i + k + l + n) / 2 - z) + 2 ≤ r` on an admissible tetrahedron. -/
theorem quad_ikln_sub_add_two_le (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    (i + k + l + n) / 2 - z + 2 ≤ r := (h.mem_Icc_denom_bounds hz).2.2.1

/-- Denominator index bound `((j + k + m + n) / 2 - z) + 2 ≤ r` on an admissible tetrahedron. -/
theorem quad_jkmn_sub_add_two_le (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    (j + k + m + n) / 2 - z + 2 ≤ r := (h.mem_Icc_denom_bounds hz).2.2.2

end IsAdmissibleTetrahedron

end Admissibility

/-! ### 2. Unit-Circle and Root-of-Unity Quantum Integers -/

section RootOfUnityField

variable {K : Type*} [Field K] {q : K} {r m : ℕ}

/-- If `q ^ 2` is a primitive `r`-th root of unity with `2 ≤ r`, then `q ≠ 0`. -/
theorem ne_zero_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) r) (hr : 2 ≤ r) : q ≠ 0 :=
  pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (hq.ne_zero (by omega))

/-- If `q ^ 2` is a primitive `r`-th root of unity with `2 ≤ r`, then `q - q⁻¹ ≠ 0`. -/
theorem sub_inv_ne_zero_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) r) (hr : 2 ≤ r) :
    q - q⁻¹ ≠ 0 := by
  have hq0 := ne_zero_of_isPrimitiveRoot_sq hq hr
  intro hsub; refine hq.ne_one (by omega) ?_
  calc q ^ 2 = q * q := sq q
    _ = q⁻¹ * q := congrArg (· * q) (sub_eq_zero.mp hsub)
    _ = 1 := inv_mul_cancel₀ hq0

/-- If `q ^ 2` is a primitive `r`-th root of unity, then `q ^ (2 * r) = 1`. -/
theorem pow_two_mul_eq_one_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) r) :
    q ^ (2 * r) = 1 := by rw [pow_mul]; exact hq.pow_eq_one

/-- If `q ^ 2` is a primitive `r`-th root of unity, then `q ^ r = 1` or `q ^ r = -1`. -/
theorem pow_eq_one_or_neg_one_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) r) :
    q ^ r = 1 ∨ q ^ r = -1 := by
  refine sq_eq_one_iff.mp ?_; rw [← pow_mul, mul_comm]
  exact pow_two_mul_eq_one_of_isPrimitiveRoot_sq hq

/-- If `q ^ 2` is a primitive `r`-th root of unity with `2 ≤ r`, then `[1]_q = 1`. -/
theorem quantumInteger_one_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) r) (hr : 2 ≤ r) :
    quantumInteger q 1 = 1 := quantumInteger_one (sub_inv_ne_zero_of_isPrimitiveRoot_sq hq hr)

/-- If `q ^ 2` is a primitive `r`-th root of unity, then `[r]_q = 0`. -/
theorem quantumInteger_self_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) r) :
    quantumInteger q r = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hq0 : q ≠ 0 := pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (hq.ne_zero hr0)
    rw [quantumInteger_eq_zero_iff hq0]; exact_mod_cast pow_two_mul_eq_one_of_isPrimitiveRoot_sq hq

/-- If `q ^ 2` is a primitive `r`-th root of unity and `m < r`, then `[m]_q! ≠ 0`. -/
theorem quantumFactorial_ne_zero_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) r)
    (hm : m < r) : quantumFactorial q m ≠ 0 :=
  (quantumFactorial_ne_zero_iff_lt hq (by omega)).mpr hm

/-- Reflection identity `[r - k]_q = [k]_q` when `q ≠ 0` and `q ^ r = -1`. -/
theorem quantumInteger_sub_of_pow_eq_neg_one (hq : q ≠ 0) (hr : q ^ r = -1) (k : ℤ) :
    quantumInteger q ((r : ℤ) - k) = quantumInteger q k := by
  have h1 : q ^ ((r : ℤ) - k) = -(q ^ (-k)) := by
    rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, hr, neg_one_mul]
  have h2 : q ^ (-((r : ℤ) - k)) = -(q ^ k) := by
    rw [neg_sub, sub_eq_add_neg, zpow_add₀ hq, zpow_neg, zpow_natCast, hr, inv_neg, inv_one,
      mul_neg, mul_one]
  rw [quantumInteger_def, quantumInteger_def, h1, h2, neg_sub_neg]

/-- Reflection identity `[r - k]_q = -[k]_q` when `q ≠ 0` and `q ^ r = 1`. -/
theorem quantumInteger_sub_of_pow_eq_one (hq : q ≠ 0) (hr : q ^ r = 1) (k : ℤ) :
    quantumInteger q ((r : ℤ) - k) = -quantumInteger q k := by
  have h1 : q ^ ((r : ℤ) - k) = q ^ (-k) := by
    rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, hr, one_mul]
  have h2 : q ^ (-((r : ℤ) - k)) = q ^ k := by
    rw [neg_sub, sub_eq_add_neg, zpow_add₀ hq, zpow_neg, zpow_natCast, hr, inv_one, mul_one]
  rw [quantumInteger_def, quantumInteger_def, h1, h2, ← neg_div, neg_sub]

end RootOfUnityField

section UnitCircleComplex

/-- On the unit circle `‖q‖ = 1` in `ℂ`, the multiplicative inverse equals the complex conjugate. -/
theorem inv_eq_conj_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) : q⁻¹ = starRingEnd ℂ q := by
  have hns : Complex.normSq q = 1 := by rw [Complex.normSq_eq_norm_sq, hq, one_pow]
  rw [Complex.inv_def, hns, inv_one, Complex.ofReal_one, mul_one]

/-- Every complex `m`-th root of unity (`0 < m`) has norm `1`. -/
theorem norm_eq_one_of_pow_eq_one {q : ℂ} {m : ℕ} (hq : q ^ m = 1) (hm : 0 < m) : ‖q‖ = 1 := by
  refine pow_eq_one_iff_of_nonneg (norm_nonneg q) hm.ne' |>.mp ?_; rw [← norm_pow, hq, norm_one]

/-- Quantum integers at `‖q‖ = 1` have vanishing imaginary part. -/
theorem quantumInteger_im_eq_zero_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) (n : ℤ) :
    (quantumInteger q n).im = 0 := by
  rw [← Complex.conj_eq_iff_im, map_quantumInteger, ← inv_eq_conj_of_norm_eq_one hq,
    quantumInteger_inv]

/-- Quantum integers at `‖q‖ = 1` equal the `ℂ`-cast of their real part. -/
theorem ofReal_re_quantumInteger_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) (n : ℤ) :
    ((quantumInteger q n).re : ℂ) = quantumInteger q n :=
  Complex.ext rfl (quantumInteger_im_eq_zero_of_norm_eq_one hq n).symm

/-- Quantum factorials at `‖q‖ = 1` have vanishing imaginary part. -/
theorem quantumFactorial_im_eq_zero_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) :
    (quantumFactorial q k).im = 0 := by
  rw [← Complex.conj_eq_iff_im, RingHom.map_quantumFactorial, ← inv_eq_conj_of_norm_eq_one hq,
    quantumFactorial_inv]

/-- Quantum factorials at `‖q‖ = 1` equal the `ℂ`-cast of their real part. -/
theorem ofReal_re_quantumFactorial_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) :
    ((quantumFactorial q k).re : ℂ) = quantumFactorial q k :=
  Complex.ext rfl (quantumFactorial_im_eq_zero_of_norm_eq_one hq k).symm

/-- Quantum integers at a complex root of unity (`q ^ m = 1`, `0 < m`) have zero imaginary part. -/
theorem quantumInteger_im_eq_zero_of_pow_eq_one {q : ℂ} {m : ℕ} (hq : q ^ m = 1) (hm : 0 < m)
    (n : ℤ) : (quantumInteger q n).im = 0 :=
  quantumInteger_im_eq_zero_of_norm_eq_one (norm_eq_one_of_pow_eq_one hq hm) n

/-- Quantum integers at a complex root of unity equal the `ℂ`-cast of their real part. -/
theorem ofReal_re_quantumInteger_of_pow_eq_one {q : ℂ} {m : ℕ} (hq : q ^ m = 1) (hm : 0 < m)
    (n : ℤ) : ((quantumInteger q n).re : ℂ) = quantumInteger q n :=
  ofReal_re_quantumInteger_of_norm_eq_one (norm_eq_one_of_pow_eq_one hq hm) n

/-- Quantum factorials at a complex root of unity have zero imaginary part. -/
theorem quantumFactorial_im_eq_zero_of_pow_eq_one {q : ℂ} {m : ℕ} (hq : q ^ m = 1) (hm : 0 < m)
    (k : ℕ) : (quantumFactorial q k).im = 0 :=
  quantumFactorial_im_eq_zero_of_norm_eq_one (norm_eq_one_of_pow_eq_one hq hm) k

/-- Quantum factorials at a complex root of unity equal the `ℂ`-cast of their real part. -/
theorem ofReal_re_quantumFactorial_of_pow_eq_one {q : ℂ} {m : ℕ} (hq : q ^ m = 1) (hm : 0 < m)
    (k : ℕ) : ((quantumFactorial q k).re : ℂ) = quantumFactorial q k :=
  ofReal_re_quantumFactorial_of_norm_eq_one (norm_eq_one_of_pow_eq_one hq hm) k

/-- The canonical Turaev–Viro `2r`-th root of unity `exp(π i / r)` in `ℂ`. -/
noncomputable def turaevViroRoot (r : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / r)

theorem turaevViroRoot_def (r : ℕ) : turaevViroRoot r = Complex.exp (Real.pi * Complex.I / r) := by
  rfl

@[simp, grind =] theorem norm_turaevViroRoot (r : ℕ) : ‖turaevViroRoot r‖ = 1 := by
  rw [turaevViroRoot_def, show (Real.pi : ℂ) * Complex.I / r = ((Real.pi / r : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / r)

/-- For `2 ≤ r`, `(turaevViroRoot r) ^ r = -1`. -/
theorem turaevViroRoot_pow_self {r : ℕ} (hr : 2 ≤ r) : turaevViroRoot r ^ r = -1 := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [turaevViroRoot_def, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hr0, Complex.exp_pi_mul_I]

/-- For `2 ≤ r`, `turaevViroRoot r` is a primitive `(2 * r)`-th root of unity. -/
theorem isPrimitiveRoot_turaevViroRoot {r : ℕ} (hr : 2 ≤ r) :
    IsPrimitiveRoot (turaevViroRoot r) (2 * r) := by
  have hprim := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
  rwa [show (2 : ℂ) * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ) = Real.pi * Complex.I / r by
    push_cast; field_simp, ← turaevViroRoot_def] at hprim

/-- For `2 ≤ r`, `(turaevViroRoot r) ^ (2 * r) = 1`. -/
theorem turaevViroRoot_pow_two_mul {r : ℕ} (hr : 2 ≤ r) : turaevViroRoot r ^ (2 * r) = 1 :=
  (isPrimitiveRoot_turaevViroRoot hr).pow_eq_one

/-- For `2 ≤ r`, `(turaevViroRoot r) ^ 2` is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_turaevViroRoot_sq {r : ℕ} (hr : 2 ≤ r) :
    IsPrimitiveRoot (turaevViroRoot r ^ 2) r := by
  have hprim := Complex.isPrimitiveRoot_exp r (by omega)
  have heq : turaevViroRoot r ^ 2 = Complex.exp (2 * Real.pi * Complex.I / r) := by
    rw [turaevViroRoot_def, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rwa [← heq] at hprim

/-- For `2 ≤ r`, `turaevViroRoot r - (turaevViroRoot r)⁻¹ ≠ 0`. -/
theorem sub_inv_ne_zero_turaevViroRoot {r : ℕ} (hr : 2 ≤ r) :
    turaevViroRoot r - (turaevViroRoot r)⁻¹ ≠ 0 :=
  sub_inv_ne_zero_of_isPrimitiveRoot_sq (isPrimitiveRoot_turaevViroRoot_sq hr) hr

/-- For `2 ≤ r`, `[n]_{exp(π i / r)}` equals the Chebyshev quantum integer at `2 cos(π / r)`. -/
theorem quantumInteger_turaevViroRoot_natCast {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    quantumInteger (turaevViroRoot r) n = (qInt ℝ (2 * Real.cos (Real.pi / r)) n : ℂ) := by
  rw [← qInt_add_inv_eq_quantumInteger (sub_inv_ne_zero_turaevViroRoot hr) n]
  have hloop : turaevViroRoot r + (turaevViroRoot r)⁻¹ =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
    rw [turaevViroRoot_def, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_cos, Complex.ofReal_div, Complex.ofReal_natCast, Complex.cos,
      show ((Real.pi : ℂ) / r) * Complex.I = Real.pi * Complex.I / r by ring,
      show -((Real.pi : ℂ) / r) * Complex.I = -(Real.pi * Complex.I / r) by ring]; ring
  rw [hloop]; exact (RingHom.map_qInt Complex.ofRealHom (2 * Real.cos (Real.pi / r)) n).symm

/-- For `0 < n < r`, the real part of `[n]_{exp(π i / r)}` is strictly positive. -/
theorem quantumInteger_turaevViroRoot_re_pos {r n : ℕ} (hn₀ : 0 < n) (hnr : n < r) :
    0 < (quantumInteger (turaevViroRoot r) n).re := by
  rw [quantumInteger_turaevViroRoot_natCast (by omega) n, Complex.ofReal_re]
  exact qInt_two_mul_cos_pi_div_pos hn₀ hnr

/-- For `m < r`, the real part of `[m]_{exp(π i / r)}!` is strictly positive. -/
theorem quantumFactorial_turaevViroRoot_re_pos {r m : ℕ} (hm : m < r) :
    0 < (quantumFactorial (turaevViroRoot r) m).re := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [quantumFactorial_succ, ← Nat.cast_add_one]
    conv_rhs => rw [← ofReal_re_quantumFactorial_of_norm_eq_one (norm_turaevViroRoot r) m,
      ← ofReal_re_quantumInteger_of_norm_eq_one (norm_turaevViroRoot r) (m + 1 : ℕ)]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (ih (by omega)) (quantumInteger_turaevViroRoot_re_pos (by omega) hm)

/-- Canonical square root in `ℂ` of `x : ℝ`: `√x` on `[0, ∞)` and `i √(-x)` on `(-∞, 0)`. -/
noncomputable def realComplexSqrt (x : ℝ) : ℂ :=
  if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ)

theorem realComplexSqrt_def (x : ℝ) :
    realComplexSqrt x = if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ) := by
  rfl

@[simp, grind =] theorem realComplexSqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    realComplexSqrt x = (Real.sqrt x : ℂ) := by simp [realComplexSqrt_def, hx]

/-- Evaluation of `realComplexSqrt` on negative real numbers. -/
theorem realComplexSqrt_of_neg {x : ℝ} (hx : x < 0) :
    realComplexSqrt x = Complex.I * (Real.sqrt (-x) : ℂ) := by
  simp [realComplexSqrt_def, not_le.mpr hx]

/-- `realComplexSqrt 0 = 0`. -/
@[grind =] theorem realComplexSqrt_zero : realComplexSqrt 0 = 0 := by simp

/-- `realComplexSqrt 1 = 1`. -/
@[grind =] theorem realComplexSqrt_one : realComplexSqrt 1 = 1 := by simp

/-- `realComplexSqrt x` squares to `(x : ℂ)` for every real number `x`. -/
@[simp, grind =] theorem sq_realComplexSqrt (x : ℝ) : realComplexSqrt x ^ 2 = (x : ℂ) := by
  by_cases hx : 0 ≤ x
  · rw [realComplexSqrt_of_nonneg hx, ← Complex.ofReal_pow, Real.sq_sqrt hx]
  · rw [realComplexSqrt_of_neg (not_le.mp hx), mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith), Complex.ofReal_neg]; ring

/-- Multiplicativity of `realComplexSqrt` on nonnegative real numbers. -/
theorem realComplexSqrt_mul_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    realComplexSqrt (x * y) = realComplexSqrt x * realComplexSqrt y := by
  rw [realComplexSqrt_of_nonneg (mul_nonneg hx hy), realComplexSqrt_of_nonneg hx,
    realComplexSqrt_of_nonneg hy, ← Complex.ofReal_mul, Real.sqrt_mul hx]

/-- Division compatibility of `realComplexSqrt` on nonnegative real numbers. -/
theorem realComplexSqrt_div_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    realComplexSqrt (x / y) = realComplexSqrt x / realComplexSqrt y := by
  rw [realComplexSqrt_of_nonneg (div_nonneg hx hy), realComplexSqrt_of_nonneg hx,
    realComplexSqrt_of_nonneg hy, ← Complex.ofReal_div, Real.sqrt_div hx]

end UnitCircleComplex

/-! ### 3. Turaev–Viro Weights and Racah–Wigner Quantum 6j-Symbols -/

section QuantumFactorialSqrt

variable {M : Type*} [CommMonoidWithZero M]

/-- Factorwise square root `∏_{j=0}^{m-1} s(j + 1)` of `[m]_q!` associated with `s : ℕ → M`. -/
def quantumFactorialSqrt (s : ℕ → M) (m : ℕ) : M := ∏ j ∈ Finset.range m, s (j + 1)

theorem quantumFactorialSqrt_def (s : ℕ → M) (m : ℕ) :
    quantumFactorialSqrt s m = ∏ j ∈ Finset.range m, s (j + 1) := by rfl

@[simp, grind =] theorem quantumFactorialSqrt_zero (s : ℕ → M) : quantumFactorialSqrt s 0 = 1 := by
  simp [quantumFactorialSqrt_def]

@[simp, grind =] theorem quantumFactorialSqrt_one (s : ℕ → M) : quantumFactorialSqrt s 1 = s 1 := by
  simp [quantumFactorialSqrt_def]

/-- Multiplicative step `quantumFactorialSqrt s (m + 1) = quantumFactorialSqrt s m * s (m + 1)`. -/
theorem quantumFactorialSqrt_succ (s : ℕ → M) (m : ℕ) :
    quantumFactorialSqrt s (m + 1) = quantumFactorialSqrt s m * s (m + 1) := by
  simp [quantumFactorialSqrt_def, Finset.prod_range_succ]

/-- `quantumFactorialSqrt s m` is nonzero whenever `s k ≠ 0` for `1 ≤ k ≤ m`. -/
theorem quantumFactorialSqrt_ne_zero [Nontrivial M] [NoZeroDivisors M] {s : ℕ → M} {m : ℕ}
    (hs : ∀ k, 0 < k → k ≤ m → s k ≠ 0) : quantumFactorialSqrt s m ≠ 0 := by
  rw [quantumFactorialSqrt_def]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
    hs (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)

end QuantumFactorialSqrt

section RacahWignerAlg

variable {K : Type*} [Field K]

/-- The `i`-th Turaev–Viro colour weight `w_i = (-1)^i [i + 1]_q` over a field `K`. -/
noncomputable def turaevViroWeight (q : K) (i : ℕ) : K := (-1) ^ i * quantumInteger q (i + 1)

theorem turaevViroWeight_def (q : K) (i : ℕ) :
    turaevViroWeight q i = (-1) ^ i * quantumInteger q (i + 1) := by rfl

@[simp, grind =] theorem turaevViroWeight_zero (q : K) :
    turaevViroWeight q 0 = quantumInteger q 1 := by simp [turaevViroWeight_def]

@[simp, grind =] theorem turaevViroWeight_two_mul (q : K) (a : ℕ) :
    turaevViroWeight q (2 * a) = quantumInteger q (2 * (a : ℤ) + 1) := by
  rw [turaevViroWeight_def, pow_mul, neg_one_sq, one_pow, one_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- If `s k ^ 2 = [k]_q` for `1 ≤ k ≤ m`, then `quantumFactorialSqrt s m ^ 2 = [m]_q!`. -/
theorem sq_quantumFactorialSqrt {q : K} {s : ℕ → K} {m : ℕ}
    (hs : ∀ k, 0 < k → k ≤ m → s k ^ 2 = quantumInteger q k) :
    quantumFactorialSqrt s m ^ 2 = quantumFactorial q m := by
  rw [quantumFactorialSqrt_def, quantumFactorial_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjlt : j < m := Finset.mem_range.mp hj
  simpa using hs (j + 1) (by omega) (by omega)

/-- Algebraic triangle coefficient `Δ(x, y, z)` built from a factorwise root sequence `s`. -/
noncomputable def racahDeltaAlg (s : ℕ → K) (x y z : ℕ) : K :=
  (quantumFactorialSqrt s ((x + y - z) / 2) * quantumFactorialSqrt s ((y + z - x) / 2) *
      quantumFactorialSqrt s ((z + x - y) / 2)) / quantumFactorialSqrt s ((x + y + z) / 2 + 1)

theorem racahDeltaAlg_def (s : ℕ → K) (x y z : ℕ) : racahDeltaAlg s x y z =
    (quantumFactorialSqrt s ((x + y - z) / 2) * quantumFactorialSqrt s ((y + z - x) / 2) *
      quantumFactorialSqrt s ((z + x - y) / 2)) / quantumFactorialSqrt s ((x + y + z) / 2 + 1) := by
  rfl

/-- Nonvanishing of the denominator of `racahDeltaAlg` on an `r`-admissible triple. -/
theorem racahDeltaAlg_denom_ne_zero {r x y z : ℕ} {s : ℕ → K} (h : IsAdmissibleTriple r x y z)
    (hs : ∀ k, 0 < k → k < r → s k ≠ 0) : quantumFactorialSqrt s ((x + y + z) / 2 + 1) ≠ 0 :=
  quantumFactorialSqrt_ne_zero fun k hk0 hkle ↦
    hs k hk0 (lt_of_le_of_lt hkle h.sum_div_two_add_one_lt)

/-- Transposition `(1, 2)` symmetry of `racahDeltaAlg`. -/
theorem racahDeltaAlg_swap12 (s : ℕ → K) (x y z : ℕ) :
    racahDeltaAlg s y x z = racahDeltaAlg s x y z := by
  rw [racahDeltaAlg_def, racahDeltaAlg_def, show y + x - z = x + y - z by omega,
    show x + z - y = z + x - y by omega, show z + y - x = y + z - x by omega,
    show y + x + z = x + y + z by omega]; ring

/-- Transposition `(2, 3)` symmetry of `racahDeltaAlg`. -/
theorem racahDeltaAlg_swap23 (s : ℕ → K) (x y z : ℕ) :
    racahDeltaAlg s x z y = racahDeltaAlg s x y z := by
  rw [racahDeltaAlg_def, racahDeltaAlg_def, show x + z - y = z + x - y by omega,
    show z + y - x = y + z - x by omega, show y + x - z = x + y - z by omega,
    show x + z + y = x + y + z by omega]; ring

/-- Transposition `(1, 3)` symmetry of `racahDeltaAlg`. -/
theorem racahDeltaAlg_swap13 (s : ℕ → K) (x y z : ℕ) :
    racahDeltaAlg s z y x = racahDeltaAlg s x y z := by
  rw [racahDeltaAlg_swap12, racahDeltaAlg_swap23, racahDeltaAlg_swap12]

/-- Cyclic rotation symmetry of `racahDeltaAlg`. -/
theorem racahDeltaAlg_rot (s : ℕ → K) (x y z : ℕ) :
    racahDeltaAlg s y z x = racahDeltaAlg s x y z := by
  rw [racahDeltaAlg_swap23, racahDeltaAlg_swap12]

/-- Single `z`-summand `(-1)^z [z + 1]_q! / (B(z) · C(z))` of the Racah–Wigner `6j`-symbol. -/
noncomputable def racahSumTerm (q : K) (i j k l m n z : ℕ) : K :=
  ((-1) ^ z * quantumFactorial q (z + 1)) /
    ((quantumFactorial q (z - (i + j + k) / 2) * quantumFactorial q (z - (i + m + n) / 2) *
        quantumFactorial q (z - (j + l + n) / 2) * quantumFactorial q (z - (k + l + m) / 2)) *
      (quantumFactorial q ((i + j + l + m) / 2 - z) *
        quantumFactorial q ((i + k + l + n) / 2 - z) *
        quantumFactorial q ((j + k + m + n) / 2 - z)))

theorem racahSumTerm_def (q : K) (i j k l m n z : ℕ) :
    racahSumTerm q i j k l m n z = ((-1) ^ z * quantumFactorial q (z + 1)) /
      ((quantumFactorial q (z - (i + j + k) / 2) * quantumFactorial q (z - (i + m + n) / 2) *
          quantumFactorial q (z - (j + l + n) / 2) * quantumFactorial q (z - (k + l + m) / 2)) *
        (quantumFactorial q ((i + j + l + m) / 2 - z) *
          quantumFactorial q ((i + k + l + n) / 2 - z) *
          quantumFactorial q ((j + k + m + n) / 2 - z))) := by rfl

/-- Nonvanishing of the seven-factorial denominator of `racahSumTerm` for `z ∈ [α, β]` on an
`r`-admissible tetrahedron when `q ^ 2` is a primitive `r`-th root of unity. -/
theorem racahSumTerm_denom_ne_zero {q : K} {r i j k l m n z : ℕ} (hq : IsPrimitiveRoot (q ^ 2) r)
    (h : IsAdmissibleTetrahedron r i j k l m n)
    (hz : z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n)) :
    (quantumFactorial q (z - (i + j + k) / 2) * quantumFactorial q (z - (i + m + n) / 2) *
        quantumFactorial q (z - (j + l + n) / 2) * quantumFactorial q (z - (k + l + m) / 2)) *
      (quantumFactorial q ((i + j + l + m) / 2 - z) *
        quantumFactorial q ((i + k + l + n) / 2 - z) *
        quantumFactorial q ((j + k + m + n) / 2 - z)) ≠ 0 := by
  have fnz {u : ℕ} (hu : u + 2 ≤ r) : quantumFactorial q u ≠ 0 :=
    quantumFactorial_ne_zero_of_isPrimitiveRoot_sq hq (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fnz (h.sub_face_ijk_add_two_le hz))
    (fnz (h.sub_face_imn_add_two_le hz))) (fnz (h.sub_face_jln_add_two_le hz)))
    (fnz (h.sub_face_klm_add_two_le hz))) (mul_ne_zero (mul_ne_zero
    (fnz (h.quad_ijlm_sub_add_two_le hz)) (fnz (h.quad_ikln_sub_add_two_le hz)))
    (fnz (h.quad_jkmn_sub_add_two_le hz)))

/-- Column-`(2, 3)` invariance of `racahSumTerm`. -/
theorem racahSumTerm_swap23 (q : K) (i j k l m n z : ℕ) :
    racahSumTerm q i k j l n m z = racahSumTerm q i j k l m n z := by
  rw [racahSumTerm_def, racahSumTerm_def, show i + k + j = i + j + k by omega,
    show i + n + m = i + m + n by omega, show k + j + n + m = j + k + m + n by omega]; ring

/-- Column-`(1, 3)` invariance of `racahSumTerm`. -/
theorem racahSumTerm_swap13 (q : K) (i j k l m n z : ℕ) :
    racahSumTerm q k j i n m l z = racahSumTerm q i j k l m n z := by
  rw [racahSumTerm_def, racahSumTerm_def, show k + j + i = i + j + k by omega,
    show k + m + l = k + l + m by omega, show j + n + l = j + l + n by omega,
    show i + n + m = i + m + n by omega, show k + j + n + m = j + k + m + n by omega,
    show k + i + n + l = i + k + l + n by omega,
    show j + i + m + l = i + j + l + m by omega]; ring

/-- Row-flip invariance of `racahSumTerm` on columns `2` and `3`. -/
theorem racahSumTerm_flip23 (q : K) (i j k l m n z : ℕ) :
    racahSumTerm q i n m l k j z = racahSumTerm q i j k l m n z := by
  rw [racahSumTerm_def, racahSumTerm_def, show i + n + m = i + m + n by omega,
    show i + k + j = i + j + k by omega, show n + l + j = j + l + n by omega,
    show m + l + k = k + l + m by omega, show i + n + l + k = i + k + l + n by omega,
    show i + m + l + j = i + j + l + m by omega,
    show n + m + k + j = j + k + m + n by omega]; ring

/-- Column-`(1, 2)` invariance of `racahSumTerm`. -/
theorem racahSumTerm_swap12 (q : K) (i j k l m n z : ℕ) :
    racahSumTerm q j i k m l n z = racahSumTerm q i j k l m n z := by
  rw [racahSumTerm_def, racahSumTerm_def, show j + i + k = i + j + k by omega,
    show k + m + l = k + l + m by omega, show j + i + m + l = i + j + l + m by omega]; ring

private noncomputable def racahSixJGen (r : ℕ) (q phase : K) (d : ℕ → ℕ → ℕ → K)
    (i j k l m n : ℕ) : K :=
  if IsAdmissibleTetrahedron r i j k l m n then
    phase * d i j k * d i m n * d j l n * d k l m *
      ∑ z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n),
        racahSumTerm q i j k l m n z else 0

private lemma racahSixJGen_swap23 (r : ℕ) (q : K) {p1 p2 : K} (hp : p1 = p2) {d : ℕ → ℕ → ℕ → K}
    (hd23 : ∀ x y z, d x z y = d x y z) (i j k l m n : ℕ) :
    racahSixJGen r q p1 d i k j l n m = racahSixJGen r q p2 d i j k l m n := by
  subst hp; simp only [racahSixJGen, isAdmissibleTetrahedron_swap23_iff, racahAlpha_swap23,
    racahBeta_swap23]
  split_ifs with h
  · rw [hd23 i j k, hd23 i m n,
      Finset.sum_congr rfl fun z _ ↦ racahSumTerm_swap23 q i j k l m n z]; ring
  · rfl

private lemma racahSixJGen_swap13 (r : ℕ) (q : K) {p1 p2 : K} (hp : p1 = p2) {d : ℕ → ℕ → ℕ → K}
    (hd23 : ∀ x y z, d x z y = d x y z) (hd13 : ∀ x y z, d z y x = d x y z) (i j k l m n : ℕ) :
    racahSixJGen r q p1 d k j i n m l = racahSixJGen r q p2 d i j k l m n := by
  subst hp; simp only [racahSixJGen, isAdmissibleTetrahedron_swap13_iff, racahAlpha_swap13,
    racahBeta_swap13]
  split_ifs with h
  · rw [hd13 i j k, hd23 k l m, hd23 j l n, hd23 i m n,
      Finset.sum_congr rfl fun z _ ↦ racahSumTerm_swap13 q i j k l m n z]; ring
  · rfl

private lemma racahSixJGen_flip23 (r : ℕ) (q : K) {p1 p2 : K} (hp : p1 = p2) {d : ℕ → ℕ → ℕ → K}
    (hd23 : ∀ x y z, d x z y = d x y z) (hd13 : ∀ x y z, d z y x = d x y z) (i j k l m n : ℕ) :
    racahSixJGen r q p1 d i n m l k j = racahSixJGen r q p2 d i j k l m n := by
  subst hp; simp only [racahSixJGen, isAdmissibleTetrahedron_flip23_iff, racahAlpha_flip23,
    racahBeta_flip23]
  split_ifs with h
  · rw [hd23 i m n, hd23 i j k, hd13 j l n, hd13 k l m,
      Finset.sum_congr rfl fun z _ ↦ racahSumTerm_flip23 q i j k l m n z]; ring
  · rfl

/-- Algebraic Racah–Wigner quantum `6j`-symbol over `K` with fourth root `iUnit` and factorwise
roots `s : ℕ → K`. -/
noncomputable def racahSixJAlg (r : ℕ) (q iUnit : K) (s : ℕ → K) (i j k l m n : ℕ) : K :=
  if IsAdmissibleTetrahedron r i j k l m n then
    iUnit ^ (i + j + k + l + m + n) * racahDeltaAlg s i j k * racahDeltaAlg s i m n *
      racahDeltaAlg s j l n * racahDeltaAlg s k l m *
      ∑ z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n),
        racahSumTerm q i j k l m n z else 0

theorem racahSixJAlg_def (r : ℕ) (q iUnit : K) (s : ℕ → K) (i j k l m n : ℕ) :
    racahSixJAlg r q iUnit s i j k l m n = if IsAdmissibleTetrahedron r i j k l m n then
      iUnit ^ (i + j + k + l + m + n) * racahDeltaAlg s i j k * racahDeltaAlg s i m n *
        racahDeltaAlg s j l n * racahDeltaAlg s k l m *
        ∑ z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n),
          racahSumTerm q i j k l m n z else 0 := by rfl

@[simp, grind =] theorem racahSixJAlg_eq_zero_of_not {r : ℕ} (q iUnit : K) (s : ℕ → K)
    {i j k l m n : ℕ} (h : ¬ IsAdmissibleTetrahedron r i j k l m n) :
    racahSixJAlg r q iUnit s i j k l m n = 0 := by simp [racahSixJAlg_def, h]

@[simp, grind =] theorem racahSixJAlg_zeros {r : ℕ} {q : K} (iUnit : K) {s : ℕ → K}
    (hr : 2 ≤ r) (hq : q - q⁻¹ ≠ 0) (hs1 : s 1 = 1) :
    racahSixJAlg r q iUnit s 0 0 0 0 0 0 = 1 := by
  simp [racahSixJAlg_def, hr, racahDeltaAlg_def, racahSumTerm_def, hs1, hq]

/-- Column-`(2, 3)` Coxeter symmetry of `racahSixJAlg`. -/
theorem racahSixJAlg_swap23 (r : ℕ) (q iUnit : K) (s : ℕ → K) (i j k l m n : ℕ) :
    racahSixJAlg r q iUnit s i k j l n m = racahSixJAlg r q iUnit s i j k l m n :=
  racahSixJGen_swap23 r q (congrArg (iUnit ^ ·) (by omega)) (racahDeltaAlg_swap23 s) i j k l m n

/-- Column-`(1, 3)` Coxeter symmetry of `racahSixJAlg`. -/
theorem racahSixJAlg_swap13 (r : ℕ) (q iUnit : K) (s : ℕ → K) (i j k l m n : ℕ) :
    racahSixJAlg r q iUnit s k j i n m l = racahSixJAlg r q iUnit s i j k l m n :=
  racahSixJGen_swap13 r q (congrArg (iUnit ^ ·) (by omega)) (racahDeltaAlg_swap23 s)
    (racahDeltaAlg_swap13 s) i j k l m n

/-- Row-flip Coxeter symmetry of `racahSixJAlg` on columns `2` and `3`. -/
theorem racahSixJAlg_flip23 (r : ℕ) (q iUnit : K) (s : ℕ → K) (i j k l m n : ℕ) :
    racahSixJAlg r q iUnit s i n m l k j = racahSixJAlg r q iUnit s i j k l m n :=
  racahSixJGen_flip23 r q (congrArg (iUnit ^ ·) (by omega)) (racahDeltaAlg_swap23 s)
    (racahDeltaAlg_swap13 s) i j k l m n

/-- Column-`(1, 2)` Coxeter symmetry of `racahSixJAlg`. -/
theorem racahSixJAlg_swap12 (r : ℕ) (q iUnit : K) (s : ℕ → K) (i j k l m n : ℕ) :
    racahSixJAlg r q iUnit s j i k m l n = racahSixJAlg r q iUnit s i j k l m n := by
  rw [racahSixJAlg_swap13, racahSixJAlg_swap23, racahSixJAlg_swap13]

/-- Face parity selection rule: `racahSixJAlg` vanishes whenever `i + j + k` is odd. -/
theorem racahSixJAlg_eq_zero_of_not_even_face (r : ℕ) (q iUnit : K) (s : ℕ → K) {i j k l m n : ℕ}
    (h : ¬ Even (i + j + k)) : racahSixJAlg r q iUnit s i j k l m n = 0 :=
  racahSixJAlg_eq_zero_of_not q iUnit s fun hadm ↦ by
    have h1 := ((isAdmissibleTetrahedron_def r i j k l m n).mp hadm).1
    exact h ((isAdmissibleTriple_def r i j k).mp h1).2.2.2.1

/-- Face parity selection rule on `(k, l, m)`: `racahSixJAlg` vanishes whenever `k + l + m` is
odd. -/
theorem racahSixJAlg_eq_zero_of_not_even_klm (r : ℕ) (q iUnit : K) (s : ℕ → K)
    {i j k l m n : ℕ} (h : ¬ Even (k + l + m)) : racahSixJAlg r q iUnit s i j k l m n = 0 :=
  racahSixJAlg_eq_zero_of_not q iUnit s fun hadm ↦ by
    have h2 := ((isAdmissibleTetrahedron_def r i j k l m n).mp hadm).2.1
    exact h ((isAdmissibleTriple_def r k l m).mp h2).2.2.2.1

/-- Pentagon parity selection rule: if `k` and `m` are even and `l` is odd, `racahSixJAlg = 0`. -/
theorem racahSixJAlg_eq_zero_of_even_even_odd (r : ℕ) (q iUnit : K) (s : ℕ → K) {i j k l m n : ℕ}
    (hk : Even k) (hm : Even m) (hl : ¬ Even l) : racahSixJAlg r q iUnit s i j k l m n = 0 :=
  racahSixJAlg_eq_zero_of_not_even_klm r q iUnit s fun hklm ↦ by
    simp only [Nat.even_iff] at hk hm hl hklm; omega

/-- Algebraic Racah–Wigner quantum `6j`-symbol on even colours `(2a, 2b, 2c, 2d, 2e, 2f)` over
any field `K`, with sign `(-1) ^ (a + b + c + d + e + f)`. -/
noncomputable def evenRacahSixJAlg (r : ℕ) (q : K) (s : ℕ → K) (a b c d e f : ℕ) : K :=
  if IsAdmissibleTetrahedron r (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f) then
    (-1) ^ (a + b + c + d + e + f) *
      racahDeltaAlg s (2 * a) (2 * b) (2 * c) * racahDeltaAlg s (2 * a) (2 * e) (2 * f) *
      racahDeltaAlg s (2 * b) (2 * d) (2 * f) * racahDeltaAlg s (2 * c) (2 * d) (2 * e) *
      ∑ z ∈ Finset.Icc (racahAlpha (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f))
          (racahBeta (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f)),
        racahSumTerm q (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f) z else 0

theorem evenRacahSixJAlg_def (r : ℕ) (q : K) (s : ℕ → K) (a b c d e f : ℕ) :
    evenRacahSixJAlg r q s a b c d e f =
      if IsAdmissibleTetrahedron r (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f) then
        (-1) ^ (a + b + c + d + e + f) *
          racahDeltaAlg s (2 * a) (2 * b) (2 * c) * racahDeltaAlg s (2 * a) (2 * e) (2 * f) *
          racahDeltaAlg s (2 * b) (2 * d) (2 * f) * racahDeltaAlg s (2 * c) (2 * d) (2 * e) *
          ∑ z ∈ Finset.Icc (racahAlpha (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f))
              (racahBeta (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f)),
            racahSumTerm q (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f) z else 0 := by rfl

@[simp, grind =] theorem evenRacahSixJAlg_eq_zero_of_not {r : ℕ} (q : K) (s : ℕ → K)
    {a b c d e f : ℕ}
    (h : ¬ IsAdmissibleTetrahedron r (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f)) :
    evenRacahSixJAlg r q s a b c d e f = 0 := by simp [evenRacahSixJAlg_def, h]

@[simp, grind =] theorem evenRacahSixJAlg_zeros {r : ℕ} {q : K} {s : ℕ → K} (hr : 2 ≤ r)
    (hq : q - q⁻¹ ≠ 0) (hs1 : s 1 = 1) : evenRacahSixJAlg r q s 0 0 0 0 0 0 = 1 := by
  simp [evenRacahSixJAlg_def, hr, racahDeltaAlg_def, racahSumTerm_def, hs1, hq]

/-- When `iUnit ^ 2 = -1`, `racahSixJAlg` on `(2a, ..., 2f)` equals `evenRacahSixJAlg`. -/
theorem racahSixJAlg_two_mul_eq_evenRacahSixJAlg (r : ℕ) (q : K) {iUnit : K} (hi : iUnit ^ 2 = -1)
    (s : ℕ → K) (a b c d e f : ℕ) :
    racahSixJAlg r q iUnit s (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f) =
      evenRacahSixJAlg r q s a b c d e f := by
  rw [racahSixJAlg_def, evenRacahSixJAlg_def,
    show 2 * a + 2 * b + 2 * c + 2 * d + 2 * e + 2 * f = 2 * (a + b + c + d + e + f) by omega,
    pow_mul, hi]

/-- Column-`(2, 3)` Coxeter symmetry of `evenRacahSixJAlg`. -/
theorem evenRacahSixJAlg_swap23 (r : ℕ) (q : K) (s : ℕ → K) (a b c d e f : ℕ) :
    evenRacahSixJAlg r q s a c b d f e = evenRacahSixJAlg r q s a b c d e f :=
  racahSixJGen_swap23 r q (congrArg ((-1 : K) ^ ·) (by omega)) (racahDeltaAlg_swap23 s) _ _ _ _ _ _

/-- Column-`(1, 3)` Coxeter symmetry of `evenRacahSixJAlg`. -/
theorem evenRacahSixJAlg_swap13 (r : ℕ) (q : K) (s : ℕ → K) (a b c d e f : ℕ) :
    evenRacahSixJAlg r q s c b a f e d = evenRacahSixJAlg r q s a b c d e f :=
  racahSixJGen_swap13 r q (congrArg ((-1 : K) ^ ·) (by omega)) (racahDeltaAlg_swap23 s)
    (racahDeltaAlg_swap13 s) _ _ _ _ _ _

/-- Row-flip Coxeter symmetry of `evenRacahSixJAlg` on columns `2` and `3`. -/
theorem evenRacahSixJAlg_flip23 (r : ℕ) (q : K) (s : ℕ → K) (a b c d e f : ℕ) :
    evenRacahSixJAlg r q s a f e d c b = evenRacahSixJAlg r q s a b c d e f :=
  racahSixJGen_flip23 r q (congrArg ((-1 : K) ^ ·) (by omega)) (racahDeltaAlg_swap23 s)
    (racahDeltaAlg_swap13 s) _ _ _ _ _ _

end RacahWignerAlg

section RacahWignerComplex

/-- Complex single-radical triangle coefficient `Δ(x, y, z)` over `ℂ`. -/
noncomputable def racahDelta (q : ℂ) (x y z : ℕ) : ℂ :=
  realComplexSqrt (((quantumFactorial q ((x + y - z) / 2) * quantumFactorial q ((y + z - x) / 2) *
    quantumFactorial q ((z + x - y) / 2)) / quantumFactorial q ((x + y + z) / 2 + 1)).re)

theorem racahDelta_def (q : ℂ) (x y z : ℕ) : racahDelta q x y z = realComplexSqrt
    (((quantumFactorial q ((x + y - z) / 2) * quantumFactorial q ((y + z - x) / 2) *
      quantumFactorial q ((z + x - y) / 2)) / quantumFactorial q ((x + y + z) / 2 + 1)).re) := by
  rfl

/-- Transposition `(1, 2)` symmetry of `racahDelta`. -/
theorem racahDelta_swap12 (q : ℂ) (x y z : ℕ) : racahDelta q y x z = racahDelta q x y z := by
  rw [racahDelta_def, racahDelta_def, show y + x - z = x + y - z by omega,
    show x + z - y = z + x - y by omega, show z + y - x = y + z - x by omega,
    show y + x + z = x + y + z by omega]; congr 2; ring

/-- Transposition `(2, 3)` symmetry of `racahDelta`. -/
theorem racahDelta_swap23 (q : ℂ) (x y z : ℕ) : racahDelta q x z y = racahDelta q x y z := by
  rw [racahDelta_def, racahDelta_def, show x + z - y = z + x - y by omega,
    show z + y - x = y + z - x by omega, show y + x - z = x + y - z by omega,
    show x + z + y = x + y + z by omega]; congr 2; ring

/-- Transposition `(1, 3)` symmetry of `racahDelta`. -/
theorem racahDelta_swap13 (q : ℂ) (x y z : ℕ) : racahDelta q z y x = racahDelta q x y z := by
  rw [racahDelta_swap12, racahDelta_swap23, racahDelta_swap12]

/-- Cyclic rotation symmetry of `racahDelta`. -/
theorem racahDelta_rot (q : ℂ) (x y z : ℕ) : racahDelta q y z x = racahDelta q x y z := by
  rw [racahDelta_swap23, racahDelta_swap12]

/-- Complex Racah–Wigner quantum `6j`-symbol of order `r` at parameter `q : ℂ`. -/
noncomputable def racahSixJ (r : ℕ) (q : ℂ) (i j k l m n : ℕ) : ℂ :=
  if IsAdmissibleTetrahedron r i j k l m n then
    Complex.I ^ (i + j + k + l + m + n) * racahDelta q i j k * racahDelta q i m n *
      racahDelta q j l n * racahDelta q k l m *
      ∑ z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n),
        racahSumTerm q i j k l m n z else 0

theorem racahSixJ_def (r : ℕ) (q : ℂ) (i j k l m n : ℕ) :
    racahSixJ r q i j k l m n = if IsAdmissibleTetrahedron r i j k l m n then
      Complex.I ^ (i + j + k + l + m + n) * racahDelta q i j k * racahDelta q i m n *
        racahDelta q j l n * racahDelta q k l m *
        ∑ z ∈ Finset.Icc (racahAlpha i j k l m n) (racahBeta i j k l m n),
          racahSumTerm q i j k l m n z else 0 := by rfl

@[simp, grind =] theorem racahSixJ_eq_zero_of_not {r : ℕ} (q : ℂ) {i j k l m n : ℕ}
    (h : ¬ IsAdmissibleTetrahedron r i j k l m n) : racahSixJ r q i j k l m n = 0 := by
  simp [racahSixJ_def, h]

@[simp, grind =] theorem racahSixJ_zeros {r : ℕ} {q : ℂ} (hr : 2 ≤ r) (hq : q - q⁻¹ ≠ 0) :
    racahSixJ r q 0 0 0 0 0 0 = 1 := by
  simp [racahSixJ_def, hr, racahDelta_def, racahSumTerm_def, hq]

/-- Column-`(2, 3)` Coxeter symmetry of `racahSixJ`. -/
theorem racahSixJ_swap23 (r : ℕ) (q : ℂ) (i j k l m n : ℕ) :
    racahSixJ r q i k j l n m = racahSixJ r q i j k l m n :=
  racahSixJGen_swap23 r q (congrArg (Complex.I ^ ·) (by omega)) (racahDelta_swap23 q) i j k l m n

/-- Column-`(1, 3)` Coxeter symmetry of `racahSixJ`. -/
theorem racahSixJ_swap13 (r : ℕ) (q : ℂ) (i j k l m n : ℕ) :
    racahSixJ r q k j i n m l = racahSixJ r q i j k l m n :=
  racahSixJGen_swap13 r q (congrArg (Complex.I ^ ·) (by omega)) (racahDelta_swap23 q)
    (racahDelta_swap13 q) i j k l m n

/-- Row-flip Coxeter symmetry of `racahSixJ` on columns `2` and `3`. -/
theorem racahSixJ_flip23 (r : ℕ) (q : ℂ) (i j k l m n : ℕ) :
    racahSixJ r q i n m l k j = racahSixJ r q i j k l m n :=
  racahSixJGen_flip23 r q (congrArg (Complex.I ^ ·) (by omega)) (racahDelta_swap23 q)
    (racahDelta_swap13 q) i j k l m n

/-- Face parity selection rule on `(k, l, m)`: `racahSixJ` vanishes whenever `k + l + m` is odd. -/
theorem racahSixJ_eq_zero_of_not_even_klm (r : ℕ) (q : ℂ) {i j k l m n : ℕ}
    (h : ¬ Even (k + l + m)) : racahSixJ r q i j k l m n = 0 :=
  racahSixJ_eq_zero_of_not q fun hadm ↦ by
    have h2 := ((isAdmissibleTetrahedron_def r i j k l m n).mp hadm).2.1
    exact h ((isAdmissibleTriple_def r k l m).mp h2).2.2.2.1

/-- Pentagon parity selection rule for `racahSixJ`: if `k` and `m` are even and `l` is odd, then
`racahSixJ r q i j k l m n = 0`. -/
theorem racahSixJ_eq_zero_of_even_even_odd (r : ℕ) (q : ℂ) {i j k l m n : ℕ}
    (hk : Even k) (hm : Even m) (hl : ¬ Even l) : racahSixJ r q i j k l m n = 0 :=
  racahSixJ_eq_zero_of_not_even_klm r q fun hklm ↦ by
    simp only [Nat.even_iff] at hk hm hl hklm; omega

private lemma realComplexSqrt_quantumFactorial_re_of_pos {r m : ℕ} {q : ℂ} (hq : ‖q‖ = 1)
    (hpos : ∀ k, 0 < k → k < r → 0 < (quantumInteger q k).re) (hm : m < r) :
    0 < (quantumFactorial q m).re ∧ realComplexSqrt ((quantumFactorial q m).re) =
      quantumFactorialSqrt (fun k ↦ realComplexSqrt ((quantumInteger q k).re)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hmpos, hmsqrt⟩ := ih (by omega)
    have hkpos : 0 < (quantumInteger q (m + 1 : ℕ)).re := hpos (m + 1) (by omega) hm
    have hre_eq : (quantumFactorial q (m + 1)).re =
        (quantumFactorial q m).re * (quantumInteger q (m + 1 : ℕ)).re := by
      rw [quantumFactorial_succ, ← Nat.cast_add_one]
      conv_lhs => rw [← ofReal_re_quantumFactorial_of_norm_eq_one hq m,
        ← ofReal_re_quantumInteger_of_norm_eq_one hq (m + 1 : ℕ)]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    refine ⟨hre_eq ▸ mul_pos hmpos hkpos, ?_⟩
    rw [hre_eq, realComplexSqrt_mul_of_nonneg hmpos.le hkpos.le, hmsqrt, quantumFactorialSqrt_succ]

/-- When `‖q‖ = 1` and `[k]_q > 0` for `0 < k < r`, `racahDelta q x y z` equals `racahDeltaAlg`
on every `r`-admissible triple. -/
theorem racahDelta_eq_racahDeltaAlg_of_pos {r x y z : ℕ} {q : ℂ} (hq : ‖q‖ = 1)
    (hpos : ∀ k, 0 < k → k < r → 0 < (quantumInteger q k).re) (hxyz : IsAdmissibleTriple r x y z) :
    racahDelta q x y z =
      racahDeltaAlg (fun k ↦ realComplexSqrt ((quantumInteger q k).re)) x y z := by
  set a := (x + y - z) / 2; set b := (y + z - x) / 2
  set c := (z + x - y) / 2; set d := (x + y + z) / 2 + 1
  have f {m : ℕ} (hm : m < r) := realComplexSqrt_quantumFactorial_re_of_pos hq hpos hm
  obtain ⟨ha_pos, ha_sq⟩ := f hxyz.add_sub_div_two_lt
  obtain ⟨hb_pos, hb_sq⟩ := f hxyz.rot.add_sub_div_two_lt
  obtain ⟨hc_pos, hc_sq⟩ := f hxyz.rot.rot.add_sub_div_two_lt
  obtain ⟨hd_pos, hd_sq⟩ := f hxyz.sum_div_two_add_one_lt
  rw [racahDelta_def, racahDeltaAlg_def]
  have hre : ((quantumFactorial q a * quantumFactorial q b * quantumFactorial q c /
      quantumFactorial q d).re) = ((quantumFactorial q a).re * (quantumFactorial q b).re *
        (quantumFactorial q c).re) / (quantumFactorial q d).re := by
    conv_lhs => rw [← ofReal_re_quantumFactorial_of_norm_eq_one hq a,
      ← ofReal_re_quantumFactorial_of_norm_eq_one hq b,
      ← ofReal_re_quantumFactorial_of_norm_eq_one hq c,
      ← ofReal_re_quantumFactorial_of_norm_eq_one hq d]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre,
    realComplexSqrt_div_of_nonneg (mul_nonneg (mul_nonneg ha_pos.le hb_pos.le) hc_pos.le) hd_pos.le,
    realComplexSqrt_mul_of_nonneg (mul_nonneg ha_pos.le hb_pos.le) hc_pos.le,
    realComplexSqrt_mul_of_nonneg ha_pos.le hb_pos.le, ha_sq, hb_sq, hc_sq, hd_sq]

/-- Exact bridge between the complex single-radical `racahSixJ` and the factorwise-root algebraic
`racahSixJAlg` whenever `‖q‖ = 1` and `[k]_q > 0` for `0 < k < r`. -/
theorem racahSixJ_eq_racahSixJAlg_of_pos {r : ℕ} {q : ℂ} (hq : ‖q‖ = 1)
    (hpos : ∀ k, 0 < k → k < r → 0 < (quantumInteger q k).re) (i j k l m n : ℕ) :
    racahSixJ r q i j k l m n =
      racahSixJAlg r q Complex.I (fun m ↦ realComplexSqrt ((quantumInteger q m).re))
        i j k l m n := by
  by_cases h : IsAdmissibleTetrahedron r i j k l m n
  · obtain ⟨h1, h2, h3, h4⟩ := (isAdmissibleTetrahedron_def r i j k l m n).mp h
    have br {x y z : ℕ} (ht : IsAdmissibleTriple r x y z) :=
      racahDelta_eq_racahDeltaAlg_of_pos hq hpos ht
    simp only [racahSixJ_def, racahSixJAlg_def, h, ↓reduceIte, br h1, br h3.rot.rot, br h4, br h2]
  · rw [racahSixJ_eq_zero_of_not q h, racahSixJAlg_eq_zero_of_not q Complex.I _ h]

/-- At the canonical Turaev–Viro root `turaevViroRoot r = exp(π i / r)`, `racahSixJ` agrees
identically with `racahSixJAlg` for every level `r`. -/
theorem racahSixJ_turaevViroRoot_eq_racahSixJAlg (r i j k l m n : ℕ) :
    racahSixJ r (turaevViroRoot r) i j k l m n =
      racahSixJAlg r (turaevViroRoot r) Complex.I
        (fun m ↦ realComplexSqrt ((quantumInteger (turaevViroRoot r) m).re)) i j k l m n :=
  racahSixJ_eq_racahSixJAlg_of_pos (norm_turaevViroRoot r)
    (@quantumInteger_turaevViroRoot_re_pos r) i j k l m n

end RacahWignerComplex

end PaperLib.TuraevViro
