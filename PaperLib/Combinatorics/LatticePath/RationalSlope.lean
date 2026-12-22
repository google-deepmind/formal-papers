/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import PaperLib.Combinatorics.LatticePath.ChungFeller
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Ring

/-!
# Rational-Slope Lattice Paths and the Cycle Lemma

Elevation geometry, flaw counts, non-terminal and interior boundary point counts, subdiagonal and
primitive subdiagonal lattice paths from `(0, 0)` to `(g * a, g * b)`, and the cyclic-shift
weighted identity (rational-slope cycle lemma) yielding the rational Catalan count in the coprime
case.

## Main declarations

- `Combinatorics.pointElevation`, `Combinatorics.pointElevation_def`,
  `Combinatorics.pointElevation_eq_zero_iff_of_coprime`,
  `Combinatorics.pointElevation_eq_zero_iff_nat_of_coprime`,
  `Combinatorics.pointElevation_eq_zero_iff_nat_of_nonneg`,
  `Combinatorics.pointElevation_vertex_eq_zero_iff_of_coprime`: signed rational-slope elevation
  `v.2 * a - v.1 * b` and coprime boundary lattice-point characterization.
- `Combinatorics.flawIndices`, `Combinatorics.flawCount`, `Combinatorics.boundaryIndices`,
  `Combinatorics.nonTermBPCount`, `Combinatorics.interiorBPCount`, `Combinatorics.IsSubdiagonal`,
  `Combinatorics.isSubdiagonal_iff_forall_mem_vertices`, `Combinatorics.isSubdiagonal_iff_rat`,
  `Combinatorics.isSubdiagonal_iff_eastHeight`, `Combinatorics.subdiagonalEquivMonotone`,
  `Combinatorics.IsPrimitiveSubdiagonal`, `Combinatorics.HasMaxFlaws`: flaw/boundary indices,
  decidable subdiagonal/primitive/max-flaw predicates, East-step height and vertex
  characterizations, and exact boundary/flaw characterizations.
- `Combinatorics.rotatePath`, `Combinatorics.rotateEquiv`, `Combinatorics.maxElevationIndices`,
  `Combinatorics.pointElevation_vertex_rotatePath`, `Combinatorics.isSubdiagonal_rotatePath_iff`,
  `Combinatorics.nonTermBPCount_rotatePath_of_mem_max`,
  `Combinatorics.sum_inv_nonTermBPCount_subdiagonal`, `Combinatorics.card_subdiagonal_coprime_rat`,
  `Combinatorics.dvd_choose_of_coprime`, `Combinatorics.card_subdiagonal_coprime`: cyclic shift
  bijection, argmax characterization, rational-slope cycle identity, and coprime rational Catalan
  count.

## References

* Federico Firoozi, Jonathan Jedwab, Amarpreet Rattan, *Combinatorial enumeration of lattice
  paths by flaws with respect to a linear boundary of rational slope*, arXiv:2406.09590 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Combinatorics

/-! ### Signed Rational-Slope Elevation and Boundary Lattice Points -/

/-- Signed elevation `v.2 * a - v.1 * b` of `v : ℤ × ℤ` relative to the line `b * x = a * y`
of slope `b / a`. -/
@[expose] def pointElevation (a b : ℤ) (v : ℤ × ℤ) : ℤ := v.2 * a - v.1 * b

/-- Definitional unfolding of `pointElevation`. -/
theorem pointElevation_def (a b : ℤ) (v : ℤ × ℤ) :
    pointElevation a b v = v.2 * a - v.1 * b := rfl

/-- `pointElevation` vanishes at the origin `(0, 0)`. -/
@[simp, grind =] theorem pointElevation_zero (a b : ℤ) :
    pointElevation a b (0, 0) = 0 := by simp [pointElevation_def]

/-- `pointElevation` is additive under componentwise addition. -/
@[simp, grind =] theorem pointElevation_add (a b : ℤ) (u v : ℤ × ℤ) :
    pointElevation a b (u.1 + v.1, u.2 + v.2) =
      pointElevation a b u + pointElevation a b v := by
  simp only [pointElevation_def]; ring

/-- `pointElevation` preserves componentwise subtraction. -/
@[simp, grind =] theorem pointElevation_sub (a b : ℤ) (u v : ℤ × ℤ) :
    pointElevation a b (u.1 - v.1, u.2 - v.2) =
      pointElevation a b u - pointElevation a b v := by
  simp only [pointElevation_def]; ring

/-- `pointElevation` negates under componentwise negation. -/
@[simp, grind =] theorem pointElevation_neg (a b : ℤ) (v : ℤ × ℤ) :
    pointElevation a b (-v.1, -v.2) = -pointElevation a b v := by
  simp only [pointElevation_def]; ring

/-- Scaling a point by `c : ℤ` scales its `pointElevation` by `c`. -/
theorem pointElevation_smul (a b c : ℤ) (v : ℤ × ℤ) :
    pointElevation a b (c * v.1, c * v.2) = c * pointElevation a b v := by
  simp only [pointElevation_def]; ring

/-- `pointElevation a b` vanishes along integer multiples `(c * a, c * b)` of `(a, b)`. -/
@[simp, grind =] theorem pointElevation_diag (a b c : ℤ) :
    pointElevation a b (c * a, c * b) = 0 := by
  simp only [pointElevation_def]; ring

/-- `pointElevation a b` of the East unit step `(1, 0)` equals `-b`. -/
@[simp, grind =] theorem pointElevation_east (a b : ℤ) :
    pointElevation a b (1, 0) = -b := by
  simp only [pointElevation_def]; ring

/-- `pointElevation a b` of the North unit step `(0, 1)` equals `a`. -/
@[simp, grind =] theorem pointElevation_north (a b : ℤ) :
    pointElevation a b (0, 1) = a := by
  simp only [pointElevation_def]; ring

/-- `pointElevation a b` of an East step delta equals `-b`. -/
theorem pointElevation_stepDelta_false (a b : ℤ) :
    pointElevation a b (PaperLib.CylindricPartition.stepDelta false) = -b := by
  rw [PaperLib.CylindricPartition.stepDelta_false, pointElevation_east]

/-- `pointElevation a b` of a North step delta equals `a`. -/
theorem pointElevation_stepDelta_true (a b : ℤ) :
    pointElevation a b (PaperLib.CylindricPartition.stepDelta true) = a := by
  rw [PaperLib.CylindricPartition.stepDelta_true, pointElevation_north]

/-- `pointElevation a b` vanishes at every natural-number diagonal endpoint `(g * a, g * b)`. -/
theorem pointElevation_endPoint_diag (a b g : ℕ) :
    pointElevation a b (g * a, g * b) = 0 := by
  simp only [pointElevation_def]; ring

/-- Translating a lattice path by `v` shifts every vertex elevation by `pointElevation a b v`. -/
theorem pointElevation_vertex_translate (a b : ℤ) {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) (v : ℤ × ℤ) (k : ℕ) :
    pointElevation a b ((P.translate v).vertex k) =
      pointElevation a b (P.vertex k) + pointElevation a b v := by
  rw [P.vertex_translate, pointElevation_add]

/-- When `a` and `b` are coprime, `pointElevation a b v = 0` holds iff `v` is an integer multiple
of `(a, b)`. -/
theorem pointElevation_eq_zero_iff_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (v : ℤ × ℤ) :
    pointElevation a b v = 0 ↔ ∃ j : ℤ, v.1 = j * a ∧ v.2 = j * b := by
  constructor
  · intro h
    rw [pointElevation_def] at h
    have hgcd := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    let j : ℤ := v.1 * Nat.gcdA a b + v.2 * Nat.gcdB a b
    refine ⟨j, ?_, ?_⟩
    · calc
        v.1 = v.1 * 1 := (mul_one v.1).symm
        _ = v.1 * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [← hgcd]
        _ = j * (a : ℤ) - (v.2 * (a : ℤ) - v.1 * (b : ℤ)) * Nat.gcdB a b := by
          dsimp only [j]; ring
        _ = j * (a : ℤ) := by rw [h, zero_mul, sub_zero]
    · calc
        v.2 = v.2 * 1 := (mul_one v.2).symm
        _ = v.2 * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [← hgcd]
        _ = j * (b : ℤ) + (v.2 * (a : ℤ) - v.1 * (b : ℤ)) * Nat.gcdA a b := by
          dsimp only [j]; ring
        _ = j * (b : ℤ) := by rw [h, zero_mul, add_zero]
  · rintro ⟨j, h1, h2⟩
    rw [pointElevation_def, h1, h2]; ring

/-- When `0 < a` and `Nat.Coprime a b`, a lattice point `v` with `0 ≤ v.1` has zero elevation iff
`v = (j * a, j * b)` for some `j : ℕ`. -/
theorem pointElevation_eq_zero_iff_nat_of_coprime {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    {v : ℤ × ℤ} (hv : 0 ≤ v.1) :
    pointElevation a b v = 0 ↔ ∃ j : ℕ, v.1 = (j : ℤ) * a ∧ v.2 = (j : ℤ) * b := by
  rw [pointElevation_eq_zero_iff_of_coprime hcop]
  constructor
  · rintro ⟨j, h1, h2⟩
    have hj0 : 0 ≤ j := by nlinarith [show (0 : ℤ) < a by omega]
    exact ⟨j.toNat, by rw [Int.toNat_of_nonneg hj0, h1], by rw [Int.toNat_of_nonneg hj0, h2]⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨j, h1, h2⟩

/-- When `0 < a + b` and `Nat.Coprime a b`, a lattice point `v` with `0 ≤ v.1` and `0 ≤ v.2` has
zero elevation iff `v = (j * a, j * b)` for some `j : ℕ`. -/
theorem pointElevation_eq_zero_iff_nat_of_nonneg {a b : ℕ} (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) {v : ℤ × ℤ} (hv1 : 0 ≤ v.1) (hv2 : 0 ≤ v.2) :
    pointElevation a b v = 0 ↔ ∃ j : ℕ, v.1 = (j : ℤ) * a ∧ v.2 = (j : ℤ) * b := by
  rw [pointElevation_eq_zero_iff_of_coprime hcop]
  constructor
  · rintro ⟨j, h1, h2⟩
    have hj0 : 0 ≤ j := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have hb : 0 < b := by omega
        nlinarith [show (0 : ℤ) < b by omega]
      · nlinarith [show (0 : ℤ) < a by omega]
    exact ⟨j.toNat, by rw [Int.toNat_of_nonneg hj0, h1], by rw [Int.toNat_of_nonneg hj0, h2]⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨j, h1, h2⟩

/-- Along a lattice path from `(0, 0)` with coprime slope `b / a` (`0 < a + b`), a vertex lies on
the diagonal iff it equals `(j * a, j * b)` for some `j : ℕ`. -/
theorem pointElevation_vertex_eq_zero_iff_of_coprime {a b : ℕ} (hab : 0 < a + b)
    (hcop : Nat.Coprime a b) {E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath (0,
      0) E) (i : ℕ) :
    pointElevation a b (P.vertex i) = 0 ↔
      ∃ j : ℕ, (P.vertex i).1 = (j : ℤ) * a ∧ (P.vertex i).2 = (j : ℤ) * b :=
  pointElevation_eq_zero_iff_nat_of_nonneg hab hcop (P.vertex_le_fst i) (P.vertex_le_snd i)

/-! ### Flaw Indices, Boundary Points, and Subdiagonal Path Predicates -/

private theorem vertex_of_length_le {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E)
    {i : ℕ} (hi : P.steps.length ≤ i) : P.vertex i = E := by
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, List.take_of_length_le hi, P.endPoint_eq]

/-- Finset of vertex indices `i ≤ P.steps.length` strictly above the line `b * x = a * y`. -/
@[expose] def flawIndices (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Finset ℕ :=
  (Finset.range (P.steps.length + 1)).filter fun i ↦ 0 < pointElevation a b (P.vertex i)

/-- Definitional unfolding of `flawIndices`. -/
theorem flawIndices_def (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    flawIndices a b P =
      (Finset.range (P.steps.length + 1)).filter fun i ↦
        0 < pointElevation a b (P.vertex i) := rfl

/-- Membership characterization for `flawIndices`. -/
@[simp, grind =] theorem mem_flawIndices (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (i : ℕ) :
    i ∈ flawIndices a b P ↔ i ≤ P.steps.length ∧ 0 < pointElevation a b (P.vertex i) := by
  simp [flawIndices_def]

/-- Number of vertex flaws along `P` (vertices `i ≤ P.steps.length` with positive elevation). -/
@[expose] def flawCount (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : ℕ :=
  (flawIndices a b P).card

/-- Definitional unfolding of `flawCount`. -/
theorem flawCount_def (a b : ℤ) {E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    flawCount a b P = (flawIndices a b P).card := rfl

/-- When the endpoint satisfies `pointElevation a b E ≤ 0`, every flaw is an interior vertex,
so `flawCount a b P ≤ P.steps.length - 1`. -/
theorem flawCount_le_length_sub_one {a b : ℤ} {E : ℤ × ℤ} (hE : pointElevation a b E ≤ 0)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    flawCount a b P ≤ P.steps.length - 1 := by
  have hsub : flawIndices a b P ⊆ (Finset.range P.steps.length).erase 0 := by
    intro i hi
    rw [mem_flawIndices] at hi
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [P.vertex_zero, pointElevation_zero] at hi
      omega
    have hiL : i ≠ P.steps.length := by
      rintro rfl
      rw [P.vertex_length] at hi
      omega
    exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_range.mpr (by omega)⟩
  calc
    flawCount a b P = (flawIndices a b P).card := flawCount_def a b P
    _ ≤ ((Finset.range P.steps.length).erase 0).card := Finset.card_le_card hsub
    _ ≤ (Finset.range P.steps.length).card - 1 := by
      rcases Nat.eq_zero_or_pos P.steps.length with h0 | hpos
      · simp [h0]
      · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hpos), Finset.card_range]
    _ = P.steps.length - 1 := by rw [Finset.card_range]

/-- Finset of all boundary vertex indices `i ≤ P.steps.length` with `pointElevation = 0`. -/
@[expose] def boundaryIndices (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Finset ℕ :=
  (Finset.range (P.steps.length + 1)).filter fun i ↦ pointElevation a b (P.vertex i) = 0

/-- Definitional unfolding of `boundaryIndices`. -/
theorem boundaryIndices_def (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    boundaryIndices a b P =
      (Finset.range (P.steps.length + 1)).filter fun i ↦
        pointElevation a b (P.vertex i) = 0 := rfl

/-- Membership characterization for `boundaryIndices`. -/
@[simp, grind =] theorem mem_boundaryIndices (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (i : ℕ) :
    i ∈ boundaryIndices a b P ↔ i ≤ P.steps.length ∧ pointElevation a b (P.vertex i) = 0 := by
  simp [boundaryIndices_def]

/-- Number of non-terminal boundary vertices (`0 ≤ i < P.steps.length`) on `b * x = a * y`. -/
@[expose] def nonTermBPCount (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : ℕ :=
  ((Finset.range P.steps.length).filter fun i ↦ pointElevation a b (P.vertex i) = 0).card

/-- Definitional unfolding of `nonTermBPCount`. -/
theorem nonTermBPCount_def (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    nonTermBPCount a b P =
      ((Finset.range P.steps.length).filter fun i ↦
        pointElevation a b (P.vertex i) = 0).card := rfl

/-- Number of interior boundary vertices (`0 < i < P.steps.length`) on `b * x = a * y`. -/
@[expose] def interiorBPCount (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : ℕ :=
  ((Finset.range P.steps.length).filter fun i ↦
    0 < i ∧ pointElevation a b (P.vertex i) = 0).card

/-- Definitional unfolding of `interiorBPCount`. -/
theorem interiorBPCount_def (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    interiorBPCount a b P =
      ((Finset.range P.steps.length).filter fun i ↦
        0 < i ∧ pointElevation a b (P.vertex i) = 0).card := rfl

/-- Every nonempty path has at least one non-terminal boundary point (the origin `i = 0`). -/
theorem nonTermBPCount_pos (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (hL : 0 < P.steps.length) :
    0 < nonTermBPCount a b P := by
  rw [nonTermBPCount_def]
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hL, by rw [P.vertex_zero, pointElevation_zero]⟩⟩

/-- For any nonempty path, `nonTermBPCount` exceeds `interiorBPCount` by `1`. -/
theorem nonTermBPCount_eq_interiorBPCount_add_one (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (hL : 0 < P.steps.length) :
    nonTermBPCount a b P = interiorBPCount a b P + 1 := by
  let S₀ := (Finset.range P.steps.length).filter fun i ↦
    0 < i ∧ pointElevation a b (P.vertex i) = 0
  let S := (Finset.range P.steps.length).filter fun i ↦ pointElevation a b (P.vertex i) = 0
  have hS : S = insert 0 S₀ := by
    ext i
    simp only [S, S₀, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hi, he⟩
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hi, hpos, he⟩
    · rintro (rfl | ⟨hi, _, he⟩)
      · exact ⟨hL, by rw [P.vertex_zero, pointElevation_zero]⟩
      · exact ⟨hi, he⟩
  have h0not : 0 ∉ S₀ := by simp [S₀]
  rw [nonTermBPCount_def, interiorBPCount_def]
  change S.card = S₀.card + 1
  rw [hS, Finset.card_insert_of_notMem h0not]

/-- When `pointElevation a b E = 0`, `(boundaryIndices a b P).card = nonTermBPCount a b P + 1`. -/
theorem card_boundaryIndices_eq_nonTermBPCount_add_one {a b : ℤ} {E : ℤ × ℤ}
    (hE : pointElevation a b E = 0) (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    (boundaryIndices a b P).card = nonTermBPCount a b P + 1 := by
  let S := (Finset.range P.steps.length).filter fun i ↦ pointElevation a b (P.vertex i) = 0
  have hB : boundaryIndices a b P = insert P.steps.length S := by
    ext i
    simp only [mem_boundaryIndices, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, he⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, he⟩
    · rintro (rfl | ⟨hlt, he⟩)
      · exact ⟨le_rfl, by rw [P.vertex_length, hE]⟩
      · exact ⟨hlt.le, he⟩
  have hLnot : P.steps.length ∉ S := by simp [S]
  rw [nonTermBPCount_def]
  change (boundaryIndices a b P).card = S.card + 1
  rw [hB, Finset.card_insert_of_notMem hLnot]

/-- When `Nat.Coprime a b` and `0 < a + b`, every path from `(0, 0)` to `(a, b)` has
`interiorBPCount = 0` and `nonTermBPCount = 1`. -/
theorem interiorBPCount_eq_zero_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (hab : 0 < a + b)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b)) :
    interiorBPCount a b P = 0 := by
  rw [interiorBPCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  rcases hi with ⟨hiL, hi0, he⟩
  have hlen : P.steps.length = a + b := by have := P.length_eq; omega
  have hiv := P.vertex_fst_add_snd hiL.le
  simp only [zero_add] at hiv
  rw [pointElevation_eq_zero_iff_of_coprime hcop] at he
  rcases he with ⟨j, h1, h2⟩
  have hle1 : (P.vertex i).1 ≤ a := P.vertex_fst_le_end i
  have hle2 : (P.vertex i).2 ≤ b := P.vertex_snd_le_end i
  have hj_le : j ≤ 1 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : b = 1 := by simpa using hcop
      subst hb; omega
    · nlinarith [show (0 : ℤ) < a by omega]
  have hj_ge : 0 ≤ j := by
    have h01 : 0 ≤ (P.vertex i).1 := P.vertex_le_fst i
    have h02 : 0 ≤ (P.vertex i).2 := P.vertex_le_snd i
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : b = 1 := by simpa using hcop
      subst hb; omega
    · nlinarith [show (0 : ℤ) < a by omega]
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hj01 with rfl | rfl <;> omega

/-- When `Nat.Coprime a b` and `0 < a + b`, every path from `(0, 0)` to `(a, b)` has
`nonTermBPCount = 1`. -/
theorem nonTermBPCount_eq_one_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (hab : 0 < a + b)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b)) :
    nonTermBPCount a b P = 1 := by
  have hL : 0 < P.steps.length := by have := P.length_eq; omega
  rw [nonTermBPCount_eq_interiorBPCount_add_one a b P hL,
    interiorBPCount_eq_zero_of_coprime hcop hab P]

/-- Predicate that a lattice path stays weakly below the line `b * x = a * y` at every vertex. -/
@[expose] def IsSubdiagonal (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Prop :=
  ∀ i : ℕ, pointElevation a b (P.vertex i) ≤ 0

/-- Definitional unfolding of `IsSubdiagonal`. -/
theorem isSubdiagonal_def (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsSubdiagonal a b P ↔ ∀ i : ℕ, pointElevation a b (P.vertex i) ≤ 0 := Iff.rfl

/-- A path is subdiagonal iff it has `flawCount = 0`. -/
theorem isSubdiagonal_iff_flawCount_eq_zero (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsSubdiagonal a b P ↔ flawCount a b P = 0 := by
  rw [isSubdiagonal_def, flawCount_def, Finset.card_eq_zero, flawIndices_def,
    Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hi
    exact absurd (h i) (not_le_of_gt hi.2)
  · intro h i
    rcases le_or_gt i P.steps.length with hi | hi
    · have hnot := h i
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, not_and, not_lt] at hnot
      exact hnot hi
    · have hL := h P.steps.length
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, not_and, not_lt] at hL
      rw [vertex_of_length_le P hi.le, ← P.vertex_length]
      exact hL le_rfl

/-- Decidability of `IsSubdiagonal` via `flawCount a b P = 0`. -/
instance instDecidableIsSubdiagonal (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Decidable (IsSubdiagonal a b P) :=
  decidable_of_iff (flawCount a b P = 0) (isSubdiagonal_iff_flawCount_eq_zero a b P).symm

/-- When `pointElevation a b E ≤ 0`, `IsSubdiagonal a b P` depends only on indices
`i < P.steps.length`. -/
theorem isSubdiagonal_iff_forall_lt {a b : ℤ} {E : ℤ × ℤ} (hE : pointElevation a b E ≤ 0)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsSubdiagonal a b P ↔ ∀ i < P.steps.length, pointElevation a b (P.vertex i) ≤ 0 := by
  rw [isSubdiagonal_def]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases lt_or_ge i P.steps.length with hlt | hge
  · exact h i hlt
  · rw [vertex_of_length_le P hge]; exact hE

/-- A lattice path from `(0, 0)` is subdiagonal iff every vertex `(x, y)` in `P.vertices`
satisfies `a * y ≤ b * x`. -/
theorem isSubdiagonal_iff_forall_mem_vertices (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsSubdiagonal a b P ↔ ∀ p ∈ P.vertices, a * p.2 ≤ b * p.1 := by
  rw [isSubdiagonal_def]
  constructor
  · intro h p hp
    rcases P.mem_vertices.mp hp with ⟨i, _, rfl⟩
    have hi := h i
    rw [pointElevation_def, sub_nonpos, mul_comm _ a, mul_comm _ b] at hi
    exact hi
  · intro h i
    have hp : P.vertex i ∈ P.vertices := by
      rcases le_or_gt i P.steps.length with hi | hi
      · exact P.mem_vertices.mpr ⟨i, hi, rfl⟩
      · rw [vertex_of_length_le P hi.le]
        exact P.mem_vertices.mpr ⟨P.steps.length, le_rfl, P.vertex_length⟩
    have hle := h (P.vertex i) hp
    rwa [pointElevation_def, sub_nonpos, mul_comm _ a, mul_comm _ b]

/-- Rational-slope formulation of `IsSubdiagonal`: for `a > 0`, `IsSubdiagonal a b P` holds iff
every vertex `(x, y)` of `P` satisfies `y ≤ (b / a) * x` in `ℚ`. -/
theorem isSubdiagonal_iff_rat {a : ℕ} (ha : 0 < a) (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsSubdiagonal a b P ↔
      ∀ p ∈ P.vertices, (p.2 : ℚ) ≤ ((b : ℚ) / (a : ℚ)) * (p.1 : ℚ) := by
  have haQ : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  rw [isSubdiagonal_iff_forall_mem_vertices]
  refine forall₂_congr fun p _ ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ haQ, mul_comm (p.2 : ℚ) (a : ℚ)]
  exact_mod_cast Iff.rfl

/-- East-step height characterization of `IsSubdiagonal`: for `a > 0` and endpoint `(X, Y)`
satisfying `a * Y ≤ b * X`, a path `P` from `(0, 0)` to `(X, Y)` is subdiagonal iff its
`t`-th East-step height lies in `[0, ⌊b * t / a⌋]` for every `t : Fin X`. -/
theorem isSubdiagonal_iff_eastHeight {a b X Y : ℕ} (ha : 0 < a) (hXY : a * Y ≤ b * X)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ))) :
    IsSubdiagonal a b P ↔
      ∀ t : Fin X, 0 ≤ P.eastHeight ⟨t.val, by omega⟩ ∧
        P.eastHeight ⟨t.val, by omega⟩ ≤ ((b * t.val / a : ℕ) : ℤ) := by
  rw [isSubdiagonal_iff_forall_mem_vertices]
  constructor
  · intro hP t
    have hbd := P.eastHeight_bounds ⟨t.val, by omega⟩
    have hyMax : P.yMax (t.val : ℤ) = P.eastHeight ⟨t.val, by omega⟩ := by
      rw [P.yMax_def, dite_eq_left ⟨Nat.cast_nonneg t.val, Nat.cast_lt.mpr t.isLt⟩]; congr 1
    have hmem : ((t.val : ℤ), P.eastHeight ⟨t.val, by omega⟩) ∈ P.vertices := by
      rw [P.mem_vertices_iff]
      exact ⟨Nat.cast_nonneg t.val, Nat.cast_le.mpr t.isLt.le, hyMax ▸ P.yMin_le_yMax _, hyMax.ge⟩
    have hslope : (a : ℤ) * P.eastHeight ⟨t.val, by omega⟩ ≤ (b : ℤ) * (t.val : ℤ) := hP _ hmem
    refine ⟨hbd.1, ?_⟩
    set y : ℕ := (P.eastHeight ⟨t.val, by omega⟩).toNat
    have hy : (y : ℤ) = P.eastHeight ⟨t.val, by omega⟩ := Int.toNat_of_nonneg hbd.1
    rw [← hy] at hslope ⊢
    exact Nat.cast_le.mpr ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact_mod_cast hslope))
  · intro hE p hp
    have hbd := P.mem_vertices_bounds hp
    rcases eq_or_lt_of_le hbd.2.1 with hEq | hLt
    · have hp2 : p.2 ≤ (Y : ℤ) := (by rw [hEq, P.yMax_end] : P.yMax p.1 = Y) ▸ hbd.2.2.2
      dsimp only at hEq; rw [hEq]
      exact (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg a)).trans (by exact_mod_cast hXY)
    · set x : ℕ := p.1.toNat; have hx : (x : ℤ) = p.1 := Int.toNat_of_nonneg hbd.1
      have hyMax : P.yMax p.1 = P.eastHeight ⟨x, by omega⟩ := by
        rw [P.yMax_def, dite_eq_left ⟨hbd.1, hLt⟩]; congr 1; apply Fin.ext; dsimp only; omega
      have hp2 : p.2 ≤ ((b * x / a : ℕ) : ℤ) := (hyMax ▸ hbd.2.2.2).trans (hE ⟨x, by omega⟩).2
      rw [← hx]
      exact (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg a)).trans
        (by exact_mod_cast Nat.mul_div_le (b * x) a)

/-- Canonical bijection between subdiagonal paths from `(0, 0)` to `(a * n, b * n)` (`a > 0`)
and weakly increasing integer tuples `y : Fin (a * n) → ℤ` with `0 ≤ y t ≤ ⌊b * t / a⌋`. -/
@[expose] def subdiagonalEquivMonotone {a : ℕ} (ha : 0 < a) (b n : ℕ) :
    {P : PaperLib.CylindricPartition.LatticePath (0, 0)
        (((a * n : ℕ) : ℤ), ((b * n : ℕ) : ℤ)) // IsSubdiagonal a b P} ≃
      {y : Fin (a * n) → ℤ //
        Monotone y ∧ ∀ t : Fin (a * n), 0 ≤ y t ∧ y t ≤ ((b * t.val / a : ℕ) : ℤ)} where
  toFun P :=
    ⟨fun t ↦ P.val.eastHeight ⟨t.val, by omega⟩,
      fun _ _ ht ↦ P.val.eastHeight_mono (Fin.le_def.mpr ht),
      (isSubdiagonal_iff_eastHeight ha (by rw [mul_left_comm]) P.val).mp P.property⟩
  invFun y :=
    let hx : (0 : ℤ) ≤ ((a * n : ℕ) : ℤ) := Nat.cast_nonneg _
    let hy : (0 : ℤ) ≤ ((b * n : ℕ) : ℤ) := Nat.cast_nonneg _
    let e := PaperLib.CylindricPartition.LatticePath.equivMonotone
      (A := (0, 0)) (E := (((a * n : ℕ) : ℤ), ((b * n : ℕ) : ℤ))) hx hy
    let f : {h : Fin (((a * n : ℕ) : ℤ) - 0).toNat → ℤ //
        Monotone h ∧ ∀ t, (0 : ℤ) ≤ h t ∧ h t ≤ ((b * n : ℕ) : ℤ)} :=
      ⟨fun t ↦ y.val ⟨t.val, by have := t.isLt; omega⟩,
        fun _ _ ht ↦ y.property.1 (Fin.le_def.mpr ht), fun t ↦
          have ht_lt : t.val < a * n := by have := t.isLt; omega
          ⟨(y.property.2 ⟨t.val, ht_lt⟩).1,
            (y.property.2 ⟨t.val, ht_lt⟩).2.trans (Nat.cast_le.mpr
              (Nat.div_le_of_le_mul (by
                rw [mul_left_comm]; exact Nat.mul_le_mul_left b ht_lt.le)))⟩⟩
    ⟨e.symm f, (isSubdiagonal_iff_eastHeight ha (by rw [mul_left_comm]) (e.symm f)).mpr fun t ↦ by
      rw [← PaperLib.CylindricPartition.LatticePath.equivMonotone_apply hx hy (e.symm f),
        Equiv.apply_symm_apply]; exact y.property.2 t⟩
  left_inv P := by
    apply Subtype.ext; dsimp only
    convert Equiv.symm_apply_apply (PaperLib.CylindricPartition.LatticePath.equivMonotone
      (Nat.cast_nonneg (a * n)) (Nat.cast_nonneg (b * n))) P.val using 2
    exact Subtype.ext (funext fun t ↦ (PaperLib.CylindricPartition.LatticePath.equivMonotone_apply
      (Nat.cast_nonneg (a * n)) (Nat.cast_nonneg (b * n)) P.val t).symm)
  right_inv y := by
    apply Subtype.ext; funext t; dsimp only
    rw [← PaperLib.CylindricPartition.LatticePath.equivMonotone_apply
      (Nat.cast_nonneg (a * n)) (Nat.cast_nonneg (b * n)) _ ⟨t.val, by omega⟩,
      Equiv.apply_symm_apply]

/-- Evaluation of `subdiagonalEquivMonotone` on a subdiagonal path. -/
@[grind =] theorem subdiagonalEquivMonotone_apply {a : ℕ} (ha : 0 < a) (b n : ℕ)
    (P : {P : PaperLib.CylindricPartition.LatticePath (0, 0)
        (((a * n : ℕ) : ℤ), ((b * n : ℕ) : ℤ)) // IsSubdiagonal a b P})
    (t : Fin (a * n)) :
    (subdiagonalEquivMonotone ha b n P).val t = P.val.eastHeight ⟨t.val, by omega⟩ := rfl

/-- Predicate that `P` is nonempty and stays strictly below `b * x = a * y` at every interior
vertex `0 < i < P.steps.length`. -/
@[expose] def IsPrimitiveSubdiagonal (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Prop :=
  0 < P.steps.length ∧
    ∀ i : ℕ, 0 < i → i < P.steps.length → pointElevation a b (P.vertex i) < 0

/-- Definitional unfolding of `IsPrimitiveSubdiagonal`. -/
theorem isPrimitiveSubdiagonal_def (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsPrimitiveSubdiagonal a b P ↔
      0 < P.steps.length ∧
        ∀ i : ℕ, 0 < i → i < P.steps.length → pointElevation a b (P.vertex i) < 0 := Iff.rfl

/-- Decidability of `IsPrimitiveSubdiagonal` via bounded quantification over `Finset.range`. -/
instance instDecidableIsPrimitiveSubdiagonal (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    Decidable (IsPrimitiveSubdiagonal a b P) :=
  decidable_of_iff
    (0 < P.steps.length ∧
      ∀ i ∈ Finset.range P.steps.length, 0 < i → pointElevation a b (P.vertex i) < 0)
    (by
      rw [isPrimitiveSubdiagonal_def]
      refine and_congr_right fun _ ↦ ⟨fun h i hi0 hiL ↦ h i (Finset.mem_range.mpr hiL) hi0,
        fun h i hiL hi0 ↦ h i hi0 (Finset.mem_range.mp hiL)⟩)

/-- Every primitive subdiagonal path ending at `pointElevation a b E ≤ 0` is subdiagonal. -/
theorem IsPrimitiveSubdiagonal.isSubdiagonal {a b : ℤ} {E : ℤ × ℤ}
    (hE : pointElevation a b E ≤ 0) {P : PaperLib.CylindricPartition.LatticePath (0, 0) E}
    (hP : IsPrimitiveSubdiagonal a b P) : IsSubdiagonal a b P := by
  rw [isSubdiagonal_iff_forall_lt hE]
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [P.vertex_zero, pointElevation_zero]
  · exact le_of_lt ((isPrimitiveSubdiagonal_def a b P).mp hP |>.2 i hpos hi)

/-- When `pointElevation a b E ≤ 0`, `IsPrimitiveSubdiagonal` is equivalent to being nonempty,
subdiagonal, and having zero interior boundary points. -/
theorem isPrimitiveSubdiagonal_iff_interiorBPCount_eq_zero {a b : ℤ} {E : ℤ × ℤ}
    (hE : pointElevation a b E ≤ 0) (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsPrimitiveSubdiagonal a b P ↔
      0 < P.steps.length ∧ IsSubdiagonal a b P ∧ interiorBPCount a b P = 0 := by
  rw [isPrimitiveSubdiagonal_def, isSubdiagonal_iff_forall_lt hE, interiorBPCount_def,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨hL, hlt⟩
    refine ⟨hL, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [P.vertex_zero, pointElevation_zero]
      · exact le_of_lt (hlt i hpos hi)
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      have := hlt i hi.2.1 hi.1
      omega
  · rintro ⟨hL, hle, h0⟩
    refine ⟨hL, fun i hi0 hiL ↦ ?_⟩
    have hnot := h0 i
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hnot
    have hne : pointElevation a b (P.vertex i) ≠ 0 := hnot hiL hi0
    have hlei := hle i hiL
    omega

/-- When `pointElevation a b E ≤ 0`, `IsPrimitiveSubdiagonal` is equivalent to being nonempty,
subdiagonal, and having `nonTermBPCount = 1`. -/
theorem isPrimitiveSubdiagonal_iff_nonTermBPCount_eq_one {a b : ℤ} {E : ℤ × ℤ}
    (hE : pointElevation a b E ≤ 0) (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    IsPrimitiveSubdiagonal a b P ↔
      0 < P.steps.length ∧ IsSubdiagonal a b P ∧ nonTermBPCount a b P = 1 := by
  rw [isPrimitiveSubdiagonal_iff_interiorBPCount_eq_zero hE]
  constructor
  · rintro ⟨hL, hsub, hint⟩
    rw [nonTermBPCount_eq_interiorBPCount_add_one a b P hL, hint]
    exact ⟨hL, hsub, rfl⟩
  · rintro ⟨hL, hsub, hnt⟩
    rw [nonTermBPCount_eq_interiorBPCount_add_one a b P hL] at hnt
    exact ⟨hL, hsub, by omega⟩

/-- For coprime `a, b` with `0 < a + b`, every subdiagonal path from `(0, 0)` to `(a, b)` is
primitive subdiagonal. -/
theorem isPrimitiveSubdiagonal_iff_isSubdiagonal_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b)
    (hab : 0 < a + b) (P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b)) :
    IsPrimitiveSubdiagonal a b P ↔ IsSubdiagonal a b P := by
  have hE : pointElevation a b (a, b) = 0 := by
    have := pointElevation_endPoint_diag a b 1
    simpa using this
  have hL : 0 < P.steps.length := by have := P.length_eq; omega
  rw [isPrimitiveSubdiagonal_iff_interiorBPCount_eq_zero hE.le,
    interiorBPCount_eq_zero_of_coprime hcop hab P]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hL, h, rfl⟩⟩

/-- Predicate that `P` is nonempty and achieves the maximum possible number `P.steps.length - 1`
of vertex flaws. -/
@[expose] def HasMaxFlaws (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Prop :=
  0 < P.steps.length ∧ flawCount a b P = P.steps.length - 1

/-- Definitional unfolding of `HasMaxFlaws`. -/
theorem hasMaxFlaws_def (a b : ℤ) {E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath (0,
    0) E) :
    HasMaxFlaws a b P ↔ 0 < P.steps.length ∧ flawCount a b P = P.steps.length - 1 := Iff.rfl

/-- Decidability of `HasMaxFlaws`. -/
instance instDecidableHasMaxFlaws (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Decidable (HasMaxFlaws a b P) :=
  decidable_of_iff _ (hasMaxFlaws_def a b P).symm

/-- When `pointElevation a b E ≤ 0`, `HasMaxFlaws a b P` holds iff `P` is nonempty and every
interior vertex has strictly positive elevation. -/
theorem hasMaxFlaws_iff_forall {a b : ℤ} {E : ℤ × ℤ} (hE : pointElevation a b E ≤ 0)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    HasMaxFlaws a b P ↔
      0 < P.steps.length ∧
        ∀ i : ℕ, 0 < i → i < P.steps.length → 0 < pointElevation a b (P.vertex i) := by
  rw [hasMaxFlaws_def]
  refine and_congr_right fun hL ↦ ?_
  let T := (Finset.range P.steps.length).erase 0
  have hsub : flawIndices a b P ⊆ T := by
    intro i hi
    rw [mem_flawIndices] at hi
    have hi0 : i ≠ 0 := by
      rintro rfl; rw [P.vertex_zero, pointElevation_zero] at hi; omega
    have hiL : i ≠ P.steps.length := by
      rintro rfl; rw [P.vertex_length] at hi; omega
    exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_range.mpr (by omega)⟩
  have hTcard : T.card = P.steps.length - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hL), Finset.card_range]
  rw [flawCount_def, ← hTcard]
  constructor
  · intro hcard i hi0 hiL
    have heq : flawIndices a b P = T :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hiT : i ∈ T := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hiL⟩
    rw [← heq, mem_flawIndices] at hiT
    exact hiT.2
  · intro hpos
    have heq : flawIndices a b P = T := by
      refine Finset.Subset.antisymm hsub fun i hi ↦ ?_
      simp only [T, Finset.mem_erase, Finset.mem_range] at hi
      exact (mem_flawIndices a b P i).mpr ⟨hi.2.le, hpos i (Nat.pos_of_ne_zero hi.1) hi.2⟩
    rw [heq]

/-! ### Cyclic Shifts and the Rational-Slope Cycle Lemma -/

/-- Cyclically shifting the step list of `P` by `k` positions preserves endpoints. -/
@[expose] def rotatePath {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E)
    (k : ℕ) : PaperLib.CylindricPartition.LatticePath A E where
  steps := P.steps.rotate k
  endPoint_eq := by
    have hperm := List.rotate_perm P.steps k
    rw [PaperLib.CylindricPartition.endPoint_def, hperm.count_eq, hperm.count_eq,
      ← PaperLib.CylindricPartition.endPoint_def, P.endPoint_eq]

/-- Definitional unfolding of `rotatePath`. -/
theorem rotatePath_def {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E) (k : ℕ) :
    rotatePath P k = ⟨P.steps.rotate k, (rotatePath P k).endPoint_eq⟩ := rfl

/-- Step sequence of `rotatePath P k`. -/
@[simp, grind =] theorem rotatePath_steps {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) (k : ℕ) :
    (rotatePath P k).steps = P.steps.rotate k := rfl

/-- Cyclic shift by `0` is the identity path. -/
@[simp, grind =] theorem rotatePath_zero {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    rotatePath P 0 = P :=
  PaperLib.CylindricPartition.LatticePath.ext (List.rotate_zero P.steps)

/-- Composing cyclic shifts adds shift amounts. -/
@[simp, grind =] theorem rotatePath_rotatePath {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) (k m : ℕ) :
    rotatePath (rotatePath P k) m = rotatePath P (k + m) :=
  PaperLib.CylindricPartition.LatticePath.ext (List.rotate_rotate P.steps k m)

/-- Cyclic shift by `P.steps.length` recovers `P`. -/
@[simp, grind =] theorem rotatePath_length {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    rotatePath P P.steps.length = P :=
  PaperLib.CylindricPartition.LatticePath.ext (List.rotate_length P.steps)

/-- Reducing the cyclic shift index modulo `P.steps.length`. -/
theorem rotatePath_mod {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E) (k : ℕ) :
    rotatePath P (k % P.steps.length) = rotatePath P k :=
  PaperLib.CylindricPartition.LatticePath.ext (List.rotate_mod P.steps k)

/-- Cyclic shift by `k` as a self-equivalence on
`PaperLib.CylindricPartition.LatticePath (0, 0) E`. -/
@[expose] def rotateEquiv (E : ℤ × ℤ) (k : ℕ) :
    PaperLib.CylindricPartition.LatticePath (0, 0) E ≃
      PaperLib.CylindricPartition.LatticePath (0, 0) E where
  toFun P := rotatePath P k
  invFun Q := rotatePath Q ((E.1 + E.2).toNat - k % (E.1 + E.2).toNat)
  left_inv P := by
    apply PaperLib.CylindricPartition.LatticePath.ext
    have hL : P.steps.length = (E.1 + E.2).toNat := by have := P.length_eq; omega
    simp only [rotatePath_steps, List.rotate_rotate, ← hL]
    rcases Nat.eq_zero_or_pos P.steps.length with h0 | hpos
    · rw [List.eq_nil_of_length_eq_zero h0]; simp
    · have hmul : k + (P.steps.length - k % P.steps.length) =
          P.steps.length * (k / P.steps.length + 1) := by
        have hdiv := Nat.div_add_mod k P.steps.length
        have hlt := Nat.mod_lt k hpos
        rw [Nat.mul_succ]; omega
      rw [hmul, List.rotate_length_mul]
  right_inv Q := by
    apply PaperLib.CylindricPartition.LatticePath.ext
    have hL : Q.steps.length = (E.1 + E.2).toNat := by have := Q.length_eq; omega
    simp only [rotatePath_steps, List.rotate_rotate, ← hL]
    rcases Nat.eq_zero_or_pos Q.steps.length with h0 | hpos
    · rw [List.eq_nil_of_length_eq_zero h0]; simp
    · have hmul : (Q.steps.length - k % Q.steps.length) + k =
          Q.steps.length * (k / Q.steps.length + 1) := by
        have hdiv := Nat.div_add_mod k Q.steps.length
        have hlt := Nat.mod_lt k hpos
        rw [Nat.mul_succ]; omega
      rw [hmul, List.rotate_length_mul]

/-- Definitional unfolding of `rotateEquiv`. -/
theorem rotateEquiv_def (E : ℤ × ℤ) (k : ℕ) :
    rotateEquiv E k =
      { toFun := fun P ↦ rotatePath P k
        invFun := fun Q ↦ rotatePath Q ((E.1 + E.2).toNat - k % (E.1 + E.2).toNat)
        left_inv := (rotateEquiv E k).left_inv
        right_inv := (rotateEquiv E k).right_inv } := rfl

/-- Forward evaluation of `rotateEquiv`. -/
@[simp, grind =] theorem rotateEquiv_apply (E : ℤ × ℤ) (k : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    rotateEquiv E k P = rotatePath P k := rfl

/-- Inverse evaluation of `rotateEquiv`. -/
@[simp, grind =] theorem rotateEquiv_symm_apply (E : ℤ × ℤ) (k : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    (rotateEquiv E k).symm Q = rotatePath Q ((E.1 + E.2).toNat - k % (E.1 + E.2).toNat) := rfl

private theorem endPoint_zero_add (A : ℤ × ℤ) (s : List Bool) :
    PaperLib.CylindricPartition.endPoint A s =
      (A.1 + (PaperLib.CylindricPartition.endPoint (0, 0) s).1,
       A.2 + (PaperLib.CylindricPartition.endPoint (0, 0) s).2) := by
  simp only [PaperLib.CylindricPartition.endPoint_def, zero_add]

/-- Exact vertex elevation of the cyclic shift `rotatePath P k` when `pointElevation a b E = 0`:
for `k < P.steps.length` and `j ≤ P.steps.length`,
`pointElevation a b ((rotatePath P k).vertex j) =
  pointElevation a b (P.vertex ((k + j) % P.steps.length)) - pointElevation a b (P.vertex k)`. -/
theorem pointElevation_vertex_rotatePath {a b : ℤ} {E : ℤ × ℤ} (hE : pointElevation a b E = 0)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) {k j : ℕ} (hk : k < P.steps.length)
    (hj : j ≤ P.steps.length) :
    pointElevation a b ((rotatePath P k).vertex j) =
      pointElevation a b (P.vertex ((k + j) % P.steps.length)) -
        pointElevation a b (P.vertex k) := by
  have hrot : (rotatePath P k).steps = P.steps.drop k ++ P.steps.take k := by
    rw [rotatePath_steps, List.rotate_eq_drop_append_take hk.le]
  rcases le_or_gt (k + j) P.steps.length with hkj | hkj
  · have hj_drop : j ≤ (P.steps.drop k).length := by rw [List.length_drop]; omega
    have htake : (rotatePath P k).steps.take j = (P.steps.drop k).take j := by
      rw [hrot, List.take_append_of_le_length hj_drop]
    have hrv : (rotatePath P k).vertex j =
        PaperLib.CylindricPartition.endPoint (0, 0) ((P.steps.drop k).take j) := by
      rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake]
    have htail : P.vertex (k + j) =
        ((P.vertex k).1 + ((rotatePath P k).vertex j).1,
         (P.vertex k).2 + ((rotatePath P k).vertex j).2) := by
      have hv := P.vertex_tail k j
      rw [← hv, PaperLib.CylindricPartition.LatticePath.vertex_def, P.tail_steps, hrv,
        endPoint_zero_add]
    have hpe : pointElevation a b (P.vertex (k + j)) =
        pointElevation a b (P.vertex k) + pointElevation a b ((rotatePath P k).vertex j) := by
      rw [htail, pointElevation_add]
    rcases eq_or_lt_of_le hkj with hEq | hlt
    · have hmod : (k + j) % P.steps.length = 0 := by rw [hEq, Nat.mod_self]
      rw [hmod, P.vertex_zero, pointElevation_zero]
      rw [hEq, P.vertex_length, hE] at hpe
      omega
    · rw [Nat.mod_eq_of_lt hlt]
      omega
  · have hj_drop : (P.steps.drop k).length ≤ j := by rw [List.length_drop]; omega
    have hmin : min (j - (P.steps.drop k).length) k = k + j - P.steps.length := by
      rw [List.length_drop]; omega
    have htake : (rotatePath P k).steps.take j =
        P.steps.drop k ++ P.steps.take (k + j - P.steps.length) := by
      rw [hrot, List.take_append, List.take_of_length_le hj_drop, List.take_take, hmin]
    have htail := (P.tail k).endPoint_eq
    rw [P.tail_steps, endPoint_zero_add] at htail
    have hdrop_elev :
        pointElevation a b (PaperLib.CylindricPartition.endPoint (0, 0) (P.steps.drop k)) =
          -pointElevation a b (P.vertex k) := by
      have h1 := congrArg (pointElevation a b) htail
      rw [hE, pointElevation_add] at h1
      omega
    have hrot_v : (rotatePath P k).vertex j =
        ((PaperLib.CylindricPartition.endPoint (0, 0) (P.steps.drop k)).1 +
            (P.vertex (k + j - P.steps.length)).1,
         (PaperLib.CylindricPartition.endPoint (0, 0) (P.steps.drop k)).2 +
            (P.vertex (k + j - P.steps.length)).2) := by
      rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake,
        PaperLib.CylindricPartition.endPoint_append,
        endPoint_zero_add]
      rfl
    have hmod : (k + j) % P.steps.length = k + j - P.steps.length := by
      rw [Nat.mod_eq_sub_mod hkj.le, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hrot_v, pointElevation_add, hdrop_elev]
    ring

/-- Finset of step indices `k < P.steps.length` at which `P.vertex k` attains the maximum
elevation among all non-terminal vertices. -/
@[expose] def maxElevationIndices (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : Finset ℕ :=
  (Finset.range P.steps.length).filter fun k ↦
    ∀ i < P.steps.length, pointElevation a b (P.vertex i) ≤ pointElevation a b (P.vertex k)

/-- Definitional unfolding of `maxElevationIndices`. -/
theorem maxElevationIndices_def (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    maxElevationIndices a b P =
      (Finset.range P.steps.length).filter fun k ↦
        ∀ i < P.steps.length, pointElevation a b (P.vertex i) ≤
          pointElevation a b (P.vertex k) := rfl

/-- Membership characterization for `maxElevationIndices`. -/
@[simp, grind =] theorem mem_maxElevationIndices (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (k : ℕ) :
    k ∈ maxElevationIndices a b P ↔
      k < P.steps.length ∧
        ∀ i < P.steps.length, pointElevation a b (P.vertex i) ≤
          pointElevation a b (P.vertex k) := by
  simp [maxElevationIndices_def]

/-- Every nonempty lattice path has at least one maximizing index in `maxElevationIndices`. -/
theorem maxElevationIndices_nonempty (a b : ℤ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (hL : 0 < P.steps.length) :
    (maxElevationIndices a b P).Nonempty := by
  obtain ⟨k, hkmem, hkmax⟩ := Finset.exists_max_image (Finset.range P.steps.length)
    (fun i ↦ pointElevation a b (P.vertex i)) ⟨0, Finset.mem_range.mpr hL⟩
  exact ⟨k, (mem_maxElevationIndices a b P k).mpr
    ⟨Finset.mem_range.mp hkmem, fun i hi ↦ hkmax i (Finset.mem_range.mpr hi)⟩⟩

/-- Every two indices in `maxElevationIndices a b P` have equal vertex elevation. -/
theorem pointElevation_eq_of_mem_maxElevationIndices {a b : ℤ} {E : ℤ × ℤ}
    {P : PaperLib.CylindricPartition.LatticePath (0, 0) E} {k₁ k₂ : ℕ}
    (h1 : k₁ ∈ maxElevationIndices a b P) (h2 : k₂ ∈ maxElevationIndices a b P) :
    pointElevation a b (P.vertex k₁) = pointElevation a b (P.vertex k₂) := by
  rw [mem_maxElevationIndices] at h1 h2
  exact le_antisymm (h2.2 k₁ h1.1) (h1.2 k₂ h2.1)

/-- For `k < P.steps.length` and `pointElevation a b E = 0`, `rotatePath P k` is subdiagonal
if and only if `k ∈ maxElevationIndices a b P`. -/
theorem isSubdiagonal_rotatePath_iff {a b : ℤ} {E : ℤ × ℤ} (hE : pointElevation a b E = 0)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) {k : ℕ} (hk : k < P.steps.length) :
    IsSubdiagonal a b (rotatePath P k) ↔ k ∈ maxElevationIndices a b P := by
  have hLpos : 0 < P.steps.length := Nat.zero_lt_of_lt hk
  rw [isSubdiagonal_iff_forall_lt hE.le, mem_maxElevationIndices]
  refine ⟨fun h ↦ ⟨hk, fun i hi ↦ ?_⟩, fun ⟨_, hmax⟩ j hj ↦ ?_⟩
  · let j : ℕ := (P.steps.length + i - k) % P.steps.length
    have hj_lt : j < (rotatePath P k).steps.length := by
      rw [rotatePath_steps, List.length_rotate]
      exact Nat.mod_lt _ hLpos
    have hrot := h j hj_lt
    rw [rotatePath_steps, List.length_rotate] at hj_lt
    rw [pointElevation_vertex_rotatePath hE P hk hj_lt.le] at hrot
    have hmod : (k + j) % P.steps.length = i := by
      dsimp only [j]
      rw [Nat.add_mod_mod, show k + (P.steps.length + i - k) = P.steps.length + i by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    rw [hmod] at hrot
    omega
  · rw [rotatePath_steps, List.length_rotate] at hj
    rw [pointElevation_vertex_rotatePath hE P hk hj.le]
    have hlt : (k + j) % P.steps.length < P.steps.length := Nat.mod_lt _ hLpos
    have := hmax ((k + j) % P.steps.length) hlt
    omega

/-- For `k ∈ maxElevationIndices a b P` and `pointElevation a b E = 0`, the number of
non-terminal boundary points of `rotatePath P k` equals `(maxElevationIndices a b P).card`. -/
theorem nonTermBPCount_rotatePath_of_mem_max {a b : ℤ} {E : ℤ × ℤ}
    (hE : pointElevation a b E = 0) (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) {k : ℕ}
    (hk : k ∈ maxElevationIndices a b P) :
    nonTermBPCount a b (rotatePath P k) = (maxElevationIndices a b P).card := by
  have hk' := (mem_maxElevationIndices a b P k).mp hk
  have hLpos : 0 < P.steps.length := Nat.zero_lt_of_lt hk'.1
  rw [nonTermBPCount_def, rotatePath_steps, List.length_rotate]
  refine Finset.card_bij
    (fun j _ ↦ (k + j) % P.steps.length)
    (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [pointElevation_vertex_rotatePath hE P hk'.1 hj.1.le] at hj
    have hmod_lt : (k + j) % P.steps.length < P.steps.length := Nat.mod_lt _ hLpos
    rw [mem_maxElevationIndices]
    refine ⟨hmod_lt, fun m hm ↦ ?_⟩
    have := hk'.2 m hm
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_or_ge (k + j₁) P.steps.length with h1 | h1 <;>
      rcases lt_or_ge (k + j₂) P.steps.length with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at heq
      omega
  · have hi' := (mem_maxElevationIndices a b P i).mp hi
    let j : ℕ := (P.steps.length + i - k) % P.steps.length
    have hj_lt : j < P.steps.length := Nat.mod_lt _ hLpos
    have hmod : (k + j) % P.steps.length = i := by
      dsimp only [j]
      rw [Nat.add_mod_mod, show k + (P.steps.length + i - k) = P.steps.length + i by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hi'.1]
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩, hmod⟩
    rw [pointElevation_vertex_rotatePath hE P hk'.1 hj_lt.le, hmod]
    have hEq := pointElevation_eq_of_mem_maxElevationIndices hi hk
    omega

/-- **Rational-slope cycle lemma**: for all `a b g : ℕ` with `0 < g` and `0 < a + b`, weighting
each subdiagonal path from `(0, 0)` to `(g * a, g * b)` by `(nonTermBPCount a b P)⁻¹` sums to
`((g * (a + b)).choose (g * a) : ℚ) / (g * (a + b) : ℚ)`. -/
theorem sum_inv_nonTermBPCount_subdiagonal (a b g : ℕ) (hg : 0 < g) (hab : 0 < a + b) :
    ∑ P ∈ (Finset.univ :
        Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (g * a, g * b))).filter
        (fun P ↦ IsSubdiagonal a b P),
        (nonTermBPCount a b P : ℚ)⁻¹ =
      ((g * (a + b)).choose (g * a) : ℚ) / (g * (a + b) : ℚ) := by
  let L : ℕ := g * (a + b)
  have hL_pos : 0 < L := Nat.mul_pos hg hab
  have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL_pos)
  let E : ℤ × ℤ := (g * a, g * b)
  have hE : pointElevation a b E = 0 := pointElevation_endPoint_diag a b g
  have hPL (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : P.steps.length = L := by
    have hlen := P.length_eq
    have hmul : ((g : ℤ) * a - 0) + ((g : ℤ) * b - 0) = (L : ℤ) := by
      dsimp only [L]; push_cast; ring
    rw [hmul, Int.toNat_natCast] at hlen
    exact hlen
  let lhs : ℚ :=
    ∑ P ∈ (Finset.univ : Finset (PaperLib.CylindricPartition.LatticePath (0, 0) E)).filter
        (fun P ↦ IsSubdiagonal a b P),
      (nonTermBPCount a b P : ℚ)⁻¹
  let dbl : ℚ :=
    ∑ k ∈ Finset.range L, ∑ P : PaperLib.CylindricPartition.LatticePath (0, 0) E,
      if IsSubdiagonal a b (rotatePath P k) then (nonTermBPCount a b (rotatePath P k) : ℚ)⁻¹
      else 0
  have hdbl_left : dbl = (L : ℚ) * lhs := by
    have hconst : ∀ k ∈ Finset.range L,
        ∑ P : PaperLib.CylindricPartition.LatticePath (0, 0) E,
          (if IsSubdiagonal a b (rotatePath P k) then
            (nonTermBPCount a b (rotatePath P k) : ℚ)⁻¹ else 0) = lhs := by
      intro k _
      have heq := Fintype.sum_equiv (rotateEquiv E k)
        (fun P ↦ if IsSubdiagonal a b (rotatePath P k) then
          (nonTermBPCount a b (rotatePath P k) : ℚ)⁻¹ else 0)
        (fun Q ↦ if IsSubdiagonal a b Q then (nonTermBPCount a b Q : ℚ)⁻¹ else 0)
        (fun P ↦ rfl)
      rw [heq, ← Finset.sum_filter]
    rw [show dbl = ∑ k ∈ Finset.range L, lhs from Finset.sum_congr rfl hconst,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdbl_right : dbl = ((L.choose (g * a)) : ℚ) := by
    dsimp only [dbl]
    rw [Finset.sum_comm]
    have hinner : ∀ P : PaperLib.CylindricPartition.LatticePath (0, 0) E,
        ∑ k ∈ Finset.range L,
          (if IsSubdiagonal a b (rotatePath P k) then
            (nonTermBPCount a b (rotatePath P k) : ℚ)⁻¹ else 0) = 1 := by
      intro P
      have hM_sub : maxElevationIndices a b P ⊆ Finset.range L := by
        intro k hk
        rw [mem_maxElevationIndices] at hk
        exact Finset.mem_range.mpr (by rw [← hPL P]; exact hk.1)
      have hcongr : ∀ k ∈ Finset.range L,
          (if IsSubdiagonal a b (rotatePath P k) then
            (nonTermBPCount a b (rotatePath P k) : ℚ)⁻¹ else 0) =
          (if k ∈ maxElevationIndices a b P then
            ((maxElevationIndices a b P).card : ℚ)⁻¹ else 0) := by
        intro k hk
        have hkL : k < P.steps.length := by rw [hPL P]; exact Finset.mem_range.mp hk
        by_cases hmem : k ∈ maxElevationIndices a b P
        · have hsub := (isSubdiagonal_rotatePath_iff hE P hkL).mpr hmem
          simp only [hsub, hmem, ↓reduceIte, nonTermBPCount_rotatePath_of_mem_max hE P hmem]
        · have hnot : ¬ IsSubdiagonal a b (rotatePath P k) := by
            rwa [isSubdiagonal_rotatePath_iff hE P hkL]
          simp only [hnot, hmem, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hM_sub, Finset.sum_const,
        nsmul_eq_mul]
      have hne : (maxElevationIndices a b P).Nonempty :=
        maxElevationIndices_nonempty a b P (by rw [hPL P]; exact hL_pos)
      have hc0 : ((maxElevationIndices a b P).card : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hne.card_pos)
      exact mul_inv_cancel₀ hc0
    rw [Finset.sum_congr rfl fun P _ ↦ hinner P, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    have hEcast : E = (((g * a : ℕ) : ℤ), ((g * b : ℕ) : ℤ)) := by
      dsimp only [E]; push_cast; rfl
    let eE : PaperLib.CylindricPartition.LatticePath (0, 0) E ≃
        PaperLib.CylindricPartition.LatticePath (0, 0) ((g * a : ℕ), (g * b : ℕ)) :=
      { toFun := fun P ↦ ⟨P.steps, by rw [← hEcast]; exact P.endPoint_eq⟩
        invFun := fun P ↦ ⟨P.steps, by rw [hEcast]; exact P.endPoint_eq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eE, card_latticePath_eq_choose (g * a) (g * b),
      show g * a + g * b = L by dsimp only [L]; ring]
  have hmain : lhs = (L.choose (g * a) : ℚ) / (L : ℚ) := by
    rw [eq_div_iff hL_ne, mul_comm, ← hdbl_left, hdbl_right]
  have hLcast : ((g : ℚ) * ((a : ℚ) + (b : ℚ))) = (L : ℚ) := by
    dsimp only [L]; push_cast; rfl
  dsimp only [lhs] at hmain
  rw [← hLcast] at hmain
  exact hmain

/-- Coprime rational Catalan count over `ℚ`: for `Nat.Coprime a b` and `0 < a + b`, the number
of subdiagonal paths from `(0, 0)` to `(a, b)` equals `((a + b).choose a : ℚ) / (a + b : ℚ)`. -/
theorem card_subdiagonal_coprime_rat {a b : ℕ} (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    ((Finset.univ.filter fun P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b) ↦
        IsSubdiagonal a b P).card : ℚ) =
      ((a + b).choose a : ℚ) / (a + b : ℚ) := by
  have h1 := sum_inv_nonTermBPCount_subdiagonal a b 1 Nat.zero_lt_one hab
  have hE1 : ((1 : ℤ) * a, (1 : ℤ) * b) = ((a : ℤ), (b : ℤ)) := by simp
  let e1 : PaperLib.CylindricPartition.LatticePath (0, 0) ((1 : ℕ) * a, (1 : ℕ) * b) ≃
      PaperLib.CylindricPartition.LatticePath (0, 0) (a, b) :=
    { toFun := fun P ↦ ⟨P.steps, by simpa [one_mul] using P.endPoint_eq⟩
      invFun := fun P ↦ ⟨P.steps, by simpa [one_mul] using P.endPoint_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum :
      ∑ P ∈ (Finset.univ :
          Finset (PaperLib.CylindricPartition.LatticePath (0, 0) ((1 : ℕ) * a, (1 : ℕ) * b))).filter
          (fun P ↦ IsSubdiagonal a b P),
          (nonTermBPCount a b P : ℚ)⁻¹ =
        ∑ P ∈ (Finset.univ :
            Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (a, b))).filter
            (fun P ↦ IsSubdiagonal a b P),
            (nonTermBPCount a b P : ℚ)⁻¹ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv e1 _ _ fun P ↦ rfl
  rw [hsum] at h1
  have hterm : ∀ P ∈ (Finset.univ : Finset (PaperLib.CylindricPartition.LatticePath (0, 0) (a,
    b))).filter
      (fun P ↦ IsSubdiagonal a b P), (nonTermBPCount a b P : ℚ)⁻¹ = 1 := by
    intro P _
    rw [nonTermBPCount_eq_one_of_coprime hcop hab P]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  simpa [one_mul] using h1

/-- Divisibility of the binomial coefficient: whenever `Nat.Coprime a b` and `0 < a + b`,
`a + b ∣ (a + b).choose a`. -/
theorem dvd_choose_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    a + b ∣ (a + b).choose a := by
  let c : ℕ := (Finset.univ.filter fun P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b) ↦
    IsSubdiagonal a b P).card
  have hq : (c : ℚ) = ((a + b).choose a : ℚ) / (a + b : ℚ) :=
    card_subdiagonal_coprime_rat hcop hab
  have hne : (a : ℚ) + (b : ℚ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hab
  have hmulq : (c : ℚ) * ((a : ℚ) + (b : ℚ)) = ((a + b).choose a : ℚ) :=
    (eq_div_iff hne).mp hq
  rw [mul_comm] at hmulq
  exact ⟨c, by exact_mod_cast hmulq.symm⟩

/-- Rational Catalan formula in `ℕ`: for `Nat.Coprime a b` and `0 < a + b`,
`Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b) // IsSubdiagonal a b P} =
  (a + b).choose a / (a + b)`. -/
theorem card_subdiagonal_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (hab : 0 < a + b) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (a,
      b) // IsSubdiagonal a b P} =
      (a + b).choose a / (a + b) := by
  rw [Fintype.card_subtype]
  have hq := card_subdiagonal_coprime_rat hcop hab
  have hne : (a : ℚ) + (b : ℚ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hab
  have hmulq :
      ((Finset.univ.filter fun P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b) ↦
          IsSubdiagonal a b P).card : ℚ) * ((a : ℚ) + (b : ℚ)) =
        ((a + b).choose a : ℚ) := (eq_div_iff hne).mp hq
  have hmul :
      (Finset.univ.filter fun P : PaperLib.CylindricPartition.LatticePath (0, 0) (a, b) ↦
          IsSubdiagonal a b P).card * (a + b) =
        (a + b).choose a := by exact_mod_cast hmulq
  exact Nat.eq_div_of_mul_eq_left (Nat.pos_iff_ne_zero.mp hab) hmul

/-- There is a unique subdiagonal path from `(0, 0)` to `(0, 0)`. -/
theorem card_subdiagonal_zero (a b : ℤ) :
    Fintype.card {P : PaperLib.CylindricPartition.LatticePath (0, 0) (0, 0) //
        IsSubdiagonal a b P} = 1 := by
  rw [Fintype.card_eq_one_iff]
  let P0 : PaperLib.CylindricPartition.LatticePath (0, 0) (0, 0) :=
    PaperLib.CylindricPartition.LatticePath.nilPath (0, 0)
  refine ⟨⟨P0, fun i ↦ ?_⟩,
    fun Q ↦ Subtype.ext (PaperLib.CylindricPartition.LatticePath.eq_nilPath Q.val)⟩
  simp [P0, PaperLib.CylindricPartition.LatticePath.vertex_def,
    PaperLib.CylindricPartition.endPoint_def]

end Combinatorics
