/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Axiomatic Distance and Similarity Measures on Atanassov Intuitionistic Fuzzy Sets

This module develops axiomatic distance measures, similarity measures, and bounded metrics on
Atanassov intuitionistic fuzzy sets `IntuitionisticFuzzy.AIFS U`, proved unconditionally under
standard Lean axioms:

1. **Axiomatic predicates** (`IsAIFSDistance`, `IsAIFSSimilarity`, `IsBoundedMetric`): Dengfeng–
   Chuntian distance axioms, Hung–Yang similarity axioms, and `[0, 1]`-bounded metrics on `AIFS U`,
   each equipped with `_iff` unfolding characterizations and accessor lemmas.
2. **Complement duality** (`isAIFSSimilarity_one_sub_iff`, `isAIFSDistance_one_sub_iff`): exact
   bijection between AIFS distance measures and AIFS similarity measures via `S = 1 - D`.
3. **Normalized Hamming witness** (`hammingDist`, `hammingSim`): over any finite nonempty universe
   `U`, the normalized Hamming distance is simultaneously an AIFS distance measure and a bounded
   metric, and `1 - hammingDist` is an AIFS similarity measure.
4. **Independence of metricity and inclusion monotonicity**: on `Fin 2`, there exists a bounded
   metric that fails AIFS inclusion monotonicity (`exists_isBoundedMetric_not_isAIFSDistance`),
   and an AIFS distance measure (the squared Hamming distance) that fails the triangle inequality
   (`exists_isAIFSDistance_not_isBoundedMetric`).

## Main definitions

* `IntuitionisticFuzzy.IsAIFSDistance`: Dengfeng–Chuntian axiomatic predicate for an AIFS distance
  measure `AIFS U → AIFS U → ℝ`.
* `IntuitionisticFuzzy.IsAIFSSimilarity`: Hung–Yang axiomatic predicate for an AIFS similarity
  measure `AIFS U → AIFS U → ℝ`.
* `IntuitionisticFuzzy.IsBoundedMetric`: `[0, 1]`-bounded metric predicate on `AIFS U`.
* `IntuitionisticFuzzy.hammingDist`, `IntuitionisticFuzzy.hammingSim`: normalized Hamming AIFS
  distance and complement-dual similarity over a finite universe `U`.

## Main results

* `IntuitionisticFuzzy.isAIFSDistance_iff`, `IntuitionisticFuzzy.IsAIFSDistance.nonneg`,
  `IntuitionisticFuzzy.IsAIFSDistance.le_one`, `IntuitionisticFuzzy.IsAIFSDistance.eq_zero_iff`,
  `IntuitionisticFuzzy.IsAIFSDistance.self`, `IntuitionisticFuzzy.IsAIFSDistance.symm`,
  `IntuitionisticFuzzy.IsAIFSDistance.mono_left`,
  `IntuitionisticFuzzy.IsAIFSDistance.mono_right`: unfolding and accessor API for `IsAIFSDistance`.
* `IntuitionisticFuzzy.isAIFSSimilarity_iff`, `IntuitionisticFuzzy.IsAIFSSimilarity.nonneg`,
  `IntuitionisticFuzzy.IsAIFSSimilarity.le_one`,
  `IntuitionisticFuzzy.IsAIFSSimilarity.eq_one_iff`, `IntuitionisticFuzzy.IsAIFSSimilarity.self`,
  `IntuitionisticFuzzy.IsAIFSSimilarity.symm`, `IntuitionisticFuzzy.IsAIFSSimilarity.anti_right`,
  `IntuitionisticFuzzy.IsAIFSSimilarity.anti_left`: unfolding and accessor API for
  `IsAIFSSimilarity`.
* `IntuitionisticFuzzy.isBoundedMetric_iff`, `IntuitionisticFuzzy.IsBoundedMetric.nonneg`,
  `IntuitionisticFuzzy.IsBoundedMetric.le_one`, `IntuitionisticFuzzy.IsBoundedMetric.eq_zero_iff`,
  `IntuitionisticFuzzy.IsBoundedMetric.self`, `IntuitionisticFuzzy.IsBoundedMetric.symm`,
  `IntuitionisticFuzzy.IsBoundedMetric.triangle`: unfolding and accessor API for `IsBoundedMetric`.
* `IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff`,
  `IntuitionisticFuzzy.isAIFSDistance_one_sub_iff`: complement duality `S = 1 - D`.
* `IntuitionisticFuzzy.hammingDist_def`, `IntuitionisticFuzzy.hammingSim_def`,
  `IntuitionisticFuzzy.isAIFSDistance_hammingDist`,
  `IntuitionisticFuzzy.isBoundedMetric_hammingDist`,
  `IntuitionisticFuzzy.isAIFSSimilarity_hammingSim`: normalized Hamming distance and similarity
  properties.
* `IntuitionisticFuzzy.exists_isBoundedMetric_not_isAIFSDistance`,
  `IntuitionisticFuzzy.exists_isAIFSDistance_not_isBoundedMetric`: separation witnesses on `Fin 2`.

## References

* K. T. Atanassov, *Intuitionistic fuzzy sets* (1986), Fuzzy Sets and Systems 20(1), 87–96,
  doi:10.1016/S0165-0114(86)80034-3.
* K. T. Atanassov, *Intuitionistic Fuzzy Sets: Theory and Applications* (1999), Studies in
  Fuzziness and Soft Computing 35, Physica-Verlag, Heidelberg, ISBN 978-3-7908-1228-2.
* E. Szmidt and J. Kacprzyk, *Distances between intuitionistic fuzzy sets* (2000), Fuzzy Sets and
  Systems 114(3), 505–518.
* D. Li and C. Cheng (Dengfeng–Chuntian), *New similarity measures of intuitionistic fuzzy sets and
  application to pattern recognitions* (2002), Pattern Recognition Letters 23(1–3), 221–225.
* W.-L. Hung and M.-S. Yang, *Similarity measures of intuitionistic fuzzy sets based on Hausdorff
  distance* (2004), Pattern Recognition Letters 25(14), 1603–1611.
* Q. M. Danish Lohani, Ashutosh Tiwari, Mohd Shoaib Khan, *Spatial Metric Space for Pattern
  Recognition Problems*, arXiv:2312.12020 (2023) (source licensed under CC0 1.0).

## Tags

intuitionistic fuzzy set, distance measure, similarity measure, bounded metric, Hamming distance
-/

public section

namespace IntuitionisticFuzzy

variable {U : Type*}

/-- Dengfeng–Chuntian axiomatic predicate for an AIFS distance measure
`D : AIFS U → AIFS U → ℝ`: `[0, 1]`-valuedness, identity of indiscernibles, symmetry, and
compatibility with the Atanassov inclusion order. -/
@[expose] def IsAIFSDistance (D : AIFS U → AIFS U → ℝ) : Prop :=
  (∀ A B, 0 ≤ D A B ∧ D A B ≤ 1) ∧
  (∀ A B, D A B = 0 ↔ A = B) ∧
  (∀ A B, D A B = D B A) ∧
  (∀ A B C, A ≤ B → B ≤ C → D A B ≤ D A C ∧ D B C ≤ D A C)

/-- Unfolding characterization of `IsAIFSDistance`. -/
lemma isAIFSDistance_iff {D : AIFS U → AIFS U → ℝ} :
    IsAIFSDistance D ↔
      (∀ A B, 0 ≤ D A B ∧ D A B ≤ 1) ∧
      (∀ A B, D A B = 0 ↔ A = B) ∧
      (∀ A B, D A B = D B A) ∧
      (∀ A B C, A ≤ B → B ≤ C → D A B ≤ D A C ∧ D B C ≤ D A C) := Iff.rfl

namespace IsAIFSDistance

variable {D : AIFS U → AIFS U → ℝ}

/-- An AIFS distance measure is nonnegative. -/
theorem nonneg (hD : IsAIFSDistance D) (A B : AIFS U) : 0 ≤ D A B := (hD.1 A B).1

/-- An AIFS distance measure is bounded above by `1`. -/
theorem le_one (hD : IsAIFSDistance D) (A B : AIFS U) : D A B ≤ 1 := (hD.1 A B).2

/-- An AIFS distance measure vanishes if and only if its arguments coincide. -/
theorem eq_zero_iff (hD : IsAIFSDistance D) (A B : AIFS U) : D A B = 0 ↔ A = B := hD.2.1 A B

/-- An AIFS distance measure vanishes on the diagonal. -/
theorem self (hD : IsAIFSDistance D) (A : AIFS U) : D A A = 0 := (hD.eq_zero_iff A A).mpr rfl

/-- An AIFS distance measure is symmetric. -/
theorem symm (hD : IsAIFSDistance D) (A B : AIFS U) : D A B = D B A := hD.2.2.1 A B

/-- Left inclusion monotonicity: `A ≤ B ≤ C` implies `D A B ≤ D A C`. -/
theorem mono_left (hD : IsAIFSDistance D) {A B C : AIFS U} (hAB : A ≤ B) (hBC : B ≤ C) :
    D A B ≤ D A C := (hD.2.2.2 A B C hAB hBC).1

/-- Right inclusion monotonicity: `A ≤ B ≤ C` implies `D B C ≤ D A C`. -/
theorem mono_right (hD : IsAIFSDistance D) {A B C : AIFS U} (hAB : A ≤ B) (hBC : B ≤ C) :
    D B C ≤ D A C := (hD.2.2.2 A B C hAB hBC).2

end IsAIFSDistance

/-- Hung–Yang axiomatic predicate for an AIFS similarity measure
`S : AIFS U → AIFS U → ℝ`: `[0, 1]`-valuedness, unit value exclusively on the diagonal, symmetry,
and inclusion antitonicity along chains `A ≤ B ≤ C`. -/
@[expose] def IsAIFSSimilarity (S : AIFS U → AIFS U → ℝ) : Prop :=
  (∀ A B, 0 ≤ S A B ∧ S A B ≤ 1) ∧
  (∀ A B, S A B = 1 ↔ A = B) ∧
  (∀ A B, S A B = S B A) ∧
  (∀ A B C, A ≤ B → B ≤ C → S A C ≤ S A B ∧ S A C ≤ S B C)

/-- Unfolding characterization of `IsAIFSSimilarity`. -/
lemma isAIFSSimilarity_iff {S : AIFS U → AIFS U → ℝ} :
    IsAIFSSimilarity S ↔
      (∀ A B, 0 ≤ S A B ∧ S A B ≤ 1) ∧
      (∀ A B, S A B = 1 ↔ A = B) ∧
      (∀ A B, S A B = S B A) ∧
      (∀ A B C, A ≤ B → B ≤ C → S A C ≤ S A B ∧ S A C ≤ S B C) := Iff.rfl

namespace IsAIFSSimilarity

variable {S : AIFS U → AIFS U → ℝ}

/-- An AIFS similarity measure is nonnegative. -/
theorem nonneg (hS : IsAIFSSimilarity S) (A B : AIFS U) : 0 ≤ S A B := (hS.1 A B).1

/-- An AIFS similarity measure is bounded above by `1`. -/
theorem le_one (hS : IsAIFSSimilarity S) (A B : AIFS U) : S A B ≤ 1 := (hS.1 A B).2

/-- An AIFS similarity measure equals `1` if and only if its arguments coincide. -/
theorem eq_one_iff (hS : IsAIFSSimilarity S) (A B : AIFS U) : S A B = 1 ↔ A = B := hS.2.1 A B

/-- An AIFS similarity measure equals `1` on the diagonal. -/
theorem self (hS : IsAIFSSimilarity S) (A : AIFS U) : S A A = 1 := (hS.eq_one_iff A A).mpr rfl

/-- An AIFS similarity measure is symmetric. -/
theorem symm (hS : IsAIFSSimilarity S) (A B : AIFS U) : S A B = S B A := hS.2.2.1 A B

/-- Right inclusion antitonicity: `A ≤ B ≤ C` implies `S A C ≤ S A B`. -/
theorem anti_right (hS : IsAIFSSimilarity S) {A B C : AIFS U} (hAB : A ≤ B) (hBC : B ≤ C) :
    S A C ≤ S A B := (hS.2.2.2 A B C hAB hBC).1

/-- Left inclusion antitonicity: `A ≤ B ≤ C` implies `S A C ≤ S B C`. -/
theorem anti_left (hS : IsAIFSSimilarity S) {A B C : AIFS U} (hAB : A ≤ B) (hBC : B ≤ C) :
    S A C ≤ S B C := (hS.2.2.2 A B C hAB hBC).2

end IsAIFSSimilarity

/-- Predicate asserting that `D : AIFS U → AIFS U → ℝ` is a `[0, 1]`-bounded metric on `AIFS U`:
`[0, 1]`-valuedness, identity of indiscernibles, symmetry, and the triangle inequality. -/
@[expose] def IsBoundedMetric (D : AIFS U → AIFS U → ℝ) : Prop :=
  (∀ A B, 0 ≤ D A B ∧ D A B ≤ 1) ∧
  (∀ A B, D A B = 0 ↔ A = B) ∧
  (∀ A B, D A B = D B A) ∧
  (∀ A B C, D A C ≤ D A B + D B C)

/-- Unfolding characterization of `IsBoundedMetric`. -/
lemma isBoundedMetric_iff {D : AIFS U → AIFS U → ℝ} :
    IsBoundedMetric D ↔
      (∀ A B, 0 ≤ D A B ∧ D A B ≤ 1) ∧
      (∀ A B, D A B = 0 ↔ A = B) ∧
      (∀ A B, D A B = D B A) ∧
      (∀ A B C, D A C ≤ D A B + D B C) := Iff.rfl

namespace IsBoundedMetric

variable {D : AIFS U → AIFS U → ℝ}

/-- A bounded metric on `AIFS U` is nonnegative. -/
theorem nonneg (hD : IsBoundedMetric D) (A B : AIFS U) : 0 ≤ D A B := (hD.1 A B).1

/-- A bounded metric on `AIFS U` is bounded above by `1`. -/
theorem le_one (hD : IsBoundedMetric D) (A B : AIFS U) : D A B ≤ 1 := (hD.1 A B).2

/-- A bounded metric on `AIFS U` vanishes if and only if its arguments coincide. -/
theorem eq_zero_iff (hD : IsBoundedMetric D) (A B : AIFS U) : D A B = 0 ↔ A = B := hD.2.1 A B

/-- A bounded metric on `AIFS U` vanishes on the diagonal. -/
theorem self (hD : IsBoundedMetric D) (A : AIFS U) : D A A = 0 := (hD.eq_zero_iff A A).mpr rfl

/-- A bounded metric on `AIFS U` is symmetric. -/
theorem symm (hD : IsBoundedMetric D) (A B : AIFS U) : D A B = D B A := hD.2.2.1 A B

/-- Triangle inequality for a bounded metric on `AIFS U`. -/
theorem triangle (hD : IsBoundedMetric D) (A B C : AIFS U) : D A C ≤ D A B + D B C :=
  hD.2.2.2 A B C

end IsBoundedMetric

/-- Complement duality: `1 - D` is an AIFS similarity measure if and only if `D` is an AIFS
distance measure. -/
theorem isAIFSSimilarity_one_sub_iff {D : AIFS U → AIFS U → ℝ} :
    IsAIFSSimilarity (fun A B ↦ 1 - D A B) ↔ IsAIFSDistance D := by
  simp only [isAIFSSimilarity_iff, isAIFSDistance_iff]
  constructor <;> rintro ⟨h_bnd, h_diag, h_symm, h_mono⟩ <;>
    refine ⟨fun A B ↦ ?_, fun A B ↦ ?_, fun A B ↦ ?_, fun A B C hAB hBC ↦ ?_⟩
  · exact ⟨by linarith [(h_bnd A B).2], by linarith [(h_bnd A B).1]⟩
  · rw [← h_diag A B]
    constructor <;> intro h <;> linarith
  · linarith [h_symm A B]
  · exact ⟨by linarith [(h_mono A B C hAB hBC).1], by linarith [(h_mono A B C hAB hBC).2]⟩
  · exact ⟨by linarith [(h_bnd A B).2], by linarith [(h_bnd A B).1]⟩
  · rw [← h_diag A B]
    constructor <;> intro h <;> linarith
  · linarith [h_symm A B]
  · exact ⟨by linarith [(h_mono A B C hAB hBC).1], by linarith [(h_mono A B C hAB hBC).2]⟩

/-- Complement duality: `1 - S` is an AIFS distance measure if and only if `S` is an AIFS
similarity measure. -/
theorem isAIFSDistance_one_sub_iff {S : AIFS U → AIFS U → ℝ} :
    IsAIFSDistance (fun A B ↦ 1 - S A B) ↔ IsAIFSSimilarity S := by
  have h : (fun A B ↦ 1 - (1 - S A B)) = S := by
    funext A B
    ring
  rw [← isAIFSSimilarity_one_sub_iff, h]

/-- The normalized Hamming distance between two AIFSs over a finite universe `U`:
`D_H(A, B) = (1 / (2 |U|)) ∑ u, (|μ_A(u) - μ_B(u)| + |ν_A(u) - ν_B(u)|)` for `0 < |U|` (and `0`
when `U` is empty). -/
@[expose] noncomputable def hammingDist [Fintype U] (A B : AIFS U) : ℝ :=
  if Fintype.card U = 0 then 0
  else (∑ u : U, (|A.mem u - B.mem u| + |A.nonMem u - B.nonMem u|)) / (2 * (Fintype.card U : ℝ))

/-- Definitional unfolding of `hammingDist` on a nonempty finite universe `U`. -/
lemma hammingDist_def [Fintype U] [Nonempty U] (A B : AIFS U) :
    hammingDist A B =
      (∑ u : U, (|A.mem u - B.mem u| + |A.nonMem u - B.nonMem u|)) /
        (2 * (Fintype.card U : ℝ)) := by
  simp [hammingDist, Fintype.card_ne_zero]

/-- The normalized Hamming similarity between two AIFSs over a finite universe `U`, defined by
complement duality `S_H(A, B) = 1 - D_H(A, B)`. -/
@[expose] noncomputable def hammingSim [Fintype U] (A B : AIFS U) : ℝ := 1 - hammingDist A B

/-- Definitional unfolding of `hammingSim`. -/
lemma hammingSim_def [Fintype U] (A B : AIFS U) :
    hammingSim A B = 1 - hammingDist A B := rfl

private lemma two_mul_card_pos [Fintype U] [Nonempty U] :
    (0 : ℝ) < 2 * (Fintype.card U : ℝ) := by
  have hc : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith

private lemma abs_sub_le_one_of_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sub_le_of_le_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    |a - b| ≤ |a - c| ∧ |b - c| ≤ |a - c| := by
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  exact ⟨by linarith, by linarith⟩

private lemma hammingDist_bounds [Fintype U] [Nonempty U] (A B : AIFS U) :
    0 ≤ hammingDist A B ∧ hammingDist A B ≤ 1 := by
  rw [hammingDist_def]
  have hden : (0 : ℝ) < 2 * (Fintype.card U : ℝ) := two_mul_card_pos
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      hden.le
  · rw [div_le_one hden]
    have hle : ∑ u : U, (|A.mem u - B.mem u| + |A.nonMem u - B.nonMem u|) ≤
        ∑ _u : U, (2 : ℝ) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hm := abs_sub_le_one_of_Icc
        (A.mem_nonneg u) (A.mem_le_one u) (B.mem_nonneg u) (B.mem_le_one u)
      have hn := abs_sub_le_one_of_Icc
        (A.nonMem_nonneg u) (A.nonMem_le_one u) (B.nonMem_nonneg u) (B.nonMem_le_one u)
      linarith
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hle

private lemma hammingDist_eq_zero_iff [Fintype U] [Nonempty U] (A B : AIFS U) :
    hammingDist A B = 0 ↔ A = B := by
  rw [hammingDist_def]
  have hden : (0 : ℝ) < 2 * (Fintype.card U : ℝ) := two_mul_card_pos
  rw [div_eq_zero_iff]
  constructor
  · rintro (hsum | h0)
    · rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))] at hsum
      ext u
      · have hpair := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp
          (hsum u (Finset.mem_univ u))
        exact sub_eq_zero.mp (abs_eq_zero.mp hpair.1)
      · have hpair := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp
          (hsum u (Finset.mem_univ u))
        exact sub_eq_zero.mp (abs_eq_zero.mp hpair.2)
    · linarith
  · rintro rfl
    left
    simp

private lemma hammingDist_symm [Fintype U] [Nonempty U] (A B : AIFS U) :
    hammingDist A B = hammingDist B A := by
  simp only [hammingDist_def, abs_sub_comm]

/-- Over a finite nonempty universe `U`, the normalized Hamming distance `hammingDist` is an AIFS
distance measure. -/
theorem isAIFSDistance_hammingDist [Fintype U] [Nonempty U] :
    IsAIFSDistance (hammingDist (U := U)) := by
  refine ⟨hammingDist_bounds, hammingDist_eq_zero_iff, hammingDist_symm, ?_⟩
  intro A B C hAB hBC
  have hden : (0 : ℝ) < 2 * (Fintype.card U : ℝ) := two_mul_card_pos
  simp only [hammingDist_def]
  constructor <;> apply div_le_div_of_nonneg_right _ hden.le <;>
    refine Finset.sum_le_sum fun u _ ↦ ?_
  · have hm := abs_sub_le_of_le_of_le (hAB u).1 (hBC u).1
    have hn := abs_sub_le_of_le_of_le (hBC u).2 (hAB u).2
    rw [abs_sub_comm (C.nonMem u) (B.nonMem u), abs_sub_comm (C.nonMem u) (A.nonMem u),
      abs_sub_comm (B.nonMem u) (A.nonMem u)] at hn
    linarith [hm.1, hn.2]
  · have hm := abs_sub_le_of_le_of_le (hAB u).1 (hBC u).1
    have hn := abs_sub_le_of_le_of_le (hBC u).2 (hAB u).2
    rw [abs_sub_comm (C.nonMem u) (B.nonMem u), abs_sub_comm (C.nonMem u) (A.nonMem u),
      abs_sub_comm (B.nonMem u) (A.nonMem u)] at hn
    linarith [hm.2, hn.1]

/-- Over a finite nonempty universe `U`, the normalized Hamming distance `hammingDist` is a
bounded metric on `AIFS U`. -/
theorem isBoundedMetric_hammingDist [Fintype U] [Nonempty U] :
    IsBoundedMetric (hammingDist (U := U)) := by
  refine ⟨hammingDist_bounds, hammingDist_eq_zero_iff, hammingDist_symm, ?_⟩
  intro A B C
  have hden : (0 : ℝ) < 2 * (Fintype.card U : ℝ) := two_mul_card_pos
  simp only [hammingDist_def]
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hden.le
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have htri_mem := abs_sub_le (A.mem u) (B.mem u) (C.mem u)
  have htri_nonMem := abs_sub_le (A.nonMem u) (B.nonMem u) (C.nonMem u)
  linarith

/-- Over a finite nonempty universe `U`, the normalized Hamming similarity `hammingSim` is an AIFS
similarity measure. -/
theorem isAIFSSimilarity_hammingSim [Fintype U] [Nonempty U] :
    IsAIFSSimilarity (hammingSim (U := U)) :=
  isAIFSSimilarity_one_sub_iff.mpr isAIFSDistance_hammingDist

private noncomputable def diffMetric (A B : AIFS (Fin 2)) : ℝ :=
  (|A.mem 0 - B.mem 0| + |A.nonMem 0 - B.nonMem 0| +
    |(A.mem 1 - A.mem 0) - (B.mem 1 - B.mem 0)| +
    |(A.nonMem 1 - A.nonMem 0) - (B.nonMem 1 - B.nonMem 0)|) / 8

private lemma isBoundedMetric_diffMetric : IsBoundedMetric diffMetric := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B
    simp only [diffMetric]
    constructor
    · positivity
    · have h0m := abs_sub_le_one_of_Icc
        (A.mem_nonneg 0) (A.mem_le_one 0) (B.mem_nonneg 0) (B.mem_le_one 0)
      have h0n := abs_sub_le_one_of_Icc
        (A.nonMem_nonneg 0) (A.nonMem_le_one 0) (B.nonMem_nonneg 0) (B.nonMem_le_one 0)
      have h1m := abs_sub_le_one_of_Icc
        (A.mem_nonneg 1) (A.mem_le_one 1) (B.mem_nonneg 1) (B.mem_le_one 1)
      have h1n := abs_sub_le_one_of_Icc
        (A.nonMem_nonneg 1) (A.nonMem_le_one 1) (B.nonMem_nonneg 1) (B.nonMem_le_one 1)
      have hd_m : |(A.mem 1 - A.mem 0) - (B.mem 1 - B.mem 0)| ≤ 2 := by
        calc |(A.mem 1 - A.mem 0) - (B.mem 1 - B.mem 0)|
            = |(A.mem 1 - B.mem 1) - (A.mem 0 - B.mem 0)| := by ring_nf
          _ ≤ |A.mem 1 - B.mem 1| + |A.mem 0 - B.mem 0| := abs_sub _ _
          _ ≤ 2 := by linarith
      have hd_n : |(A.nonMem 1 - A.nonMem 0) - (B.nonMem 1 - B.nonMem 0)| ≤ 2 := by
        calc |(A.nonMem 1 - A.nonMem 0) - (B.nonMem 1 - B.nonMem 0)|
            = |(A.nonMem 1 - B.nonMem 1) - (A.nonMem 0 - B.nonMem 0)| := by ring_nf
          _ ≤ |A.nonMem 1 - B.nonMem 1| + |A.nonMem 0 - B.nonMem 0| := abs_sub _ _
          _ ≤ 2 := by linarith
      linarith
  · intro A B
    simp only [diffMetric]
    constructor
    · intro h
      have hsum : |A.mem 0 - B.mem 0| + |A.nonMem 0 - B.nonMem 0| +
          |(A.mem 1 - A.mem 0) - (B.mem 1 - B.mem 0)| +
          |(A.nonMem 1 - A.nonMem 0) - (B.nonMem 1 - B.nonMem 0)| = 0 := by linarith
      have h123 := (add_eq_zero_iff_of_nonneg (by positivity) (abs_nonneg _)).mp hsum
      have h12 := (add_eq_zero_iff_of_nonneg (by positivity) (abs_nonneg _)).mp h123.1
      have h1 := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp h12.1
      have h0m : A.mem 0 = B.mem 0 := sub_eq_zero.mp (abs_eq_zero.mp h1.1)
      have h0n : A.nonMem 0 = B.nonMem 0 := sub_eq_zero.mp (abs_eq_zero.mp h1.2)
      have h1m' : (A.mem 1 - A.mem 0) - (B.mem 1 - B.mem 0) = 0 := abs_eq_zero.mp h12.2
      have h1n' : (A.nonMem 1 - A.nonMem 0) - (B.nonMem 1 - B.nonMem 0) = 0 :=
        abs_eq_zero.mp h123.2
      have h1m : A.mem 1 = B.mem 1 := by linarith
      have h1n : A.nonMem 1 = B.nonMem 1 := by linarith
      ext u
      · fin_cases u
        · exact h0m
        · exact h1m
      · fin_cases u
        · exact h0n
        · exact h1n
    · rintro rfl
      simp
  · intro A B
    simp only [diffMetric, abs_sub_comm]
  · intro A B C
    simp only [diffMetric]
    have h0m := abs_sub_le (A.mem 0) (B.mem 0) (C.mem 0)
    have h0n := abs_sub_le (A.nonMem 0) (B.nonMem 0) (C.nonMem 0)
    have h1m := abs_sub_le (A.mem 1 - A.mem 0) (B.mem 1 - B.mem 0) (C.mem 1 - C.mem 0)
    have h1n := abs_sub_le (A.nonMem 1 - A.nonMem 0) (B.nonMem 1 - B.nonMem 0)
      (C.nonMem 1 - C.nonMem 0)
    linarith

/-- On `Fin 2`, there exists a bounded metric on `AIFS (Fin 2)` that fails the Dengfeng–Chuntian
inclusion-monotonicity axiom. -/
theorem exists_isBoundedMetric_not_isAIFSDistance :
    ∃ D : AIFS (Fin 2) → AIFS (Fin 2) → ℝ, IsBoundedMetric D ∧ ¬ IsAIFSDistance D := by
  refine ⟨diffMetric, isBoundedMetric_diffMetric, fun hdist ↦ ?_⟩
  let A : AIFS (Fin 2) :=
    { mem := fun _ ↦ 0
      nonMem := fun _ ↦ 0
      mem_nonneg := fun _ ↦ le_refl 0
      nonMem_nonneg := fun _ ↦ le_refl 0
      mem_add_nonMem_le_one := fun _ ↦ by norm_num }
  let B : AIFS (Fin 2) :=
    { mem := fun u ↦ if u = 0 then 1 else 0
      nonMem := fun _ ↦ 0
      mem_nonneg := fun u ↦ by split_ifs <;> norm_num
      nonMem_nonneg := fun _ ↦ le_refl 0
      mem_add_nonMem_le_one := fun u ↦ by split_ifs <;> norm_num }
  let C : AIFS (Fin 2) :=
    { mem := fun _ ↦ 1
      nonMem := fun _ ↦ 0
      mem_nonneg := fun _ ↦ zero_le_one
      nonMem_nonneg := fun _ ↦ le_refl 0
      mem_add_nonMem_le_one := fun _ ↦ by norm_num }
  have hAB : A ≤ B := by
    intro u
    fin_cases u <;> simp [A, B]
  have hBC : B ≤ C := by
    intro u
    fin_cases u <;> simp [B, C]
  have hmono := hdist.mono_left hAB hBC
  have hvalAB : diffMetric A B = 1 / 4 := by
    simp only [diffMetric, A, B]
    norm_num
  have hvalAC : diffMetric A C = 1 / 8 := by
    simp only [diffMetric, A, C]
    norm_num
  linarith

/-- On `Fin 2`, there exists an AIFS distance measure (namely `hammingDist ^ 2`) that fails the
triangle inequality and is therefore not a bounded metric. -/
theorem exists_isAIFSDistance_not_isBoundedMetric :
    ∃ D : AIFS (Fin 2) → AIFS (Fin 2) → ℝ, IsAIFSDistance D ∧ ¬ IsBoundedMetric D := by
  let D : AIFS (Fin 2) → AIFS (Fin 2) → ℝ := fun A B ↦ (hammingDist A B) ^ 2
  have hH : IsAIFSDistance (hammingDist (U := Fin 2)) := isAIFSDistance_hammingDist
  have hD : IsAIFSDistance D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A B
      have h0 := hH.nonneg A B
      have h1 := hH.le_one A B
      exact ⟨sq_nonneg _, by nlinarith⟩
    · intro A B
      simp only [D, sq_eq_zero_iff, hH.eq_zero_iff A B]
    · intro A B
      simp only [D, hH.symm A B]
    · intro A B C hAB hBC
      have h_mono_left := hH.mono_left hAB hBC
      have h_mono_right := hH.mono_right hAB hBC
      have h_nonneg_AB := hH.nonneg A B
      have h_nonneg_BC := hH.nonneg B C
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨D, hD, fun hmet ↦ ?_⟩
  let A : AIFS (Fin 2) := ⊥
  let B : AIFS (Fin 2) :=
    { mem := fun _ ↦ 1 / 2
      nonMem := fun _ ↦ 1 / 2
      mem_nonneg := fun _ ↦ by norm_num
      nonMem_nonneg := fun _ ↦ by norm_num
      mem_add_nonMem_le_one := fun _ ↦ by norm_num }
  let C : AIFS (Fin 2) := ⊤
  have htri := hmet.triangle A B C
  have hAC : hammingDist A C = 1 := by
    rw [hammingDist_def, Fin.sum_univ_two]
    simp only [A, C, AIFS.bot_mem, AIFS.bot_nonMem, AIFS.top_mem, AIFS.top_nonMem,
      Fintype.card_fin]
    norm_num
  have hAB : hammingDist A B = 1 / 2 := by
    rw [hammingDist_def, Fin.sum_univ_two]
    simp only [A, B, AIFS.bot_mem, AIFS.bot_nonMem, Fintype.card_fin]
    norm_num
  have hBC : hammingDist B C = 1 / 2 := by
    rw [hammingDist_def, Fin.sum_univ_two]
    simp only [B, C, AIFS.top_mem, AIFS.top_nonMem, Fintype.card_fin]
    norm_num
  have h1 : D A C = 1 := by simp only [D, hAC]; norm_num
  have h2 : D A B = 1 / 4 := by simp only [D, hAB]; norm_num
  have h3 : D B C = 1 / 4 := by simp only [D, hBC]; norm_num
  linarith

end IntuitionisticFuzzy
