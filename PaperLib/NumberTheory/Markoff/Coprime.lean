/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import TauCeti.NumberTheory.Markoff.Coprime
public import TauCeti.NumberTheory.Markoff.Tree

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Markoff Numbers, Pairwise Coprimality, Quadratic Obstructions, and Frobenius's Conjecture

This module builds directly on `TauCeti.NumberTheory.Markoff.{Basic,Coprime,Descent,Tree}` to
develop the fundamental theory of Markoff numbers and positive Markoff triples, pairwise
coprimality, singular vs. non-singular triples, quadratic residue obstructions, ordered
characterizations, infinitude, small-bound classifications, and the canonical formulation (under
standard Lean axioms) of Frobenius's Markoff uniqueness conjecture.

Every declaration in this module uses only standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- **Markoff numbers and descent**: `PaperLib.NumberTheory.Markoff.IsMarkoffNumber`,
  `PaperLib.NumberTheory.Markoff.markoffNumbers`, `isMarkoffNumber_iff_exists_sup'`,
  `isMarkoffNumber_iff_exists_ordered`, `isMarkoffNumber_iff_exists_ordered_nat`,
  `infinite_markoffNumbers`, concrete positive witnesses (`1`, `2`, `5`, `13`, `29`, `34`), and
  negative witnesses (`≤ 0`, `3`, `4`, `6`, `7`, `11`).
- **Pairwise coprimality**: `isCoprime_of_mem_positiveMarkoffTriples`,
  `not_three_dvd_of_mem_positiveMarkoffTriples`, `not_three_dvd_of_isMarkoffNumber`,
  `isCoprime_three_of_mem_positiveMarkoffTriples`, and `isCoprime_markoffVieta_self`.
- **Singular vs. non-singular triples**: `IsSingularMarkoffTriple`,
  `forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples`, `isSingularMarkoffTriple_iff_eq`,
  `forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples`, `isSingularMarkoffTriple_tfae`,
  `injective_of_mem_positiveMarkoffTriples_of_not_isSingular`, and
  `existsUnique_max_gt_two_of_not_isSingular`.
- **Quadratic residue obstruction**: `exists_modEq_and_dvd_sq_add_one`,
  `IsMarkoffNumber.exists_dvd_sq_add_one`, `IsMarkoffNumber.isSquare_neg_one_zmod`,
  `IsMarkoffNumber.mod_four_eq_one_of_prime_dvd`, `IsMarkoffNumber.exists_eq_sq_add_sq`,
  `IsMarkoffNumber.not_four_dvd`, `IsMarkoffNumber.mod_four_ne_three`, and
  `IsMarkoffNumber.mod_four_eq_one_or_two`.
- **Frobenius's Markoff uniqueness conjecture**: `MarkoffUniquenessAt`,
  `MarkoffUniquenessConjecture`, `markoffUniquenessAt_iff_ordered`,
  `markoffUniquenessAt_iff_subsingleton`, `markoffUniquenessAt_iff_perm`,
  `markoffUniquenessConjecture_iff_ordered`, `markoffUniquenessConjecture_iff_existsUnique`,
  `markoffUniquenessConjecture_iff_exists_perm`, `ordered_markoff_eq_of_le_six`,
  `markoffUniquenessAt_of_le_five`, unconditional base cases (`1`, `2`, `5`, `13`, `29`), and
  positivity/maximality sharpness witnesses (`exists_markoffSet_distinct_same_max`,
  `exists_positiveMarkoffTriples_mem_not_perm`).

## References

* Boris Springborn, *The worst approximable rational numbers*, arXiv:2209.15542 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.Markoff

open Finset TauCeti

/-! ### 1. Markoff numbers and descent to maximal coordinates -/

/-- An integer `q` is a *Markoff number* if it appears as a coordinate of some positive Markoff
triple `x ∈ positiveMarkoffTriples`. -/
@[expose] def IsMarkoffNumber (q : ℤ) : Prop :=
  ∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q

/-- Definitional equality for `PaperLib.NumberTheory.Markoff.IsMarkoffNumber`. -/
lemma isMarkoffNumber_def (q : ℤ) :
    IsMarkoffNumber q = (∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q) :=
  rfl

/-- Unfolding characterization of `PaperLib.NumberTheory.Markoff.IsMarkoffNumber`. -/
theorem isMarkoffNumber_iff {q : ℤ} :
    IsMarkoffNumber q ↔ ∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q :=
  Iff.rfl

/-- The set `PaperLib.NumberTheory.Markoff.markoffNumbers` of all Markoff numbers. -/
@[expose] def markoffNumbers : Set ℤ :=
  {c | IsMarkoffNumber c}

/-- Definitional equality for `PaperLib.NumberTheory.Markoff.markoffNumbers`. -/
lemma markoffNumbers_def : markoffNumbers = {c | IsMarkoffNumber c} :=
  rfl

/-- Membership characterization for `PaperLib.NumberTheory.Markoff.markoffNumbers`. -/
@[simp, grind =]
theorem mem_markoffNumbers_iff {c : ℤ} : c ∈ markoffNumbers ↔ IsMarkoffNumber c :=
  Iff.rfl

/-- Every coordinate of a positive Markoff triple is a Markoff number. -/
theorem isMarkoffNumber_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : IsMarkoffNumber (x i) :=
  ⟨x, hx, i, rfl⟩

/-- Every Markoff number is strictly positive. -/
theorem IsMarkoffNumber.pos {q : ℤ} (hq : IsMarkoffNumber q) : 0 < q := by
  obtain ⟨x, hx, i, rfl⟩ := hq
  exact (mem_positiveMarkoffTriples.mp hx).2 i

/-- Every Markoff number is at least `1`. -/
theorem IsMarkoffNumber.one_le {q : ℤ} (hq : IsMarkoffNumber q) : 1 ≤ q :=
  hq.pos

/-- Every Markoff number is nonzero. -/
theorem IsMarkoffNumber.ne_zero {q : ℤ} (hq : IsMarkoffNumber q) : q ≠ 0 :=
  hq.pos.ne'

/-- No nonpositive integer is a Markoff number. -/
theorem not_isMarkoffNumber_of_nonpos {q : ℤ} (hq : q ≤ 0) : ¬ IsMarkoffNumber q :=
  fun h ↦ hq.not_gt h.pos

/-- `0` is not a Markoff number. -/
theorem not_isMarkoffNumber_zero : ¬ IsMarkoffNumber 0 :=
  not_isMarkoffNumber_of_nonpos le_rfl

/-- By `S₃`-symmetry of `positiveMarkoffTriples`, any Markoff number `q` can be placed at any
chosen coordinate index `i : Fin 3`. -/
theorem IsMarkoffNumber.exists_mem_positiveMarkoffTriples_at {q : ℤ} (hq : IsMarkoffNumber q)
    (i : Fin 3) : ∃ x ∈ positiveMarkoffTriples, x i = q := by
  obtain ⟨y, hy, j, rfl⟩ := hq
  refine ⟨y ∘ Equiv.swap i j, comp_perm_mem_positiveMarkoffTriples_iff.mpr hy, ?_⟩
  simp

/-- Every Markoff number `q` occurs as the middle coordinate (and largest coordinate) of some
positive Markoff triple. -/
theorem IsMarkoffNumber.exists_mem_positiveMarkoffTriples_max {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ x ∈ positiveMarkoffTriples, x 1 = q ∧ ∀ i, x i ≤ q := by
  obtain ⟨y, hy, hy1⟩ := hq.exists_mem_positiveMarkoffTriples_at 1
  have hdesc : ∀ (n : ℕ) (z : Fin 3 → ℤ), z ∈ positiveMarkoffTriples → z 1 = q →
      (∑ k, z k).toNat = n → ∃ x ∈ positiveMarkoffTriples, x 1 = q ∧ ∀ i, x i ≤ q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz hz1 hn
      by_cases hmax : ∀ i, z i ≤ q
      · exact ⟨z, hz, hz1, hmax⟩
      · obtain ⟨j, hjmax⟩ := Finite.exists_max z
        have hj_gt : q < z j := by
          push Not at hmax
          obtain ⟨i, hi⟩ := hmax
          exact hi.trans_le (hjmax i)
        have hj_ne1 : j ≠ 1 := fun h ↦ hj_gt.ne' (by simpa [h] using hz1)
        have hzne1 : z ≠ 1 := fun h ↦ by
          have hzj := congrFun h j
          have hz1' := congrFun h 1
          simp only [Pi.one_apply] at hzj hz1'
          omega
        have hlt := markoffVieta_apply_self_lt hz hjmax hzne1
        have hz' := markoffVieta_mem_positiveMarkoffTriples hz j
        have hz'1 : markoffVieta j z 1 = q := by
          rw [markoffVieta_apply_of_ne hj_ne1.symm, hz1]
        have hsum_z_pos : 0 < ∑ k, z k :=
          Finset.sum_pos (fun k _ ↦ (mem_positiveMarkoffTriples.mp hz).2 k) ⟨0, by simp⟩
        have hsum_pos : 0 < ∑ k, markoffVieta j z k :=
          Finset.sum_pos (fun k _ ↦ (mem_positiveMarkoffTriples.mp hz').2 k) ⟨0, by simp⟩
        have hsum_lt : (∑ k, markoffVieta j z k).toNat < n := by
          rw [← hn, sum_markoffVieta]
          omega
        exact ih _ hsum_lt _ hz' hz'1 rfl
  exact hdesc _ y hy hy1 rfl

/-- Every Markoff number `c` appears as a largest coordinate of some positive Markoff triple. -/
theorem IsMarkoffNumber.exists_positiveMarkoffTriple_forall_le {c : ℤ} (hc : IsMarkoffNumber c) :
    ∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c ∧ ∀ j, x j ≤ c := by
  obtain ⟨x, hx, hx1, hmax⟩ := hc.exists_mem_positiveMarkoffTriples_max
  exact ⟨x, hx, 1, hx1, hmax⟩

/-- An integer `c` is a Markoff number if and only if it is the largest coordinate of some
positive Markoff triple. -/
theorem isMarkoffNumber_iff_exists_sup' {c : ℤ} :
    IsMarkoffNumber c ↔ ∃ x ∈ positiveMarkoffTriples, univ.sup' univ_nonempty x = c := by
  constructor
  · intro hc
    obtain ⟨x, hx, i, hi, hle⟩ := hc.exists_positiveMarkoffTriple_forall_le
    exact ⟨x, hx, le_antisymm (sup'_le _ _ fun j _ ↦ hle j) (hi ▸ le_sup' x (mem_univ i))⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty x
    exact ⟨x, hx, i, hi.symm⟩

/-- Every Markoff number `q` belongs to an ordered positive Markoff triple `0 < a ≤ b ≤ q` with
`a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q`. -/
theorem IsMarkoffNumber.exists_ordered_triple {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ a b : ℤ, 0 < a ∧ a ≤ b ∧ b ≤ q ∧ a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q := by
  obtain ⟨x, hx, hx1, hmax⟩ := hq.exists_mem_positiveMarkoffTriples_max
  obtain ⟨hxset, hpos⟩ := mem_positiveMarkoffTriples.mp hx
  rw [mem_markoffSet] at hxset
  refine ⟨min (x 0) (x 2), max (x 0) (x 2), lt_min (hpos 0) (hpos 2), min_le_max,
    max_le (hmax 0) (hmax 2), ?_⟩
  rcases le_total (x 0) (x 2) with h02 | h20
  · rw [min_eq_left h02, max_eq_right h02, ← hx1]
    linear_combination hxset
  · rw [min_eq_right h20, max_eq_left h20, ← hx1]
    linear_combination hxset

/-- An integer `c` is a Markoff number if and only if there exist integers `0 < a ≤ b ≤ c` solving
`a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkoffNumber_iff_exists_ordered {c : ℤ} :
    IsMarkoffNumber c ↔
      ∃ a b : ℤ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by
  constructor
  · exact IsMarkoffNumber.exists_ordered_triple
  · rintro ⟨a, b, ha, hab, hbc, heq⟩
    refine ⟨![a, b, c], mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by simpa using heq), fun j ↦ by
        fin_cases j <;> simp <;> omega⟩, 2, by simp⟩

/-- A natural number `c` is a Markoff number if and only if there exist natural numbers
`0 < a ≤ b ≤ c` solving `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkoffNumber_iff_exists_ordered_nat {c : ℕ} :
    IsMarkoffNumber (c : ℤ) ↔
      ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by
  rw [isMarkoffNumber_iff_exists_ordered]
  constructor
  · rintro ⟨a, b, ha, hab, hbc, heq⟩
    obtain ⟨a₀, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
    obtain ⟨b₀, rfl⟩ := Int.eq_ofNat_of_zero_le (ha.trans_le hab).le
    exact ⟨a₀, b₀, by exact_mod_cast ha, by exact_mod_cast hab, by exact_mod_cast hbc,
      by exact_mod_cast heq⟩
  · rintro ⟨a, b, ha, hab, hbc, heq⟩
    exact ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hab, by exact_mod_cast hbc,
      by exact_mod_cast heq⟩

/-- Every Markoff number is strictly bounded above by another Markoff number (via Vieta ascent away
from a largest coordinate). In particular, the set of Markoff numbers is infinite. -/
theorem infinite_markoffNumbers : markoffNumbers.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  have hnext : ∀ c ∈ markoffNumbers, ∃ c' ∈ markoffNumbers, c < c' := by
    intro c hc
    have hcm : IsMarkoffNumber c := mem_markoffNumbers_iff.mp hc
    obtain ⟨x, hx, i, rfl, hle⟩ := hcm.exists_positiveMarkoffTriple_forall_le
    have hij : i + 1 ≠ i := by fin_cases i <;> decide
    have hlt := sup'_lt_sup'_markoffVieta (mem_positiveMarkoffTriples.mp hx).2 hle hij
    have hy : markoffVieta (i + 1) x ∈ positiveMarkoffTriples :=
      markoffVieta_mem_positiveMarkoffTriples hx (i + 1)
    have hsup_le : x i ≤ univ.sup' univ_nonempty x := le_sup' x (mem_univ i)
    refine ⟨univ.sup' univ_nonempty (markoffVieta (i + 1) x), ?_, hsup_le.trans_lt hlt⟩
    exact mem_markoffNumbers_iff.mpr (isMarkoffNumber_iff_exists_sup'.mpr ⟨_, hy, rfl⟩)
  have h1 : (1 : ℤ) ∈ markoffNumbers := ⟨1, one_mem_positiveMarkoffTriples, 0, rfl⟩
  have hchain : ∀ n : ℕ, ∃ c ∈ markoffNumbers, (n : ℤ) ≤ c := by
    intro n
    induction n with
    | zero => exact ⟨1, h1, by omega⟩
    | succ n ih =>
      obtain ⟨c₀, hc₀, hnc⟩ := ih
      obtain ⟨c₁, hc₁, hlt₁⟩ := hnext c₀ hc₀
      exact ⟨c₁, hc₁, by omega⟩
  obtain ⟨c₀, hc₀, hMc⟩ := hchain (M.toNat + 1)
  have := hM hc₀
  omega

/-- Helper proving membership of an explicit triple obtained from `(1, 1, 1)` by Vieta moves. -/
private lemma foldr_eq_mem_positiveMarkoffTriples {l : List (Fin 3)} {x : Fin 3 → ℤ}
    (h : l.foldr markoffVieta (1 : Fin 3 → ℤ) = x) : x ∈ positiveMarkoffTriples :=
  h ▸ foldr_markoffVieta_mem_positiveMarkoffTriples l

/-- The triple `![1, 1, 2]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_one_two :
    (![1, 1, 2] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [2]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- The triple `![1, 5, 2]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_five_two :
    (![1, 5, 2] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [1, 2]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- The triple `![1, 5, 13]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_five_thirteen :
    (![1, 5, 13] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [2, 1, 2]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- The triple `![2, 5, 29]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_two_five_twenty_nine :
    (![2, 5, 29] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [2, 1, 0]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- `1` is a Markoff number. -/
theorem isMarkoffNumber_one : IsMarkoffNumber 1 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples one_mem_positiveMarkoffTriples 0

/-- `2` is a Markoff number. -/
theorem isMarkoffNumber_two : IsMarkoffNumber 2 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_one_one_two 2

/-- `5` is a Markoff number. -/
theorem isMarkoffNumber_five : IsMarkoffNumber 5 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_one_five_two 1

/-- `13` is a Markoff number. -/
theorem isMarkoffNumber_thirteen : IsMarkoffNumber 13 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_one_five_thirteen 2

/-- `29` is a Markoff number. -/
theorem isMarkoffNumber_twenty_nine : IsMarkoffNumber 29 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_two_five_twenty_nine 2

/-- `34` is a Markoff number, via `(1, 13, 34)`. -/
theorem isMarkoffNumber_thirty_four : IsMarkoffNumber 34 :=
  isMarkoffNumber_iff_exists_ordered.mpr
    ⟨1, 13, by omega, by omega, by omega, by norm_num⟩

/-! ### 2. Pairwise coprimality of positive Markoff triples -/

/-- Any two distinct coordinates of a positive Markoff triple are coprime in `ℤ`. -/
theorem isCoprime_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) {i j : Fin 3} (hij : i ≠ j) :
    IsCoprime (x i) (x j) :=
  pairwise_isCoprime_of_mem_positiveMarkoffTriples hx hij

/-- No coordinate of a positive Markoff triple is divisible by `3`. -/
theorem not_three_dvd_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : ¬ (3 : ℤ) ∣ x i := by
  intro h3
  have hmul : (3 : ℤ) ∣ x (i + 1) ^ 2 + x (i + 2) ^ 2 := by
    rw [← markoffVieta_apply_self_mul_self (mem_positiveMarkoffTriples.mp hx).1 i]
    exact dvd_mul_of_dvd_right h3 _
  have hcast : ((x (i + 1) ^ 2 + x (i + 2) ^ 2 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hmul
  push_cast at hcast
  have hz3 : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 := by decide
  have hdiv1 : (3 : ℤ) ∣ x (i + 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x (i + 1)) 3).mp (hz3 _ _ hcast)
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  have hunit : IsUnit (3 : ℤ) :=
    (isCoprime_of_mem_positiveMarkoffTriples hx hne).isUnit_of_dvd' h3 hdiv1
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

/-- No Markoff number is divisible by `3`. -/
theorem not_three_dvd_of_isMarkoffNumber {q : ℤ} (hq : IsMarkoffNumber q) : ¬ (3 : ℤ) ∣ q := by
  obtain ⟨x, hx, i, rfl⟩ := hq
  exact not_three_dvd_of_mem_positiveMarkoffTriples hx i

/-- Every coordinate of a positive Markoff triple is coprime to `3`. -/
theorem isCoprime_three_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : IsCoprime (3 : ℤ) (x i) :=
  (Int.prime_iff_natAbs_prime (k := (3 : ℤ)).mpr Nat.prime_three).coprime_iff_not_dvd.mpr
    (not_three_dvd_of_mem_positiveMarkoffTriples hx i)

/-- Under a Vieta move on a positive Markoff triple, the new `i`-th coordinate
`markoffVieta i x i` is coprime to the old `i`-th coordinate `x i`. -/
theorem isCoprime_markoffVieta_self {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples)
    (i : Fin 3) : IsCoprime (markoffVieta i x i) (x i) := by
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have hc3 : IsCoprime (3 : ℤ) (x i) := isCoprime_three_of_mem_positiveMarkoffTriples hx i
  have hc1 : IsCoprime (x (i + 1)) (x i) := isCoprime_of_mem_positiveMarkoffTriples hx h1
  have hc2 : IsCoprime (x (i + 2)) (x i) := isCoprime_of_mem_positiveMarkoffTriples hx h2
  have hprod : IsCoprime (3 * x (i + 1) * x (i + 2)) (x i) := (hc3.mul_left hc1).mul_left hc2
  have hsub : markoffVieta i x i = 3 * x (i + 1) * x (i + 2) + x i * (-1) := by
    rw [markoffVieta_apply_self]
    ring
  rw [hsub]
  exact hprod.add_mul_left_left (-1)

/-! ### 3. Singular vs. non-singular positive Markoff triples -/

/-- A triple `x : Fin 3 → ℤ` is a *singular Markoff triple* if it is a positive Markoff triple all
of whose coordinates are at most `2`. -/
@[expose] def IsSingularMarkoffTriple (x : Fin 3 → ℤ) : Prop :=
  x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2

/-- Definitional equality for `PaperLib.NumberTheory.Markoff.IsSingularMarkoffTriple`. -/
lemma isSingularMarkoffTriple_def (x : Fin 3 → ℤ) :
    IsSingularMarkoffTriple x = (x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2) :=
  rfl

/-- Unfolding characterization of `PaperLib.NumberTheory.Markoff.IsSingularMarkoffTriple`. -/
theorem isSingularMarkoffTriple_iff {x : Fin 3 → ℤ} :
    IsSingularMarkoffTriple x ↔ x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2 :=
  Iff.rfl

/-- `IsSingularMarkoffTriple` is invariant under coordinate permutations. -/
theorem comp_perm_isSingularMarkoffTriple_iff {x : Fin 3 → ℤ} {σ : Equiv.Perm (Fin 3)} :
    IsSingularMarkoffTriple (x ∘ σ) ↔ IsSingularMarkoffTriple x := by
  simp only [isSingularMarkoffTriple_iff, comp_perm_mem_positiveMarkoffTriples_iff,
    Function.comp_apply]
  exact and_congr_right fun _ ↦ σ.forall_congr_right (q := fun i ↦ x i ≤ 2)

/-- For a positive Markoff triple `x`, all coordinates are at most `2` if and only if `x` is
`(1, 1, 1)` or one of the three permutations of `(2, 1, 1)`. -/
theorem forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) :
    (∀ i, x i ≤ 2) ↔ x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2] := by
  constructor
  · intro hle
    obtain ⟨hxset, hpos⟩ := mem_positiveMarkoffTriples.mp hx
    rw [mem_markoffSet] at hxset
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
    have h0' := hle 0; have h1' := hle 1; have h2' := hle 2
    interval_cases hx0 : x 0 <;> interval_cases hx1 : x 1 <;> interval_cases hx2 : x 2 <;>
      norm_num at hxset
    · left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right; left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> decide

/-- Unconditional classification of singular Markoff triples. -/
theorem isSingularMarkoffTriple_iff_eq {x : Fin 3 → ℤ} :
    IsSingularMarkoffTriple x ↔
      x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2] := by
  constructor
  · rintro ⟨hx, hle⟩
    exact (forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples hx).mp hle
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨one_mem_positiveMarkoffTriples, fun i ↦ by simp⟩
    · refine ⟨(comp_perm_mem_positiveMarkoffTriples_iff (σ := Equiv.swap 0 2)).mp ?_,
        fun i ↦ by fin_cases i <;> decide⟩
      convert mem_positiveMarkoffTriples_one_one_two using 1
      ext i; fin_cases i <;> rfl
    · refine ⟨(comp_perm_mem_positiveMarkoffTriples_iff (σ := Equiv.swap 1 2)).mp ?_,
        fun i ↦ by fin_cases i <;> decide⟩
      convert mem_positiveMarkoffTriples_one_one_two using 1
      ext i; fin_cases i <;> rfl
    · exact ⟨mem_positiveMarkoffTriples_one_one_two, fun i ↦ by fin_cases i <;> decide⟩

/-- For a positive Markoff triple `x`, all coordinates are at most `2` if and only if `x` has
two equal coordinates. -/
theorem forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) :
    (∀ i, x i ≤ 2) ↔ ∃ i j : Fin 3, i ≠ j ∧ x i = x j := by
  constructor
  · intro hle
    rcases (forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples hx).mp hle with
      rfl | rfl | rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨0, 1, by decide, rfl⟩
  · rintro ⟨i, j, hij, heq⟩
    have hcop := isCoprime_of_mem_positiveMarkoffTriples hx hij
    rw [heq] at hcop
    have hunit : IsUnit (x j) := hcop.isUnit_of_dvd' dvd_rfl dvd_rfl
    have hpos := (mem_positiveMarkoffTriples.mp hx).2
    have hxj : x j = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h
      · exact h
      · linarith [hpos j]
    have hxi : x i = 1 := heq.trans hxj
    obtain ⟨hxset, -⟩ := mem_positiveMarkoffTriples.mp hx
    rw [mem_markoffSet] at hxset
    have hk_bound : ∀ k : Fin 3, k ≠ i → k ≠ j → x k ≤ 2 := by
      intro k hki hkj
      have hquad : x k ^ 2 - 3 * x k + 2 = 0 := by
        fin_cases i <;> fin_cases j <;> fin_cases k
        all_goals
          first
          | exact absurd rfl hij
          | exact absurd rfl hki
          | exact absurd rfl hkj
          | (simp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta, Fin.isValue] at hxi hxj ⊢
             rw [hxi, hxj] at hxset
             linear_combination hxset)
      have hfac : (x k - 1) * (x k - 2) = 0 := by linear_combination hquad
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
    intro m
    rcases eq_or_ne m i with rfl | hmi
    · linarith
    · rcases eq_or_ne m j with rfl | hmj
      · linarith
      · exact hk_bound m hmi hmj

/-- Three-way equivalence characterizing when a positive Markoff triple `x` is singular. -/
theorem isSingularMarkoffTriple_tfae {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples) :
    List.TFAE
      [ IsSingularMarkoffTriple x,
        x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2],
        ∃ i j : Fin 3, i ≠ j ∧ x i = x j ] := by
  tfae_have 1 ↔ 2 := isSingularMarkoffTriple_iff_eq
  tfae_have 1 ↔ 3 := by
    rw [isSingularMarkoffTriple_iff, and_iff_right hx]
    exact forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples hx
  tfae_finish

/-- `(1, 1, 1)` is a singular Markoff triple. -/
theorem isSingularMarkoffTriple_one : IsSingularMarkoffTriple (1 : Fin 3 → ℤ) :=
  isSingularMarkoffTriple_iff_eq.mpr (Or.inl rfl)

/-- `![1, 1, 2]` is a singular Markoff triple. -/
theorem isSingularMarkoffTriple_one_one_two : IsSingularMarkoffTriple ![1, 1, 2] :=
  isSingularMarkoffTriple_iff_eq.mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- `![1, 5, 2]` is a non-singular positive Markoff triple. -/
theorem not_isSingularMarkoffTriple_one_five_two : ¬ IsSingularMarkoffTriple ![1, 5, 2] := by
  intro h
  have hle := h.2 1
  norm_num at hle

/-- Every non-singular positive Markoff triple has pairwise distinct coordinates. -/
theorem injective_of_mem_positiveMarkoffTriples_of_not_isSingular {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (hns : ¬ IsSingularMarkoffTriple x) :
    Function.Injective x := by
  intro i j heq
  by_contra hij
  exact hns ⟨hx, (forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples hx).mpr
    ⟨i, j, hij, heq⟩⟩

/-- Every non-singular positive Markoff triple has a unique maximum coordinate, and that maximum
coordinate is strictly greater than `2`. -/
theorem existsUnique_max_gt_two_of_not_isSingular {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (hns : ¬ IsSingularMarkoffTriple x) :
    ∃! i : Fin 3, (∀ j, x j ≤ x i) ∧ 2 < x i := by
  obtain ⟨i, himax⟩ := Finite.exists_max x
  have hgt : 2 < x i := by
    by_contra hle
    push Not at hle
    exact hns ⟨hx, fun j ↦ (himax j).trans hle⟩
  refine ⟨i, ⟨himax, hgt⟩, fun k ⟨hkmax, _⟩ ↦ ?_⟩
  exact injective_of_mem_positiveMarkoffTriples_of_not_isSingular hx hns
    (le_antisymm (himax k) (hkmax i))

/-! ### 4. Quadratic residue obstruction (`-1` is a quadratic residue mod `q`) -/

/-- For every positive Markoff triple `x` and coordinate `i : Fin 3`, there exists `p : ℤ` such
that `x (i + 1) * p ≡ x (i + 2) [ZMOD x i]` and `x i ∣ p ^ 2 + 1`. -/
theorem exists_modEq_and_dvd_sq_add_one {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples)
    (i : Fin 3) : ∃ p : ℤ, x (i + 1) * p ≡ x (i + 2) [ZMOD x i] ∧ x i ∣ p ^ 2 + 1 := by
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  have hcop : IsCoprime (x (i + 1)) (x i) := isCoprime_of_mem_positiveMarkoffTriples hx hne
  have ⟨u, v, huv⟩ := hcop
  refine ⟨u * x (i + 2), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨v * x (i + 2), ?_⟩
    linear_combination -x (i + 2) * huv
  · have hmul : x i ∣ x (i + 1) ^ 2 + x (i + 2) ^ 2 := by
      rw [← markoffVieta_apply_self_mul_self (mem_positiveMarkoffTriples.mp hx).1 i]
      exact dvd_mul_left _ _
    have hdiv : x i ∣ x (i + 1) * (u * x (i + 2)) - x (i + 2) :=
      ⟨-v * x (i + 2), by linear_combination x (i + 2) * huv⟩
    have hid : x (i + 1) ^ 2 * ((u * x (i + 2)) ^ 2 + 1) =
        (x (i + 1) * (u * x (i + 2)) - x (i + 2)) * (x (i + 1) * (u * x (i + 2)) + x (i + 2)) +
          (x (i + 1) ^ 2 + x (i + 2) ^ 2) := by ring
    have hdvd_prod : x i ∣ x (i + 1) ^ 2 * ((u * x (i + 2)) ^ 2 + 1) := by
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hdiv _) hmul
    rw [sq, mul_assoc] at hdvd_prod
    exact IsCoprime.dvd_of_dvd_mul_left hcop.symm
      (IsCoprime.dvd_of_dvd_mul_left hcop.symm hdvd_prod)

/-- For every Markoff number `q`, there exists `p : ℤ` such that `q ∣ p ^ 2 + 1` and
`IsCoprime p q`. -/
theorem IsMarkoffNumber.exists_dvd_sq_add_one {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ p : ℤ, q ∣ p ^ 2 + 1 ∧ IsCoprime p q := by
  obtain ⟨x, hx, i, rfl⟩ := hq
  obtain ⟨p, -, hdvd⟩ := exists_modEq_and_dvd_sq_add_one hx i
  have ⟨k, hk⟩ := hdvd
  refine ⟨p, hdvd, ⟨-p, k, ?_⟩⟩
  linear_combination -hk

/-- **Quadratic residue obstruction.** For every Markoff number `q`, `-1` is a square modulo `q`
(in `ZMod q.natAbs`). -/
theorem IsMarkoffNumber.isSquare_neg_one_zmod {q : ℤ} (hq : IsMarkoffNumber q) :
    IsSquare (-1 : ZMod q.natAbs) := by
  obtain ⟨p, hdvd, -⟩ := hq.exists_dvd_sq_add_one
  refine ⟨(p : ZMod q.natAbs), ?_⟩
  have hcast : ((p ^ 2 + 1 : ℤ) : ZMod q.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr hdvd)
  push_cast at hcast
  linear_combination -hcast

/-- Every odd prime `p` dividing a Markoff number `q` satisfies `p % 4 = 1`. -/
theorem IsMarkoffNumber.mod_four_eq_one_of_prime_dvd {q : ℤ} (hq : IsMarkoffNumber q)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : (p : ℤ) ∣ q) : p % 4 = 1 := by
  have hp_nat : p ∣ q.natAbs := Int.natCast_dvd.mp hpd
  have hsq : IsSquare (-1 : ZMod p) :=
    ZMod.isSquare_neg_one_of_dvd hp_nat hq.isSquare_neg_one_zmod
  have : Fact p.Prime := ⟨hp⟩
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

/-- Every Markoff number is a sum of two natural-number squares. -/
theorem IsMarkoffNumber.exists_eq_sq_add_sq {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ a b : ℕ, q.natAbs = a ^ 2 + b ^ 2 :=
  Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hq.isSquare_neg_one_zmod

/-- No Markoff number is divisible by `4`. -/
theorem IsMarkoffNumber.not_four_dvd {q : ℤ} (hq : IsMarkoffNumber q) : ¬ (4 : ℤ) ∣ q := by
  intro h4
  obtain ⟨p, hdvd, -⟩ := hq.exists_dvd_sq_add_one
  have h4p : (4 : ℤ) ∣ p ^ 2 + 1 := h4.trans hdvd
  have hcast : ((p ^ 2 + 1 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4p
  push_cast at hcast
  have hno : ∀ a : ZMod 4, a ^ 2 + 1 ≠ 0 := by decide
  exact hno (p : ZMod 4) hcast

/-- No Markoff number is congruent to `3` modulo `4`. -/
theorem IsMarkoffNumber.mod_four_ne_three {q : ℤ} (hq : IsMarkoffNumber q) : q % 4 ≠ 3 := by
  obtain ⟨a, b, hab⟩ := hq.exists_eq_sq_add_sq
  have hqnat : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq.pos.le
  have hsum : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
    have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
    have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
    have hsqa : (a ^ 2) % 4 = ((a % 4) ^ 2) % 4 := by simp [Nat.pow_mod]
    have hsqb : (b ^ 2) % 4 = ((b % 4) ^ 2) % 4 := by simp [Nat.pow_mod]
    have hadd : (a ^ 2 + b ^ 2) % 4 = ((a % 4) ^ 2 + (b % 4) ^ 2) % 4 := by
      rw [Nat.add_mod, hsqa, hsqb, ← Nat.add_mod]
    rw [hadd]
    interval_cases ha0 : a % 4 <;> interval_cases hb0 : b % 4 <;> norm_num
  intro h3
  apply hsum
  rw [← hab]
  omega

/-- Every Markoff number satisfies `q % 4 = 1` or `q % 4 = 2`. -/
theorem IsMarkoffNumber.mod_four_eq_one_or_two {q : ℤ} (hq : IsMarkoffNumber q) :
    q % 4 = 1 ∨ q % 4 = 2 := by
  have h0 : q % 4 ≠ 0 := fun h ↦ hq.not_four_dvd (Int.dvd_of_emod_eq_zero h)
  have h3 : q % 4 ≠ 3 := hq.mod_four_ne_three
  omega

/-- No integer congruent to `3` modulo `4` is a Markoff number. -/
theorem not_isMarkoffNumber_of_mod_four_eq_three {q : ℤ} (hq : q % 4 = 3) :
    ¬ IsMarkoffNumber q :=
  fun h ↦ h.mod_four_ne_three hq

/-- `3` is not a Markoff number. -/
theorem not_isMarkoffNumber_three : ¬ IsMarkoffNumber 3 :=
  not_isMarkoffNumber_of_mod_four_eq_three (by norm_num)

/-- `4` is not a Markoff number. -/
theorem not_isMarkoffNumber_four : ¬ IsMarkoffNumber 4 :=
  fun h ↦ h.not_four_dvd dvd_rfl

/-- `6` is not a Markoff number. -/
theorem not_isMarkoffNumber_six : ¬ IsMarkoffNumber 6 :=
  fun h ↦ not_three_dvd_of_isMarkoffNumber h ⟨2, by norm_num⟩

/-- `7` is not a Markoff number. -/
theorem not_isMarkoffNumber_seven : ¬ IsMarkoffNumber 7 :=
  not_isMarkoffNumber_of_mod_four_eq_three (by norm_num)

/-- `11` is not a Markoff number. -/
theorem not_isMarkoffNumber_eleven : ¬ IsMarkoffNumber 11 :=
  not_isMarkoffNumber_of_mod_four_eq_three (by norm_num)

/-! ### 5. Frobenius's Markoff Uniqueness Conjecture -/

/-- Object-wise Frobenius uniqueness predicate at `q : ℤ`: up to swapping the first and third
coordinates, there is at most one positive Markoff triple having `q` as its middle (and largest)
coordinate. -/
@[expose] def MarkoffUniquenessAt (q : ℤ) : Prop :=
  ∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
    (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
    (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0)

/-- Definitional equality for `PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt`. -/
lemma markoffUniquenessAt_def (q : ℤ) :
    MarkoffUniquenessAt q =
      (∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
        (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
        (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0)) :=
  rfl

/-- Unfolding characterization of `PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt`. -/
theorem markoffUniquenessAt_iff {q : ℤ} :
    MarkoffUniquenessAt q ↔
      ∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
        (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
        (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0) :=
  Iff.rfl

/-- **Frobenius's Markoff Uniqueness Conjecture (1913)**, stated as a canonical (under standard
Lean axioms) `Prop` statement: every Markoff number `q` occurs as the largest coordinate of a unique
unordered positive Markoff triple. -/
@[expose] def MarkoffUniquenessConjecture : Prop :=
  ∀ q : ℤ, MarkoffUniquenessAt q

/-- Definitional equality for `PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture`. -/
lemma markoffUniquenessConjecture_def :
    MarkoffUniquenessConjecture = (∀ q : ℤ, MarkoffUniquenessAt q) :=
  rfl

/-- Unfolding characterization of `PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture`. -/
theorem markoffUniquenessConjecture_iff :
    MarkoffUniquenessConjecture ↔ ∀ q : ℤ, MarkoffUniquenessAt q :=
  Iff.rfl

/-- Helper converting an ordered solution `(a, b, q)` into a positive Markoff triple `![a, q, b]`
with largest coordinate `q` at index `1`. -/
private lemma ordered_triple_mem_positiveMarkoffTriples {a b q : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbq : b ≤ q) (heq : a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q) :
    (![a, q, b] : Fin 3 → ℤ) ∈ positiveMarkoffTriples ∧ ∀ i : Fin 3, ![a, q, b] i ≤ q := by
  refine ⟨mem_positiveMarkoffTriples.mpr ⟨mem_markoffSet.mpr ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination heq
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith

private lemma sup'_comp_perm (x : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    univ.sup' univ_nonempty (x ∘ σ) = univ.sup' univ_nonempty x := by
  refine le_antisymm (sup'_le _ _ fun k _ ↦ le_sup' x (mem_univ (σ k))) ?_
  refine sup'_le _ _ fun k _ ↦ ?_
  calc
    x k = (x ∘ σ) (σ.symm k) := by simp
    _ ≤ univ.sup' univ_nonempty (x ∘ σ) := le_sup' (x ∘ σ) (mem_univ (σ.symm k))

private lemma exists_perm_monotone (x : Fin 3 → ℤ) :
    ∃ τ : Equiv.Perm (Fin 3), (x ∘ τ) 0 ≤ (x ∘ τ) 1 ∧ (x ∘ τ) 1 ≤ (x ∘ τ) 2 := by
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 1) (x 2) with h12 | h21
    · exact ⟨1, h01, h12⟩
    · rcases le_total (x 0) (x 2) with h02 | h20
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 0 by decide, show τ 1 = 2 by decide]; exact h02
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 2 by decide, show τ 2 = 1 by decide]; exact h21
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 2 by decide, show τ 1 = 0 by decide]; exact h20
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 0 by decide, show τ 2 = 1 by decide]; exact h01
  · rcases le_total (x 0) (x 2) with h02 | h20
    · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      refine ⟨τ, ?_, ?_⟩
      · rw [Function.comp_apply, Function.comp_apply,
          show τ 0 = 1 by decide, show τ 1 = 0 by decide]; exact h10
      · rw [Function.comp_apply, Function.comp_apply,
          show τ 1 = 0 by decide, show τ 2 = 2 by decide]; exact h02
    · rcases le_total (x 1) (x 2) with h12 | h21
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 1 by decide, show τ 1 = 2 by decide]; exact h12
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 2 by decide, show τ 2 = 0 by decide]; exact h20
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 2 by decide, show τ 1 = 1 by decide]; exact h21
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 1 by decide, show τ 2 = 0 by decide]; exact h10

private lemma eq_of_comp_perm_of_monotone {f g : Fin 3 → ℤ} (hf01 : f 0 ≤ f 1) (hf12 : f 1 ≤ f 2)
    (hg01 : g 0 ≤ g 1) (hg12 : g 1 ≤ g 2) {σ : Equiv.Perm (Fin 3)} (hσ : f ∘ σ = g) :
    f = g := by
  have hfmin : ∀ k : Fin 3, f 0 ≤ f k := fun k ↦ by fin_cases k <;> simp <;> omega
  have hfmax : ∀ k : Fin 3, f k ≤ f 2 := fun k ↦ by fin_cases k <;> simp <;> omega
  have hgmin : ∀ k : Fin 3, g 0 ≤ g k := fun k ↦ by fin_cases k <;> simp <;> omega
  have hgmax : ∀ k : Fin 3, g k ≤ g 2 := fun k ↦ by fin_cases k <;> simp <;> omega
  have h0 : f 0 = g 0 := le_antisymm
    (by simpa [← hσ] using hfmin (σ 0)) (by simpa [← hσ] using hgmin (σ.symm 0))
  have h2 : f 2 = g 2 := le_antisymm
    (by simpa [← hσ] using hgmax (σ.symm 2)) (by simpa [← hσ] using hfmax (σ 2))
  have hsum : ∑ i, f i = ∑ i, g i := by
    rw [← Equiv.sum_comp σ f]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun hσ i
  simp only [Fin.sum_univ_three] at hsum
  have h1 : f 1 = g 1 := by omega
  ext i
  fin_cases i <;> assumption

private lemma sup'_eq_of_monotone {f : Fin 3 → ℤ} (hf01 : f 0 ≤ f 1) (hf12 : f 1 ≤ f 2) :
    univ.sup' univ_nonempty f = f 2 :=
  le_antisymm (sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp <;> omega) (le_sup' f (mem_univ 2))

/-- Equivalence between `PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt q` and uniqueness among
ordered positive solutions `0 < a ≤ b ≤ q` of `a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q`. -/
theorem markoffUniquenessAt_iff_ordered {q : ℤ} :
    MarkoffUniquenessAt q ↔
      ∀ a₁ b₁ a₂ b₂ : ℤ, 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ q → 0 < a₂ → a₂ ≤ b₂ → b₂ ≤ q →
        a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q →
        a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q →
        a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro hq a₁ b₁ a₂ b₂ ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂
    obtain ⟨hx, hxmax⟩ := ordered_triple_mem_positiveMarkoffTriples ha₁ hab₁ hbq₁ heq₁
    obtain ⟨hy, hymax⟩ := ordered_triple_mem_positiveMarkoffTriples ha₂ hab₂ hbq₂ heq₂
    have hres := hq hx hy hxmax hymax rfl rfl
    rcases hres with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · exact ⟨h0, h2⟩
    · change a₁ = b₂ at h0
      change b₁ = a₂ at h2
      exact ⟨by linarith, by linarith⟩
  · intro hord x y hx hy hxmax hymax hx1 hy1
    obtain ⟨hxset, hxpos⟩ := mem_positiveMarkoffTriples.mp hx
    obtain ⟨hyset, hypos⟩ := mem_positiveMarkoffTriples.mp hy
    rw [mem_markoffSet] at hxset hyset
    have hxeq : min (x 0) (x 2) ^ 2 + max (x 0) (x 2) ^ 2 + q ^ 2 =
        3 * min (x 0) (x 2) * max (x 0) (x 2) * q := by
      rcases le_total (x 0) (x 2) with h | h
      · rw [min_eq_left h, max_eq_right h, ← hx1]; linear_combination hxset
      · rw [min_eq_right h, max_eq_left h, ← hx1]; linear_combination hxset
    have hyeq : min (y 0) (y 2) ^ 2 + max (y 0) (y 2) ^ 2 + q ^ 2 =
        3 * min (y 0) (y 2) * max (y 0) (y 2) * q := by
      rcases le_total (y 0) (y 2) with h | h
      · rw [min_eq_left h, max_eq_right h, ← hy1]; linear_combination hyset
      · rw [min_eq_right h, max_eq_left h, ← hy1]; linear_combination hyset
    obtain ⟨hmin, hmax⟩ := hord (min (x 0) (x 2)) (max (x 0) (x 2))
      (min (y 0) (y 2)) (max (y 0) (y 2))
      (lt_min (hxpos 0) (hxpos 2)) min_le_max (max_le (hx1 ▸ hxmax 0) (hx1 ▸ hxmax 2))
      (lt_min (hypos 0) (hypos 2)) min_le_max (max_le (hy1 ▸ hymax 0) (hy1 ▸ hymax 2))
      hxeq hyeq
    rcases le_total (x 0) (x 2) with hx02 | hx20 <;>
      rcases le_total (y 0) (y 2) with hy02 | hy20
    · left; rw [min_eq_left hx02, min_eq_left hy02] at hmin
      rw [max_eq_right hx02, max_eq_right hy02] at hmax
      exact ⟨hmin, hmax⟩
    · right; rw [min_eq_left hx02, min_eq_right hy20] at hmin
      rw [max_eq_right hx02, max_eq_left hy20] at hmax
      exact ⟨hmin, hmax⟩
    · right; rw [min_eq_right hx20, min_eq_left hy02] at hmin
      rw [max_eq_left hx20, max_eq_right hy02] at hmax
      exact ⟨hmax, hmin⟩
    · left; rw [min_eq_right hx20, min_eq_right hy20] at hmin
      rw [max_eq_left hx20, max_eq_left hy20] at hmax
      exact ⟨hmax, hmin⟩

/-- Set-subsingleton reformulation of `PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt q`. -/
theorem markoffUniquenessAt_iff_subsingleton {c : ℤ} :
    MarkoffUniquenessAt c ↔
      {p : ℤ × ℤ | 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c}.Subsingleton := by
  rw [markoffUniquenessAt_iff_ordered]
  constructor
  · rintro h ⟨a₁, b₁⟩ ⟨ha₁, hab₁, hbc₁, heq₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hab₂, hbc₂, heq₂⟩
    obtain ⟨rfl, rfl⟩ := h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ ha₂ hab₂ hbc₂ heq₁ heq₂
    rfl
  · intro h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ ha₂ hab₂ hbc₂ heq₁ heq₂
    have heq := h (x := (a₁, b₁)) ⟨ha₁, hab₁, hbc₁, heq₁⟩ (y := (a₂, b₂)) ⟨ha₂, hab₂, hbc₂, heq₂⟩
    exact Prod.ext_iff.mp heq

/-- Permutation characterization of `PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt c`:
any two positive Markoff triples whose largest coordinate equals `c` are coordinate permutations
of each other. -/
theorem markoffUniquenessAt_iff_perm {c : ℤ} :
    MarkoffUniquenessAt c ↔
      ∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = c → univ.sup' univ_nonempty y = c →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y := by
  rw [markoffUniquenessAt_iff_ordered]
  constructor
  · intro h x hx y hy hxsup hysup
    obtain ⟨τ₁, hτ₁01, hτ₁12⟩ := exists_perm_monotone x
    obtain ⟨τ₂, hτ₂01, hτ₂12⟩ := exists_perm_monotone y
    have hx' : x ∘ τ₁ ∈ positiveMarkoffTriples := comp_perm_mem_positiveMarkoffTriples_iff.mpr hx
    have hy' : y ∘ τ₂ ∈ positiveMarkoffTriples := comp_perm_mem_positiveMarkoffTriples_iff.mpr hy
    have hx2 : (x ∘ τ₁) 2 = c := by
      rw [← sup'_eq_of_monotone hτ₁01 hτ₁12, sup'_comp_perm, hxsup]
    have hy2 : (y ∘ τ₂) 2 = c := by
      rw [← sup'_eq_of_monotone hτ₂01 hτ₂12, sup'_comp_perm, hysup]
    have hxpos := (mem_positiveMarkoffTriples.mp hx').2
    have hypos := (mem_positiveMarkoffTriples.mp hy').2
    have hxeq := mem_markoffSet.mp (mem_positiveMarkoffTriples.mp hx').1
    have hyeq := mem_markoffSet.mp (mem_positiveMarkoffTriples.mp hy').1
    rw [hx2] at hxeq hτ₁12
    rw [hy2] at hyeq hτ₂12
    obtain ⟨h0, h1⟩ := h ((x ∘ τ₁) 0) ((x ∘ τ₁) 1) ((y ∘ τ₂) 0) ((y ∘ τ₂) 1)
      (hxpos 0) hτ₁01 hτ₁12 (hypos 0) hτ₂01 hτ₂12 hxeq hyeq
    have heq : x ∘ τ₁ = y ∘ τ₂ := by
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact hx2.trans hy2.symm
    refine ⟨τ₁ * τ₂.symm, ?_⟩
    ext j
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    simpa [Function.comp_apply] using congrFun heq (τ₂.symm j)
  · intro h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ ha₂ hab₂ hbc₂ heq₁ heq₂
    let x : Fin 3 → ℤ := ![a₁, b₁, c]
    let y : Fin 3 → ℤ := ![a₂, b₂, c]
    have hx : x ∈ positiveMarkoffTriples := mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by simpa [x] using heq₁),
        fun j ↦ by fin_cases j <;> simp [x] <;> omega⟩
    have hy : y ∈ positiveMarkoffTriples := mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by simpa [y] using heq₂),
        fun j ↦ by fin_cases j <;> simp [y] <;> omega⟩
    have hxsup : univ.sup' univ_nonempty x = c :=
      sup'_eq_of_monotone (by simpa [x] using hab₁) (by simpa [x] using hbc₁)
    have hysup : univ.sup' univ_nonempty y = c :=
      sup'_eq_of_monotone (by simpa [y] using hab₂) (by simpa [y] using hbc₂)
    obtain ⟨σ, hσ⟩ := h x hx y hy hxsup hysup
    have hxy := eq_of_comp_perm_of_monotone hab₁ hbc₁ hab₂ hbc₂ hσ
    exact ⟨by simpa [x, y] using congrFun hxy 0, by simpa [x, y] using congrFun hxy 1⟩

/-- Equivalence between `PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture` and uniqueness
among all ordered positive solutions `0 < a ≤ b ≤ q` of `a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q`. -/
theorem markoffUniquenessConjecture_iff_ordered :
    MarkoffUniquenessConjecture ↔
      ∀ a₁ b₁ a₂ b₂ q : ℤ, 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ q → 0 < a₂ → a₂ ≤ b₂ → b₂ ≤ q →
        a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q →
        a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q →
        a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [markoffUniquenessConjecture_iff, markoffUniquenessAt_iff_ordered]
  exact ⟨fun h a₁ b₁ a₂ b₂ q ↦ h q a₁ b₁ a₂ b₂, fun h q a₁ b₁ a₂ b₂ ↦ h a₁ b₁ a₂ b₂ q⟩

/-- Any integer that is not a Markoff number satisfies `MarkoffUniquenessAt` vacuously. -/
theorem markoffUniquenessAt_of_not_isMarkoffNumber {q : ℤ} (hq : ¬ IsMarkoffNumber q) :
    MarkoffUniquenessAt q := by
  intro x _ hx _ _ _ hx1 _
  exact absurd ⟨x, hx, 1, hx1⟩ hq

/-- For a Markoff number `c`, `MarkoffUniquenessAt c` is equivalent to the unique existence of an
ordered pair `(a, b)` with `0 < a ≤ b ≤ c` and `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem IsMarkoffNumber.markoffUniquenessAt_iff_existsUnique {c : ℤ} (hc : IsMarkoffNumber c) :
    MarkoffUniquenessAt c ↔
      ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c := by
  rw [markoffUniquenessAt_iff_subsingleton]
  obtain ⟨a, b, ha, hab, hbc, heq⟩ := isMarkoffNumber_iff_exists_ordered.mp hc
  constructor
  · intro hsub
    exact ⟨(a, b), ⟨ha, hab, hbc, heq⟩, fun p hp ↦ hsub hp ⟨ha, hab, hbc, heq⟩⟩
  · rintro ⟨p, -, hp⟩ q₁ hq₁ q₂ hq₂
    exact (hp q₁ hq₁).trans (hp q₂ hq₂).symm

/-- Equivalent unique-existence formulation of `MarkoffUniquenessConjecture`: for every Markoff
number `c`, there exists a unique ordered pair `(p.1, p.2)` with `0 < p.1 ≤ p.2 ≤ c` and
`p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c`. -/
theorem markoffUniquenessConjecture_iff_existsUnique :
    MarkoffUniquenessConjecture ↔
      ∀ c, IsMarkoffNumber c →
        ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
          p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c := by
  constructor
  · intro h c hc
    exact hc.markoffUniquenessAt_iff_existsUnique.mp (h c)
  · intro h c
    by_cases hc : IsMarkoffNumber c
    · exact hc.markoffUniquenessAt_iff_existsUnique.mpr (h c hc)
    · exact markoffUniquenessAt_of_not_isMarkoffNumber hc

/-- Equivalent permutation formulation of `MarkoffUniquenessConjecture`: any two positive Markoff
triples with the same largest coordinate are coordinate permutations of each other. -/
theorem markoffUniquenessConjecture_iff_exists_perm :
    MarkoffUniquenessConjecture ↔
      ∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = univ.sup' univ_nonempty y →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y := by
  simp only [markoffUniquenessConjecture_iff, markoffUniquenessAt_iff_perm]
  constructor
  · intro h x hx y hy hxy
    exact h (univ.sup' univ_nonempty x) x hx y hy rfl hxy.symm
  · intro h c x hx y hy hxsup hysup
    exact h x hx y hy (hxsup.trans hysup.symm)

/-- Conditional consequence of Frobenius's conjecture: assuming `MarkoffUniquenessConjecture`, any
two ordered positive Markoff triples with the same largest coordinate are equal. -/
theorem MarkoffUniquenessConjecture.unique_of_ordered (hconj : MarkoffUniquenessConjecture)
    {a₁ b₁ a₂ b₂ q : ℤ} (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hbq₁ : b₁ ≤ q)
    (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂) (hbq₂ : b₂ ≤ q)
    (heq₁ : a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q)
    (heq₂ : a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  (markoffUniquenessConjecture_iff_ordered.mp hconj) a₁ b₁ a₂ b₂ q
    ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂

/-- Conditional consequence: under `MarkoffUniquenessConjecture`, every Markoff number `c` admits a
unique ordered pair `(p.1, p.2)` with `0 < p.1 ≤ p.2 ≤ c` and
`p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c`. -/
theorem MarkoffUniquenessConjecture.existsUnique (h : MarkoffUniquenessConjecture) {c : ℤ}
    (hc : IsMarkoffNumber c) :
    ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
      p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c :=
  markoffUniquenessConjecture_iff_existsUnique.mp h c hc

/-- Conditional consequence: under `MarkoffUniquenessConjecture`, any two positive Markoff triples
with equal largest coordinate are coordinate permutations of each other. -/
theorem MarkoffUniquenessConjecture.exists_perm (h : MarkoffUniquenessConjecture)
    {x y : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples) (hy : y ∈ positiveMarkoffTriples)
    (hmax : univ.sup' univ_nonempty x = univ.sup' univ_nonempty y) :
    ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y :=
  markoffUniquenessConjecture_iff_exists_perm.mp h x hx y hy hmax

/-- Complete classification of ordered positive Markoff triples `(a, b, c)` with `c ≤ 6`:
the only solutions are `(1, 1, 1)`, `(1, 1, 2)`, and `(1, 2, 5)`. -/
theorem ordered_markoff_eq_of_le_six {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 6) (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 5) := by
  by_cases h1 : a = 1 ∧ b = 1 ∧ c = 1
  · exact Or.inl h1
  · have hlt := lt_of_markoff heq ha hab hbc h1
    have hdesc := three_mul_mul_sub_le_of_markoff heq ha hab hbc h1
    have hab_le : a * b ≤ 3 := by nlinarith
    have ha_sq : a ^ 2 ≤ 3 := by nlinarith
    have ha1 : a = 1 := by nlinarith
    subst ha1
    have hb_le : b ≤ 3 := by omega
    have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have hfac : (c - 1) * (c - 2) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hfac with hc1 | hc2
      · omega
      · exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · have hfac : (c - 1) * (c - 5) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hfac with hc1 | hc5
      · omega
      · exact Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)
    · have hc_cases : c = 4 ∨ c = 5 ∨ c = 6 := by omega
      rcases hc_cases with rfl | rfl | rfl <;> norm_num at heq

/-- Base-case uniqueness: `MarkoffUniquenessAt c` holds unconditionally for every `c ≤ 5`. -/
theorem markoffUniquenessAt_of_le_five {c : ℤ} (hc : c ≤ 5) : MarkoffUniquenessAt c := by
  rw [markoffUniquenessAt_iff_ordered]
  intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ ha₂ hab₂ hbc₂ heq₁ heq₂
  rcases ordered_markoff_eq_of_le_six ha₁ hab₁ hbc₁ (by omega) heq₁ with
      ⟨rfl, rfl, hc1⟩ | ⟨rfl, rfl, hc2⟩ | ⟨rfl, rfl, hc5⟩ <;>
    rcases ordered_markoff_eq_of_le_six ha₂ hab₂ hbc₂ (by omega) heq₂ with
      ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩ <;>
    omega

/-- In any ordered positive Markoff triple `0 < a, b ≤ q`, the product `a * b` is at most `q`. -/
private lemma mul_le_of_markoff {a b q : ℤ} (h : a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q)
    (ha : 0 < a) (hb : 0 < b) (haq : a ≤ q) (hbq : b ≤ q) : a * b ≤ q := by
  have hq : 0 < q := ha.trans_le haq
  have ha2 : a ^ 2 ≤ q ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ q ^ 2 := by nlinarith
  nlinarith

/-- Helper reducing `MarkoffUniquenessAt q` to showing that `(a, b)` is uniquely determined. -/
private lemma markoffUniquenessAt_of_ordered_eq {q a₀ b₀ : ℤ}
    (huniq : ∀ a b : ℤ, 0 < a → a ≤ b → b ≤ q → a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q →
      a = a₀ ∧ b = b₀) : MarkoffUniquenessAt q := by
  rw [markoffUniquenessAt_iff_ordered]
  intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂
  obtain ⟨rfl, rfl⟩ := huniq a₁ b₁ ha₁ hab₁ hbq₁ heq₁
  obtain ⟨rfl, rfl⟩ := huniq a₂ b₂ ha₂ hab₂ hbq₂ heq₂
  exact ⟨rfl, rfl⟩

/-- Unconditional base case: `1` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_one : MarkoffUniquenessAt 1 :=
  markoffUniquenessAt_of_le_five (by norm_num)

/-- Unconditional base case: `2` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_two : MarkoffUniquenessAt 2 :=
  markoffUniquenessAt_of_le_five (by norm_num)

/-- Unconditional base case: `5` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_five : MarkoffUniquenessAt 5 :=
  markoffUniquenessAt_of_le_five (by norm_num)

/-- Unconditional base case: `13` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_thirteen : MarkoffUniquenessAt 13 :=
  markoffUniquenessAt_of_ordered_eq (a₀ := 1) (b₀ := 5) fun a b ha hab hbq heq ↦ by
    have hmul := mul_le_of_markoff heq ha (ha.trans_le hab) (hab.trans hbq) hbq
    have ha_le : a ≤ 3 := by nlinarith
    interval_cases a
    · have hb5 : b = 5 := by nlinarith
      exact ⟨rfl, hb5⟩
    · exfalso
      have hb_le : b ≤ 6 := by linarith
      interval_cases b <;> norm_num at heq
    · exfalso
      have hb_le : b ≤ 4 := by linarith
      interval_cases b <;> norm_num at heq

/-- Unconditional base case: `29` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_twenty_nine : MarkoffUniquenessAt 29 :=
  markoffUniquenessAt_of_ordered_eq (a₀ := 2) (b₀ := 5) fun a b ha hab hbq heq ↦ by
    have hmul := mul_le_of_markoff heq ha (ha.trans_le hab) (hab.trans hbq) hbq
    have ha_le : a ≤ 5 := by nlinarith
    interval_cases a
    · exfalso
      rcases le_or_gt b 11 with hb11 | hb12
      · nlinarith
      · nlinarith
    · refine ⟨rfl, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    · exfalso
      rcases eq_or_lt_of_le hab with rfl | hgt
      · norm_num at heq
      · nlinarith
    · exfalso
      nlinarith
    · exfalso
      nlinarith

/-- Sharpness witness for the positivity hypothesis in `MarkoffUniquenessConjecture`:
on `markoffSet ℤ` without requiring positive coordinates, `(-1, -1, 1)` and `(1, 1, 1)` both
lie on `markoffSet ℤ` and both have largest coordinate `1`, yet are not coordinate permutations of
each other. -/
theorem exists_markoffSet_distinct_same_max :
    ∃ x ∈ markoffSet ℤ, ∃ y ∈ markoffSet ℤ,
      univ.sup' univ_nonempty x = 1 ∧ univ.sup' univ_nonempty y = 1 ∧
      ∀ σ : Equiv.Perm (Fin 3), x ∘ σ ≠ y := by
  refine ⟨![(-1 : ℤ), -1, 1], ?_, ![(1 : ℤ), 1, 1], ?_, ?_, ?_, fun σ hσ ↦ ?_⟩
  · rw [mem_markoffSet]
    norm_num
  · rw [mem_markoffSet]
    norm_num
  · refine le_antisymm (sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num) ?_
    exact le_trans (by norm_num) (le_sup' (![(-1 : ℤ), -1, 1]) (mem_univ (2 : Fin 3)))
  · refine le_antisymm (sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num) ?_
    exact le_trans (by norm_num) (le_sup' (![(1 : ℤ), 1, 1]) (mem_univ (0 : Fin 3)))
  · have h0 := congrFun hσ (σ.symm 0)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h0
    have h1 : ![(1 : ℤ), 1, 1] (σ.symm 0) = 1 := by
      generalize σ.symm 0 = k
      fin_cases k <;> rfl
    rw [h1] at h0
    norm_num at h0

/-- Sharpness witness for the maximal-coordinate hypothesis in `MarkoffUniquenessAt`:
`(1, 1, 1)` and `(1, 1, 2)` are both positive Markoff triples containing `1`, yet are not
coordinate permutations of each other. -/
theorem exists_positiveMarkoffTriples_mem_not_perm :
    ∃ x ∈ positiveMarkoffTriples, ∃ y ∈ positiveMarkoffTriples,
      x 0 = 1 ∧ y 0 = 1 ∧ ∀ σ : Equiv.Perm (Fin 3), x ∘ σ ≠ y := by
  refine ⟨![(1 : ℤ), 1, 1], ?_, ![(1 : ℤ), 1, 2], ?_, rfl, rfl, fun σ hσ ↦ ?_⟩
  · exact mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
  · exact mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
  · have h2 := congrFun hσ 2
    simp only [Function.comp_apply] at h2
    have h1 : ![(1 : ℤ), 1, 1] (σ 2) = 1 := by
      generalize σ 2 = k
      fin_cases k <;> rfl
    rw [h1] at h2
    norm_num at h2

end PaperLib.NumberTheory.Markoff

/-! ### Compatibility aliases in `TauCeti` (preserving existing external signatures) -/

namespace TauCeti

open PaperLib.NumberTheory.Markoff

/-- Compatibility alias for `PaperLib.NumberTheory.Markoff.IsMarkoffNumber`. -/
abbrev IsMarkoffNumber : ℤ → Prop := PaperLib.NumberTheory.Markoff.IsMarkoffNumber

/-- Definitional equality for `TauCeti.IsMarkoffNumber`. -/
lemma isMarkoffNumber_def (q : ℤ) :
    IsMarkoffNumber q = (∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q) :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_def q

/-- Unfolding characterization of `TauCeti.IsMarkoffNumber`. -/
theorem isMarkoffNumber_iff {q : ℤ} :
    IsMarkoffNumber q ↔ ∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_iff

/-- Every coordinate of a positive Markoff triple is a Markoff number. -/
theorem isMarkoffNumber_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : IsMarkoffNumber (x i) :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_of_mem_positiveMarkoffTriples hx i

/-- Every Markoff number is strictly positive. -/
theorem IsMarkoffNumber.pos {q : ℤ} (hq : IsMarkoffNumber q) : 0 < q :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.pos hq

/-- Every Markoff number is at least `1`. -/
theorem IsMarkoffNumber.one_le {q : ℤ} (hq : IsMarkoffNumber q) : 1 ≤ q :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.one_le hq

/-- Every Markoff number is nonzero. -/
theorem IsMarkoffNumber.ne_zero {q : ℤ} (hq : IsMarkoffNumber q) : q ≠ 0 :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.ne_zero hq

/-- No nonpositive integer is a Markoff number. -/
theorem not_isMarkoffNumber_of_nonpos {q : ℤ} (hq : q ≤ 0) : ¬ IsMarkoffNumber q :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_of_nonpos hq

/-- `0` is not a Markoff number. -/
theorem not_isMarkoffNumber_zero : ¬ IsMarkoffNumber 0 :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_zero

/-- Any Markoff number `q` can be placed at any chosen coordinate index `i : Fin 3`. -/
theorem IsMarkoffNumber.exists_mem_positiveMarkoffTriples_at {q : ℤ} (hq : IsMarkoffNumber q)
    (i : Fin 3) : ∃ x ∈ positiveMarkoffTriples, x i = q :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.exists_mem_positiveMarkoffTriples_at hq i

/-- Every Markoff number `q` occurs as the middle (and largest) coordinate of some positive
Markoff triple. -/
theorem IsMarkoffNumber.exists_mem_positiveMarkoffTriples_max {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ x ∈ positiveMarkoffTriples, x 1 = q ∧ ∀ i, x i ≤ q :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.exists_mem_positiveMarkoffTriples_max hq

/-- Every Markoff number `q` belongs to an ordered positive Markoff triple `0 < a ≤ b ≤ q`. -/
theorem IsMarkoffNumber.exists_ordered_triple {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ a b : ℤ, 0 < a ∧ a ≤ b ∧ b ≤ q ∧ a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.exists_ordered_triple hq

/-- The triple `![1, 1, 2]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_one_two :
    (![1, 1, 2] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  PaperLib.NumberTheory.Markoff.mem_positiveMarkoffTriples_one_one_two

/-- The triple `![1, 5, 2]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_five_two :
    (![1, 5, 2] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  PaperLib.NumberTheory.Markoff.mem_positiveMarkoffTriples_one_five_two

/-- The triple `![1, 5, 13]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_five_thirteen :
    (![1, 5, 13] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  PaperLib.NumberTheory.Markoff.mem_positiveMarkoffTriples_one_five_thirteen

/-- The triple `![2, 5, 29]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_two_five_twenty_nine :
    (![2, 5, 29] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  PaperLib.NumberTheory.Markoff.mem_positiveMarkoffTriples_two_five_twenty_nine

/-- `1` is a Markoff number. -/
theorem isMarkoffNumber_one : IsMarkoffNumber 1 :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_one

/-- `2` is a Markoff number. -/
theorem isMarkoffNumber_two : IsMarkoffNumber 2 :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_two

/-- `5` is a Markoff number. -/
theorem isMarkoffNumber_five : IsMarkoffNumber 5 :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_five

/-- `13` is a Markoff number. -/
theorem isMarkoffNumber_thirteen : IsMarkoffNumber 13 :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_thirteen

/-- `29` is a Markoff number. -/
theorem isMarkoffNumber_twenty_nine : IsMarkoffNumber 29 :=
  PaperLib.NumberTheory.Markoff.isMarkoffNumber_twenty_nine

/-- Any two distinct coordinates of a positive Markoff triple are coprime in `ℤ`. -/
theorem isCoprime_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) {i j : Fin 3} (hij : i ≠ j) :
    IsCoprime (x i) (x j) :=
  PaperLib.NumberTheory.Markoff.isCoprime_of_mem_positiveMarkoffTriples hx hij

/-- No coordinate of a positive Markoff triple is divisible by `3`. -/
theorem not_three_dvd_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : ¬ (3 : ℤ) ∣ x i :=
  PaperLib.NumberTheory.Markoff.not_three_dvd_of_mem_positiveMarkoffTriples hx i

/-- No Markoff number is divisible by `3`. -/
theorem not_three_dvd_of_isMarkoffNumber {q : ℤ} (hq : IsMarkoffNumber q) : ¬ (3 : ℤ) ∣ q :=
  PaperLib.NumberTheory.Markoff.not_three_dvd_of_isMarkoffNumber hq

/-- Every coordinate of a positive Markoff triple is coprime to `3`. -/
theorem isCoprime_three_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : IsCoprime (3 : ℤ) (x i) :=
  PaperLib.NumberTheory.Markoff.isCoprime_three_of_mem_positiveMarkoffTriples hx i

/-- Under a Vieta move on a positive Markoff triple, `markoffVieta i x i` is coprime to `x i`. -/
theorem isCoprime_markoffVieta_self {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples)
    (i : Fin 3) : IsCoprime (markoffVieta i x i) (x i) :=
  PaperLib.NumberTheory.Markoff.isCoprime_markoffVieta_self hx i

/-- Compatibility alias for `PaperLib.NumberTheory.Markoff.IsSingularMarkoffTriple`. -/
abbrev IsSingularMarkoffTriple : (Fin 3 → ℤ) → Prop :=
  PaperLib.NumberTheory.Markoff.IsSingularMarkoffTriple

/-- Definitional equality for `TauCeti.IsSingularMarkoffTriple`. -/
lemma isSingularMarkoffTriple_def (x : Fin 3 → ℤ) :
    IsSingularMarkoffTriple x = (x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2) :=
  PaperLib.NumberTheory.Markoff.isSingularMarkoffTriple_def x

/-- Unfolding characterization of `TauCeti.IsSingularMarkoffTriple`. -/
theorem isSingularMarkoffTriple_iff {x : Fin 3 → ℤ} :
    IsSingularMarkoffTriple x ↔ x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2 :=
  PaperLib.NumberTheory.Markoff.isSingularMarkoffTriple_iff

/-- `TauCeti.IsSingularMarkoffTriple` is invariant under coordinate permutations. -/
theorem comp_perm_isSingularMarkoffTriple_iff {x : Fin 3 → ℤ} {σ : Equiv.Perm (Fin 3)} :
    IsSingularMarkoffTriple (x ∘ σ) ↔ IsSingularMarkoffTriple x :=
  PaperLib.NumberTheory.Markoff.comp_perm_isSingularMarkoffTriple_iff

/-- For a positive Markoff triple `x`, all coordinates are at most `2` iff `x` is `(1, 1, 1)` or
a permutation of `(2, 1, 1)`. -/
theorem forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) :
    (∀ i, x i ≤ 2) ↔ x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2] :=
  PaperLib.NumberTheory.Markoff.forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples hx

/-- Unconditional classification of singular Markoff triples. -/
theorem isSingularMarkoffTriple_iff_eq {x : Fin 3 → ℤ} :
    IsSingularMarkoffTriple x ↔
      x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2] :=
  PaperLib.NumberTheory.Markoff.isSingularMarkoffTriple_iff_eq

/-- For a positive Markoff triple `x`, all coordinates are at most `2` iff `x` has two equal
coordinates. -/
theorem forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) :
    (∀ i, x i ≤ 2) ↔ ∃ i j : Fin 3, i ≠ j ∧ x i = x j :=
  PaperLib.NumberTheory.Markoff.forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples hx

/-- Three-way equivalence characterizing when a positive Markoff triple `x` is singular. -/
theorem isSingularMarkoffTriple_tfae {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples) :
    List.TFAE
      [ IsSingularMarkoffTriple x,
        x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2],
        ∃ i j : Fin 3, i ≠ j ∧ x i = x j ] :=
  PaperLib.NumberTheory.Markoff.isSingularMarkoffTriple_tfae hx

/-- `(1, 1, 1)` is a singular Markoff triple. -/
theorem isSingularMarkoffTriple_one : IsSingularMarkoffTriple (1 : Fin 3 → ℤ) :=
  PaperLib.NumberTheory.Markoff.isSingularMarkoffTriple_one

/-- `![1, 1, 2]` is a singular Markoff triple. -/
theorem isSingularMarkoffTriple_one_one_two : IsSingularMarkoffTriple ![1, 1, 2] :=
  PaperLib.NumberTheory.Markoff.isSingularMarkoffTriple_one_one_two

/-- `![1, 5, 2]` is a non-singular positive Markoff triple. -/
theorem not_isSingularMarkoffTriple_one_five_two : ¬ IsSingularMarkoffTriple ![1, 5, 2] :=
  PaperLib.NumberTheory.Markoff.not_isSingularMarkoffTriple_one_five_two

/-- Every non-singular positive Markoff triple has pairwise distinct coordinates. -/
theorem injective_of_mem_positiveMarkoffTriples_of_not_isSingular {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (hns : ¬ IsSingularMarkoffTriple x) :
    Function.Injective x :=
  PaperLib.NumberTheory.Markoff.injective_of_mem_positiveMarkoffTriples_of_not_isSingular hx hns

/-- Every non-singular positive Markoff triple has a unique maximum coordinate `> 2`. -/
theorem existsUnique_max_gt_two_of_not_isSingular {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (hns : ¬ IsSingularMarkoffTriple x) :
    ∃! i : Fin 3, (∀ j, x j ≤ x i) ∧ 2 < x i :=
  PaperLib.NumberTheory.Markoff.existsUnique_max_gt_two_of_not_isSingular hx hns

/-- Quadratic residue witness for every positive Markoff triple coordinate. -/
theorem exists_modEq_and_dvd_sq_add_one {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples)
    (i : Fin 3) : ∃ p : ℤ, x (i + 1) * p ≡ x (i + 2) [ZMOD x i] ∧ x i ∣ p ^ 2 + 1 :=
  PaperLib.NumberTheory.Markoff.exists_modEq_and_dvd_sq_add_one hx i

/-- For every Markoff number `q`, there exists `p : ℤ` such that `q ∣ p ^ 2 + 1` and
`IsCoprime p q`. -/
theorem IsMarkoffNumber.exists_dvd_sq_add_one {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ p : ℤ, q ∣ p ^ 2 + 1 ∧ IsCoprime p q :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.exists_dvd_sq_add_one hq

/-- For every Markoff number `q`, `-1` is a square modulo `q` (in `ZMod q.natAbs`). -/
theorem IsMarkoffNumber.isSquare_neg_one_zmod {q : ℤ} (hq : IsMarkoffNumber q) :
    IsSquare (-1 : ZMod q.natAbs) :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.isSquare_neg_one_zmod hq

/-- Every odd prime `p` dividing a Markoff number `q` satisfies `p % 4 = 1`. -/
theorem IsMarkoffNumber.mod_four_eq_one_of_prime_dvd {q : ℤ} (hq : IsMarkoffNumber q)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : (p : ℤ) ∣ q) : p % 4 = 1 :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.mod_four_eq_one_of_prime_dvd hq hp hp2 hpd

/-- Every Markoff number is a sum of two natural-number squares. -/
theorem IsMarkoffNumber.exists_eq_sq_add_sq {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ a b : ℕ, q.natAbs = a ^ 2 + b ^ 2 :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.exists_eq_sq_add_sq hq

/-- No Markoff number is divisible by `4`. -/
theorem IsMarkoffNumber.not_four_dvd {q : ℤ} (hq : IsMarkoffNumber q) : ¬ (4 : ℤ) ∣ q :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.not_four_dvd hq

/-- No Markoff number is congruent to `3` modulo `4`. -/
theorem IsMarkoffNumber.mod_four_ne_three {q : ℤ} (hq : IsMarkoffNumber q) : q % 4 ≠ 3 :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.mod_four_ne_three hq

/-- Every Markoff number satisfies `q % 4 = 1` or `q % 4 = 2`. -/
theorem IsMarkoffNumber.mod_four_eq_one_or_two {q : ℤ} (hq : IsMarkoffNumber q) :
    q % 4 = 1 ∨ q % 4 = 2 :=
  PaperLib.NumberTheory.Markoff.IsMarkoffNumber.mod_four_eq_one_or_two hq

/-- No integer congruent to `3` modulo `4` is a Markoff number. -/
theorem not_isMarkoffNumber_of_mod_four_eq_three {q : ℤ} (hq : q % 4 = 3) :
    ¬ IsMarkoffNumber q :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_of_mod_four_eq_three hq

/-- `3` is not a Markoff number. -/
theorem not_isMarkoffNumber_three : ¬ IsMarkoffNumber 3 :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_three

/-- `4` is not a Markoff number. -/
theorem not_isMarkoffNumber_four : ¬ IsMarkoffNumber 4 :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_four

/-- `6` is not a Markoff number. -/
theorem not_isMarkoffNumber_six : ¬ IsMarkoffNumber 6 :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_six

/-- `7` is not a Markoff number. -/
theorem not_isMarkoffNumber_seven : ¬ IsMarkoffNumber 7 :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_seven

/-- `11` is not a Markoff number. -/
theorem not_isMarkoffNumber_eleven : ¬ IsMarkoffNumber 11 :=
  PaperLib.NumberTheory.Markoff.not_isMarkoffNumber_eleven

/-- Compatibility alias for `PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt`. -/
abbrev MarkoffUniquenessAt : ℤ → Prop := PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt

/-- Definitional equality for `TauCeti.MarkoffUniquenessAt`. -/
lemma markoffUniquenessAt_def (q : ℤ) :
    MarkoffUniquenessAt q =
      (∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
        (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
        (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0)) :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_def q

/-- Unfolding characterization of `TauCeti.MarkoffUniquenessAt`. -/
theorem markoffUniquenessAt_iff {q : ℤ} :
    MarkoffUniquenessAt q ↔
      ∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
        (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
        (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0) :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_iff

/-- Compatibility alias for `PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture`. -/
abbrev MarkoffUniquenessConjecture : Prop :=
  PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture

/-- Definitional equality for `TauCeti.MarkoffUniquenessConjecture`. -/
lemma markoffUniquenessConjecture_def :
    MarkoffUniquenessConjecture = (∀ q : ℤ, MarkoffUniquenessAt q) :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessConjecture_def

/-- Unfolding characterization of `TauCeti.MarkoffUniquenessConjecture`. -/
theorem markoffUniquenessConjecture_iff :
    MarkoffUniquenessConjecture ↔ ∀ q : ℤ, MarkoffUniquenessAt q :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessConjecture_iff

/-- Equivalence between `TauCeti.MarkoffUniquenessAt q` and uniqueness among ordered positive
solutions `0 < a ≤ b ≤ q`. -/
theorem markoffUniquenessAt_iff_ordered {q : ℤ} :
    MarkoffUniquenessAt q ↔
      ∀ a₁ b₁ a₂ b₂ : ℤ, 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ q → 0 < a₂ → a₂ ≤ b₂ → b₂ ≤ q →
        a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q →
        a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q →
        a₁ = a₂ ∧ b₁ = b₂ :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_iff_ordered

/-- Equivalence between `TauCeti.MarkoffUniquenessConjecture` and uniqueness among ordered positive
solutions. -/
theorem markoffUniquenessConjecture_iff_ordered :
    MarkoffUniquenessConjecture ↔
      ∀ a₁ b₁ a₂ b₂ q : ℤ, 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ q → 0 < a₂ → a₂ ≤ b₂ → b₂ ≤ q →
        a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q →
        a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q →
        a₁ = a₂ ∧ b₁ = b₂ :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessConjecture_iff_ordered

/-- Any integer that is not a Markoff number satisfies `MarkoffUniquenessAt` vacuously. -/
theorem markoffUniquenessAt_of_not_isMarkoffNumber {q : ℤ} (hq : ¬ IsMarkoffNumber q) :
    MarkoffUniquenessAt q :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_of_not_isMarkoffNumber hq

/-- Conditional consequence of Frobenius's conjecture for ordered triples. -/
theorem MarkoffUniquenessConjecture.unique_of_ordered (hconj : MarkoffUniquenessConjecture)
    {a₁ b₁ a₂ b₂ q : ℤ} (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hbq₁ : b₁ ≤ q)
    (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂) (hbq₂ : b₂ ≤ q)
    (heq₁ : a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q)
    (heq₂ : a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture.unique_of_ordered
    hconj ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂

/-- Unconditional base case: `1` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_one : MarkoffUniquenessAt 1 :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_one

/-- Unconditional base case: `2` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_two : MarkoffUniquenessAt 2 :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_two

/-- Unconditional base case: `5` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_five : MarkoffUniquenessAt 5 :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_five

/-- Unconditional base case: `13` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_thirteen : MarkoffUniquenessAt 13 :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_thirteen

/-- Unconditional base case: `29` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_twenty_nine : MarkoffUniquenessAt 29 :=
  PaperLib.NumberTheory.Markoff.markoffUniquenessAt_twenty_nine

end TauCeti
