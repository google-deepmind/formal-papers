/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.BlockDesign.TDesign

import Mathlib.Data.Set.Finite.Basic

/-!
# Arithmetic Admissibility and Canonical Steiner Exceptional Sets for `t`-Designs

Pure standard-Lean-axioms carrier and structural theory for combinatorial `t`-`(v, k, l)`-design
admissibility (`PaperLib.BlockDesign.IsTDesignAdmissible`), canonical Steiner exceptional sets
(`PaperLib.BlockDesign.steinerExceptionalSet`), and the constructive `1`-design quotient partition,
free of `PaperLib.Meta.Megatheorem`:

1. **Arithmetic Admissibility (`PaperLib.BlockDesign.IsTDesignAdmissible`)**: divisibility
   conditions `t ≤ k`, `k ≤ v`, `1 ≤ l`, and `(k - h).choose (t - h) ∣ l * (v - h).choose (t - h)`
   for `h < t` (equivalently `h ≤ t`), decidability, specializations at `t ∈ {0, 1, 2, 3}`,
   Steiner triple and quadruple congruence bridges, necessity for `Finset.IsTDesign`, and
   infinitude via factorial progressions `m * k.factorial + k`.
2. **Canonical Steiner Exceptional Sets (`PaperLib.BlockDesign.steinerExceptionalSet`)**: canonical
   subset `𝒳(k, t) ⊆ {v | IsTDesignAdmissible t v k 1}`, equivalence transport, set-difference
   characterizations on `Fin v` and arbitrary `[Fintype V]` ground types, canonical uniqueness,
   and constructive `1`-`(v, k, 1)`-designs for `k ∣ v`.

## Main definitions

- `PaperLib.BlockDesign.IsTDesignAdmissible`, `PaperLib.BlockDesign.isTDesignAdmissible_def`,
  `PaperLib.BlockDesign.isTDesignAdmissible_iff`,
  `PaperLib.BlockDesign.instDecidableIsTDesignAdmissible`.
- `PaperLib.BlockDesign.steinerExceptionalSet`, `PaperLib.BlockDesign.steinerExceptionalSet_def`,
  `PaperLib.BlockDesign.mem_steinerExceptionalSet_iff`.

## Main results

- `PaperLib.BlockDesign.isTDesignAdmissible_iff_forall_le`,
  `PaperLib.BlockDesign.IsTDesign.isTDesignAdmissible`,
  `PaperLib.BlockDesign.IsTDesign.isTDesignAdmissible_of_nonempty`,
  `PaperLib.BlockDesign.isTDesignAdmissible_two_three_one_iff`,
  `PaperLib.BlockDesign.isTDesignAdmissible_three_four_one_iff`,
  `PaperLib.BlockDesign.isTDesignAdmissible_mul_factorial_add`,
  `PaperLib.BlockDesign.infinite_setOf_isTDesignAdmissible`.
- `PaperLib.BlockDesign.steinerExceptionalSet_subset_admissible`,
  `PaperLib.BlockDesign.exists_nonempty_isTDesign_one_iff_mem_diff_steinerExceptionalSet`,
  `PaperLib.BlockDesign.exists_isTDesign_one_iff_mem_diff_steinerExceptionalSet`,
  `PaperLib.BlockDesign.eq_steinerExceptionalSet_of_iff`,
  `PaperLib.BlockDesign.exists_isTDesign_one_fin_of_dvd`,
  `PaperLib.BlockDesign.exists_isTDesign_one_of_dvd`.

## References

- T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, 2nd ed., Cambridge University Press,
  Cambridge, 1999, DOI: `10.1017/cbo9780511549533`.
- J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University
  Press, Cambridge, 2001, DOI: `10.1017/cbo9780511987045`.
- R. M. Wilson, "An existence theory for pairwise balanced designs, III: Proof of the existence
  conjectures," *Journal of Combinatorial Theory, Series A* **18** (1975), no. 1, 71–79,
  Theorem A, DOI: `10.1016/0097-3165(75)90067-9`.
-/

public section

namespace PaperLib.BlockDesign

open Finset

/-! ### Section 1: Arithmetic Admissibility and Infinitude of Admissible Orders -/

section Admissibility

/-- Arithmetic divisibility conditions for the existence of a `t`-`(v, k, l)`-design:
`t ≤ k`, `k ≤ v`, `1 ≤ l`, and `(k - h).choose (t - h) ∣ l * (v - h).choose (t - h)` for all
`h < t` (equivalently `h ≤ t`, since at `h = t` both binomial coefficients equal `1`). -/
@[expose] def IsTDesignAdmissible (t v k l : ℕ) : Prop :=
  t ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ ∀ h < t, (k - h).choose (t - h) ∣ l * (v - h).choose (t - h)

/-- Definitional unfolding of `PaperLib.BlockDesign.IsTDesignAdmissible`. -/
lemma isTDesignAdmissible_def (t v k l : ℕ) :
    IsTDesignAdmissible t v k l ↔
      t ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ ∀ h < t, (k - h).choose (t - h) ∣ l * (v - h).choose (t - h) :=
  Iff.rfl

/-- Characterization of `PaperLib.BlockDesign.IsTDesignAdmissible` into its parameter bounds and
divisibility conditions. -/
lemma isTDesignAdmissible_iff {t v k l : ℕ} :
    IsTDesignAdmissible t v k l ↔
      t ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ ∀ h < t, (k - h).choose (t - h) ∣ l * (v - h).choose (t - h) :=
  Iff.rfl

/-- Decidability of `PaperLib.BlockDesign.IsTDesignAdmissible` on natural-number parameters. -/
instance instDecidableIsTDesignAdmissible (t v k l : ℕ) :
    Decidable (IsTDesignAdmissible t v k l) := by
  rw [isTDesignAdmissible_def]
  exact inferInstance

/-- In an admissible parameter quadruple `(t, v, k, l)`, `t ≤ k`. -/
lemma IsTDesignAdmissible.le_block {t v k l : ℕ} (h : IsTDesignAdmissible t v k l) : t ≤ k := h.1

/-- In an admissible parameter quadruple `(t, v, k, l)`, `k ≤ v`. -/
lemma IsTDesignAdmissible.block_le {t v k l : ℕ} (h : IsTDesignAdmissible t v k l) : k ≤ v := h.2.1

/-- In an admissible parameter quadruple `(t, v, k, l)`, `t ≤ v`. -/
lemma IsTDesignAdmissible.le_ground {t v k l : ℕ} (h : IsTDesignAdmissible t v k l) : t ≤ v :=
  h.le_block.trans h.block_le

/-- In an admissible parameter quadruple `(t, v, k, l)`, `1 ≤ l`. -/
lemma IsTDesignAdmissible.one_le_index {t v k l : ℕ} (h : IsTDesignAdmissible t v k l) :
    1 ≤ l := h.2.2.1

/-- In an admissible parameter quadruple `(t, v, k, l)`, `0 < l`. -/
lemma IsTDesignAdmissible.index_pos {t v k l : ℕ} (h : IsTDesignAdmissible t v k l) : 0 < l :=
  h.one_le_index

/-- Subdesign divisibility condition of `PaperLib.BlockDesign.IsTDesignAdmissible` for `s < t`. -/
lemma IsTDesignAdmissible.choose_dvd_of_lt {t v k l s : ℕ} (h : IsTDesignAdmissible t v k l)
    (hs : s < t) : (k - s).choose (t - s) ∣ l * (v - s).choose (t - s) := h.2.2.2 s hs

/-- Subdesign divisibility condition of `PaperLib.BlockDesign.IsTDesignAdmissible` for all
`s ≤ t`. -/
lemma IsTDesignAdmissible.choose_dvd_of_le {t v k l s : ℕ} (h : IsTDesignAdmissible t v k l)
    (hs : s ≤ t) : (k - s).choose (t - s) ∣ l * (v - s).choose (t - s) := by
  rcases hs.eq_or_lt with rfl | hlt; · simp
  exact h.choose_dvd_of_lt hlt

/-- Equivalent formulation of `PaperLib.BlockDesign.IsTDesignAdmissible` quantifying over all
`h ≤ t` rather than `h < t`. -/
theorem isTDesignAdmissible_iff_forall_le {t v k l : ℕ} :
    IsTDesignAdmissible t v k l ↔
      t ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ ∀ h ≤ t, (k - h).choose (t - h) ∣ l * (v - h).choose (t - h) :=
  ⟨fun h ↦ ⟨h.le_block, h.block_le, h.one_le_index, fun _ hs ↦ h.choose_dvd_of_le hs⟩,
    fun ⟨htk, hkv, hl, hdvd⟩ ↦ ⟨htk, hkv, hl, fun s hs ↦ hdvd s hs.le⟩⟩

/-- Scaling the index `l` by any positive multiple preserves
`PaperLib.BlockDesign.IsTDesignAdmissible`. -/
theorem IsTDesignAdmissible.of_dvd_index {t v k l l' : ℕ} (h : IsTDesignAdmissible t v k l)
    (hl' : 1 ≤ l') (hdvd : l ∣ l') : IsTDesignAdmissible t v k l' := by
  rcases hdvd with ⟨c, rfl⟩
  refine ⟨h.le_block, h.block_le, hl', fun s hs ↦ ?_⟩
  rw [mul_right_comm l c]; exact dvd_mul_of_dvd_left (h.choose_dvd_of_lt hs) c

/-- At `t = 0`, `IsTDesignAdmissible 0 v k l` reduces to `k ≤ v ∧ 1 ≤ l`. -/
theorem isTDesignAdmissible_zero {v k l : ℕ} :
    IsTDesignAdmissible 0 v k l ↔ k ≤ v ∧ 1 ≤ l := by simp [isTDesignAdmissible_def]

/-- At `t = 1`, `IsTDesignAdmissible 1 v k l` reduces to `1 ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ k ∣ l * v`. -/
theorem isTDesignAdmissible_one {v k l : ℕ} :
    IsTDesignAdmissible 1 v k l ↔ 1 ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ k ∣ l * v := by
  rw [isTDesignAdmissible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by simpa using h 0 Nat.zero_lt_one, fun h s hs ↦ ?_⟩
  obtain rfl : s = 0 := by omega
  simpa using h

/-- At `t = 2`, `IsTDesignAdmissible 2 v k l` unfolds to the two BIBD divisibility conditions
`k.choose 2 ∣ l * v.choose 2` and `(k - 1) ∣ l * (v - 1)`. -/
theorem isTDesignAdmissible_two {v k l : ℕ} :
    IsTDesignAdmissible 2 v k l ↔
      2 ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ k.choose 2 ∣ l * v.choose 2 ∧ (k - 1) ∣ l * (v - 1) := by
  rw [isTDesignAdmissible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩, ?_⟩
  rintro ⟨h0, h1⟩ s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · simpa using h0
  · simpa using h1

/-- At `t = 3`, `IsTDesignAdmissible 3 v k l` unfolds to the three `3`-design divisibility
conditions at `h = 0, 1, 2`. -/
theorem isTDesignAdmissible_three {v k l : ℕ} :
    IsTDesignAdmissible 3 v k l ↔
      3 ≤ k ∧ k ≤ v ∧ 1 ≤ l ∧ k.choose 3 ∣ l * v.choose 3 ∧
        (k - 1).choose 2 ∣ l * (v - 1).choose 2 ∧ (k - 2) ∣ l * (v - 2) := by
  rw [isTDesignAdmissible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide),
      by simpa using h 2 (by decide)⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ s hs
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- When `t = k`, `IsTDesignAdmissible k v k l` holds whenever `k ≤ v` and `1 ≤ l`. -/
theorem isTDesignAdmissible_self {v k l : ℕ} (hkv : k ≤ v) (hl : 1 ≤ l) :
    IsTDesignAdmissible k v k l :=
  ⟨le_rfl, hkv, hl, fun _ _ ↦ by rw [Nat.choose_self]; exact one_dvd _⟩

/-- When `v = k`, `IsTDesignAdmissible t k k l` holds whenever `t ≤ k` and `1 ≤ l`. -/
theorem isTDesignAdmissible_self_ground {t k l : ℕ} (htk : t ≤ k) (hl : 1 ≤ l) :
    IsTDesignAdmissible t k k l :=
  ⟨htk, le_rfl, hl, fun _ _ ↦ dvd_mul_left _ _⟩

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    mul_comm] at hdesc
  simpa using hdesc.symm

private lemma six_mul_choose_three_eq (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdesc
  have hfac : (3 : ℕ).factorial = 6 := by decide
  have hcomm : (n - 2) * ((n - 1) * n) = n * (n - 1) * (n - 2) := by ring
  rw [hfac, hcomm] at hdesc
  exact hdesc.symm

/-- Bridge between `PaperLib.BlockDesign.IsTDesignAdmissible 2 v 3 1` and
`SteinerTriple.IsAdmissibleOrder v` (`v % 6 = 1 ∨ v % 6 = 3`). -/
theorem isTDesignAdmissible_two_three_one_iff {v : ℕ} :
    IsTDesignAdmissible 2 v 3 1 ↔ 3 ≤ v ∧ SteinerTriple.IsAdmissibleOrder v := by
  rw [isTDesignAdmissible_two, SteinerTriple.isAdmissibleOrder_iff]
  have hchoose3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [hchoose3, one_mul, one_mul]
  let q := v / 6
  have hdiv : 6 * q + v % 6 = v := Nat.div_add_mod v 6
  have h2 := two_mul_choose_two_eq v
  constructor
  · rintro ⟨-, h3v, -, ⟨c, hc⟩, hdvd2⟩
    refine ⟨h3v, ?_⟩
    obtain h0 | h1 | h2m | h3 | h4 | h5 :
        v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
    · omega
    · exact Or.inl h1
    · omega
    · exact Or.inr h3
    · omega
    · exfalso
      have hv : v = 6 * q + 5 := by omega
      have hv1 : v - 1 = 6 * q + 4 := by omega
      have hprod : v * (v - 1) = 6 * (6 * q * q + 9 * q + 3) + 2 := by rw [hv1, hv]; ring
      omega
  · rintro ⟨h3v, h1 | h3⟩
    · refine ⟨by decide, h3v, le_rfl, ?_, by omega⟩
      have hv : v = 6 * q + 1 := by omega
      have hv1 : v - 1 = 6 * q := by omega
      have hprod : v * (v - 1) = 6 * ((6 * q + 1) * q) := by rw [hv1, hv]; ring
      exact ⟨(6 * q + 1) * q, by omega⟩
    · refine ⟨by decide, h3v, le_rfl, ?_, by omega⟩
      have hv : v = 6 * q + 3 := by omega
      have hv1 : v - 1 = 6 * q + 2 := by omega
      have hprod : v * (v - 1) = 6 * ((2 * q + 1) * (3 * q + 1)) := by rw [hv1, hv]; ring
      exact ⟨(2 * q + 1) * (3 * q + 1), by omega⟩

/-- Hanani congruence characterization of Steiner quadruple admissibility:
`IsTDesignAdmissible 3 v 4 1` holds if and only if `4 ≤ v` and `v % 6 = 2 ∨ v % 6 = 4`. -/
theorem isTDesignAdmissible_three_four_one_iff {v : ℕ} :
    IsTDesignAdmissible 3 v 4 1 ↔ 4 ≤ v ∧ (v % 6 = 2 ∨ v % 6 = 4) := by
  rw [isTDesignAdmissible_three]
  have hc43 : (4 : ℕ).choose 3 = 4 := by decide
  have hc32 : (4 - 1 : ℕ).choose 2 = 3 := by decide
  rw [hc43, hc32, one_mul, one_mul, one_mul]
  let q := v / 6
  have hdiv : 6 * q + v % 6 = v := Nat.div_add_mod v 6
  have h2 := two_mul_choose_two_eq (v - 1)
  have hsub2 : v - 1 - 1 = v - 2 := by omega
  rw [hsub2] at h2
  have h6 := six_mul_choose_three_eq v
  constructor
  · rintro ⟨-, h4v, -, -, ⟨c, hc⟩, hdvd2⟩
    refine ⟨h4v, ?_⟩
    obtain h0 | h1 | h2m | h3 | h4 | h5 :
        v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
    · exfalso
      let r := q - 1
      have hs1 : v - 1 = 6 * r + 5 := by omega
      have hs2 : v - 2 = 6 * r + 4 := by omega
      have hprod : (v - 1) * (v - 2) = 6 * (6 * r * r + 9 * r + 3) + 2 := by rw [hs1, hs2]; ring
      omega
    · omega
    · exact Or.inl h2m
    · omega
    · exact Or.inr h4
    · omega
  · rintro ⟨h4v, h2m | h4⟩
    · refine ⟨by decide, h4v, le_rfl, ?_, ?_, by omega⟩
      · have hv : v = 6 * q + 2 := by omega
        have hs1 : v - 1 = 6 * q + 1 := by omega
        have hs2 : v - 2 = 6 * q := by omega
        obtain ⟨u, hu⟩ : 2 ∣ q * (3 * q + 1) := by
          rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (3 * q + 1), by rw [ht]; ring⟩
          · exact ⟨q * (3 * t + 2), by rw [ht]; ring⟩
        have h24 : v * (v - 1) * (v - 2) = 24 * (u * (6 * q + 1)) := by
          calc v * (v - 1) * (v - 2) = 12 * (q * (3 * q + 1)) * (6 * q + 1) := by
                rw [hs2, hs1, hv]; ring
            _ = 24 * (u * (6 * q + 1)) := by rw [hu]; ring
        exact ⟨u * (6 * q + 1), by omega⟩
      · have hs1 : v - 1 = 6 * q + 1 := by omega
        have hs2 : v - 2 = 6 * q := by omega
        have hprod : (v - 1) * (v - 2) = 6 * ((6 * q + 1) * q) := by rw [hs2, hs1]; ring
        exact ⟨(6 * q + 1) * q, by omega⟩
    · refine ⟨by decide, h4v, le_rfl, ?_, ?_, by omega⟩
      · have hv : v = 6 * q + 4 := by omega
        have hs1 : v - 1 = 6 * q + 3 := by omega
        have hs2 : v - 2 = 6 * q + 2 := by omega
        obtain ⟨u, hu⟩ : 2 ∣ (3 * q + 2) * (3 * q + 1) := by
          rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨(3 * t + 1) * (3 * q + 1), by rw [ht]; ring⟩
          · exact ⟨(3 * q + 2) * (3 * t + 2), by rw [ht]; ring⟩
        have h24 : v * (v - 1) * (v - 2) = 24 * (u * (2 * q + 1)) := by
          calc v * (v - 1) * (v - 2) = 12 * ((3 * q + 2) * (3 * q + 1)) * (2 * q + 1) := by
                rw [hs2, hs1, hv]; ring
            _ = 24 * (u * (2 * q + 1)) := by rw [hu]; ring
        exact ⟨u * (2 * q + 1), by omega⟩
      · have hs1 : v - 1 = 6 * q + 3 := by omega
        have hs2 : v - 2 = 6 * q + 2 := by omega
        have hprod : (v - 1) * (v - 2) = 6 * ((2 * q + 1) * (3 * q + 1)) := by rw [hs2, hs1]; ring
        exact ⟨(2 * q + 1) * (3 * q + 1), by omega⟩

/-- Necessity of `PaperLib.BlockDesign.IsTDesignAdmissible`: any `t`-`(v, k, l)`-design with
`t ≤ v` satisfies all arithmetic divisibility and parameter conditions. -/
theorem IsTDesign.isTDesignAdmissible {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (htv : t ≤ v) :
    IsTDesignAdmissible t v k l := by
  obtain ⟨htk, hkv⟩ := hB.le_of_isTDesign htv
  exact ⟨htk, hkv, hB.pos, fun h hh ↦ hB.choose_dvd_mul_choose hh.le (hh.le.trans htv)⟩

/-- Necessity of `PaperLib.BlockDesign.IsTDesignAdmissible` for any nonempty
`t`-`(v, k, l)`-design when `t ≤ k`. -/
theorem IsTDesign.isTDesignAdmissible_of_nonempty {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (hne : B.Nonempty) (htk : t ≤ k) :
    IsTDesignAdmissible t v k l := by
  classical
  obtain ⟨β, hβ⟩ := hne
  have hkv : k ≤ v := by
    have hcard : #(univ : Finset V) = v := by simp [hB.card_ground]
    exact hB.card_block hβ ▸ hcard ▸ card_le_card (subset_univ β)
  exact IsTDesign.isTDesignAdmissible hB (htk.trans hkv)

private lemma exists_descFactorial_add_eq (M a r : ℕ) (hr : r ≤ a) :
    ∃ q : ℕ, (M + a).descFactorial r = q * M + a.descFactorial r := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hr)
    refine ⟨M * q + q * (a - r) + a.descFactorial r, ?_⟩
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.add_sub_assoc (Nat.le_of_succ_le hr) M, hq]
    ring

/-- Every order in the factorial progression `m * k.factorial + k` (`m : ℕ`) is admissible for
strength `t ≤ k` and index `1 ≤ l`. -/
theorem isTDesignAdmissible_mul_factorial_add {t k l : ℕ} (htk : t ≤ k) (hl : 1 ≤ l) (m : ℕ) :
    IsTDesignAdmissible t (m * k.factorial + k) k l := by
  refine ⟨htk, Nat.le_add_left k _, hl, fun h hh ↦ ?_⟩
  have hra : t - h ≤ k - h := Nat.sub_le_sub_right htk h
  rw [Nat.add_sub_assoc (hh.le.trans htk) (m * k.factorial)]
  obtain ⟨q, hq⟩ := exists_descFactorial_add_eq (m * k.factorial) (k - h) (t - h) hra
  have hdvd_fac : (k - h).descFactorial (t - h) ∣ k.factorial := by
    have h1 : (k - h).descFactorial (t - h) ∣ (k - h).factorial := by
      refine ⟨(k - h - (t - h)).factorial, ?_⟩
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have := (Nat.choose_mul_factorial_mul_factorial hra).symm; linarith
    exact h1.trans (Nat.factorial_dvd_factorial (Nat.sub_le k h))
  have hdvd_desc :
      (k - h).descFactorial (t - h) ∣ (m * k.factorial + (k - h)).descFactorial (t - h) := by
    rw [hq]; exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd_fac m) q) dvd_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at hdvd_desc
  exact dvd_mul_of_dvd_right
    ((Nat.mul_dvd_mul_iff_left (Nat.factorial_pos (t - h))).mp hdvd_desc) l

/-- For every `t ≤ k` and `1 ≤ l`, the set of admissible orders `{v | IsTDesignAdmissible t v k l}`
is infinite. -/
theorem infinite_setOf_isTDesignAdmissible {t k l : ℕ} (htk : t ≤ k) (hl : 1 ≤ l) :
    {v : ℕ | IsTDesignAdmissible t v k l}.Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ m * k.factorial + k) := fun m₁ m₂ heq ↦
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (Nat.add_right_cancel heq)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩; exact isTDesignAdmissible_mul_factorial_add htk hl m

end Admissibility

/-! ### Section 2: Canonical Steiner Exceptional Set `𝒳(k, t)` and `1`-Design Partition -/

section SteinerExceptionalSet

/-- Transport characterization: on any finite type `V` with `Fintype.card V = v`, a
`t`-`(v, k, l)`-design exists on `V` if and only if one exists on `Fin v`. -/
theorem exists_isTDesign_iff_fin {V : Type*} [Fintype V] {t v k l : ℕ} (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), B.IsTDesign t v k l) ↔
      ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k l := by
  let e : V ≃ Fin v := Fintype.equivFinOfCardEq hV
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding, e.isTDesign_map hB⟩,
    fun ⟨B, hB⟩ ↦ ⟨B.map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding,
      e.symm.isTDesign_map hB⟩⟩

/-- Transport characterization for nonempty `t`-`(v, k, l)`-designs between `V` and `Fin v`. -/
theorem exists_nonempty_isTDesign_iff_fin {V : Type*} [Fintype V] {t v k l : ℕ}
    (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), B.Nonempty ∧ B.IsTDesign t v k l) ↔
      ∃ B : Finset (Finset (Fin v)), B.Nonempty ∧ B.IsTDesign t v k l := by
  let e : V ≃ Fin v := Fintype.equivFinOfCardEq hV
  refine ⟨fun ⟨B, hne, hB⟩ ↦ ⟨B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
    hne.map, e.isTDesign_map hB⟩, fun ⟨B, hne, hB⟩ ↦
    ⟨B.map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding,
      hne.map, e.symm.isTDesign_map hB⟩⟩

/-- The canonical set `𝒳(k, t)` of exceptional orders `v` satisfying the Steiner divisibility
conditions (`IsTDesignAdmissible t v k 1`) for which no `t`-`(v, k, 1)`-design exists on `Fin v`. -/
@[expose] def steinerExceptionalSet (k t : ℕ) : Set ℕ :=
  {v : ℕ | IsTDesignAdmissible t v k 1 ∧ ¬ ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k 1}

/-- Definitional unfolding of `PaperLib.BlockDesign.steinerExceptionalSet`. -/
lemma steinerExceptionalSet_def (k t : ℕ) :
    steinerExceptionalSet k t =
      {v : ℕ | IsTDesignAdmissible t v k 1 ∧
        ¬ ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k 1} := rfl

/-- Membership characterization for `PaperLib.BlockDesign.steinerExceptionalSet`. -/
lemma mem_steinerExceptionalSet_iff {k t v : ℕ} :
    v ∈ steinerExceptionalSet k t ↔
      IsTDesignAdmissible t v k 1 ∧ ¬ ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k 1 := Iff.rfl

/-- Every order in `PaperLib.BlockDesign.steinerExceptionalSet k t` is Steiner-admissible. -/
theorem steinerExceptionalSet_subset_admissible (k t : ℕ) :
    steinerExceptionalSet k t ⊆ {v : ℕ | IsTDesignAdmissible t v k 1} := fun _ hv ↦ hv.1

/-- All-orders characterization on `Fin v`: for `t ≤ k`, a nonempty `t`-`(v, k, 1)`-design exists on
`Fin v` if and only if `v` lies in `{v | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t`.
Requiring `B.Nonempty` rules out the vacuous empty family `B = ∅` when `v < t`. -/
theorem exists_nonempty_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet {k t v : ℕ}
    (htk : t ≤ k) :
    (∃ B : Finset (Finset (Fin v)), B.Nonempty ∧ B.IsTDesign t v k 1) ↔
      v ∈ {v : ℕ | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t := by
  rw [Set.mem_sdiff, Set.mem_ofPred_eq, mem_steinerExceptionalSet_iff]
  refine ⟨fun ⟨B, hne, hB⟩ ↦ ⟨IsTDesign.isTDesignAdmissible_of_nonempty hB hne htk,
    fun ⟨_, hnot⟩ ↦ hnot ⟨B, hB⟩⟩, fun ⟨hadm, hnot⟩ ↦ ?_⟩
  rw [not_and, not_not] at hnot
  obtain ⟨B, hB⟩ := hnot hadm; exact ⟨B, hB.nonempty hadm.le_ground, hB⟩

/-- All-orders characterization on any finite ground type `V` (`Fintype.card V = v`): for `t ≤ k`,
a nonempty `t`-`(v, k, 1)`-design exists on `V` if and only if `v` lies in
`{v | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t`. -/
theorem exists_nonempty_isTDesign_one_iff_mem_diff_steinerExceptionalSet {V : Type*} [Fintype V]
    {k t v : ℕ} (htk : t ≤ k) (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), B.Nonempty ∧ B.IsTDesign t v k 1) ↔
      v ∈ {v : ℕ | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t :=
  (exists_nonempty_isTDesign_iff_fin hV).trans
    (exists_nonempty_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet htk)

/-- For `t ≤ v`, a `t`-`(v, k, 1)`-design exists on `Fin v` if and only if `v` lies in
`{v | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t`. -/
theorem exists_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet {k t v : ℕ} (htv : t ≤ v) :
    (∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k 1) ↔
      v ∈ {v : ℕ | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t := by
  rw [Set.mem_sdiff, Set.mem_ofPred_eq, mem_steinerExceptionalSet_iff]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨IsTDesign.isTDesignAdmissible hB htv, fun ⟨_, hnot⟩ ↦ hnot ⟨B, hB⟩⟩,
    fun ⟨hadm, hnot⟩ ↦ ?_⟩
  rw [not_and, not_not] at hnot; exact hnot hadm

/-- For `t ≤ v` and `Fintype.card V = v`, a `t`-`(v, k, 1)`-design exists on `V` if and only if `v`
lies in `{v | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t`. -/
theorem exists_isTDesign_one_iff_mem_diff_steinerExceptionalSet {V : Type*} [Fintype V]
    {k t v : ℕ} (htv : t ≤ v) (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), B.IsTDesign t v k 1) ↔
      v ∈ {v : ℕ | IsTDesignAdmissible t v k 1} \ steinerExceptionalSet k t :=
  (exists_isTDesign_iff_fin hV).trans
    (exists_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet htv)

/-- Canonical uniqueness of `PaperLib.BlockDesign.steinerExceptionalSet k t` (`t ≤ k`): any subset
`X ⊆ {v | IsTDesignAdmissible t v k 1}` whose complement inside `{v | IsTDesignAdmissible t v k 1}`
characterizes nonempty `t`-`(v, k, 1)`-design existence equals `steinerExceptionalSet k t`. -/
theorem eq_steinerExceptionalSet_of_iff {k t : ℕ} (htk : t ≤ k) {X : Set ℕ}
    (hXsub : X ⊆ {v : ℕ | IsTDesignAdmissible t v k 1})
    (hiff : ∀ v : ℕ, (∃ B : Finset (Finset (Fin v)), B.Nonempty ∧ B.IsTDesign t v k 1) ↔
      v ∈ {v : ℕ | IsTDesignAdmissible t v k 1} \ X) :
    X = steinerExceptionalSet k t := by
  ext v
  have hcanon := exists_nonempty_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet (v := v) htk
  rw [hiff v] at hcanon
  refine ⟨fun hvX ↦ ?_, fun hvS ↦ ?_⟩
  · by_contra hvnot; exact ((hcanon.mpr ⟨hXsub hvX, hvnot⟩).2) hvX
  · by_contra hvnot
    exact ((hcanon.mp ⟨steinerExceptionalSet_subset_admissible k t hvS, hvnot⟩).2) hvS

private def quotientPartBlock (k v : ℕ) (i : Fin (v / k)) : Finset (Fin v) :=
  (univ : Finset (Fin v)).filter (fun x ↦ x.val / k = i.val)

private lemma card_quotientPartBlock {k v : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ v) (i : Fin (v / k)) :
    #(quotientPartBlock k v i) = k := by
  have hmul : v / k * k = v := Nat.div_mul_cancel hdvd
  have hbij : #(univ : Finset (Fin k)) = #(quotientPartBlock k v i) := by
    refine card_bij (fun (j : Fin k) _ ↦ ⟨i.val * k + j.val, ?_⟩) ?_ ?_ ?_
    · have hle : (i.val + 1) * k ≤ v / k * k := Nat.mul_le_mul_right k i.isLt
      have := j.isLt; linarith
    · intro j _
      simp only [quotientPartBlock, mem_filter, mem_univ, true_and]
      rw [mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_zero_iff.mpr (Or.inr j.isLt), add_zero]
    · intro j₁ _ j₂ _ heq; simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega)
    · intro x hx
      simp only [quotientPartBlock, mem_filter, mem_univ, true_and] at hx
      refine ⟨⟨x.val % k, Nat.mod_lt x.val hk⟩, mem_univ _, Fin.ext ?_⟩
      dsimp only; rw [← hx, mul_comm, Nat.div_add_mod]
  simpa using hbij.symm

private lemma quotientPartBlock_injective {k v : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ v) :
    Function.Injective (quotientPartBlock k v) := by
  have hmul : v / k * k = v := Nat.div_mul_cancel hdvd
  intro i₁ i₂ heq
  have hxlt : i₁.val * k < v := by
    have hle : (i₁.val + 1) * k ≤ v / k * k := Nat.mul_le_mul_right k i₁.isLt; linarith
  let x : Fin v := ⟨i₁.val * k, hxlt⟩
  have hx₁ : x ∈ quotientPartBlock k v i₁ := by simp [quotientPartBlock, x, Nat.mul_div_left _ hk]
  rw [heq] at hx₁
  simp only [quotientPartBlock, mem_filter, mem_univ, true_and, x, Nat.mul_div_left _ hk] at hx₁
  exact Fin.ext hx₁

/-- Explicit partition construction: whenever `1 ≤ k` and `k ∣ v`, `Fin v` admits a
`1`-`(v, k, 1)`-design whose blocks partition `Fin v` into `v / k` intervals of size `k`. -/
theorem exists_isTDesign_one_fin_of_dvd {k v : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ v) :
    ∃ B : Finset (Finset (Fin v)), B.IsTDesign 1 v k 1 := by
  have hmul : v / k * k = v := Nat.div_mul_cancel hdvd
  let emb : Fin (v / k) ↪ Finset (Fin v) :=
    ⟨quotientPartBlock k v, quotientPartBlock_injective hk hdvd⟩
  refine ⟨(univ : Finset (Fin (v / k))).map emb, isTDesign_iff.mpr ⟨Fintype.card_fin v, Nat.one_pos,
    ?_, ?_⟩⟩
  · intro β hβ; rcases mem_map.mp hβ with ⟨i, -, rfl⟩; exact card_quotientPartBlock hk hdvd i
  · intro T hT
    obtain ⟨x, rfl⟩ := card_eq_one.mp hT
    let i₀ : Fin (v / k) := ⟨x.val / k, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact x.isLt)⟩
    have hfilt : ((univ : Finset (Fin (v / k))).map emb).filter ({x} ⊆ ·) = {emb i₀} := by
      ext β
      simp only [mem_filter, mem_map, mem_univ, true_and, singleton_subset_iff, mem_singleton]
      refine ⟨?_, fun h ↦ h ▸ ⟨⟨i₀, rfl⟩, by simp [emb, quotientPartBlock, i₀]⟩⟩
      rintro ⟨⟨i, rfl⟩, hx⟩
      simp only [emb, Function.Embedding.coeFn_mk, quotientPartBlock, mem_filter, mem_univ,
        true_and] at hx
      exact congrArg emb (Fin.ext hx.symm)
    rw [hfilt, card_singleton]

/-- Whenever `1 ≤ k`, `k ∣ v`, and `Fintype.card V = v`, there exists a `1`-`(v, k, 1)`-design on
`V`. -/
theorem exists_isTDesign_one_of_dvd {V : Type*} [Fintype V] {k v : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ v)
    (hV : Fintype.card V = v) :
    ∃ B : Finset (Finset V), B.IsTDesign 1 v k 1 :=
  (exists_isTDesign_iff_fin hV).mpr (exists_isTDesign_one_fin_of_dvd hk hdvd)

end SteinerExceptionalSet

end PaperLib.BlockDesign
