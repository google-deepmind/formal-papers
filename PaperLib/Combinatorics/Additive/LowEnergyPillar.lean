/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.SchoenBSG
import PaperLib.Combinatorics.Additive.LowEnergy.Decomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shakan and Rudnev–Shkredov–Stevens Low-Energy Subset Pillar

This module proves Shakan's polynomial low-energy subset theorem over `ℝ`
(`Finset.shakan_low_energy_subset`, refining Rudnev–Shkredov–Stevens) unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) from the `71 / 26` low-energy
partition (`PaperLib.Finset.exists_partition_addEnergy_and_mulEnergy_le_rpow`), derives the
`11 / 4` Rudnev–Shkredov–Stevens–Shakan bound (`Finset.rudnev_shkredov_stevens_low_energy_subset`)
and its disjunctive natural-cardinality form, and establishes three companion results: the
Balog–Wooley `3 - 1 / 25` low-energy subset base case, the necessity of passing to a proper subset
`A' ⊆ A` at exponent `11 / 4`, and the universal `β ≥ 2` lower threshold on the energy exponent.

## Main declarations

* `Finset.shakan_low_energy_subset`: Shakan's low-energy subset bound
  `min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ (71 / 26 + δ)` for any `δ > 0` on a subset
  `A' ⊆ A` of cardinality `(#A : ℝ) / 2 ≤ (#A' : ℝ)`.
* `Finset.rudnev_shkredov_stevens_low_energy_subset`: `11 / 4` low-energy subset corollary
  obtained by specializing `Finset.shakan_low_energy_subset` at `δ = 1 / 52`.
* `Finset.exists_subset_half_card_addEnergy_or_mulEnergy_le`: disjunctive natural-cardinality
  corollary `#A ≤ 2 * #A'` with `(E[A'] : ℝ) ≤ C * (#A : ℝ) ^ (11 / 4)` or
  `(Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ (11 / 4)`.
* `Finset.exists_subset_half_card_min_energy_le_balog_wooley`: unconditional `3 - 1 / 25` base
  case deduced from the Balog–Wooley low-energy decomposition under standard Lean axioms.
* `Finset.exists_finset_min_energy_self_gt_rpow_eleven_fourths`: hypothesis sharpness showing
  that `min (E[A] : ℝ) (Eₘ[A] : ℝ)` on the full set `A` can exceed `C * (#A : ℝ) ^ (11 / 4)`
  under standard Lean axioms.
* `Finset.exists_finset_forall_half_card_min_energy_gt_of_lt_two`: lower-threshold sharpness
  showing that no exponent `β < 2` can hold on half-sized subsets under standard Lean axioms.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### 1. Shakan and Rudnev–Shkredov–Stevens Low-Energy Subset Theorems -/

/-- **Shakan Low-Energy Subset Theorem** (Shakan 2019, *Math. Proc. Cambridge Philos. Soc.* 167(3),
599–617; refining Rudnev, Shkredov, and Stevens 2020, *Rev. Mat. Iberoam.* 36(1), 207–232):
for every `δ > 0`, there exists a constant `C > 0` such that every finite subset `A ⊆ ℝ` contains
a subset `A' ⊆ A` of cardinality `(#A : ℝ) / 2 ≤ (#A' : ℝ)` satisfying
`min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26 + δ)`. -/
theorem shakan_low_energy_subset {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
      (#A : ℝ) / 2 ≤ (#A' : ℝ) ∧
        min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26 + δ) := by
  obtain ⟨C, hC, hpart⟩ := PaperLib.Finset.exists_partition_addEnergy_and_mulEnergy_le_rpow
  refine ⟨C, hC, fun A ↦ ?_⟩
  by_cases hA : A.Nonempty
  · have hA_one : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr hA.card_pos
    have hrpow_δ : (#A : ℝ) ^ ((71 : ℝ) / 26) ≤ (#A : ℝ) ^ ((71 : ℝ) / 26 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hA_one (by linarith)
    have hCrpow : C * (#A : ℝ) ^ ((71 : ℝ) / 26) ≤ C * (#A : ℝ) ^ ((71 : ℝ) / 26 + δ) :=
      mul_le_mul_of_nonneg_left hrpow_δ hC.le
    obtain ⟨B, C', hdisj, hunion, hEB, hEC'⟩ := hpart A
    have hcard_nat : #A = #B + #C' := by
      rw [← hunion, card_union_of_disjoint hdisj]
    have hcard_real : (#A : ℝ) = (#B : ℝ) + (#C' : ℝ) := by exact_mod_cast hcard_nat
    by_cases hB : (#A : ℝ) / 2 ≤ (#B : ℝ)
    · exact ⟨B, hunion ▸ subset_union_left, hB, ((min_le_left _ _).trans hEB).trans hCrpow⟩
    · have hC'_half : (#A : ℝ) / 2 ≤ (#C' : ℝ) := by linarith
      exact ⟨C', hunion ▸ subset_union_right, hC'_half,
        ((min_le_right _ _).trans hEC').trans hCrpow⟩
  · rw [not_nonempty_iff_eq_empty.mp hA]
    refine ⟨∅, Subset.rfl, by norm_num, ?_⟩
    simp only [addEnergy_empty_left, mulEnergy_empty_left, Nat.cast_zero, min_self, card_empty]
    have hpos_exp : (0 : ℝ) < (71 : ℝ) / 26 + δ := by linarith
    rw [Real.zero_rpow hpos_exp.ne', mul_zero]

/-- **Rudnev–Shkredov–Stevens–Shakan Low-Energy Subset Theorem** (Rudnev, Shkredov, and Stevens
2020, *Rev. Mat. Iberoam.* 36(1), 207–232; Shakan 2019, *Math. Proc. Cambridge Philos. Soc.*
167(3), 599–617): there exists an absolute constant `C > 0` such that every finite subset
`A ⊆ ℝ` contains a subset `A' ⊆ A` of cardinality `(#A : ℝ) / 2 ≤ (#A' : ℝ)` satisfying
`min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4)`. -/
theorem rudnev_shkredov_stevens_low_energy_subset :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
      (#A : ℝ) / 2 ≤ (#A' : ℝ) ∧
        min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4) := by
  have h := shakan_low_energy_subset (δ := (1 : ℝ) / 52) (by norm_num)
  rwa [show (71 : ℝ) / 26 + (1 : ℝ) / 52 = (11 : ℝ) / 4 by norm_num] at h

/-- Disjunctive natural-cardinality form of `Finset.rudnev_shkredov_stevens_low_energy_subset`:
there exists an absolute constant `C > 0` such that every finite subset `A ⊆ ℝ` contains a subset
`A' ⊆ A` with `#A ≤ 2 * #A'` satisfying `(E[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4)` or
`(Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4)`. -/
theorem exists_subset_half_card_addEnergy_or_mulEnergy_le :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
      #A ≤ 2 * #A' ∧
        ((E[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4) ∨
          (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((11 : ℝ) / 4)) := by
  obtain ⟨C, hC, hRSS⟩ := rudnev_shkredov_stevens_low_energy_subset
  refine ⟨C, hC, fun A ↦ ?_⟩
  obtain ⟨A', hA'A, hcard, hmin⟩ := hRSS A
  have hcard_real : (#A : ℝ) ≤ ((2 * #A' : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨A', hA'A, Nat.cast_le.mp hcard_real, min_le_iff.mp hmin⟩

/-! ### 2. Unconditional Balog–Wooley Base Case and Sharpness Bounds -/

/-- Unconditional Balog–Wooley base case for low-energy subsets under standard Lean axioms: there
exists an absolute constant `C > 0` such that every finite subset `A ⊆ ℝ` contains a subset
`A' ⊆ A` of cardinality `(#A : ℝ) / 2 ≤ (#A' : ℝ)` satisfying
`min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25)`. -/
theorem exists_subset_half_card_min_energy_le_balog_wooley :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
      (#A : ℝ) / 2 ≤ (#A' : ℝ) ∧
        min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
  obtain ⟨C, hC, hBW⟩ := balog_wooley_energy_decomp
  refine ⟨C, hC, fun A ↦ ?_⟩
  obtain ⟨B, C', hdisj, hunion, hEB, hEC'⟩ := hBW A
  have hcard_nat : #A = #B + #C' := by
    rw [← hunion, card_union_of_disjoint hdisj]
  have hcard_real : (#A : ℝ) = (#B : ℝ) + (#C' : ℝ) := by
    exact_mod_cast hcard_nat
  by_cases hB : (#A : ℝ) / 2 ≤ (#B : ℝ)
  · refine ⟨B, hunion ▸ subset_union_left, hB, ?_⟩
    exact (min_le_left _ _).trans hEB
  · have hC'_half : (#A : ℝ) / 2 ≤ (#C' : ℝ) := by linarith
    have hC'A : C' ⊆ A := hunion ▸ subset_union_right
    have hC'_le_A : (#C' : ℝ) ≤ (#A : ℝ) := by
      exact_mod_cast card_le_card hC'A
    have hrpow : (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) ≤ (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) :=
      Real.rpow_le_rpow (Nat.cast_nonneg #C') hC'_le_A (by norm_num)
    refine ⟨C', hC'A, hC'_half, ?_⟩
    calc
      min (E[C'] : ℝ) (Eₘ[C'] : ℝ) ≤ (Eₘ[C'] : ℝ) := min_le_right _ _
      _ ≤ C * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := hEC'
      _ ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) :=
        mul_le_mul_of_nonneg_left hrpow hC.le

private theorem card_pow_three_le_two_mul_addEnergy_image_Icc {n : ℕ} (hn : 1 ≤ n) :
    n ^ 3 ≤ 2 * E[(Finset.Icc 1 n).image (Nat.cast : ℕ → ℝ)] := by
  let P : Finset ℝ := (Finset.Icc 1 n).image Nat.cast
  have hP_card : #P = n := by
    rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hPP_sub : P + P ⊆ (Finset.Icc 2 (2 * n)).image Nat.cast := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [mem_Icc] at hi hj
    rw [← Nat.cast_add]
    exact mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hPP_card : #(P + P) ≤ 2 * n := by
    calc
      #(P + P) ≤ #((Finset.Icc 2 (2 * n)).image (Nat.cast : ℕ → ℝ)) := card_le_card hPP_sub
      _ ≤ #(Finset.Icc 2 (2 * n)) := card_image_le
      _ ≤ 2 * n := by
        rw [Nat.card_Icc]
        omega
  have hcs : n * n ^ 3 ≤ n * (2 * E[P]) := by
    calc
      n * n ^ 3 = #P ^ 2 * #P ^ 2 := by
        rw [hP_card]
        ring
      _ ≤ #(P + P) * E[P] := le_card_add_mul_addEnergy P P
      _ ≤ (2 * n) * E[P] := Nat.mul_le_mul_right _ hPP_card
      _ = n * (2 * E[P]) := by ring
  exact Nat.le_of_mul_le_mul_left hcs (by omega)

private theorem card_pow_three_le_two_mul_mulEnergy_image_two_pow_Icc {n : ℕ} (hn : 1 ≤ n) :
    n ^ 3 ≤ 2 * Eₘ[(Finset.Icc 1 n).image (fun k : ℕ ↦ (2 : ℝ) ^ k)] := by
  let G : Finset ℝ := (Finset.Icc 1 n).image (fun k : ℕ ↦ (2 : ℝ) ^ k)
  have hinj : Function.Injective (fun k : ℕ ↦ (2 : ℝ) ^ k) :=
    StrictMono.injective (fun a b hab ↦ pow_lt_pow_right₀ (by norm_num) hab)
  have hG_card : #G = n := by
    rw [card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  have hGG_sub : G * G ⊆ (Finset.Icc 2 (2 * n)).image (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [mem_Icc] at hi hj
    rw [← pow_add]
    exact mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hGG_card : #(G * G) ≤ 2 * n := by
    calc
      #(G * G) ≤ #((Finset.Icc 2 (2 * n)).image (fun k : ℕ ↦ (2 : ℝ) ^ k)) :=
        card_le_card hGG_sub
      _ ≤ #(Finset.Icc 2 (2 * n)) := card_image_le
      _ ≤ 2 * n := by
        rw [Nat.card_Icc]
        omega
  have hcs : n * n ^ 3 ≤ n * (2 * Eₘ[G]) := by
    calc
      n * n ^ 3 = #G ^ 2 * #G ^ 2 := by
        rw [hG_card]
        ring
      _ ≤ #(G * G) * Eₘ[G] := le_card_mul_mul_mulEnergy G G
      _ ≤ (2 * n) * Eₘ[G] := Nat.mul_le_mul_right _ hGG_card
      _ = n * (2 * Eₘ[G]) := by ring
  exact Nat.le_of_mul_le_mul_left hcs (by omega)

/-- Hypothesis sharpness for `Finset.rudnev_shkredov_stevens_low_energy_subset` under standard
Lean axioms: passing to a proper subset `A' ⊆ A` is essential, as for every `C > 0` there exists
a nonempty finite subset `A ⊆ ℝ` with
`C * (#A : ℝ) ^ ((11 : ℝ) / 4) < min (E[A] : ℝ) (Eₘ[A] : ℝ)` (constructed as the union of an
arithmetic progression and a geometric progression). -/
theorem exists_finset_min_energy_self_gt_rpow_eleven_fourths {C : ℝ} (hC : 0 < C) :
    ∃ A : Finset ℝ, A.Nonempty ∧
      C * (#A : ℝ) ^ ((11 : ℝ) / 4) < min (E[A] : ℝ) (Eₘ[A] : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4096 * C)
  let m : ℕ := max M 1
  have hm1 : 1 ≤ m := le_max_right M 1
  have _hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hCm : 4096 * C < (m : ℝ) := hM.trans_le (by exact_mod_cast le_max_left M 1)
  let n : ℕ := m ^ 4
  have hn1 : 1 ≤ n := Nat.one_le_pow 4 m (by omega)
  let P : Finset ℝ := (Finset.Icc 1 n).image Nat.cast
  let G : Finset ℝ := (Finset.Icc 1 n).image (fun k : ℕ ↦ (2 : ℝ) ^ k)
  let A : Finset ℝ := P ∪ G
  have hAne : A.Nonempty := by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn1⟩
    exact ⟨(1 : ℕ), subset_union_left (mem_image_of_mem _ h1)⟩
  have hA_card : #A ≤ 2 * n := by
    have hP_le : #P ≤ n := card_image_le.trans (by
      rw [Nat.card_Icc]
      omega)
    have hG_le : #G ≤ n := card_image_le.trans (by
      rw [Nat.card_Icc]
      omega)
    have hunion : #A ≤ #P + #G := card_union_le P G
    omega
  have hA_le_pow4 : (#A : ℝ) ≤ (2 * (m : ℝ)) ^ 4 := by
    have hA_cast : (#A : ℝ) ≤ 2 * (m : ℝ) ^ 4 := by
      have hcast : (#A : ℝ) ≤ ((2 * m ^ 4 : ℕ) : ℝ) := by exact_mod_cast hA_card
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    have _hm4_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
    calc
      (#A : ℝ) ≤ 2 * (m : ℝ) ^ 4 := hA_cast
      _ ≤ 16 * (m : ℝ) ^ 4 := by linarith
      _ = (2 * (m : ℝ)) ^ 4 := by ring
  have hrpow : (#A : ℝ) ^ ((11 : ℝ) / 4) ≤ 2048 * (m : ℝ) ^ 11 := by
    calc
      (#A : ℝ) ^ ((11 : ℝ) / 4) ≤ ((2 * (m : ℝ)) ^ 4) ^ ((11 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg #A) hA_le_pow4 (by norm_num)
      _ = ((2 * (m : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ ((11 : ℝ) / 4) := by rw [Real.rpow_natCast]
      _ = (2 * (m : ℝ)) ^ ((11 : ℕ) : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      _ = (2 * (m : ℝ)) ^ 11 := Real.rpow_natCast _ 11
      _ = 2048 * (m : ℝ) ^ 11 := by ring
  have hEA_nat : m ^ 12 ≤ 2 * E[A] := by
    calc
      m ^ 12 = n ^ 3 := by
        dsimp [n]
        ring
      _ ≤ 2 * E[P] := card_pow_three_le_two_mul_addEnergy_image_Icc hn1
      _ ≤ 2 * E[A] := Nat.mul_le_mul_left 2 (addEnergy_mono subset_union_left subset_union_left)
  have hEmA_nat : m ^ 12 ≤ 2 * Eₘ[A] := by
    calc
      m ^ 12 = n ^ 3 := by
        dsimp [n]
        ring
      _ ≤ 2 * Eₘ[G] := card_pow_three_le_two_mul_mulEnergy_image_two_pow_Icc hn1
      _ ≤ 2 * Eₘ[A] :=
        Nat.mul_le_mul_left 2 (mulEnergy_mono subset_union_right subset_union_right)
  have hEA : (m : ℝ) ^ 12 / 2 ≤ (E[A] : ℝ) := by
    have h : (m : ℝ) ^ 12 ≤ 2 * (E[A] : ℝ) := by exact_mod_cast hEA_nat
    linarith
  have hEmA : (m : ℝ) ^ 12 / 2 ≤ (Eₘ[A] : ℝ) := by
    have h : (m : ℝ) ^ 12 ≤ 2 * (Eₘ[A] : ℝ) := by exact_mod_cast hEmA_nat
    linarith
  have hm11_pos : (0 : ℝ) < (m : ℝ) ^ 11 := by positivity
  refine ⟨A, hAne, ?_⟩
  calc
    C * (#A : ℝ) ^ ((11 : ℝ) / 4) ≤ C * (2048 * (m : ℝ) ^ 11) :=
      mul_le_mul_of_nonneg_left hrpow hC.le
    _ = (4096 * C) * ((m : ℝ) ^ 11 / 2) := by ring
    _ < (m : ℝ) * ((m : ℝ) ^ 11 / 2) := by nlinarith
    _ = (m : ℝ) ^ 12 / 2 := by ring
    _ ≤ min (E[A] : ℝ) (Eₘ[A] : ℝ) := le_min hEA hEmA

/-- Lower-threshold sharpness on the energy exponent under standard Lean axioms: for every
exponent `β < 2` and constant `C : ℝ`, there exists a nonempty finite subset `A ⊆ ℝ` such that
every subset `A' ⊆ A` with `(#A : ℝ) / 2 ≤ (#A' : ℝ)` satisfies
`C * (#A : ℝ) ^ β < min (E[A'] : ℝ) (Eₘ[A'] : ℝ)`. -/
theorem exists_finset_forall_half_card_min_energy_gt_of_lt_two
    {β : ℝ} (hβ : β < 2) (C : ℝ) :
    ∃ A : Finset ℝ, A.Nonempty ∧ ∀ A' ⊆ A, (#A : ℝ) / 2 ≤ (#A' : ℝ) →
      C * (#A : ℝ) ^ β < min (E[A'] : ℝ) (Eₘ[A'] : ℝ) := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (4 * C))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hCn : 4 * C < (n : ℝ) ^ (2 - β) := hN n (le_max_left N 1)
  let A : Finset ℝ := (Finset.range n).image Nat.cast
  have hA_card : #A = n := (card_image_of_injective _ Nat.cast_injective).trans (card_range n)
  have hAne : A.Nonempty := card_pos.mp (hA_card ▸ hn1)
  refine ⟨A, hAne, fun A' _ hA'card ↦ ?_⟩
  rw [hA_card] at hA'card ⊢
  have hsq : (n : ℝ) ^ 2 / 4 ≤ (#A' : ℝ) ^ 2 := by
    nlinarith
  have hEA' : (#A' : ℝ) ^ 2 ≤ (E[A'] : ℝ) := by exact_mod_cast le_addEnergy_self
  have hEmA' : (#A' : ℝ) ^ 2 ≤ (Eₘ[A'] : ℝ) := by exact_mod_cast le_mulEnergy_self
  have hrpow_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hn_sq_eq : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 - β) * (n : ℝ) ^ β := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_two]
  calc
    C * (n : ℝ) ^ β = (4 * C) * (n : ℝ) ^ β / 4 := by ring
    _ < ((n : ℝ) ^ (2 - β) * (n : ℝ) ^ β) / 4 := by nlinarith
    _ = (n : ℝ) ^ 2 / 4 := by rw [← hn_sq_eq]
    _ ≤ (#A' : ℝ) ^ 2 := hsq
    _ ≤ min (E[A'] : ℝ) (Eₘ[A'] : ℝ) := le_min hEA' hEmA'

end Finset
