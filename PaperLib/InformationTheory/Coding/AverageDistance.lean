/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.PrescribedDistance

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Average Hamming Distance and Maximum Average Distance (MAD) Codes

This module develops the theory of the average Hamming distance of finite block codes, the
Fu–Kløve–Shen empirical coordinate-frequency identity and sharp upper bound, Maximum Average
Distance (MAD) codes, and the modular prefix-sum MAD code construction under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Average Hamming distance and empirical coordinate frequencies**:
   `PaperLib.InformationTheory.avgHammingDist` and `PaperLib.InformationTheory.coordSymbolFreq`,
   together with base cases, nonnegativity, simplex summation `∑ a, coordSymbolFreq C i a = 1`,
   and invariance under Hamming isometries.
2. **Fu–Kløve–Shen identity and sharp bound**:
   `PaperLib.InformationTheory.avgHammingDist_eq_sum_one_sub_sum_sq`,
   `PaperLib.InformationTheory.avgHammingDist_eq_card_mul_sub_sum_sq`,
   `PaperLib.InformationTheory.avgHammingDist_le`, and
   `PaperLib.InformationTheory.avgHammingDist_eq_iff_forall_coordSymbolFreq_eq`, proving that for
   every nonempty code `C ⊆ ι → α` over a nonempty finite alphabet `α`, `avgHammingDist C ≤ |ι| *
   (1 - |α|⁻¹)`, with equality if and only if every coordinate has uniform symbol distribution
   `coordSymbolFreq C i a = |α|⁻¹`.
3. **Maximum Average Distance (MAD) codes and modular prefix-sum construction**:
   `PaperLib.InformationTheory.IsMaxAvgDistCode`, the sufficient optimality criterion
   `PaperLib.InformationTheory.IsMaxAvgDistCode.of_forall_coordSymbolFreq_eq`, the explicit
   `(n, q, k)` modular prefix-sum code `PaperLib.InformationTheory.prefixSumModCode` (obtained from
   base-`q` digits via cumulative sums modulo `q`), its exact cardinality `q * k`, uniform
   coordinate symbol frequencies, and the necessary-and-sufficient characterization
   `PaperLib.InformationTheory.isMaxAvgDistCode_iff_forall_coordSymbolFreq_eq` for codes whose size
   is a multiple of `|α|`.
4. **Concrete witnesses and sharpness**:
   `PaperLib.InformationTheory.isMaxAvgDistCode_prefixSumModCode_two_eight_two`,
   `PaperLib.InformationTheory.avgHammingDist_prefixSumModCode_two_eight_two`, and
   `PaperLib.InformationTheory.not_isMaxAvgDistCode_subAlphabet_two_four_eight`, verifying
   attainment and strict improvement over sub-alphabet product codes on `Fin 2 → Fin 8`.

## Main definitions

* `PaperLib.InformationTheory.avgHammingDist`: ordered-pair average Hamming distance of a finite
  block code.
* `PaperLib.InformationTheory.coordSymbolFreq`: empirical frequency of an alphabet symbol at a
  coordinate.
* `PaperLib.InformationTheory.IsMaxAvgDistCode`: predicate for Maximum Average Distance (MAD)
  codes.
* `PaperLib.InformationTheory.prefixSumModWord`, `PaperLib.InformationTheory.prefixSumModCode`:
  modular prefix-sum word encoding and `(n, q, k)` code construction achieving uniform coordinate
  symbol frequencies.

## Main results

* `PaperLib.InformationTheory.avgHammingDist_eq_sum_one_sub_sum_sq`,
  `PaperLib.InformationTheory.avgHammingDist_eq_card_mul_sub_sum_sq`: Fu–Kløve–Shen
  empirical-frequency and variance-deficit identities.
* `PaperLib.InformationTheory.avgHammingDist_le`,
  `PaperLib.InformationTheory.avgHammingDist_eq_iff_forall_coordSymbolFreq_eq`: sharp upper bound
  `|ι| * (1 - |α|⁻¹)` and uniform-marginal equality characterization.
* `PaperLib.InformationTheory.IsMaxAvgDistCode.of_forall_coordSymbolFreq_eq`,
  `PaperLib.InformationTheory.IsMaxAvgDistCode.image_hammingIsometry`: sufficiency of uniform
  marginals and isometry invariance for MAD codes.
* `PaperLib.InformationTheory.card_prefixSumModCode`,
  `PaperLib.InformationTheory.coordSymbolCount_prefixSumModCode`,
  `PaperLib.InformationTheory.coordSymbolFreq_prefixSumModCode`,
  `PaperLib.InformationTheory.avgHammingDist_prefixSumModCode`,
  `PaperLib.InformationTheory.isMaxAvgDistCode_prefixSumModCode`: cardinality, balancedness, and
  MAD optimality of the modular prefix-sum code.
* `PaperLib.InformationTheory.exists_isMaxAvgDistCode_card_eq`,
  `PaperLib.InformationTheory.isMaxAvgDistCode_iff_forall_coordSymbolFreq_eq`,
  `PaperLib.InformationTheory.isMaxAvgDistCode_iff_forall_coordSymbolCount_mul_eq`,
  `PaperLib.InformationTheory.not_isMaxAvgDistCode_of_coordSymbolCount_eq_zero`,
  `PaperLib.InformationTheory.not_isMaxAvgDistCode_of_forall_ne`: existence, characterization, and
  symbol-omission non-optimality for MAD codes whose cardinality is a multiple of `|α|`.
* `PaperLib.InformationTheory.isMaxAvgDistCode_prefixSumModCode_two_eight_two`,
  `PaperLib.InformationTheory.avgHammingDist_prefixSumModCode_two_eight_two`,
  `PaperLib.InformationTheory.not_isMaxAvgDistCode_subAlphabet_two_four_eight`: concrete attainment
  and sharpness witnesses on `Fin 2 → Fin 8`.

## References

* S. Xia and F.-W. Fu (1998), *On the average Hamming distance for binary codes*, Discrete Applied
  Mathematics, doi:10.1016/S0166-218X(98)00081-X.
* F.-W. Fu, T. Kløve, and S.-Y. Shen (1999), average Hamming distance bounds and constructions for
  $q$-ary codes.
* M. Plotkin (1960), *Binary codes with specified minimum distance*, IEEE Transactions on
  Information Theory, doi:10.1109/TIT.1960.1057584.
* F. J. MacWilliams and N. J. A. Sloane (1977), *The Theory of Error-Correcting Codes*,
  North-Holland, ISBN 0-444-85193-3.
* G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein (1997), *Covering Codes*, North-Holland,
  doi:10.1016/S0924-6509(97)X8001-8.
* Carlos A. Astudillo, Ekram Hossain, Nelson L. S. da Fonseca, *Random Access Based on Maximum
  Average Distance Code for Massive MTC in Cellular IoT Networks*, arXiv:2105.12871 (2021)
  (source licensed under CC0 1.0).

## Tags

coding theory, Hamming distance, average Hamming distance, MAD code, Fu-Klove-Shen bound
-/

public section

namespace PaperLib.InformationTheory

open Finset TauCeti

/-! ### Average Hamming distance and empirical coordinate frequencies -/

section AvgHammingDist

variable {ι α : Type*}

/-- The average Hamming distance of a finite code `C : Finset (ι → α)`, defined as
`(C.card : ℝ)⁻¹ ^ 2 * ∑ x ∈ C, ∑ y ∈ C, hammingDist x y` (with totalized value `0` on `∅`). -/
@[expose] noncomputable def avgHammingDist [Fintype ι] [DecidableEq α]
    (C : Finset (ι → α)) : ℝ :=
  (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) / (C.card : ℝ) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.avgHammingDist`. -/
lemma avgHammingDist_def [Fintype ι] [DecidableEq α] (C : Finset (ι → α)) :
    avgHammingDist C = (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) / (C.card : ℝ) ^ 2 := rfl

/-- The empty code has average Hamming distance `0`. -/
@[simp]
theorem avgHammingDist_empty [Fintype ι] [DecidableEq α] :
    avgHammingDist (∅ : Finset (ι → α)) = 0 := by
  simp [avgHammingDist_def]

/-- A singleton code `{x}` has average Hamming distance `0`. -/
@[simp]
theorem avgHammingDist_singleton [Fintype ι] [DecidableEq α] (x : ι → α) :
    avgHammingDist ({x} : Finset (ι → α)) = 0 := by
  simp [avgHammingDist_def]

/-- The average Hamming distance of any finite code is nonnegative. -/
theorem avgHammingDist_nonneg [Fintype ι] [DecidableEq α] (C : Finset (ι → α)) :
    0 ≤ avgHammingDist C := by
  rw [avgHammingDist_def]
  positivity

/-- Hamming isometries preserve the average Hamming distance of a finite code. -/
theorem avgHammingDist_image_hammingIsometry {κ β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    (e : κ ≃ ι) (σ : κ → α ≃ β) (C : Finset (ι → α)) :
    avgHammingDist (C.image (hammingIsometry e σ)) = avgHammingDist C := by
  have hinj : Function.Injective (hammingIsometry e σ) := (hammingIsometry e σ).injective
  simp only [avgHammingDist_def, Finset.card_image_of_injective C hinj]
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hammingDist_hammingIsometry]

/-- Empirical symbol frequency `π_i(a)` of alphabet symbol `a : α` at coordinate `i : ι` across a
finite code `C : Finset (ι → α)` (with totalized value `0` on `∅`). -/
@[expose] noncomputable def coordSymbolFreq [DecidableEq α] (C : Finset (ι → α)) (i : ι)
    (a : α) : ℝ :=
  (coordSymbolCount C i a : ℝ) / (C.card : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.coordSymbolFreq`. -/
lemma coordSymbolFreq_def [DecidableEq α] (C : Finset (ι → α)) (i : ι) (a : α) :
    coordSymbolFreq C i a = (coordSymbolCount C i a : ℝ) / (C.card : ℝ) := rfl

/-- Every empirical symbol frequency of the empty code is `0`. -/
@[simp]
theorem coordSymbolFreq_empty [DecidableEq α] (i : ι) (a : α) :
    coordSymbolFreq (∅ : Finset (ι → α)) i a = 0 := by
  simp [coordSymbolFreq_def]

/-- In a singleton code `{x}`, the empirical frequency of `a` at coordinate `i` is `1` if
`x i = a` and `0` otherwise. -/
@[simp]
theorem coordSymbolFreq_singleton [DecidableEq α] (x : ι → α) (i : ι) (a : α) :
    coordSymbolFreq ({x} : Finset (ι → α)) i a = if x i = a then 1 else 0 := by
  rw [coordSymbolFreq_def, coordSymbolCount_singleton]
  split_ifs <;> simp

/-- Every empirical symbol frequency is nonnegative. -/
theorem coordSymbolFreq_nonneg [DecidableEq α] (C : Finset (ι → α)) (i : ι) (a : α) :
    0 ≤ coordSymbolFreq C i a := by
  rw [coordSymbolFreq_def]
  positivity

/-- Every empirical symbol frequency is at most `1`. -/
theorem coordSymbolFreq_le_one [DecidableEq α] (C : Finset (ι → α)) (i : ι) (a : α) :
    coordSymbolFreq C i a ≤ 1 := by
  rw [coordSymbolFreq_def]
  exact div_le_one_of_le₀ (by exact_mod_cast coordSymbolCount_le_card C i a) (by positivity)

/-- Across any nonempty finite code `C`, the empirical symbol frequencies at each coordinate `i`
sum to `1`. -/
theorem sum_coordSymbolFreq_eq_one [Fintype α] [DecidableEq α]
    {C : Finset (ι → α)} (hC : C.Nonempty) (i : ι) :
    ∑ a : α, coordSymbolFreq C i a = 1 := by
  simp_rw [coordSymbolFreq_def, ← Finset.sum_div, ← Nat.cast_sum, sum_coordSymbolCount]
  exact div_self (Nat.cast_ne_zero.mpr hC.card_pos.ne')

/-- For a nonempty code `C` and nonempty finite alphabet `α`, `coordSymbolFreq C i a = |α|⁻¹` if
and only if `coordSymbolCount C i a * Fintype.card α = C.card`. -/
theorem coordSymbolFreq_eq_inv_iff [Fintype α] [DecidableEq α]
    {C : Finset (ι → α)} (hC : C.Nonempty) [Nonempty α] (i : ι) (a : α) :
    coordSymbolFreq C i a = (Fintype.card α : ℝ)⁻¹ ↔
      coordSymbolCount C i a * Fintype.card α = C.card := by
  have hCpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hqpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [coordSymbolFreq_def, div_eq_iff hCpos, eq_comm, inv_mul_eq_iff_eq_mul₀ hqpos,
    mul_comm, eq_comm]
  exact_mod_cast Iff.rfl

end AvgHammingDist

/-! ### Fu–Klove–Shen identity and sharp average Hamming distance bound -/

section FuKloveShen

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **Fu–Klove–Shen identity**: for every nonempty finite code `C : Finset (ι → α)`,
`avgHammingDist C = ∑ i, (1 - ∑ a, coordSymbolFreq C i a ^ 2)`. -/
theorem avgHammingDist_eq_sum_one_sub_sum_sq {C : Finset (ι → α)} (hC : C.Nonempty) :
    avgHammingDist C = ∑ i : ι, (1 - ∑ a : α, coordSymbolFreq C i a ^ 2) := by
  have hCpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  rw [avgHammingDist_def]
  have hsum : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) =
      ∑ i : ι, ((C.card : ℝ) ^ 2 - ∑ a : α, (coordSymbolCount C i a : ℝ) ^ 2) := by
    have hnat := sum_hammingDist_eq_sum_sq_card_sub_sum_coordSymbolCount_sq C
    have hcast : ((∑ x ∈ C, ∑ y ∈ C, hammingDist x y : ℕ) : ℝ) =
        ((∑ i : ι, (C.card ^ 2 - ∑ a : α, coordSymbolCount C i a ^ 2) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    rw [hcast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := sum_coordSymbolCount_sq_le_sq_card C i
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [coordSymbolFreq_def, div_pow, ← Finset.sum_div]
  field_simp

/-- Variance-deficit identity for the average Hamming distance of a nonempty code `C` over a
nonempty finite alphabet `α`:
`avgHammingDist C = |ι| * (1 - |α|⁻¹) - ∑ i, ∑ a, (coordSymbolFreq C i a - |α|⁻¹) ^ 2`. -/
theorem avgHammingDist_eq_card_mul_sub_sum_sq {C : Finset (ι → α)} (hC : C.Nonempty)
    [Nonempty α] :
    avgHammingDist C =
      (Fintype.card ι : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) -
        ∑ i : ι, ∑ a : α, (coordSymbolFreq C i a - (Fintype.card α : ℝ)⁻¹) ^ 2 := by
  have hq : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgHammingDist_eq_sum_one_sub_sum_sq hC]
  have hcoord (i : ι) :
      1 - ∑ a : α, coordSymbolFreq C i a ^ 2 =
        (1 - (Fintype.card α : ℝ)⁻¹) -
          ∑ a : α, (coordSymbolFreq C i a - (Fintype.card α : ℝ)⁻¹) ^ 2 := by
    have hsq : ∑ a : α, (coordSymbolFreq C i a - (Fintype.card α : ℝ)⁻¹) ^ 2 =
        (∑ a : α, coordSymbolFreq C i a ^ 2) - (Fintype.card α : ℝ)⁻¹ := by
      have hexp : ∑ a : α, (coordSymbolFreq C i a - (Fintype.card α : ℝ)⁻¹) ^ 2 =
          (∑ a : α, coordSymbolFreq C i a ^ 2) -
            2 * (Fintype.card α : ℝ)⁻¹ * (∑ a : α, coordSymbolFreq C i a) +
            ∑ _a : α, ((Fintype.card α : ℝ)⁻¹) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [hexp, sum_coordSymbolFreq_eq_one hC i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    linarith
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Fu–Klove–Shen upper bound**: for every finite code `C : Finset (ι → α)` over a nonempty
finite alphabet `α`, `avgHammingDist C ≤ |ι| * (1 - |α|⁻¹)`. -/
theorem avgHammingDist_le (C : Finset (ι → α)) [Nonempty α] :
    avgHammingDist C ≤ (Fintype.card ι : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · rw [avgHammingDist_empty]
    have hq : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
    have hinv : (Fintype.card α : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · rw [avgHammingDist_eq_card_mul_sub_sum_sq hC]
    have hnonneg : 0 ≤ ∑ i : ι, ∑ a : α, (coordSymbolFreq C i a - (Fintype.card α : ℝ)⁻¹) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- **Fu–Klove–Shen equality characterization**: a nonempty code `C : Finset (ι → α)` over a
nonempty finite alphabet `α` achieves the maximum average Hamming distance `|ι| * (1 - |α|⁻¹)` if
and only if every coordinate has uniform empirical symbol distribution
`coordSymbolFreq C i a = |α|⁻¹`. -/
theorem avgHammingDist_eq_iff_forall_coordSymbolFreq_eq {C : Finset (ι → α)} (hC : C.Nonempty)
    [Nonempty α] :
    avgHammingDist C = (Fintype.card ι : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ↔
      ∀ (i : ι) (a : α), coordSymbolFreq C i a = (Fintype.card α : ℝ)⁻¹ := by
  rw [avgHammingDist_eq_card_mul_sub_sum_sq hC, sub_eq_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, forall_true_left]

end FuKloveShen

/-! ### Maximum Average Distance (MAD) codes -/

section MADCode

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A finite code `C : Finset (ι → α)` is a *Maximum Average Distance (MAD) code* if no code `C'`
of the same cardinality has strictly larger average Hamming distance. -/
@[expose] def IsMaxAvgDistCode (C : Finset (ι → α)) : Prop :=
  ∀ C' : Finset (ι → α), C'.card = C.card → avgHammingDist C' ≤ avgHammingDist C

/-- Definitional unfolding of `PaperLib.InformationTheory.IsMaxAvgDistCode`. -/
lemma isMaxAvgDistCode_def (C : Finset (ι → α)) :
    IsMaxAvgDistCode C =
      (∀ C' : Finset (ι → α), C'.card = C.card → avgHammingDist C' ≤ avgHammingDist C) := rfl

/-- Characterization of `PaperLib.InformationTheory.IsMaxAvgDistCode`. -/
theorem isMaxAvgDistCode_iff {C : Finset (ι → α)} :
    IsMaxAvgDistCode C ↔
      ∀ C' : Finset (ι → α), C'.card = C.card → avgHammingDist C' ≤ avgHammingDist C := Iff.rfl

/-- Any nonempty code `C : Finset (ι → α)` over a nonempty finite alphabet `α` whose coordinate
empirical symbol frequencies are all equal to `|α|⁻¹` is a Maximum Average Distance code. -/
theorem IsMaxAvgDistCode.of_forall_coordSymbolFreq_eq [Fintype α] [Nonempty α]
    {C : Finset (ι → α)} (hC : C.Nonempty)
    (hfreq : ∀ (i : ι) (a : α), coordSymbolFreq C i a = (Fintype.card α : ℝ)⁻¹) :
    IsMaxAvgDistCode C := by
  intro C' _
  rw [(avgHammingDist_eq_iff_forall_coordSymbolFreq_eq hC).mpr hfreq]
  exact avgHammingDist_le C'

/-- Hamming isometries preserve the Maximum Average Distance property. -/
theorem IsMaxAvgDistCode.image_hammingIsometry {κ β : Type*}
    [Fintype κ] [DecidableEq β] (e : κ ≃ ι) (σ : κ → α ≃ β)
    {C : Finset (ι → α)} (hC : IsMaxAvgDistCode C) :
    IsMaxAvgDistCode (C.image (hammingIsometry e σ)) := by
  intro C' hcard
  let φ := hammingIsometry e σ
  have hpre_card : (C'.image φ.symm).card = C.card := by
    rw [Finset.card_image_of_injective _ φ.symm.injective, hcard,
      Finset.card_image_of_injective _ φ.injective]
  have hle := hC (C'.image φ.symm) hpre_card
  have heq : C' = (C'.image φ.symm).image φ := by
    ext y
    simp [φ]
  rw [avgHammingDist_image_hammingIsometry]
  conv_lhs => rw [heq]
  rw [avgHammingDist_image_hammingIsometry]
  exact hle

end MADCode

private lemma mul_le_pow_of_le_pow_sub_one {n q k : ℕ} (hn : 0 < n) (hk : k ≤ q ^ (n - 1)) :
    q * k ≤ q ^ n := by
  calc
    q * k ≤ q * q ^ (n - 1) := Nat.mul_le_mul_left q hk
    _ = q ^ (n - 1 + 1) := (pow_succ' q (n - 1)).symm
    _ = q ^ n := by rw [Nat.sub_add_cancel hn]

/-! ### Modular prefix-sum MAD code construction -/

section PrefixSumModCode

private lemma mod_eq_of_add_mod_eq {q s a b : ℕ} (ha : a < q) (hb : b < q)
    (h : (s + a) % q = (s + b) % q) : a = b := by
  have hmod : a ≡ b [MOD q] := Nat.ModEq.add_left_cancel' s h
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

private lemma eq_of_forall_div_pow_mod_eq {n q t₁ t₂ : ℕ}
    (ht₁ : t₁ < q ^ n) (ht₂ : t₂ < q ^ n)
    (h : ∀ l < n, (t₁ / q ^ l) % q = (t₂ / q ^ l) % q) : t₁ = t₂ := by
  induction n generalizing t₁ t₂ with
  | zero =>
    rw [pow_zero] at ht₁ ht₂
    omega
  | succ n ih =>
    have h0 : t₁ % q = t₂ % q := by simpa using h 0 (Nat.zero_lt_succ n)
    have hdiv1 : t₁ / q < q ^ n :=
      Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ht₁)
    have hdiv2 : t₂ / q < q ^ n :=
      Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ht₂)
    have hdiv_eq : t₁ / q = t₂ / q := by
      refine ih hdiv1 hdiv2 fun l hl ↦ ?_
      have hl' := h (l + 1) (Nat.succ_lt_succ hl)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hl'
    rw [← Nat.div_add_mod t₁ q, ← Nat.div_add_mod t₂ q, hdiv_eq, h0]

private lemma add_sub_mod_eq_self {q s j : ℕ} (hq : 0 < q) (hj : j < q) :
    (s + (j + (q - s % q)) % q) % q = j := by
  have hs := Nat.div_add_mod s q
  have hlt : s % q < q := Nat.mod_lt s hq
  have hdecomp : s + (j + (q - s % q)) = (s / q + 1) * q + j := by
    zify [hlt.le]
    linarith
  rw [Nat.add_mod_mod, hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

private lemma card_filter_add_mod_eq {q s j : ℕ} (hq : 0 < q) (hj : j < q) :
    ((Finset.range q).filter fun r ↦ (s + r) % q = j).card = 1 := by
  let r₀ := (j + (q - s % q)) % q
  have hr₀ : r₀ < q := Nat.mod_lt _ hq
  have hmem : (Finset.range q).filter (fun r ↦ (s + r) % q = j) = {r₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hrs⟩
      refine @mod_eq_of_add_mod_eq q s r r₀ hr hr₀ ?_
      rw [hrs, add_sub_mod_eq_self hq hj]
    · rintro rfl
      exact ⟨hr₀, add_sub_mod_eq_self hq hj⟩
  rw [hmem, Finset.card_singleton]

/-- Given block length `n`, alphabet size `q > 0`, and index `t : ℕ`, `prefixSumModWord n q hq t`
is the `q`-ary word whose `i`-th coordinate (`i : Fin n`) is the cumulative sum modulo `q` of the
`i + 1` least significant base-`q` digits of `t`. -/
@[expose] def prefixSumModWord (n q : ℕ) (hq : 0 < q) (t : ℕ) : Fin n → Fin q :=
  fun i ↦ ⟨(∑ l ∈ Finset.range (i.val + 1), (t / q ^ l) % q) % q, Nat.mod_lt _ hq⟩

/-- Definitional unfolding of `PaperLib.InformationTheory.prefixSumModWord`. -/
lemma prefixSumModWord_def (n q : ℕ) (hq : 0 < q) (t : ℕ) :
    prefixSumModWord n q hq t =
      fun i ↦ ⟨(∑ l ∈ Finset.range (i.val + 1), (t / q ^ l) % q) % q, Nat.mod_lt _ hq⟩ := rfl

/-- Coordinate value of `PaperLib.InformationTheory.prefixSumModWord`. -/
theorem prefixSumModWord_apply (n q : ℕ) (hq : 0 < q) (t : ℕ) (i : Fin n) :
    (prefixSumModWord n q hq t i).val =
      (∑ l ∈ Finset.range (i.val + 1), (t / q ^ l) % q) % q := rfl

/-- The `(n, q, k)` modular prefix-sum code of size `q * k` in `Fin n → Fin q`, formed by the
images of `0, 1, ..., q * k - 1` under `prefixSumModWord n q hq`. -/
@[expose] def prefixSumModCode (n q k : ℕ) (hq : 0 < q) : Finset (Fin n → Fin q) :=
  (Finset.range (q * k)).image (prefixSumModWord n q hq)

/-- Definitional unfolding of `PaperLib.InformationTheory.prefixSumModCode`. -/
lemma prefixSumModCode_def (n q k : ℕ) (hq : 0 < q) :
    prefixSumModCode n q k hq = (Finset.range (q * k)).image (prefixSumModWord n q hq) := rfl

/-- On integers strictly below `q ^ n`, the modular prefix-sum encoding `prefixSumModWord n q hq`
is injective. -/
theorem prefixSumModWord_injective_of_lt {n q : ℕ} (hq : 0 < q) :
    Set.InjOn (prefixSumModWord n q hq) {t : ℕ | t < q ^ n} := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hdigits : ∀ m ≤ n, ∀ l < m, (t₁ / q ^ l) % q = (t₂ / q ^ l) % q := by
    intro m hm
    induction m with
    | zero => exact fun l hl ↦ absurd hl (Nat.not_lt_zero l)
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
      · exact hprev l hlt
      · have hcoord : (prefixSumModWord n q hq t₁ ⟨l, hm⟩).val =
            (prefixSumModWord n q hq t₂ ⟨l, hm⟩).val :=
          congrArg (fun f ↦ (f ⟨l, hm⟩).val) heq
        simp only [prefixSumModWord, Finset.sum_range_succ] at hcoord
        have hsum : ∑ x ∈ Finset.range l, (t₁ / q ^ x) % q =
            ∑ x ∈ Finset.range l, (t₂ / q ^ x) % q :=
          Finset.sum_congr rfl fun x hx ↦ hprev x (Finset.mem_range.mp hx)
        rw [← hsum] at hcoord
        exact mod_eq_of_add_mod_eq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hcoord
  exact eq_of_forall_div_pow_mod_eq ht₁ ht₂ (hdigits n le_rfl)

/-- For `q * k ≤ q ^ n`, the modular prefix-sum code `prefixSumModCode n q k hq` has exact
cardinality `q * k`. -/
theorem card_prefixSumModCode {n q k : ℕ} (hq : 0 < q) (hk : q * k ≤ q ^ n) :
    (prefixSumModCode n q k hq).card = q * k := by
  rw [prefixSumModCode_def, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  exact prefixSumModWord_injective_of_lt hq (lt_of_lt_of_le ht₁ hk) (lt_of_lt_of_le ht₂ hk) heq

/-- At every coordinate `i : Fin n` and symbol `j : Fin q`, the symbol multiplicity in
`prefixSumModCode n q k hq` equals `k` whenever `k ≤ q ^ (n - 1)`. -/
theorem coordSymbolCount_prefixSumModCode {n q k : ℕ} (hq : 0 < q) (hk : k ≤ q ^ (n - 1))
    (i : Fin n) (j : Fin q) :
    coordSymbolCount (prefixSumModCode n q k hq) i j = k := by
  -- Step 1: Reduce symbol count to the filtered index set in `range (q * k)` via injectivity.
  have hqk : q * k ≤ q ^ n := mul_le_pow_of_le_pow_sub_one i.pos hk
  have hinj : Set.InjOn (prefixSumModWord n q hq) (Finset.range (q * k) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    exact prefixSumModWord_injective_of_lt hq
      (lt_of_lt_of_le ht₁ hqk) (lt_of_lt_of_le ht₂ hqk) heq
  rw [coordSymbolCount_def, prefixSumModCode_def, Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  -- Step 2: Partition `range (q * k)` into `k` disjoint residue blocks `q * m + r`.
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ)
      (fun m ↦ ((Finset.range q).filter
        fun r ↦ prefixSumModWord n q hq (q * m + r) i = j).image (fun r ↦ q * m + r)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    rcases ht₁ with ⟨r₁, ⟨hr₁, _⟩, rfl⟩
    rcases ht₂ with ⟨r₂, ⟨hr₂, _⟩, heq⟩
    have hdiv : (q * m₁ + r₁) / q = (q * m₂ + r₂) / q := congrArg (· / q) heq.symm
    rw [Nat.mul_add_div hq, Nat.mul_add_div hq,
      Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, add_zero, add_zero] at hdiv
    exact hne hdiv
  have hunion : (Finset.range (q * k)).filter (fun t ↦ prefixSumModWord n q hq t i = j) =
      (Finset.range k).biUnion (fun m ↦ ((Finset.range q).filter
        fun r ↦ prefixSumModWord n q hq (q * m + r) i = j).image (fun r ↦ q * m + r)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨ht, hp⟩
      refine ⟨t / q, Nat.div_lt_of_lt_mul (mul_comm q k ▸ ht), t % q, ⟨Nat.mod_lt t hq, ?_⟩,
        Nat.div_add_mod t q⟩
      simpa [Nat.div_add_mod t q] using hp
    · rintro ⟨m, hm, r, ⟨hr, hp⟩, rfl⟩
      refine ⟨?_, hp⟩
      calc
        q * m + r < q * m + q := Nat.add_lt_add_left hr (q * m)
        _ = q * (m + 1) := by ring
        _ ≤ q * k := Nat.mul_le_mul_left q hm
  rw [hunion, Finset.card_biUnion hdisj]
  -- Step 3: Each block contains a unique residue `r < q` hitting symbol `j` at coordinate `i`.
  have hinner : ∀ m ∈ Finset.range k,
      (((Finset.range q).filter
        fun r ↦ prefixSumModWord n q hq (q * m + r) i = j).image (fun r ↦ q * m + r)).card =
      1 := by
    intro m _
    rw [Finset.card_image_of_injective _ (add_right_injective (q * m))]
    let s := ∑ l ∈ Finset.range i.val, (m / q ^ l) % q
    have hpred :
        (Finset.range q).filter (fun r ↦ prefixSumModWord n q hq (q * m + r) i = j) =
        (Finset.range q).filter (fun r ↦ (s + r) % q = j.val) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, prefixSumModWord, Fin.ext_iff]
      refine and_congr_right fun hr ↦ ?_
      rw [Finset.sum_range_succ']
      have h0 : ((q * m + r) / q ^ 0) % q = r := by
        rw [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have htail : ∑ l ∈ Finset.range i.val, ((q * m + r) / q ^ (l + 1)) % q = s := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hq, Nat.div_eq_of_lt hr, add_zero]
      rw [h0, htail]
    rw [hpred]
    exact card_filter_add_mod_eq hq j.isLt
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Every coordinate symbol empirical frequency in `prefixSumModCode n q k hq` equals `q⁻¹`
whenever `1 ≤ k` and `k ≤ q ^ (n - 1)`. -/
theorem coordSymbolFreq_prefixSumModCode {n q k : ℕ} (hq : 0 < q) (hk1 : 1 ≤ k)
    (hk2 : k ≤ q ^ (n - 1)) (i : Fin n) (j : Fin q) :
    coordSymbolFreq (prefixSumModCode n q k hq) i j = (q : ℝ)⁻¹ := by
  have hqk : q * k ≤ q ^ n := mul_le_pow_of_le_pow_sub_one i.pos hk2
  rw [coordSymbolFreq_def, coordSymbolCount_prefixSumModCode hq hk2 i j,
    card_prefixSumModCode hq hqk, Nat.cast_mul]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- For `0 < n`, `0 < q`, and `1 ≤ k ≤ q ^ (n - 1)`, `prefixSumModCode n q k hq` has exact
average Hamming distance `n * (1 - q⁻¹)`. -/
theorem avgHammingDist_prefixSumModCode {n q k : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hk1 : 1 ≤ k) (hk2 : k ≤ q ^ (n - 1)) :
    avgHammingDist (prefixSumModCode n q k hq) = (n : ℝ) * (1 - (q : ℝ)⁻¹) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hqk : q * k ≤ q ^ n := mul_le_pow_of_le_pow_sub_one hn hk2
  have hne : (prefixSumModCode n q k hq).Nonempty := by
    rw [← Finset.card_pos, card_prefixSumModCode hq hqk]
    exact Nat.mul_pos hq hk1
  have hfreq : ∀ (i : Fin n) (j : Fin q),
      coordSymbolFreq (prefixSumModCode n q k hq) i j = (Fintype.card (Fin q) : ℝ)⁻¹ := by
    intro i j
    rw [Fintype.card_fin]
    exact coordSymbolFreq_prefixSumModCode hq hk1 hk2 i j
  simpa using (avgHammingDist_eq_iff_forall_coordSymbolFreq_eq hne).mpr hfreq

/-- For `0 < n`, `0 < q`, and `1 ≤ k ≤ q ^ (n - 1)`, `prefixSumModCode n q k hq` is a Maximum
Average Distance code. -/
theorem isMaxAvgDistCode_prefixSumModCode {n q k : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hk1 : 1 ≤ k) (hk2 : k ≤ q ^ (n - 1)) :
    IsMaxAvgDistCode (prefixSumModCode n q k hq) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hqk : q * k ≤ q ^ n := mul_le_pow_of_le_pow_sub_one hn hk2
  have hne : (prefixSumModCode n q k hq).Nonempty := by
    rw [← Finset.card_pos, card_prefixSumModCode hq hqk]
    exact Nat.mul_pos hq hk1
  refine IsMaxAvgDistCode.of_forall_coordSymbolFreq_eq hne fun i j ↦ ?_
  rw [Fintype.card_fin]
  exact coordSymbolFreq_prefixSumModCode hq hk1 hk2 i j

end PrefixSumModCode

/-! ### Characterization of MAD codes of size divisible by the alphabet size -/

section Characterization

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

private theorem exists_coordSymbolFreq_eq_card_eq [Nonempty ι] [Nonempty α]
    {M : ℕ} (hMpos : 0 < M) (hMle : M ≤ Fintype.card α ^ Fintype.card ι)
    (hdvd : Fintype.card α ∣ M) :
    ∃ C : Finset (ι → α), C.card = M ∧
      ∀ (i : ι) (a : α), coordSymbolFreq C i a = (Fintype.card α : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := hdvd
  set n := Fintype.card ι
  set q := Fintype.card α
  have hn : 0 < n := Fintype.card_pos
  have hq : 0 < q := Fintype.card_pos
  have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left hMpos
  have hk2 : k ≤ q ^ (n - 1) := by
    have hpow : q * k ≤ q * q ^ (n - 1) := by
      rwa [← pow_succ', Nat.sub_add_cancel hn]
    exact Nat.le_of_mul_le_mul_left hpow hq
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let σ : ι → Fin q ≃ α := fun _ ↦ (Fintype.equivFin α).symm
  let φ := hammingIsometry e σ
  refine ⟨(prefixSumModCode n q k hq).image φ, ?_, fun i a ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ φ.injective]
    exact card_prefixSumModCode hq (mul_le_pow_of_le_pow_sub_one hn hk2)
  · have hpre : ∀ x ∈ prefixSumModCode n q k hq,
        (φ x i = a ↔ x (e i) = (σ i).symm a) := by
      intro x _
      simp only [φ, hammingIsometry_apply]
      exact (σ i).eq_symm_apply.symm
    have hcount : coordSymbolCount ((prefixSumModCode n q k hq).image φ) i a =
        coordSymbolCount (prefixSumModCode n q k hq) (e i) ((σ i).symm a) := by
      simp only [coordSymbolCount_def, Finset.filter_image]
      rw [Finset.card_image_of_injOn (fun x _ y _ h ↦ φ.injective h)]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right fun hx ↦ hpre x hx
    rw [coordSymbolFreq_def, hcount, Finset.card_image_of_injective _ φ.injective]
    have hfreq₀ := coordSymbolFreq_prefixSumModCode hq hk1 hk2 (e i) ((σ i).symm a)
    rwa [coordSymbolFreq_def] at hfreq₀

/-- Existence of a Maximum Average Distance code of any prescribed positive cardinality
`M ≤ |α| ^ |ι|` divisible by `|α|` whenever `ι` and `α` are nonempty. -/
theorem exists_isMaxAvgDistCode_card_eq [Nonempty ι] [Nonempty α]
    {M : ℕ} (hMpos : 0 < M) (hMle : M ≤ Fintype.card α ^ Fintype.card ι)
    (hdvd : Fintype.card α ∣ M) :
    ∃ C : Finset (ι → α), C.card = M ∧ IsMaxAvgDistCode C := by
  obtain ⟨C, hcard, hfreq⟩ := exists_coordSymbolFreq_eq_card_eq hMpos hMle hdvd
  exact ⟨C, hcard, IsMaxAvgDistCode.of_forall_coordSymbolFreq_eq
    (Finset.card_pos.mp (hcard ▸ hMpos)) hfreq⟩

/-- **Characterization of MAD codes of size divisible by `|α|`**: for nonempty finite coordinate
and alphabet types `ι` and `α`, a nonempty code `C : Finset (ι → α)` whose cardinality is a multiple
of `Fintype.card α` is a Maximum Average Distance code if and only if every coordinate has uniform
empirical symbol frequency `coordSymbolFreq C i a = (Fintype.card α : ℝ)⁻¹`. -/
theorem isMaxAvgDistCode_iff_forall_coordSymbolFreq_eq [Nonempty ι] [Nonempty α]
    {C : Finset (ι → α)} (hC : C.Nonempty) (hdvd : Fintype.card α ∣ C.card) :
    IsMaxAvgDistCode C ↔
      ∀ (i : ι) (a : α), coordSymbolFreq C i a = (Fintype.card α : ℝ)⁻¹ := by
  classical
  constructor
  · intro hMAD
    have hle : C.card ≤ Fintype.card α ^ Fintype.card ι := by
      simpa using Finset.card_le_univ C
    obtain ⟨C₁, hC₁card, hC₁freq⟩ :=
      exists_coordSymbolFreq_eq_card_eq (ι := ι) (α := α) hC.card_pos hle hdvd
    have hC₁ne : C₁.Nonempty := Finset.card_pos.mp (hC₁card ▸ hC.card_pos)
    have hle_max := avgHammingDist_le C
    have hge_max : (Fintype.card ι : ℝ) * (1 - (Fintype.card α : ℝ)⁻¹) ≤ avgHammingDist C := by
      rw [← (avgHammingDist_eq_iff_forall_coordSymbolFreq_eq hC₁ne).mpr hC₁freq]
      exact hMAD C₁ hC₁card
    exact (avgHammingDist_eq_iff_forall_coordSymbolFreq_eq hC).mp (le_antisymm hle_max hge_max)
  · exact IsMaxAvgDistCode.of_forall_coordSymbolFreq_eq hC

/-- Integer-count formulation of the MAD characterization: a nonempty code `C : Finset (ι → α)`
whose cardinality is a multiple of `Fintype.card α` is a MAD code if and only if every symbol `a`
appears `C.card / Fintype.card α` times at every coordinate `i`. -/
theorem isMaxAvgDistCode_iff_forall_coordSymbolCount_mul_eq [Nonempty ι] [Nonempty α]
    {C : Finset (ι → α)} (hC : C.Nonempty) (hdvd : Fintype.card α ∣ C.card) :
    IsMaxAvgDistCode C ↔
      ∀ (i : ι) (a : α), coordSymbolCount C i a * Fintype.card α = C.card := by
  rw [isMaxAvgDistCode_iff_forall_coordSymbolFreq_eq hC hdvd]
  refine forall_congr' fun i ↦ forall_congr' fun a ↦ ?_
  exact coordSymbolFreq_eq_inv_iff hC i a

/-- A nonempty code `C : Finset (ι → α)` whose cardinality is divisible by `Fintype.card α` is not
a Maximum Average Distance code if some alphabet symbol `a : α` has count `0` at some coordinate
`i : ι`. -/
theorem not_isMaxAvgDistCode_of_coordSymbolCount_eq_zero [Nonempty ι] [Nonempty α]
    {C : Finset (ι → α)} (hC : C.Nonempty) (hdvd : Fintype.card α ∣ C.card)
    {i : ι} {a : α} (hzero : coordSymbolCount C i a = 0) :
    ¬ IsMaxAvgDistCode C := by
  intro hMAD
  have hmul := (isMaxAvgDistCode_iff_forall_coordSymbolCount_mul_eq hC hdvd).mp hMAD i a
  rw [hzero, zero_mul] at hmul
  exact hC.card_pos.ne' hmul.symm

/-- A nonempty code `C : Finset (ι → α)` whose cardinality is divisible by `Fintype.card α` is not
a Maximum Average Distance code if some coordinate `i : ι` omits an alphabet symbol `a : α`. -/
theorem not_isMaxAvgDistCode_of_forall_ne [Nonempty ι] [Nonempty α]
    {C : Finset (ι → α)} (hC : C.Nonempty) (hdvd : Fintype.card α ∣ C.card)
    {i : ι} {a : α} (homit : ∀ x ∈ C, x i ≠ a) :
    ¬ IsMaxAvgDistCode C := by
  refine not_isMaxAvgDistCode_of_coordSymbolCount_eq_zero hC hdvd (i := i) (a := a) ?_
  rw [coordSymbolCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact homit

end Characterization

/-! ### Concrete witnesses and sharpness -/

section Witnesses

/-- Positive witness: the `(2, 8, 2)` modular prefix-sum code of cardinality `16` over `Fin 8` is a
Maximum Average Distance code. -/
theorem isMaxAvgDistCode_prefixSumModCode_two_eight_two :
    IsMaxAvgDistCode (prefixSumModCode 2 8 2 (by decide)) :=
  isMaxAvgDistCode_prefixSumModCode (by decide) (by decide) (by decide) (by decide)

/-- The `(2, 8, 2)` modular prefix-sum code achieves average Hamming distance `7 / 4`. -/
theorem avgHammingDist_prefixSumModCode_two_eight_two :
    avgHammingDist (prefixSumModCode 2 8 2 (by decide)) = 7 / 4 := by
  rw [avgHammingDist_prefixSumModCode (by decide) (by decide) (by decide) (by decide)]
  norm_num

/-- Sharpness witness: the `4 × 4` sub-alphabet product code in `Fin 2 → Fin 8` has cardinality `16`
(divisible by `8`) and average Hamming distance `3 / 2 < 7 / 4`, hence fails to be a MAD code. -/
theorem not_isMaxAvgDistCode_subAlphabet_two_four_eight :
    let C : Finset (Fin 2 → Fin 8) :=
      Finset.univ.filter fun x ↦ (x 0).val < 4 ∧ (x 1).val < 4
    C.card = 16 ∧ avgHammingDist C = 3 / 2 ∧ ¬ IsMaxAvgDistCode C := by
  intro C
  have hcard : C.card = 16 := by decide
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hnot : ¬ IsMaxAvgDistCode C := by
    have hdvd : Fintype.card (Fin 8) ∣ C.card := by
      rw [Fintype.card_fin, hcard]
      exact ⟨2, rfl⟩
    refine not_isMaxAvgDistCode_of_forall_ne hne hdvd (i := 0) (a := ⟨4, by decide⟩)
      fun x hx h4 ↦ ?_
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [h4] at hx
    exact Nat.lt_irrefl 4 hx.1
  have havg : avgHammingDist C = 3 / 2 := by
    have hsum : (∑ x ∈ C, ∑ y ∈ C, hammingDist x y) = 384 := by decide
    rw [avgHammingDist_def]
    have hsumR : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) = 384 := by
      exact_mod_cast hsum
    rw [hsumR, hcard]
    norm_num
  exact ⟨hcard, havg, hnot⟩

end Witnesses

end PaperLib.InformationTheory
