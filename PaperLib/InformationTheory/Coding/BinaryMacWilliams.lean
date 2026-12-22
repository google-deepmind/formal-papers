module

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Krawtchouk

import Mathlib.Tactic.FinCases

/-!
# Binary MacWilliams Identity, Pless Power Moments, and Simonis Split MacWilliams Identity

This module develops binary-specific MacWilliams infrastructure on canonical `TauCeti` carriers
(`LinearCode (ZMod 2) ι`, `Submodule.euclideanDual`, `Set.weightDistribution`, and `krawtchouk`):

1. **Low-order binary Krawtchouk evaluations (`w ≤ 4`)**: closed-form polynomial formulas in
   `n - 2j` for `krawtchouk 2 n w j` at `w = 0, 1, 2, 3, 4` when `j ≤ n`.
2. **Binary MacWilliams identity and Pless power-moment equations**: `2^k` specialization of
   `natCard_mul_weightDistribution_euclideanDual`, non-negativity of the Krawtchouk transform, dual
   weight-`1` and weight-`2` vanishing characterizations (`B₁ = 0`, `B₂ = 0`), general division-free
   Pless power moments (`0 ≤ m ≤ 3`), and full-length (`B₁ = 0`) power moments.
3. **Binary split weight distribution and Simonis split MacWilliams identity**:
   `Set.splitWeightDistribution C S u v`, summation bridge to `Set.weightDistribution`, Simonis's
   split MacWilliams identity via character sums, non-negativity, and `B_{1,0} = B_{0,1} = 0`.

## Main declarations

* `TauCeti.krawtchouk_two_zero`, `TauCeti.krawtchouk_two_one`, `TauCeti.two_mul_krawtchouk_two_two`,
  `TauCeti.six_mul_krawtchouk_two_three`, `TauCeti.twentyFour_mul_krawtchouk_two_four`,
  `TauCeti.natCard_binaryLinearCode`, `TauCeti.binary_macWilliams_identity`,
  `TauCeti.sum_weightDistribution_mul_krawtchouk_nonneg`,
  `TauCeti.weightDistribution_euclideanDual_one_eq_zero_iff`,
  `TauCeti.weightDistribution_euclideanDual_two_eq_zero_iff`,
  `TauCeti.weightDistribution_euclideanDual_one_and_two_eq_zero_iff`,
  `TauCeti.sum_weightDistribution_eq_two_pow`, `TauCeti.two_mul_sum_mul_weightDistribution`,
  `TauCeti.four_mul_sum_sq_mul_weightDistribution`,
  `TauCeti.eight_mul_sum_cube_mul_weightDistribution`,
  `TauCeti.sum_weightDistribution_Icc_eq_two_pow_sub_one`,
  `TauCeti.sum_mul_weightDistribution_of_euclideanDual_one_eq_zero`,
  `TauCeti.sum_sq_mul_weightDistribution_of_euclideanDual_one_eq_zero`,
  `TauCeti.eight_mul_sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero`,
  `TauCeti.sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero`,
  `TauCeti.sum_cube_mul_weightDistribution_of_three_le_finrank`.
* `Set.splitWeightDistribution`, `Set.splitWeightDistribution_def`,
  `Set.splitWeightDistribution_eq_card_filter`, `Set.splitWeightDistribution_zero_zero`,
  `Set.splitWeightDistribution_eq_zero_of_lt_left`, `Set.splitWeightDistribution_ne_zero_iff`,
  `Set.splitWeightDistribution_eq_zero_of_lt_right`, `Set.splitWeightDistribution_compl`,
  `Set.sum_splitWeightDistribution_eq_weightDistribution`, `Set.sum_sum_splitWeightDistribution`,
  `TauCeti.splitMacWilliams_identity`, `TauCeti.sum_splitWeightDistribution_mul_krawtchouk_nonneg`,
  `TauCeti.splitWeightDistribution_euclideanDual_one_zero_eq_zero`,
  `TauCeti.splitWeightDistribution_euclideanDual_zero_one_eq_zero`,
  `TauCeti.sum_splitWeightDistribution_mul_sub_two_mul_left_eq_zero`,
  `TauCeti.sum_splitWeightDistribution_mul_sub_two_mul_right_eq_zero`,
  `TauCeti.witness_singleParityCheckCode_fin_three`, `TauCeti.witness_bot_fin_two`.

## References

* Giuseppe Cotardo, Alberto Ravagnani, *Parameters of Codes for the Binary Asymmetric Channel*,
  arXiv:2011.08101 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### 1. Low-order binary Krawtchouk evaluations -/

namespace TauCeti

section KrawtchoukLow

private theorem two_mul_choose_two (m : ℕ) : 2 * (m.choose 2 : ℤ) = m * ((m : ℤ) - 1) := by
  induction m with | zero => simp | succ m _ =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private theorem six_mul_choose_three (m : ℕ) :
    6 * (m.choose 3 : ℤ) = m * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  induction m with | zero => simp | succ m _ =>
    rw [Nat.choose_succ_succ]; push_cast; have := two_mul_choose_two m; linarith

private theorem twentyFour_mul_choose_four (m : ℕ) :
    24 * (m.choose 4 : ℤ) = m * ((m : ℤ) - 1) * ((m : ℤ) - 2) * ((m : ℤ) - 3) := by
  induction m with | zero => simp | succ m _ =>
    rw [Nat.choose_succ_succ]; push_cast; have := six_mul_choose_three m; linarith

/-- The degree-`0` binary Krawtchouk value is `1`. -/
theorem krawtchouk_two_zero (n j : ℕ) : krawtchouk 2 n 0 j = 1 := krawtchouk_zero 2 n j

/-- The degree-`1` binary Krawtchouk value at `j ≤ n` is `n - 2j`. -/
theorem krawtchouk_two_one {n j : ℕ} (hj : j ≤ n) : krawtchouk 2 n 1 j = (n : ℤ) - 2 * j := by
  rw [krawtchouk_def]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; norm_num
  have := Int.ofNat_sub hj; linarith

/-- Twice the degree-`2` binary Krawtchouk value at `j ≤ n` is `(n - 2j)^2 - n`. -/
theorem two_mul_krawtchouk_two_two {n j : ℕ} (hj : j ≤ n) :
    2 * krawtchouk 2 n 2 j = ((n : ℤ) - 2 * j) ^ 2 - n := by
  rw [krawtchouk_def]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; norm_num
  calc 2 * _ = 2 * ((n - j).choose 2 : ℤ) - 2 * j * ((n - j : ℕ) : ℤ) +
        2 * (j.choose 2 : ℤ) := by ring
    _ = _ := by rw [two_mul_choose_two, two_mul_choose_two, Int.ofNat_sub hj]; ring

/-- Six times the degree-`3` binary Krawtchouk value at `j ≤ n` is
`(n - 2j)^3 - (3n - 2)(n - 2j)`. -/
theorem six_mul_krawtchouk_two_three {n j : ℕ} (hj : j ≤ n) :
    6 * krawtchouk 2 n 3 j = ((n : ℤ) - 2 * j) ^ 3 - (3 * (n : ℤ) - 2) * ((n : ℤ) - 2 * j) := by
  rw [krawtchouk_def]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; norm_num
  calc 6 * _ = 6 * ((n - j).choose 3 : ℤ) - 3 * j * (2 * ((n - j).choose 2 : ℤ)) +
        3 * (2 * (j.choose 2 : ℤ)) * ((n - j : ℕ) : ℤ) - 6 * (j.choose 3 : ℤ) := by ring
    _ = _ := by
      rw [six_mul_choose_three, two_mul_choose_two, two_mul_choose_two,
        six_mul_choose_three, Int.ofNat_sub hj]; ring

/-- Twenty-four times the degree-`4` binary Krawtchouk value at `j ≤ n` is
`(n - 2j)^4 - (6n - 8)(n - 2j)^2 + 3n(n - 2)`. -/
theorem twentyFour_mul_krawtchouk_two_four {n j : ℕ} (hj : j ≤ n) :
    24 * krawtchouk 2 n 4 j =
      ((n : ℤ) - 2 * j) ^ 4 - (6 * (n : ℤ) - 8) * ((n : ℤ) - 2 * j) ^ 2 +
        3 * (n : ℤ) * ((n : ℤ) - 2) := by
  rw [krawtchouk_def]; simp only [sum_range_succ, range_zero, sum_empty, zero_add]; norm_num
  calc 24 * _ = 24 * ((n - j).choose 4 : ℤ) - 4 * j * (6 * ((n - j).choose 3 : ℤ)) +
        6 * (2 * (j.choose 2 : ℤ)) * (2 * ((n - j).choose 2 : ℤ)) -
        4 * (6 * (j.choose 3 : ℤ)) * ((n - j : ℕ) : ℤ) + 24 * (j.choose 4 : ℤ) := by ring
    _ = _ := by
      rw [twentyFour_mul_choose_four, six_mul_choose_three, two_mul_choose_two,
        two_mul_choose_two, six_mul_choose_three, twentyFour_mul_choose_four,
        Int.ofNat_sub hj]; ring

end KrawtchoukLow

/-! ### 2. Binary MacWilliams identity and Pless power-moment equations -/

section BinaryMacWilliams

/-- The cardinality of a binary linear code of dimension `k` is `2^k`. -/
theorem natCard_binaryLinearCode {ι : Type*} [Finite ι] (C : LinearCode (ZMod 2) ι) :
    Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

variable {ι : Type*} [Fintype ι]

/-- **Binary MacWilliams identity**: `2^k * B_w = ∑ j ≤ n, A_j * K_w(j)`. -/
theorem binary_macWilliams_identity (C : LinearCode (ZMod 2) ι) (w : ℕ) :
    (2 ^ Module.finrank (ZMod 2) C : ℤ) *
        (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution w =
      ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) * krawtchouk 2 (Fintype.card ι) w j := by
  simpa [natCard_binaryLinearCode, Nat.card_zmod] using
    natCard_mul_weightDistribution_euclideanDual w C

/-- **Non-negativity of the binary Krawtchouk transform**: `0 ≤ ∑ j ≤ n, A_j * K_w(j)`. -/
theorem sum_weightDistribution_mul_krawtchouk_nonneg (C : LinearCode (ZMod 2) ι) (w : ℕ) :
    0 ≤ ∑ j ∈ range (Fintype.card ι + 1),
      ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) * krawtchouk 2 (Fintype.card ι) w j := by
  rw [← binary_macWilliams_identity C w]; positivity

private theorem binary_eq_single_of_hammingNorm_eq_one [DecidableEq ι] {y : ι → ZMod 2}
    (hy : hammingNorm y = 1) : ∃ i : ι, y = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hy
  refine ⟨i, funext fun j ↦ ?_⟩
  have hm : j ∈ univ.filter (fun k ↦ y k ≠ 0) ↔ j = i := by rw [hi, mem_singleton]
  by_cases hj : j = i
  · subst hj; simp [(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (y j) (mem_filter.mp (hm.mpr rfl)).2]
  · exact (by simp [hj, not_not.mp fun h ↦ hj (hm.mp (mem_filter.mpr ⟨mem_univ j, h⟩))])

private theorem binary_eq_single_add_single_of_hammingNorm_eq_two [DecidableEq ι]
    {y : ι → ZMod 2} (hy : hammingNorm y = 2) :
    ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ y = Pi.single i₁ 1 + Pi.single i₂ 1 := by
  obtain ⟨i₁, i₂, h12, hfilt⟩ := card_eq_two.mp hy
  have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨i₁, i₂, h12, funext fun j ↦ ?_⟩
  have hm : j ∈ univ.filter (fun k ↦ y k ≠ 0) ↔ j = i₁ ∨ j = i₂ := by
    rw [hfilt, mem_insert, mem_singleton]
  by_cases hj1 : j = i₁
  · subst hj1; simp [h12, hz (y j) (mem_filter.mp (hm.mpr (.inl rfl))).2]
  · by_cases hj2 : j = i₂
    · subst hj2; simp [hj1, hz (y j) (mem_filter.mp (hm.mpr (.inr rfl))).2]
    · exact (by
        simp [hj1, hj2, not_not.mp fun h ↦ (hm.mp (mem_filter.mpr ⟨mem_univ j, h⟩)).elim hj1 hj2])

private theorem dotProduct_single_one [DecidableEq ι] (c : ι → ZMod 2) (i : ι) :
    c ⬝ᵥ Pi.single i (1 : ZMod 2) = c i := by
  rw [dotProduct, sum_eq_single i (fun _ _ hk ↦ by simp [hk]) (fun h ↦ absurd (mem_univ i) h)]; simp

/-- A binary linear code has `B₁ = 0` iff every coordinate is nonzero on some codeword. -/
theorem weightDistribution_euclideanDual_one_eq_zero_iff (C : LinearCode (ZMod 2) ι) :
    (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0 ↔
      ∀ i : ι, ∃ c ∈ C, c i ≠ 0 := by
  classical
  rw [← not_iff_not, ← Ne.eq_def, Set.weightDistribution_ne_zero_iff (Set.toFinite _)]
  constructor
  · rintro ⟨y, hy, hwt⟩; obtain ⟨i, rfl⟩ := binary_eq_single_of_hammingNorm_eq_one hwt
    push Not; exact ⟨i, fun c hc ↦ by
      simpa [dotProduct_single_one] using Submodule.mem_euclideanDual.mp hy c hc⟩
  · push Not; rintro ⟨i, hi⟩; let y : ι → ZMod 2 := Pi.single i 1
    refine ⟨y, Submodule.mem_euclideanDual.mpr fun c hc ↦ by simp [y, hi c hc], ?_⟩
    rw [hammingNorm, show (univ.filter fun k : ι ↦ y k ≠ 0) = {i} by
      ext k; by_cases hk : k = i <;> simp [y, hk], card_singleton]

/-- A binary linear code has `B₂ = 0` iff every pair of distinct coordinates is separated by some
codeword. -/
theorem weightDistribution_euclideanDual_two_eq_zero_iff (C : LinearCode (ZMod 2) ι) :
    (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 = 0 ↔
      ∀ i j : ι, i ≠ j → ∃ c ∈ C, c i ≠ c j := by
  classical
  rw [← not_iff_not, ← Ne.eq_def, Set.weightDistribution_ne_zero_iff (Set.toFinite _)]
  have hadd_eq : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · rintro ⟨y, hy, hwt⟩
    obtain ⟨i, j, hij, rfl⟩ := binary_eq_single_add_single_of_hammingNorm_eq_two hwt
    push Not; refine ⟨i, j, hij, fun c hc ↦ (hadd_eq _ _).mp ?_⟩
    simpa [dotProduct_add, dotProduct_single_one] using Submodule.mem_euclideanDual.mp hy c hc
  · push Not; rintro ⟨i, j, hij, hcij⟩; let y : ι → ZMod 2 := Pi.single i 1 + Pi.single j 1
    refine ⟨y, Submodule.mem_euclideanDual.mpr fun c hc ↦ by
      simpa [y, dotProduct_add, dotProduct_single_one] using (hadd_eq _ _).mpr (hcij c hc), ?_⟩
    rw [hammingNorm, show (univ.filter fun k : ι ↦ y k ≠ 0) = {i, j} by
      ext k; simp only [y, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.single_apply,
        mem_insert, mem_singleton]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm],
      card_pair hij]

/-- A binary linear code has `B₁ = 0` and `B₂ = 0` iff it is full-length and projective. -/
theorem weightDistribution_euclideanDual_one_and_two_eq_zero_iff (C : LinearCode (ZMod 2) ι) :
    (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0 ∧
        (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 = 0 ↔
      (∀ i : ι, ∃ c ∈ C, c i ≠ 0) ∧ (∀ i j : ι, i ≠ j → ∃ c ∈ C, c i ≠ c j) :=
  and_congr (weightDistribution_euclideanDual_one_eq_zero_iff C)
    (weightDistribution_euclideanDual_two_eq_zero_iff C)

/-- **Pless power moment of order `0`**: `∑ j ≤ n, A_j = 2^k`. -/
theorem sum_weightDistribution_eq_two_pow (C : LinearCode (ZMod 2) ι) :
    ∑ j ∈ range (Fintype.card ι + 1), (C : Set (ι → ZMod 2)).weightDistribution j =
      2 ^ Module.finrank (ZMod 2) C :=
  (Set.sum_weightDistribution (Set.toFinite (C : Set (ι → ZMod 2)))).trans
    (natCard_binaryLinearCode C)

private theorem sum_weightDistribution_int_eq_two_pow (C : LinearCode (ZMod 2) ι) :
    ∑ j ∈ range (Fintype.card ι + 1), ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) =
      (2 ^ Module.finrank (ZMod 2) C : ℤ) := by exact_mod_cast sum_weightDistribution_eq_two_pow C

/-- **General division-free Pless power moment of order `1`**:
`2 * ∑ j, j * A_j = 2^k * (n - B₁)`. -/
theorem two_mul_sum_mul_weightDistribution (C : LinearCode (ZMod 2) ι) :
    2 * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) =
      (2 ^ Module.finrank (ZMod 2) C : ℤ) * ((Fintype.card ι : ℤ) -
        ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 : ℤ)) := by
  have hmw1 := binary_macWilliams_identity C 1
  rw [sum_congr rfl fun j hj ↦ by
      rw [krawtchouk_two_one (Nat.lt_succ_iff.mp (mem_range.mp hj))]] at hmw1
  simp_rw [show ∀ j : ℕ, ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) *
        ((Fintype.card ι : ℤ) - 2 * j) =
      (Fintype.card ι : ℤ) * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) -
        2 * ((j : ℤ) * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ)) from fun _ ↦ by ring,
    sum_sub_distrib, ← mul_sum] at hmw1
  rw [sum_weightDistribution_int_eq_two_pow C] at hmw1; linarith

/-- **General division-free Pless power moment of order `2`**:
`4 * ∑ j, j^2 * A_j = 2^k * (2 B₂ - 2 n B₁ + n (n + 1))`. -/
theorem four_mul_sum_sq_mul_weightDistribution (C : LinearCode (ZMod 2) ι) :
    4 * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) =
      (2 ^ Module.finrank (ZMod 2) C : ℤ) *
        (2 * ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 : ℤ) -
          2 * (Fintype.card ι : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 : ℤ) +
          (Fintype.card ι : ℤ) * ((Fintype.card ι : ℤ) + 1)) := by
  let n : ℕ := Fintype.card ι
  let A : ℕ → ℤ := fun j ↦ ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ)
  have hmw2 : 2 * ((2 ^ Module.finrank (ZMod 2) C : ℤ) *
      ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 : ℤ)) =
      ∑ j ∈ range (n + 1), A j * (((n : ℤ) - 2 * j) ^ 2 - n) := by
    rw [congrArg (2 * ·) (binary_macWilliams_identity C 2), mul_sum]
    exact sum_congr rfl fun j hj ↦ by
      rw [mul_left_comm, two_mul_krawtchouk_two_two (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  simp only [show ∀ j : ℕ, A j * (((n : ℤ) - 2 * j) ^ 2 - n) = ((n : ℤ) ^ 2 - n) * A j -
      2 * (n : ℤ) * (2 * ((j : ℤ) * A j)) + 4 * ((j : ℤ) ^ 2 * A j) from fun _ ↦ by ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum] at hmw2
  dsimp only [A] at hmw2
  rw [sum_weightDistribution_int_eq_two_pow C, two_mul_sum_mul_weightDistribution C] at hmw2
  linarith

/-- **General division-free Pless power moment of order `3`**:
`8 * ∑ j, j^3 * A_j = 2^k * (n^2(n+3) - (3n^2 + 3n - 2) B₁ + 6n B₂ - 6 B₃)`. -/
theorem eight_mul_sum_cube_mul_weightDistribution (C : LinearCode (ZMod 2) ι) :
    8 * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) =
      (2 ^ Module.finrank (ZMod 2) C : ℤ) *
        ((Fintype.card ι : ℤ) ^ 2 * ((Fintype.card ι : ℤ) + 3) -
          (3 * (Fintype.card ι : ℤ) ^ 2 + 3 * (Fintype.card ι : ℤ) - 2) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 : ℤ) +
          6 * (Fintype.card ι : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 : ℤ) -
          6 * ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 3 : ℤ)) := by
  let n : ℕ := Fintype.card ι
  let A : ℕ → ℤ := fun j ↦ ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ)
  have hmw3 : 6 * ((2 ^ Module.finrank (ZMod 2) C : ℤ) *
      ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 3 : ℤ)) =
      ∑ j ∈ range (n + 1),
        A j * (((n : ℤ) - 2 * j) ^ 3 - (3 * (n : ℤ) - 2) * ((n : ℤ) - 2 * j)) := by
    rw [congrArg (6 * ·) (binary_macWilliams_identity C 3), mul_sum]
    exact sum_congr rfl fun j hj ↦ by
      rw [mul_left_comm, six_mul_krawtchouk_two_three (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  simp only [show ∀ j : ℕ, A j * (((n : ℤ) - 2 * j) ^ 3 - (3 * (n : ℤ) - 2) * ((n : ℤ) - 2 * j)) =
      ((n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) * A j -
        (3 * (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) * (2 * ((j : ℤ) * A j)) +
        3 * (n : ℤ) * (4 * ((j : ℤ) ^ 2 * A j)) - 8 * ((j : ℤ) ^ 3 * A j) from fun _ ↦ by ring,
    sum_sub_distrib, sum_add_distrib, ← mul_sum] at hmw3
  dsimp only [A] at hmw3
  rw [sum_weightDistribution_int_eq_two_pow C, two_mul_sum_mul_weightDistribution C,
    four_mul_sum_sq_mul_weightDistribution C] at hmw3
  linarith

/-- Total count of nonzero codewords in a binary linear code: `∑ j ∈ Icc 1 n, A_j = 2^k - 1`. -/
theorem sum_weightDistribution_Icc_eq_two_pow_sub_one (C : LinearCode (ZMod 2) ι) :
    ∑ j ∈ Icc 1 (Fintype.card ι), (C : Set (ι → ZMod 2)).weightDistribution j =
      2 ^ Module.finrank (ZMod 2) C - 1 := by
  have hsum := sum_weightDistribution_eq_two_pow C
  rw [show range (Fintype.card ι + 1) = insert 0 (Icc 1 (Fintype.card ι)) by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega,
    sum_insert (by rw [mem_Icc]; omega), Set.weightDistribution_zero C.zero_mem] at hsum; omega

private theorem card_eq_zero_of_finrank_eq_zero_of_dual_one_eq_zero {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0)
    (hk : Module.finrank (ZMod 2) C = 0) : Fintype.card ι = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun i ↦ ?_⟩
  obtain ⟨c, hc, hci⟩ := (weightDistribution_euclideanDual_one_eq_zero_iff C).mp hB1 i
  rw [Submodule.finrank_eq_zero.mp hk, Submodule.mem_bot] at hc; exact hci (congrFun hc i)

private theorem two_pow_eq_mul_sub {a k : ℕ} (hk : a ≤ k) :
    (2 ^ k : ℤ) = (2 ^ a : ℤ) * (2 ^ (k - a) : ℤ) := by
  exact_mod_cast (pow_add 2 a (k - a) ▸ congrArg (2 ^ ·) (Nat.add_sub_of_le hk)).symm

/-- **Full-length Pless power moment of order `1`**: when `B₁ = 0`,
`∑ j, j * A_j = 2^(k - 1) * n`. -/
theorem sum_mul_weightDistribution_of_euclideanDual_one_eq_zero {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0) :
    ∑ j ∈ range (Fintype.card ι + 1), j * (C : Set (ι → ZMod 2)).weightDistribution j =
      2 ^ (Module.finrank (ZMod 2) C - 1) * Fintype.card ι := by
  have hz := two_mul_sum_mul_weightDistribution C; rw [hB1, Nat.cast_zero, sub_zero] at hz
  rcases Nat.eq_zero_or_pos (Module.finrank (ZMod 2) C) with hk0 | hkpos
  · simp [card_eq_zero_of_finrank_eq_zero_of_dual_one_eq_zero hB1 hk0]
  · rw [two_pow_eq_mul_sub hkpos] at hz; zify; linarith

/-- **Full-length Pless power moment of order `2`**: when `B₁ = 0`,
`∑ j, j^2 * A_j = 2^(k - 1) * (B₂ + n(n + 1)/2)`. -/
theorem sum_sq_mul_weightDistribution_of_euclideanDual_one_eq_zero {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0) :
    ∑ j ∈ range (Fintype.card ι + 1), j ^ 2 * (C : Set (ι → ZMod 2)).weightDistribution j =
      2 ^ (Module.finrank (ZMod 2) C - 1) *
        ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 +
          Fintype.card ι * (Fintype.card ι + 1) / 2) := by
  rcases Nat.eq_zero_or_pos (Module.finrank (ZMod 2) C) with hk0 | hkpos
  · have hn0 := card_eq_zero_of_finrank_eq_zero_of_dual_one_eq_zero hB1 hk0
    simp [hn0, Set.weightDistribution_eq_zero_of_card_lt (by omega : Fintype.card ι < 2)]
  · have hz := four_mul_sum_sq_mul_weightDistribution C
    rw [hB1, Nat.cast_zero, mul_zero, sub_zero, two_pow_eq_mul_sub hkpos] at hz
    have hdiv2 : (2 : ℤ) * ((Fintype.card ι : ℤ) * ((Fintype.card ι : ℤ) + 1) / 2) =
        (Fintype.card ι : ℤ) * ((Fintype.card ι : ℤ) + 1) :=
      Int.mul_ediv_cancel' (by exact_mod_cast (Nat.even_mul_succ_self (Fintype.card ι)).two_dvd)
    zify; rw [← hdiv2] at hz; linarith

/-- **Full-length division-free Pless power moment of order `3`**: when `B₁ = 0`,
`8 * ∑ j, j^3 * A_j = 2^k * (n^2(n+3) + 6n B₂ - 6 B₃)`. -/
theorem eight_mul_sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero
    {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0) :
    8 * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) =
      (2 ^ Module.finrank (ZMod 2) C : ℤ) *
        ((Fintype.card ι : ℤ) ^ 2 * ((Fintype.card ι : ℤ) + 3) +
          6 * (Fintype.card ι : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 : ℤ) -
          6 * ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 3 : ℤ)) := by
  have h := eight_mul_sum_cube_mul_weightDistribution C
  simpa [hB1] using h

/-- **Full-length Pless power moment of order `3` (`2 ≤ k`)**: when `B₁ = 0` and `2 ≤ k`,
`∑ j, j^3 * A_j = 2^(k - 2) * (3 * (n * B₂ - B₃) + n^2 * (n + 3) / 2)`. -/
theorem sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0)
    (hk : 2 ≤ Module.finrank (ZMod 2) C) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) =
      (2 ^ (Module.finrank (ZMod 2) C - 2) : ℤ) *
        (3 * ((Fintype.card ι : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 : ℤ) -
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 3 : ℤ)) +
          ((Fintype.card ι ^ 2 * (Fintype.card ι + 3) / 2 : ℕ) : ℤ)) := by
  have h := eight_mul_sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero hB1
  have hdiv2 : (2 : ℤ) * ((Fintype.card ι ^ 2 * (Fintype.card ι + 3) / 2 : ℕ) : ℤ) =
      (Fintype.card ι : ℤ) ^ 2 * ((Fintype.card ι : ℤ) + 3) := by
    exact_mod_cast Nat.mul_div_cancel' (by
      rcases Nat.even_or_odd (Fintype.card ι) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨2 * m ^ 2 * (Fintype.card ι + 3), by rw [hm]; ring⟩
      · exact ⟨(2 * m + 1) ^ 2 * (m + 2), by rw [hm]; ring⟩)
  rw [two_pow_eq_mul_sub hk, ← hdiv2, show (2 ^ 2 : ℤ) = 4 by norm_num] at h; linarith

/-- **Full-length Pless power moment of order `3` (`3 ≤ k`)**: when `B₁ = 0` and `3 ≤ k`,
`∑ j, j^3 * A_j = 2^(k - 3) * (n^2 * (n + 3) + 6 * n * B₂ - 6 * B₃)`. -/
theorem sum_cube_mul_weightDistribution_of_three_le_finrank {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0)
    (hk : 3 ≤ Module.finrank (ZMod 2) C) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → ZMod 2)).weightDistribution j : ℤ) =
      (2 ^ (Module.finrank (ZMod 2) C - 3) : ℤ) *
        ((Fintype.card ι : ℤ) ^ 2 * ((Fintype.card ι : ℤ) + 3) +
          6 * (Fintype.card ι : ℤ) *
            ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 2 : ℤ) -
          6 * ((Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 3 : ℤ)) := by
  have h := eight_mul_sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero hB1
  rw [two_pow_eq_mul_sub hk, show (2 ^ 3 : ℤ) = 8 by norm_num] at h; linarith

end BinaryMacWilliams
end TauCeti

/-! ### 3. Binary split weight distribution and Simonis split MacWilliams identity -/

namespace Set

section SplitWeightDistribution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The binary split weight distribution `A_{u, v}(C; S)` of `C` with respect to `S : Finset ι`:
the number of words in `C` having weight `u` on `S` and weight `v` on `Sᶜ`. -/
noncomputable def splitWeightDistribution (C : Set (ι → ZMod 2)) (S : Finset ι) (u v : ℕ) : ℕ :=
  Nat.card {x : ι → ZMod 2 // x ∈ C ∧
    (S.filter fun i ↦ x i ≠ 0).card = u ∧ (Sᶜ.filter fun i ↦ x i ≠ 0).card = v}

/-- Definitional expansion of `Set.splitWeightDistribution`. -/
theorem splitWeightDistribution_def (C : Set (ι → ZMod 2)) (S : Finset ι) (u v : ℕ) :
    C.splitWeightDistribution S u v = Nat.card {x : ι → ZMod 2 // x ∈ C ∧
      (S.filter fun i ↦ x i ≠ 0).card = u ∧ (Sᶜ.filter fun i ↦ x i ≠ 0).card = v} := rfl

/-- For a finite set of words, `splitWeightDistribution` counts a finite filter. -/
theorem splitWeightDistribution_eq_card_filter {C : Set (ι → ZMod 2)} (hC : C.Finite)
    (S : Finset ι) (u v : ℕ) :
    C.splitWeightDistribution S u v = #{x ∈ hC.toFinset |
      (S.filter fun i ↦ x i ≠ 0).card = u ∧ (Sᶜ.filter fun i ↦ x i ≠ 0).card = v} := by
  refine (Nat.card_eq_card_finite_toFinset (hC.subset (t := {x | x ∈ C ∧
    (S.filter fun i ↦ x i ≠ 0).card = u ∧ (Sᶜ.filter fun i ↦ x i ≠ 0).card = v})
    fun _ hx ↦ hx.1)).trans ?_
  congr 1; ext x; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- A set of binary words containing `0` has `A_{0, 0} = 1`. -/
@[simp]
theorem splitWeightDistribution_zero_zero {C : Set (ι → ZMod 2)} (h : 0 ∈ C) (S : Finset ι) :
    C.splitWeightDistribution S 0 0 = 1 := by
  rw [splitWeightDistribution_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, h, by simp, by simp⟩, fun x ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  by_contra hx; by_cases hi : i ∈ S
  · exact Finset.notMem_empty i (Finset.card_eq_zero.mp x.property.2.1 ▸ Finset.mem_filter.mpr ⟨hi,
    hx⟩)
  · exact Finset.notMem_empty i
      (Finset.card_eq_zero.mp x.property.2.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi, hx⟩)

/-- `splitWeightDistribution` vanishes when the left weight exceeds `S.card`. -/
theorem splitWeightDistribution_eq_zero_of_lt_left {C : Set (ι → ZMod 2)} (S : Finset ι)
    {u v : ℕ} (hu : S.card < u) : C.splitWeightDistribution S u v = 0 :=
  (splitWeightDistribution_def C S u v).symm ▸ Nat.card_eq_zero.mpr
    (.inl ⟨fun x ↦ ((Finset.card_filter_le S _).trans_lt hu).ne x.property.2.1⟩)

/-- `splitWeightDistribution` vanishes when the right weight exceeds `Sᶜ.card`. -/
theorem splitWeightDistribution_eq_zero_of_lt_right {C : Set (ι → ZMod 2)} (S : Finset ι)
    {u v : ℕ} (hv : Sᶜ.card < v) : C.splitWeightDistribution S u v = 0 :=
  (splitWeightDistribution_def C S u v).symm ▸ Nat.card_eq_zero.mpr
    (.inl ⟨fun x ↦ ((Finset.card_filter_le Sᶜ _).trans_lt hv).ne x.property.2.2⟩)

/-- A split weight `(u, v)` occurs with positive multiplicity iff some word in `C` realizes it. -/
theorem splitWeightDistribution_ne_zero_iff {C : Set (ι → ZMod 2)} (hC : C.Finite)
    (S : Finset ι) {u v : ℕ} : C.splitWeightDistribution S u v ≠ 0 ↔
      ∃ x ∈ C, (S.filter fun i ↦ x i ≠ 0).card = u ∧ (Sᶜ.filter fun i ↦ x i ≠ 0).card = v := by
  rw [splitWeightDistribution_eq_card_filter hC, Ne, Finset.card_eq_zero, ← Ne,
    Finset.ne_empty_iff_nonempty]; simp [Finset.Nonempty]

/-- Complementing the coordinate subset `S` swaps the two split weight indices. -/
theorem splitWeightDistribution_compl (C : Set (ι → ZMod 2)) (S : Finset ι) (u v : ℕ) :
    C.splitWeightDistribution Sᶜ u v = C.splitWeightDistribution S v u :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦
    and_congr_right fun _ ↦ by rw [compl_compl, and_comm]; rfl)

private theorem hammingNorm_eq_card_filter_add_compl (S : Finset ι) (x : ι → ZMod 2) :
    hammingNorm x = (S.filter fun i ↦ x i ≠ 0).card + (Sᶜ.filter fun i ↦ x i ≠ 0).card := by
  rw [hammingNorm, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1)]
  congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Summing `splitWeightDistribution C S u v` over `u + v = w` recovers `C.weightDistribution w`. -/
theorem sum_splitWeightDistribution_eq_weightDistribution (C : Set (ι → ZMod 2))
    (S : Finset ι) (w : ℕ) :
    ∑ uv ∈ Finset.antidiagonal w, C.splitWeightDistribution S uv.1 uv.2 =
      C.weightDistribution w := by
  have hC : C.Finite := Set.toFinite C
  rw [Set.weightDistribution_eq_card_filter hC]; simp_rw [splitWeightDistribution_eq_card_filter hC]
  rw [Finset.card_eq_sum_card_fiberwise (s := hC.toFinset.filter fun x ↦ hammingNorm x = w)
    (f := fun x : ι → ZMod 2 ↦ ((S.filter fun i ↦ x i ≠ 0).card, (Sᶜ.filter fun i ↦ x i ≠ 0).card))
    (t := Finset.antidiagonal w) fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      rw [← hammingNorm_eq_card_filter_add_compl S x, hx.2]]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.ext_iff] at huv ⊢
  exact ⟨fun ⟨hxC, h1, h2⟩ ↦ ⟨⟨hxC, by rw [hammingNorm_eq_card_filter_add_compl S x, h1, h2, huv]⟩,
    h1, h2⟩, fun ⟨⟨hxC, _⟩, h1, h2⟩ ↦ ⟨hxC, h1, h2⟩⟩

/-- Summing `splitWeightDistribution C S u v` over `0 ≤ u ≤ |S|` and `0 ≤ v ≤ |Sᶜ|` gives
`Nat.card C`. -/
theorem sum_sum_splitWeightDistribution (C : Set (ι → ZMod 2)) (S : Finset ι) :
    ∑ u ∈ Finset.range (S.card + 1), ∑ v ∈ Finset.range (Sᶜ.card + 1),
        C.splitWeightDistribution S u v = Nat.card C := by
  have hC : C.Finite := Set.toFinite C
  rw [Nat.card_eq_card_finite_toFinset hC, ← Finset.sum_product']
  simp_rw [splitWeightDistribution_eq_card_filter hC]
  rw [Finset.card_eq_sum_card_fiberwise (s := hC.toFinset)
    (f := fun x : ι → ZMod 2 ↦ ((S.filter fun i ↦ x i ≠ 0).card, (Sᶜ.filter fun i ↦ x i ≠ 0).card))
    (t := Finset.range (S.card + 1) ×ˢ Finset.range (Sᶜ.card + 1)) fun x _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨Finset.card_filter_le _ _, Finset.card_filter_le _ _⟩]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1

end SplitWeightDistribution

end Set

namespace TauCeti

section SplitMacWilliams

open MvPolynomial

private def splitWt {ι : Type*} (S : Finset ι) (x : ι → ZMod 2) : ℕ :=
  (S.filter fun i ↦ x i ≠ 0).card

private def binChar : AddChar (ZMod 2) ℤ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by fin_cases x <;> fin_cases y <;> decide

private theorem isPrimitive_binChar : binChar.IsPrimitive := by
  intro a ha hmul; rw [(by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a ha] at hmul
  have h1 := congrFun (congrArg DFunLike.coe hmul) 1; simp [binChar] at h1

private theorem sum_binChar_mul_split (c : ZMod 2) (Z : MvPolynomial (Fin 2) ℤ) :
    ∑ a : ZMod 2, C (binChar (c * a)) * (if a = 0 then 1 else Z) =
      if c = 0 then 1 + Z else 1 - Z := by
  rw [(by decide : (univ : Finset (ZMod 2)) = {0, 1}), sum_pair (by decide)]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl <;>
    simp [show binChar 0 = 1 from rfl, show binChar 1 = -1 from rfl, sub_eq_add_neg]

private theorem prod_split_binChar {ι : Type*} (S : Finset ι) (x : ι → ZMod 2)
    (Z : MvPolynomial (Fin 2) ℤ) : ∏ i ∈ S, (if x i = 0 then 1 + Z else 1 - Z) =
      (1 + Z) ^ (S.card - splitWt S x) * (1 - Z) ^ splitWt S x := by
  rw [prod_ite, prod_const, prod_const, splitWt,
    ← card_filter_add_card_filter_not (s := S) (fun i ↦ x i = 0), Nat.add_sub_cancel]

private theorem sum_binChar_dotProduct_smul_splitWeightMonomial
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → ZMod 2) :
    ∑ y : ι → ZMod 2, binChar (x ⬝ᵥ y) •
        (X 0 ^ splitWt S y * X 1 ^ splitWt Sᶜ y : MvPolynomial (Fin 2) ℤ) =
      (1 + X 0) ^ (S.card - splitWt S x) * (1 - X 0) ^ splitWt S x *
        ((1 + X 1) ^ (Sᶜ.card - splitWt Sᶜ x) * (1 - X 1) ^ splitWt Sᶜ x) := by
  have hite (T : Finset ι) (y : ι → ZMod 2) (Z : MvPolynomial (Fin 2) ℤ) :
      ∏ i ∈ T, (if y i = 0 then (1 : MvPolynomial (Fin 2) ℤ) else Z) = Z ^ splitWt T y := by
    rw [prod_ite, prod_const, prod_const, one_pow, one_mul, splitWt]
  have hprod_y (y : ι → ZMod 2) :
      (X 0 ^ splitWt S y * X 1 ^ splitWt Sᶜ y : MvPolynomial (Fin 2) ℤ) = ∏ i : ι,
        (if y i = 0 then (1 : MvPolynomial (Fin 2) ℤ) else if i ∈ S then X 0 else X 1) := by
    rw [← prod_mul_prod_compl S, ← hite S y (X 0), ← hite Sᶜ y (X 1)]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi ↦ by simp [hi])
      (prod_congr rfl fun i hi ↦ by simp [mem_compl.mp hi])
  have hdot (y : ι → ZMod 2) : binChar (x ⬝ᵥ y) = ∏ i : ι, binChar (x i * y i) :=
    map_prod binChar.toMonoidHom (fun i ↦ Multiplicative.ofAdd (x i * y i)) univ
  simp_rw [smul_eq_C_mul, hprod_y, hdot, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦ C (binChar (x i * a)) *
    (if a = 0 then (1 : MvPolynomial (Fin 2) ℤ) else if i ∈ S then X 0 else X 1)),
    ← prod_mul_prod_compl S]
  exact congrArg₂ (· * ·)
    (by rw [prod_congr rfl fun i hi ↦ by simpa [hi] using sum_binChar_mul_split (x i) (X 0),
      prod_split_binChar])
    (by rw [prod_congr rfl fun i hi ↦ by
      simpa [mem_compl.mp hi] using sum_binChar_mul_split (x i) (X 1), prod_split_binChar])

private theorem single_pair_eq_iff (a b u v : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
        Finsupp.single 0 u + Finsupp.single 1 v ↔ a = u ∧ b = v := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa [Finsupp.single_apply] using DFunLike.congr_fun h 0
  · simpa [Finsupp.single_apply] using DFunLike.congr_fun h 1

private theorem coeff_aeval_X_zero_mul_aeval_X_one (p q : Polynomial ℤ) (u v : ℕ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℤ) p *
        Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℤ) q).coeff
        (Finsupp.single 0 u + Finsupp.single 1 v) = p.coeff u * q.coeff v := by
  have hae (r : Polynomial ℤ) (x : MvPolynomial (Fin 2) ℤ) : Polynomial.aeval x r =
      ∑ k ∈ range (r.natDegree + 1), C (r.coeff k) * x ^ k := by
    rw [Polynomial.aeval_eq_sum_range]; exact sum_congr rfl fun k _ ↦ by simp [smul_eq_C_mul]
  rw [hae p (X 0), hae q (X 1), sum_mul]; simp_rw [mul_sum, coeff_sum]
  have hterm (k l : ℕ) : ((C (p.coeff k) * X 0 ^ k : MvPolynomial (Fin 2) ℤ) *
      (C (q.coeff l) * X 1 ^ l)).coeff (Finsupp.single 0 u + Finsupp.single 1 v) =
      if k = u ∧ l = v then p.coeff k * q.coeff l else 0 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, C_mul_monomial,
      monomial_mul_monomial, mul_one, mul_one, coeff_monomial]
    exact if_congr (eq_comm.trans (single_pair_eq_iff k l u v)) rfl rfl
  simp_rw [hterm, ← sum_product']; rw [sum_eq_single (u, v)]
  · simp
  · rintro ⟨k, l⟩ _ hne; simp [show ¬ (k = u ∧ l = v) from fun ⟨hk, hl⟩ ↦ hne (Prod.ext hk hl)]
  · intro huv; rcases not_and_or.mp (by simpa [mem_product, mem_range] using huv :
        ¬ (u < p.natDegree + 1 ∧ v < q.natDegree + 1)) with hu | hv
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < u)]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < v)]

private theorem coeff_split_krawtchouk_term (n₁ n₂ a b u v : ℕ) :
    (((1 + X 0 : MvPolynomial (Fin 2) ℤ) ^ (n₁ - a) * (1 - X 0) ^ a) *
      ((1 + X 1 : MvPolynomial (Fin 2) ℤ) ^ (n₂ - b) * (1 - X 1) ^ b)).coeff
        (Finsupp.single 0 u + Finsupp.single 1 v) = krawtchouk 2 n₁ u a * krawtchouk 2 n₂ v b := by
  let p : Polynomial ℤ := (1 + Polynomial.X) ^ (n₁ - a) * (1 - Polynomial.X) ^ a
  let q : Polynomial ℤ := (1 + Polynomial.X) ^ (n₂ - b) * (1 - Polynomial.X) ^ b
  rw [show ((1 + X 0 : MvPolynomial (Fin 2) ℤ) ^ (n₁ - a) * (1 - X 0) ^ a) *
      ((1 + X 1) ^ (n₂ - b) * (1 - X 1) ^ b) =
      Polynomial.aeval (X 0) p * Polynomial.aeval (X 1) q by simp [p, q],
    coeff_aeval_X_zero_mul_aeval_X_one,
    show p.coeff u = krawtchouk 2 n₁ u a by
      simpa [p, show (2 - 1 : Polynomial ℤ) = 1 by norm_num] using
        coeff_krawtchouk_generating 2 n₁ u a,
    show q.coeff v = krawtchouk 2 n₂ v b by
      simpa [q, show (2 - 1 : Polynomial ℤ) = 1 by norm_num] using
        coeff_krawtchouk_generating 2 n₂ v b]

private theorem card_filter_coe_splitWt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : LinearCode (ZMod 2) ι) [Fintype D] (S : Finset ι) (u v : ℕ) :
    (univ.filter fun y : D ↦
        splitWt S (y : ι → ZMod 2) = u ∧ splitWt Sᶜ (y : ι → ZMod 2) = v).card =
      (D : Set (ι → ZMod 2)).splitWeightDistribution S u v := by
  rw [Set.splitWeightDistribution_eq_card_filter (Set.toFinite _)]
  refine card_bij (fun y _ ↦ (y : ι → ZMod 2)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · exact fun y hy ↦ by
      simp only [mem_filter, mem_univ, true_and, Set.Finite.mem_toFinset, SetLike.mem_coe] at hy ⊢
      exact ⟨y.property, hy⟩
  · exact fun y hy ↦ by
      simp only [mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hy
      exact ⟨⟨y, hy.1⟩, by simpa [splitWt] using hy.2, rfl⟩

/-- **Simonis binary split MacWilliams identity**:
`2^k * B_{u, v}(C; S) = ∑ a ≤ |S|, ∑ b ≤ |Sᶜ|, A_{a, b}(C; S) * K_u^{|S|}(a) * K_v^{|Sᶜ|}(b)`. -/
theorem splitMacWilliams_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LinearCode (ZMod 2) ι) (S : Finset ι) (u v : ℕ) :
    (2 ^ Module.finrank (ZMod 2) C : ℤ) *
        (Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S u v =
      ∑ a ∈ range (S.card + 1), ∑ b ∈ range (Sᶜ.card + 1),
        ((C : Set (ι → ZMod 2)).splitWeightDistribution S a b : ℤ) *
          krawtchouk 2 S.card u a * krawtchouk 2 Sᶜ.card v b := by
  classical
  have hpoisson := Submodule.sum_sum_addChar_dotProduct_smul (C := C) isPrimitive_binChar
    (fun y : ι → ZMod 2 ↦ (X 0 ^ splitWt S y * X 1 ^ splitWt Sᶜ y : MvPolynomial (Fin 2) ℤ))
  simp_rw [sum_binChar_dotProduct_smul_splitWeightMonomial] at hpoisson
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff (Finsupp.single 0 u + Finsupp.single 1 v)) hpoisson
  have hcardC : (Fintype.card C : ℤ) = (2 ^ Module.finrank (ZMod 2) C : ℤ) := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := C)).symm.trans (natCard_binaryLinearCode C)
  refine Eq.trans ?_ (hcoeff.symm.trans ?_)
  · rw [nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul, coeff_sum]
    have hterm (y : Submodule.euclideanDual C) :
        (X 0 ^ splitWt S (y : ι → ZMod 2) * X 1 ^ splitWt Sᶜ (y : ι → ZMod 2) :
          MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single 0 u + Finsupp.single 1 v) =
          if splitWt S (y : ι → ZMod 2) = u ∧ splitWt Sᶜ (y : ι → ZMod 2) = v
            then (1 : ℤ) else 0 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
      exact if_congr (eq_comm.trans (single_pair_eq_iff _ _ u v)) rfl rfl
    simp_rw [hterm, sum_boole, card_filter_coe_splitWt, hcardC]
  · rw [coeff_sum]; simp_rw [coeff_split_krawtchouk_term, ← sum_product']
    rw [← sum_fiberwise_of_maps_to (g := fun c : C ↦ (splitWt S c, splitWt Sᶜ c))
      (t := range (S.card + 1) ×ˢ range (Sᶜ.card + 1)) (fun c _ ↦ by
        simp only [mem_product, mem_range, Nat.lt_succ_iff, splitWt]
        exact ⟨card_filter_le _ _, card_filter_le _ _⟩)]
    refine sum_congr rfl fun ab _ ↦ ?_
    have hfilt : (univ.filter fun c : C ↦ (splitWt S c, splitWt Sᶜ c) = ab) =
        univ.filter fun c : C ↦ splitWt S c = ab.1 ∧ splitWt Sᶜ c = ab.2 := by
      ext c; simp [Prod.ext_iff]
    rw [sum_congr rfl fun c hc ↦ by
        rw [show splitWt S c = ab.1 from congrArg Prod.fst (mem_filter.mp hc).2,
          show splitWt Sᶜ c = ab.2 from congrArg Prod.snd (mem_filter.mp hc).2],
      sum_const, nsmul_eq_mul, hfilt, card_filter_coe_splitWt, mul_assoc]

/-- **Non-negativity of the binary split Krawtchouk transform**. -/
theorem sum_splitWeightDistribution_mul_krawtchouk_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LinearCode (ZMod 2) ι) (S : Finset ι) (u v : ℕ) :
    0 ≤ ∑ a ∈ range (S.card + 1), ∑ b ∈ range (Sᶜ.card + 1),
      ((C : Set (ι → ZMod 2)).splitWeightDistribution S a b : ℤ) *
        krawtchouk 2 S.card u a * krawtchouk 2 Sᶜ.card v b := by
  rw [← splitMacWilliams_identity C S u v]; positivity

private theorem splitWeightDistribution_eq_zero_of_sum_one_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Set (ι → ZMod 2)}
    (h1 : D.weightDistribution 1 = 0) (S : Finset ι) {u v : ℕ} (huv : u + v = 1) :
    D.splitWeightDistribution S u v = 0 := by
  have hsum := Set.sum_splitWeightDistribution_eq_weightDistribution D S 1; rw [h1] at hsum
  have hle := single_le_sum (f := fun p : ℕ × ℕ ↦ D.splitWeightDistribution S p.1 p.2)
    (fun _ _ ↦ Nat.zero_le _) ((mem_antidiagonal (a := (u, v))).mpr huv)
  dsimp only at hle; omega

/-- For a full-length binary linear code (`B₁ = 0`), `B_{1, 0} = 0` for every subset `S`. -/
theorem splitWeightDistribution_euclideanDual_one_zero_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0)
    (S : Finset ι) :
    (Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S 1 0 = 0 :=
  splitWeightDistribution_eq_zero_of_sum_one_eq_zero hB1 S rfl

/-- For a full-length binary linear code (`B₁ = 0`), `B_{0, 1} = 0` for every subset `S`. -/
theorem splitWeightDistribution_euclideanDual_zero_one_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0)
    (S : Finset ι) :
    (Submodule.euclideanDual C : Set (ι → ZMod 2)).splitWeightDistribution S 0 1 = 0 :=
  splitWeightDistribution_eq_zero_of_sum_one_eq_zero hB1 S rfl

/-- For a full-length binary linear code (`B₁ = 0`), `∑ a, b, A_{a, b}(C; S) * (|S| - 2a) = 0`. -/
theorem sum_splitWeightDistribution_mul_sub_two_mul_left_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0) (S : Finset ι) :
    ∑ a ∈ range (S.card + 1), ∑ b ∈ range (Sᶜ.card + 1),
        ((C : Set (ι → ZMod 2)).splitWeightDistribution S a b : ℤ) * ((S.card : ℤ) - 2 * a) =
      0 := by
  have h := splitMacWilliams_identity C S 1 0
  rw [splitWeightDistribution_euclideanDual_one_zero_eq_zero hB1 S, Nat.cast_zero, mul_zero] at h
  rw [h]; exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b _ ↦ by
    rw [krawtchouk_two_one (Nat.lt_succ_iff.mp (mem_range.mp ha)), krawtchouk_two_zero, mul_one]

/-- For a full-length binary linear code (`B₁ = 0`), `∑ a, b, A_{a, b}(C; S) * (|Sᶜ| - 2b) = 0`. -/
theorem sum_splitWeightDistribution_mul_sub_two_mul_right_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : LinearCode (ZMod 2) ι}
    (hB1 : (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution 1 = 0) (S : Finset ι) :
    ∑ a ∈ range (S.card + 1), ∑ b ∈ range (Sᶜ.card + 1),
        ((C : Set (ι → ZMod 2)).splitWeightDistribution S a b : ℤ) * ((Sᶜ.card : ℤ) - 2 * b) =
      0 := by
  have h := splitMacWilliams_identity C S 0 1
  rw [splitWeightDistribution_euclideanDual_zero_one_eq_zero hB1 S, Nat.cast_zero, mul_zero] at h
  rw [h]; exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b hb ↦ by
    rw [krawtchouk_two_zero, mul_one, krawtchouk_two_one (Nat.lt_succ_iff.mp (mem_range.mp hb))]

end SplitMacWilliams

/-! ### 4. Nontrivial witnesses -/

section Witness

/-- Positive `[Nontrivial]` witness: the `[3, 2, 2]_2` single-parity-check code has `B₁ = B₂ = 0`,
`B₃ = 1`, third power moment `24`, and split weight multiplicity `A_{1, 1} = 2` on `S = {0, 1}`. -/
theorem witness_singleParityCheckCode_fin_three :
    let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
    Module.finrank (ZMod 2) C = 2 ∧
      (Submodule.euclideanDual C : Set (Fin 3 → ZMod 2)).weightDistribution 1 = 0 ∧
      (Submodule.euclideanDual C : Set (Fin 3 → ZMod 2)).weightDistribution 2 = 0 ∧
      (Submodule.euclideanDual C : Set (Fin 3 → ZMod 2)).weightDistribution 3 = 1 ∧
      ∑ j ∈ range 4, j ^ 3 * (C : Set (Fin 3 → ZMod 2)).weightDistribution j = 24 ∧
      (C : Set (Fin 3 → ZMod 2)).splitWeightDistribution ({0, 1} : Finset (Fin 3)) 1 1 = 2 := by
  let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
  have hk : Module.finrank (ZMod 2) C = 2 := (Nat.pow_right_injective (by decide : 1 < 2) (by
    dsimp only; rw [← natCard_binaryLinearCode C]; simp [C, natCard_singleParityCheckCode])).symm
  have hB1 : (Submodule.euclideanDual C : Set (Fin 3 → ZMod 2)).weightDistribution 1 = 0 := by
    rw [weightDistribution_euclideanDual_one_eq_zero_iff]; intro i; fin_cases i <;> first
      | exact ⟨![1, 1, 0], (mem_singleParityCheckCode (ZMod 2) (Fin 3)).mpr (by decide), by decide⟩
      | exact ⟨![1, 0, 1], (mem_singleParityCheckCode (ZMod 2) (Fin 3)).mpr (by decide), by decide⟩
  have hB2 : (Submodule.euclideanDual C : Set (Fin 3 → ZMod 2)).weightDistribution 2 = 0 := by
    rw [weightDistribution_euclideanDual_two_eq_zero_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨![1, 0, 1], (mem_singleParityCheckCode (ZMod 2) (Fin 3)).mpr (by decide), by decide⟩
      | exact ⟨![1, 1, 0], (mem_singleParityCheckCode (ZMod 2) (Fin 3)).mpr (by decide), by decide⟩
  have hB3 : (Submodule.euclideanDual C : Set (Fin 3 → ZMod 2)).weightDistribution 3 = 1 := by
    rw [euclideanDual_singleParityCheckCode, Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
    refine ⟨⟨Function.const (Fin 3) 1, (mem_repetitionCode _ _).mpr ⟨1, rfl⟩, by decide⟩,
      fun x ↦ Subtype.ext ?_⟩
    obtain ⟨a, ha⟩ := (mem_repetitionCode (ZMod 2) (Fin 3)).mp x.property.1
    have hx :=
      x.property.2; rw [← ha] at hx ⊢; fin_cases a <;> first | exact absurd hx (by decide) | rfl
  have hcube : ∑ j ∈ range 4, j ^ 3 * (C : Set (Fin 3 → ZMod 2)).weightDistribution j = 24 := by
    have hz := sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero hB1 (by rw [hk])
    rw [hk, hB2, hB3] at hz; norm_num [Fintype.card_fin] at hz; exact_mod_cast hz
  have hsplit : (C : Set (Fin 3 → ZMod 2)).splitWeightDistribution ({0, 1} : Finset (Fin 3)) 1 1 =
      2 := by
    rw [Set.splitWeightDistribution_eq_card_filter (Set.toFinite _),
      show (Set.toFinite (C : Set (Fin 3 → ZMod 2))).toFinset = univ.filter fun x : Fin 3 → ZMod 2 ↦
        ∑ i : Fin 3, x i = 0 by ext x; simp [C, mem_singleParityCheckCode]]; decide
  exact ⟨hk, hB1, hB2, hB3, hcube, hsplit⟩

/-- Negative `[Nontrivial]` witness: `(⊥ : LinearCode (ZMod 2) (Fin 2))` fails full-length
(`B₁ = 2 ≠ 0`). -/
theorem witness_bot_fin_two : (Submodule.euclideanDual (⊥ : LinearCode (ZMod 2) (Fin 2)) :
    Set (Fin 2 → ZMod 2)).weightDistribution 1 = 2 := by
  rw [Submodule.euclideanDual_bot_eq_top, Set.weightDistribution_eq_card_filter (Set.toFinite _),
    show (Set.toFinite ((⊤ : LinearCode (ZMod 2) (Fin 2)) : Set (Fin 2 → ZMod 2))).toFinset =
      univ by ext x; simp]; decide

end Witness
end TauCeti
