/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.RegularSequence.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Polynomial Growth Bounds for `(ℤ, k)`-Regular Sequences

This module proves the Allouche–Shallit polynomial growth bound for `k`-regular sequences (`k ≥ 2`)
valued in any normed abelian group `M`, built directly on top of
`PaperLib.Computability.IsKRegular` from `PaperLib.Computability.RegularSequence.Basic`:

- `PaperLib.Computability.isKRegular_exists_norm_le_mul_pow`:
  `∃ B C, 0 ≤ B ∧ ∀ n ≥ 1, ‖a n‖ ≤ B * n ^ C`.
- `PaperLib.Computability.isKRegular_exists_norm_le_mul_pow_add_one`:
  `∃ B C, 0 ≤ B ∧ ∀ n, ‖a n‖ ≤ B * (n + 1) ^ C`.
- `PaperLib.Computability.isKRegular_exists_isBigO_pow`:
  `∃ C, a =O[Filter.atTop] fun n ↦ (n : ℝ) ^ C`.
- `PaperLib.Computability.isKRegular_exists_abs_le_mul_pow_int`: integer specialization
  `|(a n : ℝ)| ≤ B * n ^ C` for `n ≥ 1`.
- `PaperLib.Computability.not_isKRegular_int_two_pow`: exponential separation witness showing
  `n ↦ (2 : ℤ) ^ n` is not `(ℤ, k)`-regular for any `k ≥ 2`, while `2 ≤ k` cannot be omitted.

All results hold under standard Lean axioms.

## Main results

- `PaperLib.Computability.isKRegular_exists_norm_le_mul_pow`
- `PaperLib.Computability.isKRegular_exists_norm_le_mul_pow_add_one`
- `PaperLib.Computability.isKRegular_exists_isBigO_pow`
- `PaperLib.Computability.isKRegular_exists_abs_le_mul_pow_int`
- `PaperLib.Computability.not_isKRegular_int_two_pow`

## References

- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoretical Computer Science
  **98** (1992), 163–197, `doi:10.1016/0304-3975(92)90001-v`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, Cambridge, 2003, Chapter 16, `doi:10.1017/cbo9780511546563`.
* Bartosz Sobolewski, Maciej Ulas, *Solutions of certain meta-Fibonacci recurrences*,
  arXiv:2204.04011 (2022) (source licensed under CC BY 4.0).

## Tags

k-regular sequence, polynomial growth, Allouche-Shallit, exponential separation
-/

public section

namespace PaperLib.Computability

open TauCeti

/-! ### Allouche–Shallit polynomial growth bound -/

section PolynomialGrowth

private lemma exists_norm_le_mul_pow_digits {k : ℕ} (hk : 2 ≤ k) {M : Type*}
    [NormedAddCommGroup M] {a : ℕ → M} (ha : IsKRegular ℤ k a) :
    ∃ (B₀ K : ℝ), 0 ≤ B₀ ∧ 1 ≤ K ∧ ∀ n : ℕ, ‖a n‖ ≤ B₀ * K ^ (Nat.digits k n).length := by
  classical
  rw [isKRegular_iff, Submodule.fg_span_iff_fg_span_finset_subset] at ha
  obtain ⟨s₀, hs₀_sub, hs₀_span⟩ := ha
  let s : Finset (ℕ → M) := insert a s₀
  have hs_sub : (s : Set (ℕ → M)) ⊆ kernel k a := by
    rw [Finset.coe_insert]
    exact Set.insert_subset (self_mem_kernel k a) hs₀_sub
  have hs_span : Submodule.span ℤ (kernel k a) = Submodule.span ℤ (s : Set (ℕ → M)) :=
    le_antisymm (hs₀_span ▸ Submodule.span_mono (Finset.subset_insert a s₀))
      (Submodule.span_le.mpr (hs_sub.trans Submodule.subset_span))
  have hstep : ∀ (g : s) (d : Fin k), ∃ c : s → ℤ,
      (fun n ↦ g.val (k * n + d.val)) = ∑ g' : s, c g' • g'.val := fun g d ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp <| hs_span ▸ Submodule.subset_span
      (kernel_subset (hs_sub g.property) (apply_mul_add_mem_kernel d.isLt))
    exact ⟨c, hc.symm⟩
  choose c hc using hstep
  let B₀ : ℝ := 1 + ∑ g : s, ‖g.val 0‖
  let K : ℝ := 1 + ∑ g : s, ∑ d : Fin k, ∑ g' : s, |(c g d g' : ℝ)|
  have hB₀_nonneg : 0 ≤ B₀ := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ ↦ norm_nonneg _)
  have hK_ge : 1 ≤ K := le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hzero : ∀ g : s, ‖g.val 0‖ ≤ B₀ := fun g ↦
    (Finset.single_le_sum (fun g₀ _ ↦ norm_nonneg (g₀.val 0)) (Finset.mem_univ g)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hbound : ∀ (L n : ℕ), (Nat.digits k n).length ≤ L → ∀ g : s, ‖g.val n‖ ≤ B₀ * K ^ L := by
    intro L
    induction L with
    | zero =>
      intro n hn g
      have hlt : n < k ^ 0 :=
        (Nat.digits_length_le_iff (by omega) n).mp (Nat.eq_zero_of_le_zero hn ▸ le_rfl)
      rw [pow_zero] at hlt
      obtain rfl : n = 0 := by omega
      simpa using hzero g
    | succ L ih =>
      intro n hn g
      rcases eq_or_ne n 0 with rfl | _
      · exact (hzero g).trans
          (by simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hK_ge) hB₀_nonneg)
      · have hlt : n < k ^ (L + 1) := (Nat.digits_length_le_iff (by omega) n).mp hn
        have hdiv_len : (Nat.digits k (n / k)).length ≤ L :=
          (Nat.digits_length_le_iff (by omega) (n / k)).mpr
            (by rw [pow_succ'] at hlt; exact Nat.div_lt_of_lt_mul hlt)
        let d : Fin k := ⟨n % k, Nat.mod_lt n (by omega)⟩
        have hdecomp : g.val n = ∑ g' : s, c g d g' • g'.val (n / k) := by
          have hc_eval := congrFun (hc g d) (n / k)
          rw [Nat.div_add_mod n k] at hc_eval
          simpa [Finset.sum_apply] using hc_eval
        have hsum_le : ∑ g' : s, |(c g d g' : ℝ)| ≤ K :=
          (Finset.single_le_sum (f := fun d₀ ↦ ∑ g' : s, |(c g d₀ g' : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d)).trans
            ((Finset.single_le_sum (f := fun g₀ ↦ ∑ d₀ : Fin k, ∑ g' : s, |(c g₀ d₀ g' : ℝ)|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ g)).trans (le_add_of_nonneg_left zero_le_one))
        have hpow_nonneg : 0 ≤ B₀ * K ^ L :=
          mul_nonneg hB₀_nonneg (pow_nonneg (zero_le_one.trans hK_ge) L)
        calc
          ‖g.val n‖ ≤ ∑ g' : s, ‖c g d g' • g'.val (n / k)‖ := by
            rw [hdecomp]
            exact norm_sum_le _ _
          _ ≤ ∑ g' : s, |(c g d g' : ℝ)| * ‖g'.val (n / k)‖ := Finset.sum_le_sum fun g' _ ↦ by
            simpa [Int.norm_eq_abs] using norm_zsmul_le (c g d g') (g'.val (n / k))
          _ ≤ ∑ g' : s, |(c g d g' : ℝ)| * (B₀ * K ^ L) := Finset.sum_le_sum fun g' _ ↦
            mul_le_mul_of_nonneg_left (ih (n / k) hdiv_len g') (abs_nonneg _)
          _ = (∑ g' : s, |(c g d g' : ℝ)|) * (B₀ * K ^ L) := (Finset.sum_mul _ _ _).symm
          _ ≤ K * (B₀ * K ^ L) := mul_le_mul_of_nonneg_right hsum_le hpow_nonneg
          _ = B₀ * K ^ (L + 1) := by ring
  exact ⟨B₀, K, hB₀_nonneg, hK_ge, fun n ↦
    hbound (Nat.digits k n).length n le_rfl ⟨a, Finset.mem_insert_self a s₀⟩⟩

private lemma exists_norm_le_mul_pow_joint {k : ℕ} (hk : 2 ≤ k) {M : Type*}
    [NormedAddCommGroup M] {a : ℕ → M} (ha : IsKRegular ℤ k a) :
    ∃ (B : ℝ) (C : ℕ), 0 ≤ B ∧
      (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ B * (n : ℝ) ^ C) ∧
      (∀ n : ℕ, ‖a n‖ ≤ B * ((n : ℝ) + 1) ^ C) := by
  obtain ⟨B₀, K, hB₀_nonneg, hK_ge, hdig⟩ := exists_norm_le_mul_pow_digits hk ha
  obtain ⟨C, hKC⟩ := exists_nat_gt K
  have hK_le_pow : K ≤ (k : ℝ) ^ C :=
    hKC.le.trans (by exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk C)))
  have hk_pow_ge_one : (1 : ℝ) ≤ (k : ℝ) ^ C :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  let B : ℝ := B₀ * (k : ℝ) ^ C
  have hB_nonneg : 0 ≤ B := mul_nonneg hB₀_nonneg (zero_le_one.trans hk_pow_ge_one)
  have hpos : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ B * (n : ℝ) ^ C := fun n hn ↦ by
    have hK_pow : K ^ (Nat.digits k n).length ≤ (k : ℝ) ^ C * (n : ℝ) ^ C := by
      calc
        K ^ (Nat.digits k n).length ≤ ((k : ℝ) ^ C) ^ (Nat.digits k n).length :=
          pow_le_pow_left₀ (zero_le_one.trans hK_ge) hK_le_pow _
        _ = ((k ^ (Nat.digits k n).length : ℕ) : ℝ) ^ C := by
          rw [← pow_mul, mul_comm, pow_mul, Nat.cast_pow]
        _ ≤ ((k * n : ℕ) : ℝ) ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Nat.base_pow_length_digits_le k n (by omega) (by omega))) C
        _ = (k : ℝ) ^ C * (n : ℝ) ^ C := by rw [Nat.cast_mul, mul_pow]
    calc
      ‖a n‖ ≤ B₀ * K ^ (Nat.digits k n).length := hdig n
      _ ≤ B₀ * ((k : ℝ) ^ C * (n : ℝ) ^ C) := mul_le_mul_of_nonneg_left hK_pow hB₀_nonneg
      _ = B * (n : ℝ) ^ C := by ring
  refine ⟨B, C, hB_nonneg, hpos, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (by simpa using hdig 0 : ‖a 0‖ ≤ B₀).trans <| by
      simpa [B] using mul_le_mul_of_nonneg_left hk_pow_ge_one hB₀_nonneg
  · exact (hpos n (Nat.pos_of_ne_zero hn0)).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) C) hB_nonneg

/-- **Allouche–Shallit polynomial growth bound**: for `2 ≤ k`, any `(ℤ, k)`-regular sequence
valued in a normed abelian group satisfies `∃ B C, 0 ≤ B ∧ ∀ n ≥ 1, ‖a n‖ ≤ B * n ^ C`. -/
theorem isKRegular_exists_norm_le_mul_pow {k : ℕ} (hk : 2 ≤ k) {M : Type*}
    [NormedAddCommGroup M] {a : ℕ → M} (ha : IsKRegular ℤ k a) :
    ∃ (B : ℝ) (C : ℕ), 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ B * (n : ℝ) ^ C := by
  obtain ⟨B, C, hB, hpos, -⟩ := exists_norm_le_mul_pow_joint hk ha
  exact ⟨B, C, hB, hpos⟩

/-- Global polynomial growth bound valid for all `n : ℕ` (including `n = 0`): for `2 ≤ k`, any
`(ℤ, k)`-regular sequence satisfies `‖a n‖ ≤ B * (n + 1) ^ C` for all `n : ℕ`. -/
theorem isKRegular_exists_norm_le_mul_pow_add_one {k : ℕ} (hk : 2 ≤ k) {M : Type*}
    [NormedAddCommGroup M] {a : ℕ → M} (ha : IsKRegular ℤ k a) :
    ∃ (B : ℝ) (C : ℕ), 0 ≤ B ∧ ∀ n : ℕ, ‖a n‖ ≤ B * ((n : ℝ) + 1) ^ C := by
  obtain ⟨B, C, hB, -, hall⟩ := exists_norm_le_mul_pow_joint hk ha
  exact ⟨B, C, hB, hall⟩

/-- Asymptotic big-O polynomial growth bound: for `2 ≤ k`, any `(ℤ, k)`-regular sequence valued in
a normed abelian group satisfies `a =O[Filter.atTop] fun n ↦ (n : ℝ) ^ C` for some `C : ℕ`. -/
theorem isKRegular_exists_isBigO_pow {k : ℕ} (hk : 2 ≤ k) {M : Type*} [NormedAddCommGroup M]
    {a : ℕ → M} (ha : IsKRegular ℤ k a) :
    ∃ C : ℕ, a =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ C := by
  obtain ⟨B, C, -, hpos⟩ := isKRegular_exists_norm_le_mul_pow hk ha
  refine ⟨C, Asymptotics.IsBigO.of_bound B (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)⟩
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) C)]
  exact hpos n hn

/-- Integer specialization of the Allouche–Shallit polynomial growth bound: for `2 ≤ k`, any
`(ℤ, k)`-regular sequence `a : ℕ → ℤ` satisfies `|(a n : ℝ)| ≤ B * (n : ℝ) ^ C` for all
`n ≥ 1`. -/
theorem isKRegular_exists_abs_le_mul_pow_int {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℤ}
    (ha : IsKRegular ℤ k a) :
    ∃ (B : ℝ) (C : ℕ), 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → |(a n : ℝ)| ≤ B * (n : ℝ) ^ C := by
  obtain ⟨B, C, hB, hpos⟩ := isKRegular_exists_norm_le_mul_pow hk ha
  exact ⟨B, C, hB, fun n hn ↦ by simpa [Int.norm_eq_abs] using hpos n hn⟩

end PolynomialGrowth

/-! ### Exponential separation witness -/

section ExponentialWitness

/-- The exponential sequence `n ↦ (2 : ℤ) ^ n` is not `(ℤ, k)`-regular in any base `k ≥ 2`
(contrasting with `k ≤ 1`, where every sequence has a singleton `k`-kernel). -/
theorem not_isKRegular_int_two_pow :
    ∀ k : ℕ, 2 ≤ k → ¬ IsKRegular ℤ k fun n : ℕ ↦ ((2 : ℤ) ^ n) := fun _ hk ↦ by
  simpa [Nat.cast_pow] using not_isKRegular_pow_int (b := 2) hk le_rfl

end ExponentialWitness

end PaperLib.Computability
