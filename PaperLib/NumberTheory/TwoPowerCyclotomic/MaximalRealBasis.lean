module

public import PaperLib.NumberTheory.TwoPowerCyclotomic.Sequences
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.PowerBasis

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Integral Bases and Nilpotent Mod-2 Ideal of the Maximal Real Two-Power Cyclotomic Subfield

For `n : ℕ`, let `K = CyclotomicField (2 ^ n) ℚ` with primitive `2 ^ n`-th root of unity
`α_n = twoPowZeta n`, maximal real subfield `K⁺ = realCyclotomicFieldTwoPow n`, ring of integers
`𝓞 K⁺`, and mod-`2` quotient `twoPowModTwo n = 𝓞 K⁺ ⧸ (2)`. We prove Waring–Chebyshev and binomial
power expansions, Chebyshev and power integral bases of `𝓞 K⁺` (`2 ≤ n`), the special integral basis
`B` (`3 ≤ n`) with parity criteria and mod-`2` multiplication table, and the ideal
`R̃ = R_ℤ + 2 𝓞 K⁺` whose mod-`2` image squares to `⊥`.

## Main declarations

- `NumberField.TwoPowerCyclotomic.twoPowS_even_waring_expansion`, `twoPowS_odd_waring_expansion`,
  `twoPowS_one_pow_even`, `twoPowS_one_pow_odd`.
- `NumberField.TwoPowerCyclotomic.twoPowChebyshevBasisFun`, `twoPowChebyshevBasis`,
  `twoPowRealPowerBasis`, `twoPowModTwoMk_chebyshev_sum_eq_zero_iff`,
  `twoPowModTwoMk_chebyshev_sum_eq_one_iff`.
- `NumberField.TwoPowerCyclotomic.twoPowSpecialBasisFun`, `twoPowSpecialBasis`,
  `twoPowModTwoMk_specialBasis_sum_eq_zero_iff`, `twoPowModTwoMk_specialBasis_sum_eq_one_iff`,
  `twoPowModTwoMk_eighth_and_twoPowR_sum_eq_zero_iff`, `twoPowS_eighth_add_eq_twoPowR_sub_twoPowS`,
  `twoPowS_mul_twoPowS_eq_add_twoPowR_sub`, `twoPowModTwoMk_twoPowS_mul_twoPowS_twoPowR_sub`,
  `twoPowModTwoMk_twoPowS_mul_twoPowS_eighth`, `twoPowModTwoMk_twoPowS_eighth_mul_twoPowR`.
- `NumberField.TwoPowerCyclotomic.twoPowSubgroupRZ`, `twoPowIdealR`, `twoPowModTwoIdealR`,
  `twoPowIdealR_mul_self_le_span_two`, `twoPowModTwoIdealR_mul_self_eq_bot`,
  `twoPowModTwoIdealR_four_ne_bot`, `twoPowModTwoMk_four_eighth_ne_zero`.

## References

* Rifkhat Zh. Aleeev, Olga V. Mitina, Aleksandra D. Godova, *Units of integral group rings of
  cyclic $2$-groups*, arXiv:2109.00717 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumberField.TwoPowerCyclotomic

open Complex IntermediateField IsCyclotomicExtension.Rat NumberField
open scoped NumberField

private abbrev OReal (n : ℕ) := 𝓞 (realCyclotomicFieldTwoPow n)

private abbrev KTwoPow (n : ℕ) := CyclotomicField (2 ^ n) ℚ

private lemma realCyclotomicInt_ext {n : ℕ} {x y : OReal n}
    (h : ((x : realCyclotomicFieldTwoPow n) : KTwoPow n) =
      ((y : realCyclotomicFieldTwoPow n) : KTwoPow n)) : x = y :=
  RingOfIntegers.ext (Subtype.ext h)

private lemma realCyclotomicInt_coe (n : ℕ) (x : OReal n) :
    ((x : realCyclotomicFieldTwoPow n) : KTwoPow n) =
      algebraMap (OReal n) (KTwoPow n) x := rfl

private lemma charTwo_two_eq_zero (n : ℕ) : (2 : twoPowModTwo n) = 0 :=
  CharP.ofNat_eq_zero (twoPowModTwo n) 2

private lemma charTwo_neg_eq_self (n : ℕ) (x : twoPowModTwo n) : -x = x := CharTwo.neg_eq x

private lemma two_pow_int_split {a b c : ℕ} (h : a = b + c) :
    (2 : ℤ) ^ a = 2 ^ b * (2 : ℤ) ^ c := by rw [h, pow_add]

/-! ### 1. Waring–Chebyshev and Binomial Power Expansions -/

section WaringChebyshev

/-- Recurrence relation for `twoPowS`: `s_{m + 2} = s_1 * s_{m + 1} - s_m`. -/
theorem twoPowS_add_two (n : ℕ) (m : ℤ) :
    twoPowS n (m + 2) = twoPowS n 1 * twoPowS n (m + 1) - twoPowS n m := by
  have h := twoPowS_mul_twoPowS n 1 (m + 1)
  rw [show (1 : ℤ) + (m + 1) = m + 2 by ring, show (m + 1) - 1 = m by ring] at h
  linear_combination -h

private def waringEven (j k : ℕ) : ℕ := (j + k).choose (j - k) + (j + k - 1).choose (j - k - 1)

private def waringOdd (j k : ℕ) : ℕ := (j + 1 + k).choose (j - k) + (j + k).choose (j - k - 1)

private lemma waringEven_step (j k : ℕ) (hk : 1 ≤ k) (hkj : k < j) :
    waringEven (j + 1) k = waringOdd j (k - 1) + waringEven j k := by
  dsimp only [waringEven, waringOdd]
  have ha := Nat.choose_succ_succ (j + k) (j - k)
  have hb := Nat.choose_succ_succ (j + k - 1) (j - k - 1)
  rw [show j + 1 + k - 1 = (j + k - 1).succ by omega,
    show j + 1 - k - 1 = (j - k - 1).succ by omega,
    show j + 1 + k = (j + k).succ by omega, show j + 1 - k = (j - k).succ by omega,
    show j + 1 + (k - 1) = j + k by omega, show j - (k - 1) = (j - k).succ by omega,
    show j + (k - 1) = j + k - 1 by omega, show (j - k).succ - 1 = (j - k - 1).succ by omega]
  omega

private lemma waringOdd_step (j k : ℕ) (hk : k < j) :
    waringOdd (j + 1) k = waringEven (j + 1) k + waringOdd j k := by
  dsimp only [waringEven, waringOdd]
  have ha := Nat.choose_succ_succ (j + 1 + k) (j - k)
  have hb := Nat.choose_succ_succ (j + k) (j - k - 1)
  rw [show j + 1 - k - 1 = (j - k - 1).succ by omega, show j + 1 + k - 1 = j + k by omega,
    show j + 1 + 1 + k = (j + 1 + k).succ by omega, show j + 1 - k = (j - k).succ by omega]
  rw [show j + 1 + k = (j + k).succ by omega] at ha ⊢; omega

private lemma sum_range_eq_zero_add_Ico {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ → M) : ∑ k ∈ Finset.range m, f k = f 0 + ∑ k ∈ Finset.Ico 1 m, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)]
  exact congrArg (f 0 + ·) (Finset.sum_congr (by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ ↦ rfl)

private lemma neg_one_pow_succ_sub {R : Type*} [Ring R] {j k : ℕ} (hk : k < j) :
    (-1 : R) ^ (j + 1 - k) = -(-1 : R) ^ (j - k) := by
  rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ, mul_neg_one]

private lemma twoPowS_waring_even_and_odd (n : ℕ) (j : ℕ) :
    (1 ≤ j → twoPowS n (2 * (j : ℤ)) = twoPowS n 1 ^ (2 * j) +
      ∑ k ∈ Finset.range j,
        (-1 : OReal n) ^ (j - k) * waringEven j k * twoPowS n 1 ^ (2 * k)) ∧
    (twoPowS n (2 * (j : ℤ) + 1) = twoPowS n 1 ^ (2 * j + 1) +
      ∑ k ∈ Finset.range j,
        (-1 : OReal n) ^ (j - k) * waringOdd j k * twoPowS n 1 ^ (2 * k + 1)) := by
  set x := twoPowS n 1
  induction j with
  | zero => exact ⟨fun h ↦ absurd h (by omega), by simp [x]⟩
  | succ j ih =>
    have he : twoPowS n (2 * ((j + 1 : ℕ) : ℤ)) = x ^ (2 * (j + 1)) +
        ∑ k ∈ Finset.range (j + 1),
          (-1 : OReal n) ^ (j + 1 - k) * waringEven (j + 1) k * x ^ (2 * k) := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [zero_add, Nat.cast_one, mul_one, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, pow_one, mul_zero, pow_zero, waringEven]
        have hsq : x ^ 2 = twoPowS n 2 + 2 := by simpa [x] using twoPowS_sq n 1
        norm_num [Nat.choose]; linear_combination -hsq
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        rw [show twoPowS n (2 * ((j + 1 : ℕ) : ℤ)) =
              x * twoPowS n (2 * (j : ℤ) + 1) - twoPowS n (2 * (j : ℤ)) by
            simpa [x, show 2 * (j : ℤ) + 2 = 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] using
              twoPowS_add_two n (2 * (j : ℤ)), ih.2, ih.1 hj1, mul_add]
        have hmul : x * ∑ k ∈ Finset.range j,
              (-1 : OReal n) ^ (j - k) * waringOdd j k * x ^ (2 * k + 1) =
            ∑ k ∈ Finset.Ico 1 (j + 1),
              (-1 : OReal n) ^ (j + 1 - k) * waringOdd j (k - 1) * x ^ (2 * k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ Finset.mem_Ico.mpr
              ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
              by have := Finset.mem_Ico.mp hk; omega⟩) fun k _ ↦ by
            rw [Nat.add_sub_cancel, show j + 1 - (k + 1) = j - k by omega,
              show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']; ring
        have hcomb : ∑ k ∈ Finset.Ico 1 j,
              (-1 : OReal n) ^ (j + 1 - k) * waringEven (j + 1) k * x ^ (2 * k) =
            (∑ k ∈ Finset.Ico 1 j,
                (-1 : OReal n) ^ (j + 1 - k) * waringOdd j (k - 1) * x ^ (2 * k)) -
            (∑ k ∈ Finset.Ico 1 j,
                (-1 : OReal n) ^ (j - k) * waringEven j k * x ^ (2 * k)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [show (waringEven (j + 1) k : OReal n) = waringOdd j (k - 1) + waringEven j k by
                exact_mod_cast waringEven_step j k (Finset.mem_Ico.mp hk).1
                  (Finset.mem_Ico.mp hk).2,
            neg_one_pow_succ_sub (Finset.mem_Ico.mp hk).2]; ring
        have htop : (waringEven (j + 1) j : OReal n) = waringOdd j (j - 1) + 1 := by
          dsimp only [waringEven, waringOdd]
          rw [show j + 1 - j = 1 by omega, show (1 : ℕ) - 1 = 0 by omega,
            show j - (j - 1) = 1 by omega, show j + 1 + (j - 1) = 2 * j by omega,
            show j + 1 + j = 2 * j + 1 by omega, Nat.choose_one_right, Nat.choose_one_right,
            Nat.choose_zero_right, Nat.choose_zero_right]; push_cast; ring
        rw [hmul, Finset.sum_range_succ, sum_range_eq_zero_add_Ico hj1,
          sum_range_eq_zero_add_Ico hj1, Finset.sum_Ico_succ_top hj1, hcomb, htop,
          show waringEven (j + 1) 0 = 2 by simp [waringEven, Nat.choose_self],
          show waringEven j 0 = 2 by simp [waringEven, Nat.choose_self],
          show x * x ^ (2 * j + 1) = x ^ (2 * (j + 1)) by
            rw [← pow_succ', show 2 * (j + 1) = (2 * j + 1) + 1 by omega],
          show j + 1 - j = 1 by omega, Nat.sub_zero, Nat.sub_zero, mul_zero, pow_zero,
          Nat.cast_ofNat, pow_succ (-1 : OReal n) j]; ring
    refine ⟨fun _ ↦ he, ?_⟩
    rw [show twoPowS n (2 * ((j + 1 : ℕ) : ℤ) + 1) =
          x * twoPowS n (2 * ((j + 1 : ℕ) : ℤ)) - twoPowS n (2 * (j : ℤ) + 1) by
        simpa [x, show 2 * (j : ℤ) + 1 + 2 = 2 * ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
          show 2 * (j : ℤ) + 1 + 1 = 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] using
          twoPowS_add_two n (2 * (j : ℤ) + 1), he, ih.2, mul_add]
    have hmul : x * ∑ k ∈ Finset.range (j + 1),
          (-1 : OReal n) ^ (j + 1 - k) * waringEven (j + 1) k * x ^ (2 * k) =
        ∑ k ∈ Finset.range (j + 1),
          (-1 : OReal n) ^ (j + 1 - k) * waringEven (j + 1) k * x ^ (2 * k + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    have hcomb : ∑ k ∈ Finset.range j,
          (-1 : OReal n) ^ (j + 1 - k) * waringOdd (j + 1) k * x ^ (2 * k + 1) =
        (∑ k ∈ Finset.range j,
            (-1 : OReal n) ^ (j + 1 - k) * waringEven (j + 1) k * x ^ (2 * k + 1)) -
        (∑ k ∈ Finset.range j, (-1 : OReal n) ^ (j - k) * waringOdd j k * x ^ (2 * k + 1)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show (waringOdd (j + 1) k : OReal n) = waringEven (j + 1) k + waringOdd j k by
            exact_mod_cast waringOdd_step j k (Finset.mem_range.mp hk),
        neg_one_pow_succ_sub (Finset.mem_range.mp hk)]; ring
    have htop : (waringOdd (j + 1) j : OReal n) = waringEven (j + 1) j + 1 := by
      dsimp only [waringOdd, waringEven]
      rw [show j + 1 - j = 1 by omega, show (1 : ℕ) - 1 = 0 by omega, Nat.choose_one_right,
        Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_zero_right]; push_cast; ring
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, hcomb, htop,
      show x * x ^ (2 * (j + 1)) = x ^ (2 * (j + 1) + 1) by rw [pow_succ'],
      show j + 1 - j = 1 by omega]; ring

/-- Even Waring–Chebyshev expansion (`1 ≤ j`): expresses `s_{2j}(n)` as a monic integer
polynomial in `s_1(n)` of degree `2 * j`. -/
theorem twoPowS_even_waring_expansion (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    twoPowS n (2 * (j : ℤ)) =
      twoPowS n 1 ^ (2 * j) +
        ∑ k ∈ Finset.range j,
          (-1 : 𝓞 (realCyclotomicFieldTwoPow n)) ^ (j - k) *
            (((j + k).choose (j - k) + (j + k - 1).choose (j - k - 1) : ℕ) :
              𝓞 (realCyclotomicFieldTwoPow n)) * twoPowS n 1 ^ (2 * k) :=
  (twoPowS_waring_even_and_odd n j).1 hj

/-- Odd Waring–Chebyshev expansion (`j : ℕ`): expresses `s_{2j+1}(n)` as a monic integer
polynomial in `s_1(n)` of degree `2 * j + 1`. -/
theorem twoPowS_odd_waring_expansion (n j : ℕ) :
    twoPowS n (2 * (j : ℤ) + 1) =
      twoPowS n 1 ^ (2 * j + 1) +
        ∑ k ∈ Finset.range j,
          (-1 : 𝓞 (realCyclotomicFieldTwoPow n)) ^ (j - k) *
            (((j + 1 + k).choose (j - k) + (j + k).choose (j - k - 1) : ℕ) :
              𝓞 (realCyclotomicFieldTwoPow n)) * twoPowS n 1 ^ (2 * k + 1) :=
  (twoPowS_waring_even_and_odd n j).2

private lemma twoPowZeta_add_inv_pow_eq (n m : ℕ) :
    (((twoPowS n 1 ^ m : OReal n) : realCyclotomicFieldTwoPow n) : KTwoPow n) =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : KTwoPow n) * twoPowZeta n ^ (2 * (k : ℤ) - (m : ℤ)) := by
  rw [realCyclotomicInt_coe, map_pow, ← realCyclotomicInt_coe, coe_twoPowS, zpow_one, add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← zpow_natCast (twoPowZeta n) k, ← zpow_natCast (twoPowZeta n ^ (-1 : ℤ)), ← zpow_mul,
    ← zpow_add₀ (twoPowZeta_ne_zero n), mul_comm]; congr 2; omega

private lemma sum_Ico_pair_twoPowS (n m a b : ℕ) (ha : 2 * a ≤ m + 1) (hb : b = m + 1 - a) :
    (∑ k ∈ Finset.Ico 1 a,
        (m.choose k : KTwoPow n) * twoPowZeta n ^ (2 * (k : ℤ) - (m : ℤ))) +
      (∑ k ∈ Finset.Ico b m,
        (m.choose k : KTwoPow n) * twoPowZeta n ^ (2 * (k : ℤ) - (m : ℤ))) =
    ∑ k ∈ Finset.Ico 1 a, algebraMap (OReal n) (KTwoPow n)
      ((m.choose k : OReal n) * twoPowS n ((m : ℤ) - 2 * k)) := by
  subst hb
  have hhigh : ∑ k ∈ Finset.Ico (m + 1 - a) m,
        (m.choose k : KTwoPow n) * twoPowZeta n ^ (2 * (k : ℤ) - (m : ℤ)) =
      ∑ k ∈ Finset.Ico 1 a,
        (m.choose k : KTwoPow n) * twoPowZeta n ^ ((m : ℤ) - 2 * (k : ℤ)) :=
    Finset.sum_bij (fun k _ ↦ m - k)
      (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun l hl ↦ ⟨m - l, by simp only [Finset.mem_Ico] at hl ⊢; omega,
        by simp only [Finset.mem_Ico] at hl; omega⟩)
      fun k hk ↦ by
        rw [Nat.choose_symm (le_of_lt (Finset.mem_Ico.mp hk).2)]; congr 2
        have := (Finset.mem_Ico.mp hk).2; omega
  rw [hhigh, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_natCast, ← realCyclotomicInt_coe, coe_twoPowS,
    show 2 * (k : ℤ) - (m : ℤ) = -((m : ℤ) - 2 * (k : ℤ)) by ring]; ring

/-- Even binomial power expansion (`1 ≤ j`): expresses `s_1(n)^{2j}` via `s_{2(j-k)}(n)`. -/
theorem twoPowS_one_pow_even (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    twoPowS n 1 ^ (2 * j) =
      (((2 * j).choose j : ℕ) : 𝓞 (realCyclotomicFieldTwoPow n)) +
        twoPowS n (2 * (j : ℤ)) +
        ∑ k ∈ Finset.Ico 1 j,
          (((2 * j).choose k : ℕ) : 𝓞 (realCyclotomicFieldTwoPow n)) *
            twoPowS n (2 * ((j : ℤ) - (k : ℤ))) := by
  apply realCyclotomicInt_ext
  rw [twoPowZeta_add_inv_pow_eq, realCyclotomicInt_coe, map_add, map_add, map_natCast, map_sum,
    ← realCyclotomicInt_coe, coe_twoPowS]
  have hsplit : Finset.range (2 * j + 1) =
      insert 0 (insert (2 * j) (insert j (Finset.Ico 1 j ∪ Finset.Ico (j + 1) (2 * j)))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega),
    sum_Ico_pair_twoPowS n (2 * j) j (j + 1) (by omega) (by omega),
    Nat.choose_zero_right, Nat.choose_self]
  rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [show ((2 * j : ℕ) : ℤ) - 2 * (k : ℤ) = 2 * ((j : ℤ) - k) by push_cast; ring]]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, zero_sub,
    show 2 * (j : ℤ) - ((2 * j : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, mul_one,
    show -((2 * j : ℕ) : ℤ) = -(2 * (j : ℤ)) by push_cast; ring,
    show 2 * ((2 * j : ℕ) : ℤ) - ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) by push_cast; ring]; ring

/-- Odd binomial power expansion (`j : ℕ`): expresses `s_1(n)^{2j+1}` via `s_{2(j-k)+1}(n)`. -/
theorem twoPowS_one_pow_odd (n j : ℕ) :
    twoPowS n 1 ^ (2 * j + 1) =
      twoPowS n (2 * (j : ℤ) + 1) +
        ∑ k ∈ Finset.Icc 1 j,
          (((2 * j + 1).choose k : ℕ) : 𝓞 (realCyclotomicFieldTwoPow n)) *
            twoPowS n (2 * ((j : ℤ) - (k : ℤ)) + 1) := by
  apply realCyclotomicInt_ext
  rw [twoPowZeta_add_inv_pow_eq, realCyclotomicInt_coe, map_add, map_sum,
    ← realCyclotomicInt_coe, coe_twoPowS]
  have hsplit : Finset.range (2 * j + 1 + 1) =
      insert 0 (insert (2 * j + 1) (Finset.Ico 1 (j + 1) ∪ Finset.Ico (j + 1) (2 * j + 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega),
    sum_Ico_pair_twoPowS n (2 * j + 1) (j + 1) (j + 1) (by omega) (by omega),
    Nat.choose_zero_right, Nat.choose_self,
    show Finset.Ico 1 (j + 1) = Finset.Icc 1 j by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show ((2 * j + 1 : ℕ) : ℤ) - 2 * (k : ℤ) = 2 * ((j : ℤ) - k) + 1 by
        push_cast; ring]]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, zero_sub,
    show -((2 * j + 1 : ℕ) : ℤ) = -(2 * (j : ℤ) + 1) by push_cast; ring,
    show 2 * ((2 * j + 1 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 by
      push_cast; ring]; ring

end WaringChebyshev

/-! ### 2. Chebyshev Integral Basis and Power Basis of `𝓞 (realCyclotomicFieldTwoPow n)` -/

section ChebyshevAndPowerBasis

/-- The `i`-th element of the Chebyshev integral basis `(1, s_1, ..., s_{2^{n-2}-1})` of
`𝓞 (realCyclotomicFieldTwoPow n)`. -/
@[expose] noncomputable def twoPowChebyshevBasisFun (n : ℕ) (i : Fin (2 ^ (n - 2))) :
    𝓞 (realCyclotomicFieldTwoPow n) :=
  if i.val = 0 then 1 else twoPowS n (i.val : ℤ)

lemma twoPowChebyshevBasisFun_def (n : ℕ) (i : Fin (2 ^ (n - 2))) :
    twoPowChebyshevBasisFun n i = if i.val = 0 then 1 else twoPowS n (i.val : ℤ) := rfl

theorem twoPowChebyshevBasisFun_zero (n : ℕ) (h0 : 0 < 2 ^ (n - 2)) :
    twoPowChebyshevBasisFun n ⟨0, h0⟩ = 1 := by simp [twoPowChebyshevBasisFun]

@[simp] theorem twoPowChebyshevBasisFun_of_ne_zero (n : ℕ) {i : Fin (2 ^ (n - 2))}
    (hi : i.val ≠ 0) : twoPowChebyshevBasisFun n i = twoPowS n (i.val : ℤ) := by
  simp [twoPowChebyshevBasisFun, hi]

private lemma realRingOfIntegersMapTwoPow_twoPowS_nat {n : ℕ} (hn : 2 ≤ n) {j : ℕ}
    (hjlt : j < 2 ^ (n - 2)) :
    realRingOfIntegersMapTwoPow n (twoPowS n (j : ℤ)) =
      twoPowZetaInt n ^ j - twoPowZetaInt n ^ (2 ^ (n - 1) - j) := by
  apply RingOfIntegers.coe_injective
  have hle : j ≤ 2 ^ (n - 1) :=
    le_trans (le_of_lt hjlt) (Nat.pow_le_pow_right (by decide) (by omega))
  have hinv : twoPowZeta n ^ (-(j : ℤ)) = -(twoPowZeta n ^ (2 ^ (n - 1) - j)) := by
    refine mul_right_cancel₀ (pow_ne_zero j (twoPowZeta_ne_zero n)) ?_
    rw [← zpow_natCast, ← zpow_add₀ (twoPowZeta_ne_zero n), neg_add_cancel, zpow_zero,
      zpow_natCast, neg_mul, ← pow_add, Nat.sub_add_cancel hle,
      twoPowZeta_pow_half n (by omega), neg_neg]
  rw [map_sub, map_pow, map_pow, show algebraMap (𝓞 (KTwoPow n)) (KTwoPow n) (twoPowZetaInt n) =
      twoPowZeta n from coe_twoPowZetaInt n]
  change ((realRingOfIntegersMapTwoPow n (twoPowS n (j : ℤ)) : 𝓞 (KTwoPow n)) : KTwoPow n) = _
  rw [coe_realRingOfIntegersMapTwoPow, coe_twoPowS, zpow_natCast, hinv, sub_eq_add_neg]

private lemma trace_twoPowComplexConj (n : ℕ) (y : KTwoPow n) :
    Algebra.trace ℚ (KTwoPow n) (twoPowComplexConj n y) = Algebra.trace ℚ (KTwoPow n) y := by
  have : IsGalois ℚ (KTwoPow n) := IsCyclotomicExtension.isGalois {2 ^ n} ℚ (KTwoPow n)
  apply (algebraMap ℚ (KTwoPow n)).injective
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
  exact Fintype.sum_equiv
    (Equiv.mulRight ((IsCyclotomicExtension.Rat.galEquivZMod (2 ^ n) (KTwoPow n)).symm (-1)))
    _ _ fun _ ↦ rfl

private lemma finrank_int_ringOfIntegers_realCyclotomic {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℤ (OReal n) = 2 ^ (n - 2) := by
  rw [NumberField.RingOfIntegers.rank, finrank_realCyclotomicFieldTwoPow n hn]

private lemma repr_realRingOfIntegersMap_conj {n : ℕ} (hn : 2 ≤ n) (x : OReal n)
    (k : Fin (twoPowIntegralPowerBasis n).dim) (hk0 : k.val ≠ 0) :
    (twoPowIntegralPowerBasis n).basis.repr (realRingOfIntegersMapTwoPow n x) k =
      -(twoPowIntegralPowerBasis n).basis.repr (realRingOfIntegersMapTwoPow n x)
        ⟨2 ^ (n - 1) - k.val, lt_of_lt_of_eq (Nat.sub_lt (Nat.two_pow_pos (n - 1))
          (Nat.pos_of_ne_zero hk0)) (twoPowIntegralPowerBasis_dim n (by omega)).symm⟩ := by
  have hdim := twoPowIntegralPowerBasis_dim n (by omega)
  let k' : Fin (twoPowIntegralPowerBasis n).dim := ⟨2 ^ (n - 1) - k.val,
    lt_of_lt_of_eq (Nat.sub_lt (Nat.two_pow_pos (n - 1)) (Nat.pos_of_ne_zero hk0)) hdim.symm⟩
  have htr1 := trace_mul_twoPowZeta_inv_pow (n := n) (by omega) (realRingOfIntegersMapTwoPow n x) k
  have htr2 := trace_mul_twoPowZeta_inv_pow (n := n) (by omega) (realRingOfIntegersMapTwoPow n x) k'
  have hinv := trace_twoPowComplexConj n
    (((x : realCyclotomicFieldTwoPow n) : KTwoPow n) * twoPowZeta n ^ (-(k.val : ℤ)))
  have hconj_x : twoPowComplexConj n ((x : realCyclotomicFieldTwoPow n) : KTwoPow n) =
      ((x : realCyclotomicFieldTwoPow n) : KTwoPow n) :=
    (mem_realCyclotomicFieldTwoPow_iff n _).mp x.val.property
  rw [map_mul, hconj_x, map_zpow₀, twoPowComplexConj_zeta, inv_zpow, zpow_neg, inv_inv] at hinv
  have hpow_neg : twoPowZeta n ^ (k.val : ℤ) = -twoPowZeta n ^ (-(k'.val : ℤ)) := by
    have hsum_k : (k.val : ℤ) + (k'.val : ℤ) = ((2 ^ (n - 1) : ℕ) : ℤ) := by
      dsimp [k']; exact_mod_cast Nat.add_sub_of_le (le_of_lt (lt_of_lt_of_eq k.isLt hdim))
    refine mul_right_cancel₀ (zpow_ne_zero (k'.val : ℤ) (twoPowZeta_ne_zero n)) ?_
    rw [← zpow_add₀ (twoPowZeta_ne_zero n), hsum_k, zpow_natCast,
      twoPowZeta_pow_half n (by omega), neg_mul, ← zpow_add₀ (twoPowZeta_ne_zero n),
      neg_add_cancel, zpow_zero]
  rw [coe_realRingOfIntegersMapTwoPow] at htr1 htr2
  let r := (twoPowIntegralPowerBasis n).basis.repr (realRingOfIntegersMapTwoPow n x)
  have htrace_eq : (2 : ℚ) ^ (n - 1) * (r k : ℚ) = -((2 : ℚ) ^ (n - 1) * (r k' : ℚ)) := by
    rw [← htr1, ← htr2, zpow_neg, ← hinv, hpow_neg, mul_neg, map_neg]
  exact Int.cast_injective (by
    push_cast; exact mul_left_cancel₀ (by positivity : (2 : ℚ) ^ (n - 1) ≠ 0) (by linarith))

private lemma single_fin_val_eq {m : ℕ} (a b : Fin m) (c : ℤ) :
    c * (Finsupp.single a (1 : ℤ) : Fin m → ℤ) b = if b.val = a.val then c else 0 := by
  rw [Finsupp.single_apply]; by_cases h : b.val = a.val
  · rw [ite_eq_left (Fin.ext h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (fun e ↦ h (congrArg Fin.val e)), ite_eq_right h, mul_zero]

private lemma span_twoPowChebyshevBasisFun_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Submodule.span ℤ (Set.range (twoPowChebyshevBasisFun n)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  let pb := twoPowIntegralPowerBasis n
  have hdim : pb.dim = 2 ^ (n - 1) := twoPowIntegralPowerBasis_dim n (by omega)
  have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [mul_comm, ← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hq : 2 ^ (n - 2) < 2 ^ (n - 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  let c : Fin (2 ^ (n - 2)) → ℤ := fun j ↦
    pb.basis.repr (realRingOfIntegersMapTwoPow n x) ⟨j.val, hdim ▸ lt_trans j.isLt hq⟩
  have hmid :
      pb.basis.repr (realRingOfIntegersMapTwoPow n x) ⟨2 ^ (n - 2), hdim ▸ hq⟩ = 0 := by
    let km : Fin pb.dim := ⟨2 ^ (n - 2), hdim ▸ hq⟩
    have h := repr_realRingOfIntegersMap_conj hn x km (Nat.two_pow_pos (n - 2)).ne'
    change pb.basis.repr (realRingOfIntegersMapTwoPow n x) km = _ at h
    rw [show (⟨2 ^ (n - 1) - km.val, _⟩ : Fin pb.dim) = km from
      Fin.ext (by dsimp [km]; omega)] at h; linarith
  have hx_eq : x = ∑ j : Fin (2 ^ (n - 2)), c j • twoPowChebyshevBasisFun n j := by
    apply realRingOfIntegersMapTwoPow_injective n; apply pb.basis.repr.injective; ext k
    rw [map_sum, map_sum, sum_apply]
    have hterm (j : Fin (2 ^ (n - 2))) :
        pb.basis.repr (realRingOfIntegersMapTwoPow n (c j • twoPowChebyshevBasisFun n j)) k =
          if j.val = 0 then (if k.val = 0 then c j else 0)
          else (if k.val = j.val then c j else 0) -
            (if k.val = 2 ^ (n - 1) - j.val then c j else 0) := by
      rw [zsmul_eq_mul, map_mul, map_intCast, ← zsmul_eq_mul, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, twoPowChebyshevBasisFun_def, ite_eq_left hj0, map_one,
          show (1 : 𝓞 (KTwoPow n)) = pb.basis ⟨0, hdim ▸ Nat.two_pow_pos (n - 1)⟩ by
            rw [PowerBasis.basis_eq_pow, pow_zero], Module.Basis.repr_self]
        exact single_fin_val_eq ⟨0, hdim ▸ Nat.two_pow_pos (n - 1)⟩ k (c j)
      · rw [ite_eq_right hj0, twoPowChebyshevBasisFun_of_ne_zero n hj0,
          realRingOfIntegersMapTwoPow_twoPowS_nat hn j.isLt,
          show twoPowZetaInt n ^ j.val = pb.basis ⟨j.val, hdim ▸ lt_trans j.isLt hq⟩ by
            rw [PowerBasis.basis_eq_pow, twoPowIntegralPowerBasis_gen],
          show twoPowZetaInt n ^ (2 ^ (n - 1) - j.val) =
            pb.basis ⟨2 ^ (n - 1) - j.val, hdim ▸ by omega⟩ by
            rw [PowerBasis.basis_eq_pow, twoPowIntegralPowerBasis_gen],
          map_sub, sub_apply, Module.Basis.repr_self, Module.Basis.repr_self, mul_sub,
          single_fin_val_eq, single_fin_val_eq]
    simp_rw [hterm]
    rcases lt_trichotomy k.val (2 ^ (n - 2)) with hlt | heq | hgt
    · let j0 : Fin (2 ^ (n - 2)) := ⟨k.val, hlt⟩
      rw [Finset.sum_eq_single j0 _ (fun h ↦ (h (Finset.mem_univ j0)).elim)]
      · by_cases hk0 : k.val = 0
        · simp only [j0, hk0, ↓reduceIte, c]; congr 1; exact Fin.ext hk0
        · simp [j0, hk0, show k.val ≠ 2 ^ (n - 1) - k.val by omega, c]
      · intro j _ hjne; have hv : j.val ≠ k.val := fun h ↦ hjne (Fin.ext h)
        by_cases hj0 : j.val = 0
        · simp [hj0, show k.val ≠ 0 from fun h ↦ hv (hj0.trans h.symm)]
        · simp [hj0, Ne.symm hv, show k.val ≠ 2 ^ (n - 1) - j.val by have := j.isLt; omega]
    · rw [Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj0 : j.val = 0
        · simp [hj0, show k.val ≠ 0 by have := Nat.two_pow_pos (n - 2); omega]
        · simp [hj0, show k.val ≠ j.val by have := j.isLt; omega,
            show k.val ≠ 2 ^ (n - 1) - j.val by have := j.isLt; omega],
        show k = ⟨2 ^ (n - 2), hdim ▸ hq⟩ from Fin.ext heq, hmid]
    · have hk_lt : k.val < 2 ^ (n - 1) := lt_of_lt_of_eq k.isLt hdim
      let j0 : Fin (2 ^ (n - 2)) := ⟨2 ^ (n - 1) - k.val, by omega⟩
      rw [Finset.sum_eq_single j0 _ (fun h ↦ (h (Finset.mem_univ j0)).elim)]
      · simp only [ite_eq_right (show j0.val ≠ 0 by dsimp [j0]; omega),
          ite_eq_right (show k.val ≠ j0.val by dsimp [j0]; omega),
          ite_eq_left (show k.val = 2 ^ (n - 1) - j0.val by dsimp [j0]; omega), zero_sub]
        exact repr_realRingOfIntegersMap_conj hn x k (by omega)
      · intro j _ hjne
        by_cases hj0 : j.val = 0
        · simp [hj0, show k.val ≠ 0 by omega]
        · simp [hj0, show k.val ≠ j.val by have := j.isLt; omega,
            show k.val ≠ 2 ^ (n - 1) - j.val from fun h ↦ hjne (Fin.ext (by dsimp [j0]; omega))]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- For `2 ≤ n`, the Chebyshev integral basis `(1, s_1, ..., s_{2^{n-2}-1})` of
`𝓞 (realCyclotomicFieldTwoPow n)` over `ℤ`. -/
noncomputable def twoPowChebyshevBasis (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis (Fin (2 ^ (n - 2))) ℤ (𝓞 (realCyclotomicFieldTwoPow n)) :=
  basisOfTopLeSpanOfCardEqFinrank (twoPowChebyshevBasisFun n)
    (span_twoPowChebyshevBasisFun_eq_top hn).ge
    (by rw [Fintype.card_fin, finrank_int_ringOfIntegers_realCyclotomic hn])

@[simp] theorem twoPowChebyshevBasis_apply (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 ^ (n - 2))) :
    twoPowChebyshevBasis n hn i = twoPowChebyshevBasisFun n i :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) i

private lemma twoPowS_nat_mem_span_pows (n k : ℕ) :
    twoPowS n (k : ℤ) ∈
      Submodule.span ℤ (Set.range (fun i : Fin (k + 1) ↦ twoPowS n 1 ^ i.val)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [Nat.cast_zero, twoPowS_zero, show (2 : OReal n) = (2 : ℤ) • (1 : OReal n) by simp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by decide⟩, by simp⟩)
    | 1 => rw [Nat.cast_one]; exact Submodule.subset_span ⟨⟨1, by decide⟩, by simp⟩
    | m + 2 =>
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, twoPowS_add_two,
        show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      refine Submodule.sub_mem _ ?_ (Submodule.span_mono
        (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩) (ih m (by omega)))
      refine Submodule.span_induction (p := fun y _ ↦ twoPowS n 1 * y ∈
        Submodule.span ℤ (Set.range (fun i : Fin (m + 3) ↦ twoPowS n 1 ^ i.val)))
        (by rintro _ ⟨i, rfl⟩; rw [← pow_succ']
            exact Submodule.subset_span ⟨⟨i.val + 1, by omega⟩, rfl⟩)
        (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
        (fun r _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha)
        (ih (m + 1) (by omega))

private lemma span_twoPowS_one_pow_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Submodule.span ℤ (Set.range (fun i : Fin (2 ^ (n - 2)) ↦ twoPowS n 1 ^ i.val)) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← span_twoPowChebyshevBasisFun_eq_top hn, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  by_cases hi0 : i.val = 0
  · rw [twoPowChebyshevBasisFun_def, ite_eq_left hi0]
    exact Submodule.subset_span ⟨⟨0, Nat.two_pow_pos (n - 2)⟩, by simp⟩
  · rw [twoPowChebyshevBasisFun_of_ne_zero n hi0]
    refine Submodule.span_mono ?_ (twoPowS_nat_mem_span_pows n i.val)
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) i.isLt⟩, rfl⟩

/-- For `2 ≤ n`, the integral power basis of `𝓞 (realCyclotomicFieldTwoPow n)` over `ℤ`
generated by `twoPowS n 1 = α_n + α_n⁻¹` of dimension `2 ^ (n - 2)`. -/
noncomputable def twoPowRealPowerBasis (n : ℕ) (hn : 2 ≤ n) :
    PowerBasis ℤ (𝓞 (realCyclotomicFieldTwoPow n)) where
  gen := twoPowS n 1
  dim := 2 ^ (n - 2)
  basis := basisOfTopLeSpanOfCardEqFinrank (fun i : Fin (2 ^ (n - 2)) ↦ twoPowS n 1 ^ i.val)
    (span_twoPowS_one_pow_eq_top hn).ge
    (by rw [Fintype.card_fin, finrank_int_ringOfIntegers_realCyclotomic hn])
  basis_eq_pow i := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) i

@[simp] theorem twoPowRealPowerBasis_gen (n : ℕ) (hn : 2 ≤ n) :
    (twoPowRealPowerBasis n hn).gen = twoPowS n 1 := by rfl

@[simp] theorem twoPowRealPowerBasis_dim (n : ℕ) (hn : 2 ≤ n) :
    (twoPowRealPowerBasis n hn).dim = 2 ^ (n - 2) := by rfl

private lemma twoPowModTwoMk_basis_sum_eq_zero_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (OReal n)) (c : ι → ℤ) :
    twoPowModTwoMk n (∑ i : ι, (c i : OReal n) * b i) = 0 ↔ ∀ i : ι, Even (c i) := by
  classical
  rw [twoPowModTwoMk_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Finset.sum_congr rfl fun _ _ ↦ (zsmul_eq_mul _ _).symm]
  refine ⟨fun ⟨q, hq⟩ i ↦ ?_, fun hev ↦ ⟨∑ i : ι, (c i / 2) • b i, ?_⟩⟩
  · have hcoord := congrArg (fun z ↦ b.repr z i) hq
    rw [map_sum, sum_apply,
      show (2 : OReal n) * q = (2 : ℤ) • q by simp [zsmul_eq_mul],
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    have hrepr : ∑ j : ι, b.repr (c j • b j) i = c i := by
      simp_rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero]; simp
    exact even_iff_two_dvd.mpr ⟨b.repr q i, hrepr ▸ hcoord⟩
  · rw [show (2 : OReal n) * ∑ i : ι, (c i / 2) • b i =
        (2 : ℤ) • ∑ i : ι, (c i / 2) • b i by simp [zsmul_eq_mul], Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (hev i)
    rw [smul_smul, hm, Int.mul_ediv_cancel_left m (by decide)]

private lemma twoPowModTwoMk_basis_sum_eq_one_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (OReal n)) (i0 : ι) (hi0 : b i0 = 1) (c : ι → ℤ) :
    twoPowModTwoMk n (∑ i : ι, (c i : OReal n) * b i) = 1 ↔
      Odd (c i0) ∧ ∀ i : ι, i ≠ i0 → Even (c i) := by
  classical
  let c' : ι → ℤ := fun i ↦ if i = i0 then c i - 1 else c i
  have hsub : (∑ i : ι, (c i : OReal n) * b i) - 1 = ∑ i : ι, (c' i : OReal n) * b i := by
    have h1 : (1 : OReal n) = ∑ i : ι, ((if i = i0 then (1 : ℤ) else 0 : ℤ) : _) * b i := by
      rw [Finset.sum_eq_single i0 (fun _ _ hi ↦ by simp [hi])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hi0]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = i0 <;> simp [c', hi, sub_mul]
  rw [show (twoPowModTwoMk n _ = 1) ↔
        (twoPowModTwoMk n ((∑ i : ι, (c i : OReal n) * b i) - 1) = 0) by
      rw [map_sub, map_one, sub_eq_zero], hsub, twoPowModTwoMk_basis_sum_eq_zero_iff b c']
  refine ⟨fun h ↦ ⟨by simpa [c', Int.even_sub_one, Int.not_even_iff_odd] using h i0,
      fun i hi ↦ by simpa [c', hi] using h i⟩, fun ⟨hodd, hev⟩ i ↦ ?_⟩
  by_cases hi : i = i0
  · subst hi; simpa [c', Int.even_sub_one, Int.not_even_iff_odd] using hodd
  · simpa [c', hi] using hev i hi

/-- Parity criterion in the Chebyshev basis (`2 ≤ n`): a `ℤ`-combination vanishes mod `2` iff all
coefficients are even. -/
theorem twoPowModTwoMk_chebyshev_sum_eq_zero_iff {n : ℕ} (hn : 2 ≤ n)
    (c : Fin (2 ^ (n - 2)) → ℤ) :
    twoPowModTwoMk n (∑ i : Fin (2 ^ (n - 2)),
        (c i : 𝓞 (realCyclotomicFieldTwoPow n)) * twoPowChebyshevBasisFun n i) = 0 ↔
      ∀ i : Fin (2 ^ (n - 2)), Even (c i) := by
  simpa using twoPowModTwoMk_basis_sum_eq_zero_iff (twoPowChebyshevBasis n hn) c

/-- Parity criterion in the Chebyshev basis (`2 ≤ n`): a `ℤ`-combination equals `1` mod `2` iff
the constant coefficient is odd and all higher coefficients are even. -/
theorem twoPowModTwoMk_chebyshev_sum_eq_one_iff {n : ℕ} (hn : 2 ≤ n)
    (c : Fin (2 ^ (n - 2)) → ℤ) :
    twoPowModTwoMk n (∑ i : Fin (2 ^ (n - 2)),
        (c i : 𝓞 (realCyclotomicFieldTwoPow n)) * twoPowChebyshevBasisFun n i) = 1 ↔
      Odd (c ⟨0, Nat.two_pow_pos (n - 2)⟩) ∧
      ∀ i : Fin (2 ^ (n - 2)), i.val ≠ 0 → Even (c i) := by
  have h := twoPowModTwoMk_basis_sum_eq_one_iff (twoPowChebyshevBasis n hn)
    ⟨0, Nat.two_pow_pos (n - 2)⟩
    (by rw [twoPowChebyshevBasis_apply, twoPowChebyshevBasisFun_zero]) c
  simp only [twoPowChebyshevBasis_apply] at h
  rw [h]; exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by simp only [ne_eq, Fin.ext_iff]

end ChebyshevAndPowerBasis

/-! ### 3. Special Integral Basis `B` and Mod-2 Multiplication Rules -/

section SpecialBasis

/-- The `i`-th element of the special basis
`B = (1, s_1, ..., s_{2^{n-3}}, r_1, ..., r_{2^{n-3}-1})` of `𝓞 K⁺`. -/
@[expose] noncomputable def twoPowSpecialBasisFun (n : ℕ) (i : Fin (2 ^ (n - 2))) :
    𝓞 (realCyclotomicFieldTwoPow n) :=
  if i.val = 0 then 1 else if i.val ≤ 2 ^ (n - 3) then twoPowS n (i.val : ℤ)
  else twoPowR n ((i.val - 2 ^ (n - 3) : ℕ) : ℤ)

lemma twoPowSpecialBasisFun_def (n : ℕ) (i : Fin (2 ^ (n - 2))) :
    twoPowSpecialBasisFun n i = if i.val = 0 then 1
      else if i.val ≤ 2 ^ (n - 3) then twoPowS n (i.val : ℤ)
      else twoPowR n ((i.val - 2 ^ (n - 3) : ℕ) : ℤ) := rfl

theorem twoPowSpecialBasisFun_zero (n : ℕ) (h0 : 0 < 2 ^ (n - 2)) :
    twoPowSpecialBasisFun n ⟨0, h0⟩ = 1 := by simp [twoPowSpecialBasisFun]

theorem twoPowSpecialBasisFun_of_pos_le {n : ℕ} {i : Fin (2 ^ (n - 2))}
    (h1 : 1 ≤ i.val) (h2 : i.val ≤ 2 ^ (n - 3)) :
    twoPowSpecialBasisFun n i = twoPowS n (i.val : ℤ) := by
  rw [twoPowSpecialBasisFun_def, ite_eq_right (by omega), ite_eq_left h2]

theorem twoPowSpecialBasisFun_of_gt {n : ℕ} {i : Fin (2 ^ (n - 2))} (h : 2 ^ (n - 3) < i.val) :
    twoPowSpecialBasisFun n i = twoPowR n ((i.val - 2 ^ (n - 3) : ℕ) : ℤ) := by
  have hpos := Nat.two_pow_pos (n - 3)
  rw [twoPowSpecialBasisFun_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Conversion from upper `s`-indices to `B`: for `3 ≤ n`, `s_{2^{n-3} + j} = r_{2^{n-3} - j} -
s_{2^{n-3} - j}`. -/
theorem twoPowS_eighth_add_eq_twoPowR_sub_twoPowS {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    twoPowS n ((2 : ℤ) ^ (n - 3) + j) =
      twoPowR n ((2 : ℤ) ^ (n - 3) - j) - twoPowS n ((2 : ℤ) ^ (n - 3) - j) := by
  rw [twoPowR_def, show (2 : ℤ) ^ (n - 2) - ((2 : ℤ) ^ (n - 3) - j) = (2 : ℤ) ^ (n - 3) + j by
    rw [two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)]; ring]; ring

private lemma span_twoPowSpecialBasisFun_eq_top {n : ℕ} (hn : 3 ≤ n) :
    Submodule.span ℤ (Set.range (twoPowSpecialBasisFun n)) = ⊤ := by
  have h2 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [mul_comm, ← pow_succ, show n - 3 + 1 = n - 2 by omega]
  have hpos8 : 0 < 2 ^ (n - 3) := Nat.two_pow_pos (n - 3)
  refine le_antisymm le_top ?_
  rw [← span_twoPowChebyshevBasisFun_eq_top (n := n) (by omega), Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  by_cases hi0 : i.val = 0
  · rw [twoPowChebyshevBasisFun_def, ite_eq_left hi0]
    exact Submodule.subset_span ⟨⟨0, Nat.two_pow_pos (n - 2)⟩, twoPowSpecialBasisFun_zero n _⟩
  · rw [twoPowChebyshevBasisFun_of_ne_zero n hi0]
    by_cases hle : i.val ≤ 2 ^ (n - 3)
    · exact Submodule.subset_span ⟨i, twoPowSpecialBasisFun_of_pos_le (by omega) hle⟩
    · set d := i.val - 2 ^ (n - 3)
      have hconv := twoPowS_eighth_add_eq_twoPowR_sub_twoPowS hn (d : ℤ)
      rw [show (2 : ℤ) ^ (n - 3) = ((2 ^ (n - 3) : ℕ) : ℤ) by norm_cast,
        show ((2 ^ (n - 3) : ℕ) : ℤ) + (d : ℤ) = (i.val : ℤ) by omega,
        show ((2 ^ (n - 3) : ℕ) : ℤ) - (d : ℤ) = ((2 ^ (n - 3) - d : ℕ) : ℤ) by
          have := i.isLt; omega] at hconv
      let ir : Fin (2 ^ (n - 2)) := ⟨2 ^ (n - 3) + (2 ^ (n - 3) - d), by have := i.isLt; omega⟩
      let is : Fin (2 ^ (n - 2)) := ⟨2 ^ (n - 3) - d, by have := i.isLt; omega⟩
      rw [hconv, ← show twoPowSpecialBasisFun n ir = twoPowR n ((2 ^ (n - 3) - d : ℕ) : ℤ) by
          rw [twoPowSpecialBasisFun_of_gt (by dsimp [ir]; have := i.isLt; omega)]
          congr 2; dsimp [ir]; omega,
        ← twoPowSpecialBasisFun_of_pos_le (i := is)
          (by dsimp [is]; have := i.isLt; omega) (by dsimp [is]; omega)]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨ir, rfl⟩) (Submodule.subset_span ⟨is, rfl⟩)

/-- For `3 ≤ n`, the special integral basis
`B = (1, s_1, ..., s_{2^{n-3}}, r_1, ..., r_{2^{n-3}-1})` of `𝓞 K⁺` over `ℤ`. -/
noncomputable def twoPowSpecialBasis (n : ℕ) (hn : 3 ≤ n) :
    Module.Basis (Fin (2 ^ (n - 2))) ℤ (𝓞 (realCyclotomicFieldTwoPow n)) :=
  basisOfTopLeSpanOfCardEqFinrank (twoPowSpecialBasisFun n)
    (span_twoPowSpecialBasisFun_eq_top hn).ge
    (by rw [Fintype.card_fin, finrank_int_ringOfIntegers_realCyclotomic (by omega)])

@[simp] theorem twoPowSpecialBasis_apply (n : ℕ) (hn : 3 ≤ n) (i : Fin (2 ^ (n - 2))) :
    twoPowSpecialBasis n hn i = twoPowSpecialBasisFun n i :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) i

/-- Parity criterion in `B` (`3 ≤ n`): a `ℤ`-combination vanishes mod `2` iff all coefficients
are even. -/
theorem twoPowModTwoMk_specialBasis_sum_eq_zero_iff {n : ℕ} (hn : 3 ≤ n)
    (c : Fin (2 ^ (n - 2)) → ℤ) :
    twoPowModTwoMk n (∑ i : Fin (2 ^ (n - 2)),
        (c i : 𝓞 (realCyclotomicFieldTwoPow n)) * twoPowSpecialBasisFun n i) = 0 ↔
      ∀ i : Fin (2 ^ (n - 2)), Even (c i) := by
  simpa using twoPowModTwoMk_basis_sum_eq_zero_iff (twoPowSpecialBasis n hn) c

/-- Parity criterion in `B` (`3 ≤ n`): a `ℤ`-combination equals `1` mod `2` iff `c 0` is odd and
all other coefficients are even. -/
theorem twoPowModTwoMk_specialBasis_sum_eq_one_iff {n : ℕ} (hn : 3 ≤ n)
    (c : Fin (2 ^ (n - 2)) → ℤ) :
    twoPowModTwoMk n (∑ i : Fin (2 ^ (n - 2)),
        (c i : 𝓞 (realCyclotomicFieldTwoPow n)) * twoPowSpecialBasisFun n i) = 1 ↔
      Odd (c ⟨0, Nat.two_pow_pos (n - 2)⟩) ∧
      ∀ i : Fin (2 ^ (n - 2)), i.val ≠ 0 → Even (c i) := by
  have h := twoPowModTwoMk_basis_sum_eq_one_iff (twoPowSpecialBasis n hn)
    ⟨0, Nat.two_pow_pos (n - 2)⟩
    (by rw [twoPowSpecialBasis_apply, twoPowSpecialBasisFun_zero]) c
  simp only [twoPowSpecialBasis_apply] at h
  rw [h]; exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by simp only [ne_eq, Fin.ext_iff]

/-- Parity criterion for the `(s_{2^{n-3}}, r_1, ..., r_{2^{n-3}-1})` block of `B` (`3 ≤ n`):
`c₀ * s_{2^{n-3}} + ∑ c_j * r_j ≡ 0 (mod 2)` iff `c₀` and every `c_j` are even. -/
theorem twoPowModTwoMk_eighth_and_twoPowR_sum_eq_zero_iff {n : ℕ} (hn : 3 ≤ n)
    (c0 : ℤ) (c : Fin (2 ^ (n - 3) - 1) → ℤ) :
    twoPowModTwoMk n
        ((c0 : 𝓞 (realCyclotomicFieldTwoPow n)) * twoPowS n ((2 : ℤ) ^ (n - 3)) +
          ∑ j : Fin (2 ^ (n - 3) - 1),
            (c j : 𝓞 (realCyclotomicFieldTwoPow n)) * twoPowR n ((j.val + 1 : ℕ) : ℤ)) = 0 ↔
      Even c0 ∧ ∀ j : Fin (2 ^ (n - 3) - 1), Even (c j) := by
  have h2 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [mul_comm, ← pow_succ, show n - 3 + 1 = n - 2 by omega]
  have hpos8 : 0 < 2 ^ (n - 3) := Nat.two_pow_pos (n - 3)
  let fullC : Fin (2 ^ (n - 2)) → ℤ := fun i ↦
    if i.val = 2 ^ (n - 3) then c0
    else if h : 2 ^ (n - 3) < i.val then c ⟨i.val - 2 ^ (n - 3) - 1, by have := i.isLt; omega⟩
    else 0
  have hsum : ∑ i : Fin (2 ^ (n - 2)), (fullC i : OReal n) * twoPowSpecialBasisFun n i =
      (c0 : OReal n) * twoPowS n ((2 : ℤ) ^ (n - 3)) +
        ∑ j : Fin (2 ^ (n - 3) - 1), (c j : OReal n) * twoPowR n ((j.val + 1 : ℕ) : ℤ) := by
    let k0 : Fin (2 ^ (n - 2)) := ⟨2 ^ (n - 3), by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
      show (fullC k0 : _) * twoPowSpecialBasisFun n k0 =
          (c0 : _) * twoPowS n ((2 : ℤ) ^ (n - 3)) by
        rw [show fullC k0 = c0 by simp [fullC, k0],
          twoPowSpecialBasisFun_of_pos_le (by dsimp [k0]; omega) (by dsimp [k0]; omega)]
        simp [k0]]
    congr 1
    let hiSet := Finset.univ.filter (fun i : Fin (2 ^ (n - 2)) ↦ 2 ^ (n - 3) < i.val)
    have hsub : hiSet ⊆ Finset.univ.erase k0 := fun i hi ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ by subst h; have := (Finset.mem_filter.mp hi).2; dsimp [k0] at this; omega,
        Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub fun i hi hnot ↦ by
      have hne : i.val ≠ 2 ^ (n - 3) := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hng : ¬ 2 ^ (n - 3) < i.val := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [fullC, hne, hng]]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val - 2 ^ (n - 3) - 1, by
          have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨2 ^ (n - 3) + (j.val + 1), by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      fun i hi ↦ by
        have hgt := (Finset.mem_filter.mp hi).2
        rw [twoPowSpecialBasisFun_of_gt hgt]
        simp only [fullC, show i.val ≠ 2 ^ (n - 3) by omega, ↓reduceIte, hgt, ↓reduceDIte]
        congr 2; omega
  rw [← hsum, twoPowModTwoMk_specialBasis_sum_eq_zero_iff hn fullC]
  refine ⟨fun hev ↦ ⟨by simpa [fullC] using hev ⟨2 ^ (n - 3), by omega⟩, fun j ↦ ?_⟩,
    fun ⟨hc0, hc⟩ i ↦ by
      dsimp only [fullC]; split_ifs <;> [exact hc0; exact hc _; exact Even.zero]⟩
  let idx : Fin (2 ^ (n - 2)) := ⟨2 ^ (n - 3) + (j.val + 1), by have := j.isLt; omega⟩
  have h1 : idx.val ≠ 2 ^ (n - 3) := by dsimp [idx]; omega
  have h2' : 2 ^ (n - 3) < idx.val := by dsimp [idx]; omega
  have h3 : (⟨idx.val - 2 ^ (n - 3) - 1, by have := idx.isLt; omega⟩ :
      Fin (2 ^ (n - 3) - 1)) = j := Fin.ext (by dsimp [idx]; omega)
  simpa [fullC, h1, h2', h3] using hev idx

/-- Exact `SS` identity: `s_j * s_k = s_{k-j} + r_{2^{n-2}-(k+j)} - s_{2^{n-2}-(k+j)}`. -/
theorem twoPowS_mul_twoPowS_eq_add_twoPowR_sub (n : ℕ) (j k : ℤ) :
    twoPowS n j * twoPowS n k =
      twoPowS n (k - j) + twoPowR n ((2 : ℤ) ^ (n - 2) - (k + j)) -
        twoPowS n ((2 : ℤ) ^ (n - 2) - (k + j)) := by
  rw [twoPowS_mul_twoPowS, twoPowR_def, sub_sub_cancel, add_comm j k]; ring

/-- Mod-`2` `SS` rule (`2(SS > 2^{n-3})`, corrected index `2^{n-2} - (k + j)`):
`s_j * s_k ≡ s_{k-j} + r_{2^{n-2}-(k+j)} + s_{2^{n-2}-(k+j)} (mod 2)`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowS_twoPowR_sub (n : ℕ) (j k : ℤ) :
    twoPowModTwoMk n (twoPowS n j) * twoPowModTwoMk n (twoPowS n k) =
      twoPowModTwoMk n (twoPowS n (k - j)) +
        twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 2) - (k + j))) +
        twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 2) - (k + j))) := by
  rw [← map_mul, twoPowS_mul_twoPowS_eq_add_twoPowR_sub, map_sub, map_add, sub_eq_add_neg,
    charTwo_neg_eq_self]

/-- Mod-`2` squaring rule: `s_j^2 ≡ r_{2^{n-2} - 2j} + s_{2^{n-2} - 2j} (mod 2)`. -/
theorem twoPowModTwoMk_twoPowS_sq_twoPowR_sub (n : ℕ) (j : ℤ) :
    twoPowModTwoMk n (twoPowS n j) ^ 2 =
      twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 2) - 2 * j)) +
        twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 2) - 2 * j)) := by
  rw [sq, twoPowModTwoMk_twoPowS_mul_twoPowS_twoPowR_sub, sub_self, twoPowModTwoMk_twoPowS_zero,
    zero_add, two_mul]

/-- Exact eighth-period `SS` product (`3 ≤ n`): `s_j * s_{2^{n-3}} = r_{2^{n-3} - j}`. -/
theorem twoPowS_mul_twoPowS_eighth {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    twoPowS n j * twoPowS n ((2 : ℤ) ^ (n - 3)) = twoPowR n ((2 : ℤ) ^ (n - 3) - j) := by
  rw [mul_comm, twoPowR_eq_twoPowS_eighth_mul hn, sub_sub_cancel]

/-- Mod-`2` eighth-period `SS` rule (`3 ≤ n`): `s_j * s_{2^{n-3}} ≡ r_{2^{n-3} - j} (mod 2)`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowS_eighth {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    twoPowModTwoMk n (twoPowS n j) * twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 3))) =
      twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 3) - j)) := by
  rw [← map_mul, twoPowS_mul_twoPowS_eighth hn]

/-- Mod-`2` `SR` rule (`3 ≤ n`): if `k + j = 2^{n-3}`, then `s_j * r_k ≡ r_{k - j} (mod 2)`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowR_of_add_eq_eighth {n : ℕ} (hn : 3 ≤ n) {j k : ℤ}
    (hjk : k + j = (2 : ℤ) ^ (n - 3)) :
    twoPowModTwoMk n (twoPowS n j) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n (k - j)) := by
  rw [← map_mul, twoPowS_mul_twoPowR, hjk, map_add, twoPowModTwoMk_twoPowR_eighth hn, add_zero]

/-- Mod-`2` sixteenth-period `SR` vanishing (`4 ≤ n`): `s_{2^{n-4}} * r_{2^{n-4}} ≡ 0`. -/
theorem twoPowModTwoMk_twoPowS_sixteenth_mul_twoPowR_sixteenth {n : ℕ} (hn : 4 ≤ n) :
    twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 4))) *
      twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 4))) = 0 := by
  rw [twoPowModTwoMk_twoPowS_mul_twoPowR_self (by omega),
    show 2 * (2 : ℤ) ^ (n - 4) = (2 : ℤ) ^ (n - 3) by
      rw [two_pow_int_split (show n - 3 = 1 + (n - 4) by omega)]; ring,
    twoPowModTwoMk_twoPowR_eighth (by omega)]

/-- Mod-`2` `SR` rule: `s_j * r_k ≡ r_{k - j} + r_{2^{n-2} - (k + j)} (mod 2)`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowR_add_quarter_sub (n : ℕ) (j k : ℤ) :
    twoPowModTwoMk n (twoPowS n j) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n (k - j)) +
        twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 2) - (k + j))) := by
  rw [← map_mul, twoPowS_mul_twoPowR, twoPowR_quarter_sub n (k + j), map_add]

/-- Mod-`2` `S2^{n-3}R` vanishing (`3 ≤ n`): `s_{2^{n-3}} * r_k ≡ 0 (mod 2)`. -/
theorem twoPowModTwoMk_twoPowS_eighth_mul_twoPowR {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    twoPowModTwoMk n (twoPowS n ((2 : ℤ) ^ (n - 3))) * twoPowModTwoMk n (twoPowR n k) = 0 := by
  rw [twoPowR_eq_twoPowS_eighth_mul hn k, map_mul, ← mul_assoc, ← sq,
    twoPowModTwoMk_twoPowS_eighth_sq hn, zero_mul]

/-- Mod-`2` swapped `RS` rule (`2 ≤ n`): `s_j * r_k ≡ r_{j - k} + r_{k + j} (mod 2)`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowR_sub_swap {n : ℕ} (hn : 2 ≤ n) (j k : ℤ) :
    twoPowModTwoMk n (twoPowS n j) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n (j - k)) + twoPowModTwoMk n (twoPowR n (k + j)) := by
  rw [← map_mul, twoPowS_mul_twoPowR, map_add, show k - j = -(j - k) by ring,
    twoPowModTwoMk_twoPowR_neg hn]

/-- Mod-`2` swapped `RS` rule (`3 ≤ n`): if `k + j = 2^{n-3}`, then `s_j * r_k ≡ r_{j - k}`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowR_sub_swap_of_add_eq_eighth {n : ℕ} (hn : 3 ≤ n)
    {j k : ℤ} (hjk : k + j = (2 : ℤ) ^ (n - 3)) :
    twoPowModTwoMk n (twoPowS n j) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n (j - k)) := by
  rw [twoPowModTwoMk_twoPowS_mul_twoPowR_sub_swap (by omega), hjk,
    twoPowModTwoMk_twoPowR_eighth hn, add_zero]

/-- Mod-`2` swapped `RS` rule (`2 ≤ n`): `s_j * r_k ≡ r_{j - k} + r_{2^{n-2} - (k + j)}`. -/
theorem twoPowModTwoMk_twoPowS_mul_twoPowR_sub_swap_add_quarter_sub {n : ℕ} (hn : 2 ≤ n)
    (j k : ℤ) :
    twoPowModTwoMk n (twoPowS n j) * twoPowModTwoMk n (twoPowR n k) =
      twoPowModTwoMk n (twoPowR n (j - k)) +
        twoPowModTwoMk n (twoPowR n ((2 : ℤ) ^ (n - 2) - (k + j))) := by
  rw [twoPowModTwoMk_twoPowS_mul_twoPowR_sub_swap hn, twoPowR_quarter_sub n (k + j)]

end SpecialBasis

/-! ### 4. The Ideal `R̃` and Its Square-Zero Image Modulo 2 -/

section IdealR

/-- The additive `ℤ`-submodule `R_ℤ = ℤ r_1 + ... + ℤ r_{2^{n-3}-1}` of `𝓞 K⁺`. -/
@[expose] noncomputable def twoPowSubgroupRZ (n : ℕ) :
    Submodule ℤ (𝓞 (realCyclotomicFieldTwoPow n)) :=
  Submodule.span ℤ (Set.range (fun j : Fin (2 ^ (n - 3) - 1) ↦
    twoPowR n ((j.val + 1 : ℕ) : ℤ)))

lemma twoPowSubgroupRZ_def (n : ℕ) : twoPowSubgroupRZ n = Submodule.span ℤ
    (Set.range (fun j : Fin (2 ^ (n - 3) - 1) ↦ twoPowR n ((j.val + 1 : ℕ) : ℤ))) := rfl

/-- The ideal `R̃ = R_ℤ + 2 𝓞 K⁺` generated by `2` and `{r_j | 1 ≤ j < 2^{n-3}}`. -/
@[expose] noncomputable def twoPowIdealR (n : ℕ) : Ideal (𝓞 (realCyclotomicFieldTwoPow n)) :=
  Ideal.span (insert (2 : 𝓞 (realCyclotomicFieldTwoPow n))
    (Set.range (fun j : Fin (2 ^ (n - 3) - 1) ↦ twoPowR n ((j.val + 1 : ℕ) : ℤ))))

lemma twoPowIdealR_def (n : ℕ) : twoPowIdealR n = Ideal.span (insert
    (2 : 𝓞 (realCyclotomicFieldTwoPow n))
    (Set.range (fun j : Fin (2 ^ (n - 3) - 1) ↦ twoPowR n ((j.val + 1 : ℕ) : ℤ)))) := rfl

/-- The image of `R̃` in the mod-`2` quotient ring `twoPowModTwo n`. -/
@[expose] noncomputable def twoPowModTwoIdealR (n : ℕ) : Ideal (twoPowModTwo n) :=
  (twoPowIdealR n).map (twoPowModTwoMk n)

lemma twoPowModTwoIdealR_def (n : ℕ) :
    twoPowModTwoIdealR n = (twoPowIdealR n).map (twoPowModTwoMk n) := rfl

private lemma exists_twoPowSubgroupRZ_add_two_mul_of_twoPowR {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    ∃ r ∈ twoPowSubgroupRZ n, ∃ q : OReal n, twoPowR n k = r + 2 * q := by
  have hmod : ∀ {u v : OReal n}, twoPowModTwoMk n u = twoPowModTwoMk n v →
      (∃ r ∈ twoPowSubgroupRZ n, ∃ q, v = r + 2 * q) →
      ∃ r ∈ twoPowSubgroupRZ n, ∃ q, u = r + 2 * q := by
    rintro u v huv ⟨rv, hrv, qv, rfl⟩
    have hd : u - (rv + 2 * qv) ∈ Ideal.span {(2 : OReal n)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← twoPowModTwoMk_def, map_sub, huv, sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hd
    exact ⟨rv, hrv, qv + q, by linear_combination hq⟩
  have h0 : ∃ r ∈ twoPowSubgroupRZ n, ∃ q : OReal n, 0 = r + 2 * q :=
    ⟨0, (twoPowSubgroupRZ n).zero_mem, 0, by ring⟩
  rcases le_or_gt 3 n with hn3 | hn2
  · set q : ℤ := (2 : ℤ) ^ (n - 2); have hq_pos : 0 < q := by positivity
    set m : ℤ := k % q; have hm0 := Int.emod_nonneg k hq_pos.ne'
    have hmlt := Int.emod_lt_of_pos k hq_pos
    have h2split : q = 2 * ((2 ^ (n - 3) : ℕ) : ℤ) := by
      dsimp [q]; rw [two_pow_int_split (show n - 2 = 1 + (n - 3) by omega)]; norm_cast
    refine hmod (twoPowModTwoMk_twoPowR_eq_of_modEq hn (Int.mod_modEq k q).symm) ?_
    change ∃ r ∈ twoPowSubgroupRZ n, ∃ q', twoPowR n m = r + 2 * q'
    rcases eq_or_ne m 0 with hm | hm
    · rw [hm]; exact hmod (twoPowModTwoMk_twoPowR_zero hn) h0
    · rcases lt_trichotomy m ((2 ^ (n - 3) : ℕ) : ℤ) with hlt | heq | hgt
      · let j : Fin (2 ^ (n - 3) - 1) := ⟨m.toNat - 1, by omega⟩
        exact ⟨twoPowR n m, (show ((j.val + 1 : ℕ) : ℤ) = m by dsimp [j]; omega) ▸
          Submodule.subset_span ⟨j, rfl⟩, 0, by ring⟩
      · rw [heq, show ((2 ^ (n - 3) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 3) by push_cast; rfl]
        exact hmod (twoPowModTwoMk_twoPowR_eighth hn3) h0
      · rw [← twoPowR_quarter_sub n m]
        let j : Fin (2 ^ (n - 3) - 1) := ⟨(q - m).toNat - 1, by omega⟩
        exact ⟨twoPowR n ((2 : ℤ) ^ (n - 2) - m),
          (show (2 : ℤ) ^ (n - 2) - m = ((j.val + 1 : ℕ) : ℤ) by dsimp [j, q]; omega) ▸
          Submodule.subset_span ⟨j, rfl⟩, 0, by ring⟩
  · obtain rfl : n = 2 := by omega
    exact hmod ((twoPowModTwoMk_twoPowR_eq_of_modEq (by decide)
      (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)).trans (twoPowModTwoMk_twoPowR_zero (by decide))) h0

/-- Additive characterization of `twoPowIdealR n` (`2 ≤ n`): `R̃ = R_ℤ + 2 𝓞 K⁺`. -/
theorem mem_twoPowIdealR_iff_exists_add {n : ℕ} (hn : 2 ≤ n)
    (x : 𝓞 (realCyclotomicFieldTwoPow n)) :
    x ∈ twoPowIdealR n ↔
      ∃ r ∈ twoPowSubgroupRZ n, ∃ q : 𝓞 (realCyclotomicFieldTwoPow n), x = r + 2 * q := by
  let S : Submodule ℤ (OReal n) :=
    { carrier := {y | ∃ r ∈ twoPowSubgroupRZ n, ∃ q, y = r + 2 * q}
      add_mem' := by rintro _ _ ⟨ra, hra, qa, rfl⟩ ⟨rb, hrb, qb, rfl⟩
                     exact ⟨ra + rb, (twoPowSubgroupRZ n).add_mem hra hrb, qa + qb, by ring⟩
      zero_mem' := ⟨0, (twoPowSubgroupRZ n).zero_mem, 0, by ring⟩
      smul_mem' := by rintro m _ ⟨ra, hra, qa, rfl⟩
                      exact ⟨m • ra, (twoPowSubgroupRZ n).smul_mem m hra, m • qa,
                        by simp [zsmul_eq_mul]; ring⟩ }
  let I : Ideal (OReal n) :=
    { carrier := S, add_mem' := S.add_mem', zero_mem' := S.zero_mem'
      smul_mem' := by
        intro a _ hmem; rcases hmem with ⟨rb, hrb, qb, rfl⟩
        rw [smul_eq_mul, mul_add]
        refine S.add_mem ?_ ⟨0, (twoPowSubgroupRZ n).zero_mem, a * qb, by ring⟩
        let bc := twoPowChebyshevBasis n hn; rw [← bc.sum_repr a, Finset.sum_mul]
        refine Submodule.sum_mem S fun i _ ↦ ?_; rw [smul_mul_assoc]; refine S.smul_mem _ ?_
        refine Submodule.span_induction (p := fun y _ ↦ bc i * y ∈ S) ?_
          (by rw [mul_zero]; exact S.zero_mem)
          (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
          (fun m _ _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem m hu) hrb
        rintro _ ⟨j, rfl⟩
        by_cases hi0 : i.val = 0
        · rw [twoPowChebyshevBasis_apply, twoPowChebyshevBasisFun_def, ite_eq_left hi0, one_mul]
          exact exists_twoPowSubgroupRZ_add_two_mul_of_twoPowR hn _
        · rw [twoPowChebyshevBasis_apply, twoPowChebyshevBasisFun_of_ne_zero n hi0,
            twoPowS_mul_twoPowR]
          exact S.add_mem (exists_twoPowSubgroupRZ_add_two_mul_of_twoPowR hn _)
            (exists_twoPowSubgroupRZ_add_two_mul_of_twoPowR hn _) }
  refine ⟨fun hx ↦ (show twoPowIdealR n ≤ I by
      rw [twoPowIdealR_def, Ideal.span_le]; rintro y (rfl | ⟨j, rfl⟩)
      · exact ⟨0, (twoPowSubgroupRZ n).zero_mem, 1, by ring⟩
      · exact exists_twoPowSubgroupRZ_add_two_mul_of_twoPowR hn _) hx, ?_⟩
  rintro ⟨r, hr, q, rfl⟩
  refine (twoPowIdealR n).add_mem (Submodule.span_induction (p := fun y _ ↦ y ∈ twoPowIdealR n)
    (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
    (twoPowIdealR n).zero_mem (fun _ _ _ _ hu hv ↦ (twoPowIdealR n).add_mem hu hv)
    (fun m _ _ hu ↦ by rw [zsmul_eq_mul]; exact (twoPowIdealR n).mul_mem_left _ hu) hr)
    ((twoPowIdealR n).mul_mem_right q (Ideal.subset_span (Set.mem_insert _ _)))

/-- Every `twoPowR n k` (`k : ℤ`) lies in `twoPowIdealR n` for `2 ≤ n`. -/
theorem twoPowR_mem_twoPowIdealR {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    twoPowR n k ∈ twoPowIdealR n :=
  (mem_twoPowIdealR_iff_exists_add hn _).mpr (exists_twoPowSubgroupRZ_add_two_mul_of_twoPowR hn k)

/-- `twoPowIdealR n * twoPowIdealR n ≤ Ideal.span {2}` (`2 ≤ n`). -/
theorem twoPowIdealR_mul_self_le_span_two {n : ℕ} (hn : 2 ≤ n) :
    twoPowIdealR n * twoPowIdealR n ≤ Ideal.span {(2 : 𝓞 (realCyclotomicFieldTwoPow n))} := by
  rw [twoPowIdealR_def, Ideal.span_mul_span, Ideal.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
  change a * b ∈ Ideal.span {(2 : OReal n)}
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← twoPowModTwoMk_def, map_mul]
  rcases ha with rfl | ⟨i, rfl⟩
  · rw [map_ofNat, charTwo_two_eq_zero, zero_mul]
  · rcases hb with rfl | ⟨j, rfl⟩
    · rw [map_ofNat, charTwo_two_eq_zero, mul_zero]
    · exact twoPowModTwoMk_twoPowR_mul_twoPowR hn _ _

/-- Product of any two elements of `twoPowSubgroupRZ n` lies in `2 𝓞 K⁺` (`2 ≤ n`). -/
theorem mul_mem_span_two_of_mem_twoPowSubgroupRZ {n : ℕ} (hn : 2 ≤ n)
    {x y : 𝓞 (realCyclotomicFieldTwoPow n)}
    (hx : x ∈ twoPowSubgroupRZ n) (hy : y ∈ twoPowSubgroupRZ n) :
    x * y ∈ Ideal.span {(2 : 𝓞 (realCyclotomicFieldTwoPow n))} :=
  twoPowIdealR_mul_self_le_span_two hn <| Ideal.mul_mem_mul
    ((mem_twoPowIdealR_iff_exists_add hn x).mpr ⟨x, hx, 0, by ring⟩)
    ((mem_twoPowIdealR_iff_exists_add hn y).mpr ⟨y, hy, 0, by ring⟩)

/-- The quotient ideal `twoPowModTwoIdealR n = R̃ / (2)` has zero multiplication (`2 ≤ n`). -/
theorem twoPowModTwoIdealR_mul_self_eq_bot {n : ℕ} (hn : 2 ≤ n) :
    twoPowModTwoIdealR n * twoPowModTwoIdealR n = ⊥ := by
  rw [twoPowModTwoIdealR_def, ← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, twoPowModTwoMk_def,
    Ideal.mk_ker]; exact twoPowIdealR_mul_self_le_span_two hn

/-- Equivalently, `(twoPowModTwoIdealR n) ^ 2 = ⊥` (`2 ≤ n`). -/
theorem twoPowModTwoIdealR_sq_eq_bot {n : ℕ} (hn : 2 ≤ n) : twoPowModTwoIdealR n ^ 2 = ⊥ := by
  rw [sq, twoPowModTwoIdealR_mul_self_eq_bot hn]

/-- Product of any two elements in `twoPowModTwoIdealR n` vanishes (`2 ≤ n`). -/
theorem mul_eq_zero_of_mem_twoPowModTwoIdealR {n : ℕ} (hn : 2 ≤ n)
    {x y : twoPowModTwo n} (hx : x ∈ twoPowModTwoIdealR n) (hy : y ∈ twoPowModTwoIdealR n) :
    x * y = 0 := by
  have hmem : x * y ∈ twoPowModTwoIdealR n * twoPowModTwoIdealR n := Ideal.mul_mem_mul hx hy
  rwa [twoPowModTwoIdealR_mul_self_eq_bot hn, Ideal.mem_bot] at hmem

/-! ### 5. Concrete `[Nontrivial]` and Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `twoPowModTwoIdealR 4 ≠ ⊥` since `twoPowModTwoMk 4 (twoPowR 4 1) ≠ 0`
belongs to `twoPowModTwoIdealR 4`. -/
theorem twoPowModTwoIdealR_four_ne_bot : twoPowModTwoIdealR 4 ≠ ⊥ := fun hbot ↦ by
  have hmem : twoPowModTwoMk 4 (twoPowR 4 1) ∈ twoPowModTwoIdealR 4 :=
    Ideal.mem_map_of_mem _ (twoPowR_mem_twoPowIdealR (by decide) 1)
  rw [hbot, Ideal.mem_bot] at hmem; exact twoPowModTwoMk_four_twoPowR_one_ne_zero hmem

/-- Non-vacuity witness: `twoPowModTwoMk 4 (twoPowS 4 2) ≠ 0`, showing the eighth-period basis
element `s_{2^{4-3}} = s_2(4)` is non-trivial modulo `2`. -/
theorem twoPowModTwoMk_four_eighth_ne_zero :
    twoPowModTwoMk 4 (twoPowS 4 ((2 : ℤ) ^ (4 - 3))) ≠ 0 := fun h0 ↦ by
  have h := (twoPowModTwoMk_eighth_and_twoPowR_sum_eq_zero_iff (n := 4) (by decide) 1
    (fun _ ↦ 0)).mp (by simpa using h0)
  exact (by decide : ¬ Even (1 : ℤ)) h.1

end IdealR

end NumberField.TwoPowerCyclotomic
