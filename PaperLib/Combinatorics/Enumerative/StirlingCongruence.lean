module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.ZMod.Basic

/-!
# Parity-Split Stirling Congruences, Parity-Binomial Sums, and Gould--Jensen Convolution

This module develops five interlocking arithmetic and generating-series tools around Stirling
numbers of the second kind and binomial coefficients: binary Hamming-weight helpers extending
`PaperLib.Data.Nat.Popcount`, the parity-split alternating Stirling identity, the column
generating series `Nat.stirlingSecondColSeries` with modulo-$2$ and Chan--Manna modulo-$4$
congruences, parity-binomial sums `Nat.parityChooseSum` with the Sun--Davis and Davis--Sun $2$-adic
divisibility theorems, and the Gould--Jensen alternating binomial convolution in $\mathbb{Z}$.

## Main declarations

- `Nat.popcount_sub_one_add_one`, `Nat.popcount_add_of_lt_two_pow`,
  `Nat.factorization_two_choose_add_popcount`, `Nat.odd_choose_iff_testBit_le`: binary Hamming
  weight predecessor, disjoint-block additivity, Kummer valuation, and Lucas bit-dominance laws.
- `Nat.neg_one_pow_mul_factorial_mul_stirlingSecond_eq_sub`,
  `Nat.sum_choose_even_mul_pow_eq_odd_of_lt`, `Nat.two_pow_dvd_sum_choose_odd_add_stirlingSecond`:
  parity-split alternating Stirling identity and its corollaries.
- `Nat.stirlingSecond_add_modEq_choose_two`, `Nat.stirlingSecond_add_modEq_choose_two_of_pos`,
  `Nat.stirlingSecondColSeries`, `Nat.prod_one_sub_mul_stirlingSecondColSeries`,
  `Nat.stirlingSecond_eight_mul_add_one_modEq_four`,
  `Nat.stirlingSecond_eight_mul_add_five_modEq_four`,
  `Nat.stirlingSecond_two_pow_add_one_modEq_four`,
  `Nat.stirlingSecond_seven_five_and_thirteen_nine_mod_four`: column generating series and
  modulo-$2$ / modulo-$4$ Stirling congruences.
- `Nat.parityChooseSum`, `Nat.parityChooseSum_one_eq`, `Nat.mul_parityChooseSum_zero_eq`,
  `Nat.two_mul_parityChooseSum_zero_eq`, `Nat.two_pow_sub_dvd_factorial_mul_parityChooseSum`,
  `Nat.sum_choose_parity_mul_pow_eq_sum_parityChooseSum`,
  `Nat.two_pow_factorization_half_factorial_dvd_sum_choose_parity`: parity-binomial sums, closed
  forms, boundary values, and Sun--Davis / Davis--Sun $2$-adic divisibility theorems.
- `Ring.sum_choose_mul_choose_eq_alternating_sum`: Gould--Jensen alternating binomial convolution.
-/

@[expose] public section

open Finset

namespace Nat

/-! ### Binary Hamming weight helpers -/

/-- Predecessor identity for binary Hamming weight: for every nonzero natural number `n`,
`(n - 1).popcount + 1 = n.popcount + n.factorization 2`. -/
theorem popcount_sub_one_add_one {n : ℕ} (hn : n ≠ 0) :
    (n - 1).popcount + 1 = n.popcount + n.factorization 2 := by
  have h1 := factorization_factorial_two_add_popcount n
  have h2 := factorization_factorial_two_add_popcount (n - 1)
  have hmul : (n.factorial).factorization 2 =
      n.factorization 2 + ((n - 1).factorial).factorization 2 := by
    rw [← Nat.mul_factorial_pred hn, Nat.factorization_mul hn (Nat.factorial_ne_zero _),
      FunLike.coe_add, Pi.add_apply]
  omega

/-- Disjoint binary-block additivity for `Nat.popcount`: if `b < 2 ^ t`, then
`(a * 2 ^ t + b).popcount = a.popcount + b.popcount`. -/
theorem popcount_add_of_lt_two_pow {a b t : ℕ} (hb : b < 2 ^ t) :
    (a * 2 ^ t + b).popcount = a.popcount + b.popcount := by
  have hland : (a * 2 ^ t) &&& b = 0 := by
    rw [Nat.eq_iff_testBit_eq]; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < t
    · rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [Nat.not_le.mpr hi]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  rw [popcount_add_eq_iff_land_eq_zero.mpr hland, mul_comm, popcount_two_pow_mul]

/-- Kummer's binary binomial valuation identity in `(m, k)` form: for `k ≤ m`,
`(m.choose k).factorization 2 + m.popcount = k.popcount + (m - k).popcount`. -/
theorem factorization_two_choose_add_popcount {m k : ℕ} (hk : k ≤ m) :
    (m.choose k).factorization 2 + m.popcount = k.popcount + (m - k).popcount := by
  have h := popcount_add_add_factorization_choose_two k (m - k)
  rw [Nat.add_sub_of_le hk, add_comm] at h; exact h

/-- Lucas's binary criterion: `m.choose k` is odd if and only if every `1`-bit of `k` is also a
`1`-bit of `m`. -/
theorem odd_choose_iff_testBit_le {m k : ℕ} :
    Odd (m.choose k) ↔ ∀ i : ℕ, k.testBit i = true → m.testBit i = true := by
  constructor
  · intro hodd i hki
    have hkm : k ≤ m := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hodd; exact Nat.not_odd_zero hodd
    have hland : k &&& (m - k) = 0 :=
      odd_choose_add_iff_land_eq_zero.mp (by rwa [Nat.add_sub_of_le hkm])
    have hlor : m = k ||| (m - k) := by
      have h := add_eq_lor_iff.mpr hland; rwa [Nat.add_sub_of_le hkm] at h
    rw [hlor, Nat.testBit_or, hki, Bool.true_or]
  · intro hbits
    have hsub : Finset.equivBitIndices k ⊆ Finset.equivBitIndices m := fun i hi ↦ by
      simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hi ⊢
      exact hbits i hi
    set r := Finset.equivBitIndices.symm (Finset.equivBitIndices m \ Finset.equivBitIndices k)
    have hr : Finset.equivBitIndices r = Finset.equivBitIndices m \ Finset.equivBitIndices k :=
      Finset.equivBitIndices.apply_symm_apply _
    have hland : k &&& r = 0 := disjoint_equivBitIndices_iff.mp (hr ▸ Finset.disjoint_sdiff)
    have hlor : k ||| r = m := Finset.equivBitIndices.injective <| by
      rw [Finset.equivBitIndices_lor, hr, Finset.union_sdiff_of_subset hsub]
    rw [← hlor, ← add_eq_lor_iff.mpr hland]
    exact odd_choose_add_iff_land_eq_zero.mpr hland

/-! ### Alternating parity-split Stirling identity -/

private lemma sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1), f r =
      (∑ i ∈ Finset.range (j / 2 + 1), f (2 * i)) +
        (∑ i ∈ Finset.range ((j + 1) / 2), f (2 * i + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd j with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show (q + q + 1) / 2 + 1 = (q + q) / 2 + 1 by omega,
        show (q + q + 1 + 1) / 2 = (q + q + 1) / 2 + 1 by omega]
      conv_rhs => enter [2]; rw [Finset.sum_range_succ]
      rw [show 2 * ((q + q + 1) / 2) + 1 = q + q + 1 by omega, add_assoc]
    · rw [show (2 * q + 1 + 1) / 2 + 1 = ((2 * q + 1) / 2 + 1) + 1 by omega,
        show (2 * q + 1 + 1 + 1) / 2 = (2 * q + 1 + 1) / 2 by omega]
      conv_rhs => enter [1]; rw [Finset.sum_range_succ]
      rw [show 2 * ((2 * q + 1) / 2 + 1) = 2 * q + 1 + 1 by omega, add_right_comm]

/-- Parity-split alternating Stirling identity: multiplying
$j! \genfrac{\{}{\}}{0pt}{}{k}{j} = \sum_{r=0}^j (-1)^{j - r} \binom{j}{r} r^k$ by $(-1)^j$
separates the sum into even-index terms minus odd-index terms. -/
theorem neg_one_pow_mul_factorial_mul_stirlingSecond_eq_sub (j k : ℕ) :
    (-1 : ℤ) ^ j * (j.factorial : ℤ) * (k.stirlingSecond j : ℤ) =
      (∑ i ∈ Finset.range (j / 2 + 1), (j.choose (2 * i) : ℤ) * (2 * i : ℤ) ^ k) -
        (∑ i ∈ Finset.range ((j + 1) / 2), (j.choose (2 * i + 1) : ℤ) * (2 * i + 1 : ℤ) ^ k) := by
  have hmul : (-1 : ℤ) ^ j * (j.factorial : ℤ) * (k.stirlingSecond j : ℤ) =
      ∑ r ∈ Finset.range (j + 1), (-1 : ℤ) ^ r * (j.choose r : ℤ) * (r : ℤ) ^ k := by
    have h := congrArg (fun x : ℤ ↦ (-1 : ℤ) ^ j * x)
      (factorial_mul_stirlingSecond_eq_alternating_sum k j)
    rw [Nat.cast_mul, ← mul_assoc, Finset.mul_sum] at h
    refine h.trans (Finset.sum_congr rfl fun r hr ↦ ?_)
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsign : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (j - r) = (-1 : ℤ) ^ r := by
      nth_rw 1 [show j = (j - r) + r by omega]; rw [pow_add, mul_right_comm, ← mul_pow]; norm_num
    rw [← mul_assoc, ← mul_assoc, hsign]
  rw [hmul, sum_range_even_odd (fun r ↦ (-1 : ℤ) ^ r * (j.choose r : ℤ) * (r : ℤ) ^ k) j,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_mul]; norm_num
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ, pow_mul]; push_cast; ring

/-- When `k < j`, the even-index and odd-index binomial $k$-th power sums in row `j` are equal. -/
theorem sum_choose_even_mul_pow_eq_odd_of_lt {j k : ℕ} (h : k < j) :
    (∑ i ∈ Finset.range (j / 2 + 1), (j.choose (2 * i) : ℤ) * (2 * i : ℤ) ^ k) =
      ∑ i ∈ Finset.range ((j + 1) / 2), (j.choose (2 * i + 1) : ℤ) * (2 * i + 1 : ℤ) ^ k := by
  have heq := neg_one_pow_mul_factorial_mul_stirlingSecond_eq_sub j k
  rw [Nat.stirlingSecond_eq_zero_of_lt h, Nat.cast_zero, mul_zero] at heq
  exact sub_eq_zero.mp heq.symm

/-- For all `j, k : ℕ`, `2 ^ k` divides the odd-index binomial $k$-th power sum shifted by
`(-1) ^ j * j! * k.stirlingSecond j`. -/
theorem two_pow_dvd_sum_choose_odd_add_stirlingSecond (j k : ℕ) :
    (2 : ℤ) ^ k ∣
      (∑ i ∈ Finset.range ((j + 1) / 2), (j.choose (2 * i + 1) : ℤ) * (2 * i + 1 : ℤ) ^ k) +
        (-1 : ℤ) ^ j * (j.factorial : ℤ) * (k.stirlingSecond j : ℤ) := by
  have heq := neg_one_pow_mul_factorial_mul_stirlingSecond_eq_sub j k
  rw [show (∑ i ∈ Finset.range ((j + 1) / 2), (j.choose (2 * i + 1) : ℤ) * (2 * i + 1 : ℤ) ^ k) +
      (-1 : ℤ) ^ j * (j.factorial : ℤ) * (k.stirlingSecond j : ℤ) =
      ∑ i ∈ Finset.range (j / 2 + 1), (j.choose (2 * i) : ℤ) * (2 * i : ℤ) ^ k by linarith]
  exact Finset.dvd_sum fun i _ ↦ by rw [mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-! ### Column generating series and modulo-2 / modulo-4 Stirling congruences -/

private lemma even_choose_two_mul_two_mul_add_one (m r : ℕ) :
    Even ((2 * m).choose (2 * r + 1)) := by
  rw [← Nat.not_odd_iff_even]
  exact fun hodd ↦ by simpa using odd_choose_iff_testBit_le.mp hodd 0 (by simp)

/-- Modulo-$2$ binomial congruence for Stirling numbers of the second kind:
`(k + 1 + i).stirlingSecond (k + 1) ≡ (k + 2 * i).choose k [MOD 2]`. -/
theorem stirlingSecond_add_modEq_choose_two (k i : ℕ) :
    (k + 1 + i).stirlingSecond (k + 1) ≡ (k + 2 * i).choose k [MOD 2] := by
  induction i generalizing k with
  | zero => rw [add_zero, Nat.mul_zero, add_zero, Nat.stirlingSecond_self, Nat.choose_self]
  | succ i ihi =>
    induction k with
    | zero =>
      rw [zero_add, add_comm 1 (i + 1), Nat.stirlingSecond_one_right, Nat.choose_zero_right]
    | succ k ihk =>
      rw [show (k + 1 + 1 + (i + 1)).stirlingSecond (k + 1 + 1) =
          (k + 2) * (k + 1 + 1 + i).stirlingSecond (k + 1 + 1) +
            (k + 1 + (i + 1)).stirlingSecond (k + 1) by
          simpa [add_assoc, add_comm, add_left_comm] using
            Nat.stirlingSecond_succ_succ (k + 1 + 1 + i) (k + 1)]
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h0 : (r + r + 2) * (r + r + 1 + 1 + i).stirlingSecond (r + r + 1 + 1) ≡ 0 [MOD 2] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ⟨r + 1, by omega⟩ _)
        have hstep := h0.add ihk; rw [zero_add] at hstep
        obtain ⟨c, hc⟩ := even_choose_two_mul_two_mul_add_one (r + i + 1) r
        refine hstep.trans ?_
        rw [show r + r + 1 + 2 * (i + 1) = 2 * (r + i + 1) + 1 by omega,
          show r + r + 1 = 2 * r + 1 by omega, Nat.choose_succ_succ,
          show (2 * r).succ = 2 * r + 1 by rfl, hc, show 2 * r = r + r by omega,
          show r + r + 2 * (i + 1) = 2 * (r + i + 1) by omega]
        change _ % 2 = _ % 2; omega
      · have hodd_k : 2 * r + 1 + 2 ≡ 1 [MOD 2] := by change (2 * r + 3) % 2 = 1 % 2; omega
        have hstep := (hodd_k.mul (ihi (2 * r + 2))).add ihk; rw [one_mul] at hstep
        obtain ⟨c, hc⟩ := even_choose_two_mul_two_mul_add_one (r + i + 1) r
        refine hstep.trans ?_
        rw [show 2 * r + 1 + 1 + 2 * (i + 1) = (2 * r + 1 + 2 * (i + 1)) + 1 by omega,
          Nat.choose_succ_succ, show 2 * r + 1 + 2 * (i + 1) = 2 * (r + i + 1) + 1 by omega,
          Nat.choose_succ_succ (2 * (r + i + 1)) (2 * r + 1), Nat.succ_eq_add_one, hc,
          show 2 * r + 1 + 1 + 2 * i = 2 * (r + i + 1) by omega,
          show 2 * r + 1 + 1 = 2 * r + 2 by omega]
        change _ % 2 = _ % 2; omega

/-- Modulo-$2$ binomial congruence for Stirling numbers of the second kind in positive-column form:
for `1 ≤ k`, `(k + i).stirlingSecond k ≡ (k + 2 * i - 1).choose (k - 1) [MOD 2]`. -/
theorem stirlingSecond_add_modEq_choose_two_of_pos {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (k + i).stirlingSecond k ≡ (k + 2 * i - 1).choose (k - 1) [MOD 2] := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [show k' + 1 + 2 * i - 1 = k' + 2 * i by omega] using
    stirlingSecond_add_modEq_choose_two k' i

/-- The ordinary column generating series
$\sum_{t = 0}^{\infty} \genfrac{\{}{\}}{0pt}{}{k + t}{k} X^t \in R\llbracket X \rrbracket$
of Stirling numbers of the second kind. -/
noncomputable def stirlingSecondColSeries (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun t ↦ ((k + t).stirlingSecond k : R)

/-- Definitional expansion of `Nat.stirlingSecondColSeries`. -/
theorem stirlingSecondColSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    stirlingSecondColSeries R k = PowerSeries.mk fun t ↦ ((k + t).stirlingSecond k : R) := rfl

/-- Coefficient extraction for `Nat.stirlingSecondColSeries`. -/
@[simp, grind =]
theorem coeff_stirlingSecondColSeries (R : Type*) [CommRing R] (k t : ℕ) :
    PowerSeries.coeff t (stirlingSecondColSeries R k) = ((k + t).stirlingSecond k : R) := by
  rw [stirlingSecondColSeries_def, PowerSeries.coeff_mk]

/-- The $0$-th column generating series `Nat.stirlingSecondColSeries R 0` equals `1`. -/
@[simp, grind =]
theorem stirlingSecondColSeries_zero (R : Type*) [CommRing R] :
    stirlingSecondColSeries R 0 = 1 := by
  ext t; cases t <;> simp

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] (p : PowerSeries R) (t : ℕ) :
    PowerSeries.coeff t (PowerSeries.X * p) = if t = 0 then 0 else PowerSeries.coeff (t - 1) p := by
  cases t <;> simp

/-- Column recurrence for `Nat.stirlingSecondColSeries`:
`(1 - ((k + 1 : ℕ) : R) • PowerSeries.X) * stirlingSecondColSeries R (k + 1) =
stirlingSecondColSeries R k`. -/
theorem one_sub_mul_stirlingSecondColSeries (R : Type*) [CommRing R] (k : ℕ) :
    (1 - ((k + 1 : ℕ) : R) • PowerSeries.X) * stirlingSecondColSeries R (k + 1) =
      stirlingSecondColSeries R k := by
  ext t; rw [sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul, coeff_X_mul_eq]
  cases t with
  | zero => simp [Nat.stirlingSecond_self]
  | succ t =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      coeff_stirlingSecondColSeries, smul_eq_mul]
    rw [show (k + 1 + (t + 1)).stirlingSecond (k + 1) =
        (k + 1) * (k + 1 + t).stirlingSecond (k + 1) + (k + (t + 1)).stirlingSecond k by
        simpa [add_assoc, add_comm, add_left_comm] using
          Nat.stirlingSecond_succ_succ (k + 1 + t) k]
    push_cast; ring

/-- Rational generating-function identity for Stirling numbers of the second kind:
$\bigl(\prod_{j=1}^k (1 - j X)\bigr) \sum_{t=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{k + t}{k} X^t
= 1$ in $R\llbracket X \rrbracket$. -/
theorem prod_one_sub_mul_stirlingSecondColSeries (R : Type*) [CommRing R] (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (1 - (j : R) • PowerSeries.X)) * stirlingSecondColSeries R k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm (1 - ((k + 1 : ℕ) : R) • PowerSeries.X),
      mul_assoc, one_sub_mul_stirlingSecondColSeries, ih]

private lemma eq_of_mul_eq_one_comm {R : Type*} [CommRing R] {a b c : R}
    (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  rw [← one_mul b, ← hc, mul_comm a c, mul_assoc, hb, mul_one]

private noncomputable def halfBinomSeries (R : Type*) [CommRing R] (M : ℕ) : PowerSeries R :=
  PowerSeries.mk fun t ↦ ((M + t / 2).choose (t / 2) : R)

private lemma coeff_halfBinomSeries (R : Type*) [CommRing R] (M t : ℕ) :
    PowerSeries.coeff t (halfBinomSeries R M) = ((M + t / 2).choose (t / 2) : R) := by
  rw [halfBinomSeries, PowerSeries.coeff_mk]

private lemma one_sub_X_mul_one_sub_X_sq_pow_mul_halfBinomSeries (R : Type*) [CommRing R]
    (M : ℕ) :
    (1 - (PowerSeries.X : PowerSeries R)) * (1 - PowerSeries.X ^ 2) ^ M *
      halfBinomSeries R M = 1 := by
  induction M with
  | zero =>
    rw [pow_zero, mul_one]; ext t
    rw [sub_mul, one_mul, map_sub, coeff_X_mul_eq]; cases t <;> simp [coeff_halfBinomSeries]
  | succ M ih =>
    have hstep : (1 - (PowerSeries.X : PowerSeries R) ^ 2) * halfBinomSeries R (M + 1) =
        halfBinomSeries R M := by
      ext t; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
      split_ifs with ht
      · simp only [coeff_halfBinomSeries]
        rw [show t / 2 = (t - 2) / 2 + 1 by omega,
          show M + 1 + ((t - 2) / 2 + 1) = (M + 1 + (t - 2) / 2) + 1 by omega,
          Nat.choose_succ_succ, show M + ((t - 2) / 2 + 1) = M + 1 + (t - 2) / 2 by omega]
        push_cast; ring
      · simp [coeff_halfBinomSeries, show t / 2 = 0 by omega]
    calc (1 - (PowerSeries.X : PowerSeries R)) * (1 - PowerSeries.X ^ 2) ^ (M + 1) *
          halfBinomSeries R (M + 1)
        = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ M *
            ((1 - PowerSeries.X ^ 2) * halfBinomSeries R (M + 1)) := by rw [pow_succ]; ring
      _ = 1 := by rw [hstep, ih]

private lemma one_sub_two_X_sq_zmod4 :
    (1 - (2 : ZMod 4) • (PowerSeries.X : PowerSeries (ZMod 4))) ^ 2 = 1 := by
  have h : (1 - (2 : ZMod 4) • (PowerSeries.X : PowerSeries (ZMod 4))) ^ 2 =
      1 - ((2 : ZMod 4) + 2) • PowerSeries.X + ((2 : ZMod 4) * 2) • (PowerSeries.X ^ 2) := by
    simp only [Algebra.smul_def, map_add, map_mul]; ring
  rw [h, show ((2 : ZMod 4) + 2 : ZMod 4) = 0 from rfl,
    show ((2 : ZMod 4) * 2 : ZMod 4) = 0 from rfl]; simp

private lemma prod_Icc_four_mul_add_one_zmod4 (r : ℕ) :
    ∏ j ∈ Finset.Icc 1 (4 * r + 1),
        (1 - (j : ZMod 4) • (PowerSeries.X : PowerSeries (ZMod 4))) =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ r *
        (1 - (2 : ZMod 4) • PowerSeries.X) ^ r := by
  have h4 : (4 : ZMod 4) = 0 := rfl
  have h4r : ∏ j ∈ Finset.Icc 1 (4 * r),
        (1 - (j : ZMod 4) • (PowerSeries.X : PowerSeries (ZMod 4))) =
      ((1 - PowerSeries.X ^ 2) * (1 - (2 : ZMod 4) • PowerSeries.X)) ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hdisj : Disjoint (Finset.Icc 1 (4 * r)) (Finset.Icc (4 * r + 1) (4 * r + 4)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
      have hunion : Finset.Icc 1 (4 * (r + 1)) =
          Finset.Icc 1 (4 * r) ∪ Finset.Icc (4 * r + 1) (4 * r + 4) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hset : Finset.Icc (4 * r + 1) (4 * r + 4) =
          {4 * r + 1, 4 * r + 2, 4 * r + 3, 4 * r + 4} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hunion, Finset.prod_union hdisj, ih, hset, Finset.prod_insert (by simp),
        Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton,
        show ((4 * r + 1 : ℕ) : ZMod 4) = 1 by push_cast; rw [h4]; simp,
        show ((4 * r + 2 : ℕ) : ZMod 4) = 2 by push_cast; rw [h4]; simp,
        show ((4 * r + 3 : ℕ) : ZMod 4) = -1 by
          push_cast; rw [h4, show (3 : ZMod 4) = -1 from rfl]; simp,
        show ((4 * r + 4 : ℕ) : ZMod 4) = 0 by push_cast; rw [h4]; simp]
      simp only [one_smul, neg_smul, zero_smul, sub_zero, sub_neg_eq_add, mul_one]
      rw [pow_succ]; ring
  rw [show Finset.Icc 1 (4 * r + 1) = insert (4 * r + 1) (Finset.Icc 1 (4 * r)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp),
    show ((4 * r + 1 : ℕ) : ZMod 4) = 1 by push_cast; rw [h4]; simp,
    one_smul, h4r, mul_pow, mul_assoc]

/-- Chan--Manna modulo-$4$ congruence for Stirling numbers of the second kind in columns $8m + 1$:
`(8 * m + 1 + t).stirlingSecond (8 * m + 1) ≡ (2 * m + t / 2).choose (t / 2) [MOD 4]`. -/
theorem stirlingSecond_eight_mul_add_one_modEq_four (m t : ℕ) :
    (8 * m + 1 + t).stirlingSecond (8 * m + 1) ≡ (2 * m + t / 2).choose (t / 2) [MOD 4] := by
  have h1 := prod_one_sub_mul_stirlingSecondColSeries (ZMod 4) (8 * m + 1)
  have hprod := prod_Icc_four_mul_add_one_zmod4 (2 * m)
  rw [show 4 * (2 * m) + 1 = 8 * m + 1 by omega,
    pow_mul (1 - (2 : ZMod 4) • PowerSeries.X) 2 m, one_sub_two_X_sq_zmod4, one_pow, mul_one]
    at hprod
  rw [hprod] at h1
  have hcoeff := congrArg (PowerSeries.coeff t)
    (eq_of_mul_eq_one_comm h1 (one_sub_X_mul_one_sub_X_sq_pow_mul_halfBinomSeries (ZMod 4) (2 * m)))
  rw [coeff_stirlingSecondColSeries, coeff_halfBinomSeries] at hcoeff
  exact (ZMod.natCast_eq_natCast_iff _ _ 4).mp hcoeff

/-- Chan--Manna modulo-$4$ congruence for Stirling numbers of the second kind in columns $8m + 5$:
`(8 * m + 5 + t).stirlingSecond (8 * m + 5) ≡ (2 * m + 1 + t / 2).choose (t / 2) +
(if t = 0 then 0 else 2 * (2 * m + 1 + (t - 1) / 2).choose ((t - 1) / 2)) [MOD 4]`. -/
theorem stirlingSecond_eight_mul_add_five_modEq_four (m t : ℕ) :
    (8 * m + 5 + t).stirlingSecond (8 * m + 5) ≡
      (2 * m + 1 + t / 2).choose (t / 2) +
        if t = 0 then 0 else 2 * (2 * m + 1 + (t - 1) / 2).choose ((t - 1) / 2) [MOD 4] := by
  have h1 := prod_one_sub_mul_stirlingSecondColSeries (ZMod 4) (8 * m + 5)
  have hprod := prod_Icc_four_mul_add_one_zmod4 (2 * m + 1)
  rw [show 4 * (2 * m + 1) + 1 = 8 * m + 5 by omega,
    pow_succ (1 - (2 : ZMod 4) • PowerSeries.X) (2 * m),
    pow_mul (1 - (2 : ZMod 4) • PowerSeries.X) 2 m, one_sub_two_X_sq_zmod4, one_pow, one_mul]
    at hprod
  rw [hprod] at h1
  set H : PowerSeries (ZMod 4) :=
    (1 - (2 : ZMod 4) • PowerSeries.X) * halfBinomSeries (ZMod 4) (2 * m + 1)
  have hinv : ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ (2 * m + 1) *
      (1 - (2 : ZMod 4) • PowerSeries.X)) * H = 1 := by
    calc _ = (1 - (2 : ZMod 4) • PowerSeries.X) ^ 2 * ((1 - PowerSeries.X) *
            (1 - PowerSeries.X ^ 2) ^ (2 * m + 1) * halfBinomSeries (ZMod 4) (2 * m + 1)) := by
          simp only [H]; ring
      _ = 1 := by
          rw [one_sub_two_X_sq_zmod4,
            one_sub_X_mul_one_sub_X_sq_pow_mul_halfBinomSeries (ZMod 4) (2 * m + 1), one_mul]
  have hcoeff := congrArg (PowerSeries.coeff t) (eq_of_mul_eq_one_comm h1 hinv)
  rw [coeff_stirlingSecondColSeries] at hcoeff
  refine (ZMod.natCast_eq_natCast_iff _ _ 4).mp (hcoeff.trans ?_)
  simp only [H, sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul, coeff_X_mul_eq]
  cases t with
  | zero => simp [coeff_halfBinomSeries]
  | succ t =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      coeff_halfBinomSeries, smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [sub_eq_add_neg, ← neg_mul, show (-(2 : ZMod 4)) = 2 from rfl]

/-- Specialization of the Chan--Manna modulo-$4$ congruence to columns $2^{e - 1} + 1$ ($e \ge 4$):
`(2 ^ (e - 1) + 1 + t).stirlingSecond (2 ^ (e - 1) + 1) ≡
(2 ^ (e - 3) + t / 2).choose (t / 2) [MOD 4]`. -/
theorem stirlingSecond_two_pow_add_one_modEq_four {e : ℕ} (he : 4 ≤ e) (t : ℕ) :
    (2 ^ (e - 1) + 1 + t).stirlingSecond (2 ^ (e - 1) + 1) ≡
      (2 ^ (e - 3) + t / 2).choose (t / 2) [MOD 4] := by
  have h8 : 8 * 2 ^ (e - 4) = 2 ^ (e - 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (e - 4) = e - 1 by omega]
  have h2 : 2 * 2 ^ (e - 4) = 2 ^ (e - 3) := by
    rw [show e - 3 = (e - 4) + 1 by omega, pow_succ']
  simpa only [h8, h2] using stirlingSecond_eight_mul_add_one_modEq_four (2 ^ (e - 4)) t

/-- Concrete witness separating the $8m + 5$ and $8m + 1$ modulo-$4$ classes:
`stirlingSecond 7 5 = 140 ≡ 0 [MOD 4]`, whereas `stirlingSecond 13 9 ≡ 2 [MOD 4]`. -/
theorem stirlingSecond_seven_five_and_thirteen_nine_mod_four :
    Nat.stirlingSecond 7 5 = 140 ∧
      Nat.stirlingSecond 7 5 ≡ 0 [MOD 4] ∧
      Nat.stirlingSecond 13 9 ≡ 2 [MOD 4] :=
  ⟨by decide, by decide, (stirlingSecond_eight_mul_add_one_modEq_four 1 4).trans (by decide)⟩

/-! ### Parity-binomial sums and Sun--Davis dyadic valuation -/

/-- The parity-binomial sum
$\sum_{i=0}^{m} \binom{m}{2i + b} \binom{i}{l}$ for `m, l, b : ℕ`. -/
def parityChooseSum (m l b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), m.choose (2 * i + b) * i.choose l

/-- Definitional expansion of `Nat.parityChooseSum`. -/
theorem parityChooseSum_def (m l b : ℕ) :
    parityChooseSum m l b = ∑ i ∈ Finset.range (m + 1), m.choose (2 * i + b) * i.choose l := rfl

/-- `parityChooseSum m l b` vanishes whenever `m < 2 * l + b`. -/
theorem parityChooseSum_eq_zero_of_lt {m l b : ℕ} (h : m < 2 * l + b) :
    parityChooseSum m l b = 0 := by
  rw [parityChooseSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hil : i < l
  · rw [Nat.choose_eq_zero_of_lt hil, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2 * i + b), zero_mul]

/-- Pascal recurrence for `parityChooseSum` at parity `b = 1`:
`parityChooseSum (m + 1) l 1 = parityChooseSum m l 1 + parityChooseSum m l 0`. -/
theorem parityChooseSum_succ_one (m l : ℕ) :
    parityChooseSum (m + 1) l 1 = parityChooseSum m l 1 + parityChooseSum m l 0 := by
  simp only [parityChooseSum_def]
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m + 1 < 2 * (m + 1) + 1),
    zero_mul, add_zero, Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.choose_succ_succ, add_mul, add_comm],
    Finset.sum_add_distrib]
  simp only [add_zero]

/-- Pascal recurrence for `parityChooseSum` at parity `b = 0`:
`parityChooseSum (m + 1) l 0 = parityChooseSum m l 0 + parityChooseSum m l 1 +
if l = 0 then 0 else parityChooseSum m (l - 1) 1`. -/
theorem parityChooseSum_succ_zero (m l : ℕ) :
    parityChooseSum (m + 1) l 0 =
      parityChooseSum m l 0 + parityChooseSum m l 1 +
        if l = 0 then 0 else parityChooseSum m (l - 1) 1 := by
  simp only [parityChooseSum_def, add_zero]; rw [Finset.sum_range_succ']
  have htail : ∑ r ∈ Finset.range (m + 1), (m + 1).choose (2 * (r + 1)) * (r + 1).choose l =
      (∑ r ∈ Finset.range (m + 1), m.choose (2 * (r + 1)) * (r + 1).choose l) +
        ∑ r ∈ Finset.range (m + 1), m.choose (2 * r + 1) * (r + 1).choose l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ, add_mul, add_comm]
  have heven : (∑ r ∈ Finset.range (m + 1), m.choose (2 * (r + 1)) * (r + 1).choose l) +
        (m + 1).choose (2 * 0) * (0 : ℕ).choose l =
      ∑ i ∈ Finset.range (m + 1), m.choose (2 * i) * i.choose l := by
    rw [show (m + 1).choose (2 * 0) = m.choose (2 * 0) by simp,
      ← Finset.sum_range_succ' (fun i ↦ m.choose (2 * i) * i.choose l) (m + 1),
      Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < 2 * (m + 1)), zero_mul,
      add_zero]
  have hodd : ∑ r ∈ Finset.range (m + 1), m.choose (2 * r + 1) * (r + 1).choose l =
      (∑ r ∈ Finset.range (m + 1), m.choose (2 * r + 1) * r.choose l) +
        if l = 0 then 0
        else ∑ r ∈ Finset.range (m + 1), m.choose (2 * r + 1) * r.choose (l - 1) := by
    cases l with
    | zero => simp
    | succ l' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.choose_succ_succ, mul_add, add_comm]
  linarith

/-- Second-order recurrence for `parityChooseSum`: for `b ≤ 1`,
`parityChooseSum (m + 2) l b = 2 * parityChooseSum (m + 1) l b +
if l = 0 then 0 else parityChooseSum m (l - 1) b`. -/
theorem parityChooseSum_add_two (m l b : ℕ) (hb : b ≤ 1) :
    parityChooseSum (m + 2) l b =
      2 * parityChooseSum (m + 1) l b + if l = 0 then 0 else parityChooseSum m (l - 1) b := by
  have h2 := parityChooseSum_succ_one m l; have h3 := parityChooseSum_succ_zero m l
  interval_cases b
  · rw [show m + 2 = (m + 1) + 1 from rfl, parityChooseSum_succ_zero]
    cases l with
    | zero => simp only [↓reduceIte, add_zero] at h3 ⊢; omega
    | succ l' =>
      have h4 := parityChooseSum_succ_one m l'
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at h3 ⊢; omega
  · rw [show m + 2 = (m + 1) + 1 from rfl, parityChooseSum_succ_one]
    cases l with
    | zero => simp only [↓reduceIte, add_zero] at h3 ⊢; omega
    | succ l' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at h3 ⊢; omega

/-- Exact closed form for odd-indexed parity-binomial sums: whenever `2 * l + 1 ≤ m`,
`parityChooseSum m l 1 = 2 ^ (m - 1 - 2 * l) * (m - 1 - l).choose l`. -/
theorem parityChooseSum_one_eq (m l : ℕ) (h : 2 * l + 1 ≤ m) :
    parityChooseSum m l 1 = 2 ^ (m - 1 - 2 * l) * (m - 1 - l).choose l := by
  induction m using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 => obtain rfl : l = 0 := by omega
           decide
    | m + 2 =>
      rw [parityChooseSum_add_two m l 1 (by omega)]
      cases l with
      | zero =>
        simp only [↓reduceIte, add_zero, Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, mul_one]
        rw [ih (m + 1) (by omega) 0 (by omega)]; simp [pow_succ']
      | succ l' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hm1 := ih m (by omega) l' (by omega)
        by_cases hlt : m + 1 < 2 * (l' + 1) + 1
        · rw [parityChooseSum_eq_zero_of_lt hlt, mul_zero, zero_add, hm1]
          obtain rfl : m = 2 * l' + 1 := by omega
          rw [show 2 * l' + 1 - 1 - 2 * l' = 0 by omega,
            show 2 * l' + 1 + 2 - 1 - 2 * (l' + 1) = 0 by omega,
            show 2 * l' + 1 - 1 - l' = l' by omega,
            show 2 * l' + 1 + 2 - 1 - (l' + 1) = l' + 1 by omega]; simp
        · rw [hm1, ih (m + 1) (by omega) (l' + 1) (by omega),
            show m + 2 - 1 - 2 * (l' + 1) = m - 1 - 2 * l' by omega,
            show m + 2 - 1 - (l' + 1) = (m - 1 - l') + 1 by omega,
            show m + 1 - 1 - (l' + 1) = m - 1 - l' by omega, Nat.choose_succ_succ,
            show m - 1 - 2 * l' = (m + 1 - 1 - 2 * (l' + 1)) + 1 by omega, pow_succ']
          simp only [Nat.succ_eq_add_one]; ring

/-- Exact closed form for even-indexed parity-binomial sums (sharp guard `2 * l + 1 ≤ m`):
`(m - l) * parityChooseSum m l 0 = m * 2 ^ (m - 1 - 2 * l) * (m - l).choose l`. -/
theorem mul_parityChooseSum_zero_eq (m l : ℕ) (h : 2 * l + 1 ≤ m) :
    (m - l) * parityChooseSum m l 0 = m * 2 ^ (m - 1 - 2 * l) * (m - l).choose l := by
  have hmul : (m - l) * parityChooseSum m l 0 + (m - l) * parityChooseSum m l 1 =
      (m - l) * parityChooseSum (m + 1) l 1 := by
    rw [← mul_add, add_comm (parityChooseSum m l 0), ← parityChooseSum_succ_one]
  rw [parityChooseSum_one_eq (m + 1) l (by omega), parityChooseSum_one_eq m l h,
    show m + 1 - 1 - 2 * l = (m - 1 - 2 * l) + 1 by omega,
    show m + 1 - 1 - l = m - l by omega, pow_succ'] at hmul
  have habs : (m - l) * (m - 1 - l).choose l = (m - 2 * l) * (m - l).choose l := by
    have habs' := Nat.add_one_mul_choose_eq (m - 1 - l) (m - 2 * l - 1)
    rw [show m - 1 - l + 1 = m - l by omega, show m - 2 * l - 1 + 1 = m - 2 * l by omega,
      show (m - l).choose (m - 2 * l) = (m - l).choose l by
        rw [← Nat.choose_symm (by omega : l ≤ m - l), show m - l - l = m - 2 * l by omega],
      show (m - 1 - l).choose (m - 2 * l - 1) = (m - 1 - l).choose l by
        rw [← Nat.choose_symm (by omega : l ≤ m - 1 - l),
          show m - 1 - l - l = m - 2 * l - 1 by omega]] at habs'
    linarith
  have h1 : (m - l) * (2 ^ (m - 1 - 2 * l) * (m - 1 - l).choose l) =
      (m - 2 * l) * (2 ^ (m - 1 - 2 * l) * (m - l).choose l) := by
    rw [← mul_left_comm, habs]; ring
  have h2 : (m - l) * (2 * 2 ^ (m - 1 - 2 * l) * (m - l).choose l) =
      (m + (m - 2 * l)) * (2 ^ (m - 1 - 2 * l) * (m - l).choose l) := by
    rw [show m + (m - 2 * l) = 2 * (m - l) by omega]; ring
  rw [h1, h2] at hmul; linarith

/-- Boundary evaluation `parityChooseSum (2 * n) n 0 = 1`. -/
theorem parityChooseSum_two_mul_self_zero (n : ℕ) : parityChooseSum (2 * n) n 0 = 1 := by
  have hrec := parityChooseSum_succ_one (2 * n) n
  have h0 : parityChooseSum (2 * n) n 1 = 0 := parityChooseSum_eq_zero_of_lt (by omega)
  have h1 := parityChooseSum_one_eq (2 * n + 1) n (by omega)
  rw [show 2 * n + 1 - 1 - 2 * n = 0 by omega, show 2 * n + 1 - 1 - n = n by omega,
    pow_zero, Nat.choose_self, mul_one] at h1; omega

/-- Doubled closed form for even-indexed parity-binomial sums covering the full range `2 * l ≤ m`:
`2 * (m - l) * parityChooseSum m l 0 = m * 2 ^ (m - 2 * l) * (m - l).choose l`. -/
theorem two_mul_parityChooseSum_zero_eq (m l : ℕ) (h : 2 * l ≤ m) :
    2 * (m - l) * parityChooseSum m l 0 = m * 2 ^ (m - 2 * l) * (m - l).choose l := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [parityChooseSum_two_mul_self_zero, Nat.sub_self, pow_zero, mul_one, mul_one,
      show 2 * l - l = l by omega, Nat.choose_self, mul_one]
  · rw [show m - 2 * l = (m - 1 - 2 * l) + 1 by omega, pow_succ',
      show 2 * (m - l) * parityChooseSum m l 0 = 2 * ((m - l) * parityChooseSum m l 0) by ring,
      mul_parityChooseSum_zero_eq m l hlt]; ring

/-- Boundary evaluation `parityChooseSum (2 * n) (n - 1) 0 = 2 * n ^ 2` for `1 ≤ n`. -/
theorem parityChooseSum_two_mul_pred_zero {n : ℕ} (hn : 1 ≤ n) :
    parityChooseSum (2 * n) (n - 1) 0 = 2 * n ^ 2 := by
  have h := mul_parityChooseSum_zero_eq (2 * n) (n - 1) (by omega)
  rw [show 2 * n - (n - 1) = n + 1 by omega, show 2 * n - 1 - 2 * (n - 1) = 1 by omega, pow_one,
    ← Nat.choose_symm (by omega : n - 1 ≤ n + 1), show n + 1 - (n - 1) = 2 by omega,
    Nat.choose_two_right, Nat.add_sub_cancel] at h
  have hdiv : (n + 1) * n / 2 * 2 = (n + 1) * n :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1) <| by
    rw [h, show 2 * n * 2 * ((n + 1) * n / 2) = 2 * n * ((n + 1) * n / 2 * 2) by ring, hdiv]; ring

/-- Boundary evaluation `parityChooseSum (2 * n + 1) n 0 = 2 * n + 1`. -/
theorem parityChooseSum_two_mul_add_one_self_zero (n : ℕ) :
    parityChooseSum (2 * n + 1) n 0 = 2 * n + 1 := by
  have h := mul_parityChooseSum_zero_eq (2 * n + 1) n (by omega)
  rw [show 2 * n + 1 - n = n + 1 by omega, show 2 * n + 1 - 1 - 2 * n = 0 by omega, pow_zero,
    mul_one, ← Nat.choose_symm (by omega : n ≤ n + 1), show n + 1 - n = 1 by omega,
    Nat.choose_one_right] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1) (by linarith)

/-- Boundary evaluation `3 * parityChooseSum (2 * n + 1) (n - 1) 0 = 2 * (2 * n + 1) * (n + 1) * n`
for `1 ≤ n`. -/
theorem three_mul_parityChooseSum_two_mul_add_one_pred_zero {n : ℕ} (hn : 1 ≤ n) :
    3 * parityChooseSum (2 * n + 1) (n - 1) 0 = 2 * (2 * n + 1) * (n + 1) * n := by
  have h := mul_parityChooseSum_zero_eq (2 * n + 1) (n - 1) (by omega)
  rw [show 2 * n + 1 - (n - 1) = n + 2 by omega, show 2 * n + 1 - 1 - 2 * (n - 1) = 2 by omega,
    ← Nat.choose_symm (by omega : n - 1 ≤ n + 2), show n + 2 - (n - 1) = 3 by omega] at h
  have hdesc : (n + 2).choose 3 * 6 = (n + 2) * (n + 1) * n := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
      Nat.add_sub_cancel, Nat.sub_zero, Nat.succ_eq_add_one,
      show n + 2 - 1 = n + 1 by omega] at hd; linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 2) <| by
    rw [show (n + 2) * (3 * parityChooseSum (2 * n + 1) (n - 1) 0) =
        3 * ((n + 2) * parityChooseSum (2 * n + 1) (n - 1) 0) by ring, h,
      show 3 * ((2 * n + 1) * 2 ^ 2 * (n + 2).choose 3) =
        2 * (2 * n + 1) * ((n + 2).choose 3 * 6) by ring, hdesc]; ring

/-- Boundary evaluation `parityChooseSum (2 * n) n 1 = 0`. -/
theorem parityChooseSum_two_mul_self_one (n : ℕ) : parityChooseSum (2 * n) n 1 = 0 :=
  parityChooseSum_eq_zero_of_lt (by omega)

/-- Boundary evaluation `parityChooseSum (2 * n) (n - 1) 1 = 2 * n` for `1 ≤ n`. -/
theorem parityChooseSum_two_mul_pred_one {n : ℕ} (hn : 1 ≤ n) :
    parityChooseSum (2 * n) (n - 1) 1 = 2 * n := by
  rw [parityChooseSum_one_eq (2 * n) (n - 1) (by omega),
    show 2 * n - 1 - 2 * (n - 1) = 1 by omega, show 2 * n - 1 - (n - 1) = n by omega,
    pow_one, ← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
    Nat.choose_one_right]

/-- Boundary evaluation `parityChooseSum (2 * n + 1) n 1 = 1`. -/
theorem parityChooseSum_two_mul_add_one_self_one (n : ℕ) :
    parityChooseSum (2 * n + 1) n 1 = 1 := by
  rw [parityChooseSum_one_eq (2 * n + 1) n (by omega),
    show 2 * n + 1 - 1 - 2 * n = 0 by omega, show 2 * n + 1 - 1 - n = n by omega,
    pow_zero, Nat.choose_self, mul_one]

/-- Boundary evaluation `parityChooseSum (2 * n + 1) (n - 1) 1 = 2 * n * (n + 1)` for `1 ≤ n`. -/
theorem parityChooseSum_two_mul_add_one_pred_one {n : ℕ} (hn : 1 ≤ n) :
    parityChooseSum (2 * n + 1) (n - 1) 1 = 2 * n * (n + 1) := by
  rw [parityChooseSum_one_eq (2 * n + 1) (n - 1) (by omega),
    show 2 * n + 1 - 1 - 2 * (n - 1) = 2 by omega, show 2 * n + 1 - 1 - (n - 1) = n + 1 by omega,
    ← Nat.choose_symm (by omega : n - 1 ≤ n + 1), show n + 1 - (n - 1) = 2 by omega,
    Nat.choose_two_right, Nat.add_sub_cancel]
  have hdiv : (n + 1) * n / 2 * 2 = (n + 1) * n :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
  rw [show 2 ^ 2 * ((n + 1) * n / 2) = 2 * ((n + 1) * n / 2 * 2) by ring, hdiv]; ring

/-- **Sun--Davis dyadic valuation theorem**: for all `m, l : ℕ` and `b ≤ 1`,
`2 ^ ((m.factorial).factorization 2 - l) ∣ l.factorial * parityChooseSum m l b`. -/
theorem two_pow_sub_dvd_factorial_mul_parityChooseSum (m l b : ℕ) (hb : b ≤ 1) :
    2 ^ ((m.factorial).factorization 2 - l) ∣ l.factorial * parityChooseSum m l b := by
  by_cases hlt : m < 2 * l + b
  · rw [parityChooseSum_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
  have hle : 2 * l + b ≤ m := by omega
  have hleg_m := factorization_factorial_two_add_popcount m
  have hleg_l := factorization_factorial_two_add_popcount l
  interval_cases b
  · rcases eq_or_lt_of_le hle with rfl | hgt
    · rw [add_zero, parityChooseSum_two_mul_self_zero, mul_one]
      rw [add_zero, popcount_two_mul] at hleg_m
      rw [show ((2 * l).factorial).factorization 2 - l = (l.factorial).factorization 2 by omega]
      exact Nat.ordProj_dvd l.factorial 2
    · have hclosed := mul_parityChooseSum_zero_eq m l (by omega)
      have hch_pos : 0 < (m - l).choose l := Nat.choose_pos (by omega)
      have hp_ne : parityChooseSum m l 0 ≠ 0 := fun hp0 ↦ by
        rw [hp0, mul_zero] at hclosed
        exact (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) hch_pos).ne hclosed
      have hprod_ne : l.factorial * parityChooseSum m l 0 ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero l) hp_ne
      rw [Nat.prime_two.pow_dvd_iff_le_factorization hprod_ne]
      have hfac := congrArg (fun x ↦ x.factorization 2)
        (show (m - l) * (l.factorial * parityChooseSum m l 0) =
            m * 2 ^ (m - 1 - 2 * l) * l.factorial * (m - l).choose l by
          rw [← mul_left_comm, hclosed]; ring)
      rw [Nat.factorization_mul (by omega) hprod_ne,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by omega) (by positivity))
          (Nat.factorial_ne_zero l)) (by omega),
        Nat.factorization_mul (mul_ne_zero (by omega) (by positivity)) (Nat.factorial_ne_zero l),
        Nat.factorization_mul (by omega : m ≠ 0) (by positivity),
        Nat.Prime.factorization_pow Nat.prime_two] at hfac
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hfac
      have hkum := factorization_two_choose_add_popcount (m := m - l) (k := l) (by omega)
      have hpred_m := popcount_sub_one_add_one (by omega : m ≠ 0)
      have hpred_ml := popcount_sub_one_add_one (by omega : m - l ≠ 0)
      have hsubadd := popcount_add_le (m - 1) (m - 2 * l)
      rw [show (m - 1) + (m - 2 * l) = 2 * (m - l - 1) + 1 by omega,
        popcount_two_mul_add_one] at hsubadd
      rw [show m - l - l = m - 2 * l by omega] at hkum; omega
  · have hclosed := parityChooseSum_one_eq m l hle
    have hch_pos : 0 < (m - 1 - l).choose l := Nat.choose_pos (by omega)
    have hprod_ne : l.factorial * parityChooseSum m l 1 ≠ 0 := by
      rw [hclosed]
      exact mul_ne_zero (Nat.factorial_ne_zero l) (mul_ne_zero (by positivity) (by omega))
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hprod_ne, hclosed,
      Nat.factorization_mul (Nat.factorial_ne_zero l) (mul_ne_zero (by positivity) (by omega)),
      Nat.factorization_mul (by positivity) (by omega), Nat.Prime.factorization_pow Nat.prime_two]
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    have hkum := factorization_two_choose_add_popcount (m := m - 1 - l) (k := l) (by omega)
    have hsubadd := popcount_add_le m (m - 1 - 2 * l)
    rw [show m + (m - 1 - 2 * l) = 2 * (m - 1 - l) + 1 by omega,
      popcount_two_mul_add_one] at hsubadd
    rw [show m - 1 - l - l = m - 1 - 2 * l by omega] at hkum; omega

/-- Expansion of parity-binomial $k$-th power moments in terms of `Nat.parityChooseSum` and
Stirling numbers of the second kind. -/
theorem sum_choose_parity_mul_pow_eq_sum_parityChooseSum (m b k : ℕ) :
    ∑ i ∈ Finset.range (m + 1), m.choose (2 * i + b) * i ^ k =
      ∑ l ∈ Finset.range (k + 1), parityChooseSum m l b * l.factorial * k.stirlingSecond l := by
  calc ∑ i ∈ Finset.range (m + 1), m.choose (2 * i + b) * i ^ k
      = ∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (k + 1),
          (m.choose (2 * i + b) * i.choose l) * (l.factorial * k.stirlingSecond l) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ = ∑ l ∈ Finset.range (k + 1), parityChooseSum m l b * l.factorial * k.stirlingSecond l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, ← parityChooseSum_def]; ring

/-- **Davis--Sun divisibility theorem**: for all `m, k : ℕ` and `b ≤ 1`,
`2 ^ ((m / 2).factorial.factorization 2)` divides
`∑ i ∈ Finset.range (m + 1), m.choose (2 * i + b) * i ^ k`. -/
theorem two_pow_factorization_half_factorial_dvd_sum_choose_parity (m b k : ℕ) (hb : b ≤ 1) :
    2 ^ ((m / 2).factorial.factorization 2) ∣
      ∑ i ∈ Finset.range (m + 1), m.choose (2 * i + b) * i ^ k := by
  rw [sum_choose_parity_mul_pow_eq_sum_parityChooseSum]
  refine Finset.dvd_sum fun l _ ↦ ?_
  by_cases hl : l ≤ m / 2
  · have hleg_m := factorization_factorial_two_add_popcount m
    have hleg_h := factorization_factorial_two_add_popcount (m / 2)
    have hpop : m.popcount = (m / 2).popcount + m % 2 := by
      have hdiv : m = m / 2 * 2 ^ 1 + m % 2 := by omega
      have hblk := popcount_add_of_lt_two_pow (a := m / 2) (b := m % 2) (t := 1) (by omega)
      rw [← hdiv] at hblk
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hblk, hm]
    have hd2 := two_pow_sub_dvd_factorial_mul_parityChooseSum m l b hb
    rw [mul_comm l.factorial] at hd2
    exact (Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_of_dvd_left hd2 _)
  · rw [parityChooseSum_eq_zero_of_lt (by omega : m < 2 * l + b), zero_mul, zero_mul]
    exact dvd_zero _

end Nat

/-! ### Gould--Jensen alternating binomial convolution -/

namespace Ring

private lemma int_const_of_add_one {f : ℤ → ℤ} (hf : ∀ x, f (x + 1) = f x) (x y : ℤ) :
    f x = f y := by
  have h0 : ∀ z : ℤ, f z = f 0 := fun z ↦ by
    induction z using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hf, ih]
    | pred n ih => rw [← hf (-(n : ℤ) - 1), sub_add_cancel, ih]
  rw [h0 x, h0 y]

private lemma sum_alt_choose_diff (c : ℤ) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 2), (-1 : ℤ) ^ j * Ring.choose (c + 1 - j) (d + 1 - j)) -
      (∑ j ∈ Finset.range (d + 2), (-1 : ℤ) ^ j * Ring.choose (c - j) (d + 1 - j)) =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * Ring.choose (c - j) (d - j) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, Nat.sub_self,
    Ring.choose_zero_right, Ring.choose_zero_right, sub_self, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show d + 1 - j = (d - j) + 1 by omega, show c + 1 - j = (c - j) + 1 by ring,
    Ring.choose_succ_succ]; ring

/-- **Gould--Jensen alternating binomial convolution**: for all `A, B : ℤ` and `D : ℕ`,
$\sum_{j=0}^{D} \binom{j + B}{D - j} \binom{A - j}{j}
= \sum_{j=0}^{D} (-1)^j \binom{A + B - j}{D - j}$. -/
theorem sum_choose_mul_choose_eq_alternating_sum (A B : ℤ) (D : ℕ) :
    ∑ j ∈ Finset.range (D + 1), Ring.choose ((j : ℤ) + B) (D - j) * Ring.choose (A - j) j =
      ∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ j * Ring.choose (A + B - j) (D - j) := by
  let F : ℕ → ℤ → ℤ → ℤ := fun d a b ↦
    (∑ j ∈ Finset.range (d + 1), Ring.choose ((j : ℤ) + b) (d - j) * Ring.choose (a - j) j) -
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * Ring.choose (a + b - j) (d - j)
  suffices hF : ∀ d a b, F d a b = 0 from sub_eq_zero.mp (hF D A B)
  intro d; induction d with
  | zero => intro a b; simp [F]
  | succ d ih =>
    have hshiftB : ∀ a b, F (d + 1) a (b + 1) = F (d + 1) a b := fun a b ↦ by
      have hL : (∑ j ∈ Finset.range (d + 2),
            Ring.choose ((j : ℤ) + (b + 1)) (d + 1 - j) * Ring.choose (a - j) j) -
          (∑ j ∈ Finset.range (d + 2),
            Ring.choose ((j : ℤ) + b) (d + 1 - j) * Ring.choose (a - j) j) =
          ∑ j ∈ Finset.range (d + 1),
            Ring.choose ((j : ℤ) + b) (d - j) * Ring.choose (a - j) j := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, Nat.sub_self,
          Ring.choose_zero_right, Ring.choose_zero_right, sub_self, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show d + 1 - j = (d - j) + 1 by omega, show (j : ℤ) + (b + 1) = (j + b) + 1 by ring,
          Ring.choose_succ_succ]; ring
      have hR := sum_alt_choose_diff (a + b) d
      have hdiff : F (d + 1) a (b + 1) - F (d + 1) a b = F d a b := by
        simp only [F, show a + (b + 1) = a + b + 1 by ring]; linarith
      linarith [ih a b]
    have hshiftA : ∀ a b, F (d + 1) (a + 1) b = F (d + 1) a b := fun a b ↦ by
      have hL : (∑ j ∈ Finset.range (d + 2),
            Ring.choose ((j : ℤ) + b) (d + 1 - j) * Ring.choose (a + 1 - j) j) -
          (∑ j ∈ Finset.range (d + 2),
            Ring.choose ((j : ℤ) + b) (d + 1 - j) * Ring.choose (a - j) j) =
          ∑ i ∈ Finset.range (d + 1),
            Ring.choose ((i : ℤ) + (b + 1)) (d - i) * Ring.choose (a - 1 - i) i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Ring.choose_zero_right,
          Ring.choose_zero_right, sub_self, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show d + 1 - (i + 1) = d - i by omega,
          show ((i + 1 : ℕ) : ℤ) + b = (i : ℤ) + (b + 1) by push_cast; ring,
          show a + 1 - ((i + 1 : ℕ) : ℤ) = (a - ((i + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
          Ring.choose_succ_succ,
          show a - ((i + 1 : ℕ) : ℤ) = a - 1 - (i : ℤ) by push_cast; ring]; ring
      have hR := sum_alt_choose_diff (a + b) d
      have hdiff : F (d + 1) (a + 1) b - F (d + 1) a b = F d (a - 1) (b + 1) := by
        simp only [F, show a + 1 + b = a + b + 1 by ring, show a - 1 + (b + 1) = a + b by ring]
        linarith
      linarith [ih (a - 1) (b + 1)]
    have hbase : F (d + 1) (d : ℤ) 0 = 0 := by
      have hneg1 : Ring.choose (-1 : ℤ) (d + 1) = (-1 : ℤ) ^ (d + 1) := by
        have h := Ring.choose_neg (1 : ℤ) (d + 1)
        rw [show (1 : ℤ) + ((d + 1 : ℕ) : ℤ) - 1 = ((d + 1 : ℕ) : ℤ) by ring, Ring.choose_natCast,
          Nat.choose_self, Nat.cast_one, Int.negOnePow_def, Units.smul_def, zsmul_eq_mul,
          mul_one] at h; exact h
      simp only [F]
      conv_lhs => enter [1]; rw [Finset.sum_range_succ]
      conv_lhs => enter [2]; rw [Finset.sum_range_succ]
      have hL0 : ∑ j ∈ Finset.range (d + 1),
            Ring.choose ((j : ℤ) + 0) (d + 1 - j) * Ring.choose ((d : ℤ) - j) j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [add_zero, Ring.choose_natCast, show (d : ℤ) - (j : ℤ) = ((d - j : ℕ) : ℤ) by omega,
            Ring.choose_natCast]
          by_cases hcmp : j < d + 1 - j
          · rw [Nat.choose_eq_zero_of_lt hcmp, Nat.cast_zero, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt (by omega : d - j < j), Nat.cast_zero, mul_zero]
      have hR0 : ∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ j * Ring.choose ((d : ℤ) + 0 - j) (d + 1 - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [add_zero, show (d : ℤ) - (j : ℤ) = ((d - j : ℕ) : ℤ) by omega, Ring.choose_natCast,
            Nat.choose_eq_zero_of_lt (by omega : d - j < d + 1 - j), Nat.cast_zero, mul_zero]
      rw [hL0, hR0, zero_add, zero_add, Nat.sub_self, Ring.choose_zero_right,
        Ring.choose_zero_right, one_mul, mul_one,
        show (d : ℤ) - ((d + 1 : ℕ) : ℤ) = (-1 : ℤ) by push_cast; ring, hneg1, sub_self]
    intro a b
    rw [int_const_of_add_one (f := fun x ↦ F (d + 1) a x) (fun x ↦ hshiftB a x) b 0,
      int_const_of_add_one (f := fun x ↦ F (d + 1) x 0) (fun x ↦ hshiftA x 0) a (d : ℤ), hbase]

end Ring
