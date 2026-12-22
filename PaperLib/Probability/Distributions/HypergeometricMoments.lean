module

public import PaperLib.Probability.Moments.Central
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Moments

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Complementary and Joint Falling-Factorial Moments of Hypergeometric Distributions

This module establishes closed-form identities for complementary cross-moments and joint
falling-factorial moments of the finite-population hypergeometric distribution
`TauCeti.Probability.hypergeometricMeasure`, complementing the marginal falling-factorial moment
theorems in `TauCeti.Probability.Distributions.Hypergeometric.Moments`.

## Main declarations

- `ProbabilityTheory.factorialMoment_id_map_cast_hypergeometricMeasure`: exact formula for
  `ProbabilityTheory.factorialMoment id r` of the real-valued pushforward of
  `TauCeti.Probability.hypergeometricMeasure N K n`.
- `ProbabilityTheory.integral_mul_sub_hypergeometricMeasure_of_two_le`: exact complementary
  cross-moment
  `∫ k, (k : ℝ) * ((n : ℝ) - (k : ℝ)) ∂(TauCeti.Probability.hypergeometricMeasure N K n)`
  under the canonical non-degeneracy condition `2 ≤ N`.
- `ProbabilityTheory.integral_mul_sub_hypergeometricMeasure`: specialization of
  `integral_mul_sub_hypergeometricMeasure_of_two_le` for `2 ≤ n ≤ N`.
- `ProbabilityTheory.sum_descFactorial_mul_sub_choose`: Vandermonde-type summation identity
  weighted by `(k)_a (n - k)_b`.
- `ProbabilityTheory.integral_descFactorial_mul_sub_hypergeometricMeasure`: exact expectation of
  `(k.descFactorial a : ℝ) * ((n - k).descFactorial b : ℝ)` under
  `TauCeti.Probability.hypergeometricMeasure N K n`.

## References

* Lucija Nora Farkaš, Sebastian Morel Balbi, Hrvoje Štefančić, István Zoltán Kiss, Vinko Zlatić,
  *Variance of the $SIS$ Epidemic on Networks: A Diffusion Approximation*, arXiv:2607.03300
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open scoped ENNReal Nat
open MeasureTheory TauCeti.Probability

/-- Exact `r`-th falling-factorial moment of the real-valued pushforward of
`TauCeti.Probability.hypergeometricMeasure N K n`. When `r > N`, both sides vanish (with the
right-hand side using Lean's convention `0 / 0 = 0` in `ℝ`). -/
theorem factorialMoment_id_map_cast_hypergeometricMeasure {N K n r : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) :
    factorialMoment id r ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) =
      ((K.descFactorial r : ℝ) * (n.descFactorial r : ℝ)) / (N.descFactorial r : ℝ) := by
  have h_eq :
      factorialMoment id r ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) =
        factorialMoment (fun k : ℕ ↦ (k : ℝ)) r (hypergeometricMeasure N K n) := by
    simp only [factorialMoment_def, id_eq]
    rw [integral_map Measurable.of_discrete.aemeasurable
      (by fun_prop : Continuous (fun x : ℝ ↦ (descPochhammer ℝ r).eval x)).aestronglyMeasurable]
  rw [h_eq, factorialMoment_natCast,
    TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hK hn r]
  ring

/-- Exact complementary cross-moment `∫ k, k * (n - k) ∂hypergeometricMeasure N K n` for
`K ≤ N`, `n ≤ N`, and `2 ≤ N`. -/
theorem integral_mul_sub_hypergeometricMeasure_of_two_le {N K n : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) (hN2 : 2 ≤ N) :
    ∫ k, (k : ℝ) * ((n : ℝ) - (k : ℝ)) ∂hypergeometricMeasure N K n =
      ((K : ℝ) * ((N - K : ℕ) : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ)) /
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [integral_hypergeometricMeasure _ hK]
    simp
  have h1 := TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hK hn 1
  have h2 := TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hK hn 2
  have h_decomp : (fun k : ℕ ↦ (k : ℝ) * ((n : ℝ) - (k : ℝ))) =
      fun k : ℕ ↦ ((n - 1 : ℕ) : ℝ) * (k.descFactorial 1 : ℝ) - (k.descFactorial 2 : ℝ) := by
    ext k
    have hk2 : k.descFactorial 2 = k * (k - 1) := by
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    rw [Nat.descFactorial_one, hk2]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [Nat.cast_mul, hk1, hn1]
      ring
  rw [h_decomp, integral_sub
    ((integrable_hypergeometricMeasure _ N K n).const_mul _)
    (integrable_hypergeometricMeasure _ N K n),
    integral_const_mul, h1, h2]
  have hN1_nat : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hn1_nat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hNK_nat : ((N - K : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) := Nat.cast_sub hK
  have hN_desc1 : (N.descFactorial 1 : ℝ) = (N : ℝ) := by simp
  have hn_desc1 : (n.descFactorial 1 : ℝ) = (n : ℝ) := by simp
  have hK_desc1 : (K.descFactorial 1 : ℝ) = (K : ℝ) := by simp
  have hN_desc2 : (N.descFactorial 2 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    simp [Nat.descFactorial_succ, Nat.mul_comm]
  have hn_desc2 : (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    simp [Nat.descFactorial_succ, Nat.mul_comm]
  have hK_desc2 : (K.descFactorial 2 : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
    rcases eq_or_ne K 0 with rfl | hK0
    · simp [Nat.descFactorial_succ]
    · have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      simp [Nat.descFactorial_succ, Nat.mul_comm, hK1]
  rw [hN_desc1, hn_desc1, hK_desc1, hN_desc2, hn_desc2, hK_desc2]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hN1_nat] at hN1_ne ⊢
  rw [hn1_nat, hNK_nat]
  field_simp [hN_ne, hN1_ne]
  ring

/-- Exact complementary cross-moment `∫ k, k * (n - k) ∂hypergeometricMeasure N K n` for
`2 ≤ n ≤ N` and `K ≤ N`. -/
theorem integral_mul_sub_hypergeometricMeasure {N K n : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) (hn2 : 2 ≤ n) :
    ∫ k, (k : ℝ) * ((n : ℝ) - (k : ℝ)) ∂hypergeometricMeasure N K n =
      ((K : ℝ) * ((N - K : ℕ) : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ)) /
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) :=
  integral_mul_sub_hypergeometricMeasure_of_two_le hK hn (le_trans hn2 hn)

/-- Vandermonde convolution weighted by the joint falling factorial `(k)_a * (n - k)_b`: for
`K ≤ N`, `n ≤ N`, and `a + b ≤ n`,
`∑ k ∈ Finset.range (n + 1), K.choose k * (N - K).choose (n - k) * (k)_a (n - k)_b`
equals `K.descFactorial a * (N - K).descFactorial b * (N - a - b).choose (n - a - b)`. -/
theorem sum_descFactorial_mul_sub_choose {N K n a b : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) (hab : a + b ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        K.choose k * (N - K).choose (n - k) *
          (k.descFactorial a * (n - k).descFactorial b) =
      K.descFactorial a * (N - K).descFactorial b *
        (N - a - b).choose (n - a - b) := by
  by_cases haK : a ≤ K ∧ b ≤ N - K
  · rcases haK with ⟨haK, hbNK⟩
    have hsplit1 :
        ∑ k ∈ Finset.range (n + 1),
            K.choose k * (N - K).choose (n - k) *
              (k.descFactorial a * (n - k).descFactorial b) =
          ∑ j ∈ Finset.range (n - a + 1),
            K.choose (a + j) * (N - K).choose (n - (a + j)) *
              ((a + j).descFactorial a * (n - (a + j)).descFactorial b) := by
      have hlen : n + 1 = a + (n - a + 1) := by omega
      rw [hlen, Finset.sum_range_add]
      have hzero :
          ∑ k ∈ Finset.range a,
              K.choose k * (N - K).choose (n - k) *
                (k.descFactorial a * (n - k).descFactorial b) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk, zero_mul, mul_zero]
      rw [hzero, zero_add]
    have hsplit2 :
        ∑ j ∈ Finset.range (n - a + 1),
            K.choose (a + j) * (N - K).choose (n - (a + j)) *
              ((a + j).descFactorial a * (n - (a + j)).descFactorial b) =
          ∑ j ∈ Finset.range (n - a - b + 1),
            K.choose (a + j) * (N - K).choose (n - (a + j)) *
              ((a + j).descFactorial a * (n - (a + j)).descFactorial b) := by
      have hab' : b ≤ n - a := by omega
      have hlen : n - a + 1 = (n - a - b + 1) + b := by omega
      rw [hlen, Finset.sum_range_add]
      have hzero :
          ∑ i ∈ Finset.range b,
              K.choose (a + (n - a - b + 1 + i)) * (N - K).choose (n - (a + (n - a - b + 1 + i))) *
                ((a + (n - a - b + 1 + i)).descFactorial a *
                  (n - (a + (n - a - b + 1 + i))).descFactorial b) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hib : i < b := Finset.mem_range.mp hi
        have hlt : n - (a + (n - a - b + 1 + i)) < b := by
          rw [← Nat.sub_sub]; omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, mul_zero, mul_zero]
      rw [hzero, add_zero]
    rw [hsplit1, hsplit2]
    have hterm :
        ∑ j ∈ Finset.range (n - a - b + 1),
            K.choose (a + j) * (N - K).choose (n - (a + j)) *
              ((a + j).descFactorial a * (n - (a + j)).descFactorial b) =
          K.descFactorial a * (N - K).descFactorial b *
            ∑ j ∈ Finset.range (n - a - b + 1),
              (K - a).choose j * ((N - a - b) - (K - a)).choose ((n - a - b) - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub1 : a + j - a = j := by omega
      have hsub2 : n - (a + j) - b = (n - a - b) - j := by omega
      have hsub3 : (N - K) - b = (N - a - b) - (K - a) := by omega
      have h_abs1 : K.choose (a + j) * (a + j).descFactorial a =
          K.descFactorial a * (K - a).choose j := by
        have h := Nat.descFactorial_mul_choose (m := a) (i := a + j) (by omega) K
        rw [hsub1] at h
        linarith
      have h_abs2 : (N - K).choose (n - (a + j)) * (n - (a + j)).descFactorial b =
          (N - K).descFactorial b * ((N - a - b) - (K - a)).choose ((n - a - b) - j) := by
        have h := Nat.descFactorial_mul_choose (m := b) (i := n - (a + j)) (by omega) (N - K)
        rw [hsub2, hsub3] at h
        linarith
      calc
        K.choose (a + j) * (N - K).choose (n - (a + j)) *
            ((a + j).descFactorial a * (n - (a + j)).descFactorial b)
            = (K.choose (a + j) * (a + j).descFactorial a) *
                ((N - K).choose (n - (a + j)) * (n - (a + j)).descFactorial b) := by
          ring
        _ = (K.descFactorial a * (K - a).choose j) *
              ((N - K).descFactorial b * ((N - a - b) - (K - a)).choose ((n - a - b) - j)) := by
          rw [h_abs1, h_abs2]
        _ = K.descFactorial a * (N - K).descFactorial b *
              ((K - a).choose j * ((N - a - b) - (K - a)).choose ((n - a - b) - j)) := by
          ring
    rw [hterm]
    congr 1
    have hvand := Nat.add_choose_eq (K - a) ((N - a - b) - (K - a)) (n - a - b)
    have hsum_top : (K - a) + ((N - a - b) - (K - a)) = N - a - b := by omega
    rw [hsum_top, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvand
    exact hvand.symm
  · have hor : K < a ∨ N - K < b := by omega
    rcases hor with haK | hbNK
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr haK, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hka : k < a
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hka, zero_mul, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : K < k), zero_mul, zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hbNK, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hnkb : n - k < b
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnkb, mul_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : N - K < n - k), mul_zero, zero_mul]

/-- Exact joint falling-factorial moment
`∫ k, (k.descFactorial a : ℝ) * ((n - k).descFactorial b : ℝ) ∂hypergeometricMeasure N K n`
for `K ≤ N`, `n ≤ N`, and `a + b ≤ n`. -/
theorem integral_descFactorial_mul_sub_hypergeometricMeasure {N K n a b : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) (hab : a + b ≤ n) :
    ∫ k, (k.descFactorial a : ℝ) * ((n - k).descFactorial b : ℝ)
        ∂hypergeometricMeasure N K n =
      ((K.descFactorial a : ℝ) * ((N - K).descFactorial b : ℝ) *
        (n.descFactorial (a + b) : ℝ)) / (N.descFactorial (a + b) : ℝ) := by
  rw [integral_hypergeometricMeasure _ hK]
  simp only [smul_eq_mul]
  have hterm :
      ∑ k ∈ Finset.range (n + 1),
          (hypergeometricWeight N K n k).toReal *
            ((k.descFactorial a : ℝ) * ((n - k).descFactorial b : ℝ)) =
        (∑ k ∈ Finset.range (n + 1),
            ((K.choose k * (N - K).choose (n - k) *
              (k.descFactorial a * (n - k).descFactorial b) : ℕ) : ℝ)) /
          (N.choose n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hkn : k ≤ n := by omega
    rw [hypergeometricWeight_of_le hkn]
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    ring
  rw [hterm]
  have hsum := sum_descFactorial_mul_sub_choose hK hn hab
  have hsum_real :
      (∑ k ∈ Finset.range (n + 1),
          ((K.choose k * (N - K).choose (n - k) *
            (k.descFactorial a * (n - k).descFactorial b) : ℕ) : ℝ)) =
        (K.descFactorial a : ℝ) * ((N - K).descFactorial b : ℝ) *
          ((N - a - b).choose (n - a - b) : ℝ) := by
    exact_mod_cast hsum
  rw [hsum_real]
  have hchoose_rel : (N.choose n : ℝ) * (n.descFactorial (a + b) : ℝ) =
      (N.descFactorial (a + b) : ℝ) * ((N - a - b).choose (n - a - b) : ℝ) := by
    have hnat : n.descFactorial (a + b) * N.choose n =
        N.descFactorial (a + b) * (N - (a + b)).choose (n - (a + b)) :=
      Nat.descFactorial_mul_choose hab N
    rw [← Nat.sub_sub, ← Nat.sub_sub] at hnat
    have hcast : (n.descFactorial (a + b) : ℝ) * (N.choose n : ℝ) =
        (N.descFactorial (a + b) : ℝ) * ((N - a - b).choose (n - a - b) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hNn_pos : (0 : ℝ) < (N.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hNab_pos : (0 : ℝ) < (N.descFactorial (a + b) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (le_trans hab hn))
  rw [div_eq_div_iff hNn_pos.ne' hNab_pos.ne']
  calc
    (K.descFactorial a : ℝ) * ((N - K).descFactorial b : ℝ) *
        ((N - a - b).choose (n - a - b) : ℝ) * (N.descFactorial (a + b) : ℝ)
        = (K.descFactorial a : ℝ) * ((N - K).descFactorial b : ℝ) *
            ((N.descFactorial (a + b) : ℝ) * ((N - a - b).choose (n - a - b) : ℝ)) := by
      ring
    _ = (K.descFactorial a : ℝ) * ((N - K).descFactorial b : ℝ) *
          ((N.choose n : ℝ) * (n.descFactorial (a + b) : ℝ)) := by
      rw [hchoose_rel]
    _ = (K.descFactorial a : ℝ) * ((N - K).descFactorial b : ℝ) *
          (n.descFactorial (a + b) : ℝ) * (N.choose n : ℝ) := by
      ring

end ProbabilityTheory
