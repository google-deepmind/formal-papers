module

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Stirling Chu--Vandermonde Convolutions and Harmonic Column Identities

This module establishes the Chu--Vandermonde binomial convolutions for signed and unsigned Stirling
numbers of the first kind and Stirling numbers of the second kind (along with their support-trimmed
interval and subtracted-parameter specializations), together with exact rational closed forms for
the second and third columns of unsigned and signed Stirling numbers of the first kind in terms of
harmonic numbers `harmonic`.

## Main declarations

- `Nat.sum_choose_mul_signedStirlingFirst`, `Nat.sum_choose_mul_stirlingFirst`,
  `Nat.sum_choose_mul_stirlingSecond`: full-range binomial Chu--Vandermonde convolutions for
  `Nat.signedStirlingFirst`, `Nat.stirlingFirst`, and `Nat.stirlingSecond`.
- `Nat.sum_Icc_choose_mul_stirlingFirst`, `Nat.sum_Icc_choose_mul_stirlingFirst_sub`,
  `Nat.sum_Icc_choose_mul_stirlingSecond`, `Nat.sum_Icc_choose_mul_stirlingSecond_sub`:
  support-restricted `Finset.Icc` and subtracted-parameter Stirling Chu--Vandermonde convolutions.
- `Nat.stirlingFirst_succ_two_eq_factorial_mul_harmonic`,
  `Nat.stirlingFirst_succ_two_eq_factorial_mul_sum_Icc`,
  `Nat.stirlingFirst_two_eq_factorial_mul_harmonic`,
  `Nat.signedStirlingFirst_succ_two_eq_factorial_mul_harmonic`,
  `Nat.stirlingFirst_succ_two_add_one`, `Nat.two_mul_stirlingFirst_two_add_one`,
  `Nat.stirlingFirst_succ_three_eq_factorial_mul_harmonic_sq_sub`: second- and third-column closed
  forms via `harmonic` (using `harmonic_eq_sum_Icc` from
  `Mathlib.NumberTheory.Harmonic.Bounds`).
- `Nat.stirlingFirst_four_two_witness`, `Nat.sum_stirlingFirst_choose_sharpness`: concrete
  evaluation witness at $(4, 2)$ and counterexample showing the necessity of the binomial weight
  `n.choose i` in the Stirling Chu--Vandermonde convolution.

## References

* Shuzhen Lv, Philip B. Zhang, *Joint equidistributions of mesh patterns 123 and 321 with
  symmetric and minus-antipodal shadings*, arXiv:2501.00357 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Finset

namespace Nat

/-! ### Binomial Chu--Vandermonde convolutions for Stirling numbers -/

section ChuVandermonde

private lemma factorial_mul_div_factorial_mul_div_factorial {n i : ℕ} (hi : i ≤ n) (x y : ℚ) :
    (n.factorial : ℚ) * ((x / (i.factorial : ℚ)) * (y / ((n - i).factorial : ℚ))) =
      (n.choose i : ℚ) * x * y := by
  have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  rw [← hch]
  field_simp [hi0, hni0]

/-- Signed Stirling Chu--Vandermonde convolution: for all $n, a, b \in \mathbb{N}$,
$\sum_{i=0}^{n} \binom{n}{i}\, s(i, a)\, s(n - i, b) = \binom{a + b}{a}\, s(n, a + b)$. -/
theorem sum_choose_mul_signedStirlingFirst (n a b : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℤ) * Nat.signedStirlingFirst i a * Nat.signedStirlingFirst (n - i) b =
    ((a + b).choose a : ℤ) * Nat.signedStirlingFirst n (a + b) := by
  have hmul := congrArg (fun f : PowerSeries ℚ ↦ (n.factorial : ℚ) * PowerSeries.coeff n f)
    (PowerSeries.stirlingFirstPow_mul (R := ℚ) a b)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.stirlingFirstPow ℚ a) *
      PowerSeries.coeff j (PowerSeries.stirlingFirstPow ℚ b)) n] at hmul
  simp only [PowerSeries.coeff_stirlingFirstPow, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_smul, smul_eq_mul, Finset.mul_sum] at hmul
  have hlhs :
      ∑ i ∈ Finset.range (n + 1),
        (n.factorial : ℚ) *
          ((Nat.signedStirlingFirst i a : ℚ) / (i.factorial : ℚ) *
            ((Nat.signedStirlingFirst (n - i) b : ℚ) / ((n - i).factorial : ℚ))) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℚ) * (Nat.signedStirlingFirst i a : ℚ) *
          (Nat.signedStirlingFirst (n - i) b : ℚ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact factorial_mul_div_factorial_mul_div_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _ _
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrhs :
      (n.factorial : ℚ) *
        (((a + b).choose a : ℚ) * ((Nat.signedStirlingFirst n (a + b) : ℚ) / (n.factorial : ℚ))) =
      ((a + b).choose a : ℚ) * (Nat.signedStirlingFirst n (a + b) : ℚ) := by
    field_simp [hn0]
  rw [hlhs, hrhs] at hmul
  exact_mod_cast hmul

private lemma signedStirlingFirst_mul_eq {n a b i : ℕ} (hi : i ≤ n) :
    Nat.signedStirlingFirst i a * Nat.signedStirlingFirst (n - i) b =
      (-1 : ℤ) ^ (n - (a + b)) *
        ((Nat.stirlingFirst i a * Nat.stirlingFirst (n - i) b : ℕ) : ℤ) := by
  by_cases ha : i < a
  · rw [Nat.signedStirlingFirst_eq_zero_of_lt ha, Nat.stirlingFirst_eq_zero_of_lt ha]
    simp
  · by_cases hb : n - i < b
    · rw [Nat.signedStirlingFirst_eq_zero_of_lt hb, Nat.stirlingFirst_eq_zero_of_lt hb]
      simp
    · have hexp : (i - a) + (n - i - b) = n - (a + b) := by omega
      rw [Nat.signedStirlingFirst_def, Nat.signedStirlingFirst_def, ← hexp, pow_add]
      push_cast
      ring

/-- Unsigned Stirling Chu--Vandermonde convolution: for all $n, a, b \in \mathbb{N}$,
$\sum_{i=0}^{n} \binom{n}{i} \genfrac{[}{]}{0pt}{}{i}{a} \genfrac{[}{]}{0pt}{}{n - i}{b}
= \binom{a + b}{a} \genfrac{[}{]}{0pt}{}{n}{a + b}$. -/
theorem sum_choose_mul_stirlingFirst (n a b : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      n.choose i * Nat.stirlingFirst i a * Nat.stirlingFirst (n - i) b =
    (a + b).choose a * Nat.stirlingFirst n (a + b) := by
  have h := congrArg ((-1 : ℤ) ^ (n - (a + b)) * ·)
    (sum_choose_mul_signedStirlingFirst n a b)
  rw [Finset.mul_sum] at h
  have hpow (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    simp
  have hlhs :
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - (a + b)) *
          ((n.choose i : ℤ) * Nat.signedStirlingFirst i a *
            Nat.signedStirlingFirst (n - i) b) =
      ∑ i ∈ Finset.range (n + 1),
        ((n.choose i * Nat.stirlingFirst i a * Nat.stirlingFirst (n - i) b : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc (n.choose i : ℤ), signedStirlingFirst_mul_eq hi_le]
    calc
      (-1 : ℤ) ^ (n - (a + b)) *
          ((n.choose i : ℤ) *
            ((-1 : ℤ) ^ (n - (a + b)) *
              ((Nat.stirlingFirst i a * Nat.stirlingFirst (n - i) b : ℕ) : ℤ)))
          = ((-1 : ℤ) ^ (n - (a + b)) * (-1 : ℤ) ^ (n - (a + b))) *
              ((n.choose i * Nat.stirlingFirst i a * Nat.stirlingFirst (n - i) b : ℕ) : ℤ) := by
            push_cast
            ring
      _ = ((n.choose i * Nat.stirlingFirst i a * Nat.stirlingFirst (n - i) b : ℕ) : ℤ) := by
            rw [hpow, one_mul]
  have hrhs :
      (-1 : ℤ) ^ (n - (a + b)) *
        (((a + b).choose a : ℤ) * Nat.signedStirlingFirst n (a + b)) =
      (((a + b).choose a * Nat.stirlingFirst n (a + b) : ℕ) : ℤ) := by
    rw [Nat.signedStirlingFirst_def]
    calc
      (-1 : ℤ) ^ (n - (a + b)) *
          (((a + b).choose a : ℤ) * ((-1 : ℤ) ^ (n - (a + b)) * (Nat.stirlingFirst n (a + b) : ℤ)))
          = ((-1 : ℤ) ^ (n - (a + b)) * (-1 : ℤ) ^ (n - (a + b))) *
              (((a + b).choose a * Nat.stirlingFirst n (a + b) : ℕ) : ℤ) := by
            push_cast
            ring
      _ = (((a + b).choose a * Nat.stirlingFirst n (a + b) : ℕ) : ℤ) := by
            rw [hpow, one_mul]
  rw [hlhs, hrhs] at h
  exact_mod_cast h

/-- Stirling Chu--Vandermonde convolution of the second kind: for all $n, a, b \in \mathbb{N}$,
$\sum_{i=0}^{n} \binom{n}{i} \genfrac{\{}{\}}{0pt}{}{i}{a} \genfrac{\{}{\}}{0pt}{}{n - i}{b}
= \binom{a + b}{a} \genfrac{\{}{\}}{0pt}{}{n}{a + b}$. -/
theorem sum_choose_mul_stirlingSecond (n a b : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      n.choose i * Nat.stirlingSecond i a * Nat.stirlingSecond (n - i) b =
    (a + b).choose a * Nat.stirlingSecond n (a + b) := by
  have hmul := congrArg (fun f : PowerSeries ℚ ↦ (n.factorial : ℚ) * PowerSeries.coeff n f)
    (PowerSeries.stirlingSecondPow_mul (R := ℚ) a b)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.stirlingSecondPow ℚ a) *
      PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℚ b)) n] at hmul
  simp only [PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_smul, smul_eq_mul, Finset.mul_sum] at hmul
  have hlhs :
      ∑ i ∈ Finset.range (n + 1),
        (n.factorial : ℚ) *
          ((Nat.stirlingSecond i a : ℚ) / (i.factorial : ℚ) *
            ((Nat.stirlingSecond (n - i) b : ℚ) / ((n - i).factorial : ℚ))) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℚ) * (Nat.stirlingSecond i a : ℚ) *
          (Nat.stirlingSecond (n - i) b : ℚ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact factorial_mul_div_factorial_mul_div_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _ _
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrhs :
      (n.factorial : ℚ) *
        (((a + b).choose a : ℚ) * ((Nat.stirlingSecond n (a + b) : ℚ) / (n.factorial : ℚ))) =
      ((a + b).choose a : ℚ) * (Nat.stirlingSecond n (a + b) : ℚ) := by
    field_simp [hn0]
  rw [hlhs, hrhs] at hmul
  exact_mod_cast hmul

private lemma sum_Icc_of_sum_range {f : ℕ → ℕ → ℕ}
    (hvan : ∀ {m k : ℕ}, m < k → f m k = 0) {n a b : ℕ} (h : a + b ≤ n) :
    ∑ i ∈ Finset.Icc a (n - b), n.choose i * f i a * f (n - i) b =
      ∑ i ∈ Finset.range (n + 1), n.choose i * f i a * f (n - i) b := by
  have hb : b ≤ n := le_trans le_add_self h
  refine Finset.sum_subset
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega)) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt_a | hgt_nb
  · rw [hvan hlt_a]
    simp
  · have hin : i < n + 1 := Finset.mem_range.mp hi
    have hlt_b : n - i < b := by
      have hsum : n < i + b := (Nat.sub_lt_iff_lt_add hb).mp hgt_nb
      omega
    rw [hvan hlt_b]
    simp

/-- Support-restricted unsigned Stirling Chu--Vandermonde convolution: for $a + b \le n$,
$\sum_{i=a}^{n - b} \binom{n}{i} \genfrac{[}{]}{0pt}{}{i}{a} \genfrac{[}{]}{0pt}{}{n - i}{b}
= \binom{a + b}{a} \genfrac{[}{]}{0pt}{}{n}{a + b}$. -/
theorem sum_Icc_choose_mul_stirlingFirst (n a b : ℕ) (h : a + b ≤ n) :
    ∑ i ∈ Finset.Icc a (n - b),
      n.choose i * Nat.stirlingFirst i a * Nat.stirlingFirst (n - i) b =
    (a + b).choose a * Nat.stirlingFirst n (a + b) := by
  rw [sum_Icc_of_sum_range Nat.stirlingFirst_eq_zero_of_lt h, sum_choose_mul_stirlingFirst]

/-- Subtracted-parameter unsigned Stirling Chu--Vandermonde convolution: for $r \le m \le n$,
$\sum_{i=m-r}^{n-r} \binom{n}{i} \genfrac{[}{]}{0pt}{}{i}{m - r} \genfrac{[}{]}{0pt}{}{n - i}{r}
= \binom{m}{r} \genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem sum_Icc_choose_mul_stirlingFirst_sub (n m r : ℕ) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Finset.Icc (m - r) (n - r),
      n.choose i * Nat.stirlingFirst i (m - r) * Nat.stirlingFirst (n - i) r =
    m.choose r * Nat.stirlingFirst n m := by
  have hsub : m - r + r = m := Nat.sub_add_cancel hrm
  have hle : m - r + r ≤ n := hsub.symm ▸ hmn
  rw [sum_Icc_choose_mul_stirlingFirst n (m - r) r hle, hsub, Nat.choose_symm hrm]

/-- Support-restricted second-kind Stirling Chu--Vandermonde convolution: for $a + b \le n$,
$\sum_{i=a}^{n - b} \binom{n}{i} \genfrac{\{}{\}}{0pt}{}{i}{a} \genfrac{\{}{\}}{0pt}{}{n - i}{b}
= \binom{a + b}{a} \genfrac{\{}{\}}{0pt}{}{n}{a + b}$. -/
theorem sum_Icc_choose_mul_stirlingSecond (n a b : ℕ) (h : a + b ≤ n) :
    ∑ i ∈ Finset.Icc a (n - b),
      n.choose i * Nat.stirlingSecond i a * Nat.stirlingSecond (n - i) b =
    (a + b).choose a * Nat.stirlingSecond n (a + b) := by
  rw [sum_Icc_of_sum_range Nat.stirlingSecond_eq_zero_of_lt h, sum_choose_mul_stirlingSecond]

/-- Subtracted-parameter second-kind Stirling Chu--Vandermonde convolution: for $r \le m \le n$,
$\sum_{i=m-r}^{n-r} \binom{n}{i} \genfrac{\{}{\}}{0pt}{}{i}{m - r} \genfrac{\{}{\}}{0pt}{}{n - i}{r}
= \binom{m}{r} \genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem sum_Icc_choose_mul_stirlingSecond_sub (n m r : ℕ) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Finset.Icc (m - r) (n - r),
      n.choose i * Nat.stirlingSecond i (m - r) * Nat.stirlingSecond (n - i) r =
    m.choose r * Nat.stirlingSecond n m := by
  have hsub : m - r + r = m := Nat.sub_add_cancel hrm
  have hle : m - r + r ≤ n := hsub.symm ▸ hmn
  rw [sum_Icc_choose_mul_stirlingSecond n (m - r) r hle, hsub, Nat.choose_symm hrm]

end ChuVandermonde

/-! ### Harmonic closed forms for fixed columns of Stirling numbers of the first kind -/

section HarmonicColumns

/-- Second-column harmonic identity for unsigned Stirling numbers of the first kind: for every
$n \in \mathbb{N}$, $\genfrac{[}{]}{0pt}{}{n + 1}{2} = n!\, H_n$ in $\mathbb{Q}$. -/
theorem stirlingFirst_succ_two_eq_factorial_mul_harmonic (n : ℕ) :
    (Nat.stirlingFirst (n + 1) 2 : ℚ) = (n.factorial : ℚ) * harmonic n := by
  induction n with
  | zero =>
    rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < 2)]
    simp
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ (n + 1) 1, Nat.cast_add, Nat.cast_mul, ih,
      Nat.stirlingFirst_one_right, Nat.factorial_succ, Nat.cast_mul, harmonic_succ]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    calc
      ((n + 1 : ℕ) : ℚ) * ((n.factorial : ℚ) * harmonic n) + (n.factorial : ℚ)
          = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) * harmonic n +
              ((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ)⁻¹ * (n.factorial : ℚ) := by
            rw [mul_inv_cancel₀ hn1, one_mul]
            ring
      _ = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) *
            (harmonic n + ((n + 1 : ℕ) : ℚ)⁻¹) := by ring

/-- Second-column reciprocal-sum identity: for every $n \in \mathbb{N}$,
$\genfrac{[}{]}{0pt}{}{n + 1}{2} = n! \sum_{i=1}^{n} i^{-1}$ in $\mathbb{Q}$. -/
theorem stirlingFirst_succ_two_eq_factorial_mul_sum_Icc (n : ℕ) :
    (Nat.stirlingFirst (n + 1) 2 : ℚ) =
      (n.factorial : ℚ) * ∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹ := by
  rw [stirlingFirst_succ_two_eq_factorial_mul_harmonic, harmonic_eq_sum_Icc]

/-- Unshifted second-column harmonic identity: for every $n \in \mathbb{N}$,
$\genfrac{[}{]}{0pt}{}{n}{2} = (n - 1)!\, H_{n - 1}$ in $\mathbb{Q}$ (with both sides equal to $0$
at $n = 0$ and $n = 1$). -/
theorem stirlingFirst_two_eq_factorial_mul_harmonic (n : ℕ) :
    (Nat.stirlingFirst n 2 : ℚ) = ((n - 1).factorial : ℚ) * harmonic (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simpa using stirlingFirst_succ_two_eq_factorial_mul_harmonic m

/-- Second-column harmonic identity for signed Stirling numbers of the first kind: for every
$n \in \mathbb{N}$, $s(n + 1, 2) = (-1)^{n - 1}\, n!\, H_n$ in $\mathbb{Q}$ (with both sides equal
to $0$ at $n = 0$). -/
theorem signedStirlingFirst_succ_two_eq_factorial_mul_harmonic (n : ℕ) :
    (Nat.signedStirlingFirst (n + 1) 2 : ℚ) =
      (-1 : ℚ) ^ (n - 1) * (n.factorial : ℚ) * harmonic n := by
  rw [Nat.signedStirlingFirst_def]
  push_cast
  rw [stirlingFirst_succ_two_eq_factorial_mul_harmonic, mul_assoc]

/-- Sum of the first two columns of unsigned Stirling numbers of the first kind: for every
$m \in \mathbb{N}$,
$\genfrac{[}{]}{0pt}{}{m + 1}{2} + \genfrac{[}{]}{0pt}{}{m + 1}{1} = m!\,(1 + H_m)$ in
$\mathbb{Q}$. -/
theorem stirlingFirst_succ_two_add_one (m : ℕ) :
    (Nat.stirlingFirst (m + 1) 2 : ℚ) + (Nat.stirlingFirst (m + 1) 1 : ℚ) =
      (m.factorial : ℚ) * (1 + harmonic m) := by
  rw [stirlingFirst_succ_two_eq_factorial_mul_harmonic, Nat.stirlingFirst_one_right]
  ring

/-- Doubled sum of the first two columns of unsigned Stirling numbers of the first kind: for every
$m \in \mathbb{N}$,
$2 \genfrac{[}{]}{0pt}{}{m + 1}{2} + 2 \genfrac{[}{]}{0pt}{}{m + 1}{1} = 2\, m!\,(1 + H_m)$ in
$\mathbb{Q}$. -/
theorem two_mul_stirlingFirst_two_add_one (m : ℕ) :
    2 * (Nat.stirlingFirst (m + 1) 2 : ℚ) + 2 * (Nat.stirlingFirst (m + 1) 1 : ℚ) =
      2 * (m.factorial : ℚ) * (1 + harmonic m) := by
  rw [stirlingFirst_succ_two_eq_factorial_mul_harmonic, Nat.stirlingFirst_one_right]
  ring

/-- Third-column harmonic identity for unsigned Stirling numbers of the first kind: for every
$n \in \mathbb{N}$,
$\genfrac{[}{]}{0pt}{}{n + 1}{3} = \frac{1}{2}\, n!\,
\bigl(H_n^2 - \sum_{i=1}^{n} (i^2)^{-1}\bigr)$ in $\mathbb{Q}$. -/
theorem stirlingFirst_succ_three_eq_factorial_mul_harmonic_sq_sub (n : ℕ) :
    (Nat.stirlingFirst (n + 1) 3 : ℚ) =
      (n.factorial : ℚ) / 2 *
        (harmonic n ^ 2 - ∑ i ∈ Finset.Icc 1 n, ((i : ℚ) ^ 2)⁻¹) := by
  induction n with
  | zero =>
    rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < 3)]
    simp
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ (n + 1) 2, Nat.cast_add, Nat.cast_mul, ih,
      stirlingFirst_succ_two_eq_factorial_mul_harmonic, Nat.factorial_succ, Nat.cast_mul,
      harmonic_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hsq : (((n + 1 : ℕ) : ℚ) ^ 2)⁻¹ = (((n + 1 : ℕ) : ℚ)⁻¹) ^ 2 := (inv_pow _ 2).symm
    have hterm :
        (n.factorial : ℚ) * harmonic n =
          ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) / 2 *
            (2 * ((n + 1 : ℕ) : ℚ)⁻¹ * harmonic n) := by
      field_simp [hn1]
    rw [hsq, hterm]
    ring

end HarmonicColumns

/-! ### Non-vacuity and binomial-weight sharpness witnesses -/

section Witnesses

/-- Concrete evaluation witness at $(4, 2)$: $\genfrac{[}{]}{0pt}{}{4}{2} = 11 = 3!\, H_3$ in
$\mathbb{Q}$. -/
theorem stirlingFirst_four_two_witness :
    (Nat.stirlingFirst 4 2 : ℚ) = 11 ∧
      (Nat.stirlingFirst 4 2 : ℚ) = ((3).factorial : ℚ) * harmonic 3 := by
  refine ⟨?_, stirlingFirst_succ_two_eq_factorial_mul_harmonic 3⟩
  have h42 : Nat.stirlingFirst 4 2 = 11 := by decide
  exact_mod_cast h42

/-- Sharpness witness for the binomial weight $\binom{n}{i}$ in the unsigned Stirling
Chu--Vandermonde convolution: at $n = 2$, $a = 1$, $b = 1$, dropping $\binom{2}{i}$ gives $1$
instead of $\binom{2}{1} \genfrac{[}{]}{0pt}{}{2}{2} = 2$. -/
theorem sum_stirlingFirst_choose_sharpness :
    ∑ i ∈ Finset.Icc 1 1, Nat.stirlingFirst i 1 * Nat.stirlingFirst (2 - i) 1 ≠
      Nat.choose 2 1 * Nat.stirlingFirst 2 2 := by
  decide

end Witnesses

end Nat
