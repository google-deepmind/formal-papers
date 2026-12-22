module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Bessel and Modified Bessel Functions: Combinatorial Definitions and Basic API

This module defines the Cuchta–Bohner–Slavík discrete modified Bessel function `discreteBesselI`
($I_n^c(t)$) and discrete Bessel function `discreteBesselJ` ($J_n^c(t)$) over `ℂ` and `ℝ` for order
`n : ℕ` and discrete time `t : ℕ`, guarded explicitly on the discrete light cone `n ≤ t` so that
both functions vanish identically when `t < n`.

We establish the complete algebraic and combinatorial interface for both the complex and real
functions: light-cone vanishing (`t < n`), guarded sum unfolding (`n ≤ t`), diagonal evaluation at
`t = n`, initial-time (`t = 0`) and zero-parameter (`c = 0`) evaluations, parameter parity under
`c ↦ -c`, complex conjugation symmetry, real-complex compatibility (`Complex.ofReal` and `.re`/`.im`
projections), complex Wick rotation between `discreteBesselJ` and `discreteBesselI`, division-free
binomial-product sum representations, the exact central-binomial evaluation
`discreteBesselI 1 n k = (1 / 2) ^ k * (2 * k).choose (k - n)` for `n ≤ k`, real nonnegativity and
strict positivity inside the light cone for `0 < c`, and low-time benchmark evaluations.

## Main declarations

* `Complex.discreteBesselI`, `Complex.discreteBesselJ`, `Real.discreteBesselI`,
  `Real.discreteBesselJ`: discrete modified Bessel function $I_n^c(t)$ and discrete Bessel function
  $J_n^c(t)$ over `ℂ` and `ℝ`.
* `Complex.discreteBesselI_def`, `Complex.discreteBesselJ_def`, `Real.discreteBesselI_def`,
  `Real.discreteBesselJ_def`, `Complex.discreteBesselI_of_lt`, `Complex.discreteBesselJ_of_lt`,
  `Complex.discreteBesselI_of_le`, `Complex.discreteBesselJ_of_le`, `Real.discreteBesselI_of_lt`,
  `Real.discreteBesselJ_of_lt`, `Real.discreteBesselI_of_le`, `Real.discreteBesselJ_of_le`:
  definitional unfoldings, light-cone vanishing (`t < n`), and in-cone sum expansions (`n ≤ t`).
* `Complex.discreteBesselI_self`, `Complex.discreteBesselJ_self`, `Real.discreteBesselI_self`,
  `Real.discreteBesselJ_self`, `Complex.discreteBesselI_zero_right`,
  `Complex.discreteBesselJ_zero_right`, `Real.discreteBesselI_zero_right`,
  `Real.discreteBesselJ_zero_right`, `Complex.discreteBesselI_zero_left_zero`,
  `Complex.discreteBesselJ_zero_left_zero`, `Complex.discreteBesselI_zero_left_of_pos`,
  `Complex.discreteBesselJ_zero_left_of_pos`, `Real.discreteBesselI_zero_left_zero`,
  `Real.discreteBesselJ_zero_left_zero`, `Real.discreteBesselI_zero_left_of_pos`,
  `Real.discreteBesselJ_zero_left_of_pos`: diagonal, initial-time, and zero-parameter evaluations.
* `Complex.discreteBesselI_neg`, `Complex.discreteBesselJ_neg`, `Real.discreteBesselI_neg`,
  `Real.discreteBesselJ_neg`, `Complex.conj_discreteBesselI`, `Complex.conj_discreteBesselJ`,
  `Complex.ofReal_discreteBesselI`, `Complex.ofReal_discreteBesselJ`,
  `Complex.discreteBesselI_ofReal_re`, `Complex.discreteBesselJ_ofReal_re`,
  `Complex.discreteBesselI_ofReal_im`, `Complex.discreteBesselJ_ofReal_im`,
  `Complex.discreteBesselJ_eq_mul_discreteBesselI`,
  `Complex.discreteBesselI_eq_mul_discreteBesselJ`: parity, conjugation, real-complex bridges, and
  complex Wick rotation.
* `Complex.discreteBesselI_eq_sum_choose`, `Complex.discreteBesselJ_eq_sum_choose`,
  `Real.discreteBesselI_eq_sum_choose`, `Real.discreteBesselJ_eq_sum_choose`: binomial-product
  representations for `n ≤ t`.
* `Real.discreteBesselI_one_of_le`, `Complex.discreteBesselI_one_of_le`,
  `Real.discreteBesselI_one`, `Complex.discreteBesselI_one`: unit-parameter central-binomial
  evaluations $I_n^1(k) = 2^{-k}\binom{2k}{k-n}$ for `n ≤ k`.
* `Real.discreteBesselI_nonneg`, `Real.discreteBesselI_pos`, `Complex.discreteBesselI_zero_two`,
  `Complex.discreteBesselJ_zero_two`, `Real.discreteBesselI_zero_two`,
  `Real.discreteBesselJ_zero_two`, `Real.discreteBesselJ_two_zero_two`,
  `Real.discreteBesselJ_two_zero_two_neg`: positivity inside the light cone and concrete low-time
  and oscillatory sign-change benchmarks.

## References

* Amar Bašić, Lejla Smajlović, Zenan Šabanac, *Discrete Space-Time Wave Kernels on Regular
  Trees*, arXiv:2606.27083 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

/-! ### Private Combinatorial Helpers -/

private lemma choose_mul_choose_mul_factorial {n t ℓ : ℕ} (h : n + 2 * ℓ ≤ t) :
    t.choose (n + 2 * ℓ) * (n + 2 * ℓ).choose ℓ *
      (ℓ.factorial * (t - 2 * ℓ - n).factorial * (n + ℓ).factorial) =
      t.factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  have hle : ℓ ≤ n + 2 * ℓ := by omega
  have h2 := Nat.choose_mul_factorial_mul_factorial hle
  have hsub1 : t - (n + 2 * ℓ) = t - 2 * ℓ - n := by omega
  have hsub2 : n + 2 * ℓ - ℓ = n + ℓ := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  calc
    t.choose (n + 2 * ℓ) * (n + 2 * ℓ).choose ℓ *
        (ℓ.factorial * (t - 2 * ℓ - n).factorial * (n + ℓ).factorial) =
      t.choose (n + 2 * ℓ) * ((n + 2 * ℓ).choose ℓ * ℓ.factorial * (n + ℓ).factorial) *
        (t - 2 * ℓ - n).factorial := by ring
    _ = t.choose (n + 2 * ℓ) * (n + 2 * ℓ).factorial * (t - 2 * ℓ - n).factorial := by rw [h2]
    _ = t.factorial := h1

private lemma sum_choose_mul_choose_two_pow {n k : ℕ} (h : n ≤ k) :
    ∑ ℓ ∈ Finset.range ((k - n) / 2 + 1),
      k.choose (n + 2 * ℓ) * (n + 2 * ℓ).choose ℓ * 2 ^ (k - (2 * ℓ + n)) =
      (2 * k).choose (k - n) := by
  open Polynomial in
  have hpoly : ((1 + X : ℕ[X]) ^ (2 * k)).coeff (k - n) =
      (((X ^ 2 + 1) + 2 * X : ℕ[X]) ^ k).coeff (k - n) := by
    congr 1
    rw [pow_mul]
    congr 1
    ring
  rw [Polynomial.coeff_one_add_X_pow ℕ (2 * k) (k - n), Nat.cast_id] at hpoly
  rw [add_pow, Polynomial.finsetSum_coeff] at hpoly
  have hinner : ∀ j ∈ Finset.range (k + 1),
      (((X ^ 2 + 1 : ℕ[X]) ^ j * (2 * X) ^ (k - j) * (k.choose j : ℕ[X])).coeff (k - n)) =
        ∑ ℓ ∈ Finset.range (k + 1),
          if k - n = 2 * ℓ + (k - j) then
            k.choose j * j.choose ℓ * 2 ^ (k - j)
          else 0 := by
    intro j hj
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    rw [add_pow]
    simp_rw [one_pow, mul_one, Finset.sum_mul, Polynomial.finsetSum_coeff]
    have hterm : ∀ ℓ,
        (((X ^ 2 : ℕ[X]) ^ ℓ * (j.choose ℓ : ℕ[X]) * (2 * X) ^ (k - j) *
            (k.choose j : ℕ[X])).coeff (k - n)) =
          if k - n = 2 * ℓ + (k - j) then k.choose j * j.choose ℓ * 2 ^ (k - j) else 0 := by
      intro ℓ
      have hexp :
          (X ^ 2 : ℕ[X]) ^ ℓ * (j.choose ℓ : ℕ[X]) * (2 * X) ^ (k - j) * (k.choose j : ℕ[X]) =
            ((k.choose j * j.choose ℓ * 2 ^ (k - j) : ℕ) : ℕ[X]) * X ^ (2 * ℓ + (k - j)) := by
        rw [← pow_mul, mul_pow, pow_add]
        push_cast
        ring
      rw [hexp, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
      simp [mul_ite]
    simp_rw [hterm]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjk)) ?_
    intro ℓ _ hℓj
    have hgt : j < ℓ := by simp only [Finset.mem_range] at hℓj; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm] at hpoly
  have hcollapse : ∀ ℓ ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (k + 1),
        if k - n = 2 * ℓ + (k - j) then k.choose j * j.choose ℓ * 2 ^ (k - j) else 0) =
      if ℓ < (k - n) / 2 + 1 then
        k.choose (n + 2 * ℓ) * (n + 2 * ℓ).choose ℓ * 2 ^ (k - (2 * ℓ + n))
      else 0 := by
    intro ℓ _
    split_ifs with hℓ_le
    · have hnk : n + 2 * ℓ ≤ k := by omega
      rw [Finset.sum_eq_single (n + 2 * ℓ)]
      · have heq : k - n = 2 * ℓ + (k - (n + 2 * ℓ)) := by omega
        have hsub : k - (n + 2 * ℓ) = k - (2 * ℓ + n) := by omega
        rw [ite_eq_left heq, hsub]
      · intro j hj hne
        have hjle : j ≤ k := Finset.mem_range_succ_iff.mp hj
        have hneq : k - n ≠ 2 * ℓ + (k - j) := by omega
        exact ite_eq_right hneq
      · intro hmem
        exact absurd (Finset.mem_range_succ_iff.mpr hnk) hmem
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j ≤ k := Finset.mem_range_succ_iff.mp hj
      have hneq : k - n ≠ 2 * ℓ + (k - j) := by omega
      exact ite_eq_right hneq
  rw [Finset.sum_congr rfl hcollapse] at hpoly
  have hsub :
      (∑ ℓ ∈ Finset.range (k + 1),
        if ℓ < (k - n) / 2 + 1 then
          k.choose (n + 2 * ℓ) * (n + 2 * ℓ).choose ℓ * 2 ^ (k - (2 * ℓ + n))
        else 0) =
      ∑ ℓ ∈ Finset.range ((k - n) / 2 + 1),
        k.choose (n + 2 * ℓ) * (n + 2 * ℓ).choose ℓ * 2 ^ (k - (2 * ℓ + n)) := by
    have hrange : (k - n) / 2 + 1 ≤ k + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hrange)]
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      exact ite_eq_left (Finset.mem_range.mp hℓ)
    · intro ℓ _ hℓ
      exact ite_eq_right (fun hlt ↦ hℓ (Finset.mem_range.mpr hlt))
  rw [hsub] at hpoly
  exact hpoly.symm

/-! ### Complex Discrete Bessel Functions -/

namespace Complex

/-- The Cuchta–Bohner–Slavík discrete modified Bessel function $I_n^c(t)$ over `ℂ` of order
`n : ℕ`, parameter `c : ℂ`, and discrete time `t : ℕ`, defined for `n ≤ t` by the finite trinomial
sum $\sum_{\ell=0}^{\lfloor (t-n)/2 \rfloor}
\frac{t!}{\ell!\,(t-2\ell-n)!\,(n+\ell)!}(c/2)^{2\ell+n}$ and equal to `0` when `t < n`. -/
@[pp_nodot]
def discreteBesselI (c : ℂ) (n t : ℕ) : ℂ :=
  if n ≤ t then
    ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
      (t.factorial : ℂ) /
        ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
        (c / 2) ^ (2 * ℓ + n)
  else 0

/-- The Cuchta–Bohner–Slavík discrete Bessel function $J_n^c(t)$ over `ℂ` of order `n : ℕ`,
parameter `c : ℂ`, and discrete time `t : ℕ`, defined for `n ≤ t` by the finite alternating
trinomial sum $\sum_{\ell=0}^{\lfloor (t-n)/2 \rfloor}
\frac{(-1)^\ell t!}{\ell!\,(t-2\ell-n)!\,(n+\ell)!}(c/2)^{2\ell+n}$ and equal to `0` when
`t < n`. -/
@[pp_nodot]
def discreteBesselJ (c : ℂ) (n t : ℕ) : ℂ :=
  if n ≤ t then
    ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
      (-1 : ℂ) ^ ℓ * (t.factorial : ℂ) /
        ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
        (c / 2) ^ (2 * ℓ + n)
  else 0

/-- Definitional unfolding of `Complex.discreteBesselI`. -/
theorem discreteBesselI_def (c : ℂ) (n t : ℕ) :
    discreteBesselI c n t =
      if n ≤ t then
        ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
          (t.factorial : ℂ) /
            ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
            (c / 2) ^ (2 * ℓ + n)
      else 0 :=
  rfl

/-- Definitional unfolding of `Complex.discreteBesselJ`. -/
theorem discreteBesselJ_def (c : ℂ) (n t : ℕ) :
    discreteBesselJ c n t =
      if n ≤ t then
        ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
          (-1 : ℂ) ^ ℓ * (t.factorial : ℂ) /
            ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
            (c / 2) ^ (2 * ℓ + n)
      else 0 :=
  rfl

/-- Outside the discrete light cone (`t < n`), `Complex.discreteBesselI c n t` vanishes. -/
@[simp, grind =]
theorem discreteBesselI_of_lt (c : ℂ) {n t : ℕ} (h : t < n) :
    discreteBesselI c n t = 0 := by
  rw [discreteBesselI_def, ite_eq_right (Nat.not_le.mpr h)]

/-- Outside the discrete light cone (`t < n`), `Complex.discreteBesselJ c n t` vanishes. -/
@[simp, grind =]
theorem discreteBesselJ_of_lt (c : ℂ) {n t : ℕ} (h : t < n) :
    discreteBesselJ c n t = 0 := by
  rw [discreteBesselJ_def, ite_eq_right (Nat.not_le.mpr h)]

/-- Inside the discrete light cone (`n ≤ t`), `Complex.discreteBesselI c n t` unfolds to its finite
trinomial sum. -/
theorem discreteBesselI_of_le (c : ℂ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselI c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (t.factorial : ℂ) /
          ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
          (c / 2) ^ (2 * ℓ + n) := by
  rw [discreteBesselI_def, ite_eq_left h]

/-- Inside the discrete light cone (`n ≤ t`), `Complex.discreteBesselJ c n t` unfolds to its finite
alternating trinomial sum. -/
theorem discreteBesselJ_of_le (c : ℂ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselJ c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (-1 : ℂ) ^ ℓ * (t.factorial : ℂ) /
          ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
          (c / 2) ^ (2 * ℓ + n) := by
  rw [discreteBesselJ_def, ite_eq_left h]

/-- Diagonal evaluation $I_n^c(n) = (c / 2)^n$ over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselI_self (c : ℂ) (n : ℕ) :
    discreteBesselI c n n = (c / 2) ^ n := by
  rw [discreteBesselI_of_le c le_rfl]
  simp only [tsub_self, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
    tsub_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_self hfac, one_mul]

/-- Diagonal evaluation $J_n^c(n) = (c / 2)^n$ over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselJ_self (c : ℂ) (n : ℕ) :
    discreteBesselJ c n n = (c / 2) ^ n := by
  rw [discreteBesselJ_of_le c le_rfl]
  simp only [tsub_self, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    one_mul, mul_zero, tsub_zero, add_zero, Nat.factorial_zero, Nat.cast_one]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_self hfac, one_mul]

/-- Initial-time evaluation of `Complex.discreteBesselI` at `t = 0`. -/
theorem discreteBesselI_zero_right (c : ℂ) (n : ℕ) :
    discreteBesselI c n 0 = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselI_of_lt c hn]

/-- Initial-time evaluation of `Complex.discreteBesselJ` at `t = 0`. -/
theorem discreteBesselJ_zero_right (c : ℂ) (n : ℕ) :
    discreteBesselJ c n 0 = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselJ_of_lt c hn]

/-- Zero-parameter evaluation $I_0^0(t) = 1$ over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselI_zero_left_zero (t : ℕ) :
    discreteBesselI 0 0 t = 1 := by
  rw [discreteBesselI_of_le 0 (Nat.zero_le t)]
  rw [Finset.sum_eq_single 0]
  · simp only [mul_zero, tsub_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one,
      pow_zero]
    have hfac : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    exact div_self hfac
  · intro ℓ _ hℓ
    have h2ℓ : 2 * ℓ ≠ 0 := mul_ne_zero two_ne_zero hℓ
    rw [zero_div, add_zero, zero_pow h2ℓ, mul_zero]
  · simp

/-- Zero-parameter evaluation $J_0^0(t) = 1$ over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselJ_zero_left_zero (t : ℕ) :
    discreteBesselJ 0 0 t = 1 := by
  rw [discreteBesselJ_of_le 0 (Nat.zero_le t)]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, mul_zero, tsub_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one]
    have hfac : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    exact div_self hfac
  · intro ℓ _ hℓ
    have h2ℓ : 2 * ℓ ≠ 0 := mul_ne_zero two_ne_zero hℓ
    rw [zero_div, add_zero, zero_pow h2ℓ, mul_zero]
  · simp

/-- Zero-parameter evaluation $I_n^0(t) = 0$ for `0 < n` over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselI_zero_left_of_pos {n : ℕ} (hn : 0 < n) (t : ℕ) :
    discreteBesselI 0 n t = 0 := by
  by_cases h : n ≤ t
  · rw [discreteBesselI_of_le 0 h]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hpos : 2 * ℓ + n ≠ 0 := by omega
    simp [zero_pow hpos]
  · exact discreteBesselI_of_lt 0 (Nat.lt_of_not_ge h)

/-- Zero-parameter evaluation $J_n^0(t) = 0$ for `0 < n` over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselJ_zero_left_of_pos {n : ℕ} (hn : 0 < n) (t : ℕ) :
    discreteBesselJ 0 n t = 0 := by
  by_cases h : n ≤ t
  · rw [discreteBesselJ_of_le 0 h]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hpos : 2 * ℓ + n ≠ 0 := by omega
    simp [zero_pow hpos]
  · exact discreteBesselJ_of_lt 0 (Nat.lt_of_not_ge h)

/-- Combined zero-parameter evaluation of `Complex.discreteBesselI 0 n t`. -/
theorem discreteBesselI_zero_left (n t : ℕ) :
    discreteBesselI 0 n t = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselI_zero_left_of_pos hn t]

/-- Combined zero-parameter evaluation of `Complex.discreteBesselJ 0 n t`. -/
theorem discreteBesselJ_zero_left (n t : ℕ) :
    discreteBesselJ 0 n t = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselJ_zero_left_of_pos hn t]

/-- Parameter parity $I_n^{-c}(t) = (-1)^n I_n^c(t)$ over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselI_neg (c : ℂ) (n t : ℕ) :
    discreteBesselI (-c) n t = (-1) ^ n * discreteBesselI c n t := by
  by_cases h : n ≤ t
  · rw [discreteBesselI_of_le (-c) h, discreteBesselI_of_le c h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hpow : (-c / 2) ^ (2 * ℓ + n) = (-1 : ℂ) ^ n * (c / 2) ^ (2 * ℓ + n) := by
      rw [show -c / 2 = (-1 : ℂ) * (c / 2) by ring, mul_pow, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [hpow]
    ring
  · have hlt : t < n := Nat.lt_of_not_ge h
    simp [hlt]

/-- Parameter parity $J_n^{-c}(t) = (-1)^n J_n^c(t)$ over `ℂ`. -/
@[simp, grind =]
theorem discreteBesselJ_neg (c : ℂ) (n t : ℕ) :
    discreteBesselJ (-c) n t = (-1) ^ n * discreteBesselJ c n t := by
  by_cases h : n ≤ t
  · rw [discreteBesselJ_of_le (-c) h, discreteBesselJ_of_le c h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hpow : (-c / 2) ^ (2 * ℓ + n) = (-1 : ℂ) ^ n * (c / 2) ^ (2 * ℓ + n) := by
      rw [show -c / 2 = (-1 : ℂ) * (c / 2) by ring, mul_pow, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [hpow]
    ring
  · have hlt : t < n := Nat.lt_of_not_ge h
    simp [hlt]

/-- Complex conjugation commutes with `Complex.discreteBesselI`. -/
@[simp, grind =]
theorem conj_discreteBesselI (c : ℂ) (n t : ℕ) :
    conj (discreteBesselI c n t) = discreteBesselI (conj c) n t := by
  by_cases h : n ≤ t
  · rw [discreteBesselI_of_le c h, discreteBesselI_of_le (conj c) h, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [map_ofNat]
  · simp [Nat.lt_of_not_ge h]

/-- Complex conjugation commutes with `Complex.discreteBesselJ`. -/
@[simp, grind =]
theorem conj_discreteBesselJ (c : ℂ) (n t : ℕ) :
    conj (discreteBesselJ c n t) = discreteBesselJ (conj c) n t := by
  by_cases h : n ≤ t
  · rw [discreteBesselJ_of_le c h, discreteBesselJ_of_le (conj c) h, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [map_ofNat]
  · simp [Nat.lt_of_not_ge h]

/-- Complex Wick rotation $J_n^c(t) = (-i)^n I_n^{ic}(t)$. -/
theorem discreteBesselJ_eq_mul_discreteBesselI (c : ℂ) (n t : ℕ) :
    discreteBesselJ c n t = (-I) ^ n * discreteBesselI (I * c) n t := by
  by_cases h : n ≤ t
  · rw [discreteBesselJ_of_le c h, discreteBesselI_of_le (I * c) h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hpow : (-I) ^ n * (I * c / 2) ^ (2 * ℓ + n) = (-1 : ℂ) ^ ℓ * (c / 2) ^ (2 * ℓ + n) := by
      rw [show I * c / 2 = I * (c / 2) by ring, mul_pow, pow_add, pow_mul, I_sq]
      calc
        (-I) ^ n * ((-1 : ℂ) ^ ℓ * I ^ n * (c / 2) ^ (2 * ℓ + n)) =
          ((-I * I) ^ n) * (-1 : ℂ) ^ ℓ * (c / 2) ^ (2 * ℓ + n) := by
            rw [mul_pow]
            ring
        _ = (-1 : ℂ) ^ ℓ * (c / 2) ^ (2 * ℓ + n) := by simp
    calc
      (-1 : ℂ) ^ ℓ * (t.factorial : ℂ) /
          ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
          (c / 2) ^ (2 * ℓ + n) =
        (t.factorial : ℂ) /
          ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
          ((-1 : ℂ) ^ ℓ * (c / 2) ^ (2 * ℓ + n)) := by ring
      _ = (t.factorial : ℂ) /
          ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
          ((-I) ^ n * (I * c / 2) ^ (2 * ℓ + n)) := by rw [hpow]
      _ = (-I) ^ n * ((t.factorial : ℂ) /
          ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) *
          (I * c / 2) ^ (2 * ℓ + n)) := by ring
  · simp [Nat.lt_of_not_ge h]

/-- Inverse complex Wick rotation $I_n^c(t) = (-i)^n J_n^{ic}(t)$. -/
theorem discreteBesselI_eq_mul_discreteBesselJ (c : ℂ) (n t : ℕ) :
    discreteBesselI c n t = (-I) ^ n * discreteBesselJ (I * c) n t := by
  rw [discreteBesselJ_eq_mul_discreteBesselI (I * c) n t, ← mul_assoc, ← mul_pow,
    show -I * -I = (-1 : ℂ) by simp, show I * (I * c) = -c by rw [← mul_assoc, I_mul_I]; ring,
    discreteBesselI_neg, ← mul_assoc, ← mul_pow]
  simp

/-- Binomial-product sum representation of `Complex.discreteBesselI c n t` for `n ≤ t`. -/
theorem discreteBesselI_eq_sum_choose (c : ℂ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselI c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (t.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) * (c / 2) ^ (2 * ℓ + n) := by
  rw [discreteBesselI_of_le c h]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓle : n + 2 * ℓ ≤ t := by simp only [Finset.mem_range] at hℓ; omega
  have hden :
      ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (t.factorial : ℂ) /
      ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) =
      (t.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) := by
    rw [div_eq_iff hden]
    exact_mod_cast (choose_mul_choose_mul_factorial hℓle).symm
  rw [hfac]

/-- Binomial-product sum representation of `Complex.discreteBesselJ c n t` for `n ≤ t`. -/
theorem discreteBesselJ_eq_sum_choose (c : ℂ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselJ c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (-1 : ℂ) ^ ℓ * (t.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) *
          (c / 2) ^ (2 * ℓ + n) := by
  rw [discreteBesselJ_of_le c h]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓle : n + 2 * ℓ ≤ t := by simp only [Finset.mem_range] at hℓ; omega
  have hden :
      ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (t.factorial : ℂ) /
      ((ℓ.factorial : ℂ) * ((t - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) =
      (t.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) := by
    rw [div_eq_iff hden]
    exact_mod_cast (choose_mul_choose_mul_factorial hℓle).symm
  rw [mul_div_assoc, hfac]
  ring

/-- Unit-parameter binomial evaluation $I_n^1(k) = 2^{-k} \binom{2k}{k - n}$ over `ℂ` for
`n ≤ k`. -/
theorem discreteBesselI_one_of_le {n k : ℕ} (h : n ≤ k) :
    discreteBesselI 1 n k = (1 / 2 : ℂ) ^ k * ((2 * k).choose (k - n) : ℂ) := by
  rw [discreteBesselI_eq_sum_choose 1 h]
  have hnat := congrArg (Nat.cast (R := ℂ)) (sum_choose_mul_choose_two_pow h)
  push_cast at hnat
  rw [← hnat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hle : 2 * ℓ + n ≤ k := by simp only [Finset.mem_range] at hℓ; omega
  have h2 : (1 / 2 : ℂ) ^ k * (2 : ℂ) ^ (k - (2 * ℓ + n)) = (1 / 2 : ℂ) ^ (2 * ℓ + n) := by
    have hk : (1 / 2 : ℂ) ^ k = (1 / 2 : ℂ) ^ (2 * ℓ + n) * (1 / 2 : ℂ) ^ (k - (2 * ℓ + n)) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hk, mul_assoc, ← mul_pow]
    norm_num
  calc
    (k.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) * (1 / 2 : ℂ) ^ (2 * ℓ + n) =
      (k.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) *
        ((1 / 2 : ℂ) ^ k * (2 : ℂ) ^ (k - (2 * ℓ + n))) := by rw [h2]
    _ = (1 / 2 : ℂ) ^ k *
        ((k.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) *
          (2 : ℂ) ^ (k - (2 * ℓ + n))) := by ring

/-- Full unit-parameter evaluation of `Complex.discreteBesselI 1 n k` for all `n, k : ℕ`. -/
theorem discreteBesselI_one (n k : ℕ) :
    discreteBesselI 1 n k =
      if n ≤ k then (1 / 2 : ℂ) ^ k * ((2 * k).choose (k - n) : ℂ) else 0 := by
  split_ifs with h
  · exact discreteBesselI_one_of_le h
  · exact discreteBesselI_of_lt 1 (Nat.lt_of_not_ge h)

/-- Low-time benchmark $I_0^c(2) = 1 + c^2 / 2$ over `ℂ`. -/
theorem discreteBesselI_zero_two (c : ℂ) :
    discreteBesselI c 0 2 = 1 + c ^ 2 / 2 := by
  rw [discreteBesselI_eq_sum_choose c (Nat.zero_le 2)]
  simp only [tsub_zero, Nat.reduceDiv, Nat.reduceAdd, zero_add]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

/-- Low-time benchmark $J_0^c(2) = 1 - c^2 / 2$ over `ℂ`. -/
theorem discreteBesselJ_zero_two (c : ℂ) :
    discreteBesselJ c 0 2 = 1 - c ^ 2 / 2 := by
  rw [discreteBesselJ_eq_sum_choose c (Nat.zero_le 2)]
  simp only [tsub_zero, Nat.reduceDiv, Nat.reduceAdd, zero_add]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

end Complex

/-! ### Real Discrete Bessel Functions and Real-Complex Compatibility -/

namespace Real

/-- The Cuchta–Bohner–Slavík discrete modified Bessel function $I_n^c(t)$ over `ℝ` of order
`n : ℕ`, parameter `c : ℝ`, and discrete time `t : ℕ`, defined for `n ≤ t` by the finite trinomial
sum $\sum_{\ell=0}^{\lfloor (t-n)/2 \rfloor}
\frac{t!}{\ell!\,(t-2\ell-n)!\,(n+\ell)!}(c/2)^{2\ell+n}$ and equal to `0` when `t < n`. -/
@[pp_nodot]
def discreteBesselI (c : ℝ) (n t : ℕ) : ℝ :=
  if n ≤ t then
    ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
      (t.factorial : ℝ) /
        ((ℓ.factorial : ℝ) * ((t - 2 * ℓ - n).factorial : ℝ) * ((n + ℓ).factorial : ℝ)) *
        (c / 2) ^ (2 * ℓ + n)
  else 0

/-- The Cuchta–Bohner–Slavík discrete Bessel function $J_n^c(t)$ over `ℝ` of order `n : ℕ`,
parameter `c : ℝ`, and discrete time `t : ℕ`, defined for `n ≤ t` by the finite alternating
trinomial sum $\sum_{\ell=0}^{\lfloor (t-n)/2 \rfloor}
\frac{(-1)^\ell t!}{\ell!\,(t-2\ell-n)!\,(n+\ell)!}(c/2)^{2\ell+n}$ and equal to `0` when
`t < n`. -/
@[pp_nodot]
def discreteBesselJ (c : ℝ) (n t : ℕ) : ℝ :=
  if n ≤ t then
    ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
      (-1 : ℝ) ^ ℓ * (t.factorial : ℝ) /
        ((ℓ.factorial : ℝ) * ((t - 2 * ℓ - n).factorial : ℝ) * ((n + ℓ).factorial : ℝ)) *
        (c / 2) ^ (2 * ℓ + n)
  else 0

/-- Definitional unfolding of `Real.discreteBesselI`. -/
theorem discreteBesselI_def (c : ℝ) (n t : ℕ) :
    discreteBesselI c n t =
      if n ≤ t then
        ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
          (t.factorial : ℝ) /
            ((ℓ.factorial : ℝ) * ((t - 2 * ℓ - n).factorial : ℝ) * ((n + ℓ).factorial : ℝ)) *
            (c / 2) ^ (2 * ℓ + n)
      else 0 :=
  rfl

/-- Definitional unfolding of `Real.discreteBesselJ`. -/
theorem discreteBesselJ_def (c : ℝ) (n t : ℕ) :
    discreteBesselJ c n t =
      if n ≤ t then
        ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
          (-1 : ℝ) ^ ℓ * (t.factorial : ℝ) /
            ((ℓ.factorial : ℝ) * ((t - 2 * ℓ - n).factorial : ℝ) * ((n + ℓ).factorial : ℝ)) *
            (c / 2) ^ (2 * ℓ + n)
      else 0 :=
  rfl

end Real

namespace Complex

/-- Casting `Real.discreteBesselI c n t` to `ℂ` agrees with
`Complex.discreteBesselI (c : ℂ) n t`. -/
@[simp, norm_cast, grind =]
theorem ofReal_discreteBesselI (c : ℝ) (n t : ℕ) :
    ((Real.discreteBesselI c n t : ℝ) : ℂ) = Complex.discreteBesselI (c : ℂ) n t := by
  rw [Real.discreteBesselI_def, Complex.discreteBesselI_def]
  split_ifs
  · push_cast
    rfl
  · simp

/-- Casting `Real.discreteBesselJ c n t` to `ℂ` agrees with
`Complex.discreteBesselJ (c : ℂ) n t`. -/
@[simp, norm_cast, grind =]
theorem ofReal_discreteBesselJ (c : ℝ) (n t : ℕ) :
    ((Real.discreteBesselJ c n t : ℝ) : ℂ) = Complex.discreteBesselJ (c : ℂ) n t := by
  rw [Real.discreteBesselJ_def, Complex.discreteBesselJ_def]
  split_ifs
  · push_cast
    rfl
  · simp

/-- Along the real parameter axis, `(Complex.discreteBesselI c n t).re` equals
`Real.discreteBesselI c n t`. -/
@[simp, grind =]
theorem discreteBesselI_ofReal_re (c : ℝ) (n t : ℕ) :
    (Complex.discreteBesselI (c : ℂ) n t).re = Real.discreteBesselI c n t := by
  rw [← ofReal_discreteBesselI, ofReal_re]

/-- Along the real parameter axis, `(Complex.discreteBesselJ c n t).re` equals
`Real.discreteBesselJ c n t`. -/
@[simp, grind =]
theorem discreteBesselJ_ofReal_re (c : ℝ) (n t : ℕ) :
    (Complex.discreteBesselJ (c : ℂ) n t).re = Real.discreteBesselJ c n t := by
  rw [← ofReal_discreteBesselJ, ofReal_re]

/-- Along the real parameter axis, `Complex.discreteBesselI c n t` has zero imaginary part. -/
@[simp, grind =]
theorem discreteBesselI_ofReal_im (c : ℝ) (n t : ℕ) :
    (Complex.discreteBesselI (c : ℂ) n t).im = 0 := by
  rw [← ofReal_discreteBesselI, ofReal_im]

/-- Along the real parameter axis, `Complex.discreteBesselJ c n t` has zero imaginary part. -/
@[simp, grind =]
theorem discreteBesselJ_ofReal_im (c : ℝ) (n t : ℕ) :
    (Complex.discreteBesselJ (c : ℂ) n t).im = 0 := by
  rw [← ofReal_discreteBesselJ, ofReal_im]

end Complex

namespace Real

/-- Outside the discrete light cone (`t < n`), `Real.discreteBesselI c n t` vanishes. -/
@[simp, grind =]
theorem discreteBesselI_of_lt (c : ℝ) {n t : ℕ} (h : t < n) :
    discreteBesselI c n t = 0 := by
  exact_mod_cast Complex.discreteBesselI_of_lt (c : ℂ) h

/-- Outside the discrete light cone (`t < n`), `Real.discreteBesselJ c n t` vanishes. -/
@[simp, grind =]
theorem discreteBesselJ_of_lt (c : ℝ) {n t : ℕ} (h : t < n) :
    discreteBesselJ c n t = 0 := by
  exact_mod_cast Complex.discreteBesselJ_of_lt (c : ℂ) h

/-- Inside the discrete light cone (`n ≤ t`), `Real.discreteBesselI c n t` unfolds to its finite
trinomial sum. -/
theorem discreteBesselI_of_le (c : ℝ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselI c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (t.factorial : ℝ) /
          ((ℓ.factorial : ℝ) * ((t - 2 * ℓ - n).factorial : ℝ) * ((n + ℓ).factorial : ℝ)) *
          (c / 2) ^ (2 * ℓ + n) := by
  rw [discreteBesselI_def, ite_eq_left h]

/-- Inside the discrete light cone (`n ≤ t`), `Real.discreteBesselJ c n t` unfolds to its finite
alternating trinomial sum. -/
theorem discreteBesselJ_of_le (c : ℝ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselJ c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (-1 : ℝ) ^ ℓ * (t.factorial : ℝ) /
          ((ℓ.factorial : ℝ) * ((t - 2 * ℓ - n).factorial : ℝ) * ((n + ℓ).factorial : ℝ)) *
          (c / 2) ^ (2 * ℓ + n) := by
  rw [discreteBesselJ_def, ite_eq_left h]

/-- Diagonal evaluation $I_n^c(n) = (c / 2)^n$ over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselI_self (c : ℝ) (n : ℕ) :
    discreteBesselI c n n = (c / 2) ^ n := by
  exact_mod_cast Complex.discreteBesselI_self (c : ℂ) n

/-- Diagonal evaluation $J_n^c(n) = (c / 2)^n$ over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselJ_self (c : ℝ) (n : ℕ) :
    discreteBesselJ c n n = (c / 2) ^ n := by
  exact_mod_cast Complex.discreteBesselJ_self (c : ℂ) n

/-- Initial-time evaluation of `Real.discreteBesselI` at `t = 0`. -/
theorem discreteBesselI_zero_right (c : ℝ) (n : ℕ) :
    discreteBesselI c n 0 = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselI_of_lt c hn]

/-- Initial-time evaluation of `Real.discreteBesselJ` at `t = 0`. -/
theorem discreteBesselJ_zero_right (c : ℝ) (n : ℕ) :
    discreteBesselJ c n 0 = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselJ_of_lt c hn]

/-- Zero-parameter evaluation $I_0^0(t) = 1$ over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselI_zero_left_zero (t : ℕ) :
    discreteBesselI 0 0 t = 1 := by
  rw [← Complex.discreteBesselI_ofReal_re]
  simp

/-- Zero-parameter evaluation $J_0^0(t) = 1$ over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselJ_zero_left_zero (t : ℕ) :
    discreteBesselJ 0 0 t = 1 := by
  rw [← Complex.discreteBesselJ_ofReal_re]
  simp

/-- Zero-parameter evaluation $I_n^0(t) = 0$ for `0 < n` over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselI_zero_left_of_pos {n : ℕ} (hn : 0 < n) (t : ℕ) :
    discreteBesselI 0 n t = 0 := by
  rw [← Complex.discreteBesselI_ofReal_re]
  simp [hn]

/-- Zero-parameter evaluation $J_n^0(t) = 0$ for `0 < n` over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselJ_zero_left_of_pos {n : ℕ} (hn : 0 < n) (t : ℕ) :
    discreteBesselJ 0 n t = 0 := by
  rw [← Complex.discreteBesselJ_ofReal_re]
  simp [hn]

/-- Combined zero-parameter evaluation of `Real.discreteBesselI 0 n t`. -/
theorem discreteBesselI_zero_left (n t : ℕ) :
    discreteBesselI 0 n t = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselI_zero_left_of_pos hn t]

/-- Combined zero-parameter evaluation of `Real.discreteBesselJ 0 n t`. -/
theorem discreteBesselJ_zero_left (n t : ℕ) :
    discreteBesselJ 0 n t = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', discreteBesselJ_zero_left_of_pos hn t]

/-- Parameter parity $I_n^{-c}(t) = (-1)^n I_n^c(t)$ over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselI_neg (c : ℝ) (n t : ℕ) :
    discreteBesselI (-c) n t = (-1) ^ n * discreteBesselI c n t := by
  exact_mod_cast Complex.discreteBesselI_neg (c : ℂ) n t

/-- Parameter parity $J_n^{-c}(t) = (-1)^n J_n^c(t)$ over `ℝ`. -/
@[simp, grind =]
theorem discreteBesselJ_neg (c : ℝ) (n t : ℕ) :
    discreteBesselJ (-c) n t = (-1) ^ n * discreteBesselJ c n t := by
  exact_mod_cast Complex.discreteBesselJ_neg (c : ℂ) n t

/-- Binomial-product sum representation of `Real.discreteBesselI c n t` for `n ≤ t`. -/
theorem discreteBesselI_eq_sum_choose (c : ℝ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselI c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (t.choose (n + 2 * ℓ) : ℝ) * ((n + 2 * ℓ).choose ℓ : ℝ) * (c / 2) ^ (2 * ℓ + n) := by
  apply Complex.ofReal_injective
  push_cast
  exact Complex.discreteBesselI_eq_sum_choose (c : ℂ) h

/-- Binomial-product sum representation of `Real.discreteBesselJ c n t` for `n ≤ t`. -/
theorem discreteBesselJ_eq_sum_choose (c : ℝ) {n t : ℕ} (h : n ≤ t) :
    discreteBesselJ c n t =
      ∑ ℓ ∈ Finset.range ((t - n) / 2 + 1),
        (-1 : ℝ) ^ ℓ * (t.choose (n + 2 * ℓ) : ℝ) * ((n + 2 * ℓ).choose ℓ : ℝ) *
          (c / 2) ^ (2 * ℓ + n) := by
  apply Complex.ofReal_injective
  push_cast
  exact Complex.discreteBesselJ_eq_sum_choose (c : ℂ) h

/-- Unit-parameter binomial evaluation $I_n^1(k) = 2^{-k} \binom{2k}{k - n}$ over `ℝ` for
`n ≤ k`. -/
theorem discreteBesselI_one_of_le {n k : ℕ} (h : n ≤ k) :
    discreteBesselI 1 n k = (1 / 2 : ℝ) ^ k * ((2 * k).choose (k - n) : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  exact Complex.discreteBesselI_one_of_le h

/-- Full unit-parameter evaluation of `Real.discreteBesselI 1 n k` for all `n, k : ℕ`. -/
theorem discreteBesselI_one (n k : ℕ) :
    discreteBesselI 1 n k =
      if n ≤ k then (1 / 2 : ℝ) ^ k * ((2 * k).choose (k - n) : ℝ) else 0 := by
  split_ifs with h
  · exact discreteBesselI_one_of_le h
  · exact discreteBesselI_of_lt 1 (Nat.lt_of_not_ge h)

/-- For nonnegative parameter `0 ≤ c`, `Real.discreteBesselI c n t` is nonnegative. -/
theorem discreteBesselI_nonneg {c : ℝ} (hc : 0 ≤ c) (n t : ℕ) :
    0 ≤ discreteBesselI c n t := by
  by_cases h : n ≤ t
  · rw [discreteBesselI_eq_sum_choose c h]
    refine Finset.sum_nonneg fun ℓ _ ↦ ?_
    positivity
  · simp [Nat.lt_of_not_ge h]

/-- For strictly positive parameter `0 < c` inside the light cone `n ≤ t`,
`Real.discreteBesselI c n t` is strictly positive. -/
theorem discreteBesselI_pos {c : ℝ} (hc : 0 < c) {n t : ℕ} (h : n ≤ t) :
    0 < discreteBesselI c n t := by
  rw [discreteBesselI_eq_sum_choose c h]
  refine Finset.sum_pos' (fun ℓ _ ↦ by positivity)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
  simp only [mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hchoose : 0 < (t.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  positivity

/-- Low-time benchmark $I_0^c(2) = 1 + c^2 / 2$ over `ℝ`. -/
theorem discreteBesselI_zero_two (c : ℝ) :
    discreteBesselI c 0 2 = 1 + c ^ 2 / 2 := by
  exact_mod_cast Complex.discreteBesselI_zero_two (c : ℂ)

/-- Low-time benchmark $J_0^c(2) = 1 - c^2 / 2$ over `ℝ`. -/
theorem discreteBesselJ_zero_two (c : ℝ) :
    discreteBesselJ c 0 2 = 1 - c ^ 2 / 2 := by
  exact_mod_cast Complex.discreteBesselJ_zero_two (c : ℂ)

/-- Concrete benchmark evaluation $J_0^2(2) = -1$. -/
theorem discreteBesselJ_two_zero_two :
    discreteBesselJ 2 0 2 = -1 := by
  rw [discreteBesselJ_zero_two]
  norm_num

/-- Concrete sign-change benchmark: $J_0^2(2) < 0$ inside the discrete light cone despite
$c = 2 > 0$. -/
theorem discreteBesselJ_two_zero_two_neg :
    discreteBesselJ 2 0 2 < 0 := by
  rw [discreteBesselJ_two_zero_two]
  norm_num

end Real
