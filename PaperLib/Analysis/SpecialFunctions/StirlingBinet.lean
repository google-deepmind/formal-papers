module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Binet's First Formula, Enveloping Stirling Series, and Robbins's Bounds

This module develops the real Binet kernel
`Real.binetKernel t = (1 / 2 - 1 / t + 1 / (exp t - 1)) / t`, its even-Bernoulli Taylor
remainders `Real.binetKernelRem`, the Binet Laplace transform `Real.binetMu`, and the logarithmic
Robbins remainder `Real.robbinsRem` for factorials.

Starting from the Mittag–Leffler partial-fraction expansion of the complex cotangent and Euler's
even-zeta identity, we derive the positive partial-fraction series of `Real.binetKernel`, the exact
alternating remainder series for `Real.binetKernelRem`, Binet's first integral representation of
`Real.log (Real.Gamma w)` on `(0, ∞)`, the strict enveloping property of the odd-order Bernoulli
Stirling series, and Robbins's double-sided bounds for `n!`.

## Main declarations

* `Real.binetKernel`, `Real.binetKernel_def`, `Real.binetKernel_zero`, `Real.binetKernel_neg`:
  the Binet kernel and its basic algebraic identities.
* `Real.binetKernelRem`, `Real.binetKernelRem_def`, `Real.binetKernelRem_zero`,
  `Real.binetKernelRem_succ`: truncated even-Bernoulli Taylor remainder of `Real.binetKernel`.
* `Real.binetMu`, `Real.binetMu_def`: Binet's Laplace integral `μ(w)`.
* `Real.robbinsRem`, `Real.robbinsRem_def`, `Real.robbinsRem_zero`: logarithmic Robbins remainder
  for `n!`.
* `Real.neg_one_pow_mul_bernoulli_two_mul_pos`: strict sign alternation of even Bernoulli numbers.
* `Real.hasSum_binetKernel`, `Real.hasSum_neg_one_pow_mul_binetKernelRem`,
  `Real.neg_one_pow_mul_binetKernelRem_pos`, `Real.neg_one_pow_mul_binetKernelRem_lt`,
  `Real.neg_one_pow_mul_binetKernelRem_le`, `Real.binetKernel_pos`, `Real.binetKernel_lt`,
  `Real.binetKernel_le`: Mittag–Leffler series and alternating remainder bounds for the Binet
  kernel.
* `Real.integrableOn_binetKernel_mul_exp`, `Real.binetMu_pos`, `Real.binetMu_lt_inv_twelve_mul`,
  `Real.binetMu_sub_add_one`, `Real.log_Gamma_eq_binetMu`: Binet's first integral formula for
  `Real.log (Real.Gamma w)` on `0 < w`.
* `Real.integrableOn_binetKernelRem_mul_exp`, `Real.binetMu_sub_sum_eq_integral_binetKernelRem`,
  `Real.neg_one_pow_mul_binetMu_sub_sum_pos`, `Real.abs_binetMu_sub_sum_lt`,
  `Real.abs_binetMu_sub_sum_le`, `Real.abs_log_Gamma_sub_stirling_sum_le`: Laplace remainder
  representation and strict enveloping error bounds for the Stirling asymptotic series.
* `Real.robbinsRem_eq_binetMu`, `Real.one_div_twelve_mul_add_one_lt_robbinsRem`,
  `Real.robbinsRem_lt_one_div_twelve_mul`, `Real.stirling_robbins_lt_factorial`,
  `Real.factorial_lt_stirling_robbins`: Robbins's logarithmic and multiplicative double bounds
  for `n!` (`1 ≤ n`).

## References

* Gerhard Ramharter, Luca Q. Zamboni, *Continuants with equal values, a combinatorial approach*,
  arXiv:2105.09000 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Real

/-! ### Definitions and basic algebraic identities -/

/-- The real Binet kernel `(1 / 2 - 1 / t + 1 / (exp t - 1)) / t`, taking the totalized value `0`
at `t = 0`. -/
noncomputable def binetKernel (t : ℝ) : ℝ :=
  (1 / 2 - 1 / t + 1 / (exp t - 1)) / t

/-- Definitional unfolding of `Real.binetKernel`. -/
theorem binetKernel_def (t : ℝ) :
    binetKernel t = (1 / 2 - 1 / t + 1 / (exp t - 1)) / t := by
  rfl

@[simp, grind =]
theorem binetKernel_zero : binetKernel 0 = 0 := by
  simp [binetKernel_def]

@[simp, grind =]
theorem binetKernel_neg (t : ℝ) : binetKernel (-t) = binetKernel t := by
  by_cases ht : t = 0
  · subst ht; simp
  · have het : exp t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [exp_eq_one_iff] using ht)
    have hent : exp (-t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by simpa [exp_eq_one_iff] using neg_ne_zero.mpr ht)
    have hinv : 1 / (exp (-t) - 1) = -1 - 1 / (exp t - 1) := by
      have hpos : exp t ≠ 0 := (exp_pos t).ne'
      have h1m : 1 - exp t ≠ 0 := fun h ↦ het (by linarith)
      rw [exp_neg] at hent ⊢
      field_simp [hent, het, hpos, h1m]
      ring
    rw [binetKernel_def, binetKernel_def, hinv]
    field_simp [ht]
    ring

/-- The `M`-th truncated even-Bernoulli Taylor remainder of `Real.binetKernel`:
`binetKernel t - ∑ j ∈ Finset.range M, B_{2(j+1)} / (2(j+1))! * t ^ (2j)`. -/
noncomputable def binetKernelRem (M : ℕ) (t : ℝ) : ℝ :=
  binetKernel t -
    ∑ j ∈ Finset.range M,
      (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * t ^ (2 * j)

/-- Definitional unfolding of `Real.binetKernelRem`. -/
theorem binetKernelRem_def (M : ℕ) (t : ℝ) :
    binetKernelRem M t =
      binetKernel t -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * t ^ (2 * j) := by
  rfl

@[simp, grind =]
theorem binetKernelRem_zero (t : ℝ) : binetKernelRem 0 t = binetKernel t := by
  simp [binetKernelRem_def]

/-- Successor recurrence for the truncated Binet kernel remainder. -/
theorem binetKernelRem_succ (M : ℕ) (t : ℝ) :
    binetKernelRem (M + 1) t =
      binetKernelRem M t -
        (bernoulli (2 * (M + 1)) : ℝ) / ((2 * (M + 1)).factorial : ℝ) * t ^ (2 * M) := by
  simp only [binetKernelRem_def, Finset.sum_range_succ]
  ring

/-- Binet's Laplace integral `μ(w) = ∫_{t > 0} binetKernel t * exp (-w * t) dt`. -/
noncomputable def binetMu (w : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), binetKernel t * exp (-w * t)

/-- Definitional unfolding of `Real.binetMu`. -/
theorem binetMu_def (w : ℝ) :
    binetMu w = ∫ t in Set.Ioi (0 : ℝ), binetKernel t * exp (-w * t) := by
  rfl

/-- The logarithmic Stirling–Robbins remainder
`log n! - (n * log n - n + log (2 * π * n) / 2)`. -/
noncomputable def robbinsRem (n : ℕ) : ℝ :=
  log (n.factorial : ℝ) - ((n : ℝ) * log n - n + log (2 * Real.pi * n) / 2)

/-- Definitional unfolding of `Real.robbinsRem`. -/
theorem robbinsRem_def (n : ℕ) :
    robbinsRem n = log (n.factorial : ℝ) - ((n : ℝ) * log n - n + log (2 * Real.pi * n) / 2) := by
  rfl

@[simp, grind =]
theorem robbinsRem_zero : robbinsRem 0 = 0 := by
  simp [robbinsRem_def]

/-! ### Even Bernoulli signs, Mittag–Leffler series, and kernel enveloping bounds -/

/-- For every `j ≥ 1`, the even Bernoulli number `B_{2j}` satisfies
`0 < (-1) ^ (j + 1) * B_{2j}`. -/
theorem neg_one_pow_mul_bernoulli_two_mul_pos {j : ℕ} (hj : 1 ≤ j) :
    0 < (-1 : ℝ) ^ (j + 1) * (bernoulli (2 * j) : ℝ) := by
  have hj0 : j ≠ 0 := by omega
  have hzeta := hasSum_zeta_nat hj0
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (n : ℝ) ^ (2 * j) := fun _ ↦ by positivity
  have hpos_sum : 0 < (-1 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) *
      (bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ) := by
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * j) ≤
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * j) :=
      hzeta.summable.le_tsum 1 fun n _ ↦ hterm_nonneg n
    rw [hzeta.tsum_eq] at h1
    have h1' : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * j) = 1 := by simp
    linarith
  have hfac_pos : 0 < (2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) / ((2 * j).factorial : ℝ) := by
    positivity
  have hrew : (-1 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) *
      (bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ) =
      ((-1 : ℝ) ^ (j + 1) * (bernoulli (2 * j) : ℝ)) *
        ((2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    ring
  rw [hrew] at hpos_sum
  exact pos_of_mul_pos_left hpos_sum hfac_pos.le

private theorem abs_bernoulli_two_mul_succ (j : ℕ) :
    |(bernoulli (2 * (j + 1)) : ℝ)| = (-1 : ℝ) ^ j * (bernoulli (2 * (j + 1)) : ℝ) := by
  have hpos : 0 < (-1 : ℝ) ^ j * (bernoulli (2 * (j + 1)) : ℝ) := by
    have h := neg_one_pow_mul_bernoulli_two_mul_pos (j := j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    simpa [pow_add] using h
  rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem hasSum_two_div_two_pi_mul_pow (j : ℕ) :
    HasSum (fun n : ℕ ↦ (2 : ℝ) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (j + 1)))
      ((-1 : ℝ) ^ j * (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ)) := by
  have hzeta := hasSum_zeta_nat (k := j + 1) (Nat.succ_ne_zero j)
  have hshift : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 * (j + 1)))
      ((-1 : ℝ) ^ (j + 1 + 1) * (2 : ℝ) ^ (2 * (j + 1) - 1) * Real.pi ^ (2 * (j + 1)) *
        (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ)) := by
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (2 * (j + 1)) = 0 := by
      simp [zero_pow (by omega : 2 * (j + 1) ≠ 0)]
    simpa [h0] using (hasSum_nat_add_iff' 1).mpr hzeta
  have hscaled := hshift.mul_left (2 / (2 * Real.pi) ^ (2 * (j + 1)))
  have hpow2 : (2 : ℝ) ^ (2 * (j + 1)) = 2 * (2 : ℝ) ^ (2 * (j + 1) - 1) := by
    have hsub : 2 * (j + 1) = 1 + (2 * (j + 1) - 1) := by omega
    conv_lhs => rw [hsub, pow_add, pow_one]
  have hsign : (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j := by
    rw [pow_add, pow_add]; ring
  have hsum_eq : 2 / (2 * Real.pi) ^ (2 * (j + 1)) *
      ((-1 : ℝ) ^ (j + 1 + 1) * (2 : ℝ) ^ (2 * (j + 1) - 1) * Real.pi ^ (2 * (j + 1)) *
        (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ)) =
      (-1 : ℝ) ^ j * (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) := by
    rw [hsign, mul_pow, hpow2]
    have hpi : Real.pi ^ (2 * (j + 1)) ≠ 0 := pow_ne_zero _ pi_ne_zero
    have h2 : (2 : ℝ) ^ (2 * (j + 1) - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hpi, h2]
  rw [hsum_eq] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  rw [mul_pow]
  ring

/-- **Mittag–Leffler partial-fraction series for the Binet kernel**: for every `t > 0`,
`binetKernel t = ∑' n : ℕ, 2 / (t ^ 2 + (2 * π * (n + 1)) ^ 2)`. -/
theorem hasSum_binetKernel {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (2 : ℝ) / (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2))
      (binetKernel t) := by
  let z : ℂ := ((t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  have hz_im : 0 < z.im := by
    simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    positivity
  have hz_compl : z ∈ Complex.integerComplement := by
    rintro ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.intCast_im] at him
    linarith
  have hcot : HasSum (fun n : ℕ ↦ cotTerm z n)
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) :=
    (Summable.hasSum_iff_tendsto_nat (summable_cotTerm hz_compl)).mpr
      (tendsto_logDeriv_euler_cot_sub hz_compl)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hc_ne : (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI) htC
  have hlhs : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z =
      (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * (binetKernel t : ℂ) := by
    rw [Complex.cot_pi_eq_exp_ratio z]
    have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * z = -(t : ℂ) := by
      dsimp only [z]
      push_cast
      field_simp [hpi]
      ring_nf
      simp [Complex.I_sq]
    rw [hexp_arg]
    have het : Complex.exp (t : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (one_lt_exp_iff.mpr ht)).ne'
    have h1et : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have hratio : (Complex.exp (-(t : ℂ)) + 1) / (1 - Complex.exp (-(t : ℂ))) =
        1 + 2 / (Complex.exp (t : ℂ) - 1) := by
      have hmul : Complex.exp (-(t : ℂ)) * Complex.exp (t : ℂ) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      field_simp [h1et, het]
      linear_combination 2 * hmul
    rw [binetKernel_def]
    push_cast
    rw [← Complex.ofReal_exp]
    have hcot_simp : (Complex.exp (-(t : ℂ)) + 1) / (Complex.I * (1 - Complex.exp (-(t : ℂ)))) =
        (1 + 2 / (Complex.exp (t : ℂ) - 1)) / Complex.I := by
      rw [mul_comm Complex.I, ← div_div, hratio]
    rw [hcot_simp]
    dsimp only [z]
    push_cast
    field_simp [hpi, htC, hI, het]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hterm (n : ℕ) : cotTerm z n =
      (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
        (((2 : ℝ) / (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) : ℝ) : ℂ) := by
    rw [cotTerm_identity hz_compl n]
    have hden_pos : (0 : ℝ) < t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    have hdenC : ((t : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * ((n : ℂ) + 1)) ^ 2) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    have hz_sq : (z + ((n : ℂ) + 1)) * (z - ((n : ℂ) + 1)) =
        -((t : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * ((n : ℂ) + 1)) ^ 2) / (2 * (Real.pi : ℂ)) ^ 2 := by
      dsimp only [z]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hpi]
      linear_combination (t : ℂ) ^ 2 * hI2
    rw [hz_sq]
    dsimp only [z]
    push_cast
    field_simp [hpi, hdenC]
  have hscaled := hcot.mul_left ((-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))⁻¹)
  rw [hlhs, inv_mul_cancel_left₀ hc_ne] at hscaled
  have hreal_c : HasSum (fun n : ℕ ↦
      (((2 : ℝ) / (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) : ℝ) : ℂ))
      ((binetKernel t : ℝ) : ℂ) := by
    refine hscaled.congr_fun fun n ↦ ?_
    rw [hterm n, inv_mul_cancel_left₀ hc_ne]
  simpa only [Complex.ofReal_re] using Complex.hasSum_re hreal_c

private theorem geometric_binet_rem_identity (M : ℕ) {t a : ℝ} (ha : 0 < a) :
    1 / (t ^ 2 + a ^ 2) -
        ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j) / a ^ (2 * (j + 1)) =
      (-1 : ℝ) ^ M * t ^ (2 * M) / (a ^ (2 * M) * (t ^ 2 + a ^ 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    have hta : t ^ 2 + a ^ 2 ≠ 0 := by positivity
    have haM : a ^ (2 * M) ≠ 0 := pow_ne_zero _ ha.ne'
    have hpow_a : a ^ (2 * (M + 1)) = a ^ (2 * M) * a ^ 2 := by
      rw [mul_add, mul_one, pow_add]
    have hpow_t : t ^ (2 * (M + 1)) = t ^ (2 * M) * t ^ 2 := by
      rw [mul_add, mul_one, pow_add]
    rw [pow_succ, hpow_t, hpow_a]
    field_simp [hta, haM, ha.ne']
    ring

/-- Exact positive Mittag–Leffler remainder series for `(-1) ^ M * binetKernelRem M t`
(`M : ℕ`, `0 < t`). -/
theorem hasSum_neg_one_pow_mul_binetKernelRem (M : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum
      (fun n : ℕ ↦
        2 * t ^ (2 * M) /
          ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * M) *
            (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2)))
      ((-1 : ℝ) ^ M * binetKernelRem M t) := by
  have hterm_j (j : ℕ) :
      HasSum
        (fun n : ℕ ↦
          (-1 : ℝ) ^ j * (2 * t ^ (2 * j) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))))
        ((bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * t ^ (2 * j)) := by
    have h := (hasSum_two_div_two_pi_mul_pow j).mul_left ((-1 : ℝ) ^ j * t ^ (2 * j))
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    have hsum_eq : (-1 : ℝ) ^ j * t ^ (2 * j) *
        ((-1 : ℝ) ^ j * (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ)) =
        (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * t ^ (2 * j) := by
      calc
        (-1 : ℝ) ^ j * t ^ (2 * j) *
            ((-1 : ℝ) ^ j * (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ))
            = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              ((bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * t ^ (2 * j)) := by
              ring
        _ = (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * t ^ (2 * j) := by
              rw [hsign, one_mul]
    rw [hsum_eq] at h
    exact h.congr_fun fun n ↦ by ring
  have hfin : HasSum
      (fun n : ℕ ↦ ∑ j ∈ Finset.range M,
        (-1 : ℝ) ^ j * (2 * t ^ (2 * j) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))))
      (∑ j ∈ Finset.range M,
        (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) * t ^ (2 * j)) :=
    hasSum_sum fun j _ ↦ hterm_j j
  have hdiff := ((hasSum_binetKernel ht).sub hfin).mul_left ((-1 : ℝ) ^ M)
  rw [← binetKernelRem_def] at hdiff
  refine hdiff.congr_fun fun n ↦ ?_
  have ha : (0 : ℝ) < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
  have hgeom := geometric_binet_rem_identity M (t := t) ha
  have hpull : (2 : ℝ) / (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) -
      ∑ j ∈ Finset.range M,
        (-1 : ℝ) ^ j * (2 * t ^ (2 * j) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))) =
      2 * (1 / (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) -
        ∑ j ∈ Finset.range M,
          (-1 : ℝ) ^ j * t ^ (2 * j) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull, hgeom]
  have hsign : (-1 : ℝ) ^ M * (-1 : ℝ) ^ M = 1 := by
    rw [← mul_pow]; norm_num
  symm
  calc
    (-1 : ℝ) ^ M * (2 * ((-1 : ℝ) ^ M * t ^ (2 * M) /
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * M) *
          (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2))))
        = ((-1 : ℝ) ^ M * (-1 : ℝ) ^ M) *
          (2 * t ^ (2 * M) /
            ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * M) *
              (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2))) := by ring
    _ = 2 * t ^ (2 * M) /
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * M) *
          (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2)) := by rw [hsign, one_mul]

/-- Strict sign alternation of the truncated Binet kernel remainder for `0 < t`:
`0 < (-1) ^ M * binetKernelRem M t`. -/
theorem neg_one_pow_mul_binetKernelRem_pos (M : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < (-1 : ℝ) ^ M * binetKernelRem M t := by
  have hsum := hasSum_neg_one_pow_mul_binetKernelRem M ht
  have h0 : 0 < 2 * t ^ (2 * M) /
      ((2 * Real.pi * ((0 + 1 : ℕ) : ℝ)) ^ (2 * M) *
        (t ^ 2 + (2 * Real.pi * ((0 + 1 : ℕ) : ℝ)) ^ 2)) := by
    positivity
  have hle := hsum.summable.le_tsum 0 fun n _ ↦ by positivity
  rw [hsum.tsum_eq] at hle
  exact lt_of_lt_of_le h0 hle

/-- Strict enveloping upper bound on the truncated Binet kernel remainder for `0 < t`:
`(-1) ^ M * binetKernelRem M t < |B_{2(M+1)}| / (2(M+1))! * t ^ (2M)`. -/
theorem neg_one_pow_mul_binetKernelRem_lt (M : ℕ) {t : ℝ} (ht : 0 < t) :
    (-1 : ℝ) ^ M * binetKernelRem M t <
      |(bernoulli (2 * (M + 1)) : ℝ)| / ((2 * (M + 1)).factorial : ℝ) * t ^ (2 * M) := by
  have hrem := hasSum_neg_one_pow_mul_binetKernelRem M ht
  have hmaj : HasSum
      (fun n : ℕ ↦ 2 * t ^ (2 * M) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (M + 1)))
      (|(bernoulli (2 * (M + 1)) : ℝ)| / ((2 * (M + 1)).factorial : ℝ) * t ^ (2 * M)) := by
    have h := (hasSum_two_div_two_pi_mul_pow M).mul_right (t ^ (2 * M))
    rw [← abs_bernoulli_two_mul_succ M] at h
    exact h.congr_fun fun n ↦ by ring
  have hdiff := hmaj.sub hrem
  have hterm_pos (n : ℕ) :
      0 < 2 * t ^ (2 * M) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (M + 1)) -
        2 * t ^ (2 * M) /
          ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * M) *
            (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2)) := by
    have ha : (0 : ℝ) < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [sub_pos]
    have hpow : (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * (M + 1)) =
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (2 * M) * (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_add, mul_one, pow_add]
    rw [hpow]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left (by nlinarith) (by positivity))
  have hle := hdiff.summable.le_tsum 0 fun n _ ↦ (hterm_pos n).le
  rw [hdiff.tsum_eq] at hle
  linarith [hterm_pos 0]

/-- Non-strict enveloping upper bound on the truncated Binet kernel remainder for `0 < t`:
`(-1) ^ M * binetKernelRem M t ≤ |B_{2(M+1)}| / (2(M+1))! * t ^ (2M)`. -/
theorem neg_one_pow_mul_binetKernelRem_le (M : ℕ) {t : ℝ} (ht : 0 < t) :
    (-1 : ℝ) ^ M * binetKernelRem M t ≤
      |(bernoulli (2 * (M + 1)) : ℝ)| / ((2 * (M + 1)).factorial : ℝ) * t ^ (2 * M) :=
  (neg_one_pow_mul_binetKernelRem_lt M ht).le

/-- Positivity of the Binet kernel on `(0, ∞)`. -/
theorem binetKernel_pos {t : ℝ} (ht : 0 < t) : 0 < binetKernel t := by
  simpa using neg_one_pow_mul_binetKernelRem_pos 0 ht

/-- Strict upper bound `Real.binetKernel t < 1 / 12` for `0 < t`. -/
theorem binetKernel_lt {t : ℝ} (ht : 0 < t) : binetKernel t < 1 / 12 := by
  have h := neg_one_pow_mul_binetKernelRem_lt 0 ht
  simp only [pow_zero, one_mul, binetKernelRem_zero, zero_add, mul_one, mul_zero,
    bernoulli_two, Nat.factorial_two, Rat.cast_inv, Rat.cast_ofNat, Nat.cast_ofNat] at h
  norm_num at h
  exact h

/-- Upper bound `Real.binetKernel t ≤ 1 / 12` for `0 < t`. -/
theorem binetKernel_le {t : ℝ} (ht : 0 < t) : binetKernel t ≤ 1 / 12 :=
  (binetKernel_lt ht).le

/-! ### Binet's first integral formula for `log Γ` -/

private theorem integrableOn_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ exp (-w * t)) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0

private theorem integral_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), exp (-w * t) = 1 / w := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hw) 0
  simp only [mul_zero, exp_zero, neg_div, one_div] at h
  simpa [neg_mul, one_div] using h

/-- Integrability of `t ↦ binetKernel t * exp (-w * t)` on `(0, ∞)` for `0 < w`. -/
theorem integrableOn_binetKernel_mul_exp {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t ↦ binetKernel t * exp (-w * t)) (Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ ↦ binetKernel t * exp (-w * t)) := by
    rw [show binetKernel = fun t ↦ (1 / 2 - 1 / t + 1 / (exp t - 1)) / t from
      funext binetKernel_def]
    fun_prop
  refine ((integrableOn_exp_neg_mul_Ioi hw).const_mul (1 / 12 : ℝ)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (binetKernel_pos ht) (exp_pos _))]
  exact mul_le_mul_of_nonneg_right (binetKernel_le ht) (exp_nonneg _)

private theorem setIntegral_Ioi_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support f ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne'
    rw [hsupp, volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
  · exact hint

/-- Positivity of Binet's Laplace integral `0 < binetMu w` for `0 < w`. -/
theorem binetMu_pos {w : ℝ} (hw : 0 < w) : 0 < binetMu w := by
  rw [binetMu_def]
  exact setIntegral_Ioi_pos (integrableOn_binetKernel_mul_exp hw) fun t ht ↦
    mul_pos (binetKernel_pos ht) (exp_pos _)

/-- Strict upper bound `binetMu w < 1 / (12 * w)` for `0 < w`. -/
theorem binetMu_lt_inv_twelve_mul {w : ℝ} (hw : 0 < w) : binetMu w < 1 / (12 * w) := by
  have hint_top : IntegrableOn (fun t : ℝ ↦ (1 / 12 : ℝ) * exp (-w * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hw).const_mul (1 / 12)
  have hint_diff : IntegrableOn (fun t : ℝ ↦ (1 / 12 - binetKernel t) * exp (-w * t)) (Ioi 0) :=
    (hint_top.sub (integrableOn_binetKernel_mul_exp hw)).congr_fun (fun _ _ ↦ by dsimp; ring)
      measurableSet_Ioi
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), (1 / 12 - binetKernel t) * exp (-w * t) :=
    setIntegral_Ioi_pos hint_diff fun t ht ↦ mul_pos (sub_pos.mpr (binetKernel_lt ht)) (exp_pos _)
  have heq : ∫ t in Ioi (0 : ℝ), (1 / 12 - binetKernel t) * exp (-w * t) =
      1 / (12 * w) - binetMu w := by
    have hsplit : ∫ t in Ioi (0 : ℝ), (1 / 12 - binetKernel t) * exp (-w * t) =
        (∫ t in Ioi (0 : ℝ), (1 / 12 : ℝ) * exp (-w * t)) -
          ∫ t in Ioi (0 : ℝ), binetKernel t * exp (-w * t) := by
      rw [← integral_sub hint_top (integrableOn_binetKernel_mul_exp hw)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hsplit, integral_const_mul, integral_exp_neg_mul_Ioi hw, ← binetMu_def]
    ring
  linarith

private theorem integrableOn_frullani_exp_step {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ (exp (-w * t) - exp (-(w + 1) * t)) / t) (Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ ↦ (exp (-w * t) - exp (-(w + 1) * t)) / t) := by fun_prop
  refine (integrableOn_exp_neg_mul_Ioi hw).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hsub_nn : 0 ≤ exp (-w * t) - exp (-(w + 1) * t) :=
    sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsub_nn ht.le), div_le_iff₀ ht]
  have hfac : exp (-w * t) - exp (-(w + 1) * t) = exp (-w * t) * (1 - exp (-t)) := by
    rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
  rw [hfac]
  have h1 : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  exact mul_le_mul_of_nonneg_left h1 (exp_nonneg _)

private theorem integral_frullani_exp_step {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), (exp (-w * t) - exp (-(w + 1) * t)) / t = log ((w + 1) / w) := by
  have hf : LocallyIntegrableOn (fun x : ℝ ↦ exp (-x)) (Ioi 0) :=
    (by fun_prop : Continuous fun x : ℝ ↦ exp (-x)).locallyIntegrable.locallyIntegrableOn _
  have hL : Tendsto (fun x : ℝ ↦ exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ exp (-x)) (𝓝 0) (𝓝 (exp (-0))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ exp (-x)).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun x : ℝ ↦ exp (-x)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹ • (exp (-(w * x)) - exp (-((w + 1) * x)))) (Ioi 0) :=
    (integrableOn_frullani_exp_step hw).congr_fun
      (fun t _ ↦ by simp only [smul_eq_mul, div_eq_inv_mul, neg_mul]) measurableSet_Ioi
  have hfr := Frullani.integral_Ioi_eq hf hw (by linarith : 0 < w + 1) hL hR hint
  simp only [sub_zero, smul_eq_mul, mul_one] at hfr
  rw [← hfr]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    simp only [div_eq_inv_mul, neg_mul]

/-- Unit-shift functional equation of Binet's Laplace integral for `0 < w`:
`binetMu w - binetMu (w + 1) = (w + 1 / 2) * log ((w + 1) / w) - 1`. -/
theorem binetMu_sub_add_one {w : ℝ} (hw : 0 < w) :
    binetMu w - binetMu (w + 1) = (w + 1 / 2) * log ((w + 1) / w) - 1 := by
  have hw1 : 0 < w + 1 := by linarith
  let H : ℝ → ℝ := fun t ↦ (exp (-w * t) - exp (-(w + 1) * t)) / t
  let g : ℝ → ℝ := fun t ↦
    binetKernel t * (exp (-w * t) - exp (-(w + 1) * t)) - (w + 1 / 2) * H t
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt H (g t) t := by
    have hnum : HasDerivAt (fun u : ℝ ↦ exp (-w * u) - exp (-(w + 1) * u))
        (-w * exp (-w * t) - -(w + 1) * exp (-(w + 1) * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (-w * u)) (exp (-w * t) * (-w)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-w)).exp
      have h2 : HasDerivAt (fun u : ℝ ↦ exp (-(w + 1) * u)) (exp (-(w + 1) * t) * -(w + 1)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(w + 1))).exp
      exact (h1.sub h2).congr_deriv (by ring)
    refine (hnum.div (hasDerivAt_id t) ht.ne').congr_deriv ?_
    have het : exp t - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr ht)).ne'
    dsimp only [g, H]
    rw [binetKernel_def]
    simp only [id, neg_mul]
    have hrel : exp (-(t * (w + 1))) * exp t = exp (-(w * t)) := by
      rw [← exp_add]; congr 1; ring
    field_simp [ht.ne', het]
    linear_combination (2 * t) * hrel
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ binetKernel t * (exp (-w * t) - exp (-(w + 1) * t)))
      (Ioi 0) :=
    ((integrableOn_binetKernel_mul_exp hw).sub (integrableOn_binetKernel_mul_exp hw1)).congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hint_fr : IntegrableOn (fun t : ℝ ↦ (w + 1 / 2) * H t) (Ioi 0) :=
    (integrableOn_frullani_exp_step hw).const_mul (w + 1 / 2)
  have hint_g : IntegrableOn g (Ioi 0) := hint_lhs.sub hint_fr
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 1) := by
    have hnum_deriv : HasDerivAt (fun u : ℝ ↦ exp (-w * u) - exp (-(w + 1) * u)) 1 0 := by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (-w * u)) (-w) 0 := by
        simpa [mul_zero, exp_zero] using ((hasDerivAt_id (0 : ℝ)).const_mul (-w)).exp
      have h2 : HasDerivAt (fun u : ℝ ↦ exp (-(w + 1) * u)) (-(w + 1)) 0 := by
        simpa [mul_zero, exp_zero] using ((hasDerivAt_id (0 : ℝ)).const_mul (-(w + 1))).exp
      exact (h1.sub h2).congr_deriv (by ring)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hnum_deriv
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t (ht : 0 < t) ↦
      Set.mem_compl_singleton_iff.mpr ht.ne'
    refine (hslope.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_field, H, mul_zero, exp_zero, sub_self, sub_zero]
  have hH_top : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hw))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hfac : exp (-w * t) - exp (-(w + 1) * t) = exp (-w * t) * (1 - exp (-t)) := by
        rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
      dsimp only [H, Function.comp_apply]
      rw [div_le_iff₀ ht, hfac, neg_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-t)]) (exp_nonneg _)
  have hint_g_eq : ∫ t in Ioi (0 : ℝ), g t = -1 := by
    have h_eps (ε : ℝ) (hε : 0 < ε) : ∫ t in Ioi ε, g t = -H ε := by
      have hint_eps : IntegrableOn g (Ioi ε) := hint_g.mono_set (Ioi_subset_Ioi hε.le)
      have h_int_lim : Tendsto (fun R : ℝ ↦ ∫ t in ε..R, g t) atTop (𝓝 (∫ t in Ioi ε, g t)) :=
        intervalIntegral_tendsto_integral_Ioi ε hint_eps tendsto_id
      have h_ftc : (fun R : ℝ ↦ ∫ t in ε..R, g t) =ᶠ[atTop] fun R : ℝ ↦ H R - H ε := by
        filter_upwards [eventually_ge_atTop ε] with R hR
        have hderiv_u : ∀ t ∈ uIcc ε R, HasDerivAt H (g t) t := fun t ht ↦ by
          rw [uIcc_of_le hR] at ht
          exact hderiv t (lt_of_lt_of_le hε ht.1)
        have hint_u : IntervalIntegrable g volume ε R :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
            (hint_g.mono_set fun t ht ↦ lt_trans hε ht.1)
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u
      have h_sub_lim : Tendsto (fun R : ℝ ↦ H R - H ε) atTop (𝓝 (0 - H ε)) :=
        hH_top.sub tendsto_const_nhds
      rw [zero_sub] at h_sub_lim
      exact tendsto_nhds_unique h_int_lim (h_sub_lim.congr' h_ftc.symm)
    have h_prim := hint_g.continuousWithinAt_Ici_primitive_Ioi.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have h_neg : Tendsto (fun ε : ℝ ↦ -H ε) (𝓝[>] 0) (𝓝 (-1)) := hH_zero.neg
    have h_eq : (fun ε : ℝ ↦ ∫ t in Ioi ε, g t) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ -H ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε using h_eps ε hε
    exact tendsto_nhds_unique h_prim (h_neg.congr' h_eq.symm)
  have hmu_diff : binetMu w - binetMu (w + 1) =
      ∫ t in Ioi (0 : ℝ), binetKernel t * (exp (-w * t) - exp (-(w + 1) * t)) := by
    rw [binetMu_def, binetMu_def,
      ← integral_sub (integrableOn_binetKernel_mul_exp hw) (integrableOn_binetKernel_mul_exp hw1)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hsplit : ∫ t in Ioi (0 : ℝ), g t =
      (∫ t in Ioi (0 : ℝ), binetKernel t * (exp (-w * t) - exp (-(w + 1) * t))) -
        ∫ t in Ioi (0 : ℝ), (w + 1 / 2) * H t :=
    integral_sub hint_lhs hint_fr
  rw [hint_g_eq, ← hmu_diff, integral_const_mul, integral_frullani_exp_step hw] at hsplit
  linarith

private theorem abs_log_Gamma_sub_stirling_le_two_div {u : ℝ} (hu : 0 < u) :
    |log (Gamma u) - ((u - 1 / 2) * log u - u + log (2 * Real.pi) / 2)| ≤ 2 / u := by
  have hst := TauCeti.norm_stirlingRemainder_lt (Complex.ofReal_mem_slitPlane.mpr hu)
  rw [TauCeti.stirlingRemainder_ofReal hu, Complex.norm_real, Real.norm_eq_abs,
    Complex.arg_ofReal_of_nonneg hu.le, zero_div, cos_zero, one_pow, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hu.le] at hst
  have hle : 1 / (12 * u) ≤ 2 / u := by
    rw [div_le_div_iff₀ (by positivity) hu]
    linarith
  exact hst.le.trans hle

/-- **Binet's first integral formula** for `Real.log (Real.Gamma w)` (`0 < w`):
`log (Gamma w) = (w - 1 / 2) * log w - w + log (2 * π) / 2 + binetMu w`. -/
theorem log_Gamma_eq_binetMu {w : ℝ} (hw : 0 < w) :
    log (Gamma w) = (w - 1 / 2) * log w - w + log (2 * Real.pi) / 2 + binetMu w := by
  let D : ℝ → ℝ := fun u ↦
    log (Gamma u) - ((u - 1 / 2) * log u - u + log (2 * Real.pi) / 2) - binetMu u
  have hstep {u : ℝ} (hu : 0 < u) : D u = D (u + 1) := by
    have hu1 : 0 < u + 1 := by linarith
    have hgam : log (Gamma (u + 1)) = log u + log (Gamma u) := by
      rw [Gamma_add_one hu.ne', log_mul hu.ne' (Gamma_pos_of_pos hu).ne']
    have hlog_div : log ((u + 1) / u) = log (u + 1) - log u := log_div hu1.ne' hu.ne'
    have hmu := binetMu_sub_add_one hu
    rw [hlog_div] at hmu
    dsimp only [D]
    linarith
  have hshift (N : ℕ) : D w = D (w + N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, Nat.cast_succ, ← add_assoc, hstep (by positivity)]
  have hlim : Tendsto (fun N : ℕ ↦ D (w + N)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun N : ℕ ↦ (2 + 1 / 12 : ℝ) / (w + N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop w tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun N ↦ ?_) hbd
    have hu : 0 < w + (N : ℝ) := by positivity
    rw [Real.norm_eq_abs]
    have h1 := abs_log_Gamma_sub_stirling_le_two_div hu
    have h2 : |binetMu (w + N)| ≤ (1 / 12 : ℝ) / (w + N) := by
      rw [abs_of_pos (binetMu_pos hu)]
      exact (binetMu_lt_inv_twelve_mul hu).le.trans_eq (by field_simp [hu.ne'])
    calc
      |D (w + N)| ≤ |log (Gamma (w + N)) -
          (((w + N) - 1 / 2) * log (w + N) - (w + N) + log (2 * Real.pi) / 2)| +
            |binetMu (w + N)| := abs_sub _ _
      _ ≤ 2 / (w + N) + (1 / 12 : ℝ) / (w + N) := add_le_add h1 h2
      _ = (2 + 1 / 12 : ℝ) / (w + N) := by ring
  have hD0 : D w = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun N ↦ (hshift N).symm)
  dsimp only [D] at hD0
  linarith

/-! ### Laplace remainder and strict enveloping property of the Stirling series -/

private theorem integrableOn_pow_mul_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-w * t)) (Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hw
  exact h.congr_fun (fun t _ ↦ by
    dsimp only
    rw [add_sub_cancel_right, rpow_natCast, neg_mul]) measurableSet_Ioi

private theorem integral_pow_mul_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * exp (-w * t) = (k.factorial : ℝ) / w ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hw
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * exp (-w * t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) + 1 - 1) * exp (-(w * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [add_sub_cancel_right, rpow_natCast, neg_mul]
  rw [hcongr, h, Gamma_nat_eq_factorial, one_div, inv_rpow hw.le,
    show w ^ ((k : ℝ) + 1) = w ^ (k + 1) by exact_mod_cast rpow_natCast w (k + 1), div_eq_inv_mul]

private theorem factorial_two_mul_succ_eq (j : ℕ) :
    ((2 * (j + 1)).factorial : ℝ) =
      ((2 * (j + 1) : ℝ) * (2 * j + 1)) * ((2 * j).factorial : ℝ) := by
  have hnat : (2 * (j + 1)).factorial = (2 * (j + 1)) * (2 * j + 1) * (2 * j).factorial := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  exact_mod_cast hnat

private theorem integral_div_factorial_mul_pow_exp {w : ℝ} (hw : 0 < w) (c : ℝ) (j : ℕ) :
    ∫ t in Ioi (0 : ℝ), c / ((2 * (j + 1)).factorial : ℝ) * (t ^ (2 * j) * exp (-w * t)) =
      c / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1)) := by
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi hw (2 * j),
    factorial_two_mul_succ_eq j]
  have hfac : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hwpow : w ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hw.ne'
  have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h2j2 : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
  field_simp [hfac, hwpow, h2j1, h2j2]

/-- Integrability of `t ↦ binetKernelRem M t * exp (-w * t)` on `(0, ∞)` for `0 < w`. -/
theorem integrableOn_binetKernelRem_mul_exp {w : ℝ} (hw : 0 < w) (M : ℕ) :
    IntegrableOn (fun t ↦ binetKernelRem M t * exp (-w * t)) (Ioi 0) := by
  have hsum_int : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ Finset.range M,
        (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) *
          (t ^ (2 * j) * exp (-w * t))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦
      (integrableOn_pow_mul_exp_neg_mul_Ioi hw (2 * j)).const_mul _
  refine ((integrableOn_binetKernel_mul_exp hw).sub hsum_int).congr_fun (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [Pi.sub_apply, binetKernelRem_def, sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Laplace integral formula for the `M`-th Stirling truncation remainder of `Real.binetMu`
(`0 < w`). -/
theorem binetMu_sub_sum_eq_integral_binetKernelRem {w : ℝ} (hw : 0 < w) (M : ℕ) :
    binetMu w -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1)) =
      ∫ t in Set.Ioi (0 : ℝ), binetKernelRem M t * exp (-w * t) := by
  have hterm_int (j : ℕ) :
      IntegrableOn
        (fun t : ℝ ↦
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) *
            (t ^ (2 * j) * exp (-w * t))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi hw (2 * j)).const_mul _
  have hsum_int : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ Finset.range M,
        (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) *
          (t ^ (2 * j) * exp (-w * t))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ hterm_int j
  have hcongr : ∫ t in Ioi (0 : ℝ), binetKernelRem M t * exp (-w * t) =
      ∫ t in Ioi (0 : ℝ),
        (binetKernel t * exp (-w * t) -
          ∑ j ∈ Finset.range M,
            (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) *
              (t ^ (2 * j) * exp (-w * t))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [binetKernelRem_def, sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, integral_sub (integrableOn_binetKernel_mul_exp hw) hsum_int, ← binetMu_def,
    integral_finsetSum _ fun j _ ↦ hterm_int j]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (integral_div_factorial_mul_pow_exp hw _ j).symm

/-- Strict sign alternation of the `M`-th Stirling remainder of `Real.binetMu` (`0 < w`). -/
theorem neg_one_pow_mul_binetMu_sub_sum_pos {w : ℝ} (hw : 0 < w) (M : ℕ) :
    0 < (-1 : ℝ) ^ M *
      (binetMu w -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1))) := by
  rw [binetMu_sub_sum_eq_integral_binetKernelRem hw M, ← integral_const_mul]
  refine setIntegral_Ioi_pos ((integrableOn_binetKernelRem_mul_exp hw M).const_mul _) fun t ht ↦ ?_
  rw [← mul_assoc]
  exact mul_pos (neg_one_pow_mul_binetKernelRem_pos M ht) (exp_pos _)

/-- Strict enveloping upper bound on the `M`-th Stirling truncation error of `Real.binetMu`
(`0 < w`): the error has the same sign as, and strictly smaller magnitude than, the first omitted
term. -/
theorem abs_binetMu_sub_sum_lt {w : ℝ} (hw : 0 < w) (M : ℕ) :
    |binetMu w -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1))| <
      |(bernoulli (2 * (M + 1)) : ℝ)| / ((2 * (M + 1)) * (2 * M + 1) * w ^ (2 * M + 1)) := by
  have hpos := neg_one_pow_mul_binetMu_sub_sum_pos hw M
  have habs : |binetMu w -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1))| =
      (-1 : ℝ) ^ M * (binetMu w -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1))) := by
    rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs, binetMu_sub_sum_eq_integral_binetKernelRem hw M, ← integral_const_mul]
  let c : ℝ := |(bernoulli (2 * (M + 1)) : ℝ)| / ((2 * (M + 1)).factorial : ℝ)
  have hint_maj : IntegrableOn (fun t : ℝ ↦ c * (t ^ (2 * M) * exp (-w * t))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi hw (2 * M)).const_mul c
  have hint_rem : IntegrableOn
      (fun t : ℝ ↦ (-1 : ℝ) ^ M * (binetKernelRem M t * exp (-w * t))) (Ioi 0) :=
    (integrableOn_binetKernelRem_mul_exp hw M).const_mul _
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ (c * t ^ (2 * M) - (-1 : ℝ) ^ M * binetKernelRem M t) * exp (-w * t))
      (Ioi 0) :=
    (hint_maj.sub hint_rem).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hgap_pos : 0 < ∫ t in Ioi (0 : ℝ),
      (c * t ^ (2 * M) - (-1 : ℝ) ^ M * binetKernelRem M t) * exp (-w * t) :=
    setIntegral_Ioi_pos hint_diff fun t ht ↦
      mul_pos (sub_pos.mpr (neg_one_pow_mul_binetKernelRem_lt M ht)) (exp_pos _)
  have hsplit : ∫ t in Ioi (0 : ℝ),
        (c * t ^ (2 * M) - (-1 : ℝ) ^ M * binetKernelRem M t) * exp (-w * t) =
      (∫ t in Ioi (0 : ℝ), c * (t ^ (2 * M) * exp (-w * t))) -
        ∫ t in Ioi (0 : ℝ), (-1 : ℝ) ^ M * (binetKernelRem M t * exp (-w * t)) := by
    rw [← integral_sub hint_maj hint_rem]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hsplit, integral_div_factorial_mul_pow_exp hw _ M] at hgap_pos
  linarith

/-- Enveloping error bound for the `M`-th Stirling truncation of `Real.binetMu` (`0 < w`). -/
theorem abs_binetMu_sub_sum_le {w : ℝ} (hw : 0 < w) (M : ℕ) :
    |binetMu w -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1))| ≤
      |(bernoulli (2 * (M + 1)) : ℝ)| / ((2 * (M + 1)) * (2 * M + 1) * w ^ (2 * M + 1)) :=
  (abs_binetMu_sub_sum_lt hw M).le

/-- Unshifted Stirling asymptotic series truncation bound for `Real.log (Real.Gamma w)` (`0 < w`,
`M : ℕ`). -/
theorem abs_log_Gamma_sub_stirling_sum_le {w : ℝ} (hw : 0 < w) (M : ℕ) :
    |log (Gamma w) -
        ((w - 1 / 2) * log w - w + log (2 * Real.pi) / 2 +
          ∑ j ∈ Finset.range M,
            (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1)))| ≤
      |(bernoulli (2 * (M + 1)) : ℝ)| / ((2 * (M + 1)) * (2 * M + 1) * w ^ (2 * M + 1)) := by
  have hrew : log (Gamma w) -
      ((w - 1 / 2) * log w - w + log (2 * Real.pi) / 2 +
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1))) =
      binetMu w -
        ∑ j ∈ Finset.range M,
          (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1)) := by
    rw [log_Gamma_eq_binetMu hw]
    ring
  rw [hrew]
  exact abs_binetMu_sub_sum_le hw M

/-! ### Robbins's double inequality for `n!` -/

/-- For every `n ≥ 1`, the logarithmic Robbins remainder `Real.robbinsRem n` coincides with
Binet's Laplace integral `Real.binetMu n`. -/
theorem robbinsRem_eq_binetMu {n : ℕ} (hn : 1 ≤ n) : robbinsRem n = binetMu n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hgam : log (n.factorial : ℝ) = log (n : ℝ) + log (Gamma n) := by
    rw [← Gamma_nat_eq_factorial, Gamma_add_one hn_pos.ne',
      log_mul hn_pos.ne' (Gamma_pos_of_pos hn_pos).ne']
  have hlog_mul : log (2 * Real.pi * (n : ℝ)) = log (2 * Real.pi) + log n :=
    log_mul (by positivity) hn_pos.ne'
  rw [robbinsRem_def, hgam, log_Gamma_eq_binetMu hn_pos, hlog_mul]
  ring

/-- Robbins's logarithmic lower bound `1 / (12 * n + 1) < robbinsRem n` for `1 ≤ n`. -/
theorem one_div_twelve_mul_add_one_lt_robbinsRem {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) < robbinsRem n := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  rw [robbinsRem_eq_binetMu hn]
  have h2 := neg_one_pow_mul_binetMu_sub_sum_pos hn_pos 2
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, hb4] at h2
  norm_num at h2
  have h2' : 1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) < binetMu n := by
    have heq : 1 / 6 / (2 * (n : ℝ)) + -(1 / 30) / (12 * (n : ℝ) ^ 3) =
        1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) := by ring
    linarith
  have halg : 1 / (12 * (n : ℝ) + 1) < 1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3) := by
    have hdiff : (1 / (12 * (n : ℝ)) - 1 / (360 * (n : ℝ) ^ 3)) - 1 / (12 * (n : ℝ) + 1) =
        (30 * (n : ℝ) ^ 2 - 12 * (n : ℝ) - 1) / (360 * (n : ℝ) ^ 3 * (12 * (n : ℝ) + 1)) := by
      field_simp [hn_pos.ne', (by positivity : (12 * (n : ℝ) + 1) ≠ 0)]
      ring
    have hnum : (0 : ℝ) < 30 * (n : ℝ) ^ 2 - 12 * (n : ℝ) - 1 := by nlinarith
    have hden : (0 : ℝ) < 360 * (n : ℝ) ^ 3 * (12 * (n : ℝ) + 1) := by positivity
    linarith [div_pos hnum hden]
  exact halg.trans h2'

/-- Robbins's logarithmic upper bound `robbinsRem n < 1 / (12 * n)` for `1 ≤ n`. -/
theorem robbinsRem_lt_one_div_twelve_mul {n : ℕ} (hn : 1 ≤ n) :
    robbinsRem n < 1 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [robbinsRem_eq_binetMu hn]
  exact binetMu_lt_inv_twelve_mul hn_pos

private theorem exp_stirling_main_eq {n : ℕ} (hn : 1 ≤ n) :
    exp ((n : ℝ) * log n - n + log (2 * Real.pi * n) / 2) =
      sqrt (2 * Real.pi * n) * ((n : ℝ) / exp 1) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : exp (log (2 * Real.pi * n) / 2) = sqrt (2 * Real.pi * n) := by
    have hsq : exp (log (2 * Real.pi * n) / 2) ^ 2 = sqrt (2 * Real.pi * n) ^ 2 := by
      rw [← exp_natCast_mul,
        show (2 : ℕ) * (log (2 * Real.pi * n) / 2) = log (2 * Real.pi * n) by push_cast; ring,
        exp_log (by positivity), sq_sqrt (by positivity)]
    exact (sq_eq_sq₀ (exp_nonneg _) (sqrt_nonneg _)).mp hsq
  have h2 : exp ((n : ℝ) * log n - n) = ((n : ℝ) / exp 1) ^ n := by
    rw [show (n : ℝ) * log n - n = (n : ℕ) * (log n - 1) by ring, exp_natCast_mul, exp_sub,
      exp_log hn_pos]
  rw [exp_add, h1, h2, mul_comm]

/-- **Robbins's lower bound** for factorials (`1 ≤ n`):
`√(2 * π * n) * (n / e) ^ n * exp (1 / (12 * n + 1)) < n!`. -/
theorem stirling_robbins_lt_factorial {n : ℕ} (hn : 1 ≤ n) :
    sqrt (2 * Real.pi * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ) + 1)) <
      (n.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlt := one_div_twelve_mul_add_one_lt_robbinsRem hn
  rw [robbinsRem_def] at hlt
  have hexp := exp_lt_exp.mpr (show (n : ℝ) * log n - n + log (2 * Real.pi * n) / 2 +
      1 / (12 * (n : ℝ) + 1) < log (n.factorial : ℝ) by linarith)
  rw [exp_add, exp_stirling_main_eq hn, exp_log hfac_pos] at hexp
  exact hexp

/-- **Robbins's upper bound** for factorials (`1 ≤ n`):
`n! < √(2 * π * n) * (n / e) ^ n * exp (1 / (12 * n))`. -/
theorem factorial_lt_stirling_robbins {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) <
      sqrt (2 * Real.pi * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ))) := by
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlt := robbinsRem_lt_one_div_twelve_mul hn
  rw [robbinsRem_def] at hlt
  have hexp := exp_lt_exp.mpr (show log (n.factorial : ℝ) <
      (n : ℝ) * log n - n + log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ)) by linarith)
  rw [exp_add, exp_stirling_main_eq hn, exp_log hfac_pos] at hexp
  exact hexp

end Real
