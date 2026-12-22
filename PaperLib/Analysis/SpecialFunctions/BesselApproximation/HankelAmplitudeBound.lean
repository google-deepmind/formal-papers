module

public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import Mathlib.RingTheory.Binomial

/-!
# Complex Hankel Partial Sums, Contiguous Remainder Recurrences, and Weber–Watson Bounds

Quantitative Weber–Watson complex-amplitude and real-remainder infrastructure for Hankel's
asymptotic expansion of `Real.besselJ`:

1. **Complex Hankel partial sum and $K$-term remainder**: `Complex.hankelPartialSum ν K x` and
   `Real.hankelRemainder ν K x`, generalizing the even-length trigonometric approximation
   `Real.hankelCosApprox` to arbitrary truncation length `K : ℕ`.
2. **Trigonometric bridge and contiguous order-shift recurrences**: even-truncation decomposition
   `S_{2 M}(ν, x) = P_M(ν, x) + i Q_M(ν, x)` identifying `E_{2 M}(ν, x)` with
   `J_ν(x) - hankelCosApprox ν M x`, the pole-free contiguous Hankel-coefficient identity
   `a_{k + 1}(ν + 1) - a_{k + 1}(ν - 1) = 2 ν a_k(ν)`, and the three-term contiguous remainder
   recurrence `E_{K + 1}(ν, x) = 2 (ν - 1) / x * E_K(ν - 1, x) - E_{K + 1}(ν - 2, x)` for `0 < x`.
3. **Weber–Watson binomial Taylor and complex amplitude bounds**: sharp Taylor remainder bound
   `‖(1 + i t)^α - ∑_{k < m} (Ring.choose α k) (i t)^k‖ ≤ |Ring.choose α m| * t^m` for `α ≤ m`
   and `0 ≤ t`, quantitative Watson amplitude error bound
   `‖A_ν(x) - S_m(ν, x)‖ ≤ |a_m(ν)| * (x^m)⁻¹` and real remainder bound
   `|E_m(ν, x)| ≤ √(2 / (π x)) * |a_m(ν)| * (x^m)⁻¹` on `-1 / 2 < ν ≤ m + 1 / 2` and `0 < x`,
   together with concrete half-integer vanishing, order-`0` cosine bounds, and threshold-sharpness
   counterexamples.

## Main declarations

* `Complex.hankelPartialSum`, `Complex.hankelPartialSum_def`, `Complex.hankelPartialSum_zero`,
  `Complex.hankelPartialSum_succ`, `Complex.hankelPartialSum_one`,
  `Complex.hankelPartialSum_neg_order`, `Complex.hankelPartialSum_two_mul`.
* `Real.hankelRemainder`, `Real.hankelRemainder_def`, `Real.hankelRemainder_zero`,
  `Real.hankelRemainder_one`, `Real.sqrt_mul_re_hankelPartialSum_two_mul`,
  `Real.hankelRemainder_two_mul`.
* `Real.hankelCoeff_succ_add_one_sub_sub_one`, `Real.hankelRemainder_succ_rec`.
* `Complex.norm_one_add_I_mul_cpow_sub_sum_le`,
  `Complex.norm_hankelAmplitude_sub_hankelPartialSum_le`,
  `Real.hankelRemainder_eq_sqrt_mul_re_sub`, `Real.abs_hankelRemainder_le_sqrt_mul_norm_sub`,
  `Real.abs_hankelRemainder_le_of_le`.
* `Real.hankelRemainder_one_half`, `Real.hankelRemainder_one_half_one`,
  `Real.hankelRemainder_zero_one`, `Real.abs_besselJ_zero_sub_sqrt_mul_cos_le`,
  `Complex.lt_norm_one_add_I_cpow_one_sub_sum_zero`,
  `Complex.lt_norm_hankelAmplitude_three_halves_sub_zero`.

## References

* Paul G. Beckman, Michael O’Neil, *A Nonuniform Fast Hankel Transform*, arXiv:2411.09583 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Polynomial
open scoped Nat Topology Real

/-! ### Complex Hankel partial sum and general $K$-term remainder -/

namespace Complex

/-- Complex Hankel asymptotic partial sum
`S_K(ν, x) = ∑_{k = 0}^{K - 1} i^k a_k(ν) x^{-k}` of order `ν` and truncation length `K`. -/
def hankelPartialSum (ν : ℝ) (K : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range K, I ^ k * (Real.hankelCoeff ν k : ℂ) * ((x ^ k : ℝ)⁻¹ : ℂ)

/-- Unfolding formula for `Complex.hankelPartialSum`. -/
theorem hankelPartialSum_def (ν : ℝ) (K : ℕ) (x : ℝ) :
    hankelPartialSum ν K x =
      ∑ k ∈ Finset.range K, I ^ k * (Real.hankelCoeff ν k : ℂ) * ((x ^ k : ℝ)⁻¹ : ℂ) := by rfl

@[simp, grind =]
theorem hankelPartialSum_zero (ν x : ℝ) : hankelPartialSum ν 0 x = 0 := by
  simp [hankelPartialSum_def]

/-- Step expansion `S_{K + 1}(ν, x) = S_K(ν, x) + i^K a_K(ν) x^{-K}` for
`Complex.hankelPartialSum`. -/
theorem hankelPartialSum_succ (ν : ℝ) (K : ℕ) (x : ℝ) :
    hankelPartialSum ν (K + 1) x =
      hankelPartialSum ν K x + I ^ K * (Real.hankelCoeff ν K : ℂ) * ((x ^ K : ℝ)⁻¹ : ℂ) := by
  simp [hankelPartialSum_def, Finset.sum_range_succ]

/-- Leading one-term evaluation `S_1(ν, x) = 1` for all `ν, x : ℝ`. -/
theorem hankelPartialSum_one (ν x : ℝ) : hankelPartialSum ν 1 x = 1 := by
  rw [hankelPartialSum_succ, hankelPartialSum_zero]; simp

@[simp, grind =]
theorem hankelPartialSum_neg_order (ν : ℝ) (K : ℕ) (x : ℝ) :
    hankelPartialSum (-ν) K x = hankelPartialSum ν K x := by
  simp [hankelPartialSum_def]

/-- Even-truncation decomposition `S_{2 M}(ν, x) = P_M(ν, x) + i Q_M(ν, x)` splitting
`Complex.hankelPartialSum` into `Real.hankelEvenPoly` and `Real.hankelOddPoly`. -/
theorem hankelPartialSum_two_mul (ν : ℝ) (M : ℕ) (x : ℝ) :
    hankelPartialSum ν (2 * M) x =
      (Real.hankelEvenPoly ν M x : ℂ) + I * (Real.hankelOddPoly ν M x : ℂ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, hankelPartialSum_succ, hankelPartialSum_succ,
      ih, Real.hankelEvenPoly_succ, Real.hankelOddPoly_succ,
      show I ^ (2 * M) = (-1 : ℂ) ^ M by rw [pow_mul, I_sq],
      show I ^ (2 * M + 1) = I * (-1 : ℂ) ^ M by rw [pow_succ, pow_mul, I_sq, mul_comm]]
    push_cast; ring

end Complex

namespace Real

/-- General `K`-term real Hankel asymptotic remainder
`E_K(ν, x) = J_ν(x) - √(2 / (π x)) Re(e^{i χ(ν, x)} S_K(ν, x))`. -/
def hankelRemainder (ν : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  besselJ ν x -
    sqrt (2 / (π * x)) *
      (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * Complex.hankelPartialSum ν K x).re

/-- Unfolding formula for `Real.hankelRemainder`. -/
theorem hankelRemainder_def (ν : ℝ) (K : ℕ) (x : ℝ) :
    hankelRemainder ν K x = besselJ ν x -
      sqrt (2 / (π * x)) *
        (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * Complex.hankelPartialSum ν K x).re := by
  rfl

@[simp, grind =]
theorem hankelRemainder_zero (ν x : ℝ) : hankelRemainder ν 0 x = besselJ ν x := by
  simp [hankelRemainder_def]

/-- One-term real Hankel remainder
`E_1(ν, x) = J_ν(x) - √(2 / (π x)) cos(χ(ν, x))` for all `ν, x : ℝ`. -/
theorem hankelRemainder_one (ν x : ℝ) :
    hankelRemainder ν 1 x = besselJ ν x - sqrt (2 / (π * x)) * cos (hankelPhase ν x) := by
  rw [hankelRemainder_def, Complex.hankelPartialSum_one, mul_one,
    show Complex.I * (hankelPhase ν x : ℂ) = (hankelPhase ν x : ℂ) * Complex.I by ring,
    Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-! ### Trigonometric bridge and contiguous order-shift recurrences -/

/-- Even-truncation bridge identifying `√(2 / (π x)) Re(e^{i χ(ν, x)} S_{2 M}(ν, x))` with the
`2 M`-term trigonometric Hankel approximation `Real.hankelCosApprox ν M x`. -/
theorem sqrt_mul_re_hankelPartialSum_two_mul (ν : ℝ) (M : ℕ) (x : ℝ) :
    sqrt (2 / (π * x)) *
      (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
        Complex.hankelPartialSum ν (2 * M) x).re =
      hankelCosApprox ν M x := by
  rw [Complex.hankelPartialSum_two_mul, hankelCosApprox_def]
  congr 1
  rw [show Complex.I * (hankelPhase ν x : ℂ) = (hankelPhase ν x : ℂ) * Complex.I by ring,
    Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- Even-truncation remainder identity `E_{2 M}(ν, x) = J_ν(x) - hankelCosApprox ν M x`. -/
theorem hankelRemainder_two_mul (ν : ℝ) (M : ℕ) (x : ℝ) :
    hankelRemainder ν (2 * M) x = besselJ ν x - hankelCosApprox ν M x := by
  rw [hankelRemainder_def, sqrt_mul_re_hankelPartialSum_two_mul]

private def hankelOddShiftProd (ν : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (2 * m), (2 * ν - 2 * (m : ℝ) + 2 * (i : ℝ) + 1)

private lemma hankelOddShiftProd_eq_mul_hankelCoeff (ν : ℝ) (m : ℕ) :
    hankelOddShiftProd ν m = 8 ^ m * (m.factorial : ℝ) * hankelCoeff ν m := by
  induction m with
  | zero => simp [hankelOddShiftProd]
  | succ m ih =>
    have hprod : hankelOddShiftProd ν (m + 1) =
        hankelOddShiftProd ν m * (4 * ν ^ 2 - (2 * (m : ℝ) + 1) ^ 2) := by
      dsimp only [hankelOddShiftProd]
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ']
      have hmid : (∏ i ∈ Finset.range (2 * m),
          (2 * ν - 2 * ((m + 1 : ℕ) : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) + 1)) =
          ∏ i ∈ Finset.range (2 * m), (2 * ν - 2 * (m : ℝ) + 2 * (i : ℝ) + 1) :=
        Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [hmid]; push_cast; ring
    rw [hprod, ih, hankelCoeff_succ, pow_succ, Nat.factorial_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hm1]; ring

/-- Contiguous order-shift identity for Hankel asymptotic coefficients:
`a_{k + 1}(ν + 1) - a_{k + 1}(ν - 1) = 2 ν a_k(ν)` for all `ν : ℝ` and `k : ℕ`. -/
theorem hankelCoeff_succ_add_one_sub_sub_one (ν : ℝ) (k : ℕ) :
    hankelCoeff (ν + 1) (k + 1) - hankelCoeff (ν - 1) (k + 1) = 2 * ν * hankelCoeff ν k := by
  have hplus : hankelOddShiftProd (ν + 1) (k + 1) =
      (2 * ν + 2 * (k : ℝ) + 1) * (2 * ν + 2 * (k : ℝ) + 3) * hankelOddShiftProd ν k := by
    dsimp only [hankelOddShiftProd]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
    have hmid : (∏ i ∈ Finset.range (2 * k),
        (2 * (ν + 1) - 2 * ((k + 1 : ℕ) : ℝ) + 2 * (i : ℝ) + 1)) =
        ∏ i ∈ Finset.range (2 * k), (2 * ν - 2 * (k : ℝ) + 2 * (i : ℝ) + 1) :=
      Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hmid]; push_cast; ring
  have hminus : hankelOddShiftProd (ν - 1) (k + 1) =
      (2 * ν - 2 * (k : ℝ) - 3) * (2 * ν - 2 * (k : ℝ) - 1) * hankelOddShiftProd ν k := by
    dsimp only [hankelOddShiftProd]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.prod_range_succ',
      Finset.prod_range_succ']
    have hmid : (∏ i ∈ Finset.range (2 * k),
        (2 * (ν - 1) - 2 * ((k + 1 : ℕ) : ℝ) + 2 * ((i + 1 + 1 : ℕ) : ℝ) + 1)) =
        ∏ i ∈ Finset.range (2 * k), (2 * ν - 2 * (k : ℝ) + 2 * (i : ℝ) + 1) :=
      Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hmid]; push_cast; ring
  have hdiff : hankelOddShiftProd (ν + 1) (k + 1) - hankelOddShiftProd (ν - 1) (k + 1) =
      16 * ν * ((k : ℝ) + 1) * hankelOddShiftProd ν k := by
    rw [hplus, hminus]; ring
  rw [hankelOddShiftProd_eq_mul_hankelCoeff, hankelOddShiftProd_eq_mul_hankelCoeff,
    hankelOddShiftProd_eq_mul_hankelCoeff, pow_succ 8 k, Nat.factorial_succ] at hdiff
  have h8 : (8 : ℝ) ^ k ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hcancel : 8 * ((k : ℝ) + 1) * (hankelCoeff (ν + 1) (k + 1) - hankelCoeff (ν - 1) (k + 1)) =
      8 * ((k : ℝ) + 1) * (2 * ν * hankelCoeff ν k) := by
    apply mul_left_cancel₀ (mul_ne_zero h8 hkf)
    push_cast at hdiff
    linarith
  exact mul_left_cancel₀ (by positivity) hcancel

/-- Contiguous three-term order-shift recurrence for `Real.hankelRemainder`: for all `ν : ℝ`,
`K : ℕ`, and `0 < x`,
`E_{K + 1}(ν, x) = 2 (ν - 1) / x * E_K(ν - 1, x) - E_{K + 1}(ν - 2, x)`. -/
theorem hankelRemainder_succ_rec (ν : ℝ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    hankelRemainder ν (K + 1) x =
      2 * (ν - 1) / x * hankelRemainder (ν - 1) K x - hankelRemainder (ν - 2) (K + 1) x := by
  have hbessel : besselJ ν x + besselJ (ν - 2) x = 2 * (ν - 1) / x * besselJ (ν - 1) x := by
    have hrec := two_mul_self_mul_besselJ (ν - 1) x
    rw [show ν - 1 - 1 = ν - 2 by ring, show ν - 1 + 1 = ν by ring] at hrec
    field_simp [hx.ne']; linarith
  have hexp1 : Complex.exp (Complex.I * (hankelPhase (ν - 1) x : ℂ)) =
      Complex.I * Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) := by
    rw [hankelPhase_def, hankelPhase_def,
      show Complex.I * ((x - (ν - 1) * π / 2 - π / 4 : ℝ) : ℂ) =
        ((π / 2 : ℝ) : ℂ) * Complex.I + Complex.I * ((x - ν * π / 2 - π / 4 : ℝ) : ℂ) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_pi_div_two, sin_pi_div_two]
    simp
  have hexp2 : Complex.exp (Complex.I * (hankelPhase (ν - 2) x : ℂ)) =
      -Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) := by
    rw [hankelPhase_def, hankelPhase_def,
      show Complex.I * ((x - (ν - 2) * π / 2 - π / 4 : ℝ) : ℂ) =
        (π : ℂ) * Complex.I + Complex.I * ((x - ν * π / 2 - π / 4 : ℝ) : ℂ) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_pi, sin_pi]
    simp
  have hsum_diff : Complex.hankelPartialSum ν (K + 1) x -
      Complex.hankelPartialSum (ν - 2) (K + 1) x =
      ((2 * (ν - 1) / x : ℝ) : ℂ) * Complex.I * Complex.hankelPartialSum (ν - 1) K x := by
    rw [Complex.hankelPartialSum_def, Complex.hankelPartialSum_def, Complex.hankelPartialSum_def,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, hankelCoeff_zero, Complex.ofReal_one, inv_one, mul_one,
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hshift := hankelCoeff_succ_add_one_sub_sub_one (ν - 1) k
    rw [show ν - 1 + 1 = ν by ring, show ν - 1 - 1 = ν - 2 by ring] at hshift
    have hc : (hankelCoeff ν (k + 1) : ℂ) - (hankelCoeff (ν - 2) (k + 1) : ℂ) =
        ((2 * (ν - 1) : ℝ) : ℂ) * (hankelCoeff (ν - 1) k : ℂ) := by
      exact_mod_cast hshift
    have hxpow : ((x ^ (k + 1) : ℝ) : ℂ)⁻¹ = ((x : ℂ)⁻¹) * ((x ^ k : ℝ) : ℂ)⁻¹ := by
      rw [pow_succ', Complex.ofReal_mul, mul_inv]
    rw [pow_succ', hxpow, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    linear_combination Complex.I * Complex.I ^ k * (x : ℂ)⁻¹ * ((x ^ k : ℝ) : ℂ)⁻¹ * hc
  have hre : (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
        Complex.hankelPartialSum ν (K + 1) x).re +
      (Complex.exp (Complex.I * (hankelPhase (ν - 2) x : ℂ)) *
        Complex.hankelPartialSum (ν - 2) (K + 1) x).re =
      (2 * (ν - 1) / x) *
        (Complex.exp (Complex.I * (hankelPhase (ν - 1) x : ℂ)) *
          Complex.hankelPartialSum (ν - 1) K x).re := by
    rw [← Complex.add_re, hexp2, hexp1,
      show Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
          Complex.hankelPartialSum ν (K + 1) x +
        -Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
          Complex.hankelPartialSum (ν - 2) (K + 1) x =
        Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
          (Complex.hankelPartialSum ν (K + 1) x -
            Complex.hankelPartialSum (ν - 2) (K + 1) x) by ring,
      hsum_diff,
      show Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
          (((2 * (ν - 1) / x : ℝ) : ℂ) * Complex.I *
            Complex.hankelPartialSum (ν - 1) K x) =
        ((2 * (ν - 1) / x : ℝ) : ℂ) *
          (Complex.I * Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
            Complex.hankelPartialSum (ν - 1) K x) by ring,
      Complex.re_ofReal_mul]
  rw [hankelRemainder_def, hankelRemainder_def, hankelRemainder_def]
  linear_combination hbessel - sqrt (2 / (π * x)) * hre

end Real

/-! ### Weber–Watson binomial Taylor and complex amplitude remainder bounds -/

namespace Complex

private lemma ringChoose_succ (α : ℝ) (k : ℕ) :
    Ring.choose α (k + 1) = Ring.choose α k * (α - (k : ℝ)) / ((k : ℝ) + 1) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose α (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose α k
  rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, ← C_eq_natCast, smeval_C, h2,
    Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_one, pow_zero] at h1
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]
  exact mul_left_cancel₀ hfac (by linear_combination -h1)

private lemma ofReal_ringChoose (α : ℝ) (k : ℕ) :
    ((Ring.choose α k : ℝ) : ℂ) = Ring.choose (α : ℂ) k :=
  Ring.map_choose ofRealHom α k

private lemma ringChoose_succ_mul (α : ℝ) (k : ℕ) :
    Ring.choose α (k + 1) * ((k : ℝ) + 1) = α * Ring.choose (α - 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hstep : Ring.choose α (k + 1) = α * Ring.choose (α - 1) k / ((k : ℝ) + 1) := by
      rw [← ih, mul_div_cancel_right₀ _ hk1]
    rw [ringChoose_succ α (k + 1), Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hk2, hstep,
      ringChoose_succ (α - 1) k]
    ring

private def binomTaylorRem (α : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  (1 + I * (t : ℂ)) ^ (α : ℂ) - ∑ k ∈ Finset.range m, (Ring.choose α k : ℂ) * (I * (t : ℂ)) ^ k

private lemma hasDerivAt_binomTaylorRem (α : ℝ) (m : ℕ) (y : ℝ) :
    HasDerivAt (binomTaylorRem α (m + 1)) (I * (α : ℂ) * binomTaylorRem (α - 1) m y) y := by
  have hmem : 1 + I * (y : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp))
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (α : ℂ))
      (I * (α : ℂ) * (1 + I * (y : ℂ)) ^ (((α - 1 : ℝ) : ℂ))) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + I * (t : ℂ)) I y :=
      ((hasDerivAt_const y (1 : ℂ)).add ((ofRealCLM.hasDerivAt (x := y)).const_mul I)
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    have hcp := ((hasDerivAt_id (1 + I * (y : ℂ))).cpow_const (c := (α : ℂ)) hmem).comp y hlin
    exact hcp.congr_deriv (by rw [id_eq]; push_cast; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦
      ∑ k ∈ Finset.range (m + 1), (Ring.choose α k : ℂ) * (I * (t : ℂ)) ^ k)
      (I * (α : ℂ) *
        ∑ j ∈ Finset.range m, ((Ring.choose (α - 1) j : ℝ) : ℂ) * (I * (y : ℂ)) ^ j) y := by
    have hpoly : (fun t : ℝ ↦
        ∑ k ∈ Finset.range (m + 1), (Ring.choose α k : ℂ) * (I * (t : ℂ)) ^ k) = fun t : ℝ ↦
        1 + ∑ j ∈ Finset.range m, (Ring.choose α (j + 1) : ℂ) * (I * (t : ℂ)) ^ (j + 1) := by
      ext t; simp [Finset.sum_range_succ', add_comm]
    rw [hpoly]
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
        (Ring.choose α (j + 1) : ℂ) * (I * (t : ℂ)) ^ (j + 1))
        (∑ j ∈ Finset.range m, (Ring.choose α (j + 1) : ℂ) *
          (((j : ℂ) + 1) * (I * (y : ℂ)) ^ j * I)) y := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
        simpa using (ofRealCLM.hasDerivAt (x := y)).const_mul I
      exact ((hlin.pow (j + 1)).const_mul _).congr_deriv (by push_cast; ring)
    refine (((hasDerivAt_const y (1 : ℂ)).add hsum).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (Ring.choose α (j + 1) : ℂ) * ((j : ℂ) + 1) =
        (α : ℂ) * ((Ring.choose (α - 1) j : ℝ) : ℂ) := by
      rw [← ofReal_ringChoose]
      exact_mod_cast ringChoose_succ_mul α j
    linear_combination I * (I * (y : ℂ)) ^ j * hc
  exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp only [binomTaylorRem, ofReal_ringChoose, mul_sub])

/-- **Binomial Taylor norm bound on the vertical half-line**: for every `m : ℕ`, `α ≤ m`, and
`0 ≤ t`,
`‖(1 + i t)^α - ∑_{k = 0}^{m - 1} (Ring.choose α k) (i t)^k‖ ≤ |Ring.choose α m| * t^m`. -/
theorem norm_one_add_I_mul_cpow_sub_sum_le (m : ℕ) {α : ℝ} (hα : α ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 + I * (t : ℂ)) ^ (α : ℂ) -
      ∑ k ∈ Finset.range m, (Ring.choose α k : ℂ) * (I * (t : ℂ)) ^ k‖ ≤
      |Ring.choose α m| * t ^ m := by
  change ‖binomTaylorRem α m t‖ ≤ |Ring.choose α m| * t ^ m
  induction m generalizing α t with
  | zero =>
    simp only [binomTaylorRem, Finset.range_zero, Finset.sum_empty, sub_zero,
      Ring.choose_zero_right, abs_one, pow_zero, mul_one]
    have hw : 1 + I * (t : ℂ) ≠ 0 :=
      slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl (by simp)))
    have h1 : 1 ≤ ‖1 + I * (t : ℂ)‖ := by simpa using abs_re_le_norm (1 + I * (t : ℂ))
    rw [norm_cpow_of_ne_zero hw]
    simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hα)).trans_eq (Real.rpow_zero _)
  | succ m ih =>
    have hα' : α - 1 ≤ m := by push_cast at hα; linarith
    have hf0 : binomTaylorRem α (m + 1) 0 = 0 := by
      simp [binomTaylorRem, Finset.sum_range_succ']
    have habs_rec : |Ring.choose α (m + 1)| * ((m : ℝ) + 1) = |α| * |Ring.choose (α - 1) m| := by
      have h := congrArg abs (ringChoose_succ_mul α m)
      rwa [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)] at h
    let B : ℝ → ℝ := fun s ↦ |Ring.choose α (m + 1)| * s ^ (m + 1)
    let B' : ℝ → ℝ := fun s ↦ |α| * |Ring.choose (α - 1) m| * s ^ m
    have hB : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
      refine ((hasDerivAt_pow (m + 1) s).const_mul |Ring.choose α (m + 1)|).congr_deriv ?_
      dsimp only [B']
      push_cast; linear_combination s ^ m * habs_rec
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := binomTaylorRem α (m + 1))
      (f' := fun s ↦ I * (α : ℂ) * binomTaylorRem (α - 1) m s)
      (B := B) (B' := B')
      (fun s _ ↦ (hasDerivAt_binomTaylorRem α m s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_binomTaylorRem α m s).hasDerivWithinAt)
      (by simp [hf0, B])
      hB
      (fun s hs ↦ by
        dsimp only [B']
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih hα' hs.1) (abs_nonneg α))
      ⟨ht, le_rfl⟩

private lemma ringChoose_mul_gamma_eq_hankelCoeff {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) :
    Ring.choose (ν - 1 / 2) k * (1 / 2 : ℝ) ^ k *
      Real.Gamma (ν + 1 / 2 + (k : ℝ)) / Real.Gamma (ν + 1 / 2) = Real.hankelCoeff ν k := by
  have hGne : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  induction k with
  | zero =>
    rw [Ring.choose_zero_right, Nat.cast_zero, add_zero, pow_zero, mul_one, one_mul,
      div_self hGne, Real.hankelCoeff_zero]
  | succ k ih =>
    have hpos : 0 < ν + 1 / 2 + (k : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
    rw [show ν + 1 / 2 + ((k + 1 : ℕ) : ℝ) = (ν + 1 / 2 + (k : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne', ringChoose_succ, pow_succ, Real.hankelCoeff_succ, ← ih]
    field_simp [hGne, (show (k : ℝ) + 1 ≠ 0 by positivity)]
    ring

private lemma integrableOn_exp_neg_mul_rpow_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) :=
  (Real.GammaIntegral_convergent (s := s + 1) (by linarith)).congr_fun
    (fun _ _ ↦ by simp [add_sub_cancel_right]) measurableSet_Ioi

private lemma integral_exp_neg_mul_rpow_Ioi {s : ℝ} (hs : -1 < s) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ s = Real.Gamma (s + 1) := by
  rw [Real.Gamma_eq_integral (by linarith : 0 < s + 1)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [add_sub_cancel_right]

/-- **Weber–Watson complex Hankel amplitude remainder bound**: for every `m : ℕ`,
`-1 / 2 < ν ≤ m + 1 / 2`, and `0 < x`,
`‖hankelAmplitude ν x - hankelPartialSum ν m x‖ ≤ |hankelCoeff ν m| * (x^m)⁻¹`. -/
theorem norm_hankelAmplitude_sub_hankelPartialSum_le (m : ℕ) {ν : ℝ} (hν_lo : -1 / 2 < ν)
    (hν_hi : ν ≤ (m : ℝ) + 1 / 2) {x : ℝ} (hx : 0 < x) :
    ‖hankelAmplitude ν x - hankelPartialSum ν m x‖ ≤ |Real.hankelCoeff ν m| * (x ^ m)⁻¹ := by
  set α : ℝ := ν - 1 / 2
  have hα : α ≤ m := by dsimp only [α]; linarith
  have hGpos : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG_real : Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  have hA := (hankelAmplitudeIntegrable_def ν x).mp (hankelAmplitudeIntegrable_of_pos hν_lo hx)
  let poly : ℝ → ℂ := fun u ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
    ∑ k ∈ Finset.range m, (Ring.choose α k : ℂ) * (I * ((u / (2 * x) : ℝ) : ℂ)) ^ k
  have hint_k : ∀ k : ℕ, IntegrableOn (fun u : ℝ ↦ (Ring.choose α k : ℂ) *
      (I / (2 * (x : ℂ))) ^ k *
        ((Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) : ℝ) : ℂ)) (Ioi 0) := fun k ↦
    ((integrableOn_exp_neg_mul_rpow_Ioi (by linarith [k.cast_nonneg (α := ℝ)])).ofReal
      (𝕜 := ℂ)).const_mul _
  have hpoly_congr : ∀ u ∈ Ioi (0 : ℝ), poly u = ∑ k ∈ Finset.range m,
      (Ring.choose α k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
        ((Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) := fun u (hu : 0 < u) ↦ by
    dsimp only [poly]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show I * ((u / (2 * x) : ℝ) : ℂ) = (I / (2 * (x : ℂ))) * (u : ℂ) by push_cast; ring,
      mul_pow, show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hu.le, Real.rpow_add hu, Real.rpow_natCast, ofReal_mul, ofReal_mul,
      ofReal_pow]
    ring
  have hpoly_int : IntegrableOn poly (Ioi 0) :=
    IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ ↦ hint_k k)
      (fun u hu ↦ (hpoly_congr u hu).symm) measurableSet_Ioi
  have hpoly_eval : (Gamma ((ν : ℂ) + 1 / 2))⁻¹ * ∫ u in Ioi (0 : ℝ), poly u =
      hankelPartialSum ν m x := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpoly_congr,
      integral_finsetSum _ fun k _ ↦ hint_k k, Finset.mul_sum, hankelPartialSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal,
      integral_exp_neg_mul_rpow_Ioi (by linarith [k.cast_nonneg (α := ℝ)]),
      show ν - 1 / 2 + (k : ℝ) + 1 = ν + 1 / 2 + (k : ℝ) by ring, hG_real]
    have hcoeff : (Real.hankelCoeff ν k : ℂ) = (Ring.choose α k : ℂ) *
        (1 / 2 : ℂ) ^ k * (Real.Gamma (ν + 1 / 2 + (k : ℝ)) : ℂ) /
          (Real.Gamma (ν + 1 / 2) : ℂ) := by
      have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (ringChoose_mul_gamma_eq_hankelCoeff hν_lo k).symm
      simpa [α, ofReal_ringChoose, ofReal_div, ofReal_mul, ofReal_pow, ofReal_one, ofReal_ofNat]
        using h
    have hGneC : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hGpos.ne'
    have hxneC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [hcoeff, ofReal_pow, div_pow, mul_pow, div_pow, one_pow]
    field_simp [hGneC, pow_ne_zero k hxneC]
  let remInt : ℝ → ℂ := fun u ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
    binomTaylorRem α m (u / (2 * x))
  have hrem_eq : ∀ u : ℝ, remInt u =
      (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) - poly u := fun u ↦ by
    dsimp only [remInt, poly, binomTaylorRem]
    rw [show 1 + I * ((u / (2 * x) : ℝ) : ℂ) = 1 + I * (u : ℂ) / (2 * (x : ℂ)) by push_cast; ring,
      show (α : ℂ) = (ν : ℂ) - 1 / 2 by dsimp only [α]; push_cast; ring, mul_sub]
  have hrem_int : IntegrableOn remInt (Ioi 0) :=
    (hA.sub hpoly_int).congr_fun (fun u _ ↦ (hrem_eq u).symm) measurableSet_Ioi
  have hdiff_eq : hankelAmplitude ν x - hankelPartialSum ν m x =
      (Gamma ((ν : ℂ) + 1 / 2))⁻¹ * ∫ u in Ioi (0 : ℝ), remInt u := by
    rw [hankelAmplitude_def, ← hpoly_eval, ← mul_sub, ← integral_sub hA hpoly_int]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hrem_eq u).symm
  have hdom_int : IntegrableOn (fun u : ℝ ↦
      (|Ring.choose α m| * (1 / 2 : ℝ) ^ m * (x ^ m)⁻¹) *
        (Real.exp (-u) * u ^ (ν - 1 / 2 + (m : ℝ)))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_Ioi (by linarith [m.cast_nonneg (α := ℝ)])).const_mul _
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖remInt u‖ ≤
      (|Ring.choose α m| * (1 / 2 : ℝ) ^ m * (x ^ m)⁻¹) *
        (Real.exp (-u) * u ^ (ν - 1 / 2 + (m : ℝ))) := fun u (hu : 0 < u) ↦ by
    dsimp only [remInt]
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]
    have hstep := norm_one_add_I_mul_cpow_sub_sum_le m hα (show 0 ≤ u / (2 * x) by positivity)
    calc Real.exp (-u) * u ^ (ν - 1 / 2) * ‖binomTaylorRem α m (u / (2 * x))‖
        ≤ Real.exp (-u) * u ^ (ν - 1 / 2) * (|Ring.choose α m| * (u / (2 * x)) ^ m) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (|Ring.choose α m| * (1 / 2 : ℝ) ^ m * (x ^ m)⁻¹) *
            (Real.exp (-u) * u ^ (ν - 1 / 2 + (m : ℝ))) := by
          rw [Real.rpow_add hu, Real.rpow_natCast, div_pow, mul_pow, div_pow, one_pow]
          field_simp [hx.ne']
  have hcoeff_abs : (Real.Gamma (ν + 1 / 2))⁻¹ *
      (|Ring.choose α m| * (1 / 2 : ℝ) ^ m * Real.Gamma (ν + 1 / 2 + (m : ℝ))) =
      |Real.hankelCoeff ν m| := by
    have hGm : 0 < Real.Gamma (ν + 1 / 2 + (m : ℝ)) :=
      Real.Gamma_pos_of_pos (by linarith [m.cast_nonneg (α := ℝ)])
    have h := congrArg abs (ringChoose_mul_gamma_eq_hankelCoeff hν_lo m)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m),
      abs_of_pos hGm, abs_of_pos hGpos] at h
    rw [← h]; dsimp only [α]; ring
  rw [hdiff_eq, hG_real, ← ofReal_inv, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hGpos)]
  calc (Real.Gamma (ν + 1 / 2))⁻¹ * ‖∫ u in Ioi (0 : ℝ), remInt u‖
      ≤ (Real.Gamma (ν + 1 / 2))⁻¹ * ∫ u in Ioi (0 : ℝ), ‖remInt u‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hGpos.le)
    _ ≤ (Real.Gamma (ν + 1 / 2))⁻¹ * ∫ u in Ioi (0 : ℝ),
          (|Ring.choose α m| * (1 / 2 : ℝ) ^ m * (x ^ m)⁻¹) *
            (Real.exp (-u) * u ^ (ν - 1 / 2 + (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hrem_int.norm hdom_int measurableSet_Ioi hpt)
          (inv_nonneg.mpr hGpos.le)
    _ = (Real.Gamma (ν + 1 / 2))⁻¹ *
          ((|Ring.choose α m| * (1 / 2 : ℝ) ^ m * (x ^ m)⁻¹) *
            Real.Gamma (ν + 1 / 2 + (m : ℝ))) := by
        rw [integral_const_mul,
          integral_exp_neg_mul_rpow_Ioi (by linarith [m.cast_nonneg (α := ℝ)]),
          show ν - 1 / 2 + (m : ℝ) + 1 = ν + 1 / 2 + (m : ℝ) by ring]
    _ = |Real.hankelCoeff ν m| * (x ^ m)⁻¹ := by linear_combination (x ^ m)⁻¹ * hcoeff_abs

end Complex

namespace Real

/-- Exact complex-amplitude representation of `Real.hankelRemainder` for `-1 / 2 < ν` and `0 < x`:
`E_K(ν, x) = √(2 / (π x)) Re(e^{i χ(ν, x)} (A_ν(x) - S_K(ν, x)))`. -/
theorem hankelRemainder_eq_sqrt_mul_re_sub {ν : ℝ} (hν : -1 / 2 < ν) (K : ℕ) {x : ℝ}
    (hx : 0 < x) :
    hankelRemainder ν K x = sqrt (2 / (π * x)) *
      (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
        (Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν K x)).re := by
  rw [hankelRemainder_def, besselJ_eq_sqrt_mul_re_hankelAmplitude hν hx, ← mul_sub,
    ← Complex.sub_re, ← mul_sub]

/-- Modulus bound `|E_K(ν, x)| ≤ √(2 / (π x)) ‖A_ν(x) - S_K(ν, x)‖` for `-1 / 2 < ν` and
`0 < x`. -/
theorem abs_hankelRemainder_le_sqrt_mul_norm_sub {ν : ℝ} (hν : -1 / 2 < ν) (K : ℕ) {x : ℝ}
    (hx : 0 < x) :
    |hankelRemainder ν K x| ≤
      sqrt (2 / (π * x)) * ‖Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν K x‖ := by
  rw [hankelRemainder_eq_sqrt_mul_re_sub hν K hx, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  exact (Complex.abs_re_le_norm _).trans_eq <| by
    rw [norm_mul, Complex.norm_exp, show (Complex.I * (hankelPhase ν x : ℂ)).re = 0 by simp,
      exp_zero, one_mul]

/-- **Weber–Watson quantitative real Hankel remainder bound**: for every `m : ℕ`,
`-1 / 2 < ν ≤ m + 1 / 2`, and `0 < x`,
`|hankelRemainder ν m x| ≤ √(2 / (π x)) * |hankelCoeff ν m| * (x^m)⁻¹`. -/
theorem abs_hankelRemainder_le_of_le (m : ℕ) {ν : ℝ} (hν_lo : -1 / 2 < ν)
    (hν_hi : ν ≤ (m : ℝ) + 1 / 2) {x : ℝ} (hx : 0 < x) :
    |hankelRemainder ν m x| ≤ sqrt (2 / (π * x)) * |hankelCoeff ν m| * (x ^ m)⁻¹ := by
  calc |hankelRemainder ν m x|
      ≤ sqrt (2 / (π * x)) * ‖Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν m x‖ :=
        abs_hankelRemainder_le_sqrt_mul_norm_sub hν_lo m hx
    _ ≤ sqrt (2 / (π * x)) * (|hankelCoeff ν m| * (x ^ m)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (Complex.norm_hankelAmplitude_sub_hankelPartialSum_le m hν_lo hν_hi hx) (sqrt_nonneg _)
    _ = sqrt (2 / (π * x)) * |hankelCoeff ν m| * (x ^ m)⁻¹ := by ring

/-! ### Concrete non-vacuity and threshold-sharpness witnesses -/

/-- Exact vanishing of the real Hankel remainder at spherical order `ν = 1 / 2` for every
`1 ≤ K` and `0 < x`. -/
theorem hankelRemainder_one_half {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) :
    hankelRemainder (1 / 2) K x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hle := abs_hankelRemainder_le_of_le (k + 1) (ν := 1 / 2) (by norm_num)
    (by linarith [k.cast_nonneg (α := ℝ)]) hx
  rw [hankelCoeff_one_half, abs_zero, mul_zero, zero_mul] at hle
  exact abs_nonpos_iff.mp hle

/-- Concrete exact-vanishing witness `hankelRemainder (1 / 2) 1 x = 0` for `0 < x`. -/
theorem hankelRemainder_one_half_one {x : ℝ} (hx : 0 < x) :
    hankelRemainder (1 / 2) 1 x = 0 :=
  hankelRemainder_one_half le_rfl hx

/-- Explicit formula for the one-term Hankel remainder at order `0`:
`E_1(0, x) = J_0(x) - √(2 / (π x)) cos(x - π / 4)`. -/
theorem hankelRemainder_zero_one (x : ℝ) :
    hankelRemainder 0 1 x = besselJ 0 x - sqrt (2 / (π * x)) * cos (x - π / 4) := by
  rw [hankelRemainder_one, hankelPhase_def]; ring_nf

/-- Concrete quantitative Weber–Hankel cosine bound for `J_0(x)` on `(0, ∞)`:
`|J_0(x) - √(2 / (π x)) cos(x - π / 4)| ≤ √(2 / (π x)) / (8 x)` for every `0 < x`. -/
theorem abs_besselJ_zero_sub_sqrt_mul_cos_le {x : ℝ} (hx : 0 < x) :
    |besselJ 0 x - sqrt (2 / (π * x)) * cos (x - π / 4)| ≤ sqrt (2 / (π * x)) / (8 * x) := by
  rw [← hankelRemainder_zero_one]
  have hle := abs_hankelRemainder_le_of_le 1 (ν := 0) (by norm_num) (by norm_num) hx
  rw [hankelCoeff_zero_one, show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num, pow_one] at hle
  exact hle.trans_eq (by ring)

end Real

namespace Complex

/-- Hypothesis-sharpness witness for `Complex.norm_one_add_I_mul_cpow_sub_sum_le`: when `α > m`
(`m = 0`, `α = 1`, `t = 1 ≥ 0`), the Taylor remainder norm equals `√2 > 1`, strictly violating the
`α ≤ m` bound `|Ring.choose 1 0| * 1^0 = 1`. -/
theorem lt_norm_one_add_I_cpow_one_sub_sum_zero :
    |Ring.choose (1 : ℝ) 0| * (1 : ℝ) ^ 0 <
      ‖(1 + I * ((1 : ℝ) : ℂ)) ^ ((1 : ℝ) : ℂ) -
        ∑ k ∈ Finset.range 0, (Ring.choose (1 : ℝ) k : ℂ) * (I * ((1 : ℝ) : ℂ)) ^ k‖ := by
  simp only [Ring.choose_zero_right, abs_one, pow_zero, mul_one, ofReal_one, cpow_one,
    Finset.range_zero, Finset.sum_empty, sub_zero]
  have hsq : ‖1 + I‖ ^ 2 = 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, one_re, I_re, add_zero, mul_one, add_im, one_im, I_im, zero_add]
    norm_num
  nlinarith [norm_nonneg (1 + I)]

/-- Hypothesis-sharpness witness for `Complex.norm_hankelAmplitude_sub_hankelPartialSum_le`: when
`ν > m + 1 / 2` (`m = 0`, `ν = 3 / 2 > -1 / 2`, `x = 1 > 0`), `‖A_{3/2}(1) - S_0(3/2, 1)‖ = √2`,
strictly exceeding `|a_0(3/2)| * (1^0)⁻¹ = 1`. -/
theorem lt_norm_hankelAmplitude_three_halves_sub_zero :
    |Real.hankelCoeff (3 / 2) 0| * ((1 : ℝ) ^ 0)⁻¹ <
      ‖hankelAmplitude (3 / 2) 1 - hankelPartialSum (3 / 2) 0 1‖ := by
  rw [Real.hankelCoeff_zero, abs_one, pow_zero, inv_one, mul_one, hankelPartialSum_zero, sub_zero,
    hankelAmplitude_three_halves one_ne_zero, ofReal_one, div_one]
  have hsq : ‖1 + I‖ ^ 2 = 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, one_re, I_re, add_zero, mul_one, add_im, one_im, I_im, zero_add]
    norm_num
  nlinarith [norm_nonneg (1 + I)]

end Complex

end
