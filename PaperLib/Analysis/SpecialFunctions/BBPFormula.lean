/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Bailey--Borwein--Plouffe Series and Circle-to-BBP Constructions

This module develops general Bailey--Borwein--Plouffe (BBP) series `Real.bbp`, their convergence
and linearity properties, the Circle-to-BBP (`ctb`, `ctbCos`) angle-to-periodic-vector
construction from the complex logarithm Taylor series on the open unit disk, a branch-cut-free
algebraic conjugate criterion for cyclotomic BBP identities, and a self-contained integral proof of
the classical base-$16$, length-$8$ BBP formula for $\pi$.

## Main declarations

* `Real.bbp`, `Real.bbp_def`, `Real.bbp_zero_coeff`, `Real.bbp_zero_len`: degree-`d`, base-`b`,
  length-`n` BBP series and trivial specializations.
* `Real.summable_bbp`, `Real.not_summable_bbp_one`: convergence for `1 < |b|` and divergence
  witness at `b = 1`.
* `Real.bbp_add`, `Real.bbp_smul`, `Real.bbp_neg`, `Real.bbp_sub`, `Real.bbp_sum`,
  `Real.bbpLinearMap`, `Real.bbpLinearMap_apply`: linearity on `Fin n → ℝ` when `1 < |b|`.
* `Real.ctbAngle`, `Real.ctbCosAngle`, `Real.ctb`, `Real.ctbCos`, and `_def`/`_apply`/symmetry APIs
  (`Real.ctb_zero`, `Real.ctb_neg`, `Real.ctb_add_self`, `Real.ctb_half`, `Real.ctb_sub`,
  `Real.ctb_nat_sub`, `Real.ctbCos_neg`, `Real.ctbCos_add_self`, `Real.ctbCos_sub`).
* `Real.hasSum_arg_one_add_mul_exp_I`, `Real.hasSum_log_norm_one_add_mul_exp_I`,
  `Real.norm_sq_one_add_mul_exp_I`, `Real.log_norm_one_add_mul_exp_I_eq`: Fourier-series
  expansions of `Complex.arg (1 + r * exp (I * θ))` and `Real.log ‖1 + r * exp (I * θ)‖`.
* `Real.arg_one_add_mul_exp_I_eq_bbp_signed`, `Real.arg_one_add_mul_exp_I_eq_bbp`,
  `Real.log_norm_one_add_mul_exp_I_eq_bbp_signed`, `Real.log_norm_one_add_mul_exp_I_eq_bbp`,
  `Real.one_half_log_eq_bbp`, `Real.not_arg_one_add_mul_exp_I_eq_bbp_odd`,
  `Real.arctan_half_eq_bbp`: Circle-to-BBP regrouping theorems, odd-base sharpness, and
  `arctan (1 / 2) = bbp 1 16 ![1 / 2, 0, -1 / 8, 0]`.
* `Real.exp_I_mul_sum_arg`, `Real.prod_zpow_eq_conj_iff_exists_int_mul_pi`,
  `Real.sum_mul_arg_eq_int_mul_pi_of_prod_eq_conj`,
  `Real.sum_mul_arg_eq_int_mul_pi_of_prod_sign`, `Real.sum_mul_arg_eq_zero_of_prod_re_pos`,
  `Real.bbp_sum_eq_int_mul_pi_of_prod_eq_conj`, `Real.bbp_sum_eq_zero_of_prod_re_pos`:
  branch-cut-sound unit-phase conjugate criteria.
* `Real.integral_bbp_sixteen_eight_eq_pi`, `Real.pi_eq_bbp_sixteen_eight`,
  `Real.pi_eq_tsum_sixteen_eight`: the classical base-$16$, length-$8$ BBP formula for $\pi$.

## References

* Simon Kristensen, Oskar Mathiasen, *BBP-type formulas -- an elementary approach*,
  arXiv:2208.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Core BBP series, convergence, and linearity -/

section CoreBBP

/-- The degree-`d`, base-`b`, length-`n` Bailey--Borwein--Plouffe (BBP) series associated to a
coefficient vector `A : Fin n → ℝ`. -/
noncomputable def bbp (d : ℕ) (b : ℝ) {n : ℕ} (A : Fin n → ℝ) : ℝ :=
  ∑' k : ℕ, (b ^ k)⁻¹ * ∑ j : Fin n, A j / (((k : ℝ) * n + (j.val + 1 : ℕ)) ^ d)

/-- Definitional unfolding of `Real.bbp`. -/
theorem bbp_def (d : ℕ) (b : ℝ) {n : ℕ} (A : Fin n → ℝ) : bbp d b A =
    ∑' k : ℕ, (b ^ k)⁻¹ * ∑ j : Fin n, A j / (((k : ℝ) * n + (j.val + 1 : ℕ)) ^ d) := rfl

/-- A BBP series with zero coefficient vector vanishes. -/
@[simp, grind =]
theorem bbp_zero_coeff (d : ℕ) (b : ℝ) (n : ℕ) : bbp d b (0 : Fin n → ℝ) = 0 := by simp [bbp]

/-- A BBP series of length `0` vanishes. -/
@[simp, grind =]
theorem bbp_zero_len (d : ℕ) (b : ℝ) (A : Fin 0 → ℝ) : bbp d b A = 0 := by simp [bbp]

private lemma bbp_term_norm_le (d : ℕ) (b : ℝ) {n : ℕ} (A : Fin n → ℝ) (k : ℕ) :
    ‖(b ^ k)⁻¹ * ∑ j : Fin n, A j / (((k : ℝ) * n + (j.val + 1 : ℕ)) ^ d)‖ ≤
      (∑ j : Fin n, |A j|) * (|b|⁻¹) ^ k := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_pow, ← inv_pow, mul_comm]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hbase : (1 : ℝ) ≤ (k : ℝ) * n + (j.val + 1 : ℕ) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) * n := by positivity
    have hj : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
    linarith
  have hden : 1 ≤ ((k : ℝ) * n + (j.val + 1 : ℕ)) ^ d := one_le_pow₀ hbase
  rw [abs_div, abs_of_nonneg (zero_le_one.trans hden)]; exact div_le_self (abs_nonneg _) hden

/-- Any BBP series with base `b` satisfying `1 < |b|` is summable. -/
theorem summable_bbp (d : ℕ) {b : ℝ} (hb : 1 < |b|) {n : ℕ} (A : Fin n → ℝ) :
    Summable (fun k : ℕ ↦ (b ^ k)⁻¹ * ∑ j : Fin n, A j / (((k : ℝ) * n + (j.val + 1 : ℕ)) ^ d)) :=
  ((summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hb)).mul_left _).of_norm_bounded (bbp_term_norm_le d b A)

/-- Sharpness counterexample: the degree-`1`, length-`1` BBP series with base `b = 1` and
coefficient `![1]` reduces to the divergent harmonic series. -/
theorem not_summable_bbp_one : ¬ Summable (fun k : ℕ ↦ ((1 : ℝ) ^ k)⁻¹ *
    ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j / (((k : ℝ) * 1 + (j.val + 1 : ℕ)) ^ 1)) := by
  have hfun : (fun k : ℕ ↦ ((1 : ℝ) ^ k)⁻¹ *
      ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j / (((k : ℝ) * 1 + (j.val + 1 : ℕ)) ^ 1)) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := by ext k; simp [one_div]
  rw [hfun]
  exact (summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).not.mpr Real.not_summable_natCast_inv

/-- Additivity of `Real.bbp` in the coefficient vector when `1 < |b|`. -/
theorem bbp_add (d : ℕ) {b : ℝ} (hb : 1 < |b|) {n : ℕ} (A B : Fin n → ℝ) :
    bbp d b (A + B) = bbp d b A + bbp d b B := by
  simp only [bbp_def]; rw [← (summable_bbp d hb A).tsum_add (summable_bbp d hb B)]
  exact tsum_congr fun k ↦ by simp only [Pi.add_apply, add_div, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `Real.bbp` in the coefficient vector when `1 < |b|`. -/
theorem bbp_smul (d : ℕ) {b : ℝ} (hb : 1 < |b|) {n : ℕ} (c : ℝ) (A : Fin n → ℝ) :
    bbp d b (c • A) = c * bbp d b A := by
  have hsum := (summable_bbp d hb A).hasSum.mul_left c
  have hcongr : (fun k : ℕ ↦
      (b ^ k)⁻¹ * ∑ j : Fin n, (c • A) j / (((k : ℝ) * n + (j.val + 1 : ℕ)) ^ d)) =
      fun k : ℕ ↦ c * ((b ^ k)⁻¹ * ∑ j : Fin n, A j / (((k : ℝ) * n + (j.val + 1 : ℕ)) ^ d)) := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]; ring
  rw [bbp_def, hcongr]; exact hsum.tsum_eq

/-- Negation of `Real.bbp` in the coefficient vector when `1 < |b|`. -/
theorem bbp_neg (d : ℕ) {b : ℝ} (hb : 1 < |b|) {n : ℕ} (A : Fin n → ℝ) :
    bbp d b (-A) = -bbp d b A := by simpa using bbp_smul d hb (-1) A

/-- Subtraction of `Real.bbp` in the coefficient vector when `1 < |b|`. -/
theorem bbp_sub (d : ℕ) {b : ℝ} (hb : 1 < |b|) {n : ℕ} (A B : Fin n → ℝ) :
    bbp d b (A - B) = bbp d b A - bbp d b B := by
  rw [sub_eq_add_neg, bbp_add d hb, bbp_neg d hb, sub_eq_add_neg]

/-- `Real.bbp d b` preserves finite linear combinations of coefficient vectors when `1 < |b|`. -/
theorem bbp_sum (d : ℕ) {b : ℝ} (hb : 1 < |b|) {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (A : ι → Fin n → ℝ) :
    bbp d b (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i * bbp d b (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bbp_zero_coeff]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bbp_add d hb, bbp_smul d hb, ih]

/-- `Real.bbp d b` bundled as an `ℝ`-linear map `(Fin n → ℝ) →ₗ[ℝ] ℝ` when `1 < |b|`. -/
noncomputable def bbpLinearMap (d : ℕ) {b : ℝ} (hb : 1 < |b|) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := bbp d b; map_add' := bbp_add d hb; map_smul' := bbp_smul d hb

/-- Evaluation of `Real.bbpLinearMap`. -/
@[simp, grind =]
theorem bbpLinearMap_apply (d : ℕ) {b : ℝ} (hb : 1 < |b|) (n : ℕ) (A : Fin n → ℝ) :
    bbpLinearMap d hb n A = bbp d b A := rfl

end CoreBBP

/-! ### Circle-to-BBP coefficient vectors and symmetries -/

section CircleToBBP

/-- Sine Circle-to-BBP coefficient vector at arbitrary angle `θ : ℝ`. -/
noncomputable def ctbAngle (b : ℕ) (r θ : ℝ) : Fin b → ℝ :=
  fun j ↦ r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * sin (((j.val + 1 : ℕ) : ℝ) * θ)

/-- Cosine Circle-to-BBP coefficient vector at arbitrary angle `θ : ℝ`. -/
noncomputable def ctbCosAngle (b : ℕ) (r θ : ℝ) : Fin b → ℝ :=
  fun j ↦ r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * cos (((j.val + 1 : ℕ) : ℝ) * θ)

/-- Sine Circle-to-BBP coefficient vector at rational circle angle `2πa / b`. -/
noncomputable def ctb (b : ℕ) (r : ℝ) (a : ℤ) : Fin b → ℝ :=
  ctbAngle b r ((a : ℝ) / b * (2 * π))

/-- Cosine Circle-to-BBP coefficient vector at rational circle angle `2πa / b`. -/
noncomputable def ctbCos (b : ℕ) (r : ℝ) (a : ℤ) : Fin b → ℝ :=
  ctbCosAngle b r ((a : ℝ) / b * (2 * π))

/-- Definitional unfolding of `Real.ctbAngle`. -/
theorem ctbAngle_def (b : ℕ) (r θ : ℝ) :
    ctbAngle b r θ = fun j ↦ r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * sin (((j.val + 1 : ℕ) : ℝ) * θ) :=
      rfl

/-- Componentwise evaluation of `Real.ctbAngle`. -/
@[simp, grind =]
theorem ctbAngle_apply (b : ℕ) (r θ : ℝ) (j : Fin b) :
    ctbAngle b r θ j = r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * sin (((j.val : ℝ) + 1) * θ) := by
  simp [ctbAngle]

/-- Definitional unfolding of `Real.ctbCosAngle`. -/
theorem ctbCosAngle_def (b : ℕ) (r θ : ℝ) : ctbCosAngle b r θ =
    fun j ↦ r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * cos (((j.val + 1 : ℕ) : ℝ) * θ) := rfl

/-- Componentwise evaluation of `Real.ctbCosAngle`. -/
@[simp, grind =]
theorem ctbCosAngle_apply (b : ℕ) (r θ : ℝ) (j : Fin b) :
    ctbCosAngle b r θ j = r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * cos (((j.val : ℝ) + 1) * θ) := by
  simp [ctbCosAngle]

/-- Definitional unfolding of `Real.ctb`. -/
theorem ctb_def (b : ℕ) (r : ℝ) (a : ℤ) : ctb b r a = ctbAngle b r ((a : ℝ) / b * (2 * π)) := rfl

/-- Componentwise evaluation of `Real.ctb`. -/
@[simp, grind =]
theorem ctb_apply (b : ℕ) (r : ℝ) (a : ℤ) (j : Fin b) : ctb b r a j =
    r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * sin (((j.val : ℝ) + 1) * ((a : ℝ) / b * (2 * π))) := by
  simp [ctb]

/-- Definitional unfolding of `Real.ctbCos`. -/
theorem ctbCos_def (b : ℕ) (r : ℝ) (a : ℤ) :
    ctbCos b r a = ctbCosAngle b r ((a : ℝ) / b * (2 * π)) := rfl

/-- Componentwise evaluation of `Real.ctbCos`. -/
@[simp, grind =]
theorem ctbCos_apply (b : ℕ) (r : ℝ) (a : ℤ) (j : Fin b) : ctbCos b r a j =
    r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * cos (((j.val : ℝ) + 1) * ((a : ℝ) / b * (2 * π))) := by
  simp [ctbCos]

/-- At `a = 0`, the sine Circle-to-BBP vector vanishes. -/
@[simp]
theorem ctb_zero (b : ℕ) (r : ℝ) : ctb b r 0 = 0 := by ext j; simp

/-- Negating the integer numerator negates `Real.ctb`. -/
theorem ctb_neg (b : ℕ) (r : ℝ) (a : ℤ) : ctb b r (-a) = -ctb b r a := by
  ext j; simp [neg_div, mul_neg]

private lemma ctb_shift_angle {b : ℕ} (hb : b ≠ 0) (a : ℤ) (j : Fin b) :
    ((j.val : ℝ) + 1) * (((a + b : ℤ) : ℝ) / b * (2 * π)) =
      ((j.val : ℝ) + 1) * ((a : ℝ) / b * (2 * π)) + (((j.val + 1 : ℕ) : ℤ) : ℝ) * (2 * π) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb; push_cast; field_simp

/-- Periodicity of `Real.ctb` under shifting the integer numerator by the period `b`. -/
theorem ctb_add_self (b : ℕ) (r : ℝ) (a : ℤ) : ctb b r (a + b) = ctb b r a := by
  ext j; rcases eq_or_ne b 0 with rfl | hb0
  · exact j.elim0
  · simp only [ctb_apply, ctb_shift_angle hb0 a j, Real.sin_add_int_mul_two_pi]

/-- Half-period vanishing of `Real.ctb` when `b` is even. -/
theorem ctb_half {b : ℕ} (h2 : Even b) (r : ℝ) : ctb b r ((b / 2 : ℕ) : ℤ) = 0 := by
  rcases h2 with ⟨m, rfl⟩; ext j
  rcases eq_or_ne m 0 with rfl | hm0
  · exact j.elim0
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hang : ((j.val : ℝ) + 1) * ((((m + m) / 2 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) * (2 * π)) =
      ((j.val + 1 : ℕ) : ℝ) * π := by
    rw [show (m + m) / 2 = m by omega]; push_cast; field_simp; ring
  simp only [ctb_apply, Pi.zero_apply]; rw [Int.cast_natCast, hang, Real.sin_nat_mul_pi, mul_zero]

/-- Reflection identity `ctb b r (b - a) = -ctb b r a`. -/
theorem ctb_sub (b : ℕ) (r : ℝ) (a : ℤ) : ctb b r ((b : ℤ) - a) = -ctb b r a := by
  rw [sub_eq_neg_add, ctb_add_self, ctb_neg]

/-- Natural subtraction identity `ctb b r (b - a) = -ctb b r a` for `a ≤ b`. -/
theorem ctb_nat_sub {b : ℕ} (r : ℝ) {a : ℕ} (ha : a ≤ b) :
    ctb b r ((b - a : ℕ) : ℤ) = -ctb b r a := by rw [Int.ofNat_sub ha, ctb_sub]

/-- `Real.ctbCos` is even in the integer numerator `a`. -/
theorem ctbCos_neg (b : ℕ) (r : ℝ) (a : ℤ) : ctbCos b r (-a) = ctbCos b r a := by
  ext j; simp [neg_div, mul_neg]

/-- Periodicity of `Real.ctbCos` under shifting the integer numerator by the period `b`. -/
theorem ctbCos_add_self (b : ℕ) (r : ℝ) (a : ℤ) : ctbCos b r (a + b) = ctbCos b r a := by
  ext j; rcases eq_or_ne b 0 with rfl | hb0
  · exact j.elim0
  · simp only [ctbCos_apply, ctb_shift_angle hb0 a j, Real.cos_add_int_mul_two_pi]

/-- Reflection identity `ctbCos b r (b - a) = ctbCos b r a`. -/
theorem ctbCos_sub (b : ℕ) (r : ℝ) (a : ℤ) : ctbCos b r ((b : ℤ) - a) = ctbCos b r a := by
  rw [sub_eq_neg_add, ctbCos_add_self, ctbCos_neg]

end CircleToBBP

/-! ### Complex logarithm Fourier series and Circle-to-BBP regrouping -/

section CircleSeries

private lemma hasSum_log_one_add_mul_exp_I {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasSum
      (fun m : ℕ ↦
        (((-1 : ℝ) ^ m * r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (((((m + 1 : ℕ) : ℝ) * θ) : ℝ) * Complex.I))
      (Complex.log (1 + (r : ℂ) * Complex.exp (Complex.I * θ))) := by
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ < 1 := by
    simpa [z, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I] using hr
  have h0 : (-1 : ℂ) ^ (0 + 1) * z ^ 0 / ((0 : ℕ) : ℂ) = 0 := by simp
  have hshift := (hasSum_nat_add_iff 1
    (f := fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * z ^ n / (n : ℂ))).mpr
    (by simpa [h0] using Complex.hasSum_taylorSeries_log hz)
  refine hshift.congr_fun fun m ↦ ?_
  have hpow : z ^ (m + 1) =
      ((r ^ (m + 1) : ℝ) : ℂ) * Complex.exp (((((m + 1 : ℕ) : ℝ) * θ) : ℝ) * Complex.I) := by
    simp only [z, mul_pow, ← Complex.ofReal_pow,
      ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
  have hsign : (-1 : ℂ) ^ (m + 1 + 1) = ((-1 : ℝ) ^ m : ℂ) := by
    rw [show m + 1 + 1 = m + 2 by ring, pow_add, show (-1 : ℂ) ^ 2 = 1 by ring, mul_one]
    push_cast; rfl
  rw [hsign, hpow]; push_cast; ring

/-- Fourier sine series for `Complex.arg (1 + r * exp (I * θ))` on the open unit disk `|r| < 1`. -/
theorem hasSum_arg_one_add_mul_exp_I {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℝ) ^ m * r ^ (m + 1) * sin (((m + 1 : ℕ) : ℝ) * θ) / ((m + 1 : ℕ) : ℝ))
      (Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * θ))) := by
  have him := Complex.imCLM.hasSum (hasSum_log_one_add_mul_exp_I hr θ)
  rw [Complex.imCLM_apply, Complex.log_im] at him
  refine him.congr_fun fun m ↦ ?_
  simp only [Complex.imCLM_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Fourier cosine series for `Real.log ‖1 + r * exp (I * θ)‖` on the open unit disk `|r| < 1`. -/
theorem hasSum_log_norm_one_add_mul_exp_I {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℝ) ^ m * r ^ (m + 1) * cos (((m + 1 : ℕ) : ℝ) * θ) / ((m + 1 : ℕ) : ℝ))
      (Real.log ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖) := by
  have hre := Complex.reCLM.hasSum (hasSum_log_one_add_mul_exp_I hr θ)
  rw [Complex.reCLM_apply, Complex.log_re] at hre
  refine hre.congr_fun fun m ↦ ?_
  simp only [Complex.reCLM_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero]
  ring

/-- Squared modulus identity `‖1 + r * exp (I * θ)‖ ^ 2 = 1 + r ^ 2 + 2 * r * cos θ`. -/
theorem norm_sq_one_add_mul_exp_I (r θ : ℝ) :
    ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 = 1 + r ^ 2 + 2 * r * cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I, Complex.exp_mul_I]
  have hre : (1 + (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).re = 1 + r * cos θ := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (1 + (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).im = r * sin θ := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [hre, him]
  calc (1 + r * cos θ) * (1 + r * cos θ) + r * sin θ * (r * sin θ)
      = 1 + r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) + 2 * r * cos θ := by ring
    _ = 1 + r ^ 2 + 2 * r * cos θ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Logarithmic modulus identity on the open unit disk `|r| < 1`. -/
theorem log_norm_one_add_mul_exp_I_eq {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    Real.log ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ =
      (1 / 2) * Real.log (1 + r ^ 2 + 2 * r * cos θ) := by
  have hnorm_pos : 0 < ‖1 + (r : ℂ) * Complex.exp (Complex.I * θ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-((r : ℂ) * Complex.exp (Complex.I * θ)))
    have hrn : ‖-((r : ℂ) * Complex.exp (Complex.I * θ))‖ = |r| := by
      simp [Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [sub_neg_eq_add, norm_one, hrn] at htri; linarith
  rw [← norm_sq_one_add_mul_exp_I r θ, ← Real.rpow_natCast _ 2, Real.log_rpow hnorm_pos]
  norm_cast; ring

private def divModEquiv (b : ℕ) (hb : 0 < b) : (ℕ × Fin b) ≃ ℕ where
  toFun p := p.1 * b + p.2.val; invFun m := (m / b, ⟨m % b, Nat.mod_lt m hb⟩)
  left_inv p := by
    rcases p with ⟨k, j⟩; ext
    · dsimp only; rw [mul_comm k b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv m := Nat.div_add_mod' m b

private lemma hasSum_bbp_of_trig_periodic {b : ℕ} (hb : 0 < b) {r : ℝ} (hr0 : r ≠ 0) (a : ℤ)
    (trig : ℝ → ℝ) (htrig : ∀ (x : ℝ) (n : ℤ), trig (x + (n : ℝ) * (2 * π)) = trig x)
    {S : ℝ} (hf : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * r ^ (m + 1) *
      trig (((m + 1 : ℕ) : ℝ) * ((a : ℝ) / b * (2 * π))) / ((m + 1 : ℕ) : ℝ)) S) :
    S = bbp 1 ((-1 : ℝ) ^ b / r ^ b) (fun j : Fin b ↦ r ^ (j.val + 1) * (-1 : ℝ) ^ j.val *
      trig (((j.val : ℝ) + 1) * ((a : ℝ) / b * (2 * π)))) := by
  let A : Fin b → ℝ := fun j ↦
    r ^ (j.val + 1) * (-1 : ℝ) ^ j.val * trig (((j.val : ℝ) + 1) * ((a : ℝ) / b * (2 * π)))
  have hprod : HasSum (fun p : ℕ × Fin b ↦
      (((-1 : ℝ) ^ b / r ^ b) ^ p.1)⁻¹ * (A p.2 / ((p.1 : ℝ) * b + (p.2.val + 1 : ℕ)))) S := by
    refine ((divModEquiv b hb).hasSum_iff.mpr hf).congr_fun fun ⟨k, j⟩ ↦ ?_
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hrpow : r ^ (k * b + j.val + 1) = (r ^ b) ^ k * r ^ (j.val + 1) := by
      rw [add_assoc, pow_add, mul_comm k b, pow_mul]
    have hsign : (-1 : ℝ) ^ (k * b + j.val) = ((-1 : ℝ) ^ b) ^ k * (-1 : ℝ) ^ j.val := by
      rw [pow_add, mul_comm k b, pow_mul]
    have hang : (((k * b + j.val + 1 : ℕ) : ℝ) * ((a : ℝ) / b * (2 * π))) =
        ((j.val : ℝ) + 1) * ((a : ℝ) / b * (2 * π)) + (((k : ℤ) * a : ℤ) : ℝ) * (2 * π) := by
      push_cast; field_simp; ring
    have hbase_inv : (((-1 : ℝ) ^ b / r ^ b) ^ k)⁻¹ = ((-1 : ℝ) ^ b) ^ k * (r ^ b) ^ k := by
      have hk_rb : (r ^ b) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero b hr0)
      have hneg1 : ((-1 : ℝ) ^ b) ^ k * ((-1 : ℝ) ^ b) ^ k = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [div_pow]; apply inv_eq_of_mul_eq_one_right
      rw [show (((-1 : ℝ) ^ b) ^ k / (r ^ b) ^ k) * (((-1 : ℝ) ^ b) ^ k * (r ^ b) ^ k) =
        (((-1 : ℝ) ^ b) ^ k * ((-1 : ℝ) ^ b) ^ k) * ((r ^ b) ^ k / (r ^ b) ^ k) by ring,
        hneg1, div_self hk_rb, mul_one]
    dsimp [divModEquiv]; rw [hsign, hrpow, hang, htrig, hbase_inv]
    rw [show ((k * b + j.val + 1 : ℕ) : ℝ) = (k : ℝ) * b + (j.val + 1 : ℕ) by push_cast; ring]
    dsimp [A]; ring
  have hfiber : HasSum (fun k : ℕ ↦ (((-1 : ℝ) ^ b / r ^ b) ^ k)⁻¹ *
      ∑ j : Fin b, A j / (((k : ℝ) * b + (j.val + 1 : ℕ)) ^ 1)) S :=
    (hprod.prod_fiberwise fun k ↦ hasSum_fintype _).congr_fun fun k ↦ by
      simp only [Finset.mul_sum, pow_one]
  exact hfiber.tsum_eq.symm

/-- Signed Circle-to-BBP identity for `Complex.arg (1 + r * exp (I * 2πa / b))` with `|r| < 1` and
nonzero `r`. -/
theorem arg_one_add_mul_exp_I_eq_bbp_signed {b : ℕ} (hb : 0 < b) {r : ℝ} (hr0 : r ≠ 0)
    (hr1 : |r| < 1) (a : ℤ) :
    Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) =
      bbp 1 ((-1 : ℝ) ^ b / r ^ b) (ctb b r a) := by
  have h := hasSum_bbp_of_trig_periodic hb hr0 a Real.sin Real.sin_add_int_mul_two_pi
    (hasSum_arg_one_add_mul_exp_I hr1 ((a : ℝ) / b * (2 * π)))
  rw [show (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) =
      1 + (r : ℂ) * Complex.exp (Complex.I * (((a : ℝ) / b * (2 * π) : ℝ) : ℂ)) by push_cast; rfl]
  rw [h]; congr 1; ext j; simp [ctb_apply]

/-- Positive-base Circle-to-BBP identity for `Complex.arg (1 + r * exp (I * 2πa / b))` when `b`
is even and `0 < r < 1`. -/
theorem arg_one_add_mul_exp_I_eq_bbp {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (a : ℤ) :
    Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) =
      bbp 1 (1 / r ^ b) (ctb b r a) := by
  have hs := arg_one_add_mul_exp_I_eq_bbp_signed hb hr0.ne' (abs_lt.mpr ⟨by linarith, hr1⟩) a
  rwa [h2.neg_one_pow] at hs

/-- Signed Circle-to-BBP identity for `Real.log ‖1 + r * exp (I * 2πa / b)‖` with `|r| < 1` and
nonzero `r`. -/
theorem log_norm_one_add_mul_exp_I_eq_bbp_signed {b : ℕ} (hb : 0 < b) {r : ℝ} (hr0 : r ≠ 0)
    (hr1 : |r| < 1) (a : ℤ) :
    Real.log ‖1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))‖ =
      bbp 1 ((-1 : ℝ) ^ b / r ^ b) (ctbCos b r a) := by
  have h := hasSum_bbp_of_trig_periodic hb hr0 a Real.cos Real.cos_add_int_mul_two_pi
    (hasSum_log_norm_one_add_mul_exp_I hr1 ((a : ℝ) / b * (2 * π)))
  rw [show (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) =
      1 + (r : ℂ) * Complex.exp (Complex.I * (((a : ℝ) / b * (2 * π) : ℝ) : ℂ)) by push_cast; rfl]
  rw [h]; congr 1; ext j; simp [ctbCos_apply]

/-- Positive-base Circle-to-BBP identity for `Real.log ‖1 + r * exp (I * 2πa / b)‖` when `b` is
even and `0 < r < 1`. -/
theorem log_norm_one_add_mul_exp_I_eq_bbp {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (a : ℤ) :
    Real.log ‖1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))‖ =
      bbp 1 (1 / r ^ b) (ctbCos b r a) := by
  have hs := log_norm_one_add_mul_exp_I_eq_bbp_signed hb hr0.ne' (abs_lt.mpr ⟨by linarith, hr1⟩) a
  rwa [h2.neg_one_pow] at hs

/-- Explicit `(1 / 2) * log (1 + r ^ 2 + 2 * r * cos (2πa / b))` Circle-to-BBP identity when `b` is
even and `0 < r < 1`. -/
theorem one_half_log_eq_bbp {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (a : ℤ) :
    (1 / 2) * Real.log (1 + r ^ 2 + 2 * r * cos ((a : ℝ) / b * (2 * π))) =
      bbp 1 (1 / r ^ b) (ctbCos b r a) := by
  have hlog := log_norm_one_add_mul_exp_I_eq (abs_lt.mpr ⟨by linarith, hr1⟩)
    ((a : ℝ) / b * (2 * π))
  have harg : Complex.I * (((a : ℝ) / b * (2 * π) : ℝ) : ℂ) =
      Complex.I * ((a : ℝ) / b * (2 * π)) := by push_cast; rfl
  rw [harg] at hlog; rw [← hlog, log_norm_one_add_mul_exp_I_eq_bbp hb h2 hr0 hr1]

/-- Sharpness counterexample: dropping the alternating sign `(-1) ^ b` for odd period `b = 3`
breaks the Circle-to-BBP identity. -/
theorem not_arg_one_add_mul_exp_I_eq_bbp_odd :
    Complex.arg (1 + ((1 / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((1 : ℤ) : ℝ) / (3 : ℕ) * (2 * π)))) ≠
      bbp 1 (1 / (1 / 2 : ℝ) ^ 3) (ctb 3 (1 / 2) 1) := by
  have hs := arg_one_add_mul_exp_I_eq_bbp_signed (b := 3) (by norm_num) (r := 1 / 2)
    (by norm_num) (by norm_num) 1
  rw [show (-1 : ℝ) ^ 3 / (1 / 2 : ℝ) ^ 3 = -8 by norm_num] at hs
  rw [hs, show (1 / (1 / 2 : ℝ) ^ 3) = 8 by norm_num]
  let A : Fin 3 → ℝ := ctb 3 (1 / 2) 1
  let S : ℕ → ℝ := fun k ↦ ∑ j : Fin 3, A j / (((k : ℝ) * 3 + (j.val + 1 : ℕ)) ^ 1)
  have hsin2 : 0 < sin (2 * π / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hA0 : 0 < A 0 := by
    dsimp [A]; rw [ctb_apply, show (((0 : Fin 3).val : ℝ) + 1) *
      (((1 : ℤ) : ℝ) / (3 : ℕ) * (2 * π)) = 2 * π / 3 by simp; ring]; norm_num; exact hsin2
  have hA1 : 0 < A 1 := by
    dsimp [A]; rw [ctb_apply, show (((1 : Fin 3).val : ℝ) + 1) *
      (((1 : ℤ) : ℝ) / (3 : ℕ) * (2 * π)) = 2 * π - 2 * π / 3 by simp; ring,
      Real.sin_two_pi_sub]; norm_num; exact hsin2
  have hA2 : A 2 = 0 := by
    dsimp [A]; rw [ctb_apply, show (((2 : Fin 3).val : ℝ) + 1) *
      (((1 : ℤ) : ℝ) / (3 : ℕ) * (2 * π)) = 2 * π by simp; ring, Real.sin_two_pi, mul_zero]
  have hS_pos : ∀ k : ℕ, 0 < S k := fun k ↦ by
    simp only [S, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_one, hA2,
      zero_div, add_zero]
    exact add_pos (div_pos hA0 (by positivity)) (div_pos hA1 (by positivity))
  have hneg : Summable (fun k : ℕ ↦ ((-8 : ℝ) ^ k)⁻¹ * S k) :=
    summable_bbp 1 (b := -8) (by norm_num) A
  have hpos : Summable (fun k : ℕ ↦ ((8 : ℝ) ^ k)⁻¹ * S k) :=
    summable_bbp 1 (b := 8) (by norm_num) A
  have hdiff : bbp 1 8 A - bbp 1 (-8) A =
      ∑' k : ℕ, (((8 : ℝ) ^ k)⁻¹ - ((-8 : ℝ) ^ k)⁻¹) * S k := by
    simp only [bbp_def, S, Nat.cast_ofNat]
    rw [← hpos.tsum_sub hneg]; exact tsum_congr fun k ↦ by ring
  have hnonneg : ∀ k : ℕ, 0 ≤ (((8 : ℝ) ^ k)⁻¹ - ((-8 : ℝ) ^ k)⁻¹) * S k := fun k ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_pow, sub_self, zero_mul]
    · rw [hk.neg_pow, inv_neg, sub_neg_eq_add]; exact mul_nonneg (by positivity) (hS_pos k).le
  have hdp : 0 < bbp 1 8 A - bbp 1 (-8) A := by
    rw [hdiff]
    exact ((hpos.sub hneg).congr fun k ↦ by ring).tsum_pos hnonneg 1 (by norm_num; exact hS_pos 1)
  exact ne_of_lt (sub_pos.mp hdp)

/-- Positive Circle-to-BBP check: `Real.arctan (1 / 2) = bbp 1 16 ![1 / 2, 0, -1 / 8, 0]`. -/
theorem arctan_half_eq_bbp : arctan (1 / 2) = bbp 1 16 ![1 / 2, 0, -1 / 8, 0] := by
  have harg := arg_one_add_mul_exp_I_eq_bbp (b := 4) (by norm_num) ⟨2, rfl⟩ (r := 1 / 2)
    (by norm_num) (by norm_num) 1
  have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) / (4 : ℕ) * (2 * π))) = Complex.I := by
    rw [show Complex.I * (((1 : ℤ) : ℝ) / (4 : ℕ) * (2 * π)) = (π : ℂ) / 2 * Complex.I by
      push_cast; ring]; exact Complex.exp_pi_div_two_mul_I
  have hctb : ctb 4 (1 / 2) 1 = ![1 / 2, 0, -1 / 8, 0] := by
    ext j; fin_cases j <;> rw [ctb_apply]
    · rw [show (((0 : ℕ) : ℝ) + 1) * (((1 : ℤ) : ℝ) / (4 : ℕ) * (2 * π)) = π / 2 by
        push_cast; ring, Real.sin_pi_div_two]; norm_num
    · rw [show (((1 : ℕ) : ℝ) + 1) * (((1 : ℤ) : ℝ) / (4 : ℕ) * (2 * π)) = π by
        push_cast; ring, Real.sin_pi]; norm_num
    · rw [show (((2 : ℕ) : ℝ) + 1) * (((1 : ℤ) : ℝ) / (4 : ℕ) * (2 * π)) = π / 2 + π by
        push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two]; norm_num
    · rw [show (((3 : ℕ) : ℝ) + 1) * (((1 : ℤ) : ℝ) / (4 : ℕ) * (2 * π)) = 2 * π by
        push_cast; ring, Real.sin_two_pi]; norm_num
  have harctan : Complex.arg (1 + ((1 / 2 : ℝ) : ℂ) * Complex.I) = arctan (1 / 2) := by
    have htan : Real.tan (Complex.arg (1 + ((1 / 2 : ℝ) : ℂ) * Complex.I)) = 1 / 2 := by
      rw [Complex.tan_arg]; simp
    have hlt : |Complex.arg (1 + ((1 / 2 : ℝ) : ℂ) * Complex.I)| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
    conv_rhs => rw [← htan]
    exact (Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2).symm
  rw [hexp, harctan, show 1 / (1 / 2 : ℝ) ^ 4 = 16 by norm_num, hctb] at harg; exact harg

end CircleSeries

/-! ### Unit-phase algebraic conjugate criterion -/

section UnitPhase

/-- For non-zero complex numbers `c i` and integer weights `w i`, `exp (I * ∑ i, w i * (c i).arg)`
equals the product of unit-phase powers `(c i / ‖c i‖) ^ (w i)`. -/
theorem exp_I_mul_sum_arg {ι : Type*} [Fintype ι] {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) (w : ι → ℤ) :
    Complex.exp (Complex.I * ∑ i, (w i : ℝ) * (c i).arg) = ∏ i, (c i / (‖c i‖ : ℂ)) ^ (w i) := by
  have hsum : Complex.I * ((∑ i, (w i : ℝ) * (c i).arg : ℝ) : ℂ) =
      ∑ i, (w i : ℂ) * ((c i).arg * Complex.I) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring
  rw [hsum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hunit : c i / (‖c i‖ : ℂ) = Complex.exp ((c i).arg * Complex.I) := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc i))), mul_comm,
      Complex.norm_mul_exp_arg_mul_I]
  rw [hunit, ← Complex.exp_intCast_mul]

private lemma prod_zpow_eq_norm_mul_exp_I {ι : Type*} [Fintype ι] {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (w : ι → ℤ) : ∏ i, c i ^ (w i) =
      ((∏ i, ‖c i‖ ^ (w i) : ℝ) : ℂ) * Complex.exp (Complex.I * ∑ i, (w i : ℝ) * (c i).arg) := by
  rw [exp_I_mul_sum_arg hc w]; push_cast; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← mul_zpow, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc i)))]

/-- Algebraic conjugate product criterion: `∏ i, c i ^ (w i) = ∏ i, (conj (c i)) ^ (w i)` holds
if and only if `∑ i, (w i : ℝ) * (c i).arg` is an integer multiple of `π`. -/
theorem prod_zpow_eq_conj_iff_exists_int_mul_pi {ι : Type*} [Fintype ι] {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (w : ι → ℤ) :
    ∏ i, c i ^ (w i) = ∏ i, (starRingEnd ℂ (c i)) ^ (w i) ↔
      ∃ k : ℤ, ∑ i, (w i : ℝ) * (c i).arg = (k : ℝ) * π := by
  let R : ℝ := ∏ i, ‖c i‖ ^ (w i); let Φ : ℝ := ∑ i, (w i : ℝ) * (c i).arg
  have hR_ne : (R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun i _ ↦ zpow_pos (norm_pos_iff.mpr (hc i)) _).ne'
  have hP : ∏ i, c i ^ (w i) = (R : ℂ) * Complex.exp (Complex.I * Φ) :=
    prod_zpow_eq_norm_mul_exp_I hc w
  have hQ : ∏ i, (starRingEnd ℂ (c i)) ^ (w i) = (R : ℂ) * Complex.exp (-(Complex.I * Φ)) := by
    have hconj : ∏ i, (starRingEnd ℂ (c i)) ^ (w i) = starRingEnd ℂ (∏ i, c i ^ (w i)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (map_zpow₀ (starRingEnd ℂ) (c i) (w i)).symm
    rw [hconj, hP, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hP, hQ, mul_right_inj' hR_ne, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    have hl : (Complex.I * (Φ : ℂ)).im = Φ := by simp
    have hr : (-(Complex.I * (Φ : ℂ)) + (k : ℂ) * (2 * (π : ℂ) * Complex.I)).im =
        -Φ + (k : ℝ) * (2 * π) := by simp [mul_assoc]
    rw [hl, hr] at him; linarith
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [show (Φ : ℂ) = (k : ℂ) * π by exact_mod_cast hk]; ring⟩

/-- Exact integer multiple of `π` from conjugate product equality and a `< π` localization bound. -/
theorem sum_mul_arg_eq_int_mul_pi_of_prod_eq_conj {ι : Type*} [Fintype ι] {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (w : ι → ℤ) (m : ℤ)
    (hconj : ∏ i, c i ^ (w i) = ∏ i, (starRingEnd ℂ (c i)) ^ (w i))
    (hbound : |∑ i, (w i : ℝ) * (c i).arg - (m : ℝ) * π| < π) :
    ∑ i, (w i : ℝ) * (c i).arg = (m : ℝ) * π := by
  obtain ⟨k, hk⟩ := (prod_zpow_eq_conj_iff_exists_int_mul_pi hc w).mp hconj
  rw [hk, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos] at hbound
  have hkm : |(k : ℝ) - (m : ℝ)| < 1 :=
    lt_of_mul_lt_mul_right (by simpa using hbound) Real.pi_pos.le
  have heq : k = m := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hkm))
  rw [hk, heq]

/-- Exact integer multiple of `π` from real-axis alignment with prescribed sign and a `< 2 * π`
localization bound. -/
theorem sum_mul_arg_eq_int_mul_pi_of_prod_sign {ι : Type*} [Fintype ι] {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (w : ι → ℤ) (m : ℤ)
    (him : (∏ i, c i ^ (w i)).im = 0) (hre : 0 < (-1 : ℝ) ^ m * (∏ i, c i ^ (w i)).re)
    (hbound : |∑ i, (w i : ℝ) * (c i).arg - (m : ℝ) * π| < 2 * π) :
    ∑ i, (w i : ℝ) * (c i).arg = (m : ℝ) * π := by
  let P : ℂ := ∏ i, c i ^ (w i); let R : ℝ := ∏ i, ‖c i‖ ^ (w i)
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ zpow_pos (norm_pos_iff.mpr (hc i)) _
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  let Φ : ℝ := ∑ i, (w i : ℝ) * (c i).arg
  have hP_eq : P = (R : ℂ) * Complex.exp (Complex.I * Φ) := prod_zpow_eq_norm_mul_exp_I hc w
  have hnorm_P : ‖P‖ = R := by
    rw [hP_eq, norm_mul, Complex.norm_of_nonneg hR_pos.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq : (P.re / R) ^ 2 = 1 := by
    have hns : ‖P‖ ^ 2 = P.re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
    rw [hnorm_P] at hns; field_simp [hR_pos.ne']; linarith
  have hsign : P.re / R = (-1 : ℝ) ^ m := by
    have hpm : P.re / R = 1 ∨ P.re / R = -1 := sq_eq_one_iff.mp hsq
    have hpos : 0 < (-1 : ℝ) ^ m * (P.re / R) := by rw [← mul_div_assoc]; exact div_pos hre hR_pos
    rcases Int.even_or_odd m with hm | hm <;>
      · rw [hm.neg_one_zpow] at hpos ⊢; rcases hpm with h1 | h1 <;> linarith
  have hexp_eq : Complex.exp (Complex.I * Φ) = Complex.exp (Complex.I * ((m : ℝ) * π)) := by
    have h1 : Complex.exp (Complex.I * Φ) = ((P.re / R : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hR_ne
      calc (R : ℂ) * Complex.exp (Complex.I * Φ) = P := hP_eq.symm
        _ = (P.re : ℂ) := Complex.ext rfl (by simpa [P] using him)
        _ = (R : ℂ) * ((P.re / R : ℝ) : ℂ) := by push_cast; field_simp [hR_pos.ne']
    have h2 : Complex.exp (Complex.I * ((m : ℝ) * π)) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [Complex.ofReal_intCast, show Complex.I * ((m : ℂ) * (π : ℂ)) =
        (m : ℂ) * ((π : ℂ) * Complex.I) by ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
        ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_zpow]
    rw [h1, h2, hsign]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have him' : Φ = (m : ℝ) * π + (k : ℝ) * (2 * π) := by
    have h := congrArg Complex.im hk
    have hl : (Complex.I * (Φ : ℂ)).im = Φ := by simp
    have hr : (Complex.I * ((m : ℝ) * π : ℂ) + (k : ℂ) * (2 * (π : ℂ) * Complex.I)).im =
        (m : ℝ) * π + (k : ℝ) * (2 * π) := by simp [mul_assoc]
    rw [hl, hr] at h; exact h
  rw [show Φ - (m : ℝ) * π = (k : ℝ) * (2 * π) by linarith, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hbound
  have hk_abs : |(k : ℝ)| < 1 :=
    lt_of_mul_lt_mul_right (by simpa using hbound) (by positivity : (0 : ℝ) ≤ 2 * π)
  have hk_zero : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
  subst hk_zero; simpa using him'

/-- Exact vanishing of `∑ i, (w i : ℝ) * (c i).arg` when `∏ i, c i ^ (w i)` is positive real and
`|∑ i, (w i : ℝ) * (c i).arg| < 2 * π`. -/
theorem sum_mul_arg_eq_zero_of_prod_re_pos {ι : Type*} [Fintype ι] {c : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (w : ι → ℤ) (him : (∏ i, c i ^ (w i)).im = 0)
    (hre : 0 < (∏ i, c i ^ (w i)).re) (hbound : |∑ i, (w i : ℝ) * (c i).arg| < 2 * π) :
    ∑ i, (w i : ℝ) * (c i).arg = 0 := by
  simpa using sum_mul_arg_eq_int_mul_pi_of_prod_sign hc w 0 him
    (by simpa using hre) (by simpa using hbound)

private lemma one_add_mul_exp_I_ne_zero {r : ℝ} (hr : |r| < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    1 + (r : ℂ) * u ≠ 0 := by
  intro h; have heq : (r : ℂ) * u = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖(r : ℂ) * u‖ = |r| := by simp [Real.norm_eq_abs, hu]
  rw [heq, norm_neg, norm_one] at hnorm; linarith

private lemma one_lt_abs_one_div_pow {b : ℕ} (hb : 0 < b) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 < |1 / r ^ b| := by
  rw [abs_of_pos (one_div_pos.mpr (pow_pos hr0 b))]
  exact one_lt_one_div (pow_pos hr0 b) (pow_lt_one₀ hr0.le hr1 hb.ne')

private lemma norm_exp_I_mul_div (a : ℤ) (b : ℕ) :
    ‖Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))‖ = 1 := by
  rw [show Complex.I * ((a : ℝ) / (b : ℂ) * (2 * π)) =
      (((a : ℝ) / b * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma bbp_sum_ctb_eq_sum_arg {ι : Type*} [Fintype ι] {b : ℕ} (hb : 0 < b) (h2 : Even b)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a w : ι → ℤ) :
    bbp 1 (1 / r ^ b) (∑ i, (w i : ℝ) • ctb b r (a i)) = ∑ i, (w i : ℝ) *
      Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * ((a i : ℝ) / b * (2 * π)))) := by
  rw [bbp_sum 1 (one_lt_abs_one_div_pow hb hr0 hr1) Finset.univ (fun i ↦ (w i : ℝ))
    (fun i ↦ ctb b r (a i))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [arg_one_add_mul_exp_I_eq_bbp hb h2 hr0 hr1 (a i)]

/-- Unit-phase conjugate criterion specialized to Circle-to-BBP sums: conjugate product equality
together with `< π` localization yields an exact integer multiple of `π`. -/
theorem bbp_sum_eq_int_mul_pi_of_prod_eq_conj {ι : Type*} [Fintype ι] {b : ℕ} (hb : 0 < b)
    (h2 : Even b) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a w : ι → ℤ) (m : ℤ)
    (hconj :
      ∏ i, (1 + (r : ℂ) * Complex.exp (Complex.I * ((a i : ℝ) / b * (2 * π)))) ^ (w i) =
        ∏ i, (starRingEnd ℂ
          (1 + (r : ℂ) * Complex.exp (Complex.I * ((a i : ℝ) / b * (2 * π))))) ^ (w i))
    (hbound : |bbp 1 (1 / r ^ b) (∑ i, (w i : ℝ) • ctb b r (a i)) - (m : ℝ) * π| < π) :
    bbp 1 (1 / r ^ b) (∑ i, (w i : ℝ) • ctb b r (a i)) = (m : ℝ) * π := by
  have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [bbp_sum_ctb_eq_sum_arg hb h2 hr0 hr1 a w] at hbound ⊢
  exact sum_mul_arg_eq_int_mul_pi_of_prod_eq_conj
    (fun i ↦ one_add_mul_exp_I_ne_zero hrabs (norm_exp_I_mul_div (a i) b)) w m hconj hbound

/-- Unit-phase positive-real criterion specialized to Circle-to-BBP sums: real-axis alignment with
positive real part and `< 2 * π` localization yields an exact zero BBP relation. -/
theorem bbp_sum_eq_zero_of_prod_re_pos {ι : Type*} [Fintype ι] {b : ℕ} (hb : 0 < b)
    (h2 : Even b) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a w : ι → ℤ)
    (him :
      (∏ i, (1 + (r : ℂ) * Complex.exp (Complex.I * ((a i : ℝ) / b * (2 * π)))) ^ (w i)).im = 0)
    (hre :
      0 < (∏ i, (1 + (r : ℂ) * Complex.exp (Complex.I * ((a i : ℝ) / b * (2 * π)))) ^ (w i)).re)
    (hbound : |bbp 1 (1 / r ^ b) (∑ i, (w i : ℝ) • ctb b r (a i))| < 2 * π) :
    bbp 1 (1 / r ^ b) (∑ i, (w i : ℝ) • ctb b r (a i)) = 0 := by
  have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [bbp_sum_ctb_eq_sum_arg hb h2 hr0 hr1 a w] at hbound ⊢
  exact sum_mul_arg_eq_zero_of_prod_re_pos
    (fun i ↦ one_add_mul_exp_I_ne_zero hrabs (norm_exp_I_mul_div (a i) b)) w him hre hbound

end UnitPhase

/-! ### Classical base-16, length-8 BBP formula for `π` -/

section ClassicalBBP

private lemma bbp_sixteen_eight_integrand_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (8 - 4 * t) / (t ^ 2 - 2 * t + 2) - 4 * t / (2 - t ^ 2) =
      16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8) := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht8 : t ^ 8 ≤ 1 := pow_le_one₀ ht0 ht1
  have h1 : t ^ 2 - 2 * t + 2 ≠ 0 := by nlinarith
  have h2 : 2 - t ^ 2 ≠ 0 := by linarith
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (by linarith)]; ring

private lemma hasDerivAt_bbp_sixteen_eight_antideriv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦
        2 * Real.log (2 - s ^ 2) - 2 * Real.log (s ^ 2 - 2 * s + 2) + 4 * Real.arctan (s - 1))
      (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8)) t := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h1 : t ^ 2 - 2 * t + 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have h2 : 2 - t ^ 2 ≠ 0 := by linarith
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hd1 : HasDerivAt (fun s : ℝ ↦ 2 - s ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub hsq
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 2 * s + 2) (2 * t - 2) t := by
    simpa using (hsq.fun_sub (by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ))).add_const 2
  have hd3 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const (1 : ℝ)
  convert ((hd1.log h2).const_mul 2).fun_sub ((hd2.log h1).const_mul 2) |>.fun_add
    ((hd3.arctan).const_mul 4) using 1
  rw [← bbp_sixteen_eight_integrand_eq ht.1 ht.2,
    show 1 + (t - 1) ^ 2 = t ^ 2 - 2 * t + 2 by ring, ← mul_div_assoc, ← mul_div_assoc]
  have ha : 2 * -(2 * t) / (2 - t ^ 2) = -(4 * t / (2 - t ^ 2)) := by ring
  have hb : -(2 * (2 * t - 2) / (t ^ 2 - 2 * t + 2)) + 4 * (1 / (t ^ 2 - 2 * t + 2) * 1) =
      (8 - 4 * t) / (t ^ 2 - 2 * t + 2) := by
    rw [mul_one, mul_one_div, ← neg_div, ← add_div]; congr 1; ring
  linarith

/-- Integral evaluation giving `π` for the classical base-`16`, length-`8` BBP formula. -/
theorem integral_bbp_sixteen_eight_eq_pi :
    ∫ t in (0 : ℝ)..1, 16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8) = π := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
      have ht8 : t ^ 8 ≤ 1 := pow_le_one₀ ht.1 ht.2; linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦
        2 * Real.log (2 - s ^ 2) - 2 * Real.log (s ^ 2 - 2 * s + 2) + 4 * Real.arctan (s - 1))
      (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact hasDerivAt_bbp_sixteen_eight_antideriv ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num [arctan_neg, arctan_one]; ring

/-- Explicit series form of the classical Bailey--Borwein--Plouffe formula for `π`. -/
theorem pi_eq_tsum_sixteen_eight :
    π = ∑' k : ℕ, (1 / (16 : ℝ) ^ k) * (4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
      1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6)) := by
  let G : ℕ → ℝ → ℝ := fun k t ↦
    ((16 : ℝ) ^ k)⁻¹ * (4 * t ^ (8 * k) - 2 * t ^ (8 * k + 3) - t ^ (8 * k + 4) - t ^ (8 * k + 5))
  have hmeas : ∀ k : ℕ,
      MeasureTheory.AEStronglyMeasurable (G k) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    fun k ↦ (by fun_prop : Continuous (G k)).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc (0 : ℝ) 1 → ‖G k t‖ ≤ 8 * (16 : ℝ)⁻¹ ^ k := fun k ↦ by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hpow : ∀ m : ℕ, 0 ≤ t ^ m ∧ t ^ m ≤ 1 := fun m ↦
      ⟨pow_nonneg ht.1.le _, pow_le_one₀ ht.1.le ht.2⟩
    have hpoly :
        ‖4 * t ^ (8 * k) - 2 * t ^ (8 * k + 3) - t ^ (8 * k + 4) - t ^ (8 * k + 5)‖ ≤ 8 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [hpow (8 * k), hpow (8 * k + 3), hpow (8 * k + 4), hpow (8 * k + 5)]
    rw [norm_mul, Real.norm_of_nonneg (by positivity), ← inv_pow, mul_comm]; gcongr
  have hsum_bound : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc (0 : ℝ) 1 → Summable (fun k : ℕ ↦ 8 * (16 : ℝ)⁻¹ ^ k) :=
    Filter.Eventually.of_forall fun _ _ ↦
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
  have hlim : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun k : ℕ ↦ G k t) (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8)) := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht; have ht8 : t ^ 8 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hscaled := (hasSum_geometric_of_lt_one (r := t ^ 8 / 16)
      (div_nonneg (pow_nonneg ht.1.le 8) (by norm_num)) (by linarith)).mul_left
      (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)
    rw [show (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) * (1 - t ^ 8 / 16)⁻¹ =
        16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8) by
      rw [← div_eq_mul_inv, div_eq_div_iff (by linarith) (by linarith)]; ring] at hscaled
    exact hscaled.congr_fun fun k ↦ by
      dsimp [G]; rw [div_pow, ← pow_mul, pow_add, pow_add, pow_add]; ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ 8 * (16 : ℝ)⁻¹ ^ k) hmeas hbound hsum_bound intervalIntegrable_const hlim
  rw [integral_bbp_sixteen_eight_eq_pi] at hdom
  have hint : ∀ c : ℝ, ∀ m : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ c * t ^ m) MeasureTheory.volume 0 1 := fun c m ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_eval : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, G k t = (1 / (16 : ℝ) ^ k) *
      (4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
        1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6)) := fun k ↦ by
    dsimp [G]; rw [intervalIntegral.integral_const_mul]
    have h1 := hint 1 (8 * k + 4); have h2 := hint 1 (8 * k + 5); simp only [one_mul] at h1 h2
    rw [intervalIntegral.integral_sub (((hint 4 (8 * k)).sub (hint 2 (8 * k + 3))).sub h1) h2,
      intervalIntegral.integral_sub ((hint 4 (8 * k)).sub (hint 2 (8 * k + 3))) h1,
      intervalIntegral.integral_sub (hint 4 (8 * k)) (hint 2 (8 * k + 3)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, one_div]; ring
  simp_rw [hint_eval] at hdom; exact hdom.tsum_eq.symm

/-- The classical Bailey--Borwein--Plouffe formula for `π`:
`π = bbp 1 16 ![4, 0, 0, -2, -1, -1, 0, 0]`. -/
theorem pi_eq_bbp_sixteen_eight : π = bbp 1 16 ![4, 0, 0, -2, -1, -1, 0, 0] := by
  rw [pi_eq_tsum_sixteen_eight, bbp_def]
  refine tsum_congr fun k ↦ ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, pow_one, one_div]
  norm_num; ring

end ClassicalBBP

end Real
