module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Periodic Poisson Summation and Band-Limited Schwartz Majorants

This module develops the Fouvry–Kowalski–Michel periodic Poisson summation formula for integer sums
weighted by periodic arithmetic functions modulo `c ≥ 1` against Schwartz or smooth compactly
supported envelopes, together with nonnegative real-valued band-limited Schwartz majorants of
compact intervals on `ℝ`.

## Main declarations

* `ZMod.periodicDFT`: the unnormalized periodic discrete Fourier transform
  `∑ a ∈ Finset.range c, K a * exp (-2πi a ℓ / c)`, bridged to `ZMod.dft` (`𝓕`) via
  `ZMod.periodicDFT_eq_dft`, with periodicity (`ZMod.periodic_periodicDFT`), triangle bound
  (`ZMod.norm_periodicDFT_le_sum_range`), constant transform (`ZMod.periodicDFT_const`), and
  Parseval–Plancherel identity (`ZMod.sum_norm_periodicDFT_sq`).
* `ZMod.tsum_periodic_mul_schwartz`: periodic Poisson summation over `ℤ` for a `c`-periodic
  function `K : ℤ → ℂ` and `V : 𝓢(ℝ, ℂ)`.
* `ZMod.tsum_periodic_mul_schwartz_of_even`, `ZMod.tsum_nat_succ_periodic_mul_schwartz`,
  `ZMod.tsum_periodic_mul_of_hasCompactSupport`,
  `ZMod.tsum_periodic_mul_of_hasCompactSupport_of_even`, and
  `ZMod.tsum_nat_succ_periodic_mul_of_hasCompactSupport`: specializations to even, positively
  supported, and smooth compactly supported test functions.
* `ZMod.exists_even_hasCompactSupport_tsum_nat_succ_ne`: concrete witness demonstrating that the
  one-sided `ℕ` sum `∑' n, K (n + 1) * V (n + 1)` need not equal the bilateral dual series for an
  even `V ∈ C_c^∞(ℝ, ℂ)`.
* `ZMod.tsum_periodic_mul_schwartz_div_eq_finset_sum`: exact finite-sum reduction of the dual
  Poisson series when `𝓕 V` vanishes outside `(-B, B)`.
* `SchwartzMap.fejerBandKernel`, `SchwartzMap.exists_bandLimited_majorant_Icc`,
  `SchwartzMap.dyadicBandMajorant`, `SchwartzMap.dyadicBandCutoff`, and
  `SchwartzMap.dyadicBandFourierBound`: nonnegative real-valued band-limited Fejér–Schwartz kernel
  and majorants of `[a, b]` and `[1, 2]`.

## References

* Ikuya Kaneko, *On a Finite Field Analogue of van der Corput Differencing*, arXiv:2312.02525
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff Convolution FourierTransform Real SchwartzMap Topology

private def realScaleCLE (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' r x := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  invFun x := a⁻¹ * x
  left_inv x := by simp [ha]
  right_inv x := by simp [ha]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma realScaleCLE_apply (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    realScaleCLE a ha x = a * x := rfl

private lemma summable_norm_int_schwartz (f : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℤ ↦ ‖f (n : ℝ)‖) := by
  have hdecay :=
    (f.isBigO_cocompact_rpow (-2)).norm_left.comp_tendsto Int.tendsto_coe_cofinite
  refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
  simpa only [Function.comp_def, Real.norm_eq_abs] using hdecay

namespace ZMod

/-! ### 1. Periodic Discrete Fourier Transform Modulo `c` -/

/-- The unnormalized periodic discrete Fourier transform of `K : ℤ → ℂ` modulo `c`,
defined as `∑ a ∈ Finset.range c, K a * exp (-2πi a ℓ / c)`. -/
def periodicDFT (c : ℕ) (K : ℤ → ℂ) (ℓ : ℤ) : ℂ :=
  ∑ a ∈ Finset.range c,
    K a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (ℓ : ℂ) / (c : ℂ))

/-- Unfolding identity for `ZMod.periodicDFT` as a function of `ℓ : ℤ`. -/
theorem periodicDFT_def (c : ℕ) (K : ℤ → ℂ) :
    periodicDFT c K = fun ℓ : ℤ ↦
      ∑ a ∈ Finset.range c,
        K a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (ℓ : ℂ) / (c : ℂ)) := by
  rfl

/-- Pointwise evaluation of `ZMod.periodicDFT c K` at `ℓ : ℤ`. -/
@[grind =]
theorem periodicDFT_apply (c : ℕ) (K : ℤ → ℂ) (ℓ : ℤ) :
    periodicDFT c K ℓ =
      ∑ a ∈ Finset.range c,
        K a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (ℓ : ℂ) / (c : ℂ)) := by
  rfl

/-- At modulus `0`, `ZMod.periodicDFT 0 K` vanishes identically. -/
@[simp, grind =]
theorem periodicDFT_zero_modulus (K : ℤ → ℂ) (ℓ : ℤ) :
    periodicDFT 0 K ℓ = 0 := by
  simp [periodicDFT_apply]

/-- The periodic discrete Fourier transform of the zero sequence vanishes identically. -/
@[simp, grind =]
theorem periodicDFT_zero_right (c : ℕ) (ℓ : ℤ) :
    periodicDFT c 0 ℓ = 0 := by
  simp [periodicDFT_apply]

/-- Additivity of `ZMod.periodicDFT` in the input sequence `K`. -/
theorem periodicDFT_add (c : ℕ) (K₁ K₂ : ℤ → ℂ) (ℓ : ℤ) :
    periodicDFT c (K₁ + K₂) ℓ = periodicDFT c K₁ ℓ + periodicDFT c K₂ ℓ := by
  simp only [periodicDFT_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Compatibility of `ZMod.periodicDFT` with subtraction of sequences. -/
theorem periodicDFT_sub (c : ℕ) (K₁ K₂ : ℤ → ℂ) (ℓ : ℤ) :
    periodicDFT c (K₁ - K₂) ℓ = periodicDFT c K₁ ℓ - periodicDFT c K₂ ℓ := by
  simp only [periodicDFT_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Complex-linearity of `ZMod.periodicDFT` under scalar multiplication. -/
theorem periodicDFT_smul (c : ℕ) (z : ℂ) (K : ℤ → ℂ) (ℓ : ℤ) :
    periodicDFT c (z • K) ℓ = z * periodicDFT c K ℓ := by
  simp only [periodicDFT_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Compatibility of `ZMod.periodicDFT` with pointwise constant multiplication. -/
theorem periodicDFT_const_mul (c : ℕ) (z : ℂ) (K : ℤ → ℂ) (ℓ : ℤ) :
    periodicDFT c (fun n ↦ z * K n) ℓ = z * periodicDFT c K ℓ :=
  periodicDFT_smul c z K ℓ

/-- `ZMod.periodicDFT c K` depends only on the values of `K` on `Finset.range c`. -/
theorem periodicDFT_congr_range {c : ℕ} {K₁ K₂ : ℤ → ℂ}
    (h : ∀ a ∈ Finset.range c, K₁ a = K₂ a) (ℓ : ℤ) :
    periodicDFT c K₁ ℓ = periodicDFT c K₂ ℓ := by
  rw [periodicDFT_apply, periodicDFT_apply]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [h a ha]

/-- For `c ≠ 0`, `ZMod.periodicDFT c K ℓ` coincides with the finite-group discrete Fourier
transform `ZMod.dft` (`𝓕`) of `x ↦ K x.val` evaluated at `(ℓ : ZMod c)`. -/
theorem periodicDFT_eq_dft {c : ℕ} [NeZero c] (K : ℤ → ℂ) (ℓ : ℤ) :
    periodicDFT c K ℓ = 𝓕 (fun x : ZMod c ↦ K x.val) (ℓ : ZMod c) := by
  rw [ZMod.dft_apply, periodicDFT_apply,
    ← ZMod.sum_val_eq_sum_range (n := c)
      (fun a : ℕ ↦ K a * cexp (-2 * π * I * (a : ℂ) * (ℓ : ℂ) / (c : ℂ)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : -(j * (ℓ : ZMod c)) = ((-((j.val : ℤ) * ℓ) : ℤ) : ZMod c) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hj, ZMod.stdAddChar_coe, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- For `c ≠ 0`, `ZMod.periodicDFT c K` is `c`-periodic on `ℤ`. -/
theorem periodic_periodicDFT (c : ℕ) [NeZero c] (K : ℤ → ℂ) :
    Function.Periodic (periodicDFT c K) (c : ℤ) := fun ℓ ↦ by
  have hcast : ((ℓ + c : ℤ) : ZMod c) = (ℓ : ZMod c) := by simp
  rw [periodicDFT_eq_dft, periodicDFT_eq_dft, hcast]

/-- Triangle-inequality bound `‖periodicDFT c K ℓ‖ ≤ ∑ a ∈ Finset.range c, ‖K a‖`. -/
theorem norm_periodicDFT_le_sum_range (c : ℕ) (K : ℤ → ℂ) (ℓ : ℤ) :
    ‖periodicDFT c K ℓ‖ ≤ ∑ a ∈ Finset.range c, ‖K a‖ := by
  rw [periodicDFT_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
  have hexp : -2 * π * I * (a : ℂ) * (ℓ : ℂ) / (c : ℂ) =
      ((-2 * π * (a : ℝ) * (ℓ : ℝ) / (c : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `c ≠ 0`, the periodic discrete Fourier transform of a constant function `z` equals
`c * z` at multiples of `c` and `0` otherwise. -/
theorem periodicDFT_const {c : ℕ} [NeZero c] (z : ℂ) (ℓ : ℤ) :
    periodicDFT c (fun _ ↦ z) ℓ = if (c : ℤ) ∣ ℓ then (c : ℂ) * z else 0 := by
  rw [periodicDFT_eq_dft, ZMod.dft_apply]
  have hsum : (∑ j : ZMod c, ZMod.stdAddChar (-(j * (ℓ : ZMod c))) • z) =
      (∑ j : ZMod c, (ZMod.stdAddChar.mulShift (-(ℓ : ZMod c))) j) * z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, AddChar.mulShift_apply]
    congr 2
    ring
  rw [hsum]
  split_ifs with h
  · have h0 : -((ℓ : ZMod c)) = 0 := by
      rw [neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h
    simp [h0, ZMod.card]
  · have hne : -((ℓ : ZMod c)) ≠ 0 := by
      rw [neg_ne_zero, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h
    rw [AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar c hne), zero_mul]

private lemma stdAddChar_conj {c : ℕ} [NeZero c] (x : ZMod c) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hne : ZMod.stdAddChar x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  apply mul_left_cancel₀ hne
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- Parseval–Plancherel identity for `ZMod.periodicDFT`:
`∑ ℓ ∈ Finset.range c, ‖periodicDFT c K ℓ‖ ^ 2 = c * ∑ a ∈ Finset.range c, ‖K a‖ ^ 2`. -/
theorem sum_norm_periodicDFT_sq {c : ℕ} [NeZero c] (K : ℤ → ℂ) :
    ∑ ℓ ∈ Finset.range c, ‖periodicDFT c K ℓ‖ ^ 2 =
      (c : ℝ) * ∑ a ∈ Finset.range c, ‖K a‖ ^ 2 := by
  rw [← ZMod.sum_val_eq_sum_range (n := c) (fun ℓ : ℕ ↦ ‖periodicDFT c K ℓ‖ ^ 2),
    ← ZMod.sum_val_eq_sum_range (n := c) (fun a : ℕ ↦ ‖K a‖ ^ 2)]
  set Φ : ZMod c → ℂ := fun x ↦ K x.val
  have hval (k : ZMod c) : periodicDFT c K k.val = 𝓕 Φ k := by
    have hk : ((k.val : ℤ) : ZMod c) = k := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [periodicDFT_eq_dft, hk]
  simp_rw [hval]
  apply Complex.ofReal_injective
  push_cast
  have hsq (w : ℂ) : ((‖w‖ : ℂ) ^ 2) = w * starRingEnd ℂ w := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  simp_rw [hsq, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, stdAddChar_conj, neg_neg,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a; rw [Finset.sum_comm]
  have horth (a b : ZMod c) :
      ∑ k : ZMod c, (ZMod.stdAddChar (-(a * k)) * Φ a) *
        (ZMod.stdAddChar (b * k) * starRingEnd ℂ (Φ b)) =
      if b = a then (c : ℂ) * (Φ a * starRingEnd ℂ (Φ a)) else 0 := by
    have hterm (k : ZMod c) :
        (ZMod.stdAddChar (-(a * k)) * Φ a) *
          (ZMod.stdAddChar (b * k) * starRingEnd ℂ (Φ b)) =
        ZMod.stdAddChar ((b - a) * k) * (Φ a * starRingEnd ℂ (Φ b)) := by
      have hch : ZMod.stdAddChar (-(a * k)) * ZMod.stdAddChar (b * k) =
          ZMod.stdAddChar ((b - a) * k) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc (ZMod.stdAddChar (-(a * k)) * Φ a) *
            (ZMod.stdAddChar (b * k) * starRingEnd ℂ (Φ b))
          = (ZMod.stdAddChar (-(a * k)) * ZMod.stdAddChar (b * k)) *
              (Φ a * starRingEnd ℂ (Φ b)) := by ring
        _ = ZMod.stdAddChar ((b - a) * k) * (Φ a * starRingEnd ℂ (Φ b)) := by rw [hch]
    simp_rw [hterm, ← Finset.sum_mul]
    split_ifs with hba
    · subst hba; simp [ZMod.card]
    · have hsum0 : ∑ k : ZMod c, ZMod.stdAddChar ((b - a) * k) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar c (sub_ne_zero.mpr hba))
      rw [hsum0, zero_mul]
  simp only [horth, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum]

/-! ### 2. Fouvry–Kowalski–Michel Periodic Poisson Summation over `ℤ` -/

private lemma norm_periodic_le_sum_range {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) (n : ℤ) :
    ‖K n‖ ≤ ∑ a ∈ Finset.range c, ‖K a‖ := by
  have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hnn : 0 ≤ n % (c : ℤ) := Int.emod_nonneg n hc.ne'
  have hlt : n % (c : ℤ) < c := Int.emod_lt_of_pos n hc
  let r : ℕ := (n % (c : ℤ)).toNat
  have hr_eq : (r : ℤ) = n % (c : ℤ) := Int.toNat_of_nonneg hnn
  have hr_mem : r ∈ Finset.range c := by rw [Finset.mem_range]; omega
  have hn_eq : n = (r : ℤ) + (n / (c : ℤ)) * (c : ℤ) := by
    rw [hr_eq, mul_comm]
    exact (Int.emod_add_mul_ediv n (c : ℤ)).symm
  have hKn : K n = K r := by
    conv_lhs => rw [hn_eq]
    exact hK.int_mul (n / (c : ℤ)) r
  rw [hKn]
  exact Finset.single_le_sum (f := fun a : ℕ ↦ ‖K a‖) (fun a _ ↦ norm_nonneg (K a)) hr_mem

/-- Summability over `ℤ` of `K n * V n` for a `c`-periodic sequence `K` and `V : 𝓢(ℝ, ℂ)`. -/
theorem summable_periodic_mul_schwartz {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) (V : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℤ ↦ K n * V (n : ℝ)) := by
  refine Summable.of_norm_bounded ((summable_norm_int_schwartz V).mul_left
    (∑ a ∈ Finset.range c, ‖K a‖)) fun n ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_periodic_le_sum_range hK n) (norm_nonneg _)

/-- Summability over `ℤ` of `K n * V (n / N)` for `c`-periodic `K`, `V : 𝓢(ℝ, ℂ)`, and `0 < N`. -/
theorem summable_periodic_mul_schwartz_div {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) (V : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℤ ↦ K n * V ((n : ℝ) / N)) := by
  let VN : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realScaleCLE N⁻¹ (inv_ne_zero hN.ne')) V
  exact (summable_periodic_mul_schwartz hK VN).congr fun n ↦ by
    simp [VN, realScaleCLE_apply, div_eq_inv_mul]

/-- Summability of the dual periodic Poisson series
`ℓ ↦ periodicDFT c K ℓ * 𝓕 V (-ℓ / c)` for `c ≠ 0` and `V : 𝓢(ℝ, ℂ)`. -/
theorem summable_periodicDFT_mul_fourier_neg {c : ℕ} [NeZero c] (K : ℤ → ℂ) (V : 𝓢(ℝ, ℂ)) :
    Summable (fun ℓ : ℤ ↦ periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) (-(ℓ : ℝ) / (c : ℝ))) := by
  have hc : -(c : ℝ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne c)))
  let W : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realScaleCLE (-(c : ℝ)⁻¹) hc) (𝓕 V)
  refine Summable.of_norm_bounded ((summable_norm_int_schwartz W).mul_left
    (∑ a ∈ Finset.range c, ‖K a‖)) fun ℓ ↦ ?_
  have harg : -(c : ℝ)⁻¹ * (ℓ : ℝ) = -(ℓ : ℝ) / (c : ℝ) := by ring
  have hW : W (ℓ : ℝ) = 𝓕 (V : ℝ → ℂ) (-(ℓ : ℝ) / (c : ℝ)) := by
    simp only [W, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      realScaleCLE_apply, harg, SchwartzMap.fourier_coe]
  rw [norm_mul, ← hW]
  exact mul_le_mul_of_nonneg_right (norm_periodicDFT_le_sum_range c K ℓ) (norm_nonneg _)

/-- Summability of the unreflected dual series
`ℓ ↦ periodicDFT c K ℓ * 𝓕 V (ℓ / c)` for `c ≠ 0` and `V : 𝓢(ℝ, ℂ)`. -/
theorem summable_periodicDFT_mul_fourier {c : ℕ} [NeZero c] (K : ℤ → ℂ) (V : 𝓢(ℝ, ℂ)) :
    Summable (fun ℓ : ℤ ↦ periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) ((ℓ : ℝ) / (c : ℝ))) := by
  have hc : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne c))
  let W : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realScaleCLE (c : ℝ)⁻¹ hc) (𝓕 V)
  refine Summable.of_norm_bounded ((summable_norm_int_schwartz W).mul_left
    (∑ a ∈ Finset.range c, ‖K a‖)) fun ℓ ↦ ?_
  have harg : (c : ℝ)⁻¹ * (ℓ : ℝ) = (ℓ : ℝ) / (c : ℝ) := by ring
  have hW : W (ℓ : ℝ) = 𝓕 (V : ℝ → ℂ) ((ℓ : ℝ) / (c : ℝ)) := by
    simp only [W, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      realScaleCLE_apply, harg, SchwartzMap.fourier_coe]
  rw [norm_mul, ← hW]
  exact mul_le_mul_of_nonneg_right (norm_periodicDFT_le_sum_range c K ℓ) (norm_nonneg _)

private def finModEquiv (c : ℕ) [NeZero c] : Fin c × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + (c : ℤ) * p.2
  invFun n :=
    (⟨(n % (c : ℤ)).toNat, by
        have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (NeZero.pos c)
        have hnn : 0 ≤ n % (c : ℤ) := Int.emod_nonneg n hc.ne'
        have hlt : n % (c : ℤ) < c := Int.emod_lt_of_pos n hc
        omega⟩,
      n / (c : ℤ))
  left_inv := by
    rintro ⟨⟨a, ha⟩, q⟩
    have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (NeZero.pos c)
    have hmod : ((a : ℤ) + (c : ℤ) * q) % (c : ℤ) = (a : ℤ) := by
      rw [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg a) (by exact_mod_cast ha)]
    have hdiv : ((a : ℤ) + (c : ℤ) * q) / (c : ℤ) = q := by
      rw [Int.add_mul_ediv_left _ _ hc.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg a) (by exact_mod_cast ha), zero_add]
    ext <;> simp [hmod, hdiv]
  right_inv n := by
    have hc : (0 : ℤ) < c := Nat.cast_pos.mpr (NeZero.pos c)
    have hnn : 0 ≤ n % (c : ℤ) := Int.emod_nonneg n hc.ne'
    dsimp only
    rw [Int.toNat_of_nonneg hnn]
    exact Int.emod_add_mul_ediv n (c : ℤ)

/-- **Fouvry–Kowalski–Michel periodic Poisson summation** over `ℤ`: for `c ≠ 0`, a `c`-periodic
sequence `K : ℤ → ℂ`, and a Schwartz function `V : 𝓢(ℝ, ℂ)`,
`∑' n : ℤ, K n * V n = c⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 V (-ℓ / c)`. -/
theorem tsum_periodic_mul_schwartz {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) (V : 𝓢(ℝ, ℂ)) :
    (∑' n : ℤ, K n * V (n : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) (-(ℓ : ℝ) / (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'
  let f : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realScaleCLE (c : ℝ) hc_ne) V
  have hf_apply (t : ℝ) : f t = V ((c : ℝ) * t) := rfl
  have hf_fourier (m : ℤ) :
      𝓕 (f : ℝ → ℂ) (m : ℝ) = (c : ℂ)⁻¹ * 𝓕 (V : ℝ → ℂ) ((m : ℝ) / (c : ℝ)) := by
    have hcov := TauCeti.fourier_comp_smul (V : ℝ → ℂ) (c : ℝ) (m : ℝ)
    have hf_eq : (f : ℝ → ℂ) = fun t : ℝ ↦ V ((c : ℝ) • t) := by ext t; simp [hf_apply]
    rw [hf_eq, hcov, Module.finrank_self, pow_one, abs_of_pos hc_pos, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]
  have hsplit : (∑' n : ℤ, K n * V (n : ℝ)) =
      ∑ a ∈ Finset.range c, K a * ∑' q : ℤ, f ((a : ℝ) / (c : ℝ) + (q : ℝ)) := by
    have hsum : Summable (fun p : Fin c × ℤ ↦ K (finModEquiv c p) * V (finModEquiv c p)) :=
      (finModEquiv c).summable_iff.mpr (summable_periodic_mul_schwartz hK V)
    rw [← (finModEquiv c).tsum_eq, hsum.tsum_prod, tsum_fintype]
    simp only [finModEquiv, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range
      (fun a : ℕ ↦ ∑' q : ℤ, K ((a : ℤ) + (c : ℤ) * q) * V (((a : ℤ) + (c : ℤ) * q : ℤ) : ℝ)) c]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hterm (q : ℤ) :
        K ((a : ℤ) + (c : ℤ) * q) * V (((a : ℤ) + (c : ℤ) * q : ℤ) : ℝ) =
          K a * f ((a : ℝ) / (c : ℝ) + (q : ℝ)) := by
      have hKq : K ((a : ℤ) + (c : ℤ) * q) = K a := by rw [mul_comm]; exact hK.int_mul q a
      have hVq : V (((a : ℤ) + (c : ℤ) * q : ℤ) : ℝ) = f ((a : ℝ) / (c : ℝ) + (q : ℝ)) := by
        rw [hf_apply]; congr 1; push_cast; field_simp [hc_ne]
      rw [hKq, hVq]
    simp_rw [hterm, tsum_mul_left]
  rw [hsplit]
  have hpoisson (a : ℕ) :
      K a * ∑' q : ℤ, f ((a : ℝ) / (c : ℝ) + (q : ℝ)) =
        ∑' m : ℤ, (c : ℂ)⁻¹ * (K a * AddCircle.fourier m (((a : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle) *
          𝓕 (V : ℝ → ℂ) ((m : ℝ) / (c : ℝ))) := by
    rw [SchwartzMap.tsum_eq_tsum_fourier f ((a : ℝ) / (c : ℝ)), ← tsum_mul_left]
    congr 1 with m
    rw [SchwartzMap.fourier_coe, hf_fourier m]; ring
  simp_rw [hpoisson]
  have hsummable_term (a : ℕ) (_ha : a ∈ Finset.range c) :
      Summable (fun m : ℤ ↦ (c : ℂ)⁻¹ *
        (K a * AddCircle.fourier m (((a : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle) *
          𝓕 (V : ℝ → ℂ) ((m : ℝ) / (c : ℝ)))) := by
    refine Summable.of_norm_bounded ((summable_norm_int_schwartz (𝓕 f)).mul_left ‖K a‖) fun m ↦ ?_
    have hnorm_char : ‖AddCircle.fourier m (((a : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle)‖ = 1 :=
      (AddCircle.toCircle (m • (((a : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle))).norm_coe
    have hnorm_f : ‖(𝓕 f : 𝓢(ℝ, ℂ)) (m : ℝ)‖ =
        ‖(c : ℂ)⁻¹‖ * ‖𝓕 (V : ℝ → ℂ) ((m : ℝ) / (c : ℝ))‖ := by
      rw [SchwartzMap.fourier_coe, hf_fourier m, norm_mul]
    calc ‖(c : ℂ)⁻¹ * (K a * AddCircle.fourier m (((a : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle) *
            𝓕 (V : ℝ → ℂ) ((m : ℝ) / (c : ℝ)))‖
        = ‖K a‖ * ‖AddCircle.fourier m (((a : ℝ) / (c : ℝ) : ℝ) : UnitAddCircle)‖ *
            (‖(c : ℂ)⁻¹‖ * ‖𝓕 (V : ℝ → ℂ) ((m : ℝ) / (c : ℝ))‖) := by
          simp only [norm_mul]; ring
      _ = ‖K a‖ * ‖(𝓕 f : 𝓢(ℝ, ℂ)) (m : ℝ)‖ := by rw [hnorm_char, mul_one, ← hnorm_f]
      _ ≤ ‖K a‖ * ‖(𝓕 f : 𝓢(ℝ, ℂ)) (m : ℝ)‖ := le_rfl
  rw [← Summable.tsum_finsetSum hsummable_term, ← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  congr 1 with ℓ
  simp only [Equiv.neg_apply, Int.cast_neg, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  rw [periodicDFT_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [AddCircle.fourier_coe_apply]
  congr 2
  push_cast; ring

/-- **Periodic Poisson summation for even Schwartz functions**: when `V : 𝓢(ℝ, ℂ)` is even,
`𝓕 V (-ℓ / c) = 𝓕 V (ℓ / c)`, eliminating the minus sign in the dual argument. -/
theorem tsum_periodic_mul_schwartz_of_even {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) {V : 𝓢(ℝ, ℂ)} (hV : Function.Even (V : ℝ → ℂ)) :
    (∑' n : ℤ, K n * V (n : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) ((ℓ : ℝ) / (c : ℝ)) := by
  have heven_fourier (ξ : ℝ) : 𝓕 (V : ℝ → ℂ) (-ξ) = 𝓕 (V : ℝ → ℂ) ξ := by
    rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
    have hcomp : (fun x : ℝ ↦ V (-x)) = (V : ℝ → ℂ) := funext fun x ↦ hV x
    rw [hcomp]
  rw [tsum_periodic_mul_schwartz hK V]
  congr 2 with ℓ
  rw [neg_div, heven_fourier]

/-- **One-sided periodic Poisson summation** over `ℕ`: when `V : 𝓢(ℝ, ℂ)` vanishes on `(-∞, 0]`,
the bilateral sum collapses to `∑' n : ℕ, K (n + 1) * V (n + 1)`. -/
theorem tsum_nat_succ_periodic_mul_schwartz {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) {V : 𝓢(ℝ, ℂ)} (hsupp : ∀ x : ℝ, x ≤ 0 → V x = 0) :
    (∑' n : ℕ, K (n + 1 : ℤ) * V (n + 1 : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) (-(ℓ : ℝ) / (c : ℝ)) := by
  rw [← tsum_periodic_mul_schwartz hK V]
  let g : ℤ → ℂ := fun m ↦ K m * V (m : ℝ)
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) + 1) := fun a b hab ↦ by
    dsimp only at hab; omega
  have hrange : Function.support g ⊆ Set.range (fun n : ℕ ↦ (n : ℤ) + 1) := by
    intro m hm
    rw [Function.mem_support] at hm
    have hm_pos : 0 < m := by
      by_contra hle
      push Not at hle
      have hV0 : V (m : ℝ) = 0 := hsupp (m : ℝ) (by exact_mod_cast hle)
      exact hm (by dsimp [g]; rw [hV0, mul_zero])
    exact ⟨(m - 1).toNat, by dsimp only; omega⟩
  have htsum := hinj.tsum_eq hrange
  refine Eq.trans ?_ htsum
  congr 1 with n
  dsimp [g]
  congr 2
  push_cast
  rfl

/-- Periodic Poisson summation over `ℤ` for smooth compactly supported functions
`V : ℝ → ℂ`. -/
theorem tsum_periodic_mul_of_hasCompactSupport {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) {V : ℝ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hcpt : HasCompactSupport V) :
    (∑' n : ℤ, K n * V (n : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 V (-(ℓ : ℝ) / (c : ℝ)) :=
  tsum_periodic_mul_schwartz hK (hcpt.toSchwartzMap hV)

/-- Periodic Poisson summation over `ℤ` for even smooth compactly supported functions
`V : ℝ → ℂ`. -/
theorem tsum_periodic_mul_of_hasCompactSupport_of_even {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) {V : ℝ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hcpt : HasCompactSupport V) (heven : Function.Even V) :
    (∑' n : ℤ, K n * V (n : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 V ((ℓ : ℝ) / (c : ℝ)) :=
  tsum_periodic_mul_schwartz_of_even hK (V := hcpt.toSchwartzMap hV) heven

/-- One-sided periodic Poisson summation over `ℕ` for smooth compactly supported functions
`V : ℝ → ℂ` vanishing on `(-∞, 0]`. -/
theorem tsum_nat_succ_periodic_mul_of_hasCompactSupport {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) {V : ℝ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hcpt : HasCompactSupport V)
    (hsupp : ∀ x : ℝ, x ≤ 0 → V x = 0) :
    (∑' n : ℕ, K (n + 1 : ℤ) * V (n + 1 : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 V (-(ℓ : ℝ) / (c : ℝ)) :=
  tsum_nat_succ_periodic_mul_schwartz hK (V := hcpt.toSchwartzMap hV) hsupp

/-- Sharpness of bilateral summation for even test functions: there exist `c ≥ 1`, a `c`-periodic
`K : ℤ → ℂ`, and an even `V ∈ C_c^∞(ℝ, ℂ)` for which the unilateral sum
`∑' n : ℕ, K (n + 1) * V (n + 1)` differs from `c⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 V (ℓ / c)`. -/
theorem exists_even_hasCompactSupport_tsum_nat_succ_ne :
    ∃ (c : ℕ) (_ : NeZero c) (K : ℤ → ℂ) (V : ℝ → ℂ),
      Function.Periodic K (c : ℤ) ∧ ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ Function.Even V ∧
      (∑' n : ℕ, K (n + 1 : ℤ) * V (n + 1 : ℝ)) ≠
        (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 V ((ℓ : ℝ) / (c : ℝ)) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let V : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hK : Function.Periodic (fun _ : ℤ ↦ (1 : ℂ)) (1 : ℤ) := fun _ ↦ rfl
  have hV : ContDiff ℝ ∞ V := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hcpt : HasCompactSupport V := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have heven : Function.Even V := fun x ↦ congrArg Complex.ofReal (φ.neg x)
  refine ⟨1, inferInstance, fun _ ↦ 1, V, hK, hV, hcpt, heven, ?_⟩
  rw [← tsum_periodic_mul_of_hasCompactSupport_of_even hK hV hcpt heven]
  have hφ_one (x : ℝ) (hx : |x| ≤ 1) : V x = 1 := by
    have hmem : x ∈ Metric.closedBall (0 : ℝ) φ.rIn := by
      simpa [φ, Metric.mem_closedBall, Real.dist_eq] using hx
    simp [V, φ.one_of_mem_closedBall hmem]
  have hφ_zero (x : ℝ) (hx : 3 / 2 ≤ |x|) : V x = 0 := by
    have hdist : φ.rOut ≤ dist x 0 := by simpa [φ, Real.dist_eq] using hx
    simp [V, φ.zero_of_le_dist hdist]
  have hlhs : (∑' n : ℕ, (1 : ℂ) * V (n + 1 : ℝ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp only [CharP.cast_eq_zero, zero_add, one_mul]
      exact hφ_one 1 (by norm_num)
    · intro n hn
      have hge : (3 / 2 : ℝ) ≤ |(n + 1 : ℝ)| := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        rw [abs_of_nonneg (by positivity)]; linarith
      rw [hφ_zero (n + 1 : ℝ) hge, mul_zero]
  have hrhs : (∑' m : ℤ, (1 : ℂ) * V (m : ℝ)) = 3 := by
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))]
    · have h_1 : V (-1 : ℝ) = 1 := hφ_one (-1) (by norm_num)
      have h0 : V (0 : ℝ) = 1 := hφ_one 0 (by norm_num)
      have h1 : V (1 : ℝ) = 1 := hφ_one 1 (by norm_num)
      have hfin : ∑ m ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℂ) * V (m : ℝ) =
          V (-1 : ℝ) + (V (0 : ℝ) + V (1 : ℝ)) := by
        simp [Finset.sum_insert]
      rw [hfin, h_1, h0, h1]
      norm_num
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hge2 : (2 : ℝ) ≤ |(m : ℝ)| := by
        rcases le_or_gt 0 m with hm0 | hm0
        · have hm2 : 2 ≤ m := by omega
          rw [abs_of_nonneg (by exact_mod_cast hm0)]
          exact_mod_cast hm2
        · have hm2 : 2 ≤ -m := by omega
          rw [abs_of_neg (by exact_mod_cast hm0)]
          exact_mod_cast hm2
      rw [hφ_zero (m : ℝ) (by linarith), mul_zero]
  rw [hlhs, hrhs]
  norm_num

/-- **Dilated band-limited periodic Poisson summation**: when `0 < N`, `0 ≤ B`, and `𝓕 V ξ = 0`
for all `|ξ| ≥ B`, the dual Poisson series truncates identically to the finite interval
`Finset.Icc (-⌊B * c / N⌋) ⌊B * c / N⌋`. -/
theorem tsum_periodic_mul_schwartz_div_eq_finset_sum {c : ℕ} [NeZero c] {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) (V : 𝓢(ℝ, ℂ)) {N B : ℝ} (hN : 0 < N) (hB : 0 ≤ B)
    (hband : ∀ ξ : ℝ, B ≤ |ξ| → 𝓕 (V : ℝ → ℂ) ξ = 0) :
    (∑' n : ℤ, K n * V ((n : ℝ) / N)) =
      ((N / (c : ℝ) : ℝ) : ℂ) *
        ∑ ℓ ∈ Finset.Icc (-⌊B * (c : ℝ) / N⌋) ⌊B * (c : ℝ) / N⌋,
          periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) (-(N * (ℓ : ℝ) / (c : ℝ))) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  let VN : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realScaleCLE N⁻¹ (inv_ne_zero hN.ne')) V
  have hVN_apply (n : ℤ) : V ((n : ℝ) / N) = VN (n : ℝ) := by
    simp [VN, realScaleCLE_apply, div_eq_inv_mul]
  have hVN_fourier (ℓ : ℤ) :
      𝓕 (VN : ℝ → ℂ) (-(ℓ : ℝ) / (c : ℝ)) =
        (N : ℂ) * 𝓕 (V : ℝ → ℂ) (-(N * (ℓ : ℝ) / (c : ℝ))) := by
    have hcov := TauCeti.fourier_comp_smul (V : ℝ → ℂ) N⁻¹ (-(ℓ : ℝ) / (c : ℝ))
    have hfun : (VN : ℝ → ℂ) = fun x : ℝ ↦ V (N⁻¹ • x) := by ext x; simp [VN, realScaleCLE_apply]
    rw [hfun, hcov, Module.finrank_self, pow_one, inv_inv, abs_inv, inv_inv, abs_of_pos hN,
      Complex.real_smul, smul_eq_mul]
    congr 3; ring_nf
  simp_rw [hVN_apply]; rw [tsum_periodic_mul_schwartz hK VN]; simp_rw [hVN_fourier]
  have hpull :
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ *
          ((N : ℂ) * 𝓕 (V : ℝ → ℂ) (-(N * (ℓ : ℝ) / (c : ℝ)))) =
        ((N / (c : ℝ) : ℝ) : ℂ) *
          ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) (-(N * (ℓ : ℝ) / (c : ℝ))) := by
    have hmul :
        (fun ℓ : ℤ ↦ periodicDFT c K ℓ *
          ((N : ℂ) * 𝓕 (V : ℝ → ℂ) (-(N * (ℓ : ℝ) / (c : ℝ))))) =
        fun ℓ : ℤ ↦ (N : ℂ) *
          (periodicDFT c K ℓ * 𝓕 (V : ℝ → ℂ) (-(N * (ℓ : ℝ) / (c : ℝ)))) := by
      ext ℓ; ring
    rw [hmul, tsum_mul_left, ← mul_assoc]
    congr 1; push_cast; ring
  rw [hpull]
  congr 1
  set M : ℤ := ⌊B * (c : ℝ) / N⌋
  refine tsum_eq_sum (s := Finset.Icc (-M) M) fun ℓ hℓ ↦ ?_
  have hR_nonneg : 0 ≤ B * (c : ℝ) / N := div_nonneg (mul_nonneg hB hc_pos.le) hN.le
  have hR_lt : B * (c : ℝ) / N < (M : ℝ) + 1 := Int.lt_floor_add_one _
  have habs_gt : B * (c : ℝ) / N < |(ℓ : ℝ)| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hℓ
    rcases hℓ with hlt | hgt
    · have hle : (M : ℝ) + 1 ≤ -(ℓ : ℝ) := by exact_mod_cast (show M + 1 ≤ -ℓ by omega)
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (M : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (show M + 1 ≤ ℓ by omega)
      rw [abs_of_pos (by linarith)]; linarith
  have hξ_ge : B ≤ |-(N * (ℓ : ℝ) / (c : ℝ))| := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hN, abs_of_pos hc_pos, le_div_iff₀ hc_pos]
    have hlt' : B * (c : ℝ) < N * |(ℓ : ℝ)| := by
      rwa [div_lt_iff₀ hN, mul_comm _ N] at habs_gt
    exact hlt'.le
  rw [hband _ hξ_ge, mul_zero]

end ZMod

namespace SchwartzMap

/-! ### 3. Nonnegative Band-Limited Fejér–Schwartz Majorants -/

private def fejerBumpRaw : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def fejerBump : 𝓢(ℝ, ℂ) :=
  (fejerBumpRaw.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp fejerBumpRaw.contDiff)

private lemma fejerBump_apply (ξ : ℝ) : fejerBump ξ = (fejerBumpRaw ξ : ℂ) := rfl

private lemma fejerBump_eq_zero_of_half_le {ξ : ℝ} (hξ : 1 / 2 ≤ |ξ|) :
    fejerBump ξ = 0 := by
  have hdist : fejerBumpRaw.rOut ≤ dist ξ 0 := by simpa [fejerBumpRaw, Real.dist_eq] using hξ
  simp [fejerBump_apply, fejerBumpRaw.zero_of_le_dist hdist]

private def fejerPreKernel : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) fejerBump fejerBump)

private lemma fourierInv_fejerBump_eq_integral_cos (x : ℝ) :
    𝓕⁻ fejerBump x = ((∫ ξ : ℝ, Real.cos (2 * π * ξ * x) * fejerBumpRaw ξ : ℝ) : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hint0 : Integrable fejerBumpRaw volume :=
    fejerBumpRaw.continuous.integrable_of_hasCompactSupport fejerBumpRaw.hasCompactSupport
  have hint_cos : Integrable (fun ξ : ℝ ↦ Real.cos (2 * π * ξ * x) * fejerBumpRaw ξ) volume :=
    hint0.bdd_mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hint_sin : Integrable (fun ξ : ℝ ↦ Real.sin (2 * π * ξ * x) * fejerBumpRaw ξ) volume :=
    hint0.bdd_mul (Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
  have hsin_odd : ∫ ξ : ℝ, Real.sin (2 * π * ξ * x) * fejerBumpRaw ξ = 0 := by
    have hneg := integral_neg_eq_self
      (fun ξ : ℝ ↦ Real.sin (2 * π * ξ * x) * fejerBumpRaw ξ) volume
    have hpt (ξ : ℝ) :
        Real.sin (2 * π * (-ξ) * x) * fejerBumpRaw (-ξ) =
          -(Real.sin (2 * π * ξ * x) * fejerBumpRaw ξ) := by
      have harg : 2 * π * (-ξ) * x = -(2 * π * ξ * x) := by ring
      rw [harg, Real.sin_neg, fejerBumpRaw.neg, neg_mul]
    simp_rw [hpt, integral_neg] at hneg
    linarith
  have hpt_euler (ξ : ℝ) :
      cexp (↑(2 * π * inner ℝ ξ x) * I) • fejerBump ξ =
        Complex.ofRealCLM (Real.cos (2 * π * ξ * x) * fejerBumpRaw ξ) +
          I * Complex.ofRealCLM (Real.sin (2 * π * ξ * x) * fejerBumpRaw ξ) := by
    rw [smul_eq_mul, fejerBump_apply, Real.inner_apply]
    have harg2 : 2 * π * (ξ * x) = 2 * π * ξ * x := by ring
    simp only [harg2, Complex.exp_mul_I, Complex.ofRealCLM_apply]
    push_cast; ring
  simp_rw [hpt_euler]
  rw [integral_add (Complex.ofRealCLM.integrable_comp hint_cos)
      ((Complex.ofRealCLM.integrable_comp hint_sin).const_mul I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_cos,
    Complex.ofRealCLM.integral_comp_comm hint_sin, hsin_odd]
  simp

private lemma fejerPreKernel_eq_sq (x : ℝ) :
    fejerPreKernel x = (𝓕⁻ fejerBump x) ^ 2 := by
  rw [fejerPreKernel, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution]
  simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', sq]
  rw [SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourierInv_coe]

private lemma fejerPreKernel_im (x : ℝ) : (fejerPreKernel x).im = 0 := by
  rw [fejerPreKernel_eq_sq, fourierInv_fejerBump_eq_integral_cos, ← Complex.ofReal_pow,
    Complex.ofReal_im]

private lemma fejerPreKernel_re_eq_sq (x : ℝ) :
    (fejerPreKernel x).re = (∫ ξ : ℝ, Real.cos (2 * π * ξ * x) * fejerBumpRaw ξ) ^ 2 := by
  rw [fejerPreKernel_eq_sq, fourierInv_fejerBump_eq_integral_cos, ← Complex.ofReal_pow,
    Complex.ofReal_re]

private lemma fejerPreKernel_re_nonneg (x : ℝ) : 0 ≤ (fejerPreKernel x).re := by
  rw [fejerPreKernel_re_eq_sq]; exact sq_nonneg _

private lemma integral_fejerBumpRaw_pos : 0 < ∫ ξ : ℝ, fejerBumpRaw ξ := by
  have hint : Integrable fejerBumpRaw volume :=
    fejerBumpRaw.continuous.integrable_of_hasCompactSupport fejerBumpRaw.hasCompactSupport
  have h0_pos : 0 < fejerBumpRaw 0 := by
    have h1 : fejerBumpRaw 0 = 1 :=
      fejerBumpRaw.one_of_mem_closedBall (by simp [fejerBumpRaw])
    linarith
  exact (integral_pos_iff_support_of_nonneg (fun _ ↦ fejerBumpRaw.nonneg) hint).mpr
    (IsOpen.measure_pos volume fejerBumpRaw.continuous.isOpen_support ⟨0, h0_pos.ne'⟩)

private lemma fejerPreKernel_zero_re_pos : 0 < (fejerPreKernel 0).re := by
  rw [fejerPreKernel_re_eq_sq]
  simp only [mul_zero, Real.cos_zero, one_mul]
  exact pow_pos integral_fejerBumpRaw_pos 2

/-- Even, real-valued, nonnegative Fejér–Schwartz kernel normalized by `fejerBandKernel 0 = 1`
whose Fourier transform vanishes identically outside `(-1, 1)`. -/
def fejerBandKernel : 𝓢(ℝ, ℂ) :=
  ((((fejerPreKernel 0).re)⁻¹ : ℝ) : ℂ) • fejerPreKernel

@[simp]
theorem fejerBandKernel_zero : fejerBandKernel 0 = 1 := by
  rw [fejerBandKernel, smul_apply, smul_eq_mul]
  have h0 : fejerPreKernel 0 = ((fejerPreKernel 0).re : ℂ) :=
    Complex.ext rfl (fejerPreKernel_im 0)
  conv_lhs => rhs; rw [h0]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ fejerPreKernel_zero_re_pos.ne', Complex.ofReal_one]

/-- `SchwartzMap.fejerBandKernel` is real-valued everywhere on `ℝ`. -/
theorem fejerBandKernel_im (x : ℝ) : (fejerBandKernel x).im = 0 := by
  rw [fejerBandKernel, smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, fejerPreKernel_im x, mul_zero]

/-- `SchwartzMap.fejerBandKernel` has nonnegative real part everywhere on `ℝ`. -/
theorem fejerBandKernel_re_nonneg (x : ℝ) : 0 ≤ (fejerBandKernel x).re := by
  rw [fejerBandKernel, smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr fejerPreKernel_zero_re_pos.le) (fejerPreKernel_re_nonneg x)

@[simp]
theorem fejerBandKernel_neg (x : ℝ) : fejerBandKernel (-x) = fejerBandKernel x := by
  have hint_eq :
      (∫ ξ : ℝ, Real.cos (2 * π * ξ * (-x)) * fejerBumpRaw ξ) =
        ∫ ξ : ℝ, Real.cos (2 * π * ξ * x) * fejerBumpRaw ξ := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    have harg : 2 * π * ξ * (-x) = -(2 * π * ξ * x) := by ring
    rw [harg, Real.cos_neg]
  rw [fejerBandKernel, smul_apply, smul_apply, fejerPreKernel_eq_sq (-x), fejerPreKernel_eq_sq x,
    fourierInv_fejerBump_eq_integral_cos (-x), fourierInv_fejerBump_eq_integral_cos x, hint_eq]

/-- On `[-1 / 4, 1 / 4]`, the real part of `SchwartzMap.fejerBandKernel` is at least `1 / 2`. -/
theorem half_le_fejerBandKernel_re {x : ℝ} (hx : |x| ≤ 1 / 4) :
    1 / 2 ≤ (fejerBandKernel x).re := by
  have hint0 : Integrable fejerBumpRaw volume :=
    fejerBumpRaw.continuous.integrable_of_hasCompactSupport fejerBumpRaw.hasCompactSupport
  have hint_cos : Integrable (fun ξ : ℝ ↦ Real.cos (2 * π * ξ * x) * fejerBumpRaw ξ) volume :=
    hint0.bdd_mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hcos_lower :
      (√2 / 2) * ∫ ξ : ℝ, fejerBumpRaw ξ ≤
        ∫ ξ : ℝ, Real.cos (2 * π * ξ * x) * fejerBumpRaw ξ := by
    rw [← integral_const_mul]
    refine integral_mono (hint0.const_mul _) hint_cos fun ξ ↦ ?_
    by_cases hξ : 1 / 2 ≤ |ξ|
    · have hz : fejerBumpRaw ξ = 0 :=
        fejerBumpRaw.zero_of_le_dist (by simpa [fejerBumpRaw, Real.dist_eq] using hξ)
      simp [hz]
    · push Not at hξ
      have habs : |2 * π * ξ * x| ≤ π / 4 := by
        calc |2 * π * ξ * x|
            = 2 * π * |ξ| * |x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos]
          _ ≤ 2 * π * (1 / 2) * (1 / 4) := by gcongr
          _ = π / 4 := by ring
      have hcos_ge : √2 / 2 ≤ Real.cos (2 * π * ξ * x) := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_four]
        exact Real.antitoneOn_cos
          (Set.mem_Icc.mpr ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩)
          (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩) habs
      exact mul_le_mul_of_nonneg_right hcos_ge fejerBumpRaw.nonneg
  have hsq_lower : (1 / 2) * (fejerPreKernel 0).re ≤ (fejerPreKernel x).re := by
    rw [fejerPreKernel_re_eq_sq, fejerPreKernel_re_eq_sq]
    simp only [mul_zero, Real.cos_zero, one_mul]
    have h0_nonneg : 0 ≤ (√2 / 2) * ∫ ξ : ℝ, fejerBumpRaw ξ :=
      mul_nonneg (by positivity) integral_fejerBumpRaw_pos.le
    have hsq := mul_self_le_mul_self h0_nonneg hcos_lower
    have hlhs : ((√2 / 2) * ∫ ξ : ℝ, fejerBumpRaw ξ) *
        ((√2 / 2) * ∫ ξ : ℝ, fejerBumpRaw ξ) =
        (1 / 2) * (∫ ξ : ℝ, fejerBumpRaw ξ) ^ 2 := by
      have hs2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc ((√2 / 2) * ∫ ξ : ℝ, fejerBumpRaw ξ) * ((√2 / 2) * ∫ ξ : ℝ, fejerBumpRaw ξ)
          = ((√2 * √2) / 4) * (∫ ξ : ℝ, fejerBumpRaw ξ) ^ 2 := by ring
        _ = (1 / 2) * (∫ ξ : ℝ, fejerBumpRaw ξ) ^ 2 := by rw [hs2]; ring
    rwa [hlhs, ← sq] at hsq
  rw [fejerBandKernel, smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc0 : 0 < (fejerPreKernel 0).re := fejerPreKernel_zero_re_pos
  calc (1 / 2 : ℝ)
      = ((fejerPreKernel 0).re)⁻¹ * ((1 / 2) * (fejerPreKernel 0).re) := by field_simp [hc0.ne']
    _ ≤ ((fejerPreKernel 0).re)⁻¹ * (fejerPreKernel x).re :=
        mul_le_mul_of_nonneg_left hsq_lower (inv_nonneg.mpr hc0.le)

/-- The Fourier transform of `SchwartzMap.fejerBandKernel` vanishes identically for `1 ≤ |ξ|`. -/
theorem fourier_fejerBandKernel_eq_zero {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    𝓕 (fejerBandKernel : ℝ → ℂ) ξ = 0 := by
  rw [← SchwartzMap.fourier_coe, fejerBandKernel, FourierTransform.fourier_smul,
    smul_apply, smul_eq_mul, fejerPreKernel, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.convolution_apply]
  suffices hconv : (fejerBump ⋆[ContinuousLinearMap.mul ℂ ℂ] fejerBump) ξ = 0 by
    rw [hconv, mul_zero]
  change (∫ y : ℝ, fejerBump y * fejerBump (ξ - y)) = 0
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Pi.zero_apply]
  by_cases hy : 1 / 2 ≤ |y|
  · rw [fejerBump_eq_zero_of_half_le hy, zero_mul]
  · push Not at hy
    have hxy : 1 / 2 ≤ |ξ - y| := by
      have htri : |ξ| ≤ |y| + |ξ - y| := by simpa [add_sub_cancel] using abs_add_le y (ξ - y)
      linarith
    rw [fejerBump_eq_zero_of_half_le hxy, mul_zero]

private def intervalBandMajorantAux (a b : ℝ) : 𝓢(ℝ, ℂ) :=
  let α : ℝ := (1 / 4) / max |b - a| 1
  have hα : α ≠ 0 := div_ne_zero (by norm_num) (by positivity)
  (2 : ℂ) • ((fejerBandKernel.compCLMOfContinuousLinearEquiv ℂ
    (realScaleCLE α hα)).compSubConstCLM ℂ ((a + b) / 2))

private lemma intervalBandMajorantAux_apply (a b x : ℝ) :
    intervalBandMajorantAux a b x =
      (2 : ℂ) * fejerBandKernel (((1 / 4) / max |b - a| 1) * (x - (a + b) / 2)) := by
  simp [intervalBandMajorantAux, realScaleCLE_apply]

private lemma fourier_intervalBandMajorantAux_eq_zero (a b : ℝ) {ξ : ℝ}
    (hξ : (1 / 4) / max |b - a| 1 ≤ |ξ|) :
    𝓕 (intervalBandMajorantAux a b : ℝ → ℂ) ξ = 0 := by
  set α : ℝ := (1 / 4) / max |b - a| 1
  have hα_pos : 0 < α := div_pos (by norm_num) (by positivity)
  set m : ℝ := (a + b) / 2
  let g : ℝ → ℂ := fun u ↦ fejerBandKernel (α • u)
  have hW_eq : (intervalBandMajorantAux a b : ℝ → ℂ) = fun x : ℝ ↦ (2 : ℂ) * g (x - m) := by
    ext x; simp [intervalBandMajorantAux_apply, g, α, m]
  rw [hW_eq, Real.fourier_eq]
  have hshift :
      (∫ x : ℝ, 𝐞 (-inner ℝ x ξ) • ((2 : ℂ) * g (x - m))) =
        ∫ u : ℝ, 𝐞 (-inner ℝ (u + m) ξ) • ((2 : ℂ) * g u) := by
    have h := (integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • ((2 : ℂ) * g (x - m))) m).symm
    simpa only [add_sub_cancel_right] using h
  rw [hshift]
  have hfactor (u : ℝ) :
      𝐞 (-inner ℝ (u + m) ξ) • ((2 : ℂ) * g u) =
        ((2 : ℂ) * (𝐞 (-inner ℝ m ξ) : ℂ)) * (𝐞 (-inner ℝ u ξ) • g u) := by
    rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def,
      Circle.coe_mul, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hfactor]
  rw [integral_const_mul, ← Real.fourier_eq g ξ]
  have hg_fourier := TauCeti.fourier_comp_smul (fejerBandKernel : ℝ → ℂ) α ξ
  rw [hg_fourier, Module.finrank_self, pow_one, abs_of_pos hα_pos]
  have harg_ge : 1 ≤ |α⁻¹ • ξ| := by
    rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hα_pos, ← div_eq_inv_mul, one_le_div hα_pos]
    exact hξ
  rw [fourier_fejerBandKernel_eq_zero harg_ge, smul_zero, mul_zero]

/-- For every compact interval `[a, b] ⊆ ℝ`, there exists a real-valued, nonnegative, band-limited
Schwartz function `W : 𝓢(ℝ, ℂ)` satisfying `1 ≤ (W x).re` on `[a, b]`, `𝓕 W ξ = 0` for `|ξ| ≥ B`,
and `‖𝓕 W ξ‖ ≤ C` globally on `ℝ`. -/
theorem exists_bandLimited_majorant_Icc (a b : ℝ) :
    ∃ (W : 𝓢(ℝ, ℂ)) (B C : ℝ), 0 < B ∧ 0 < C ∧
      (∀ x : ℝ, (W x).im = 0) ∧ (∀ x : ℝ, 0 ≤ (W x).re) ∧
      (∀ x ∈ Set.Icc a b, 1 ≤ (W x).re) ∧
      (∀ ξ : ℝ, B ≤ |ξ| → 𝓕 (W : ℝ → ℂ) ξ = 0) ∧
      (∀ ξ : ℝ, ‖𝓕 (W : ℝ → ℂ) ξ‖ ≤ C) := by
  let W : 𝓢(ℝ, ℂ) := intervalBandMajorantAux a b
  let B : ℝ := (1 / 4) / max |b - a| 1
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕 W) + 1
  have hB : 0 < B := div_pos (by norm_num) (by positivity)
  have hC : 0 < C := by
    have hsem : 0 ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 W) := apply_nonneg _ _
    linarith
  refine ⟨W, B, C, hB, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [show W x = (2 : ℂ) * fejerBandKernel (B * (x - (a + b) / 2)) from
      intervalBandMajorantAux_apply a b x]
    simp [Complex.mul_im, fejerBandKernel_im]
  · intro x
    rw [show W x = (2 : ℂ) * fejerBandKernel (B * (x - (a + b) / 2)) from
      intervalBandMajorantAux_apply a b x]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (fejerBandKernel_re_nonneg _)
  · rintro x ⟨hax, hxb⟩
    rw [show W x = (2 : ℂ) * fejerBandKernel (B * (x - (a + b) / 2)) from
      intervalBandMajorantAux_apply a b x]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    have hdist : |x - (a + b) / 2| ≤ max |b - a| 1 := by
      have h1 : |x - (a + b) / 2| ≤ |b - a| := by
        rw [abs_le]; constructor <;> linarith [le_abs_self (b - a)]
      exact h1.trans (le_max_left _ _)
    have hscaled : |B * (x - (a + b) / 2)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hB]
      calc B * |x - (a + b) / 2|
          ≤ B * max |b - a| 1 := mul_le_mul_of_nonneg_left hdist hB.le
        _ = 1 / 4 := div_mul_cancel₀ _ (by positivity)
    linarith [half_le_fejerBandKernel_re hscaled]
  · intro ξ hξ
    exact fourier_intervalBandMajorantAux_eq_zero a b hξ
  · intro ξ
    have hle := SchwartzMap.norm_le_seminorm ℝ (𝓕 W) ξ
    rw [SchwartzMap.fourier_coe] at hle
    linarith

/-- Explicit nonnegative band-limited Schwartz majorant of the dyadic interval `[1, 2]`. -/
def dyadicBandMajorant : 𝓢(ℝ, ℂ) := intervalBandMajorantAux 1 2

/-- Unfolding identity for `SchwartzMap.dyadicBandMajorant` at `x : ℝ`. -/
theorem dyadicBandMajorant_def (x : ℝ) :
    dyadicBandMajorant x = (2 : ℂ) * fejerBandKernel ((1 / 4) * (x - 3 / 2)) := by
  rw [dyadicBandMajorant, intervalBandMajorantAux_apply]; norm_num

/-- Frequency cutoff `B > 0` outside `(-B, B)` where `𝓕 dyadicBandMajorant` vanishes. -/
def dyadicBandCutoff : ℝ := (1 / 4) / max |(2 : ℝ) - 1| 1

/-- Unfolding identity for `SchwartzMap.dyadicBandCutoff`. -/
theorem dyadicBandCutoff_def : dyadicBandCutoff = 1 / 4 := by norm_num [dyadicBandCutoff]

/-- Uniform global upper bound `C > 0` on `‖𝓕 dyadicBandMajorant ξ‖`. -/
def dyadicBandFourierBound : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕 dyadicBandMajorant) + 1

/-- Unfolding identity for `SchwartzMap.dyadicBandFourierBound`. -/
theorem dyadicBandFourierBound_def :
    dyadicBandFourierBound = SchwartzMap.seminorm ℝ 0 0 (𝓕 dyadicBandMajorant) + 1 := by rfl

/-- Positivity of `SchwartzMap.dyadicBandCutoff`. -/
theorem dyadicBandCutoff_pos : 0 < dyadicBandCutoff := by rw [dyadicBandCutoff_def]; norm_num

/-- Positivity of `SchwartzMap.dyadicBandFourierBound`. -/
theorem dyadicBandFourierBound_pos : 0 < dyadicBandFourierBound := by
  rw [dyadicBandFourierBound_def]
  have hsem : 0 ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 dyadicBandMajorant) := apply_nonneg _ _
  linarith

/-- `SchwartzMap.dyadicBandMajorant` takes purely real values everywhere on `ℝ`. -/
theorem dyadicBandMajorant_im (x : ℝ) : (dyadicBandMajorant x).im = 0 := by
  rw [dyadicBandMajorant_def]; simp [Complex.mul_im, fejerBandKernel_im]

/-- `SchwartzMap.dyadicBandMajorant` has nonnegative real part everywhere on `ℝ`. -/
theorem dyadicBandMajorant_re_nonneg (x : ℝ) : 0 ≤ (dyadicBandMajorant x).re := by
  rw [dyadicBandMajorant_def]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  exact mul_nonneg (by norm_num) (fejerBandKernel_re_nonneg _)

/-- `SchwartzMap.dyadicBandMajorant` majorizes `1` on `[1, 2]`. -/
theorem one_le_dyadicBandMajorant_re {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    1 ≤ (dyadicBandMajorant x).re := by
  rcases hx with ⟨hx1, hx2⟩
  rw [dyadicBandMajorant_def]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have habs : |(1 / 4 : ℝ) * (x - 3 / 2)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hsub : |x - 3 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  linarith [half_le_fejerBandKernel_re habs]

/-- The Fourier transform of `SchwartzMap.dyadicBandMajorant` vanishes for
`dyadicBandCutoff ≤ |ξ|`. -/
theorem fourier_dyadicBandMajorant_eq_zero {ξ : ℝ} (hξ : dyadicBandCutoff ≤ |ξ|) :
    𝓕 (dyadicBandMajorant : ℝ → ℂ) ξ = 0 :=
  fourier_intervalBandMajorantAux_eq_zero 1 2 hξ

/-- Uniform pointwise bound on `‖𝓕 dyadicBandMajorant ξ‖`. -/
theorem norm_fourier_dyadicBandMajorant_le (ξ : ℝ) :
    ‖𝓕 (dyadicBandMajorant : ℝ → ℂ) ξ‖ ≤ dyadicBandFourierBound := by
  rw [dyadicBandFourierBound_def]
  have hle := SchwartzMap.norm_le_seminorm ℝ (𝓕 dyadicBandMajorant) ξ
  rw [SchwartzMap.fourier_coe] at hle
  linarith

end SchwartzMap

end
