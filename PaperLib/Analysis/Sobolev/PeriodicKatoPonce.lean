/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicBesselKernel
public import PaperLib.Analysis.Sobolev.PeriodicFourierMultiplier

import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Kato–Ponce and Strichartz–Runst–Sickel Inequalities

Multidimensional periodic Bony paraproduct decomposition, `L^r` duality against smooth test
functions, the periodic Kato–Ponce (fractional Leibniz) inequality, and the periodic
Strichartz–Runst–Sickel multiplicative inequality on `UnitAddTorus (Fin n) = (ℝ / ℤ)^n` with Haar
probability measure `volume`.

## Main declarations

* `UnitAddTorus.mul_mem_smoothFunctions`, `UnitAddTorus.smoothMul`: pointwise product of smooth
  periodic functions.
* `UnitAddTorus.integral_mul_star_eq_tsum_mFourierCoeff`,
  `UnitAddTorus.integral_besselPotentialSmooth_mul_star`: Plancherel identity and self-adjointness
  of `besselPotentialSmooth n s` on `smoothFunctions (Fin n)`.
* `UnitAddTorus.besselWeightedBlock_eq_smul_besselPotentialSmooth_lpBlock`,
  `UnitAddTorus.besselWeightedBlock_neg_besselPotentialSmooth`: commutation identities linking
  `besselWeightedBlock` and `besselPotentialSmooth`.
* `UnitAddTorus.bonyLowHigh`, `UnitAddTorus.bonyResonant`,
  `UnitAddTorus.lpPartial_mul_lpPartial_eq_bony`: frequency localization of low-high and resonant
  interactions and exact Bony partition.
* `UnitAddTorus.eLpNorm_le_of_forall_integral_mul_star_le`: `L^r` duality on `UnitAddTorus (Fin n)`
  against `smoothFunctions (Fin n)`.
* `UnitAddTorus.katoPonce_periodic`: multidimensional periodic Kato–Ponce (fractional Leibniz)
  inequality for `s ≥ 0`.
* `UnitAddTorus.strichartzRunstSickel_periodic`: multidimensional periodic Strichartz–Runst–Sickel
  multiplicative inequality.
* `UnitAddTorus.katoPonce_periodic_one_two_witness`,
  `UnitAddTorus.strichartzRunstSickel_periodic_one_two_witness`: concrete non-vacuity witnesses on
  `UnitAddTorus (Fin 1)`.

* Outline:.

## References

* Alexei A. Belyaev, Andrei A. Shkalikov, *Multipliers in the scale of periodic Bessel potential
  spaces with smoothness indices of different signs*, arXiv:2212.05681 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace UnitAddTorus

open Complex Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ComplexConjugate ENNReal NNReal Real

private abbrev Tor (n : ℕ) := UnitAddTorus (Fin n)

private theorem summable_mFourierCoeff_smooth {n : ℕ} (f : smoothFunctions (Fin n)) :
    Summable fun k : Fin n → ℤ ↦ ‖mFourierCoeff (f : Tor n → ℂ) k‖ := by
  simpa using summable_norm_mFourierCoeff_mul_pow f.property le_rfl 0

private theorem hasSum_smooth_apply {n : ℕ} (f : smoothFunctions (Fin n)) (z : Tor n) :
    HasSum (fun k : Fin n → ℤ ↦ mFourierCoeff (f : Tor n → ℂ) k * mFourier k z)
      ((f : Tor n → ℂ) z) := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    Pi.hasSum.1 (hasSum_mFourierCoeff_smul_mFourier f.property) z

private theorem smooth_eq_of_mFourierCoeff_eq {n : ℕ} {f g : Tor n → ℂ}
    (hf : f ∈ smoothFunctions (Fin n)) (hg : g ∈ smoothFunctions (Fin n))
    (h : ∀ k, mFourierCoeff f k = mFourierCoeff g k) : f = g :=
  ((hasSum_mFourierCoeff_smul_mFourier hf).tsum_eq.symm.trans
    (tsum_congr fun k ↦ by rw [h k])).trans (hasSum_mFourierCoeff_smul_mFourier hg).tsum_eq

private theorem norm_sq_freqVec_eq_besselFreqSq {n : ℕ} (k : Fin n → ℤ) :
    ‖freqVec k‖ ^ 2 = besselFreqSq k := by
  rw [norm_sq_freqVec, besselFreqSq_def]

private theorem enorm_star_complex (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, norm_star, ofReal_norm]

private theorem integrable_of_cont {n : ℕ} {f : Tor n → ℂ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem continuous_sum_torus {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Tor n → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun z ↦ ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    funext z; exact Finset.sum_insert ha

private theorem integral_sum_torus {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Tor n → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ z : Tor n, ∑ i ∈ s, f i z = ∑ i ∈ s, ∫ z : Tor n, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (integrable_of_cont (hf a (Finset.mem_insert_self a s)))
        (integrable_of_cont (continuous_sum_torus s fun i hi ↦
          hf i (Finset.mem_insert_of_mem hi))),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem holderConjugate_gt_one_ne_top {r r' : ℝ≥0∞} (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (hr : r.HolderConjugate r') : 1 < r' ∧ r' ≠ ⊤ ∧ r' ≠ 0 := by
  have hinv_add : r⁻¹ + r'⁻¹ = 1 := by simpa using hr.inv_add_inv_eq_one
  have hr'0 : r' ≠ 0 := by rintro rfl; exact ENNReal.one_ne_top (by simpa using hinv_add.symm)
  have hr'_top : r' ≠ ⊤ := by
    rintro rfl; rw [ENNReal.inv_top, add_zero] at hinv_add
    exact (ENNReal.inv_lt_one.2 hr1).ne hinv_add
  have hr'1 : 1 < r' := by
    refine ENNReal.inv_lt_one.1 ?_
    by_contra h; push Not at h
    have hlt1 : (1 : ℝ≥0∞) < 1 + r⁻¹ :=
      ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_pos.2 hr_top).ne'
    have hlt2 : 1 + r⁻¹ ≤ r'⁻¹ + r⁻¹ := add_le_add_left h r⁻¹
    exact (hlt1.trans_le hlt2).ne' (by rw [add_comm, hinv_add])
  exact ⟨hr'1, hr'_top, hr'0⟩

/-! ### 1. Smooth Multiplication on the Torus -/

/-- The pointwise product of two smooth periodic functions is smooth. -/
theorem mul_mem_smoothFunctions {n : ℕ} {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ smoothFunctions (Fin n)) (hg : g ∈ smoothFunctions (Fin n)) :
    f * g ∈ smoothFunctions (Fin n) := by
  rw [mem_smoothFunctions] at hf hg ⊢; exact hf.mul hg

/-- Pointwise multiplication of smooth functions on `UnitAddTorus (Fin n)`. -/
def smoothMul {n : ℕ} (f g : smoothFunctions (Fin n)) : smoothFunctions (Fin n) :=
  ⟨(f : UnitAddTorus (Fin n) → ℂ) * (g : UnitAddTorus (Fin n) → ℂ),
    mul_mem_smoothFunctions f.property g.property⟩

/-- Definitional formula for `UnitAddTorus.smoothMul`. -/
theorem smoothMul_def {n : ℕ} (f g : smoothFunctions (Fin n)) :
    smoothMul f g = ⟨(f : UnitAddTorus (Fin n) → ℂ) * (g : UnitAddTorus (Fin n) → ℂ),
      mul_mem_smoothFunctions f.property g.property⟩ := by rfl

/-- Coercion of `smoothMul f g` to a function on `UnitAddTorus (Fin n)`. -/
@[simp, grind =]
theorem coe_smoothMul {n : ℕ} (f g : smoothFunctions (Fin n)) :
    (smoothMul f g : UnitAddTorus (Fin n) → ℂ) =
      (f : UnitAddTorus (Fin n) → ℂ) * (g : UnitAddTorus (Fin n) → ℂ) := by rfl

/-- Commutativity of pointwise multiplication of smooth periodic functions. -/
theorem smoothMul_comm {n : ℕ} (f g : smoothFunctions (Fin n)) :
    smoothMul f g = smoothMul g f :=
  Subtype.ext (mul_comm _ _)

/-- Product of two Fourier monomials in `smoothFunctions (Fin n)`. -/
@[simp]
theorem smoothMul_mFourierSmooth {n : ℕ} (k m : Fin n → ℤ) :
    smoothMul (mFourierSmooth k) (mFourierSmooth m) = mFourierSmooth (k + m) := by
  apply Subtype.ext; funext z; simp [coe_smoothMul, coe_mFourierSmooth, mFourier_add]

/-! ### 2. Plancherel, Smooth Bessel Self-Adjointness, and Weighted Block Identities -/

/-- Plancherel identity on `smoothFunctions (Fin n)`: the `L²` inner product equals the
Fourier-side `ℓ²` inner product. -/
theorem integral_mul_star_eq_tsum_mFourierCoeff (n : ℕ) (f h : smoothFunctions (Fin n)) :
    ∫ z : UnitAddTorus (Fin n),
        (f : UnitAddTorus (Fin n) → ℂ) z * star ((h : UnitAddTorus (Fin n) → ℂ) z) =
      ∑' k : Fin n → ℤ, mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k *
        star (mFourierCoeff (h : UnitAddTorus (Fin n) → ℂ) k) := by
  have hh_cont := continuous_of_mem_smoothFunctions h.property
  obtain ⟨Bh, hBh⟩ := isCompact_univ.exists_bound_of_continuousOn hh_cont.continuousOn
  have hterm_int (k : Fin n → ℤ) : Integrable (fun z : Tor n ↦
      mFourierCoeff (f : Tor n → ℂ) k * mFourier k z * star ((h : Tor n → ℂ) z)) volume :=
    integrable_of_cont ((continuous_const.mul (mFourier k).continuous).mul
      (continuous_star.comp hh_cont))
  have hterm_sum : Summable fun k : Fin n → ℤ ↦ ∫ z : Tor n,
      ‖mFourierCoeff (f : Tor n → ℂ) k * mFourier k z * star ((h : Tor n → ℂ) z)‖ := by
    refine ((summable_mFourierCoeff_smooth f).mul_right (max Bh 0)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    calc ∫ z : Tor n, ‖mFourierCoeff (f : Tor n → ℂ) k * mFourier k z * star ((h : Tor n → ℂ) z)‖
        ≤ ∫ _z : Tor n, ‖mFourierCoeff (f : Tor n → ℂ) k‖ * max Bh 0 := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, norm_star]
          exact mul_le_mul_of_nonneg_left ((hBh z (mem_univ _)).trans (le_max_left _ _))
            (norm_nonneg _)
      _ = ‖mFourierCoeff (f : Tor n → ℂ) k‖ * max Bh 0 := by simp
  have hf_eq (z : Tor n) : (f : Tor n → ℂ) z * star ((h : Tor n → ℂ) z) =
      ∑' k : Fin n → ℤ, mFourierCoeff (f : Tor n → ℂ) k * mFourier k z *
        star ((h : Tor n → ℂ) z) := by
    rw [tsum_mul_right, (hasSum_smooth_apply f z).tsum_eq]
  rw [integral_congr_ae (.of_forall hf_eq),
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum]
  refine tsum_congr fun k ↦ ?_
  rw [show (fun z : Tor n ↦ mFourierCoeff (f : Tor n → ℂ) k * mFourier k z *
        star ((h : Tor n → ℂ) z)) =
      fun z ↦ mFourierCoeff (f : Tor n → ℂ) k * (mFourier k z * star ((h : Tor n → ℂ) z)) from
      funext fun z ↦ by ring, integral_const_mul]
  congr 1
  rw [mFourierCoeff_eq_integral_volume,
    show star (∫ z : Tor n, mFourier (-k) z • (h : Tor n → ℂ) z) =
      conj (∫ z : Tor n, mFourier (-k) z * (h : Tor n → ℂ) z) from rfl, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [map_mul, ← mFourier_neg, neg_neg]; rfl

/-- Self-adjointness of `besselPotentialSmooth n s` with respect to the `L²(𝕋^n)` inner product. -/
theorem integral_besselPotentialSmooth_mul_star (n : ℕ) (s : ℝ) (f h : smoothFunctions (Fin n)) :
    ∫ z : UnitAddTorus (Fin n),
        (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) z *
          star ((h : UnitAddTorus (Fin n) → ℂ) z) =
      ∫ z : UnitAddTorus (Fin n),
        (f : UnitAddTorus (Fin n) → ℂ) z *
          star ((besselPotentialSmooth n s h : UnitAddTorus (Fin n) → ℂ) z) := by
  rw [integral_mul_star_eq_tsum_mFourierCoeff, integral_mul_star_eq_tsum_mFourierCoeff]
  refine tsum_congr fun k ↦ ?_
  simp only [mFourierCoeff_besselPotentialSmooth, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- `besselWeightedBlock n s j h` equals `2^{-js} J^s_per (Δ_j h)`. -/
theorem besselWeightedBlock_eq_smul_besselPotentialSmooth_lpBlock (n : ℕ) (s : ℝ) (j : ℕ)
    (h : smoothFunctions (Fin n)) :
    besselWeightedBlock n s j (h : UnitAddTorus (Fin n) → ℂ) =
      (((2 : ℝ) ^ (-(j : ℝ) * s) : ℝ) : ℂ) •
        (besselPotentialSmooth n s ⟨lpBlock n j (h : UnitAddTorus (Fin n) → ℂ),
          lpBlock_mem_smoothFunctions n j _⟩ : UnitAddTorus (Fin n) → ℂ) := by
  refine smooth_eq_of_mFourierCoeff_eq (besselWeightedBlock_mem_smoothFunctions n s j _)
    ((smoothFunctions (Fin n)).smul_mem _ (besselPotentialSmooth n s _).property) fun k ↦ ?_
  rw [mFourierCoeff_besselWeightedBlock, mFourierCoeff_smul, mFourierCoeff_besselPotentialSmooth,
    mFourierCoeff_lpBlock, norm_sq_freqVec_eq_besselFreqSq, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- `besselWeightedBlock n (-s) j (J^s_per g)` equals `2^{js} Δ_j g`. -/
theorem besselWeightedBlock_neg_besselPotentialSmooth (n : ℕ) (s : ℝ) (j : ℕ)
    (g : smoothFunctions (Fin n)) :
    besselWeightedBlock n (-s) j
        (besselPotentialSmooth n s g : UnitAddTorus (Fin n) → ℂ) =
      (((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ) •
        lpBlock n j (g : UnitAddTorus (Fin n) → ℂ) := by
  refine smooth_eq_of_mFourierCoeff_eq (besselWeightedBlock_mem_smoothFunctions n (-s) j _)
    ((smoothFunctions (Fin n)).smul_mem _ (lpBlock_mem_smoothFunctions n j _)) fun k ↦ ?_
  have h1 : 0 < 1 + besselFreqSq k := by linarith [besselFreqSq_nonneg k]
  rw [mFourierCoeff_besselWeightedBlock, mFourierCoeff_besselPotentialSmooth, mFourierCoeff_smul,
    mFourierCoeff_lpBlock, norm_sq_freqVec_eq_besselFreqSq, smul_eq_mul]
  have hmul : (1 + besselFreqSq k) ^ (-s / 2) * (1 + besselFreqSq k) ^ (s / 2) = 1 := by
    rw [← Real.rpow_add h1, show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero]
  have hpow : (2 : ℝ) ^ (-(j : ℝ) * -s) = (2 : ℝ) ^ ((j : ℝ) * s) := by congr 1; ring
  calc (((2 : ℝ) ^ (-(j : ℝ) * -s) * (1 + besselFreqSq k) ^ (-s / 2) : ℝ) : ℂ) *
          lpPieceSym n j (freqVec k) *
          ((((1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (g : Tor n → ℂ) k)
      = (((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ) *
          ((((1 + besselFreqSq k) ^ (-s / 2) * (1 + besselFreqSq k) ^ (s / 2) : ℝ) : ℂ) *
            (lpPieceSym n j (freqVec k) * mFourierCoeff (g : Tor n → ℂ) k)) := by
          rw [hpow, Complex.ofReal_mul, Complex.ofReal_mul]; ring
    _ = _ := by rw [hmul, Complex.ofReal_one, one_mul]

/-! ### 3. Frequency Localization and Bony Paraproduct Decomposition -/

/-- **Low-high frequency localization**: for `k ≥ 3`, the product `S_{k-3} f * Δ_k g` has Fourier
support strictly inside the dyadic annulus `2^{k-2} < ‖freqVec ξ‖ < 2^{k+2}`. -/
theorem mFourierCoeff_lpPartial_mul_lpBlock_eq_zero (n : ℕ) {k : ℕ} (hk : 3 ≤ k)
    (f g : UnitAddTorus (Fin n) → ℂ) {ξ : Fin n → ℤ}
    (hξ : ‖freqVec ξ‖ ≤ (2 : ℝ) ^ (k - 2) ∨ (2 : ℝ) ^ (k + 2) ≤ ‖freqVec ξ‖) :
    mFourierCoeff (lpPartial n (k - 3) f * lpBlock n k g) ξ = 0 := by
  let f' : C(Tor n, ℂ) := ⟨lpPartial n (k - 3) f,
    continuous_of_mem_smoothFunctions (lpPartial_mem_smoothFunctions n _ f)⟩
  rw [show lpPartial n (k - 3) f * lpBlock n k g = fun z ↦ f' z * lpBlock n k g z from rfl,
    ← (hasSum_mFourierCoeff_mul (g := f')
      (summable_mFourierCoeff_smooth ⟨_, lpPartial_mem_smoothFunctions n _ f⟩).of_norm
      (integrable_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n k g)) ξ).tsum_eq]
  refine (tsum_congr fun η ↦ ?_).trans tsum_zero
  by_cases hη : (2 : ℝ) ^ (k - 2) ≤ ‖freqVec η‖
  · have h0 : mFourierCoeff (f' : Tor n → ℂ) η = 0 := by
      simpa [f', show k - 3 + 1 = k - 2 by omega] using
        mFourierCoeff_lpPartial_eq_zero_of_gt n (k - 3) f (k := η)
          (by rwa [show k - 3 + 1 = k - 2 by omega])
    simp [h0]
  · push Not at hη
    by_cases hlow : ‖freqVec (ξ - η)‖ ≤ (2 : ℝ) ^ (k - 1)
    · have h0 : mFourierCoeff (lpBlock n k g) (ξ - η) = 0 := by
        have := mFourierCoeff_lpBlock_eq_zero_of_lt n (k - 1) g hlow
        rwa [show k - 1 + 1 = k by omega] at this
      simp [h0]
    · by_cases hhigh : (2 : ℝ) ^ (k + 1) ≤ ‖freqVec (ξ - η)‖
      · simp [mFourierCoeff_lpBlock_eq_zero_of_gt n k g hhigh]
      · push Not at hlow hhigh; exfalso
        have heq : freqVec ξ = freqVec η + freqVec (ξ - η) := by rw [← freqVec_add, add_sub_cancel]
        rcases hξ with hξ_le | hξ_ge
        · have htri : ‖freqVec (ξ - η)‖ ≤ ‖freqVec ξ‖ + ‖freqVec η‖ := by
            have := norm_sub_le (freqVec ξ) (freqVec η)
            rwa [show freqVec ξ - freqVec η = freqVec (ξ - η) by
              rw [sub_eq_add_neg, ← freqVec_neg, ← freqVec_add, sub_eq_add_neg]] at this
          have h2 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 2) + (2 : ℝ) ^ (k - 2) := by
            rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
          linarith
        · have htri : ‖freqVec ξ‖ ≤ ‖freqVec η‖ + ‖freqVec (ξ - η)‖ := heq ▸ norm_add_le _ _
          have hpow : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ one_le_two (by omega)
          have h2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by
            rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
          linarith

/-- **Low-high `L²` orthogonality**: for `k ≥ 3` and `l ∉ [k - 2, k + 2]`, the low-high term
`S_{k-3} f * Δ_k g` is orthogonal to `J^s_per (Δ_l h)`. -/
theorem integral_lpPartial_mul_lpBlock_star_besselPotentialSmooth_eq_zero (n : ℕ) (s : ℝ)
    {k l : ℕ} (hk : 3 ≤ k) (hl : l < k - 2 ∨ k + 2 < l)
    (f g h : UnitAddTorus (Fin n) → ℂ) :
    ∫ z : UnitAddTorus (Fin n),
        (lpPartial n (k - 3) f z * lpBlock n k g z) *
          star ((besselPotentialSmooth n s ⟨lpBlock n l h,
            lpBlock_mem_smoothFunctions n l h⟩ : UnitAddTorus (Fin n) → ℂ) z) = 0 := by
  let u : smoothFunctions (Fin n) :=
    ⟨lpPartial n (k - 3) f * lpBlock n k g,
      mul_mem_smoothFunctions (lpPartial_mem_smoothFunctions n _ f)
        (lpBlock_mem_smoothFunctions n k g)⟩
  let v : smoothFunctions (Fin n) :=
    besselPotentialSmooth n s ⟨lpBlock n l h, lpBlock_mem_smoothFunctions n l h⟩
  change ∫ z : Tor n, (u : Tor n → ℂ) z * star ((v : Tor n → ℂ) z) = 0
  rw [integral_mul_star_eq_tsum_mFourierCoeff]
  refine (tsum_congr fun ξ ↦ ?_).trans tsum_zero
  by_cases hξ : ‖freqVec ξ‖ ≤ (2 : ℝ) ^ (k - 2) ∨ (2 : ℝ) ^ (k + 2) ≤ ‖freqVec ξ‖
  · simp [u, mFourierCoeff_lpPartial_mul_lpBlock_eq_zero n hk f g hξ]
  · push Not at hξ
    have hv0 : mFourierCoeff (v : Tor n → ℂ) ξ = 0 := by
      simp only [v, mFourierCoeff_besselPotentialSmooth]
      rcases hl with hlt | hgt
      · have hle : (2 : ℝ) ^ (l + 1) ≤ ‖freqVec ξ‖ :=
          (pow_le_pow_right₀ one_le_two (by omega : l + 1 ≤ k - 2)).trans hξ.1.le
        simp [mFourierCoeff_lpBlock_eq_zero_of_gt n l h hle]
      · have hle : ‖freqVec ξ‖ ≤ (2 : ℝ) ^ (l - 1) :=
          hξ.2.le.trans (pow_le_pow_right₀ one_le_two (by omega : k + 2 ≤ l - 1))
        have := mFourierCoeff_lpBlock_eq_zero_of_lt n (l - 1) h hle
        rw [show l - 1 + 1 = l by omega] at this; simp [this]
    simp [hv0]

/-- **Resonant (high-high) frequency localization**: when `j ≤ k + 2`, the product
`Δ_j f * Δ_k g` has Fourier support strictly inside the ball `‖freqVec ξ‖ < 2^{k+4}`. -/
theorem mFourierCoeff_lpBlock_mul_lpBlock_eq_zero (n : ℕ) {j k : ℕ} (hjk : j ≤ k + 2)
    (f g : UnitAddTorus (Fin n) → ℂ) {ξ : Fin n → ℤ}
    (hξ : (2 : ℝ) ^ (k + 4) ≤ ‖freqVec ξ‖) :
    mFourierCoeff (lpBlock n j f * lpBlock n k g) ξ = 0 := by
  let f' : C(Tor n, ℂ) := ⟨lpBlock n j f,
    continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n j f)⟩
  rw [show lpBlock n j f * lpBlock n k g = fun z ↦ f' z * lpBlock n k g z from rfl,
    ← (hasSum_mFourierCoeff_mul (g := f')
      (summable_mFourierCoeff_smooth ⟨_, lpBlock_mem_smoothFunctions n j f⟩).of_norm
      (integrable_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n k g)) ξ).tsum_eq]
  refine (tsum_congr fun η ↦ ?_).trans tsum_zero
  by_cases hη : (2 : ℝ) ^ (j + 1) ≤ ‖freqVec η‖
  · simp [f', mFourierCoeff_lpBlock_eq_zero_of_gt n j f hη]
  · by_cases hsub : (2 : ℝ) ^ (k + 1) ≤ ‖freqVec (ξ - η)‖
    · simp [mFourierCoeff_lpBlock_eq_zero_of_gt n k g hsub]
    · push Not at hη hsub; exfalso
      have heq : freqVec ξ = freqVec η + freqVec (ξ - η) := by rw [← freqVec_add, add_sub_cancel]
      have htri : ‖freqVec ξ‖ ≤ ‖freqVec η‖ + ‖freqVec (ξ - η)‖ := heq ▸ norm_add_le _ _
      have h1 : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ one_le_two (by omega)
      have h2 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ one_le_two (by omega)
      have h3 : (2 : ℝ) ^ (k + 4) = (2 : ℝ) ^ (k + 3) + (2 : ℝ) ^ (k + 3) := by
        rw [show k + 4 = (k + 3) + 1 by omega, pow_succ]; ring
      linarith

/-- **Resonant `L²` orthogonality**: when `j ≤ k + 2` and `l > k + 4`, the resonant term
`Δ_j f * Δ_k g` is orthogonal to `J^s_per (Δ_l h)`. -/
theorem integral_lpBlock_mul_lpBlock_star_besselPotentialSmooth_eq_zero (n : ℕ) (s : ℝ)
    {j k l : ℕ} (hjk : j ≤ k + 2) (hl : k + 4 < l)
    (f g h : UnitAddTorus (Fin n) → ℂ) :
    ∫ z : UnitAddTorus (Fin n),
        (lpBlock n j f z * lpBlock n k g z) *
          star ((besselPotentialSmooth n s ⟨lpBlock n l h,
            lpBlock_mem_smoothFunctions n l h⟩ : UnitAddTorus (Fin n) → ℂ) z) = 0 := by
  let u : smoothFunctions (Fin n) :=
    ⟨lpBlock n j f * lpBlock n k g,
      mul_mem_smoothFunctions (lpBlock_mem_smoothFunctions n j f)
        (lpBlock_mem_smoothFunctions n k g)⟩
  let v : smoothFunctions (Fin n) :=
    besselPotentialSmooth n s ⟨lpBlock n l h, lpBlock_mem_smoothFunctions n l h⟩
  change ∫ z : Tor n, (u : Tor n → ℂ) z * star ((v : Tor n → ℂ) z) = 0
  rw [integral_mul_star_eq_tsum_mFourierCoeff]
  refine (tsum_congr fun ξ ↦ ?_).trans tsum_zero
  by_cases hξ : (2 : ℝ) ^ (k + 4) ≤ ‖freqVec ξ‖
  · simp [u, mFourierCoeff_lpBlock_mul_lpBlock_eq_zero n hjk f g hξ]
  · push Not at hξ
    have hle : ‖freqVec ξ‖ ≤ (2 : ℝ) ^ (l - 1) :=
      hξ.le.trans (pow_le_pow_right₀ one_le_two (by omega : k + 4 ≤ l - 1))
    have h0 := mFourierCoeff_lpBlock_eq_zero_of_lt n (l - 1) h hle
    rw [show l - 1 + 1 = l by omega] at h0
    simp [v, mFourierCoeff_besselPotentialSmooth, h0]

/-- The low-high Bony paraproduct `T_{f}^{(M)} g = ∑_{k=3}^{M} S_{k-3} f · Δ_k g`. -/
def bonyLowHigh (n M : ℕ) (f g : UnitAddTorus (Fin n) → ℂ) (z : UnitAddTorus (Fin n)) : ℂ :=
  ∑ k ∈ Finset.Icc 3 M, lpPartial n (k - 3) f z * lpBlock n k g z

/-- Definitional formula for `UnitAddTorus.bonyLowHigh`. -/
theorem bonyLowHigh_def (n M : ℕ) (f g : UnitAddTorus (Fin n) → ℂ) (z : UnitAddTorus (Fin n)) :
    bonyLowHigh n M f g z =
      ∑ k ∈ Finset.Icc 3 M, lpPartial n (k - 3) f z * lpBlock n k g z := by rfl

/-- The resonant (high-high) Bony remainder `R^{(M)}(f, g) = ∑_{|j - k| ≤ 2} Δ_j f · Δ_k g`. -/
def bonyResonant (n M : ℕ) (f g : UnitAddTorus (Fin n) → ℂ) (z : UnitAddTorus (Fin n)) : ℂ :=
  ∑ k ∈ Finset.range (M + 1),
    ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ j ≤ k + 2 ∧ k ≤ j + 2),
      lpBlock n j f z * lpBlock n k g z

/-- Definitional formula for `UnitAddTorus.bonyResonant`. -/
theorem bonyResonant_def (n M : ℕ) (f g : UnitAddTorus (Fin n) → ℂ) (z : UnitAddTorus (Fin n)) :
    bonyResonant n M f g z =
      ∑ k ∈ Finset.range (M + 1),
        ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ j ≤ k + 2 ∧ k ≤ j + 2),
          lpBlock n j f z * lpBlock n k g z := by rfl

/-- **Exact Bony paraproduct partition identity**: for every `M : ℕ`,
`S_M f · S_M g = T_f^{(M)} g + T_g^{(M)} f + R^{(M)}(f, g)`. -/
theorem lpPartial_mul_lpPartial_eq_bony (n M : ℕ) (f g : UnitAddTorus (Fin n) → ℂ) :
    lpPartial n M f * lpPartial n M g =
      bonyLowHigh n M f g + bonyLowHigh n M g f + bonyResonant n M f g := by
  funext z
  simp only [Pi.mul_apply, Pi.add_apply, bonyLowHigh_def, bonyResonant_def]
  have h1 : lpPartial n M f z = ∑ j ∈ Finset.range (M + 1), lpBlock n j f z := by
    rw [← sum_lpBlock_range n M f, Finset.sum_apply]
  have h2 : lpPartial n M g z = ∑ k ∈ Finset.range (M + 1), lpBlock n k g z := by
    rw [← sum_lpBlock_range n M g, Finset.sum_apply]
  rw [h1, h2, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  set S : Finset ℕ := Finset.range (M + 1)
  have hsplit (k : ℕ) (_hk : k ∈ S) :
      ∑ j ∈ S, lpBlock n j f z * lpBlock n k g z =
        (∑ j ∈ S.filter (fun j ↦ j + 3 ≤ k), lpBlock n j f z * lpBlock n k g z) +
        (∑ j ∈ S.filter (fun j ↦ k + 3 ≤ j), lpBlock n j f z * lpBlock n k g z) +
        (∑ j ∈ S.filter (fun j ↦ j ≤ k + 2 ∧ k ≤ j + 2), lpBlock n j f z * lpBlock n k g z) := by
    have hA := (Finset.sum_filter_add_sum_filter_not S (fun j ↦ j + 3 ≤ k)
      (fun j ↦ lpBlock n j f z * lpBlock n k g z)).symm
    have hB := (Finset.sum_filter_add_sum_filter_not (S.filter (fun j ↦ ¬ j + 3 ≤ k))
      (fun j ↦ k + 3 ≤ j) (fun j ↦ lpBlock n j f z * lpBlock n k g z)).symm
    rw [hA, hB, ← add_assoc]; congr 1
    · congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hj, _⟩, h⟩ ↦ ⟨hj, h⟩,
        fun ⟨hj, h⟩ ↦ ⟨⟨hj, by omega⟩, h⟩⟩
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hj, h1⟩, h2⟩ ↦ ⟨hj, by omega, by omega⟩,
        fun ⟨hj, h1, h2⟩ ↦ ⟨⟨hj, by omega⟩, by omega⟩⟩
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hlow (u v : Tor n → ℂ) :
      ∑ k ∈ S, ∑ j ∈ S.filter (fun j ↦ j + 3 ≤ k), lpBlock n j u z * lpBlock n k v z =
        ∑ k ∈ Finset.Icc 3 M, lpPartial n (k - 3) u z * lpBlock n k v z := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ 3 ≤ k)]
    have hzero : ∑ k ∈ S.filter (fun k ↦ ¬ 3 ≤ k),
        ∑ j ∈ S.filter (fun j ↦ j + 3 ≤ k), lpBlock n j u z * lpBlock n k v z = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter] at hk hj; omega
    rw [hzero, add_zero]
    refine Finset.sum_congr (by ext k; simp [S]; omega) fun k hk ↦ ?_
    rw [← Finset.sum_mul, show S.filter (fun j ↦ j + 3 ≤ k) = Finset.range (k - 3 + 1) by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega,
      ← Finset.sum_apply, sum_lpBlock_range]
  congr 1; congr 1
  · exact hlow f g
  · rw [show ∑ k ∈ S, ∑ j ∈ S.filter (fun j ↦ k + 3 ≤ j), lpBlock n j f z * lpBlock n k g z =
        ∑ j ∈ S, ∑ k ∈ S.filter (fun k ↦ k + 3 ≤ j), lpBlock n k g z * lpBlock n j f z by
      simp_rw [Finset.sum_filter, mul_comm (lpBlock n _ f z)]; exact Finset.sum_comm]
    exact hlow g f

/-! ### 4. `L^r` Duality on `UnitAddTorus (Fin n)` -/

private theorem mem_smoothFunctions_of_mem_span_mFourier {n : ℕ}
    {g : C(Tor n, ℂ)} (hg : g ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin n)))) :
    (g : Tor n → ℂ) ∈ smoothFunctions (Fin n) := by
  refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ mFourier_mem_smoothFunctions k)
    (smoothFunctions (Fin n)).zero_mem (fun _ _ _ _ hx hy ↦ (smoothFunctions (Fin n)).add_mem hx hy)
    (fun c _ _ hx ↦ (smoothFunctions (Fin n)).smul_mem c hx) hg

/-- **`L^r` duality against smooth test functions on `UnitAddTorus (Fin n)`**: for `1 < r < ∞`
with Hölder conjugate `r'`, a continuous function `F` satisfies `‖F‖_{L^r} ≤ A` whenever
`‖∫ F · conj h‖ ≤ A ‖h‖_{L^{r'}}` for all smooth `h`. -/
theorem eLpNorm_le_of_forall_integral_mul_star_le (n : ℕ)
    {F : UnitAddTorus (Fin n) → ℂ} (hF : Continuous F)
    {r r' : ℝ≥0∞} (hr1 : 1 < r) (hr_top : r ≠ ⊤) [hr : r.HolderConjugate r']
    {A : ℝ≥0∞}
    (hA : ∀ h : smoothFunctions (Fin n),
      ‖∫ z, F z * star ((h : UnitAddTorus (Fin n) → ℂ) z)‖ₑ ≤
        A * eLpNorm (h : UnitAddTorus (Fin n) → ℂ) r' volume) :
    eLpNorm F r volume ≤ A := by
  set N := eLpNorm F r volume
  by_cases hN0 : N = 0; · rw [hN0]; exact bot_le
  by_cases hAtop : A = ⊤; · rw [hAtop]; exact le_top
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hN_top : N ≠ ⊤ := (hF.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_lt_top.ne
  obtain ⟨hr'1, hr'_top, hr'0⟩ := holderConjugate_gt_one_ne_top hr1 hr_top hr
  have hr1' : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr_top hr1
  have hr'_r : 1 < r'.toReal := by simpa using ENNReal.toReal_strict_mono hr'_top hr'1
  set p := r.toReal; set q := r'.toReal
  have hp0 : 0 < p := zero_lt_one.trans hr1'; have hq0 : 0 < q := zero_lt_one.trans hr'_r
  have hconj_r : p⁻¹ + q⁻¹ = 1 := by
    have := congrArg ENNReal.toReal (by simpa using hr.inv_add_inv_eq_one : r⁻¹ + r'⁻¹ = 1)
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hr0) (ENNReal.inv_ne_top.2 hr'0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
  have hpq_rel : (p - 1) * q = p := by
    have h1 : p⁻¹ * p + q⁻¹ * p = 1 * p := by rw [← add_mul, hconj_r]
    rw [inv_mul_cancel₀ hp0.ne', one_mul] at h1
    have h2 := congrArg (· * q) (show p - 1 = q⁻¹ * p by linarith)
    rwa [mul_right_comm, inv_mul_cancel₀ hq0.ne', one_mul] at h2
  let G : Tor n → ℂ := fun z ↦ if F z = 0 then 0 else ((‖F z‖ ^ (p - 2) : ℝ) : ℂ) * F z
  have hG_meas : Measurable G :=
    Measurable.ite (isClosed_singleton.measurableSet.preimage hF.measurable) measurable_const
      ((Complex.continuous_ofReal.measurable.comp
        (hF.norm.measurable.pow_const (p - 2))).mul hF.measurable)
  have hG_norm (z : Tor n) : ‖G z‖ = ‖F z‖ ^ (p - 1) := by
    dsimp only [G]; split_ifs with h0
    · rw [h0, norm_zero, Real.zero_rpow (by linarith)]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add_one (norm_pos_iff.2 h0).ne']; congr 1; ring
  have hG_enorm (z : Tor n) : ‖G z‖ₑ = ‖F z‖ₑ ^ (p - 1) := by
    rw [← ofReal_norm, hG_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ofReal_norm]
  obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hG_mem : MemLp G r' volume :=
    MemLp.of_bound hG_meas.aestronglyMeasurable ((max BF 0) ^ (p - 1)) (.of_forall fun z ↦ by
      rw [hG_norm]
      exact Real.rpow_le_rpow (norm_nonneg _) ((hBF z (mem_univ _)).trans (le_max_left _ _))
        (by linarith))
  have hFG (z : Tor n) : F z * star (G z) = ((‖F z‖ ^ p : ℝ) : ℂ) := by
    dsimp only [G]; split_ifs with h0
    · rw [h0, star_zero, mul_zero, norm_zero, Real.zero_rpow hp0.ne', Complex.ofReal_zero]
    · rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_assoc, mul_comm (F z),
        mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Real.rpow_natCast ‖F z‖ 2, ← Real.rpow_add (norm_pos_iff.2 h0)]
      congr 2; push_cast; ring
  have hNp_eq : ‖∫ z, F z * star (G z)‖ₑ = N ^ p := by
    have hint_p : Integrable (fun z : Tor n ↦ ‖F z‖ ^ p) volume :=
      (hF.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_congr_ae (.of_forall hFG),
      show (∫ z : Tor n, ((‖F z‖ ^ p : ℝ) : ℂ)) = ((∫ z : Tor n, ‖F z‖ ^ p : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hint_p,
      show ‖((∫ z, ‖F z‖ ^ p : ℝ) : ℂ)‖ₑ = ‖∫ z, ‖F z‖ ^ p‖ₑ from Complex.ofRealLI.eNorm_map _,
      Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun _ ↦ by positivity)]
    have hlint : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ p) = ∫⁻ z, ‖F z‖ₑ ^ p :=
      lintegral_congr fun z ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [hlint, show N = (∫⁻ z, ‖F z‖ₑ ^ p) ^ (1 / p) from
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hF.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hG_eLp : eLpNorm G r' volume = N ^ (p - 1) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr'0 hr'_top hG_meas.aestronglyMeasurable,
      lintegral_congr fun z ↦ by rw [hG_enorm, ← ENNReal.rpow_mul, hpq_rel],
      show N = (∫⁻ z, ‖F z‖ₑ ^ p) ^ (1 / p) from
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hF.aestronglyMeasurable,
      ← ENNReal.rpow_mul]
    congr 1; dsimp only [q] at hpq_rel hq0
    field_simp [hp0.ne', hq0.ne']; linarith
  have hmain : N ^ p ≤ A * N ^ (p - 1) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
    set B : ℝ := (A + N).toReal + 1; have hB : 0 < B := by positivity
    set δ : ℝ := (ε : ℝ) / B; have hδ : 0 < δ := div_pos hε' hB
    obtain ⟨f₀, h1, _⟩ := hG_mem.exists_boundedContinuous_eLpNorm_sub_le hr'_top
      (ε := ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.2 (half_pos hδ)).ne'
    let f₀c : C(Tor n, ℂ) := f₀.toContinuousMap
    have hf₀_cl : f₀c ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin n)))).topologicalClosure :=
      by rw [span_mFourier_closure_eq_top]; trivial
    obtain ⟨g₀, hg₀_span, hg₀_dist⟩ := Metric.mem_closure_iff.1 hf₀_cl (δ / 2) (half_pos hδ)
    let h : smoothFunctions (Fin n) := ⟨g₀, mem_smoothFunctions_of_mem_span_mFourier hg₀_span⟩
    have hdiff_eLp : eLpNorm (G - (h : Tor n → ℂ)) r' volume ≤ ENNReal.ofReal δ := by
      have h2 : eLpNorm ((f₀ : Tor n → ℂ) - (h : Tor n → ℂ)) r' volume ≤
          ENNReal.ofReal (δ / 2) := by
        have hle := eLpNorm_le_of_ae_bound (μ := volume) (p := r') (C := δ / 2)
          (f₀c.continuous.sub g₀.continuous).aestronglyMeasurable
          (.of_forall fun z ↦ show ‖f₀c z - g₀ z‖ ≤ δ / 2 from
            (ContinuousMap.norm_coe_le_norm (f₀c - g₀) z).trans
              (by simpa [dist_eq_norm] using hg₀_dist.le))
        simpa [measure_univ, f₀c, h] using hle
      have heq : G - (h : Tor n → ℂ) = (G - (f₀ : Tor n → ℂ)) + ((f₀ : Tor n → ℂ) - (h : Tor n → ℂ))
          := by ext z; simp
      rw [heq]
      calc eLpNorm ((G - (f₀ : Tor n → ℂ)) + ((f₀ : Tor n → ℂ) - (h : Tor n → ℂ))) r' volume
          ≤ eLpNorm (G - (f₀ : Tor n → ℂ)) r' volume +
              eLpNorm ((f₀ : Tor n → ℂ) - (h : Tor n → ℂ)) r' volume := eLpNorm_add_le hr'1.le
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add h1 h2
        _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have hh_eLp : eLpNorm (h : Tor n → ℂ) r' volume ≤ N ^ (p - 1) + ENNReal.ofReal δ := by
      have heq : (h : Tor n → ℂ) = G - (G - (h : Tor n → ℂ)) := by ext z; simp
      rw [heq, ← hG_eLp]
      exact (eLpNorm_sub_le hr'1.le).trans (add_le_add_right hdiff_eLp _)
    have hint_diff : ‖(∫ z, F z * star (G z)) - ∫ z, F z * star ((h : Tor n → ℂ) z)‖ₑ ≤
        N * ENNReal.ofReal δ := by
      have hInt1 : Integrable (fun z ↦ F z * star (G z)) volume := by
        rw [show (fun z ↦ F z * star (G z)) = fun z ↦ ((‖F z‖ ^ p : ℝ) : ℂ) from funext hFG]
        exact ((hF.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
          (.of_compactSpace _)).ofReal
      have hInt2 : Integrable (fun z ↦ F z * star ((h : Tor n → ℂ) z)) volume :=
        integrable_of_cont (hF.mul (continuous_star.comp
            (continuous_of_mem_smoothFunctions h.property)))
      rw [← integral_sub hInt1 hInt2,
        show (fun z ↦ F z * star (G z) - F z * star ((h : Tor n → ℂ) z)) =
          fun z ↦ F z * star ((G - (h : Tor n → ℂ)) z) from funext fun z ↦ by
            simp [Pi.sub_apply, mul_sub]]
      have h_aesm_d : AEStronglyMeasurable (G - (h : Tor n → ℂ)) volume :=
        hG_mem.aestronglyMeasurable.sub
            (continuous_of_mem_smoothFunctions h.property).aestronglyMeasurable
      have h_prod : eLpNorm (fun z ↦ ‖F z‖ₑ * ‖(G - (h : Tor n → ℂ)) z‖ₑ) 1 volume ≤
          N * eLpNorm (G - (h : Tor n → ℂ)) r' volume := by
        have : ENNReal.HolderTriple r r' 1 := hr
        simpa [one_mul, N] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ₑ * ‖b‖ₑ) 1
          (fun ha hb ↦ (ha.eNorm.mul hb.eNorm).aestronglyMeasurable)
          hF.aestronglyMeasurable h_aesm_d (.of_forall fun _ ↦ by simp)
      have h_prod_aesm : AEStronglyMeasurable (fun z ↦ ‖F z‖ₑ * ‖(G - (h : Tor n → ℂ)) z‖ₑ)
          volume := (hF.aestronglyMeasurable.eNorm.mul h_aesm_d.eNorm).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm h_prod_aesm] at h_prod
      simp only [eNorm_eq_self] at h_prod
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [lintegral_congr fun z ↦ by rw [eNorm_mul, enorm_star_complex]]
      exact h_prod.trans (mul_le_mul_right hdiff_eLp N)
    calc N ^ p = ‖∫ z, F z * star (G z)‖ₑ := hNp_eq.symm
      _ = ‖(∫ z, F z * star ((h : Tor n → ℂ) z)) +
            ((∫ z, F z * star (G z)) - ∫ z, F z * star ((h : Tor n → ℂ) z))‖ₑ := by ring_nf
      _ ≤ ‖∫ z, F z * star ((h : Tor n → ℂ) z)‖ₑ +
            ‖(∫ z, F z * star (G z)) - ∫ z, F z * star ((h : Tor n → ℂ) z)‖ₑ := eNorm_add_le _ _
      _ ≤ A * (N ^ (p - 1) + ENNReal.ofReal δ) + N * ENNReal.ofReal δ :=
            add_le_add ((hA h).trans (mul_le_mul_right hh_eLp A)) hint_diff
      _ = A * N ^ (p - 1) + (A + N) * ENNReal.ofReal δ := by ring
      _ ≤ A * N ^ (p - 1) + ↑ε := by
            gcongr
            have hAN_top : A + N ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hAtop, hN_top⟩
            rw [← ENNReal.ofReal_toReal hAN_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_coe_nnreal]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : (A + N).toReal ≤ B := by dsimp only [B]; linarith
            calc (A + N).toReal * δ ≤ B * ((ε : ℝ) / B) := by gcongr
              _ = (ε : ℝ) := mul_div_cancel₀ _ hB.ne'
  have hNp_fac : N ^ p = N * N ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg 1 (p - 1) zero_le_one (by linarith), ENNReal.rpow_one]
  rw [hNp_fac] at hmain
  have hpow_ne0 : N ^ (p - 1) ≠ 0 := fun h0 ↦
    hN0 ((ENNReal.rpow_eq_zero_iff.1 h0).elim (fun h ↦ h.1) (fun h ↦ (hN_top h.1).elim))
  exact (ENNReal.mul_le_mul_iff_left hpow_ne0
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hN_top)).1 hmain

/-! ### 5. Periodic Kato–Ponce (Fractional Leibniz) Inequality -/

private theorem lintegral_mul_mul_le_eLpNorm {n : ℕ} {r r' p q : ℝ≥0∞}
    [hr : r.HolderConjugate r'] (hpq : p⁻¹ + q⁻¹ = r⁻¹)
    {u v w : Tor n → ℝ≥0∞} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) (hw : AEStronglyMeasurable w volume) :
    ∫⁻ z, u z * v z * w z ≤ eLpNorm u p volume * eLpNorm v q volume * eLpNorm w r' volume := by
  have : ENNReal.HolderTriple p q r := by simpa [hpq] using ENNReal.HolderTriple.of p q
  have : ENNReal.HolderTriple r r' 1 := hr
  have huv : AEStronglyMeasurable (u * v) volume :=
    (hu.aemeasurable.mul hv.aemeasurable).aestronglyMeasurable
  have hstep1 : ∫⁻ z, (u * v) z * w z ≤ eLpNorm (u * v) r volume * eLpNorm w r' volume := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (μ := volume) (p := r) (q := r') (r := 1) huv hw
    rw [eLpNorm_one_eq_lintegral_eNorm (huv.aemeasurable.mul hw.aemeasurable).aestronglyMeasurable]
      at this
    simpa only [Pi.mul_apply, eNorm_eq_self] using this
  exact hstep1.trans (mul_le_mul_left (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal hu hv) _)

private theorem integral_mul_star_besselPotentialSmooth_eq_sum_lpBlock (n : ℕ) (s : ℝ) (N : ℕ)
    (u h : smoothFunctions (Fin n))
    (hu : ∀ ξ : Fin n → ℤ, (2 : ℝ) ^ N < ‖freqVec ξ‖ → mFourierCoeff (u : Tor n → ℂ) ξ = 0) :
    ∫ z : Tor n, (u : Tor n → ℂ) z *
        star ((besselPotentialSmooth n s h : Tor n → ℂ) z) =
      ∑ l ∈ Finset.range (N + 1), ∫ z : Tor n, (u : Tor n → ℂ) z *
        star ((besselPotentialSmooth n s ⟨lpBlock n l (h : Tor n → ℂ),
          lpBlock_mem_smoothFunctions n l _⟩ : Tor n → ℂ) z) := by
  let hN : smoothFunctions (Fin n) :=
    ⟨lpPartial n N (h : Tor n → ℂ), lpPartial_mem_smoothFunctions n N _⟩
  have hEq : ∫ z : Tor n, (u : Tor n → ℂ) z * star ((besselPotentialSmooth n s h : Tor n → ℂ) z) =
      ∫ z : Tor n, (u : Tor n → ℂ) z * star ((besselPotentialSmooth n s hN : Tor n → ℂ) z) := by
    rw [integral_mul_star_eq_tsum_mFourierCoeff, integral_mul_star_eq_tsum_mFourierCoeff]
    refine tsum_congr fun ξ ↦ ?_
    by_cases hξ : (2 : ℝ) ^ N < ‖freqVec ξ‖
    · simp [hu ξ hξ]
    · push Not at hξ
      have hone : lpPartialSym n N (freqVec ξ) = 1 := by
        rw [lpPartialSym_apply, (lpBump n).one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), lpBump_rIn,
            inv_mul_le_iff₀ (by positivity), mul_one]; exact hξ)), Complex.ofReal_one]
      simp [hN, mFourierCoeff_besselPotentialSmooth, mFourierCoeff_lpPartial, hone]
  have hsum : hN = ∑ l ∈ Finset.range (N + 1),
      (⟨lpBlock n l (h : Tor n → ℂ), lpBlock_mem_smoothFunctions n l _⟩ :
        smoothFunctions (Fin n)) := by
    apply Subtype.ext; rw [Submodule.coe_sum]; exact (sum_lpBlock_range n N _).symm
  rw [hEq, hsum, map_sum, Submodule.coe_sum]
  simp_rw [Finset.sum_apply, star_sum, Finset.mul_sum]
  exact integral_sum_torus _ fun l _ ↦
    (continuous_of_mem_smoothFunctions u.property).mul
      (continuous_star.comp (continuous_of_mem_smoothFunctions
          (besselPotentialSmooth n s _).property))

/-- Shared weighted-block Cauchy–Schwarz and 3-factor Hölder bound used by both the low-high and
resonant Bony paraproduct estimates. -/
private theorem enorm_sum_weightedBlock_integral_le (n : ℕ) (s : ℝ)
    {r r' p q : ℝ≥0∞} [hr : r.HolderConjugate r'] (hpq : p⁻¹ + q⁻¹ = r⁻¹)
    {S : Finset ℕ} {φ : ℕ → ℕ} (hφ : Set.InjOn φ (S : Set ℕ)) {c : ℝ} (hc_pos : 0 < c)
    (hc_eq : ∀ k ∈ S, (2 : ℝ) ^ (-(k : ℝ) * s) * (2 : ℝ) ^ ((φ k : ℝ) * s) = c)
    {a : ℕ → Tor n → ℂ} (ha_cont : ∀ k ∈ S, Continuous (a k))
    {U : Tor n → ℝ≥0∞} (hU_m : AEStronglyMeasurable U volume)
    (ha_le : ∀ k ∈ S, ∀ z : Tor n, ‖a k z‖ₑ ≤ U z)
    (g h : smoothFunctions (Fin n)) :
    ‖∑ k ∈ S, ∫ z : Tor n, (a k z * lpBlock n k (g : Tor n → ℂ) z) *
        star ((besselPotentialSmooth n s ⟨lpBlock n (φ k) (h : Tor n → ℂ),
          lpBlock_mem_smoothFunctions n (φ k) _⟩ : Tor n → ℂ) z)‖ₑ ≤
      ENNReal.ofReal c * eLpNorm U p volume *
        eLpNorm (fun z ↦ (∑' k : ℕ, ‖besselWeightedBlock n (-s) k
          (besselPotentialSmooth n s g : Tor n → ℂ) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q volume *
        eLpNorm (fun z ↦ (∑' l : ℕ, ‖besselWeightedBlock n s l
          (h : Tor n → ℂ) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) r' volume := by
  let Jsg := besselPotentialSmooth n s g; let hc : Tor n → ℂ := h
  have hterm (k : ℕ) (hk : k ∈ S) (z : Tor n) :
      (a k z * lpBlock n k (g : Tor n → ℂ) z) *
        star ((besselPotentialSmooth n s ⟨lpBlock n (φ k) hc,
          lpBlock_mem_smoothFunctions n (φ k) hc⟩ : Tor n → ℂ) z) =
        (c : ℂ) * (a k z * besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z *
          star (besselWeightedBlock n s (φ k) hc z)) := by
    have hg_eq := congrFun (besselWeightedBlock_neg_besselPotentialSmooth n s k g) z
    have hh_eq := congrFun (besselWeightedBlock_eq_smul_besselPotentialSmooth_lpBlock n s (φ k) h) z
    simp only [Pi.smul_apply, smul_eq_mul] at hg_eq hh_eq
    have hlp_g : lpBlock n k (g : Tor n → ℂ) z = (((2 : ℝ) ^ (-(k : ℝ) * s) : ℝ) : ℂ) *
        besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z := by
      rw [hg_eq, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
        show -(k : ℝ) * s + (k : ℝ) * s = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
    have hJh : (besselPotentialSmooth n s ⟨lpBlock n (φ k) hc,
        lpBlock_mem_smoothFunctions n (φ k) hc⟩ : Tor n → ℂ) z =
        (((2 : ℝ) ^ ((φ k : ℝ) * s) : ℝ) : ℂ) * besselWeightedBlock n s (φ k) hc z := by
      rw [hh_eq, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
        show (φ k : ℝ) * s + -(φ k : ℝ) * s = 0 by ring, Real.rpow_zero, Complex.ofReal_one,
        one_mul]
    rw [hlp_g, hJh, star_mul', show star ((((2 : ℝ) ^ ((φ k : ℝ) * s) : ℝ) : ℂ)) =
        (((2 : ℝ) ^ ((φ k : ℝ) * s) : ℝ) : ℂ) from Complex.conj_ofReal _, ← hc_eq k hk,
      Complex.ofReal_mul]
    ring
  have hint_eq : ∑ k ∈ S, ∫ z : Tor n, (a k z * lpBlock n k (g : Tor n → ℂ) z) *
        star ((besselPotentialSmooth n s ⟨lpBlock n (φ k) hc,
          lpBlock_mem_smoothFunctions n (φ k) hc⟩ : Tor n → ℂ) z) =
      (c : ℂ) * ∫ z : Tor n, ∑ k ∈ S, a k z * besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z *
        star (besselWeightedBlock n s (φ k) hc z) := by
    rw [integral_sum_torus S (f := fun k z ↦ a k z *
          besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z *
          star (besselWeightedBlock n s (φ k) hc z)) fun k hk ↦
        ((ha_cont k hk).mul (continuous_of_mem_smoothFunctions
          (besselWeightedBlock_mem_smoothFunctions n (-s) k _))).mul
          (continuous_star.comp (continuous_of_mem_smoothFunctions
            (besselWeightedBlock_mem_smoothFunctions n s (φ k) hc))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun z ↦ hterm k hk z)
  rw [hint_eq, eNorm_mul, show ‖(c : ℂ)‖ₑ = ENNReal.ofReal c by
    rw [show ‖(c : ℂ)‖ₑ = ‖c‖ₑ from Complex.ofRealLI.eNorm_map c, Real.eNorm_eq_ofReal hc_pos.le]]
  set V : Tor n → ℝ≥0∞ := fun z ↦
    (∑' k : ℕ, ‖besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  set W : Tor n → ℝ≥0∞ := fun z ↦
    (∑' l : ℕ, ‖besselWeightedBlock n s l hc z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hpt (z : Tor n) : ‖∑ k ∈ S, a k z * besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z *
      star (besselWeightedBlock n s (φ k) hc z)‖ₑ ≤ U z * V z * W z := by
    have hB_le : ∑ k ∈ S, ‖besselWeightedBlock n s (φ k) hc z‖ₑ ^ 2 ≤
        ∑' l : ℕ, ‖besselWeightedBlock n s l hc z‖ₑ ^ 2 := by
      classical
      rw [← Finset.sum_image (f := fun l ↦ ‖besselWeightedBlock n s l hc z‖ₑ ^ 2) hφ]
      exact sum_le_tsum _
    have hcs : ∑ k ∈ S, ‖besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z‖ₑ *
        ‖besselWeightedBlock n s (φ k) hc z‖ₑ ≤
        (∑ k ∈ S, ‖besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
        (∑ k ∈ S, ‖besselWeightedBlock n s (φ k) hc z‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
      simpa only [ENNReal.rpow_two, one_div] using
        ENNReal.inner_le_Lp_mul_Lq S _ _ Real.HolderConjugate.two_two
    calc ‖∑ k ∈ S, a k z * besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z *
            star (besselWeightedBlock n s (φ k) hc z)‖ₑ
        ≤ ∑ k ∈ S, ‖a k z‖ₑ * (‖besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z‖ₑ *
            ‖besselWeightedBlock n s (φ k) hc z‖ₑ) :=
          (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [eNorm_mul, eNorm_mul, enorm_star_complex, mul_assoc])
      _ ≤ ∑ k ∈ S, U z * (‖besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z‖ₑ *
            ‖besselWeightedBlock n s (φ k) hc z‖ₑ) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_left (ha_le k hk z) _
      _ = U z * ∑ k ∈ S, ‖besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z‖ₑ *
            ‖besselWeightedBlock n s (φ k) hc z‖ₑ := (Finset.mul_sum _ _ _).symm
      _ ≤ U z * (V z * W z) :=
          mul_le_mul_right (hcs.trans (mul_le_mul'
            (ENNReal.rpow_le_rpow (sum_le_tsum _) (by positivity))
            (ENNReal.rpow_le_rpow hB_le (by positivity)))) _
      _ = U z * V z * W z := (mul_assoc _ _ _).symm
  have hV_m : AEStronglyMeasurable V volume :=
    ((AEMeasurable.tsum fun k ↦ ((continuous_of_mem_smoothFunctions
      (besselWeightedBlock_mem_smoothFunctions n (-s) k _)).eNorm.measurable.pow_const 2
      ).aemeasurable).pow_const _).aestronglyMeasurable
  have hW_m : AEStronglyMeasurable W volume :=
    ((AEMeasurable.tsum fun l ↦ ((continuous_of_mem_smoothFunctions
      (besselWeightedBlock_mem_smoothFunctions n s l hc)).eNorm.measurable.pow_const 2
      ).aemeasurable).pow_const _).aestronglyMeasurable
  calc ENNReal.ofReal c * ‖∫ z : Tor n, ∑ k ∈ S, a k z *
          besselWeightedBlock n (-s) k (Jsg : Tor n → ℂ) z *
          star (besselWeightedBlock n s (φ k) hc z)‖ₑ
      ≤ ENNReal.ofReal c * ∫⁻ z, U z * V z * W z :=
        mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)) _
    _ ≤ ENNReal.ofReal c * (eLpNorm U p volume * eLpNorm V q volume * eLpNorm W r' volume) :=
        mul_le_mul_right (lintegral_mul_mul_le_eLpNorm hpq hU_m hV_m hW_m) _
    _ = _ := by ring

private theorem enorm_integral_bonyLowHigh_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {r r' p q : ℝ≥0∞} [hr : r.HolderConjugate r'] (hpq : p⁻¹ + q⁻¹ = r⁻¹)
    {C_par C_q C_r' : ℝ≥0}
    (hpar : ∀ f : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ ⨆ m : ℕ, ‖lpPartial n m (f : Tor n → ℂ) z‖ₑ) p volume ≤
        C_par * eLpNorm (f : Tor n → ℂ) p volume)
    (hq : ∀ u : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ (∑' k : ℕ, ‖besselWeightedBlock n (-s) k (u : Tor n → ℂ) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) q volume ≤ C_q * eLpNorm (u : Tor n → ℂ) q volume)
    (hr' : ∀ h : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ (∑' l : ℕ, ‖besselWeightedBlock n s l (h : Tor n → ℂ) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) r' volume ≤ C_r' * eLpNorm (h : Tor n → ℂ) r' volume)
    (M : ℕ) (f g h : smoothFunctions (Fin n)) :
    ‖∫ z, bonyLowHigh n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
        star ((besselPotentialSmooth n s h : Tor n → ℂ) z)‖ₑ ≤
      5 * ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * C_par * C_q * C_r' *
        eLpNorm (f : Tor n → ℂ) p volume *
        eLpNorm (besselPotentialSmooth n s g : Tor n → ℂ) q volume *
        eLpNorm (h : Tor n → ℂ) r' volume := by
  let fc : Tor n → ℂ := f; let gc : Tor n → ℂ := g; let hc : Tor n → ℂ := h
  let Jsg := besselPotentialSmooth n s g; let Jsh := besselPotentialSmooth n s h
  have h_term (k : ℕ) (hk : k ∈ Finset.Icc 3 M) :
      ∫ z : Tor n, (lpPartial n (k - 3) fc z * lpBlock n k gc z) * star ((Jsh : Tor n → ℂ) z) =
        ∑ d ∈ Finset.range 5, ∫ z : Tor n, (lpPartial n (k - 3) fc z * lpBlock n k gc z) *
          star ((besselPotentialSmooth n s ⟨lpBlock n (k + d - 2) hc,
            lpBlock_mem_smoothFunctions n _ hc⟩ : Tor n → ℂ) z) := by
    have hk3 : 3 ≤ k := (Finset.mem_Icc.1 hk).1
    let uk : smoothFunctions (Fin n) :=
      ⟨lpPartial n (k - 3) fc * lpBlock n k gc,
        mul_mem_smoothFunctions (lpPartial_mem_smoothFunctions n _ fc)
          (lpBlock_mem_smoothFunctions n k gc)⟩
    have h1 := integral_mul_star_besselPotentialSmooth_eq_sum_lpBlock n s (k + 2) uk h fun ξ hξ ↦
      mFourierCoeff_lpPartial_mul_lpBlock_eq_zero n hk3 fc gc (Or.inr hξ.le)
    simp only [uk, Jsh, Pi.mul_apply] at h1 ⊢; rw [h1]
    have hsub : Finset.Icc (k - 2) (k + 2) ⊆ Finset.range (k + 2 + 1) := fun l hl ↦ by
      simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega
    rw [← Finset.sum_subset hsub fun l _ hnot ↦
      integral_lpPartial_mul_lpBlock_star_besselPotentialSmooth_eq_zero n s hk3
        (by simp only [Finset.mem_Icc] at hnot; omega) fc gc hc]
    refine Finset.sum_bij (fun l _ ↦ l + 2 - k) ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega
    · intro l₁ hl₁ l₂ hl₂ heq; simp only [Finset.mem_Icc] at hl₁ hl₂; omega
    · intro d hd; refine ⟨k + d - 2, ?_, ?_⟩ <;>
        (simp only [Finset.mem_range, Finset.mem_Icc] at hd ⊢; omega)
    · intro l hl; simp only [Finset.mem_Icc] at hl
      have hl_eq : k + (l + 2 - k) - 2 = l := by omega
      simp only [hl_eq]
  have hrew : ∫ z : Tor n, bonyLowHigh n M fc gc z * star ((Jsh : Tor n → ℂ) z) =
      ∑ d ∈ Finset.range 5, ∑ k ∈ Finset.Icc 3 M,
        ∫ z : Tor n, (lpPartial n (k - 3) fc z * lpBlock n k gc z) *
          star ((besselPotentialSmooth n s ⟨lpBlock n (k + d - 2) hc,
            lpBlock_mem_smoothFunctions n _ hc⟩ : Tor n → ℂ) z) := by
    simp_rw [bonyLowHigh_def, Finset.sum_mul]
    rw [integral_sum_torus (Finset.Icc 3 M) (f := fun k z ↦
          lpPartial n (k - 3) fc z * lpBlock n k gc z * star ((Jsh : Tor n → ℂ) z)) fun k _ ↦
        ((continuous_of_mem_smoothFunctions (lpPartial_mem_smoothFunctions n _ fc)).mul
          (continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n k gc))).mul
          (continuous_star.comp (continuous_of_mem_smoothFunctions Jsh.property)),
      Finset.sum_congr rfl h_term, Finset.sum_comm]
  rw [hrew]; refine (eNorm_sum_le _ _).trans ?_
  have hU_m : AEStronglyMeasurable (fun z ↦ ⨆ m : ℕ, ‖lpPartial n m fc z‖ₑ) volume :=
    (Measurable.iSup fun m ↦ (continuous_of_mem_smoothFunctions
      (lpPartial_mem_smoothFunctions n m fc)).eNorm.measurable).aestronglyMeasurable
  have hd_bound (d : ℕ) (hd : d ∈ Finset.range 5) :
      ‖∑ k ∈ Finset.Icc 3 M, ∫ z : Tor n, (lpPartial n (k - 3) fc z * lpBlock n k gc z) *
          star ((besselPotentialSmooth n s ⟨lpBlock n (k + d - 2) hc,
            lpBlock_mem_smoothFunctions n _ hc⟩ : Tor n → ℂ) z)‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * C_par * C_q * C_r' *
          eLpNorm fc p volume * eLpNorm (Jsg : Tor n → ℂ) q volume * eLpNorm hc r' volume := by
    have hstep := enorm_sum_weightedBlock_integral_le n s (r' := r') hpq
      (S := Finset.Icc 3 M) (φ := fun k ↦ k + d - 2)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.coe_Icc, mem_Icc] at hk₁ hk₂; dsimp only at heq; omega)
      (c := (2 : ℝ) ^ (((d : ℝ) - 2) * s)) (by positivity)
      (fun k hk ↦ by
        have hk3 : 3 ≤ k := (Finset.mem_Icc.1 hk).1
        rw [← Real.rpow_add two_pos]; congr 1
        have hcast : ((k + d - 2 : ℕ) : ℝ) = (k : ℝ) + (d : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k + d), Nat.cast_add]; norm_num
        rw [hcast]; ring)
      (a := fun k ↦ lpPartial n (k - 3) fc)
      (fun k _ ↦ continuous_of_mem_smoothFunctions (lpPartial_mem_smoothFunctions n _ fc))
      hU_m (fun k _ z ↦ le_iSup (fun m ↦ ‖lpPartial n m fc z‖ₑ) _) g h
    have hc_le : (2 : ℝ) ^ (((d : ℝ) - 2) * s) ≤ (2 : ℝ) ^ (2 * s) := by
      have hd4 : (d : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hd)
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    refine hstep.trans <| (mul_le_mul' (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal hc_le) (hpar f)) (hq Jsg)) (hr' h)).trans_eq (by ring)
  exact (Finset.sum_le_sum hd_bound).trans_eq (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_cast; ring)

private theorem enorm_integral_bonyResonant_le (n : ℕ) (s : ℝ)
    {r r' p q : ℝ≥0∞} [hr : r.HolderConjugate r'] (hpq : p⁻¹ + q⁻¹ = r⁻¹)
    {C_blk C_q C_r' : ℝ≥0}
    (hblk : ∀ f : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ ⨆ j : ℕ, ‖lpBlock n j (f : Tor n → ℂ) z‖ₑ) p volume ≤
        C_blk * eLpNorm (f : Tor n → ℂ) p volume)
    (hq : ∀ u : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ (∑' k : ℕ, ‖besselWeightedBlock n (-s) k (u : Tor n → ℂ) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) q volume ≤ C_q * eLpNorm (u : Tor n → ℂ) q volume)
    (hr' : ∀ h : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ (∑' l : ℕ, ‖besselWeightedBlock n s l (h : Tor n → ℂ) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) r' volume ≤ C_r' * eLpNorm (h : Tor n → ℂ) r' volume)
    (M : ℕ) (f g h : smoothFunctions (Fin n)) :
    ‖∫ z, bonyResonant n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
        star ((besselPotentialSmooth n s h : Tor n → ℂ) z)‖ₑ ≤
      5 * ENNReal.ofReal ((2 : ℝ) ^ (4 * s)) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-s)))⁻¹ *
        C_blk * C_q * C_r' *
        eLpNorm (f : Tor n → ℂ) p volume *
        eLpNorm (besselPotentialSmooth n s g : Tor n → ℂ) q volume *
        eLpNorm (h : Tor n → ℂ) r' volume := by
  let fc : Tor n → ℂ := f; let gc : Tor n → ℂ := g; let hc : Tor n → ℂ := h
  let Jsg := besselPotentialSmooth n s g; let Jsh := besselPotentialSmooth n s h
  let Kd (d : ℕ) : Finset ℕ := (Finset.range (M + 1)).filter fun k ↦ 2 ≤ k + d ∧ k + d - 2 ≤ M
  have hres_eq (z : Tor n) : bonyResonant n M fc gc z =
      ∑ d ∈ Finset.range 5, ∑ k ∈ Kd d, lpBlock n (k + d - 2) fc z * lpBlock n k gc z := by
    rw [bonyResonant_def]
    have hinner (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
        ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ j ≤ k + 2 ∧ k ≤ j + 2),
          lpBlock n j fc z * lpBlock n k gc z =
        ∑ d ∈ (Finset.range 5).filter (fun d ↦ 2 ≤ k + d ∧ k + d - 2 ≤ M),
          lpBlock n (k + d - 2) fc z * lpBlock n k gc z := by
      refine Finset.sum_bij (fun j _ ↦ j + 2 - k) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_filter] at hj₁ hj₂; omega
      · intro d hd; refine ⟨k + d - 2, ?_, ?_⟩ <;>
          (simp only [Finset.mem_filter, Finset.mem_range] at hk hd ⊢; omega)
      · intro j hj; simp only [Finset.mem_filter] at hj; congr 3; omega
    rw [Finset.sum_congr rfl hinner]; simp_rw [Kd, Finset.sum_filter]; exact Finset.sum_comm
  have hterm_l (d : ℕ) (hd : d ∈ Finset.range 5) (k : ℕ) (hk : k ∈ Kd d) :
      ∫ z : Tor n, (lpBlock n (k + d - 2) fc z * lpBlock n k gc z) * star ((Jsh : Tor n → ℂ) z) =
        ∑ m ∈ (Finset.range (M + 5)).filter (fun m ↦ m ≤ k + 4),
          ∫ z : Tor n, (lpBlock n (k + d - 2) fc z * lpBlock n k gc z) *
            star ((besselPotentialSmooth n s ⟨lpBlock n (k + 4 - m) hc,
              lpBlock_mem_smoothFunctions n _ hc⟩ : Tor n → ℂ) z) := by
    have hd5 : d < 5 := Finset.mem_range.1 hd
    have hkM : k < M + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    let ujk : smoothFunctions (Fin n) :=
      ⟨lpBlock n (k + d - 2) fc * lpBlock n k gc,
        mul_mem_smoothFunctions (lpBlock_mem_smoothFunctions n _ fc)
          (lpBlock_mem_smoothFunctions n k gc)⟩
    have h1 := integral_mul_star_besselPotentialSmooth_eq_sum_lpBlock n s (k + 4) ujk h fun ξ hξ ↦
      mFourierCoeff_lpBlock_mul_lpBlock_eq_zero n (by omega : k + d - 2 ≤ k + 2) fc gc hξ.le
    simp only [ujk, Jsh, Pi.mul_apply] at h1 ⊢; rw [h1]
    refine Finset.sum_bij (fun l _ ↦ k + 4 - l) ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_range, Finset.mem_filter] at hl ⊢; omega
    · intro l₁ hl₁ l₂ hl₂ heq; simp only [Finset.mem_range] at hl₁ hl₂; omega
    · intro m hm; refine ⟨k + 4 - m, ?_, ?_⟩ <;>
        (simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega)
    · intro l hl; simp only [Finset.mem_range] at hl
      have hl_eq : k + 4 - (k + 4 - l) = l := by omega
      simp only [hl_eq, hc]
  have hrew : ∫ z : Tor n, bonyResonant n M fc gc z * star ((Jsh : Tor n → ℂ) z) =
      ∑ d ∈ Finset.range 5, ∑ m ∈ Finset.range (M + 5),
        ∑ k ∈ (Kd d).filter (fun k ↦ m ≤ k + 4),
          ∫ z : Tor n, (lpBlock n (k + d - 2) fc z * lpBlock n k gc z) *
            star ((besselPotentialSmooth n s ⟨lpBlock n (k + 4 - m) hc,
              lpBlock_mem_smoothFunctions n _ hc⟩ : Tor n → ℂ) z) := by
    have hcont_blk (d k : ℕ) : Continuous fun z : Tor n ↦
        lpBlock n (k + d - 2) fc z * lpBlock n k gc z * star ((Jsh : Tor n → ℂ) z) :=
      ((continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n _ fc)).mul
        (continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n k gc))).mul
        (continuous_star.comp (continuous_of_mem_smoothFunctions Jsh.property))
    rw [integral_congr_ae (.of_forall fun z ↦ by rw [hres_eq z, Finset.sum_mul]),
      integral_sum_torus (Finset.range 5) (f := fun d z ↦
          (∑ k ∈ Kd d, lpBlock n (k + d - 2) fc z * lpBlock n k gc z) * star ((Jsh : Tor n → ℂ) z))
        fun d _ ↦ (continuous_sum_torus _ fun k _ ↦
          (continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n _ fc)).mul
            (continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n k gc))).mul
          (continuous_star.comp (continuous_of_mem_smoothFunctions Jsh.property))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [integral_sum_torus (Kd d) (f := fun k z ↦
          lpBlock n (k + d - 2) fc z * lpBlock n k gc z * star ((Jsh : Tor n → ℂ) z))
        fun k _ ↦ hcont_blk d k,
      Finset.sum_congr rfl (hterm_l d hd)]
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hrew]; refine (eNorm_sum_le _ _).trans ?_
  have hU_m : AEStronglyMeasurable (fun z ↦ ⨆ j : ℕ, ‖lpBlock n j fc z‖ₑ) volume :=
    (Measurable.iSup fun j ↦ (continuous_of_mem_smoothFunctions
      (lpBlock_mem_smoothFunctions n j fc)).eNorm.measurable).aestronglyMeasurable
  have hdm_bound (d m : ℕ) :
      ‖∑ k ∈ (Kd d).filter (fun k ↦ m ≤ k + 4),
          ∫ z : Tor n, (lpBlock n (k + d - 2) fc z * lpBlock n k gc z) *
            star ((besselPotentialSmooth n s ⟨lpBlock n (k + 4 - m) hc,
              lpBlock_mem_smoothFunctions n _ hc⟩ : Tor n → ℂ) z)‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (4 * s)) * (ENNReal.ofReal ((2 : ℝ) ^ (-s))) ^ m *
          C_blk * C_q * C_r' *
          eLpNorm fc p volume * eLpNorm (Jsg : Tor n → ℂ) q volume * eLpNorm hc r' volume := by
    have hstep := enorm_sum_weightedBlock_integral_le n s (r' := r') hpq
      (S := (Kd d).filter (fun k ↦ m ≤ k + 4)) (φ := fun k ↦ k + 4 - m)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.coe_filter, mem_ofPred_eq] at hk₁ hk₂; dsimp only at heq; omega)
      (c := (2 : ℝ) ^ (4 * s) * ((2 : ℝ) ^ (-s)) ^ m) (by positivity)
      (fun k hk ↦ by
        have hm_le : m ≤ k + 4 := (Finset.mem_filter.1 hk).2
        rw [← Real.rpow_add two_pos, show (2 : ℝ) ^ (4 * s) * ((2 : ℝ) ^ (-s)) ^ m =
          (2 : ℝ) ^ (4 * s + (-(m : ℝ) * s)) by
            rw [Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) m,
              ← Real.rpow_mul two_pos.le]; congr 2; ring]
        congr 1
        have hcast : ((k + 4 - m : ℕ) : ℝ) = (k : ℝ) + 4 - (m : ℝ) := by
          rw [Nat.cast_sub hm_le, Nat.cast_add]; norm_num
        rw [hcast]; ring)
      (a := fun k ↦ lpBlock n (k + d - 2) fc)
      (fun k _ ↦ continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n _ fc))
      hU_m (fun k _ z ↦ le_iSup (fun j ↦ ‖lpBlock n j fc z‖ₑ) _) g h
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at hstep
    refine hstep.trans <| (mul_le_mul' (mul_le_mul' (mul_le_mul_right (hblk f) _)
      (hq Jsg)) (hr' h)).trans_eq (by ring)
  have hd_sum (d : ℕ) (_hd : d ∈ Finset.range 5) :
      ‖∑ m ∈ Finset.range (M + 5), ∑ k ∈ (Kd d).filter (fun k ↦ m ≤ k + 4),
          ∫ z : Tor n, (lpBlock n (k + d - 2) fc z * lpBlock n k gc z) *
            star ((besselPotentialSmooth n s ⟨lpBlock n (k + 4 - m) hc,
              lpBlock_mem_smoothFunctions n _ hc⟩ : Tor n → ℂ) z)‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (4 * s)) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-s)))⁻¹ *
          C_blk * C_q * C_r' *
          eLpNorm fc p volume * eLpNorm (Jsg : Tor n → ℂ) q volume * eLpNorm hc r' volume := by
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ hdm_bound d m).trans ?_)
    set R := ENNReal.ofReal ((2 : ℝ) ^ (4 * s)) * C_blk * C_q * C_r' *
      eLpNorm fc p volume * eLpNorm (Jsg : Tor n → ℂ) q volume * eLpNorm hc r' volume
    have hfac : ∑ m ∈ Finset.range (M + 5),
        ENNReal.ofReal ((2 : ℝ) ^ (4 * s)) * (ENNReal.ofReal ((2 : ℝ) ^ (-s))) ^ m *
          C_blk * C_q * C_r' *
          eLpNorm fc p volume * eLpNorm (Jsg : Tor n → ℂ) q volume * eLpNorm hc r' volume =
        (∑ m ∈ Finset.range (M + 5), (ENNReal.ofReal ((2 : ℝ) ^ (-s))) ^ m) * R := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by dsimp only [R]; ring
    rw [hfac]
    have hgeom : ∑ m ∈ Finset.range (M + 5), (ENNReal.ofReal ((2 : ℝ) ^ (-s))) ^ m ≤
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (-s)))⁻¹ :=
      (sum_le_tsum _).trans_eq (ENNReal.tsum_geometric _)
    exact (mul_le_mul_left hgeom R).trans_eq (by dsimp only [R]; ring)
  exact (Finset.sum_le_sum hd_sum).trans_eq (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_cast; ring)

private theorem tendsto_integral_lpPartial_mul_lpPartial_star (n : ℕ) (s : ℝ)
    (f g h : smoothFunctions (Fin n)) :
    Tendsto (fun M : ℕ ↦ ∫ z : Tor n,
        (lpPartial n M (f : Tor n → ℂ) z * lpPartial n M (g : Tor n → ℂ) z) *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z))
      atTop (𝓝 (∫ z : Tor n,
        ((f : Tor n → ℂ) z * (g : Tor n → ℂ) z) *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z))) := by
  let fc : Tor n → ℂ := f; let gc : Tor n → ℂ := g
  let Jsh : Tor n → ℂ := besselPotentialSmooth n s h
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_mem_smoothFunctions f.property).continuousOn
  obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_mem_smoothFunctions g.property).continuousOn
  obtain ⟨Bh, hBh⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_mem_smoothFunctions (besselPotentialSmooth n s h).property).continuousOn
  set Mf := max Bf 0; set Mg := max Bg 0; set Mh := max Bh 0
  rw [Metric.tendsto_atTop]; intro ε hε
  set D : ℝ := (Mg + 1 + Mf) * Mh + 1; have hD : 0 < D := by positivity
  set δ : ℝ := min 1 (ε / (2 * D)); have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformly_iff.1
    (tendsto_lpPartial_smooth n f)) δ hδ)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformly_iff.1
    (tendsto_lpPartial_smooth n g)) δ hδ)
  refine ⟨max N₁ N₂, fun M hM ↦ ?_⟩
  have hfM := hN₁ M (le_of_max_le_left hM); have hgM := hN₂ M (le_of_max_le_right hM)
  have hInt1 : Integrable (fun z : Tor n ↦
      (lpPartial n M fc z * lpPartial n M gc z) * star (Jsh z)) volume :=
    integrable_of_cont <|
      ((continuous_of_mem_smoothFunctions (lpPartial_mem_smoothFunctions n M fc)).mul
        (continuous_of_mem_smoothFunctions (lpPartial_mem_smoothFunctions n M gc))).mul
        (continuous_star.comp (continuous_of_mem_smoothFunctions
            (besselPotentialSmooth n s h).property))
  have hInt2 : Integrable (fun z : Tor n ↦ (fc z * gc z) * star (Jsh z)) volume :=
    integrable_of_cont <|
      ((continuous_of_mem_smoothFunctions f.property).mul
          (continuous_of_mem_smoothFunctions g.property)).mul
        (continuous_star.comp (continuous_of_mem_smoothFunctions
            (besselPotentialSmooth n s h).property))
  rw [dist_eq_norm, ← integral_sub hInt1 hInt2]
  have hpt (z : Tor n) :
      ‖(lpPartial n M fc z * lpPartial n M gc z) * star (Jsh z) - (fc z * gc z) * star (Jsh z)‖ ≤
        ε / 2 := by
    have hdf : ‖lpPartial n M fc z - fc z‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hfM z
    have hdg : ‖lpPartial n M gc z - gc z‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hgM z
    have hgM_le : ‖lpPartial n M gc z‖ ≤ Mg + 1 := by
      have htri := norm_sub_norm_le (lpPartial n M gc z) (gc z)
      have hgz : ‖gc z‖ ≤ Mg := (hBg z (mem_univ _)).trans (le_max_left _ _)
      linarith [min_le_left (1 : ℝ) (ε / (2 * D))]
    have hfz : ‖fc z‖ ≤ Mf := (hBf z (mem_univ _)).trans (le_max_left _ _)
    have hhz : ‖Jsh z‖ ≤ Mh := (hBh z (mem_univ _)).trans (le_max_left _ _)
    have hmul : ‖lpPartial n M fc z * lpPartial n M gc z - fc z * gc z‖ ≤ (Mg + 1 + Mf) * δ := by
      rw [show lpPartial n M fc z * lpPartial n M gc z - fc z * gc z =
          (lpPartial n M fc z - fc z) * lpPartial n M gc z +
            fc z * (lpPartial n M gc z - gc z) by ring]
      calc ‖(lpPartial n M fc z - fc z) * lpPartial n M gc z +
              fc z * (lpPartial n M gc z - gc z)‖
          ≤ ‖lpPartial n M fc z - fc z‖ * ‖lpPartial n M gc z‖ +
              ‖fc z‖ * ‖lpPartial n M gc z - gc z‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
        _ ≤ δ * (Mg + 1) + Mf * δ := by gcongr
        _ = (Mg + 1 + Mf) * δ := by ring
    rw [← sub_mul, norm_mul, norm_star]
    calc ‖lpPartial n M fc z * lpPartial n M gc z - fc z * gc z‖ * ‖Jsh z‖
        ≤ ((Mg + 1 + Mf) * δ) * Mh := by gcongr
      _ = ((Mg + 1 + Mf) * Mh) * δ := by ring
      _ ≤ D * (ε / (2 * D)) :=
          mul_le_mul (by dsimp only [D]; linarith) (min_le_right _ _) hδ.le (by positivity)
      _ = ε / 2 := by field_simp [hD.ne']
  calc ‖∫ z : Tor n, ((lpPartial n M fc z * lpPartial n M gc z) * star (Jsh z) -
          (fc z * gc z) * star (Jsh z))‖
      ≤ ∫ z : Tor n, ‖(lpPartial n M fc z * lpPartial n M gc z) * star (Jsh z) -
          (fc z * gc z) * star (Jsh z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _z : Tor n, ε / 2 := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (.of_forall hpt)
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

/-- **Periodic Kato–Ponce (fractional Leibniz) inequality.** For any dimension `n : ℕ`, regularity
`s ≥ 0`, and exponents `1 < r < ∞`, `1 < p₁, q₂ ≤ ∞`, `1 < q₁, p₂ < ∞` with
`p₁⁻¹ + q₁⁻¹ = p₂⁻¹ + q₂⁻¹ = r⁻¹`, there exists `C : ℝ≥0` such that every pair of smooth periodic
functions `f, g` satisfies
`‖J^s_per (f g)‖_{L^r} ≤ C (‖f‖_{L^{p₁}} ‖J^s_per g‖_{L^{q₁}} + ‖J^s_per f‖_{L^{p₂}} ‖g‖_{L^{q₂}})`.
-/
theorem katoPonce_periodic (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {r p₁ q₁ p₂ q₂ : ℝ≥0∞} (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (hp₁ : 1 < p₁) (hq₁1 : 1 < q₁) (hq₁_top : q₁ ≠ ⊤)
    (hp₂1 : 1 < p₂) (hp₂_top : p₂ ≠ ⊤) (hq₂ : 1 < q₂)
    (h1 : p₁⁻¹ + q₁⁻¹ = r⁻¹) (h2 : p₂⁻¹ + q₂⁻¹ = r⁻¹) :
    ∃ C : ℝ≥0, ∀ f g : smoothFunctions (Fin n),
      eLpNorm (besselPotentialSmooth n s (smoothMul f g) : UnitAddTorus (Fin n) → ℂ) r volume ≤
        C * (eLpNorm (f : UnitAddTorus (Fin n) → ℂ) p₁ volume *
              eLpNorm (besselPotentialSmooth n s g : UnitAddTorus (Fin n) → ℂ) q₁ volume +
            eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p₂ volume *
              eLpNorm (g : UnitAddTorus (Fin n) → ℂ) q₂ volume) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · refine ⟨1, fun f g ↦ ?_⟩
    simp only [besselPotentialSmooth_zero, LinearMap.id_apply, coe_smoothMul, ENNReal.coe_one,
      one_mul]
    have : ENNReal.HolderTriple p₁ q₁ r := by simpa [h1] using ENNReal.HolderTriple.of p₁ q₁
    have hmul : eLpNorm (fun z ↦ (f : Tor n → ℂ) z * (g : Tor n → ℂ) z) r volume ≤
        eLpNorm (f : Tor n → ℂ) p₁ volume * eLpNorm (g : Tor n → ℂ) q₁ volume := by
      simpa only [one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ := volume)
        (p := p₁) (q := q₁) (r := r) (· * ·) 1 (fun ha hb ↦ ha.mul hb)
        (continuous_of_mem_smoothFunctions f.property).aestronglyMeasurable
        (continuous_of_mem_smoothFunctions g.property).aestronglyMeasurable
        (.of_forall fun _ ↦ by simp [eNorm_mul])
    exact hmul.trans le_self_add
  set r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hr : r.HolderConjugate r' := ENNReal.HolderConjugate.inv_one_sub_inv' hr1.le
  obtain ⟨hr'1, hr'_top, _⟩ := holderConjugate_gt_one_ne_top hr1 hr_top hr
  obtain ⟨C_par₁, hpar₁⟩ := exists_eLpNorm_iSup_lpPartial_le n hp₁
  obtain ⟨C_par₂, hpar₂⟩ := exists_eLpNorm_iSup_lpPartial_le n hq₂
  obtain ⟨C_blk₁, hblk₁⟩ := exists_eLpNorm_iSup_lpBlock_le n hp₁
  obtain ⟨C_q₁, hq₁⟩ := exists_eLpNorm_weighted_lpSquare_le n (-s) hq₁1 hq₁_top
  obtain ⟨C_p₂, hp₂⟩ := exists_eLpNorm_weighted_lpSquare_le n (-s) hp₂1 hp₂_top
  obtain ⟨C_r', hr'⟩ := exists_eLpNorm_weighted_lpSquare_le n s hr'1 hr'_top
  have hgeom_ne_top : (1 - ENNReal.ofReal ((2 : ℝ) ^ (-s)))⁻¹ ≠ ⊤ := by
    refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hs_pos))
  set K₁ : ℝ≥0∞ := 5 * ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * C_par₁ * C_q₁ * C_r'
  set K₂ : ℝ≥0∞ := 5 * ENNReal.ofReal ((2 : ℝ) ^ (2 * s)) * C_par₂ * C_p₂ * C_r'
  set K₃ : ℝ≥0∞ := 5 * ENNReal.ofReal ((2 : ℝ) ^ (4 * s)) *
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-s)))⁻¹ * C_blk₁ * C_q₁ * C_r'
  set K : ℝ≥0∞ := max (K₁ + K₃) K₂
  have hK_top : K ≠ ⊤ := by
    have h3_top : K₃ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        hgeom_ne_top) ENNReal.coe_ne_top) ENNReal.coe_ne_top) ENNReal.coe_ne_top
    exact max_ne_top (ENNReal.add_ne_top.2 ⟨by dsimp only [K₁]; finiteness, h3_top⟩)
      (by dsimp only [K₂]; finiteness)
  refine ⟨K.toNNReal, fun f g ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK_top]
  refine eLpNorm_le_of_forall_integral_mul_star_le n (r' := r')
    (continuous_of_mem_smoothFunctions (besselPotentialSmooth n s (smoothMul f g)).property)
    hr1 hr_top fun h ↦ ?_
  rw [integral_besselPotentialSmooth_mul_star n s (smoothMul f g) h]
  set RHS : ℝ≥0∞ :=
    eLpNorm (f : Tor n → ℂ) p₁ volume *
      eLpNorm (besselPotentialSmooth n s g : Tor n → ℂ) q₁ volume +
    eLpNorm (besselPotentialSmooth n s f : Tor n → ℂ) p₂ volume *
      eLpNorm (g : Tor n → ℂ) q₂ volume
  have hM_le (M : ℕ) :
      ‖∫ z : Tor n, (lpPartial n M (f : Tor n → ℂ) z * lpPartial n M (g : Tor n → ℂ) z) *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)‖ₑ ≤
        K * RHS * eLpNorm (h : Tor n → ℂ) r' volume := by
    have hbony := congrFun (lpPartial_mul_lpPartial_eq_bony n M (f : Tor n → ℂ) (g : Tor n → ℂ))
    have hInt_lh (u v : Tor n → ℂ) : Integrable (fun z : Tor n ↦
        bonyLowHigh n M u v z * star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) volume :=
      integrable_of_cont <| (continuous_sum_torus _ fun k _ ↦
        (continuous_of_mem_smoothFunctions (lpPartial_mem_smoothFunctions n _ u)).mul
          (continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n k v))).mul
        (continuous_star.comp (continuous_of_mem_smoothFunctions
            (besselPotentialSmooth n s h).property))
    have hInt_res : Integrable (fun z : Tor n ↦
        bonyResonant n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) volume :=
      integrable_of_cont <| (continuous_sum_torus _ fun k _ ↦
        continuous_sum_torus _ fun j _ ↦
          (continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n j _)).mul
            (continuous_of_mem_smoothFunctions (lpBlock_mem_smoothFunctions n k _))).mul
        (continuous_star.comp (continuous_of_mem_smoothFunctions
            (besselPotentialSmooth n s h).property))
    have hInt_lh2 : Integrable (fun z : Tor n ↦
        bonyLowHigh n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z) +
        bonyLowHigh n M (g : Tor n → ℂ) (f : Tor n → ℂ) z *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) volume :=
      (hInt_lh _ _).add (hInt_lh _ _)
    have hsplit : ∫ z : Tor n, (lpPartial n M (f : Tor n → ℂ) z * lpPartial n M (g : Tor n → ℂ) z) *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z) =
        (∫ z, bonyLowHigh n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) +
        (∫ z, bonyLowHigh n M (g : Tor n → ℂ) (f : Tor n → ℂ) z *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) +
        (∫ z, bonyResonant n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) := by
      rw [integral_congr_ae (.of_forall fun z ↦ by
          have := hbony z; simp only [Pi.mul_apply, Pi.add_apply] at this
          rw [this, add_mul, add_mul]),
        integral_add hInt_lh2 hInt_res, integral_add (hInt_lh _ _) (hInt_lh _ _)]
    rw [hsplit]
    have hT1 := enorm_integral_bonyLowHigh_le n hs_pos.le h1 hpar₁ hq₁ hr' M f g h
    have hT2 := enorm_integral_bonyLowHigh_le n hs_pos.le (add_comm p₂⁻¹ q₂⁻¹ ▸ h2)
      hpar₂ hp₂ hr' M g f h
    have hT3 := enorm_integral_bonyResonant_le n s h1 hblk₁ hq₁ hr' M f g h
    set A₁ := eLpNorm (f : Tor n → ℂ) p₁ volume *
      eLpNorm (besselPotentialSmooth n s g : Tor n → ℂ) q₁ volume
    set A₂ := eLpNorm (besselPotentialSmooth n s f : Tor n → ℂ) p₂ volume *
      eLpNorm (g : Tor n → ℂ) q₂ volume
    set H := eLpNorm (h : Tor n → ℂ) r' volume
    calc ‖(∫ z, bonyLowHigh n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
              star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) +
            (∫ z, bonyLowHigh n M (g : Tor n → ℂ) (f : Tor n → ℂ) z *
              star ((besselPotentialSmooth n s h : Tor n → ℂ) z)) +
            (∫ z, bonyResonant n M (f : Tor n → ℂ) (g : Tor n → ℂ) z *
              star ((besselPotentialSmooth n s h : Tor n → ℂ) z))‖ₑ
        ≤ K₁ * A₁ * H + K₂ * A₂ * H + K₃ * A₁ * H := by
          refine (eNorm_add_le _ _).trans
            (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · simpa only [K₁, A₁, H, mul_assoc] using hT1
          · simpa only [K₂, A₂, H, mul_assoc,
              mul_comm (eLpNorm (g : Tor n → ℂ) q₂ volume)] using hT2
          · simpa only [K₃, A₁, H, mul_assoc] using hT3
      _ = ((K₁ + K₃) * A₁ + K₂ * A₂) * H := by ring
      _ ≤ (K * A₁ + K * A₂) * H := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = K * RHS * H := by dsimp only [RHS, A₁, A₂]; ring
  have hlim : Tendsto (fun M : ℕ ↦ ‖∫ z : Tor n,
        (lpPartial n M (f : Tor n → ℂ) z * lpPartial n M (g : Tor n → ℂ) z) *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)‖ₑ)
      atTop (𝓝 ‖∫ z : Tor n, ((smoothMul f g : Tor n → ℂ) z) *
          star ((besselPotentialSmooth n s h : Tor n → ℂ) z)‖ₑ) :=
    (continuous_eNorm.tendsto _).comp (tendsto_integral_lpPartial_mul_lpPartial_star n s f g h)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hM_le)

/-! ### 6. Periodic Strichartz–Runst–Sickel Multiplicative Inequality -/

/-- **Periodic Strichartz–Runst–Sickel multiplicative inequality.** For any dimension `n : ℕ`,
orders `0 ≤ t ≤ s`, and finite exponents `1 < p, q < ∞` satisfying the supercritical condition
`s > n / p` and either `p ≤ q` with `t - n / q ≤ s - n / p` or `q ≤ p`, there exists `C : ℝ≥0`
such that `‖J^t_per (f g)‖_{L^q} ≤ C ‖J^s_per f‖_{L^p} ‖J^t_per g‖_{L^q}` for all smooth `f, g`. -/
theorem strichartzRunstSickel_periodic (n : ℕ) {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hs : (n : ℝ) / p.toReal < s)
    (hcond : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q ≤ p) :
    ∃ C : ℝ≥0, ∀ f g : smoothFunctions (Fin n),
      eLpNorm (besselPotentialSmooth n t (smoothMul f g) : UnitAddTorus (Fin n) → ℂ) q volume ≤
        C * eLpNorm (besselPotentialSmooth n s f : UnitAddTorus (Fin n) → ℂ) p volume *
          eLpNorm (besselPotentialSmooth n t g : UnitAddTorus (Fin n) → ℂ) q volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun f g ↦ ?_⟩
    have hid (r : ℝ) : besselPotentialSmooth 0 r = LinearMap.id := by
      ext u : 1; apply Subtype.ext
      refine smooth_eq_of_mFourierCoeff_eq (besselPotentialSmooth 0 r u).property u.property
        fun k ↦ by simp [besselFreqSq_def]
    have hconst (u : smoothFunctions (Fin 0)) {e : ℝ≥0∞} (he : e ≠ 0) :
        eLpNorm (u : Tor 0 → ℂ) e volume = ‖(u : Tor 0 → ℂ) 0‖ₑ := by
      rw [show (u : Tor 0 → ℂ) = fun _ ↦ (u : Tor 0 → ℂ) 0 from
          funext fun z ↦ congrArg (u : Tor 0 → ℂ) (Subsingleton.elim z 0),
        eLpNorm_const _ he (NeZero.ne volume), measure_univ, ENNReal.one_rpow, mul_one]
    rw [hid t, hid s, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
      hconst _ (zero_lt_one.trans hq1).ne', hconst _ (zero_lt_one.trans hp1).ne',
      hconst _ (zero_lt_one.trans hq1).ne', ENNReal.coe_one, one_mul, coe_smoothMul, Pi.mul_apply,
      eNorm_mul]
  rcases ht.eq_or_lt with rfl | ht_pos
  · obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_top_le_besselPotentialSmooth n hp1 hp_top hs
    refine ⟨C₁, fun f g ↦ ?_⟩
    simp only [besselPotentialSmooth_zero, LinearMap.id_apply, coe_smoothMul]
    have : ENNReal.HolderTriple ⊤ q q := by
      simpa [ENNReal.inv_top] using ENNReal.HolderTriple.of ⊤ q
    have hmul : eLpNorm (fun z ↦ (f : Tor n → ℂ) z * (g : Tor n → ℂ) z) q volume ≤
        eLpNorm (f : Tor n → ℂ) ⊤ volume * eLpNorm (g : Tor n → ℂ) q volume := by
      simpa only [one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ := volume)
        (p := ⊤) (q := q) (r := q) (· * ·) 1 (fun ha hb ↦ ha.mul hb)
        (continuous_of_mem_smoothFunctions f.property).aestronglyMeasurable
        (continuous_of_mem_smoothFunctions g.property).aestronglyMeasurable
        (.of_forall fun _ ↦ by simp [eNorm_mul])
    exact hmul.trans (mul_le_mul_left (hC₁ f) _)
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_top_le_besselPotentialSmooth n hp1 hp_top hs
  by_cases htq : (n : ℝ) / q.toReal < t
  · obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_besselPotentialSmooth_le_of_embedding n hp1 hp_top hq1 hq_top
      (hcond.imp id fun hqp ↦ ⟨hqp, hts⟩)
    obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_top_le_besselPotentialSmooth n hq1 hq_top htq
    obtain ⟨C_kp, hkp⟩ := katoPonce_periodic n ht_pos.le hq1 hq_top (p₁ := ⊤) (q₁ := q) (p₂ := q)
      (q₂ := ⊤) ENNReal.one_lt_top hq1 hq_top hq1 hq_top ENNReal.one_lt_top (by simp) (by simp)
    refine ⟨C_kp * (C₁ + C₂ * C₃), fun f g ↦ ?_⟩
    calc eLpNorm (besselPotentialSmooth n t (smoothMul f g) : Tor n → ℂ) q volume
        ≤ C_kp * (eLpNorm (f : Tor n → ℂ) ⊤ volume *
            eLpNorm (besselPotentialSmooth n t g : Tor n → ℂ) q volume +
          eLpNorm (besselPotentialSmooth n t f : Tor n → ℂ) q volume *
            eLpNorm (g : Tor n → ℂ) ⊤ volume) := hkp f g
      _ ≤ C_kp * ((C₁ * eLpNorm (besselPotentialSmooth n s f : Tor n → ℂ) p volume) *
            eLpNorm (besselPotentialSmooth n t g : Tor n → ℂ) q volume +
          (C₂ * eLpNorm (besselPotentialSmooth n s f : Tor n → ℂ) p volume) *
            (C₃ * eLpNorm (besselPotentialSmooth n t g : Tor n → ℂ) q volume)) := by
          gcongr
          · exact hC₁ f
          · exact hC₂ f
          · exact hC₃ g
      _ = _ := by push_cast; ring
  · push Not at htq
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hp_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
    have hq_r : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
    have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_r
    have hq_pos : 0 < q.toReal := zero_lt_one.trans hq_r
    set L : ℝ := max 0 (1 / p.toReal - (s - t) / n)
    set U : ℝ := min (1 / q.toReal) (t / n)
    have hLU : L < U := by
      refine max_lt (lt_min (by positivity) (by positivity)) (lt_min ?_ ?_)
      · have h1 : 1 / p.toReal - (s - t) / n =
            1 / q.toReal + ((t - (n : ℝ) / q.toReal) - (s - (n : ℝ) / p.toReal)) / n := by
          field_simp [hn_pos.ne', hp_pos.ne', hq_pos.ne']; ring
        rw [h1]; linarith [div_neg_of_neg_of_pos
          (by linarith : (t - (n : ℝ) / q.toReal) - (s - (n : ℝ) / p.toReal) < 0) hn_pos]
      · have h1 : 1 / p.toReal - (s - t) / n = t / n - (s - (n : ℝ) / p.toReal) / n := by
          field_simp [hn_pos.ne', hp_pos.ne']; ring
        rw [h1]; linarith [div_pos (by linarith : 0 < s - (n : ℝ) / p.toReal) hn_pos]
    set θ : ℝ := (L + U) / 2
    have hLθ : L < θ := by dsimp only [θ]; linarith
    have hθU : θ < U := by dsimp only [θ]; linarith
    have hθ_pos : 0 < θ := (le_max_left 0 _).trans_lt hLθ
    have hθ_lt_q : θ < 1 / q.toReal := hθU.trans_le (min_le_left _ _)
    have hq_inv_lt : 1 / q.toReal < 1 := by rw [div_lt_one hq_pos]; exact hq_r
    have hrem_pos : 0 < 1 / q.toReal - θ := sub_pos.2 hθ_lt_q
    set p₂ : ℝ≥0∞ := ENNReal.ofReal θ⁻¹
    set q₂ : ℝ≥0∞ := ENNReal.ofReal (1 / q.toReal - θ)⁻¹
    have hp₂_1 : 1 < p₂ := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hθ_pos)).2
        ((one_lt_inv₀ hθ_pos).2 (hθ_lt_q.trans hq_inv_lt))
    have hq₂_1 : 1 < q₂ := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hrem_pos)).2
        ((one_lt_inv₀ hrem_pos).2 (by linarith))
    have hinv_eq : p₂⁻¹ + q₂⁻¹ = q⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (inv_pos.2 hθ_pos), inv_inv,
        ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hrem_pos), inv_inv,
        ← ENNReal.ofReal_add hθ_pos.le hrem_pos.le, add_sub_cancel,
        one_div, ENNReal.ofReal_inv_of_pos hq_pos, ENNReal.ofReal_toReal hq_top]
    have hemb1 : (p ≤ p₂ ∧ t - (n : ℝ) / p₂.toReal ≤ s - (n : ℝ) / p.toReal) ∨
        (p₂ ≤ p ∧ t ≤ s) := by
      rcases le_total p p₂ with hpp₂ | hp₂p
      · refine Or.inl ⟨hpp₂, ?_⟩
        rw [ENNReal.toReal_ofReal (inv_nonneg.2 hθ_pos.le), div_inv_eq_mul]
        have h2 := mul_le_mul_of_nonneg_left ((le_max_right 0 _).trans hLθ.le) hn_pos.le
        have h3 : (n : ℝ) * (1 / p.toReal - (s - t) / n) = (n : ℝ) / p.toReal - (s - t) := by
          field_simp [hn_pos.ne', hp_pos.ne']
        linarith
      · exact Or.inr ⟨hp₂p, hts⟩
    have hemb2 : (q ≤ q₂ ∧ 0 - (n : ℝ) / q₂.toReal ≤ t - (n : ℝ) / q.toReal) ∨
        (q₂ ≤ q ∧ (0 : ℝ) ≤ t) := by
      refine Or.inl ⟨?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal hq_top]
        exact ENNReal.ofReal_le_ofReal (by rw [le_inv_comm₀ hq_pos hrem_pos, ← one_div]; linarith)
      · rw [ENNReal.toReal_ofReal (inv_nonneg.2 hrem_pos.le), div_inv_eq_mul]
        have h2 := mul_le_mul_of_nonneg_left (hθU.le.trans (min_le_right _ _)) hn_pos.le
        rw [mul_div_cancel₀ _ hn_pos.ne'] at h2
        have h3 : (n : ℝ) * (1 / q.toReal - θ) = (n : ℝ) / q.toReal - (n : ℝ) * θ := by ring
        linarith
    obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_besselPotentialSmooth_le_of_embedding n hp1 hp_top hp₂_1
      ENNReal.ofReal_ne_top hemb1
    obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_besselPotentialSmooth_le_of_embedding n hq1 hq_top hq₂_1
      ENNReal.ofReal_ne_top hemb2
    obtain ⟨C_kp, hkp⟩ := katoPonce_periodic n ht_pos.le hq1 hq_top (p₁ := ⊤) (q₁ := q)
      (p₂ := p₂) (q₂ := q₂) ENNReal.one_lt_top hq1 hq_top hp₂_1 ENNReal.ofReal_ne_top hq₂_1
      (by simp) hinv_eq
    refine ⟨C_kp * (C₁ + C₂ * C₃), fun f g ↦ ?_⟩
    have hC₃' : eLpNorm (g : Tor n → ℂ) q₂ volume ≤
        C₃ * eLpNorm (besselPotentialSmooth n t g : Tor n → ℂ) q volume := by
      simpa only [besselPotentialSmooth_zero, LinearMap.id_apply] using hC₃ g
    calc eLpNorm (besselPotentialSmooth n t (smoothMul f g) : Tor n → ℂ) q volume
        ≤ C_kp * (eLpNorm (f : Tor n → ℂ) ⊤ volume *
            eLpNorm (besselPotentialSmooth n t g : Tor n → ℂ) q volume +
          eLpNorm (besselPotentialSmooth n t f : Tor n → ℂ) p₂ volume *
            eLpNorm (g : Tor n → ℂ) q₂ volume) := hkp f g
      _ ≤ C_kp * ((C₁ * eLpNorm (besselPotentialSmooth n s f : Tor n → ℂ) p volume) *
            eLpNorm (besselPotentialSmooth n t g : Tor n → ℂ) q volume +
          (C₂ * eLpNorm (besselPotentialSmooth n s f : Tor n → ℂ) p volume) *
            (C₃ * eLpNorm (besselPotentialSmooth n t g : Tor n → ℂ) q volume)) := by
          gcongr
          · exact hC₁ f
          · exact hC₂ f
      _ = _ := by push_cast; ring

/-! ### 7. Concrete Non-Vacuity Witnesses -/

/-- Exact `L^r` norm of `J^s_per` applied to the product of two Fourier characters. -/
theorem eLpNorm_besselPotentialSmooth_smoothMul_mFourierSmooth (n : ℕ) (s : ℝ)
    (k m : Fin n → ℤ) {r : ℝ≥0∞} (hr : r ≠ 0) :
    eLpNorm (besselPotentialSmooth n s (smoothMul (mFourierSmooth k) (mFourierSmooth m)) :
        UnitAddTorus (Fin n) → ℂ) r volume =
      ENNReal.ofReal ((1 + besselFreqSq (k + m)) ^ (s / 2)) := by
  rw [smoothMul_mFourierSmooth, eLpNorm_besselPotentialSmooth_mFourierSmooth n s (k + m) hr]

/-- Non-vacuity witness for `katoPonce_periodic` on `UnitAddTorus (Fin 1)` at `s = 1`, `r = 2`,
evaluated on explicit Fourier characters `e_k` and `e_m`. -/
theorem katoPonce_periodic_one_two_witness :
    ∃ C : ℝ≥0, ∀ k m : ℤ,
      0 < ENNReal.ofReal (Real.sqrt (1 + ((k + m : ℤ) : ℝ) ^ 2)) ∧
      ENNReal.ofReal (Real.sqrt (1 + ((k + m : ℤ) : ℝ) ^ 2)) ≤
        C * (ENNReal.ofReal (Real.sqrt (1 + (m : ℝ) ^ 2)) +
          ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2))) := by
  obtain ⟨C, hC⟩ := katoPonce_periodic 1 (s := 1) zero_le_one (r := 2) (p₁ := ⊤) (q₁ := 2)
    (p₂ := 2) (q₂ := ⊤) ENNReal.one_lt_two ENNReal.ofNat_ne_top ENNReal.one_lt_top
    ENNReal.one_lt_two ENNReal.ofNat_ne_top ENNReal.one_lt_two ENNReal.ofNat_ne_top
    ENNReal.one_lt_top (by simp) (by simp)
  refine ⟨C, fun k m ↦ ⟨ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by positivity)), ?_⟩⟩
  have hk := hC (mFourierSmooth (fun _ : Fin 1 ↦ k)) (mFourierSmooth (fun _ : Fin 1 ↦ m))
  have hnorm (a : ℤ) : eLpNorm (besselPotentialSmooth 1 1 (mFourierSmooth fun _ : Fin 1 ↦ a) :
      Tor 1 → ℂ) 2 volume = ENNReal.ofReal (Real.sqrt (1 + (a : ℝ) ^ 2)) := by
    rw [eLpNorm_besselPotentialSmooth_mFourierSmooth 1 1 _ two_ne_zero, besselFreqSq_def]
    simp [Real.sqrt_eq_rpow]
  have htop (a : ℤ) : eLpNorm (mFourierSmooth (fun _ : Fin 1 ↦ a) : Tor 1 → ℂ) ⊤ volume = 1 := by
    simpa [besselPotentialSmooth_zero] using
      eLpNorm_besselPotentialSmooth_mFourierSmooth 1 0 (fun _ : Fin 1 ↦ a) ENNReal.top_ne_zero
  rw [smoothMul_mFourierSmooth, show (fun _ : Fin 1 ↦ k) + (fun _ : Fin 1 ↦ m) =
      (fun _ : Fin 1 ↦ k + m) from rfl, hnorm, hnorm, hnorm, htop, htop, one_mul, mul_one] at hk
  exact hk

/-- Non-vacuity witness for `strichartzRunstSickel_periodic` on `UnitAddTorus (Fin 1)` at
`s = t = 1`, `p = q = 2` (supercritical `1 / 2 < 1`), evaluated on Fourier characters `e_k, e_m`. -/
theorem strichartzRunstSickel_periodic_one_two_witness :
    ∃ C : ℝ≥0, ∀ k m : ℤ,
      0 < ENNReal.ofReal (Real.sqrt (1 + ((k + m : ℤ) : ℝ) ^ 2)) ∧
      ENNReal.ofReal (Real.sqrt (1 + ((k + m : ℤ) : ℝ) ^ 2)) ≤
        C * ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) *
          ENNReal.ofReal (Real.sqrt (1 + (m : ℝ) ^ 2)) := by
  obtain ⟨C, hC⟩ := strichartzRunstSickel_periodic 1 (s := 1) (t := 1) zero_le_one le_rfl
    (p := 2) (q := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top ENNReal.one_lt_two
    ENNReal.ofNat_ne_top (by norm_num) (Or.inr le_rfl)
  refine ⟨C, fun k m ↦ ⟨ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by positivity)), ?_⟩⟩
  have hk := hC (mFourierSmooth (fun _ : Fin 1 ↦ k)) (mFourierSmooth (fun _ : Fin 1 ↦ m))
  have hnorm (a : ℤ) : eLpNorm (besselPotentialSmooth 1 1 (mFourierSmooth fun _ : Fin 1 ↦ a) :
      Tor 1 → ℂ) 2 volume = ENNReal.ofReal (Real.sqrt (1 + (a : ℝ) ^ 2)) := by
    rw [eLpNorm_besselPotentialSmooth_mFourierSmooth 1 1 _ two_ne_zero, besselFreqSq_def]
    simp [Real.sqrt_eq_rpow]
  rw [smoothMul_mFourierSmooth, show (fun _ : Fin 1 ↦ k) + (fun _ : Fin 1 ↦ m) =
      (fun _ : Fin 1 ↦ k + m) from rfl, hnorm, hnorm, hnorm] at hk
  exact hk

end UnitAddTorus
