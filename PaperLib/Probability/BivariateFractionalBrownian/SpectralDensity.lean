module

public import PaperLib.Probability.BivariateFractionalBrownian.CovarianceStructure
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Probability.BivariateFractionalBrownian.FractionalIntegrals
import PaperLib.Probability.BivariateFractionalBrownian.MovingAveragePlancherel
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Spectral Density and Bochner–Herglotz Theorem for Bivariate Fractional Gaussian Noise

Discrete-time cross-spectral density theory for causal and well-balanced moving-average bivariate
fractional Gaussian noise (`ProbabilityTheory.bivariateFgnCov`) across `(H₁, H₂) ∈ (0, 1)²`
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.posRpow`: one-sided positive-part power `u ↦ if 0 < u then u ^ β else 0`.
* `ProbabilityTheory.bivariateFgnSpectralCoeff`: complex spectral amplitude prefactor `c̃₁₂`,
  Gamma-reflection identities, diagonal positivity, and conjugate-transpose symmetry.
* `ProbabilityTheory.bivariateFgnSpectralTerm`,
  `ProbabilityTheory.summable_bivariateFgnSpectralTerm`: folded `2πℤ`-periodization summand and
  summability for `H₁, H₂ > 0`.
* `ProbabilityTheory.bivariateFgnSpectralDensity`: cross-spectral density `f₁₂(μ)` with
  `2π`-periodicity, conjugate-transpose symmetry, reflection symmetry, and diagonal reality.
* `ProbabilityTheory.integrableOn_bivariateFgnSpectralDensity_Ioc`,
  `ProbabilityTheory.integral_exp_mul_bivariateFgnSpectralDensity`: `L¹((-π, π])` integrability
  and Bochner–Herglotz spectral representation across `(0, 1)²`.
* `ProbabilityTheory.summable_bivariateFgnCov_of_add_lt_one`,
  `ProbabilityTheory.bivariateFgnSpectralDensity_eq_tsum_of_summable`: `ℓ¹(ℤ)` summability for
  `H₁ + H₂ < 1` and pointwise Fourier-series inversion away from `2πℤ`.
* `ProbabilityTheory.tendsto_bivariateFgnSpectralDensity_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_bivariateFgnSpectralDensity_nhdsLT_zero`,
  `ProbabilityTheory.tendsto_re_bivariateFgnSpectralDensity_nhdsNE_zero`,
  `ProbabilityTheory.tendsto_bivariateFgnSpectralDensity_self_nhdsNE_zero`: small-frequency
  power-law asymptotics as `μ → 0⁺`, `μ → 0⁻`, and `μ → 0`.

## References

* Hubert Woszczek, Agnieszka Wylomanska, *Cyclic fractional Gaussian noise: time and frequency
  domain properties*, arXiv:2604.22813 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped ComplexConjugate ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Positive-Part Power Function -/

/-- One-sided positive-part power `u ↦ if 0 < u then u ^ β else 0`, which equals `1_{(0, ∞)}(u)`
at `β = 0` rather than `(max u 0) ^ 0 = 1`. -/
noncomputable def posRpow (β u : ℝ) : ℝ :=
  if 0 < u then u ^ β else 0

/-- Definitional unfolding of `ProbabilityTheory.posRpow`. -/
theorem posRpow_def :
    posRpow = fun β u ↦ if 0 < u then u ^ β else 0 := by
  rfl

/-- Evaluation of `ProbabilityTheory.posRpow`. -/
@[simp, grind =]
theorem posRpow_apply (β u : ℝ) :
    posRpow β u = if 0 < u then u ^ β else 0 := by
  rfl

/-- On strictly positive arguments `u > 0`, `ProbabilityTheory.posRpow β u` equals `u ^ β`. -/
theorem posRpow_of_pos {β u : ℝ} (hu : 0 < u) : posRpow β u = u ^ β := by
  rw [posRpow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

/-- On nonpositive arguments `u ≤ 0`, `ProbabilityTheory.posRpow β u` vanishes. -/
theorem posRpow_of_nonpos {β u : ℝ} (hu : u ≤ 0) : posRpow β u = 0 := by
  rw [posRpow_apply, ite_eq_right_iff]
  intro hlt
  exact absurd hlt (not_lt.mpr hu)

/-- For nonzero exponents `β ≠ 0`, `ProbabilityTheory.posRpow β u` agrees everywhere with
`(max u 0) ^ β`. -/
theorem posRpow_eq_max_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (u : ℝ) :
    posRpow β u = (max u 0) ^ β := by
  rw [posRpow_apply]
  split_ifs with hu
  · rw [max_eq_left hu.le]
  · rw [max_eq_right (not_lt.mp hu), Real.zero_rpow hβ]

private lemma posRpow_nonneg (β u : ℝ) : 0 ≤ posRpow β u := by
  rw [posRpow_apply]
  split_ifs with hu
  · exact Real.rpow_nonneg hu.le β
  · exact le_rfl

private lemma measurable_posRpow (β : ℝ) : Measurable (posRpow β) := by
  simp_rw [posRpow_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const β) measurable_const

/-! ### 2. Spectral Amplitude Coefficient -/

/-- Complex cross-spectral amplitude prefactor for causal or well-balanced moving-average
bivariate fractional Gaussian noise. -/
noncomputable def bivariateFgnSpectralCoeff (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) : ℂ :=
  match kind with
  | .causal =>
    ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
        Real.Gamma (H₂ + 1 / 2) * causalFbmConst H₁ * causalFbmConst H₂ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ))
  | .wellBalanced =>
    ((2 / Real.pi * ρ * σ₁ * σ₂ * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
        Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₁ + 1 / 2) *
        Real.Gamma (H₂ + 1 / 2) * wellBalancedFbmConst H₁ *
        wellBalancedFbmConst H₂ : ℝ) : ℂ)

/-- Definitional unfolding of `ProbabilityTheory.bivariateFgnSpectralCoeff`. -/
theorem bivariateFgnSpectralCoeff_def :
    bivariateFgnSpectralCoeff = fun kind H₁ H₂ ρ σ₁ σ₂ ↦
      match kind with
      | .causal =>
        ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
            Real.Gamma (H₂ + 1 / 2) * causalFbmConst H₁ * causalFbmConst H₂ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ))
      | .wellBalanced =>
        ((2 / Real.pi * ρ * σ₁ * σ₂ * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
            Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₁ + 1 / 2) *
            Real.Gamma (H₂ + 1 / 2) * wellBalancedFbmConst H₁ *
            wellBalancedFbmConst H₂ : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `ProbabilityTheory.bivariateFgnSpectralCoeff`. -/
@[simp, grind =]
theorem bivariateFgnSpectralCoeff_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ =
      match kind with
      | .causal =>
        ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
            Real.Gamma (H₂ + 1 / 2) * causalFbmConst H₁ * causalFbmConst H₂ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ))
      | .wellBalanced =>
        ((2 / Real.pi * ρ * σ₁ * σ₂ * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
            Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₁ + 1 / 2) *
            Real.Gamma (H₂ + 1 / 2) * wellBalancedFbmConst H₁ *
            wellBalancedFbmConst H₂ : ℝ) : ℂ) := by
  rfl

/-- Simplified Gamma-sine formula for the causal spectral coefficient when
`H₁, H₂ ∈ (0, 1)`. -/
theorem bivariateFgnSpectralCoeff_causal_eq {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ : ℝ) :
    bivariateFgnSpectralCoeff .causal H₁ H₂ ρ σ₁ σ₂ =
      ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
          Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
          Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ)) := by
  rw [bivariateFgnSpectralCoeff_apply]
  dsimp only
  congr 2
  rw [← causalFbmConst_mul_gamma hH₁0 hH₁1, ← causalFbmConst_mul_gamma hH₂0 hH₂1]
  ring

/-- Simplified Gamma-sine formula for the well-balanced spectral coefficient when
`H₁, H₂ ∈ (0, 1)`. -/
theorem bivariateFgnSpectralCoeff_wellBalanced_eq {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ : ℝ) :
    bivariateFgnSpectralCoeff .wellBalanced H₁ H₂ ρ σ₁ σ₂ =
      ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
          Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
          Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℝ) : ℂ) := by
  rw [bivariateFgnSpectralCoeff_apply]
  dsimp only
  congr 1
  rw [← two_mul_wellBalancedFbmConst_mul_gamma_cos hH₁0 hH₁1,
    ← two_mul_wellBalancedFbmConst_mul_gamma_cos hH₂0 hH₂1,
    show (H₁ - 1 / 2) * Real.pi / 2 = Real.pi * (H₁ - 1 / 2) / 2 by ring,
    show (H₂ - 1 / 2) * Real.pi / 2 = Real.pi * (H₂ - 1 / 2) / 2 by ring]
  ring

/-- At equal Hurst parameters `H₁ = H₂ = H ∈ (0, 1)`, `bivariateFgnSpectralCoeff` reduces to the
real scalar `(1 / (2 * π) * ρ * σ₁ * σ₂ * Γ(2H + 1) * sin(πH) : ℂ)`, independently of `kind`. -/
theorem bivariateFgnSpectralCoeff_self (kind : BivariateFbmKind) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) :
    bivariateFgnSpectralCoeff kind H H ρ σ₁ σ₂ =
      ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
          Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) : ℝ) : ℂ) := by
  have hsq : Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) *
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) =
      Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) :=
    Real.mul_self_sqrt (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))).le
  cases kind
  · rw [bivariateFgnSpectralCoeff_causal_eq hH0 hH1 hH0 hH1, sub_self, mul_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      mul_assoc (1 / (2 * Real.pi) * ρ * σ₁ * σ₂), hsq]
    congr 1; ring
  · rw [bivariateFgnSpectralCoeff_wellBalanced_eq hH0 hH1 hH0 hH1,
      mul_assoc (1 / (2 * Real.pi) * ρ * σ₁ * σ₂), hsq]
    congr 1; ring

/-- On the diagonal `H₁ = H₂ = H ∈ (0, 1)`, `ρ = 1`, `σ₁ = σ₂ = σ > 0`, the spectral
coefficient is strictly positive and real. -/
theorem bivariateFgnSpectralCoeff_self_pos (kind : BivariateFbmKind) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {σ : ℝ} (hσ : 0 < σ) :
    0 < (bivariateFgnSpectralCoeff kind H H 1 σ σ).re ∧
      (bivariateFgnSpectralCoeff kind H H 1 σ σ).im = 0 := by
  rw [bivariateFgnSpectralCoeff_self kind hH0 hH1, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hΓ : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Swapping `(H₁, σ₁)` and `(H₂, σ₂)` conjugates `bivariateFgnSpectralCoeff`. -/
theorem bivariateFgnSpectralCoeff_swap (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    bivariateFgnSpectralCoeff kind H₂ H₁ ρ σ₂ σ₁ =
      starRingEnd ℂ (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂) := by
  cases kind
  · simp only [bivariateFgnSpectralCoeff_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_neg, Complex.conj_I]
    congr 1
    · congr 1; ring
    · congr 1; push_cast; ring
  · simp only [bivariateFgnSpectralCoeff_apply, Complex.conj_ofReal]
    congr 1; ring

/-! ### 3. Folded Spectral Summand, Spectral Density, and Symmetries -/

/-- Individual `2πℤ`-periodization summand entering the cross-spectral density of bivariate fGn. -/
noncomputable def bivariateFgnSpectralTerm (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) (n : ℤ) : ℂ :=
  (((posRpow (1 - H₁ - H₂) (μ + 2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) *
      bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ +
    ((posRpow (1 - H₁ - H₂) (-(μ + 2 * Real.pi * (n : ℝ))) : ℝ) : ℂ) *
      starRingEnd ℂ (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂)) /
    (((μ + 2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `ProbabilityTheory.bivariateFgnSpectralTerm`. -/
theorem bivariateFgnSpectralTerm_def :
    bivariateFgnSpectralTerm = fun kind H₁ H₂ ρ σ₁ σ₂ μ (n : ℤ) ↦
      (((posRpow (1 - H₁ - H₂) (μ + 2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) *
          bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ +
        ((posRpow (1 - H₁ - H₂) (-(μ + 2 * Real.pi * (n : ℝ))) : ℝ) : ℂ) *
          starRingEnd ℂ (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂)) /
        (((μ + 2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `ProbabilityTheory.bivariateFgnSpectralTerm`. -/
@[simp, grind =]
theorem bivariateFgnSpectralTerm_apply (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) (n : ℤ) :
    bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n =
      (((posRpow (1 - H₁ - H₂) (μ + 2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) *
          bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ +
        ((posRpow (1 - H₁ - H₂) (-(μ + 2 * Real.pi * (n : ℝ))) : ℝ) : ℂ) *
          starRingEnd ℂ (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂)) /
        (((μ + 2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rfl

private noncomputable def unfoldedSpectralTerm (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ y : ℝ) : ℂ :=
  (((posRpow (1 - H₁ - H₂) y : ℝ) : ℂ) * bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ +
    ((posRpow (1 - H₁ - H₂) (-y) : ℝ) : ℂ) *
      starRingEnd ℂ (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂)) /
    ((y ^ 2 : ℝ) : ℂ)

private lemma norm_unfoldedSpectralTerm_le (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ y : ℝ) :
    ‖unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ y‖ ≤
      ‖bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂‖ * |y| ^ (-(H₁ + H₂ + 1)) := by
  set c := bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [unfoldedSpectralTerm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero, div_zero, norm_zero, abs_zero]
    positivity
  · have hy_pos : 0 < |y| := abs_pos.mpr hy
    have hsplit : posRpow (1 - H₁ - H₂) y + posRpow (1 - H₁ - H₂) (-y) = |y| ^ (1 - H₁ - H₂) := by
      rcases lt_or_gt_of_ne hy with h | h
      · rw [posRpow_of_nonpos h.le, posRpow_of_pos (neg_pos.mpr h), zero_add, abs_of_neg h]
      · rw [posRpow_of_pos h, posRpow_of_nonpos (neg_nonpos.mpr h.le), add_zero, abs_of_pos h]
    have hnum : ‖((posRpow (1 - H₁ - H₂) y : ℝ) : ℂ) * c +
        ((posRpow (1 - H₁ - H₂) (-y) : ℝ) : ℂ) * starRingEnd ℂ c‖ ≤
        ‖c‖ * |y| ^ (1 - H₁ - H₂) := by
      refine (norm_add_le _ _).trans_eq ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (posRpow_nonneg _ _),
        Complex.norm_conj]
      rw [← add_mul, hsplit, mul_comm]
    rw [unfoldedSpectralTerm, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y),
      ← sq_abs y]
    refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_natCast |y| 2, ← Real.rpow_sub hy_pos, Nat.cast_ofNat]
    congr 2; ring

private lemma norm_unfoldedSpectralTerm_le_rpow_of_le {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₂0 : 0 < H₂) (kind : BivariateFbmKind) (ρ σ₁ σ₂ : ℝ) {y r : ℝ} (hr : 0 < r)
    (hyr : r ≤ |y|) :
    ‖unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ y‖ ≤
      ‖bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂‖ * r ^ (-(H₁ + H₂ + 1)) :=
  (norm_unfoldedSpectralTerm_le kind H₁ H₂ ρ σ₁ σ₂ y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hyr (by linarith)) (norm_nonneg _))

private lemma summable_int_natAbs_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ ↦ ((n.natAbs : ℝ) ^ p)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩

private lemma norm_bivariateFgnSpectralTerm_le_of_le {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂)
    (kind : BivariateFbmKind) (ρ σ₁ σ₂ μ : ℝ) {n : ℤ} (hn : n ≠ 0)
    (hlow : Real.pi * (n.natAbs : ℝ) ≤ |μ + 2 * Real.pi * (n : ℝ)|) :
    ‖bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n‖ ≤
      ‖bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂‖ * Real.pi ^ (-(H₁ + H₂ + 1)) *
        ((n.natAbs : ℝ) ^ (H₁ + H₂ + 1))⁻¹ := by
  have hn_pos : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  refine (norm_unfoldedSpectralTerm_le_rpow_of_le hH₁0 hH₂0 kind ρ σ₁ σ₂
    (mul_pos Real.pi_pos (by linarith)) hlow).trans_eq ?_
  rw [Real.mul_rpow Real.pi_pos.le (by linarith), Real.rpow_neg (by linarith : (0 : ℝ) ≤ n.natAbs)]
  ring

private lemma pi_mul_natAbs_le_abs_add_two_pi {μ : ℝ} {n : ℤ}
    (hμ : |μ| ≤ Real.pi * (n.natAbs : ℝ)) :
    Real.pi * (n.natAbs : ℝ) ≤ |μ + 2 * Real.pi * (n : ℝ)| := by
  have h1 := abs_sub_abs_le_abs_sub (2 * Real.pi * (n : ℝ)) (-μ)
  rw [sub_neg_eq_add, add_comm (2 * Real.pi * (n : ℝ)) μ, abs_neg, abs_mul, abs_mul,
    abs_of_pos two_pos, abs_of_pos Real.pi_pos, show |(n : ℝ)| = (n.natAbs : ℝ) by simp] at h1
  linarith

/-- For `H₁, H₂ > 0`, the `2πℤ`-periodization series `bivariateFgnSpectralTerm` is summable at
every frequency `μ : ℝ`. -/
theorem summable_bivariateFgnSpectralTerm (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ μ : ℝ) :
    Summable (bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|μ| / Real.pi)
  have hbound : Summable (fun n : ℤ ↦
      (‖bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂‖ * Real.pi ^ (-(H₁ + H₂ + 1))) *
        ((n.natAbs : ℝ) ^ (H₁ + H₂ + 1))⁻¹) :=
    (summable_int_natAbs_rpow (by linarith : 1 < H₁ + H₂ + 1)).mul_left _
  refine Summable.of_norm_bounded_eventually hbound ?_
  have hfin : ({n : ℤ | max N 1 < n.natAbs}ᶜ).Finite :=
    (Set.finite_Icc (-(max N 1 : ℤ)) (max N 1)).subset fun n hn ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hn
      simp only [Set.mem_Icc]; omega
  filter_upwards [Filter.mem_cofinite.mpr hfin] with n (hn : max N 1 < n.natAbs)
  have hN_lt : (N : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast lt_of_le_of_lt (le_max_left N 1) hn
  have hdiv : |μ| ≤ (N : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp hN
  refine norm_bivariateFgnSpectralTerm_le_of_le hH₁0 hH₂0 kind ρ σ₁ σ₂ μ
    (by have := lt_of_le_of_lt (le_max_right N 1) hn; omega)
    (pi_mul_natAbs_le_abs_add_two_pi (by nlinarith [Real.pi_pos]))

/-- Cross-spectral density of discrete-time causal or well-balanced moving-average bivariate
fractional Gaussian noise at frequency `μ : ℝ`. -/
noncomputable def bivariateFgnSpectralDensity (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) : ℂ :=
  ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
    ∑' n : ℤ, bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n

/-- Definitional unfolding of `ProbabilityTheory.bivariateFgnSpectralDensity`. -/
theorem bivariateFgnSpectralDensity_def :
    bivariateFgnSpectralDensity = fun kind H₁ H₂ ρ σ₁ σ₂ (μ : ℝ) ↦
      ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
        ∑' n : ℤ, bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n := by
  rfl

/-- Evaluation of `ProbabilityTheory.bivariateFgnSpectralDensity`. -/
@[simp, grind =]
theorem bivariateFgnSpectralDensity_apply (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) :
    bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ =
      ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
        ∑' n : ℤ, bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n := by
  rfl

/-- `2π`-periodicity of `ProbabilityTheory.bivariateFgnSpectralDensity`. -/
theorem bivariateFgnSpectralDensity_periodic (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Function.Periodic (bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂) (2 * Real.pi) := by
  intro μ
  have hexp : Complex.exp (-Complex.I * ((μ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (μ : ℂ)) := by
    rw [show -Complex.I * ((μ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (μ : ℂ) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [bivariateFgnSpectralDensity_apply, bivariateFgnSpectralDensity_apply, hexp]
  congr 1
  rw [show (fun n : ℤ ↦ bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi) n) =
      fun n : ℤ ↦ bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ (n + 1) by
    ext n
    simp only [bivariateFgnSpectralTerm_apply, Int.cast_add, Int.cast_one,
      show μ + 2 * Real.pi + 2 * Real.pi * (n : ℝ) = μ + 2 * Real.pi * ((n : ℝ) + 1) by ring]]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ)

/-- Conjugate-transpose symmetry of `bivariateFgnSpectralDensity` under swapping `(H₁, σ₁)` and
`(H₂, σ₂)`. -/
theorem bivariateFgnSpectralDensity_swap (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) :
    bivariateFgnSpectralDensity kind H₂ H₁ ρ σ₂ σ₁ μ =
      starRingEnd ℂ (bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ) := by
  rw [bivariateFgnSpectralDensity_apply, bivariateFgnSpectralDensity_apply, map_mul,
    Complex.conj_ofReal, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [bivariateFgnSpectralTerm_apply, bivariateFgnSpectralTerm_apply,
    bivariateFgnSpectralCoeff_swap kind H₁ H₂ ρ σ₁ σ₂, map_div₀, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj,
    show 1 - H₂ - H₁ = 1 - H₁ - H₂ by ring]

/-- Reflection symmetry `f₁₂(-μ) = conj (f₁₂(μ))` of `bivariateFgnSpectralDensity`. -/
theorem bivariateFgnSpectralDensity_neg (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) :
    bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (-μ) =
      starRingEnd ℂ (bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ) := by
  rw [bivariateFgnSpectralDensity_apply, bivariateFgnSpectralDensity_apply, map_mul,
    Complex.conj_ofReal, Complex.conj_tsum]
  have hconj : 1 - Complex.exp (-Complex.I * ((-μ : ℝ) : ℂ)) =
      starRingEnd ℂ (1 - Complex.exp (-Complex.I * (μ : ℂ))) := by
    simp only [map_sub, map_one, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg]
    congr 2; ring
  rw [hconj, Complex.norm_conj]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, bivariateFgnSpectralTerm_apply, Int.cast_neg,
    show (-μ : ℝ) + 2 * Real.pi * -(n : ℝ) = -(μ + 2 * Real.pi * (n : ℝ)) by ring,
    neg_neg, neg_sq, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- On the diagonal `H₁ = H₂ = H`, `σ₁ = σ₂ = σ`, the spectral density is real-valued. -/
theorem bivariateFgnSpectralDensity_self_im_eq_zero (kind : BivariateFbmKind)
    (H ρ σ μ : ℝ) :
    (bivariateFgnSpectralDensity kind H H ρ σ σ μ).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  exact (bivariateFgnSpectralDensity_swap kind H H ρ σ σ μ).symm

/-! ### 4. Integrability and Bochner–Herglotz Spectral Representation -/

private lemma norm_one_sub_cexp_neg_I_sq (y : ℝ) :
    ‖1 - Complex.exp (-Complex.I * (y : ℂ))‖ ^ 2 = 2 * (1 - Real.cos y) := by
  have he : -Complex.I * (y : ℂ) = ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, he, Complex.exp_mul_I]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im,
    Complex.one_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_sub,
    Real.cos_neg, Real.sin_neg]
  linarith [Real.cos_sq_add_sin_sq y]

private noncomputable def unfoldedSpectralDensity (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ y : ℝ) : ℂ :=
  ((‖1 - Complex.exp (-Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ) *
    unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ y

private lemma measurable_unfoldedSpectralTerm (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Measurable (unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂) :=
  Measurable.div
    (((Complex.continuous_ofReal.measurable.comp (measurable_posRpow (1 - H₁ - H₂))).mul
        measurable_const).add
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_posRpow (1 - H₁ - H₂)).comp measurable_neg)).mul measurable_const))
    (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const 2))

private lemma measurable_unfoldedSpectralDensity (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Measurable (unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂) :=
  (by fun_prop : Measurable fun y : ℝ ↦
    ((‖1 - Complex.exp (-Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ)).mul
    (measurable_unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂)

private lemma unfoldedSpectralDensity_neg (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ y : ℝ) :
    unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (-y) =
      starRingEnd ℂ (unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ y) := by
  simp only [unfoldedSpectralDensity, norm_one_sub_cexp_neg_I_sq, Real.cos_neg, map_mul,
    Complex.conj_ofReal, unfoldedSpectralTerm, neg_neg, neg_sq, map_div₀, map_add,
    Complex.conj_conj, add_comm]

private lemma integrable_unfoldedSpectralDensity {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (kind : BivariateFbmKind) (ρ σ₁ σ₂ : ℝ) :
    Integrable (unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂) volume := by
  set c := bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂
  let bound : ℝ → ℝ := fun y ↦ 2 * ‖c‖ * ((1 - Real.cos y) * |y| ^ (-(H₁ + H₂ + 1)))
  have hpos : IntegrableOn bound (Ioi 0) :=
    IntegrableOn.congr_fun
      ((TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := 1) (by linarith : 0 < H₁ + H₂)
        (by linarith : H₁ + H₂ < 2)).const_mul (2 * ‖c‖))
      (fun y (hy : 0 < y) ↦ by simp only [bound, one_mul, abs_of_pos hy]; ring) measurableSet_Ioi
  have hneg : IntegrableOn bound (Iic 0) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := bound) (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0)
    rw [neg_preimage, neg_Ioi, neg_zero] at h
    exact ((h.2 hpos).congr_set_ae Iio_ae_eq_Iic.symm).congr_fun
      (fun y _ ↦ by simp only [bound, Function.comp_apply, Real.cos_neg, abs_neg])
      measurableSet_Iic
  have hbound : Integrable bound volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  refine hbound.mono' (measurable_unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [unfoldedSpectralDensity, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    norm_one_sub_cexp_neg_I_sq]
  have hnn : 0 ≤ 2 * (1 - Real.cos y) := by linarith [Real.cos_le_one y]
  refine (mul_le_mul_of_nonneg_left (norm_unfoldedSpectralTerm_le kind H₁ H₂ ρ σ₁ σ₂ y)
    hnn).trans_eq ?_
  dsimp [bound]; ring

private lemma measurable_bivariateFgnSpectralDensity (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Measurable (bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂) :=
  (by fun_prop : Measurable fun μ : ℝ ↦
      ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ)).mul
    (Measurable.tsum fun n ↦
      (measurable_unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂).comp
        (by fun_prop : Measurable fun μ : ℝ ↦ μ + 2 * Real.pi * (n : ℝ)))

private lemma hasSum_setIntegral_Ioc_pi_add_two_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → E} (hφ : Integrable φ volume) :
    HasSum (fun n : ℤ ↦ ∫ μ in Ioc (-Real.pi) Real.pi, φ (μ + 2 * Real.pi * (n : ℝ)))
      (∫ y : ℝ, φ y) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hsum := ((hφ.comp_mul_left' h2pi).hasSum_intervalIntegral (-1 / 2)).const_smul (2 * Real.pi)
  have hterm : ∀ n : ℤ,
      (2 * Real.pi) • ∫ x in (-1 / 2 + (n : ℝ))..(-1 / 2 + (n : ℝ) + 1),
        φ (2 * Real.pi * x) =
      ∫ μ in Ioc (-Real.pi) Real.pi, φ (μ + 2 * Real.pi * (n : ℝ)) := fun n ↦ by
    rw [intervalIntegral.integral_comp_mul_left φ h2pi, smul_inv_smul₀ h2pi,
      show 2 * Real.pi * (-1 / 2 + (n : ℝ)) = -Real.pi + 2 * Real.pi * (n : ℝ) by ring,
      show 2 * Real.pi * (-1 / 2 + (n : ℝ) + 1) = Real.pi + 2 * Real.pi * (n : ℝ) by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← integral_add_right_eq_self _ (2 * Real.pi * (n : ℝ))]
    refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
    have hmem : μ + 2 * Real.pi * (n : ℝ) ∈
        Ioc (-Real.pi + 2 * Real.pi * (n : ℝ)) (Real.pi + 2 * Real.pi * (n : ℝ)) ↔
        μ ∈ Ioc (-Real.pi) Real.pi := by
      simp only [mem_Ioc]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    dsimp only
    by_cases hμ : μ ∈ Ioc (-Real.pi) Real.pi
    · rw [indicator_of_mem hμ, indicator_of_mem (hmem.mpr hμ)]
    · rw [indicator_of_notMem hμ, indicator_of_notMem (mt hmem.mp hμ)]
  have hrhs : (2 * Real.pi) • ∫ x : ℝ, φ (2 * Real.pi * x) = ∫ y : ℝ, φ y := by
    rw [Measure.integral_comp_mul_left φ (2 * Real.pi), abs_inv, abs_of_pos Real.two_pi_pos,
      smul_inv_smul₀ h2pi]
  simpa only [hterm, hrhs] using hsum

private lemma tsum_exp_mul_unfolded (H₁ H₂ : ℝ)
    (kind : BivariateFbmKind) (ρ σ₁ σ₂ : ℝ) (h : ℤ) (μ : ℝ) :
    (∑' n : ℤ, Complex.exp (Complex.I * (h : ℂ) * ((μ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) *
        unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ))) =
      Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ := by
  have hterm : ∀ n : ℤ,
      Complex.exp (Complex.I * (h : ℂ) * ((μ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) *
        unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ)) =
      (Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n := fun n ↦ by
    have he1 : Complex.exp (Complex.I * (h : ℂ) * ((μ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) := by
      rw [show Complex.I * (h : ℂ) * ((μ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
          Complex.I * (h : ℂ) * (μ : ℂ) + ((h * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have he2 : Complex.exp (-Complex.I * ((μ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (μ : ℂ)) := by
      rw [show -Complex.I * ((μ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
          -Complex.I * (μ : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he1, unfoldedSpectralDensity, he2]
    change _ * (_ * bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n) = _
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, bivariateFgnSpectralDensity_apply, mul_assoc]

/-- For `H₁, H₂ ∈ (0, 1)`, `bivariateFgnSpectralDensity` is Lebesgue integrable on
`Ioc (-Real.pi) Real.pi`. -/
theorem integrableOn_bivariateFgnSpectralDensity_Ioc (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ : ℝ) :
    IntegrableOn (bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂) (Ioc (-Real.pi) Real.pi)
      volume := by
  have hunf := integrable_unfoldedSpectralDensity hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂
  have hsum_norm := (hasSum_setIntegral_Ioc_pi_add_two_pi hunf.norm).summable
  refine ⟨(measurable_bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂).aestronglyMeasurable, ?_⟩
  have hle : ∀ μ : ℝ, ‖bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ‖ₑ ≤
      ∑' n : ℤ, ‖unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ))‖ₑ := by
    intro μ
    have hts := tsum_exp_mul_unfolded H₁ H₂ kind ρ σ₁ σ₂ 0 μ
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at hts
    rw [← hts]
    exact eNorm_tsum_le_tsum_eNorm
  have hlint : ∫⁻ μ in Ioc (-Real.pi) Real.pi,
      ∑' n : ℤ, ‖unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ))‖ₑ =
      ∑' n : ℤ, ∫⁻ μ in Ioc (-Real.pi) Real.pi,
        ‖unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ))‖ₑ :=
    lintegral_tsum fun n ↦
      ((measurable_unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂).comp
        (by fun_prop : Measurable fun μ : ℝ ↦ μ + 2 * Real.pi * (n : ℝ))).eNorm.aemeasurable
  have heq_n : ∀ n : ℤ,
      ∫⁻ μ in Ioc (-Real.pi) Real.pi,
        ‖unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ))‖ₑ =
      ENNReal.ofReal (∫ μ in Ioc (-Real.pi) Real.pi,
        ‖unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ))‖) := fun n ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal
      (hunf.comp_add_right (2 * Real.pi * (n : ℝ))).integrableOn.norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr_ae (ae_of_all _ fun _ ↦ (ofReal_norm _).symm)
  have hlt : ∑' n : ℤ, ∫⁻ μ in Ioc (-Real.pi) Real.pi,
      ‖unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ (μ + 2 * Real.pi * (n : ℝ))‖ₑ < ∞ := by
    simp_rw [heq_n]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (lintegral_mono hle) (hlint ▸ hlt)

private lemma complex_re_diff_phase (t s θ y : ℝ) :
    (((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)) *
        Complex.exp (-Complex.I * θ)).re =
      ((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) - (1 - Real.cos (|t - s| * y))) *
        Real.cos (-θ) -
      (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) * Real.sin (-θ) := by
  have he1 : Complex.exp (Complex.I * t * y) = Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have he2 : Complex.exp (-Complex.I * s * y) =
      Complex.exp (((-(s * y) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have he3 : Complex.exp (-Complex.I * θ) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [he1, he2, he3, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]
  have hcos_abs (u : ℝ) : Real.cos (|u| * y) = Real.cos (u * y) := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, neg_mul, Real.cos_neg]
  rw [hcos_abs t, hcos_abs s, hcos_abs (t - s), Real.cos_neg (s * y), Real.sin_neg (s * y),
    show (t - s) * y = t * y - s * y by ring, Real.cos_sub, Real.sin_sub]
  ring

private lemma bivariateFgnSpectralCoeff_eq_polar {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (kind : BivariateFbmKind) (ρ σ₁ σ₂ : ℝ) :
    bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ =
      ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
          Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((match kind with
          | .causal => Real.pi / 2 * (H₁ - H₂)
          | .wellBalanced => 0 : ℝ) : ℂ)) := by
  have hS1 : 0 ≤ Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁) :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).le
  have hS : Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
      Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) =
      Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) := by
    rw [← Real.sqrt_mul hS1]; congr 1; ring
  cases kind
  · rw [bivariateFgnSpectralCoeff_causal_eq hH₁0 hH₁1 hH₂0 hH₂1,
      mul_assoc (1 / (2 * Real.pi) * ρ * σ₁ * σ₂), hS]
  · rw [bivariateFgnSpectralCoeff_wellBalanced_eq hH₁0 hH₁1 hH₂0 hH₂1,
      mul_assoc (1 / (2 * Real.pi) * ρ * σ₁ * σ₂), hS, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]

private lemma integrableOn_harmonic_diff_Ioi {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (kind : BivariateFbmKind) (ρ σ₁ σ₂ t s : ℝ) :
    IntegrableOn (fun y : ℝ ↦
      ((Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
          (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1) *
          bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂).re * y ^ (-(H₁ + H₂ + 1)))
      (Ioi 0) := by
  have hp0 : 0 < H₁ + H₂ := by linarith
  have hp2 : H₁ + H₂ < 2 := by linarith
  let S : ℝ := Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂))
  let θ : ℝ := match kind with | .causal => Real.pi / 2 * (H₁ - H₂) | .wellBalanced => 0
  have hre : IntegrableOn (fun y : ℝ ↦ ((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) -
      (1 - Real.cos (|t - s| * y))) * y ^ (-(H₁ + H₂ + 1))) (Ioi 0) :=
    IntegrableOn.congr_fun
      (((TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := |t|) hp0 hp2).add
        (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := |s|) hp0 hp2)).sub
        (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := |t - s|) hp0 hp2))
      (fun y _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring) measurableSet_Ioi
  refine IntegrableOn.congr_fun
    (((hre.const_mul (Real.cos (-θ))).sub
      ((integrableOn_sin_triple_mul_rpow_Ioi hp0 hp2 s t).const_mul (Real.sin (-θ)))).const_mul
      (1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * S))
    (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  rw [bivariateFgnSpectralCoeff_eq_polar hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂,
    show (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
        (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1) *
        (((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * S : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) =
      ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * S : ℝ) : ℂ) *
        (((Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
          (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1)) *
          Complex.exp (-Complex.I * (θ : ℂ))) by ring,
    Complex.re_ofReal_mul, complex_re_diff_phase t s θ y]
  ring

private lemma inner_fbmMovingAverageLp_eq_cov {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (kind : BivariateFbmKind) (ρ σ₁ σ₂ s t : ℝ) :
    ρ * (∫ x : ℝ, fbmMovingAverageLp kind σ₁ H₁ t x * fbmMovingAverageLp kind σ₂ H₂ s x) =
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t := by
  obtain ⟨Ω, _, P, _, Bpos, Bneg, hpos, hneg, hind⟩ := exists_twoSidedWienerDriver
  have hcov := bivariateFbm_covariance_fst_snd hpos hneg hind hpos hneg hind kind
    hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ s t
  let U₁t : Ω × Ω → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos hneg hind (fbmMovingAverageLp kind σ₁ H₁ t) ω.1
  let U₁s : Ω × Ω → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos hneg hind (fbmMovingAverageLp kind σ₂ H₂ s) ω.1
  let U₂s : Ω × Ω → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos hneg hind (fbmMovingAverageLp kind σ₂ H₂ s) ω.2
  have hm1t : MemLp U₁t 2 (P.prod P) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have hm1s : MemLp U₁s 2 (P.prod P) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have hm2s : MemLp U₂s 2 (P.prod P) := (Lp.memLp _).comp_measurePreserving measurePreserving_snd
  have hc12 : cov[U₁t, U₂s; P.prod P] = 0 :=
    (indepFun_prod (Lp.stronglyMeasurable _).measurable
      (Lp.stronglyMeasurable _).measurable).covariance_eq_zero hm1t hm2s
  have hc11 : cov[U₁t, U₁s; P.prod P] =
      ∫ x : ℝ, fbmMovingAverageLp kind σ₁ H₁ t x * fbmMovingAverageLp kind σ₂ H₂ s x := by
    have hX := Lp.memLp (twoSidedWienerIntegral hpos hneg hind (fbmMovingAverageLp kind σ₁ H₁ t))
    have hY := Lp.memLp (twoSidedWienerIntegral hpos hneg hind (fbmMovingAverageLp kind σ₂ H₂ s))
    have hmp : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
    have hint_mp {f : Ω → ℝ} (hf : Integrable f P) :
        ∫ ω : Ω × Ω, f ω.1 ∂(P.prod P) = ∫ x, f x ∂P :=
      (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)).symm
        |>.trans (congrArg (fun m ↦ ∫ x, f x ∂m) hmp.map_eq)
    rw [covariance_eq_sub hm1t hm1s,
      show ∫ ω : Ω × Ω, (U₁t * U₁s) ω ∂(P.prod P) = ∫ x,
          ((twoSidedWienerIntegral hpos hneg hind (fbmMovingAverageLp kind σ₁ H₁ t) : Ω → ℝ) *
            (twoSidedWienerIntegral hpos hneg hind (fbmMovingAverageLp kind σ₂ H₂ s) : Ω → ℝ)) x
            ∂P from
        hint_mp (hX.integrable_mul hY),
      hint_mp (hX.integrable one_le_two), hint_mp (hY.integrable one_le_two),
      ← covariance_eq_sub hX hY, twoSidedWienerIntegral_covariance_eq]
  have hcov' : cov[U₁t, fun ω ↦ ρ * U₁s ω + Real.sqrt (1 - ρ ^ 2) * U₂s ω; P.prod P] =
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t := by
    simpa only [bivariateFbm_apply, U₁t, U₁s, U₂s] using hcov
  have hlin : (fun ω ↦ ρ * U₁s ω + Real.sqrt (1 - ρ ^ 2) * U₂s ω) =
      ρ • U₁s + Real.sqrt (1 - ρ ^ 2) • U₂s := rfl
  rw [hlin, covariance_add_right hm1t (hm1s.const_smul ρ) (hm2s.const_smul (Real.sqrt (1 - ρ ^ 2))),
    covariance_smul_right, covariance_smul_right, hc12, mul_zero, add_zero, hc11] at hcov'
  exact hcov'

private lemma two_mul_integral_harmonic_diff_eq_cov {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (kind : BivariateFbmKind) (ρ σ₁ σ₂ s t : ℝ) :
    2 * ∫ y in Ioi (0 : ℝ),
        ((Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
          (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1) *
          bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂).re * y ^ (-(H₁ + H₂ + 1)) =
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t := by
  rw [← inner_fbmMovingAverageLp_eq_cov hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂ s t]
  have hH₁ : 0 < H₁ ∧ H₁ < 1 := ⟨hH₁0, hH₁1⟩
  have hH₂ : 0 < H₂ ∧ H₂ < 1 := ⟨hH₂0, hH₂1⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  cases kind
  · have hae : (fun x : ℝ ↦
        fbmMovingAverageLp .causal σ₁ H₁ t x * fbmMovingAverageLp .causal σ₂ H₂ s x) =ᵐ[volume]
        fun x : ℝ ↦ causalFbmKernel σ₁ H₁ t x * causalFbmKernel σ₂ H₂ s x := by
      simp only [fbmMovingAverageLp_apply, hH₁, hH₂, and_self, ↓reduceDIte]
      filter_upwards [(memLp_causalFbmKernel hH₁0 hH₁1 σ₁ t).coeFn_toLp,
        (memLp_causalFbmKernel hH₂0 hH₂1 σ₂ s).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hae,
      integral_causalFbmKernel_mul_eq_harmonic hH₁0 hH₁1 hH₂0 hH₂1 σ₁ σ₂ t s]
    have hcongr :
        (∫ y in Ioi (0 : ℝ),
          ((Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
            (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1) *
            bivariateFgnSpectralCoeff .causal H₁ H₂ ρ σ₁ σ₂).re * y ^ (-(H₁ + H₂ + 1))) =
        (1 / (2 * Real.pi) * ρ) * ∫ y in Ioi (0 : ℝ),
          ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
            Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))).re *
          (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
            (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
            y ^ (-(H₁ + H₂ + 1))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [bivariateFgnSpectralCoeff_causal_eq hH₁0 hH₁1 hH₂0 hH₂1,
        show (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
            (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1) *
            (((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
              Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
              Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ))) =
          ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
            Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
            Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
              Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))) by push_cast; ring,
        Complex.re_ofReal_mul]
      ring
    rw [hcongr]
    set I := ∫ y in Ioi (0 : ℝ),
      ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
        Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))).re *
      (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
        (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
        y ^ (-(H₁ + H₂ + 1)))
    field_simp [hpi]
  · have hae : (fun x : ℝ ↦
        fbmMovingAverageLp .wellBalanced σ₁ H₁ t x *
          fbmMovingAverageLp .wellBalanced σ₂ H₂ s x) =ᵐ[volume]
        fun x : ℝ ↦ wellBalancedFbmKernel σ₁ H₁ t x * wellBalancedFbmKernel σ₂ H₂ s x := by
      simp only [fbmMovingAverageLp_apply, hH₁, hH₂, and_self, ↓reduceDIte]
      filter_upwards [(memLp_wellBalancedFbmKernel hH₁0 hH₁1 σ₁ t).coeFn_toLp,
        (memLp_wellBalancedFbmKernel hH₂0 hH₂1 σ₂ s).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hae,
      integral_wellBalancedFbmKernel_mul_eq_harmonic hH₁0 hH₁1 hH₂0 hH₂1 σ₁ σ₂ t s]
    have hcongr :
        (∫ y in Ioi (0 : ℝ),
          ((Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
            (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1) *
            bivariateFgnSpectralCoeff .wellBalanced H₁ H₂ ρ σ₁ σ₂).re * y ^ (-(H₁ + H₂ + 1))) =
        (1 / (2 * Real.pi) * ρ) * ∫ y in Ioi (0 : ℝ),
          ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)).re *
          (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
            (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
            y ^ (-(H₁ + H₂ + 1))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [bivariateFgnSpectralCoeff_wellBalanced_eq hH₁0 hH₁1 hH₂0 hH₂1,
        show (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) - 1) *
            (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) - 1) *
            ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
              Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
              Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℝ) : ℂ) =
          ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
            Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
            Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)) : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * t * y) - 1) *
              (Complex.exp (-Complex.I * s * y) - 1)) by ring,
        Complex.re_ofReal_mul]
      ring
    rw [hcongr]
    set I := ∫ y in Ioi (0 : ℝ),
      ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)).re *
      (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
        (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
        y ^ (-(H₁ + H₂ + 1)))
    field_simp [hpi]

/-- **Bochner–Herglotz spectral representation** of discrete-time bivariate fractional Gaussian
noise: for all `H₁, H₂ ∈ (0, 1)` and lag `h : ℤ`, the `h`-th Fourier moment of
`bivariateFgnSpectralDensity` over `(-π, π]` equals `bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h`. -/
theorem integral_exp_mul_bivariateFgnSpectralDensity (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ : ℝ) (h : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
          bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ) =
      (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h : ℂ) := by
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (Complex.I * (h : ℂ) * (y : ℂ)) *
      unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ y
  have hg_int : Integrable g volume := by
    refine (integrable_unfoldedSpectralDensity hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂).mono
      ((by fun_prop : Measurable fun y : ℝ ↦
        Complex.exp (Complex.I * (h : ℂ) * (y : ℂ))).mul
        (measurable_unfoldedSpectralDensity kind H₁ H₂ ρ σ₁ σ₂)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have he : Complex.I * (h : ℂ) * (y : ℂ) = ((h * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [g]
    rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hfubini :
      (∫ μ in Ioc (-Real.pi) Real.pi,
          Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
            bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ) =
        ∫ y : ℝ, g y := by
    have hcongr :
        (fun μ : ℝ ↦ Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
          bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ) =
        fun μ : ℝ ↦ ∑' n : ℤ, g (μ + 2 * Real.pi * (n : ℝ)) :=
      funext fun μ ↦ (tsum_exp_mul_unfolded H₁ H₂ kind ρ σ₁ σ₂ h μ).symm
    have htsum_int := (integral_tsum_of_summable_integral_norm
      (F := fun (n : ℤ) (μ : ℝ) ↦ g (μ + 2 * Real.pi * (n : ℝ)))
      (fun n ↦ (hg_int.comp_add_right (2 * Real.pi * (n : ℝ))).integrableOn)
      (hasSum_setIntegral_Ioc_pi_add_two_pi hg_int.norm).summable).symm
    rw [hcongr, htsum_int]
    exact (hasSum_setIntegral_Ioc_pi_add_two_pi hg_int).tsum_eq
  have hfold : ∫ y : ℝ, g y = ((2 * ∫ y in Ioi (0 : ℝ), (g y).re : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hg_int.integrableOn hg_int.integrableOn]
    have hIic : ∫ y in Iic (0 : ℝ), g y = starRingEnd ℂ (∫ y in Ioi (0 : ℝ), g y) := by
      have hneg := integral_comp_neg_Iic (0 : ℝ) (fun y ↦ g (-y))
      simp only [neg_zero, neg_neg] at hneg
      rw [hneg, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [g, unfoldedSpectralDensity_neg, map_mul, ← Complex.exp_conj, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, map_intCast]
      congr 2; ring
    have hre : (∫ y in Ioi (0 : ℝ), g y).re = ∫ y in Ioi (0 : ℝ), (g y).re := by
      simpa using (Complex.reCLM.integral_comp_comm hg_int.integrableOn).symm
    rw [hIic, add_comm, Complex.add_conj, hre]
  have hIoi_eq :
      2 * ∫ y in Ioi (0 : ℝ), (g y).re =
        bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ 1 ((h : ℝ) + 1) -
          bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ 1 (h : ℝ) := by
    have hcongr :
        (∫ y in Ioi (0 : ℝ), (g y).re) =
          (∫ y in Ioi (0 : ℝ),
            ((Complex.exp (Complex.I * (((h : ℝ) + 1 : ℝ) : ℂ) * (y : ℂ)) - 1) *
              (Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) - 1) *
              bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂).re * y ^ (-(H₁ + H₂ + 1))) -
          (∫ y in Ioi (0 : ℝ),
            ((Complex.exp (Complex.I * ((h : ℝ) : ℂ) * (y : ℂ)) - 1) *
              (Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) - 1) *
              bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂).re * y ^ (-(H₁ + H₂ + 1))) := by
      rw [← integral_sub
        (integrableOn_harmonic_diff_Ioi hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂ ((h : ℝ) + 1) 1)
        (integrableOn_harmonic_diff_Ioi hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂ (h : ℝ) 1)]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have hterm_pos : unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ y =
          bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ * ((y ^ (-(H₁ + H₂ + 1)) : ℝ) : ℂ) := by
        rw [unfoldedSpectralTerm, posRpow_of_pos hy, posRpow_of_nonpos (neg_nonpos.mpr hy.le),
          Complex.ofReal_zero, zero_mul, add_zero, mul_comm, mul_div_assoc, ← Complex.ofReal_div,
          ← Real.rpow_natCast y 2, ← Real.rpow_sub hy, Nat.cast_ofNat]
        congr 3; ring
      have hsq : ((‖1 - Complex.exp (-Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ) =
          (Complex.exp (Complex.I * (y : ℂ)) - 1) * (Complex.exp (-Complex.I * (y : ℂ)) - 1) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        have hconj : starRingEnd ℂ (1 - Complex.exp (-Complex.I * (y : ℂ))) =
            1 - Complex.exp (Complex.I * (y : ℂ)) := by
          simp only [map_sub, map_one, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
            Complex.conj_ofReal, neg_neg]
        rw [hconj]; ring
      have hexp_add : Complex.exp (Complex.I * (((h : ℝ) + 1 : ℝ) : ℂ) * (y : ℂ)) =
          Complex.exp (Complex.I * (h : ℂ) * (y : ℂ)) * Complex.exp (Complex.I * (y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hgy : g y =
          (((Complex.exp (Complex.I * (((h : ℝ) + 1 : ℝ) : ℂ) * (y : ℂ)) - 1) *
              (Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) - 1) -
            (Complex.exp (Complex.I * ((h : ℝ) : ℂ) * (y : ℂ)) - 1) *
              (Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (y : ℂ)) - 1)) *
            bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂) * ((y ^ (-(H₁ + H₂ + 1)) : ℝ) : ℂ) := by
        dsimp [g]; rw [unfoldedSpectralDensity, hterm_pos, hsq, hexp_add]
        simp only [mul_one]
        ring
      rw [hgy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        sub_mul, Complex.sub_re, sub_mul]
    rw [hcongr, mul_sub,
      two_mul_integral_harmonic_diff_eq_cov hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂ 1 ((h : ℝ) + 1),
      two_mul_integral_harmonic_diff_eq_cov hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂ 1 (h : ℝ)]
  have hfgn : bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ 1 ((h : ℝ) + 1) -
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ 1 (h : ℝ) =
      bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h := by
    simp only [bivariateFbmCov_apply, bivariateFgnCov_apply]
    rw [show (h : ℝ) + 1 - 1 = (h : ℝ) by ring]; ring
  rw [hfubini, hfold, hIoi_eq, hfgn]

/-! ### 5. Summable `ℓ¹(ℤ)` Fourier Series Inversion -/

/-- When `H₁ + H₂ < 1`, the bivariate fGn cross-covariances are `ℓ¹(ℤ)`-summable. -/
theorem summable_bivariateFgnCov_of_add_lt_one (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH : H₁ + H₂ < 1) (ρ σ₁ σ₂ : ℝ) :
    Summable (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂) := by
  have hnat : ∀ (H₁' H₂' σ₁' σ₂' : ℝ), H₁' + H₂' < 1 →
      Summable (fun h : ℕ ↦ bivariateFgnCov kind H₁' H₂' ρ σ₁' σ₂' h) := by
    intro H₁' H₂' σ₁' σ₂' hH'
    have hpow : Summable (fun h : ℕ ↦ (h : ℝ) ^ (H₁' + H₂' - 2)) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 - (H₁' + H₂'))).congr fun h ↦ by
        rw [← Real.rpow_neg (Nat.cast_nonneg h)]; congr 1; ring
    obtain ⟨C, hC⟩ := (isBigO_bivariateFgnCov kind H₁' H₂' ρ σ₁' σ₂').bound
    have hC0 : 0 ≤ C := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hC
      have hpos : 0 < ‖((max N 1 : ℕ) : ℝ) ^ (H₁' + H₂' - 2)‖ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hN (max N 1) (le_max_left _ _))) hpos
    refine Summable.of_norm_bounded_eventually_nat (hpow.mul_left C) ?_
    filter_upwards [hC] with h hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg h) _)]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat H₁ H₂ σ₁ σ₂ hH, ?_⟩
  rw [show (fun h : ℕ ↦ bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (-(h : ℤ))) =
      fun h : ℕ ↦ bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ h from
    funext fun h ↦ bivariateFgnCov_neg_swap kind H₂ H₁ ρ σ₂ σ₁ h]
  exact hnat H₂ H₁ σ₂ σ₁ (by linarith)

private lemma continuousAt_posRpow {β u : ℝ} (hu : u ≠ 0) : ContinuousAt (posRpow β) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) u).congr
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ (posRpow_of_nonpos hx.le).symm)
  · exact (continuousAt_id.rpow_const (Or.inl hgt.ne')).congr
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hx ↦ (posRpow_of_pos hx).symm)

private lemma continuousOn_bivariateFgnSpectralDensity_Ioo {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₂0 : 0 < H₂) (kind : BivariateFbmKind) (ρ σ₁ σ₂ : ℝ) :
    ContinuousOn (bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂) (Ioo 0 (2 * Real.pi)) := by
  refine (by fun_prop : Continuous fun μ : ℝ ↦
      ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ)).continuousOn.mul ?_
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨μ₀, hμ₀⟩
  let a : ℝ := μ₀ / 2
  let b : ℝ := (μ₀ + 2 * Real.pi) / 2
  have ha0 : 0 < a := half_pos hμ₀.1
  have hb2pi : b < 2 * Real.pi := by dsimp [b]; linarith [hμ₀.2]
  set c := bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂
  let u : ℤ → ℝ := fun n ↦
    if n = 0 then ‖c‖ * a ^ (-(H₁ + H₂ + 1))
    else if n = -1 then ‖c‖ * (2 * Real.pi - b) ^ (-(H₁ + H₂ + 1))
    else ‖c‖ * Real.pi ^ (-(H₁ + H₂ + 1)) * ((n.natAbs : ℝ) ^ (H₁ + H₂ + 1))⁻¹
  have hu_sum : Summable u := by
    refine ((summable_int_natAbs_rpow (by linarith : 1 < H₁ + H₂ + 1)).mul_left
      (‖c‖ * Real.pi ^ (-(H₁ + H₂ + 1)))).congr_cofinite ?_
    have hfin : ({n : ℤ | n ≠ 0 ∧ n ≠ -1}ᶜ).Finite :=
      (Set.toFinite ({0, -1} : Set ℤ)).subset fun n hn ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hn; exact hn
    filter_upwards [Filter.mem_cofinite.mpr hfin] with n ⟨hn1, hn2⟩
    simp [u, hn1, hn2, mul_assoc]
  have hne : ∀ n : ℤ, ∀ μ ∈ Icc a b, μ + 2 * Real.pi * (n : ℝ) ≠ 0 := fun n μ hμ ↦ by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      nlinarith [hμ.2, Real.pi_pos, hb2pi]
    · simp only [Int.cast_zero, mul_zero, add_zero]; exact (ha0.trans_le hμ.1).ne'
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hn
      nlinarith [hμ.1, Real.pi_pos, ha0]
  have hcont_term : ∀ n : ℤ,
      ContinuousOn (fun μ : ℝ ↦ bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n) (Icc a b) := by
    intro n μ hμ
    have hshift : ContinuousAt (fun x : ℝ ↦ x + 2 * Real.pi * (n : ℝ)) μ := by fun_prop
    have hp1 : ContinuousAt (fun x : ℝ ↦ posRpow (1 - H₁ - H₂) (x + 2 * Real.pi * (n : ℝ))) μ :=
      ContinuousAt.comp (f := fun x : ℝ ↦ x + 2 * Real.pi * (n : ℝ))
        (continuousAt_posRpow (β := 1 - H₁ - H₂) (hne n μ hμ)) hshift
    have hp2 : ContinuousAt
        (fun x : ℝ ↦ posRpow (1 - H₁ - H₂) (-(x + 2 * Real.pi * (n : ℝ)))) μ :=
      ContinuousAt.comp (f := fun x : ℝ ↦ -(x + 2 * Real.pi * (n : ℝ)))
        (continuousAt_posRpow (β := 1 - H₁ - H₂) (neg_ne_zero.mpr (hne n μ hμ))) hshift.neg
    exact ((((Complex.continuous_ofReal.continuousAt.comp hp1).mul continuousAt_const).add
      ((Complex.continuous_ofReal.continuousAt.comp hp2).mul continuousAt_const)).div
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ (((x + 2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) μ)
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hne n μ hμ)))).continuousWithinAt
  have hle_term : ∀ n : ℤ, ∀ μ ∈ Icc a b,
      ‖bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n‖ ≤ u n := fun n μ hμ ↦ by
    by_cases hn0 : n = 0
    · subst hn0
      have hterm0 : bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ 0 =
          unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ := by
        simp [bivariateFgnSpectralTerm_apply, unfoldedSpectralTerm]
      rw [hterm0]; simp only [u, ↓reduceIte]
      exact norm_unfoldedSpectralTerm_le_rpow_of_le hH₁0 hH₂0 kind ρ σ₁ σ₂ ha0
        (le_trans hμ.1 (le_abs_self μ))
    · by_cases hn1 : n = -1
      · subst hn1
        have hterm1 : bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ (-1) =
            unfoldedSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ (μ - 2 * Real.pi) := by
          simp [bivariateFgnSpectralTerm_apply, unfoldedSpectralTerm, sub_eq_add_neg]
        rw [hterm1]; simp only [u, show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte]
        exact norm_unfoldedSpectralTerm_le_rpow_of_le hH₁0 hH₂0 kind ρ σ₁ σ₂
          (sub_pos.mpr hb2pi) (by linarith [hμ.2, neg_le_abs (μ - 2 * Real.pi)])
      · simp only [u, hn0, hn1, ↓reduceIte]
        have hn_pos : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
        have hlow : Real.pi * (n.natAbs : ℝ) ≤ |μ + 2 * Real.pi * (n : ℝ)| := by
          rcases lt_or_gt_of_ne hn0 with hn_neg | hn_gt
          · have h1 : (2 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast (by omega : 2 ≤ n.natAbs)
            rw [show (n : ℝ) = -(n.natAbs : ℝ) by
              rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hn_neg.le, Int.cast_neg, neg_neg]]
            nlinarith [hμ.2, hb2pi, h1, Real.pi_pos,
              neg_le_abs (μ + 2 * Real.pi * -(n.natAbs : ℝ))]
          · rw [show (n : ℝ) = (n.natAbs : ℝ) by
              rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn_gt.le]]
            nlinarith [hμ.1, ha0, hn_pos, Real.pi_pos,
              le_abs_self (μ + 2 * Real.pi * (n.natAbs : ℝ))]
        exact norm_bivariateFgnSpectralTerm_le_of_le hH₁0 hH₂0 kind ρ σ₁ σ₂ μ hn0 hlow
  exact ContinuousAt.comp
    (g := fun μ : ℝ ↦ ∑' n : ℤ, bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n)
    ((continuousOn_tsum hcont_term hu_sum hle_term).continuousAt
      (Icc_mem_nhds (by dsimp [a]; linarith [hμ₀.1]) (by dsimp [b]; linarith [hμ₀.2])))
    continuous_subtypeVal.continuousAt

/-- **Fourier-series inversion under `ℓ¹(ℤ)` summability:** whenever `H₁, H₂ ∈ (0, 1)` and
`bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂` is summable over `ℤ`, the spectral density equals its
Fourier series pointwise at every frequency `μ ∉ 2πℤ`. -/
theorem bivariateFgnSpectralDensity_eq_tsum_of_summable (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ σ₁ σ₂ : ℝ} (hsum : Summable (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂))
    {μ : ℝ} (hμ : ∀ k : ℤ, μ ≠ 2 * Real.pi * (k : ℝ)) :
    bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∑' h : ℤ,
          Complex.exp (-Complex.I * (h : ℂ) * (μ : ℂ)) *
            (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f : ℝ → ℂ := bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂
  have hf_per : Function.Periodic f (2 * Real.pi) :=
    bivariateFgnSpectralDensity_periodic kind H₁ H₂ ρ σ₁ σ₂
  let F : AddCircle (2 * Real.pi) → ℂ := hf_per.lift
  let c : ℤ → ℂ := fun k ↦
    (1 / (2 * (Real.pi : ℂ))) * (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (-k) : ℂ)
  let G : AddCircle (2 * Real.pi) → ℂ := fun x ↦ ∑' k : ℤ, AddCircle.fourier k x • c k
  have hc_sum : Summable (fun k : ℤ ↦ ‖c k‖) := by
    have hnorm : (fun k : ℤ ↦ ‖c k‖) =
        fun k : ℤ ↦ (1 / (2 * Real.pi)) * ‖bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (-k)‖ := by
      ext k
      simp only [c, norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    rw [hnorm]
    exact (((Equiv.neg ℤ).summable_iff.mpr hsum).norm).mul_left _
  have hF_lift : F = AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f := by
    ext x
    let z := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) x
    have hz : (z.val : AddCircle (2 * Real.pi)) = x := by
      simpa [z, AddCircle.equivIoc] using
        (QuotientAddGroup.equivIocMod_symm_apply Real.two_pi_pos (-Real.pi) z).symm.trans
          ((QuotientAddGroup.equivIocMod Real.two_pi_pos (-Real.pi)).symm_apply_apply x)
    rw [← hz, AddCircle.liftIoc_coe_apply z.property]
    exact hf_per.lift_coe z.val
  have hF_int : Integrable F AddCircle.haarAddCircle := by
    have hint_Ioc : IntegrableOn f (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) volume := by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
      exact integrableOn_bivariateFgnSpectralDensity_Ioc kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂
    rw [hF_lift]
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hint_Ioc).memLp_liftIoc).haarAddCircle
  have hG_cont : Continuous G :=
    continuous_tsum (fun k ↦ (AddCircle.fourier k).continuous.smul continuous_const) hc_sum
      fun k x ↦ by
        rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeff F n = AddCircle.fourierCoeff G n := fun n ↦ by
    rw [AddCircle.fourierCoeff_tsum_fourier_smul hc_sum,
      AddCircle.fourierCoeff_eq_intervalIntegral F n (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hcongr :
        (∫ x in Ioc (-Real.pi) Real.pi,
            AddCircle.fourier (-n) (x : AddCircle (2 * Real.pi)) •
              F (x : AddCircle (2 * Real.pi))) =
          ∫ x in Ioc (-Real.pi) Real.pi,
            Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) * f x := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      dsimp only [F]
      rw [AddCircle.fourier_coe_apply, hf_per.lift_coe, smul_eq_mul]
      congr 2
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne]
    rw [hcongr, integral_exp_mul_bivariateFgnSpectralDensity kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ (-n)]
    simp [c]
  have hae_vol : F =ᵐ[volume] G := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne').mpr
      (hF_int.ae_eq_of_forall_fourierCoeff_eq
        (hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hcoeff)
  have hae_Ioc : f =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      (fun x : ℝ ↦ G (x : AddCircle (2 * Real.pi))) := by
    have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    rw [zero_add] at hmp
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_vol] with x hx
    simpa only [F, hf_per.lift_coe] using hx
  have heqOn : EqOn f (fun x : ℝ ↦ G (x : AddCircle (2 * Real.pi))) (Ioo 0 (2 * Real.pi)) :=
    Measure.eqOn_Ioo_of_ae_eq volume
      (hae_Ioc.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)))
      (continuousOn_bivariateFgnSpectralDensity_Ioo hH₁0 hH₂0 kind ρ σ₁ σ₂)
      (hG_cont.comp (AddCircle.continuous_mk' _)).continuousOn
  let k : ℤ := ⌊μ / (2 * Real.pi)⌋
  let μ₀ : ℝ := μ - 2 * Real.pi * (k : ℝ)
  have hμ₀_mem : μ₀ ∈ Ioo 0 (2 * Real.pi) := by
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ μ := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
    have h2 : μ < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
    exact ⟨lt_of_le_of_ne (by linarith) fun h0 ↦ hμ k (by linarith [h0]), by linarith⟩
  have hcoe_eq : (μ₀ : AddCircle (2 * Real.pi)) = (μ : AddCircle (2 * Real.pi)) := by
    rw [show μ = μ₀ + k • (2 * Real.pi) by dsimp [μ₀]; simp only [zsmul_eq_mul]; ring,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero,
      add_zero]
  have hf_shift : f μ = f μ₀ :=
    (hf_per.sub_int_mul_eq k (x := μ)).symm.trans
      (by simp only [μ₀, mul_comm (k : ℝ) (2 * Real.pi)])
  have hG_eq : G (μ : AddCircle (2 * Real.pi)) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∑' h : ℤ,
          Complex.exp (-Complex.I * (h : ℂ) * (μ : ℂ)) *
            (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h : ℂ) := by
    dsimp only [G]
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    dsimp only [c]
    rw [Equiv.neg_apply, neg_neg, smul_eq_mul, AddCircle.fourier_coe_apply]
    have hexp : 2 * Real.pi * Complex.I * ((-h : ℤ) : ℂ) * (μ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (h : ℂ) * (μ : ℂ) := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne]
    rw [hexp]; ring
  exact hf_shift.trans ((heqOn hμ₀_mem).trans ((congrArg G hcoe_eq).trans hG_eq))

/-! ### 6. Small-Frequency Power-Law Asymptotics -/

private lemma nhdsNE_zero_eq_sup : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
  have hcompl : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      ne_iff_lt_or_gt]
  rw [hcompl, nhdsWithin_union]

private lemma tendsto_norm_one_sub_cexp_div_sq :
    Tendsto (fun μ : ℝ ↦ ‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 / μ ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
  have hsin : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Real.sin_zero, zero_add, sub_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul,
      mul_comm] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hhalf : Tendsto (fun μ : ℝ ↦ μ / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((by fun_prop : Continuous fun μ : ℝ ↦ μ / 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds |> fun h ↦ by simpa using h,
        by filter_upwards [self_mem_nhdsWithin] with μ hμ; exact div_ne_zero hμ two_ne_zero⟩
  have hsq := (hsin.comp hhalf).pow 2
  rw [one_pow] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ 0)
  have hcos : 1 - Real.cos μ = 2 * (Real.sin (μ / 2)) ^ 2 := by
    have h := Real.cos_two_mul (μ / 2)
    rw [show 2 * (μ / 2) = μ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (μ / 2)]
  rw [norm_one_sub_cexp_neg_I_sq, hcos]
  dsimp only [Function.comp_apply]
  field_simp [hμ]

private lemma tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun μ : ℝ ↦ μ ^ a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow ha.ne'] using
    ((Real.continuous_rpow_const ha.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds

/-- Small-frequency power-law asymptotic as `μ → 0⁺` for `H₁, H₂ > 0`. -/
theorem tendsto_bivariateFgnSpectralDensity_nhdsGT_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) :
    Tendsto
      (fun μ : ℝ ↦
        bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ /
          ((μ ^ (-(H₁ + H₂ - 1)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂)) := by
  set c := bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂
  let M : ℝ := ∑' n : ℤ, if n = 0 then 0 else
    ‖c‖ * Real.pi ^ (-(H₁ + H₂ + 1)) * ((n.natAbs : ℝ) ^ (H₁ + H₂ + 1))⁻¹
  have hM_sum : Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else
      ‖c‖ * Real.pi ^ (-(H₁ + H₂ + 1)) * ((n.natAbs : ℝ) ^ (H₁ + H₂ + 1))⁻¹) :=
    ((summable_int_natAbs_rpow (by linarith : 1 < H₁ + H₂ + 1)).mul_left
      (‖c‖ * Real.pi ^ (-(H₁ + H₂ + 1)))).of_norm_bounded fun n ↦ by
      split_ifs
      · rw [norm_zero]; positivity
      · rw [Real.norm_of_nonneg (by positivity)]
  have hnorm_gt :
      Tendsto (fun μ : ℝ ↦ ‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 / μ ^ 2)
        (𝓝[>] 0) (𝓝 1) :=
    tendsto_norm_one_sub_cexp_div_sq.mono_left (nhdsWithin_mono 0 fun _ (hμ : 0 < _) ↦ hμ.ne')
  have hmain_lim : Tendsto
      (fun μ : ℝ ↦ ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 / μ ^ 2 : ℝ) : ℂ) * c)
      (𝓝[>] 0) (𝓝 c) := by
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_gt).mul tendsto_const_nhds
  have htail_lim : Tendsto
      (fun μ : ℝ ↦
        ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
          (∑' n : ℤ, if n = 0 then 0 else
            bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n) /
          ((μ ^ (-(H₁ + H₂ - 1)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have hratio : Tendsto (fun μ : ℝ ↦
        (‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 / μ ^ 2) * μ ^ (1 + H₁ + H₂) * M)
        (𝓝[>] 0) (𝓝 (1 * 0 * M)) :=
      (hnorm_gt.mul (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 1 + H₁ + H₂))).mul
        tendsto_const_nhds
    rw [one_mul, zero_mul] at hratio
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hratio
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with μ ⟨hμ0, hμπ⟩
    have htail_bound :
        ‖∑' n : ℤ, if n = 0 then 0 else bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ n‖ ≤ M :=
      tsum_of_norm_bounded hM_sum.hasSum fun n ↦ by
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte]
          have hn_pos : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
          exact norm_bivariateFgnSpectralTerm_le_of_le hH₁0 hH₂0 kind ρ σ₁ σ₂ μ hn0
            (pi_mul_natAbs_le_abs_add_two_pi
              (by nlinarith [abs_of_pos hμ0, hμπ, Real.pi_pos, hn_pos]))
    have hden_pos : 0 < μ ^ (-(H₁ + H₂ - 1)) := Real.rpow_pos_of_pos hμ0 _
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    have hpow_eq : μ ^ 2 / μ ^ (-(H₁ + H₂ - 1)) = μ ^ (1 + H₁ + H₂) := by
      rw [← Real.rpow_natCast μ 2, ← Real.rpow_sub hμ0, Nat.cast_ofNat]; congr 1; ring
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htail_bound (sq_nonneg _))
      hden_pos.le).trans_eq ?_
    rw [← hpow_eq]; field_simp [hμ0.ne', hden_pos.ne']
  have hsum_lim := hmain_lim.add htail_lim
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  have hterm_sum :=
    (summable_bivariateFgnSpectralTerm kind hH₁0 hH₂0 ρ σ₁ σ₂ μ).tsum_eq_add_tsum_ite 0
  have h0 :
      ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
          bivariateFgnSpectralTerm kind H₁ H₂ ρ σ₁ σ₂ μ 0 /
          ((μ ^ (-(H₁ + H₂ - 1)) : ℝ) : ℂ) =
        ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 / μ ^ 2 : ℝ) : ℂ) * c := by
    rw [bivariateFgnSpectralTerm_apply, Int.cast_zero, mul_zero, add_zero,
      posRpow_of_pos hμ, posRpow_of_nonpos (neg_nonpos.mpr hμ.le), Complex.ofReal_zero,
      zero_mul, add_zero, show -(H₁ + H₂ - 1) = 1 - H₁ - H₂ by ring,
      show bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂ = c from rfl]
    have hpow_ne : (μ ^ (1 - H₁ - H₂) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    have hsq_ne : (μ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hμ.ne'
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hpow_ne, Complex.ofReal_ne_zero.mpr hsq_ne]
  rw [bivariateFgnSpectralDensity_apply, hterm_sum, mul_add, add_div, h0]

/-- Small-frequency power-law asymptotic as `μ → 0⁻` for `H₁, H₂ > 0`. -/
theorem tendsto_bivariateFgnSpectralDensity_nhdsLT_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) :
    Tendsto
      (fun μ : ℝ ↦
        bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ /
          ((((-μ) ^ (-(H₁ + H₂ - 1)) : ℝ) : ℂ)))
      (𝓝[<] 0) (𝓝 (starRingEnd ℂ (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂))) := by
  have hneg : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_neg : Continuous (fun x : ℝ ↦ -x)).continuousAt
            (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ < 0); exact neg_pos.mpr hμ⟩
  refine ((Complex.continuous_conj.continuousAt.tendsto.comp
    (tendsto_bivariateFgnSpectralDensity_nhdsGT_zero kind hH₁0 hH₂0 ρ σ₁ σ₂)).comp hneg).congr
    fun μ ↦ ?_
  simp only [Function.comp_apply, map_div₀, Complex.conj_ofReal, bivariateFgnSpectralDensity_neg,
    Complex.conj_conj]

/-- Small-frequency power-law asymptotic of the real part as `μ → 0` (`μ ≠ 0`) for `H₁, H₂ > 0`. -/
theorem tendsto_re_bivariateFgnSpectralDensity_nhdsNE_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) :
    Tendsto
      (fun μ : ℝ ↦
        (bivariateFgnSpectralDensity kind H₁ H₂ ρ σ₁ σ₂ μ).re / |μ| ^ (-(H₁ + H₂ - 1)))
      (𝓝[≠] 0) (𝓝 (bivariateFgnSpectralCoeff kind H₁ H₂ ρ σ₁ σ₂).re) := by
  rw [nhdsNE_zero_eq_sup, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have h1 := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_bivariateFgnSpectralDensity_nhdsLT_zero kind hH₁0 hH₂0 ρ σ₁ σ₂)
    rw [Complex.conj_re] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ < 0)
    simp only [Function.comp_apply, abs_of_neg hμ, Complex.div_ofReal_re]
  · refine (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_bivariateFgnSpectralDensity_nhdsGT_zero kind hH₁0 hH₂0 ρ σ₁ σ₂)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    simp only [Function.comp_apply, abs_of_pos hμ, Complex.div_ofReal_re]

/-- Small-frequency power-law asymptotic on the diagonal `H₁ = H₂ = H > 0` as `μ → 0`
(`μ ≠ 0`). -/
theorem tendsto_bivariateFgnSpectralDensity_self_nhdsNE_zero (kind : BivariateFbmKind)
    {H : ℝ} (hH0 : 0 < H) (ρ σ₁ σ₂ : ℝ) :
    Tendsto
      (fun μ : ℝ ↦
        bivariateFgnSpectralDensity kind H H ρ σ₁ σ₂ μ / ((|μ| ^ (-(2 * H - 1)) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (bivariateFgnSpectralCoeff kind H H ρ σ₁ σ₂)) := by
  have hconj : starRingEnd ℂ (bivariateFgnSpectralCoeff kind H H ρ σ₁ σ₂) =
      bivariateFgnSpectralCoeff kind H H ρ σ₁ σ₂ := by
    cases kind
    · simp only [bivariateFgnSpectralCoeff_apply, sub_self, mul_zero, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, Complex.conj_ofReal]
    · simp only [bivariateFgnSpectralCoeff_apply, Complex.conj_ofReal]
  rw [nhdsNE_zero_eq_sup, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have h1 := tendsto_bivariateFgnSpectralDensity_nhdsLT_zero kind hH0 hH0 ρ σ₁ σ₂
    rw [hconj] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ < 0)
    rw [abs_of_neg hμ, show H + H = 2 * H by ring]
  · have h1 := tendsto_bivariateFgnSpectralDensity_nhdsGT_zero kind hH0 hH0 ρ σ₁ σ₂
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    rw [abs_of_pos hμ, show H + H = 2 * H by ring]

end ProbabilityTheory
