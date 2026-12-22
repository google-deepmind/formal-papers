module

public import PaperLib.Probability.BivariateFractionalBrownian.MovingAverageKernels
public import PaperLib.Probability.BivariateFractionalBrownian.TwoSidedWiener
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Sign

import PaperLib.Probability.BivariateFractionalBrownian.FractionalIntegrals
import PaperLib.Probability.BivariateFractionalBrownian.MovingAveragePlancherel
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Moving-Average Bivariate Fractional Brownian Motion, Fractional Gaussian Noise, and Covariance

This module constructs causal and well-balanced moving-average bivariate fractional Brownian motion
(fBm) and discrete-time bivariate fractional Gaussian noise (fGn) on the product of two two-sided
Wiener probability spaces, evaluates their exact auto- and cross-covariance functions across the
entire Hurst square `(H₁, H₂) ∈ (0, 1)²` (including the logarithmic critical line `H₁ + H₂ = 1`),
proves joint Gaussianity and marginal weak stationarity of bivariate fGn, and establishes the exact
power-law large-lag asymptotics and `O(h^{H₁ + H₂ - 2})` decay of the increment cross-covariances
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.BivariateFbmKind`: causal vs. well-balanced moving-average parameterization.
* `ProbabilityTheory.bivariateFbmRho`, `ProbabilityTheory.bivariateFbmEta`,
  `ProbabilityTheory.bivariateFbmWeight`: symmetric cross-correlation coefficient, causal
  asymmetry coefficient, and signed lag weight (including the logarithmic term on `H₁ + H₂ = 1`).
* `ProbabilityTheory.bivariateFbmCov`, `ProbabilityTheory.bivariateFgnCov`: closed-form covariance
  kernels of bivariate fBm and discrete-time bivariate fGn.
* `ProbabilityTheory.fbmMovingAverageLp`, `ProbabilityTheory.bivariateFbm`,
  `ProbabilityTheory.bivariateFgn`: `L²(ℝ)` moving-average kernel element and the resulting
  continuous-time bivariate fBm and discrete-time bivariate fGn processes.
* `ProbabilityTheory.bivariateFbm_integral_eq_zero`,
  `ProbabilityTheory.bivariateFbm_covariance_fst_fst`,
  `ProbabilityTheory.bivariateFbm_covariance_snd_snd`,
  `ProbabilityTheory.bivariateFbm_covariance_fst_snd`,
  `ProbabilityTheory.bivariateFbm_covariance_snd_fst`: zero mean and exact covariance formulas for
  moving-average bivariate fBm.
* `ProbabilityTheory.bivariateFgn_isGaussianProcess`,
  `ProbabilityTheory.bivariateFgn_fst_isWeaklyStationary`,
  `ProbabilityTheory.bivariateFgn_snd_isWeaklyStationary`,
  `ProbabilityTheory.bivariateFgn_covariance_fst_fst`,
  `ProbabilityTheory.bivariateFgn_covariance_snd_snd`,
  `ProbabilityTheory.bivariateFgn_covariance_fst_snd`,
  `ProbabilityTheory.bivariateFgn_covariance_snd_fst`: joint Gaussianity, marginal weak
  stationarity, and exact lag-`t - s` covariance structure of bivariate fGn.
* `ProbabilityTheory.bivariateFgnCov_neg_swap`, `ProbabilityTheory.bivariateFgnAsymptoticConst`,
  `ProbabilityTheory.tendsto_bivariateFgnCov_asymptotic`,
  `ProbabilityTheory.isBigO_bivariateFgnCov`: lag-reflection symmetry, asymptotic prefactor,
  exact power-law limit as `h → ∞`, and `O(h^{H₁ + H₂ - 2})` upper bound.

## References

* Hubert Woszczek, Agnieszka Wylomanska, *Cyclic fractional Gaussian noise: time and frequency
  domain properties*, arXiv:2604.22813 (2026) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Cross-Correlation, Asymmetry, Weight, and Covariance Functions -/

/-- Parameterization kind for moving-average bivariate fractional Brownian motion:
`causal` selects the one-sided Mandelbrot–Van Ness kernel and `wellBalanced` selects the
odd-symmetric two-sided kernel. -/
inductive BivariateFbmKind : Type
  /-- Causal (one-sided) moving-average representation. -/
  | causal
  /-- Well-balanced (odd-symmetric) moving-average representation. -/
  | wellBalanced
  deriving DecidableEq, Repr

/-- Symmetric cross-correlation coefficient `ρ₁₂` of moving-average bivariate fractional Brownian
motion with Hurst parameters `H₁, H₂` and driving noise correlation `ρ`. -/
noncomputable def bivariateFbmRho (kind : BivariateFbmKind) (H₁ H₂ ρ : ℝ) : ℝ :=
  match kind with
  | .causal =>
    ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
      (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) * Real.pi / 2)) *
      Real.cos ((H₂ - H₁) * Real.pi / 2)
  | .wellBalanced =>
    ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
      (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) * Real.pi / 2))

theorem bivariateFbmRho_def :
    bivariateFbmRho = fun kind H₁ H₂ ρ ↦
      match kind with
      | .causal =>
        ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) * Real.pi / 2)) *
          Real.cos ((H₂ - H₁) * Real.pi / 2)
      | .wellBalanced =>
        ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) * Real.pi / 2)) := by
  rfl

@[simp, grind =]
theorem bivariateFbmRho_apply (kind : BivariateFbmKind) (H₁ H₂ ρ : ℝ) :
    bivariateFbmRho kind H₁ H₂ ρ =
      match kind with
      | .causal =>
        ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) * Real.pi / 2)) *
          Real.cos ((H₂ - H₁) * Real.pi / 2)
      | .wellBalanced =>
        ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) * Real.pi / 2)) := by
  rfl

/-- At equal Hurst parameters `H₁ = H₂ = H ∈ (0, 1)`, `bivariateFbmRho kind H H ρ` equals `ρ`. -/
theorem bivariateFbmRho_self {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (kind : BivariateFbmKind)
    (ρ : ℝ) : bivariateFbmRho kind H H ρ = ρ := by
  have hΓ : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hprod : 0 < Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) := mul_pos hΓ hsin
  have hrad : Real.Gamma (2 * H + 1) * Real.Gamma (2 * H + 1) *
      Real.sin (Real.pi * H) * Real.sin (Real.pi * H) =
      (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) ^ 2 := by ring
  cases kind <;> simp only [bivariateFbmRho_apply, hrad, Real.sqrt_sq hprod.le,
    show H + H + 1 = 2 * H + 1 by ring, show (H + H) * Real.pi / 2 = Real.pi * H by ring,
    sub_self, zero_mul, zero_div, Real.cos_zero, mul_one, mul_div_cancel_right₀ ρ hprod.ne']

/-- Symmetry of `bivariateFbmRho` under swapping `H₁` and `H₂`. -/
theorem bivariateFbmRho_comm (kind : BivariateFbmKind) (H₁ H₂ ρ : ℝ) :
    bivariateFbmRho kind H₂ H₁ ρ = bivariateFbmRho kind H₁ H₂ ρ := by
  have hrad : Real.Gamma (2 * H₂ + 1) * Real.Gamma (2 * H₁ + 1) *
      Real.sin (Real.pi * H₂) * Real.sin (Real.pi * H₁) =
      Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂) := by ring
  have hcos : Real.cos ((H₁ - H₂) * Real.pi / 2) = Real.cos ((H₂ - H₁) * Real.pi / 2) := by
    rw [show (H₁ - H₂) * Real.pi / 2 = -((H₂ - H₁) * Real.pi / 2) by ring, Real.cos_neg]
  cases kind <;> simp only [bivariateFbmRho_apply, hrad, add_comm H₂ H₁, hcos]

/-- Time-reversal asymmetry coefficient `η₁₂` of moving-average bivariate fractional Brownian
motion: zero for the well-balanced representation, and given by the sine phase formula (with its
logarithmic limit on the critical line `H₁ + H₂ = 1`) for the causal representation. -/
noncomputable def bivariateFbmEta (kind : BivariateFbmKind) (H₁ H₂ ρ : ℝ) : ℝ :=
  match kind with
  | .wellBalanced => 0
  | .causal =>
    if H₁ + H₂ = 1 then
      (2 * ρ / Real.pi) *
        Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
          Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) *
        Real.sin ((H₂ - H₁) * Real.pi / 2)
    else
      -ρ *
        Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
          Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
        (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) * Real.pi / 2)) *
        Real.sin ((H₂ - H₁) * Real.pi / 2)

theorem bivariateFbmEta_def :
    bivariateFbmEta = fun kind H₁ H₂ ρ ↦
      match kind with
      | .wellBalanced => 0
      | .causal =>
        if H₁ + H₂ = 1 then
          (2 * ρ / Real.pi) *
            Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
              Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) *
            Real.sin ((H₂ - H₁) * Real.pi / 2)
        else
          -ρ *
            Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
              Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
            (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) * Real.pi / 2)) *
            Real.sin ((H₂ - H₁) * Real.pi / 2) := by
  rfl

@[simp, grind =]
theorem bivariateFbmEta_apply (kind : BivariateFbmKind) (H₁ H₂ ρ : ℝ) :
    bivariateFbmEta kind H₁ H₂ ρ =
      match kind with
      | .wellBalanced => 0
      | .causal =>
        if H₁ + H₂ = 1 then
          (2 * ρ / Real.pi) *
            Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
              Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) *
            Real.sin ((H₂ - H₁) * Real.pi / 2)
        else
          -ρ *
            Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
              Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) /
            (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) * Real.pi / 2)) *
            Real.sin ((H₂ - H₁) * Real.pi / 2) := by
  rfl

/-- At equal Hurst parameters `H₁ = H₂ = H`, the asymmetry coefficient `bivariateFbmEta`
vanishes. -/
theorem bivariateFbmEta_self_eq_zero (kind : BivariateFbmKind) (H ρ : ℝ) :
    bivariateFbmEta kind H H ρ = 0 := by
  cases kind <;> simp [bivariateFbmEta_apply]

/-- Antisymmetry of `bivariateFbmEta` under swapping `H₁` and `H₂`. -/
theorem bivariateFbmEta_swap (kind : BivariateFbmKind) (H₁ H₂ ρ : ℝ) :
    bivariateFbmEta kind H₂ H₁ ρ = -bivariateFbmEta kind H₁ H₂ ρ := by
  cases kind
  · have hrad : Real.Gamma (2 * H₂ + 1) * Real.Gamma (2 * H₁ + 1) *
        Real.sin (Real.pi * H₂) * Real.sin (Real.pi * H₁) =
        Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
          Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂) := by ring
    have hsin : Real.sin ((H₁ - H₂) * Real.pi / 2) = -Real.sin ((H₂ - H₁) * Real.pi / 2) := by
      rw [show (H₁ - H₂) * Real.pi / 2 = -((H₂ - H₁) * Real.pi / 2) by ring, Real.sin_neg]
    simp only [bivariateFbmEta_apply, hrad, add_comm H₂ H₁, hsin]
    split_ifs <;> ring
  · simp

/-- Lag weight function `w₁₂(u)` entering the covariance of bivariate fractional Brownian motion,
incorporating the logarithmic factor `log |u|` when `H₁ + H₂ = 1`. -/
noncomputable def bivariateFbmWeight (kind : BivariateFbmKind) (H₁ H₂ ρ u : ℝ) : ℝ :=
  if H₁ + H₂ = 1 then
    bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ * Real.sign u * Real.log |u|
  else
    bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ * Real.sign u

theorem bivariateFbmWeight_def :
    bivariateFbmWeight = fun kind H₁ H₂ ρ u ↦
      if H₁ + H₂ = 1 then
        bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ * Real.sign u * Real.log |u|
      else
        bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ * Real.sign u := by
  rfl

@[simp, grind =]
theorem bivariateFbmWeight_apply (kind : BivariateFbmKind) (H₁ H₂ ρ u : ℝ) :
    bivariateFbmWeight kind H₁ H₂ ρ u =
      if H₁ + H₂ = 1 then
        bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ * Real.sign u * Real.log |u|
      else
        bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ * Real.sign u := by
  rfl

/-- For `0 < H < 1` and unit correlation `ρ = 1`, the self-weight `bivariateFbmWeight kind H H 1 u`
is identically `1`. -/
theorem bivariateFbmWeight_self_one {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (kind : BivariateFbmKind) (u : ℝ) : bivariateFbmWeight kind H H 1 u = 1 := by
  rw [bivariateFbmWeight_apply, bivariateFbmRho_self hH0 hH1 kind 1,
    bivariateFbmEta_self_eq_zero kind H 1]
  split_ifs <;> ring

/-- Swapping `(H₁, H₂)` in `bivariateFbmWeight` is equivalent to negating the lag argument `u`. -/
theorem bivariateFbmWeight_swap_neg (kind : BivariateFbmKind) (H₁ H₂ ρ u : ℝ) :
    bivariateFbmWeight kind H₂ H₁ ρ u = bivariateFbmWeight kind H₁ H₂ ρ (-u) := by
  rw [bivariateFbmWeight_apply, bivariateFbmWeight_apply, add_comm H₂ H₁,
    bivariateFbmRho_comm, bivariateFbmEta_swap, Real.sign_neg, abs_neg]
  split_ifs <;> ring

/-- Closed-form cross-covariance function `Cov(Z₁(t), Z₂(s))` of moving-average bivariate
fractional Brownian motion at times `s, t ∈ ℝ`. -/
noncomputable def bivariateFbmCov (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ s t : ℝ) : ℝ :=
  (σ₁ * σ₂ / 2) *
    (bivariateFbmWeight kind H₁ H₂ ρ t * |t| ^ (H₁ + H₂) +
      bivariateFbmWeight kind H₁ H₂ ρ (-s) * |s| ^ (H₁ + H₂) -
      bivariateFbmWeight kind H₁ H₂ ρ (t - s) * |t - s| ^ (H₁ + H₂))

theorem bivariateFbmCov_def :
    bivariateFbmCov = fun kind H₁ H₂ ρ σ₁ σ₂ s t ↦
      (σ₁ * σ₂ / 2) *
        (bivariateFbmWeight kind H₁ H₂ ρ t * |t| ^ (H₁ + H₂) +
          bivariateFbmWeight kind H₁ H₂ ρ (-s) * |s| ^ (H₁ + H₂) -
          bivariateFbmWeight kind H₁ H₂ ρ (t - s) * |t - s| ^ (H₁ + H₂)) := by
  rfl

@[simp, grind =]
theorem bivariateFbmCov_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ s t : ℝ) :
    bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t =
      (σ₁ * σ₂ / 2) *
        (bivariateFbmWeight kind H₁ H₂ ρ t * |t| ^ (H₁ + H₂) +
          bivariateFbmWeight kind H₁ H₂ ρ (-s) * |s| ^ (H₁ + H₂) -
          bivariateFbmWeight kind H₁ H₂ ρ (t - s) * |t - s| ^ (H₁ + H₂)) := by
  rfl

/-- Transpose symmetry of `bivariateFbmCov` under simultaneously swapping `(H₁, σ₁)` with
`(H₂, σ₂)` and `(s, t)` with `(t, s)`. -/
theorem bivariateFbmCov_swap (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ s t : ℝ) :
    bivariateFbmCov kind H₂ H₁ ρ σ₂ σ₁ t s = bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t := by
  rw [bivariateFbmCov_apply, bivariateFbmCov_apply, add_comm H₂ H₁,
    bivariateFbmWeight_swap_neg kind H₁ H₂ ρ s, bivariateFbmWeight_swap_neg kind H₁ H₂ ρ (-t),
    neg_neg, bivariateFbmWeight_swap_neg kind H₁ H₂ ρ (s - t), neg_sub, abs_sub_comm s t]
  ring

/-- Closed-form lag-`h` cross-covariance `Cov(b₁(n + h), b₂(n))` of discrete-time bivariate
fractional Gaussian noise for `h : ℤ`. -/
noncomputable def bivariateFgnCov (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (h : ℤ) : ℝ :=
  (σ₁ * σ₂ / 2) *
    (bivariateFbmWeight kind H₁ H₂ ρ ((h : ℝ) + 1) * |(h : ℝ) + 1| ^ (H₁ + H₂) +
      bivariateFbmWeight kind H₁ H₂ ρ ((h : ℝ) - 1) * |(h : ℝ) - 1| ^ (H₁ + H₂) -
      2 * bivariateFbmWeight kind H₁ H₂ ρ (h : ℝ) * |(h : ℝ)| ^ (H₁ + H₂))

theorem bivariateFgnCov_def :
    bivariateFgnCov = fun kind H₁ H₂ ρ σ₁ σ₂ (h : ℤ) ↦
      (σ₁ * σ₂ / 2) *
        (bivariateFbmWeight kind H₁ H₂ ρ ((h : ℝ) + 1) * |(h : ℝ) + 1| ^ (H₁ + H₂) +
          bivariateFbmWeight kind H₁ H₂ ρ ((h : ℝ) - 1) * |(h : ℝ) - 1| ^ (H₁ + H₂) -
          2 * bivariateFbmWeight kind H₁ H₂ ρ (h : ℝ) * |(h : ℝ)| ^ (H₁ + H₂)) := by
  rfl

@[simp, grind =]
theorem bivariateFgnCov_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (h : ℤ) :
    bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h =
      (σ₁ * σ₂ / 2) *
        (bivariateFbmWeight kind H₁ H₂ ρ ((h : ℝ) + 1) * |(h : ℝ) + 1| ^ (H₁ + H₂) +
          bivariateFbmWeight kind H₁ H₂ ρ ((h : ℝ) - 1) * |(h : ℝ) - 1| ^ (H₁ + H₂) -
          2 * bivariateFbmWeight kind H₁ H₂ ρ (h : ℝ) * |(h : ℝ)| ^ (H₁ + H₂)) := by
  rfl

/-- Lag-reflection symmetry of `bivariateFgnCov`: reversing lag `h ↦ -h` swaps `(H₁, σ₁)` and
`(H₂, σ₂)`. -/
theorem bivariateFgnCov_neg_swap (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (h : ℤ) :
    bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ (-h) = bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h := by
  rw [bivariateFgnCov_apply, bivariateFgnCov_apply, add_comm H₂ H₁, Int.cast_neg,
    bivariateFbmWeight_swap_neg kind H₁ H₂ ρ (-(h : ℝ) + 1),
    bivariateFbmWeight_swap_neg kind H₁ H₂ ρ (-(h : ℝ) - 1),
    bivariateFbmWeight_swap_neg kind H₁ H₂ ρ (-(h : ℝ)),
    show -(-(h : ℝ) + 1) = (h : ℝ) - 1 by ring,
    show -(-(h : ℝ) - 1) = (h : ℝ) + 1 by ring, neg_neg,
    show |-(h : ℝ) + 1| = |(h : ℝ) - 1| by rw [← abs_neg]; ring_nf,
    show |-(h : ℝ) - 1| = |(h : ℝ) + 1| by rw [← abs_neg]; ring_nf, abs_neg]
  ring

private lemma bivariateFbmCov_increment_eq_bivariateFgnCov (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) (t s : ℤ) :
    bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ ((s : ℝ) + 1) ((t : ℝ) + 1) -
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ (s : ℝ) ((t : ℝ) + 1) -
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ ((s : ℝ) + 1) (t : ℝ) +
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ (s : ℝ) (t : ℝ) =
      bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (t - s) := by
  simp only [bivariateFbmCov_apply, bivariateFgnCov_apply, Int.cast_sub]
  rw [show ((t : ℝ) + 1) - ((s : ℝ) + 1) = (t : ℝ) - (s : ℝ) by ring,
    show ((t : ℝ) + 1) - (s : ℝ) = ((t : ℝ) - (s : ℝ)) + 1 by ring,
    show (t : ℝ) - ((s : ℝ) + 1) = ((t : ℝ) - (s : ℝ)) - 1 by ring]
  ring

/-! ### 2. Spectral-to-Time Evaluation Helpers -/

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

private lemma complex_re_diff_zero (t s y : ℝ) :
    ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)).re =
      (1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) - (1 - Real.cos (|t - s| * y)) := by
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero, Real.cos_zero,
    Real.sin_zero, sub_zero] using complex_re_diff_phase t s 0 y

private lemma integral_re_diff_mul_rpow {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (t s : ℝ) :
    (∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) -
          (1 - Real.cos (|t - s| * y))) * y ^ (-(p + 1))) =
      (|t| ^ p + |s| ^ p - |t - s| ^ p) *
        (Real.pi / (2 * Real.Gamma (p + 1) * Real.sin (Real.pi * p / 2))) := by
  let g₁ : ℝ → ℝ := fun y ↦ y ^ (-(p + 1)) * (1 - Real.cos (|t| * y))
  let g₂ : ℝ → ℝ := fun y ↦ y ^ (-(p + 1)) * (1 - Real.cos (|s| * y))
  let g₃ : ℝ → ℝ := fun y ↦ y ^ (-(p + 1)) * (1 - Real.cos (|t - s| * y))
  have h1 : IntegrableOn g₁ (Ioi 0) := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hp0 hp2
  have h2 : IntegrableOn g₂ (Ioi 0) := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hp0 hp2
  have h3 : IntegrableOn g₃ (Ioi 0) := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hp0 hp2
  calc (∫ y in Ioi (0 : ℝ),
        ((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) -
          (1 - Real.cos (|t - s| * y))) * y ^ (-(p + 1)))
      = ∫ y in Ioi (0 : ℝ), ((g₁ y + g₂ y) - g₃ y) :=
          setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp [g₁, g₂, g₃]; ring
    _ = ((∫ y in Ioi (0 : ℝ), g₁ y) + ∫ y in Ioi (0 : ℝ), g₂ y) - ∫ y in Ioi (0 : ℝ), g₃ y := by
          have h12 : IntegrableOn (fun y ↦ g₁ y + g₂ y) (Ioi 0) := h1.add h2
          rw [integral_sub h12 h3, integral_add h1 h2]
    _ = _ := by
          rw [TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hp0 hp2 |t|,
            TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hp0 hp2 |s|,
            TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hp0 hp2 |t - s|,
            abs_abs, abs_abs, abs_abs]
          ring

private lemma sign_mul_abs_eq (u : ℝ) : Real.sign u * |u| = u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu]; ring
  · simp
  · rw [Real.sign_of_pos hu, abs_of_pos hu, one_mul]

private lemma mul_sqrt_gamma_sin_eq {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (σ₁ σ₂ : ℝ) :
    σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
        (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) =
      σ₁ * σ₂ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂)) := by
  have hS1 : 0 ≤ Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁) :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).le
  calc σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
        (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)))
      = σ₁ * σ₂ * (Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
          Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) := by ring
    _ = _ := by rw [← Real.sqrt_mul hS1]; congr 2; ring

private lemma integral_causalFbmKernel_cov_eq {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ s t : ℝ) :
    ρ * (∫ x : ℝ, causalFbmKernel σ₁ H₁ t x * causalFbmKernel σ₂ H₂ s x) =
      bivariateFbmCov .causal H₁ H₂ ρ σ₁ σ₂ s t := by
  rw [integral_causalFbmKernel_mul_eq_harmonic hH₁0 hH₁1 hH₂0 hH₂1 σ₁ σ₂ t s]
  have hp0 : 0 < H₁ + H₂ := by linarith
  have hp2 : H₁ + H₂ < 2 := by linarith
  let S : ℝ := Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂))
  have hint_re : IntegrableOn
      (fun y : ℝ ↦ ((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) -
        (1 - Real.cos (|t - s| * y))) * y ^ (-(H₁ + H₂ + 1))) (Ioi 0) := by
    refine (((TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := |t|) hp0 hp2).add
      (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := |s|) hp0 hp2)).sub
      (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := |t - s|) hp0 hp2)).congr_fun
      (fun y _ ↦ by simp; ring) measurableSet_Ioi
  have hint_im : IntegrableOn
      (fun y : ℝ ↦ (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) *
        y ^ (-(H₁ + H₂ + 1))) (Ioi 0) :=
    integrableOn_sin_triple_mul_rpow_Ioi hp0 hp2 s t
  have hsplit :
      (∫ y in Ioi (0 : ℝ),
          ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
            Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))).re *
          (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
            (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
            y ^ (-(H₁ + H₂ + 1)))) =
        (σ₁ * σ₂ * S * Real.cos ((H₂ - H₁) * Real.pi / 2)) *
          (∫ y in Ioi (0 : ℝ),
            ((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) -
              (1 - Real.cos (|t - s| * y))) * y ^ (-(H₁ + H₂ + 1))) -
        (σ₁ * σ₂ * S * Real.sin ((H₂ - H₁) * Real.pi / 2)) *
          (∫ y in Ioi (0 : ℝ),
            (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) *
              y ^ (-(H₁ + H₂ + 1))) := by
    have hcongr :
        (∫ y in Ioi (0 : ℝ),
            ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1) *
              Complex.exp (-Complex.I * (Real.pi / 2 * (H₁ - H₂)))).re *
            (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
              (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
              y ^ (-(H₁ + H₂ + 1)))) =
          ∫ y in Ioi (0 : ℝ),
            ((σ₁ * σ₂ * S * Real.cos ((H₂ - H₁) * Real.pi / 2)) *
                (((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) -
                  (1 - Real.cos (|t - s| * y))) * y ^ (-(H₁ + H₂ + 1))) -
              (σ₁ * σ₂ * S * Real.sin ((H₂ - H₁) * Real.pi / 2)) *
                ((Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) *
                  y ^ (-(H₁ + H₂ + 1)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      have hphase := complex_re_diff_phase t s (Real.pi / 2 * (H₁ - H₂)) y
      have hcast : (-Complex.I * (((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ))) =
          -Complex.I * (Real.pi / 2 * (H₁ - H₂)) := by push_cast; ring
      rw [hcast, show -(Real.pi / 2 * (H₁ - H₂)) = (H₂ - H₁) * Real.pi / 2 by ring] at hphase
      rw [hphase, mul_sqrt_gamma_sin_eq hH₁0 hH₁1 σ₁ σ₂]
      dsimp [S]
      ring
    rw [hcongr, integral_sub (hint_re.const_mul _) (hint_im.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit, integral_re_diff_mul_rpow hp0 hp2 t s]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hp1 : H₁ + H₂ = 1
  · have him_eq :
        (∫ y in Ioi (0 : ℝ),
            (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) *
              y ^ (-(H₁ + H₂ + 1))) =
          -(Real.sign (t - s) * |t - s|) * Real.log |t - s| +
            Real.sign t * |t| * Real.log |t| - Real.sign s * |s| * Real.log |s| := by
      rw [sign_mul_abs_eq, sign_mul_abs_eq, sign_mul_abs_eq, ← integral_sin_triple_div_sq_Ioi s t]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [hp1, show -(1 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hy.le, Real.rpow_two,
        div_eq_mul_inv]
    rw [him_eq, bivariateFbmCov_apply, bivariateFbmWeight_apply, bivariateFbmWeight_apply,
      bivariateFbmWeight_apply]
    simp only [hp1, ↓reduceIte, bivariateFbmRho_apply, bivariateFbmEta_apply, Real.rpow_one,
      abs_neg, Real.sign_neg]
    have hΓ2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [show Real.pi * 1 / 2 = Real.pi / 2 by ring,
      show (1 : ℝ) * Real.pi / 2 = Real.pi / 2 by ring, hΓ2, Real.sin_pi_div_two]
    dsimp [S]
    field_simp [hpi]
    ring
  · rw [integral_sin_triple_mul_rpow_Ioi hp0 hp1 hp2 s t, bivariateFbmCov_apply,
      bivariateFbmWeight_apply, bivariateFbmWeight_apply, bivariateFbmWeight_apply]
    simp only [hp1, ↓reduceIte, bivariateFbmRho_apply, bivariateFbmEta_apply, Real.sign_neg]
    rw [show Real.pi * (H₁ + H₂) / 2 = (H₁ + H₂) * Real.pi / 2 by ring]
    dsimp [S]
    field_simp [hpi]
    ring

private lemma integral_wellBalancedFbmKernel_cov_eq {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ s t : ℝ) :
    ρ * (∫ x : ℝ, wellBalancedFbmKernel σ₁ H₁ t x * wellBalancedFbmKernel σ₂ H₂ s x) =
      bivariateFbmCov .wellBalanced H₁ H₂ ρ σ₁ σ₂ s t := by
  rw [integral_wellBalancedFbmKernel_mul_eq_harmonic hH₁0 hH₁1 hH₂0 hH₂1 σ₁ σ₂ t s]
  have hp0 : 0 < H₁ + H₂ := by linarith
  have hp2 : H₁ + H₂ < 2 := by linarith
  let S : ℝ := Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (Real.pi * H₁) * Real.sin (Real.pi * H₂))
  have hcongr :
      (∫ y in Ioi (0 : ℝ),
          ((Complex.exp (Complex.I * t * y) - 1) * (Complex.exp (-Complex.I * s * y) - 1)).re *
          (σ₁ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (Real.pi * H₁)) *
            (σ₂ * Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂))) *
            y ^ (-(H₁ + H₂ + 1)))) =
        (σ₁ * σ₂ * S) *
          (∫ y in Ioi (0 : ℝ),
            ((1 - Real.cos (|t| * y)) + (1 - Real.cos (|s| * y)) -
              (1 - Real.cos (|t - s| * y))) * y ^ (-(H₁ + H₂ + 1))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [complex_re_diff_zero t s y, mul_sqrt_gamma_sin_eq hH₁0 hH₁1 σ₁ σ₂]
    dsimp [S]
    ring
  rw [hcongr, integral_re_diff_mul_rpow hp0 hp2 t s, bivariateFbmCov_apply,
    bivariateFbmWeight_apply, bivariateFbmWeight_apply, bivariateFbmWeight_apply]
  simp only [bivariateFbmRho_apply, bivariateFbmEta_apply, zero_mul, sub_zero, ite_self]
  rw [show Real.pi * (H₁ + H₂) / 2 = (H₁ + H₂) * Real.pi / 2 by ring]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [S]
  field_simp [hpi]

/-! ### 3. Moving-Average Bivariate fBm and Bivariate fGn -/

/-- Element of `L²(ℝ)` representing the moving-average fractional Brownian motion kernel
`causalFbmKernel σ H t` or `wellBalancedFbmKernel σ H t` for `0 < H < 1` (and `0` outside
`(0, 1)`). -/
noncomputable def fbmMovingAverageLp (kind : BivariateFbmKind) (σ H t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  if hH : 0 < H ∧ H < 1 then
    match kind with
    | .causal => (memLp_causalFbmKernel hH.1 hH.2 σ t).toLp (causalFbmKernel σ H t)
    | .wellBalanced =>
      (memLp_wellBalancedFbmKernel hH.1 hH.2 σ t).toLp (wellBalancedFbmKernel σ H t)
  else 0

theorem fbmMovingAverageLp_def :
    fbmMovingAverageLp = fun kind σ H t ↦
      if hH : 0 < H ∧ H < 1 then
        match kind with
        | .causal => (memLp_causalFbmKernel hH.1 hH.2 σ t).toLp (causalFbmKernel σ H t)
        | .wellBalanced =>
          (memLp_wellBalancedFbmKernel hH.1 hH.2 σ t).toLp (wellBalancedFbmKernel σ H t)
      else 0 := by
  rfl

@[simp, grind =]
theorem fbmMovingAverageLp_apply (kind : BivariateFbmKind) (σ H t : ℝ) :
    fbmMovingAverageLp kind σ H t =
      if hH : 0 < H ∧ H < 1 then
        match kind with
        | .causal => (memLp_causalFbmKernel hH.1 hH.2 σ t).toLp (causalFbmKernel σ H t)
        | .wellBalanced =>
          (memLp_wellBalancedFbmKernel hH.1 hH.2 σ t).toLp (wellBalancedFbmKernel σ H t)
      else 0 := by
  rfl

private lemma inner_fbmMovingAverageLp_eq {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (kind : BivariateFbmKind) (ρ σ₁ σ₂ s t : ℝ) :
    ρ * (∫ x : ℝ, fbmMovingAverageLp kind σ₁ H₁ t x * fbmMovingAverageLp kind σ₂ H₂ s x) =
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t := by
  have hH₁ : 0 < H₁ ∧ H₁ < 1 := ⟨hH₁0, hH₁1⟩
  have hH₂ : 0 < H₂ ∧ H₂ < 1 := ⟨hH₂0, hH₂1⟩
  cases kind
  · have hae : (fun x : ℝ ↦
        fbmMovingAverageLp .causal σ₁ H₁ t x * fbmMovingAverageLp .causal σ₂ H₂ s x) =ᵐ[volume]
        fun x : ℝ ↦ causalFbmKernel σ₁ H₁ t x * causalFbmKernel σ₂ H₂ s x := by
      simp only [fbmMovingAverageLp_apply, hH₁, hH₂, and_self, ↓reduceDIte]
      filter_upwards [(memLp_causalFbmKernel hH₁0 hH₁1 σ₁ t).coeFn_toLp,
        (memLp_causalFbmKernel hH₂0 hH₂1 σ₂ s).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hae]
    exact integral_causalFbmKernel_cov_eq hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ s t
  · have hae : (fun x : ℝ ↦
        fbmMovingAverageLp .wellBalanced σ₁ H₁ t x *
          fbmMovingAverageLp .wellBalanced σ₂ H₂ s x) =ᵐ[volume]
        fun x : ℝ ↦ wellBalancedFbmKernel σ₁ H₁ t x * wellBalancedFbmKernel σ₂ H₂ s x := by
      simp only [fbmMovingAverageLp_apply, hH₁, hH₂, and_self, ↓reduceDIte]
      filter_upwards [(memLp_wellBalancedFbmKernel hH₁0 hH₁1 σ₁ t).coeFn_toLp,
        (memLp_wellBalancedFbmKernel hH₂0 hH₂1 σ₂ s).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hae]
    exact integral_wellBalancedFbmKernel_cov_eq hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ s t

/-- Unconditional existence of a probability space carrying two independent standard pre-Brownian
motions suitable as a driving factor for `bivariateFbm` and `bivariateFgn`. -/
theorem exists_twoSidedWienerDriver :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Bpos Bneg : ℝ≥0 → Ω → ℝ),
      IsPreBrownianReal Bpos P ∧ IsPreBrownianReal Bneg P ∧
      IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) P := by
  obtain ⟨Ω, mΩ, P, hP, B₁pos, B₁neg, _, _, hpos₁, hneg₁, hind₁, _⟩ :=
    exists_two_indep_twoSidedWienerIntegrals
  exact ⟨Ω, mΩ, P, hP, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩

section StochasticProperties

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
  (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
  (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
  (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
  (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)

/-- Moving-average bivariate fractional Brownian motion `(Z₁(t), Z₂(t))` on
`(Ω₁ × Ω₂, P₁.prod P₂)` driven by two independent two-sided Wiener integrals with correlation
parameter `ρ`, Hurst parameters `H₁, H₂`, and marginal scale parameters `σ₁, σ₂`. -/
noncomputable def bivariateFbm (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ t : ℝ)
    (ω : Ω₁ × Ω₂) : ℝ × ℝ :=
  (twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₁ H₁ t) ω.1,
    ρ * twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω.1 +
      Real.sqrt (1 - ρ ^ 2) *
        twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω.2)

theorem bivariateFbm_def :
    bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ =
      fun kind H₁ H₂ ρ σ₁ σ₂ t ω ↦
        (twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₁ H₁ t) ω.1,
          ρ * twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω.1 +
            Real.sqrt (1 - ρ ^ 2) *
              twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω.2) := by
  rfl

@[simp, grind =]
theorem bivariateFbm_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ t : ℝ) (ω : Ω₁ × Ω₂) :
    bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω =
      (twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₁ H₁ t) ω.1,
        ρ * twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω.1 +
          Real.sqrt (1 - ρ ^ 2) *
            twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω.2) := by
  rfl

/-- Discrete-time bivariate fractional Gaussian noise `b(n) = Z(n + 1) - Z(n)` indexed by
`n : ℤ`. -/
noncomputable def bivariateFgn (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (n : ℤ)
    (ω : Ω₁ × Ω₂) : ℝ × ℝ :=
  bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ((n : ℝ) + 1) ω -
    bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (n : ℝ) ω

theorem bivariateFgn_def :
    bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ =
      fun kind H₁ H₂ ρ σ₁ σ₂ (n : ℤ) ω ↦
        bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ((n : ℝ) + 1) ω -
          bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (n : ℝ) ω := by
  rfl

@[simp, grind =]
theorem bivariateFgn_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (n : ℤ)
    (ω : Ω₁ × Ω₂) :
    bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω =
      bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ((n : ℝ) + 1) ω -
        bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (n : ℝ) ω := by
  rfl

private lemma integral_comp_measurePreserving_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) {f : β → ℝ} (hf : Integrable f ν) :
    ∫ a, f (g a) ∂μ = ∫ b, f b ∂ν := by
  have hf_map : AEStronglyMeasurable f (μ.map g) := hg.map_eq.symm ▸ hf.aestronglyMeasurable
  exact (integral_map hg.measurable.aemeasurable hf_map).symm.trans
    (congrArg (fun m ↦ ∫ b, f b ∂m) hg.map_eq)

private lemma covariance_comp_measurePreserving_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) {X Y : β → ℝ} (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cov[fun a ↦ X (g a), fun a ↦ Y (g a); μ] = cov[X, Y; ν] := by
  have hXg : MemLp (fun a ↦ X (g a)) 2 μ := hX.comp_measurePreserving hg
  have hYg : MemLp (fun a ↦ Y (g a)) 2 μ := hY.comp_measurePreserving hg
  rw [covariance_eq_sub hXg hYg, covariance_eq_sub hX hY,
    integral_comp_measurePreserving_real hg (hX.integrable one_le_two),
    integral_comp_measurePreserving_real hg (hY.integrable one_le_two)]
  congr 1
  exact integral_comp_measurePreserving_real hg (hX.integrable_mul hY)

private lemma memLp_bivariateFbm_fst (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ t : ℝ) :
    MemLp (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1)
      2 (P₁.prod P₂) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  exact (Lp.memLp _).comp_measurePreserving measurePreserving_fst

private lemma memLp_bivariateFbm_snd (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ t : ℝ) :
    MemLp (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2)
      2 (P₁.prod P₂) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  have h1 : MemLp (fun ω : Ω₁ × Ω₂ ↦
      twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω.1)
      2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun ω : Ω₁ × Ω₂ ↦
      twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω.2)
      2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_snd
  exact (h1.const_mul ρ).add (h2.const_mul (Real.sqrt (1 - ρ ^ 2)))

/-- Every time marginal of moving-average bivariate fractional Brownian motion has expectation
`(0, 0)` under `P₁.prod P₂`. -/
theorem bivariateFbm_integral_eq_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ t : ℝ) :
    ∫ ω, bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω ∂(P₁.prod P₂) =
      (0, 0) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  have hf1 := (memLp_bivariateFbm_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
    t).integrable one_le_two
  have hf2 := (memLp_bivariateFbm_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
    t).integrable one_le_two
  have hi1 (φ : Lp ℝ 2 (volume : Measure ℝ)) :
      ∫ ω : Ω₁ × Ω₂, twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φ ω.1 ∂(P₁.prod P₂) = 0 := by
    rw [integral_comp_measurePreserving_real measurePreserving_fst
      ((Lp.memLp _).integrable one_le_two)]
    exact twoSidedWienerIntegral_integral_eq_zero hpos₁ hneg₁ hind₁ φ
  have hi2 (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
      ∫ ω : Ω₁ × Ω₂, twoSidedWienerIntegral hpos₂ hneg₂ hind₂ ψ ω.2 ∂(P₁.prod P₂) = 0 := by
    rw [integral_comp_measurePreserving_real measurePreserving_snd
      ((Lp.memLp _).integrable one_le_two)]
    exact twoSidedWienerIntegral_integral_eq_zero hpos₂ hneg₂ hind₂ ψ
  rw [show (fun ω ↦ bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω) =
      fun ω ↦ ((bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1,
        (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2) from rfl,
    integral_pair hf1 hf2]
  simp only [bivariateFbm_apply, hi1]
  have h1i : Integrable (fun ω : Ω₁ × Ω₂ ↦
      ρ * twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω.1)
      (P₁.prod P₂) :=
    (((Lp.memLp _).comp_measurePreserving
      measurePreserving_fst).integrable one_le_two).const_mul ρ
  have h2i : Integrable (fun ω : Ω₁ × Ω₂ ↦
      Real.sqrt (1 - ρ ^ 2) *
        twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω.2)
      (P₁.prod P₂) :=
    (((Lp.memLp _).comp_measurePreserving
      measurePreserving_snd).integrable one_le_two).const_mul _
  rw [integral_add h1i h2i, integral_const_mul, integral_const_mul, hi1, hi2, mul_zero,
    mul_zero, add_zero]

/-- Moving-average bivariate fractional Brownian motion is a joint `ℝ × ℝ`-valued Gaussian
stochastic process on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem bivariateFbm_isGaussianProcess (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    IsGaussianProcess
      (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂)
      (P₁.prod P₂) where
  hasGaussianLaw J := by
    have := hpos₁.isGaussianProcess.isProbabilityMeasure
    have := hpos₂.isGaussianProcess.isProbabilityMeasure
    classical
    let g₁ : ℝ × Bool → Lp ℝ 2 (volume : Measure ℝ) := fun q ↦
      bif q.2 then fbmMovingAverageLp kind σ₁ H₁ q.1 else fbmMovingAverageLp kind σ₂ H₂ q.1
    have hgp₁_pair : IsGaussianProcess
        (fun (q : ℝ × Bool) ω₁ ↦ twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (g₁ q) ω₁) P₁ :=
      (twoSidedWienerIntegral_isGaussianProcess hpos₁ hneg₁ hind₁).comp_right g₁
    let W₁ : ℝ → Ω₁ → ℝ × ℝ := fun t ω₁ ↦
      (twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₁ H₁ t) ω₁,
        ρ * twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω₁)
    have hgp₁ : IsGaussianProcess W₁ P₁ :=
      hgp₁_pair.of_isGaussianProcess fun t ↦
        ⟨{(t, true), (t, false)},
          { toFun := fun x ↦ (x ⟨(t, true), by simp⟩, ρ * x ⟨(t, false), by simp⟩)
            map_add' := fun x y ↦ by ext <;> simp; ring
            map_smul' := fun c x ↦ by ext <;> simp; ring },
          fun _ ↦ rfl⟩
    let W₂ : ℝ → Ω₂ → ℝ × ℝ := fun t ω₂ ↦
      (0, Real.sqrt (1 - ρ ^ 2) *
        twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω₂)
    have hgp₂ : IsGaussianProcess W₂ P₂ :=
      ((twoSidedWienerIntegral_isGaussianProcess hpos₂ hneg₂ hind₂).comp_right
        (fun t : ℝ ↦ fbmMovingAverageLp kind σ₂ H₂ t)).comp_left fun _ ↦
          (ContinuousLinearMap.inr ℝ ℝ ℝ).comp
            (ContinuousLinearMap.lsmul ℝ ℝ (Real.sqrt (1 - ρ ^ 2)))
    let V₁ : Ω₁ → (J → ℝ × ℝ) := fun ω₁ ↦ J.restrict (W₁ · ω₁)
    let V₂ : Ω₂ → (J → ℝ × ℝ) := fun ω₂ ↦ J.restrict (W₂ · ω₂)
    have hmeas₁ : Measurable V₁ := Measurable.of_eval fun _ ↦
      (Lp.stronglyMeasurable _).measurable.prodMk
        (measurable_const.mul (Lp.stronglyMeasurable _).measurable)
    have hmeas₂ : Measurable V₂ := Measurable.of_eval fun _ ↦
      measurable_const.prodMk (measurable_const.mul (Lp.stronglyMeasurable _).measurable)
    have hg₁ : HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ V₁ ω.1) (P₁.prod P₂) := by
      refine ⟨(hmeas₁.comp measurable_fst).aemeasurable, ?_⟩
      have hmap : (P₁.prod P₂).map (V₁ ∘ Prod.fst) = P₁.map V₁ :=
        (Measure.map_map hmeas₁ measurable_fst).symm.trans
          (congrArg (Measure.map V₁) (measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq)
      exact hmap ▸ (hgp₁.hasGaussianLaw J).isGaussian_map
    have hg₂ : HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ V₂ ω.2) (P₁.prod P₂) := by
      refine ⟨(hmeas₂.comp measurable_snd).aemeasurable, ?_⟩
      have hmap : (P₁.prod P₂).map (V₂ ∘ Prod.snd) = P₂.map V₂ :=
        (Measure.map_map hmeas₂ measurable_snd).symm.trans
          (congrArg (Measure.map V₂) (measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq)
      exact hmap ▸ (hgp₂.hasGaussianLaw J).isGaussian_map
    have hsum : HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ V₁ ω.1 + V₂ ω.2) (P₁.prod P₂) :=
      ((indepFun_prod hmeas₁ hmeas₂).hasGaussianLaw hg₁ hg₂).add
    have heq : (fun ω : Ω₁ × Ω₂ ↦ J.restrict
        (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ · ω)) =
        fun ω : Ω₁ × Ω₂ ↦ V₁ ω.1 + V₂ ω.2 := by
      ext ω j <;> simp [V₁, V₂, W₁, W₂, bivariateFbm_apply]
    rwa [heq]

/-- Marginal auto-covariance of the first component of moving-average bivariate fractional
Brownian motion. -/
theorem bivariateFbm_covariance_fst_fst (kind : BivariateFbmKind) {H₁ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (H₂ ρ σ₁ σ₂ s t : ℝ) :
    cov[fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1,
        fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).1;
        P₁.prod P₂] =
      bivariateFbmCov kind H₁ H₁ 1 σ₁ σ₁ s t := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFbm_apply]
  rw [covariance_comp_measurePreserving_real measurePreserving_fst (Lp.memLp _) (Lp.memLp _),
    twoSidedWienerIntegral_covariance_eq]
  simpa only [one_mul] using inner_fbmMovingAverageLp_eq hH₁0 hH₁1 hH₁0 hH₁1 kind 1 σ₁ σ₁ s t

/-- Marginal auto-covariance of the second component of moving-average bivariate fractional
Brownian motion when `|ρ| ≤ 1`. -/
theorem bivariateFbm_covariance_snd_snd (kind : BivariateFbmKind) (H₁ : ℝ) {H₂ : ℝ}
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ s t : ℝ) :
    cov[fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2,
        fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).2;
        P₁.prod P₂] =
      bivariateFbmCov kind H₂ H₂ 1 σ₂ σ₂ s t := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  let U₁t : Ω₁ × Ω₂ → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω.1
  let U₁s : Ω₁ × Ω₂ → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ s) ω.1
  let U₂t : Ω₁ × Ω₂ → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω.2
  let U₂s : Ω₁ × Ω₂ → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ s) ω.2
  have hm1t : MemLp U₁t 2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have hm1s : MemLp U₁s 2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have hm2t : MemLp U₂t 2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_snd
  have hm2s : MemLp U₂s 2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_snd
  have hc12 : cov[U₁t, U₂s; P₁.prod P₂] = 0 :=
    (indepFun_prod (Lp.stronglyMeasurable _).measurable
      (Lp.stronglyMeasurable _).measurable).covariance_eq_zero hm1t hm2s
  have hc21 : cov[U₂t, U₁s; P₁.prod P₂] = 0 := by
    rw [covariance_comm]
    exact (indepFun_prod (Lp.stronglyMeasurable _).measurable
      (Lp.stronglyMeasurable _).measurable).covariance_eq_zero hm1s hm2t
  have hc11 : cov[U₁t, U₁s; P₁.prod P₂] =
      ∫ x : ℝ, fbmMovingAverageLp kind σ₂ H₂ t x * fbmMovingAverageLp kind σ₂ H₂ s x := by
    rw [covariance_comp_measurePreserving_real measurePreserving_fst (Lp.memLp _) (Lp.memLp _),
      twoSidedWienerIntegral_covariance_eq]
  have hc22 : cov[U₂t, U₂s; P₁.prod P₂] =
      ∫ x : ℝ, fbmMovingAverageLp kind σ₂ H₂ t x * fbmMovingAverageLp kind σ₂ H₂ s x := by
    rw [covariance_comp_measurePreserving_real measurePreserving_snd (Lp.memLp _) (Lp.memLp _),
      twoSidedWienerIntegral_covariance_eq]
  let c : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hc_sq : ρ ^ 2 + c ^ 2 = 1 := by
    have hρ2 : ρ ^ 2 ≤ 1 := by
      have habs := abs_le.mp hρ
      nlinarith [habs.1, habs.2]
    dsimp [c]
    rw [Real.sq_sqrt (by linarith)]
    ring
  change cov[fun ω ↦ ρ * U₁t ω + c * U₂t ω, fun ω ↦ ρ * U₁s ω + c * U₂s ω; P₁.prod P₂] = _
  have hlin : cov[fun ω ↦ ρ * U₁t ω + c * U₂t ω, fun ω ↦ ρ * U₁s ω + c * U₂s ω; P₁.prod P₂] =
      (ρ ^ 2 + c ^ 2) *
        (∫ x : ℝ, fbmMovingAverageLp kind σ₂ H₂ t x * fbmMovingAverageLp kind σ₂ H₂ s x) := by
    change cov[ρ • U₁t + c • U₂t, ρ • U₁s + c • U₂s; P₁.prod P₂] = _
    rw [covariance_add_left (hm1t.const_smul ρ) (hm2t.const_smul c)
      ((hm1s.const_smul ρ).add (hm2s.const_smul c)),
      covariance_add_right (hm1t.const_smul ρ) (hm1s.const_smul ρ) (hm2s.const_smul c),
      covariance_add_right (hm2t.const_smul c) (hm1s.const_smul ρ) (hm2s.const_smul c)]
    simp only [covariance_smul_left, covariance_smul_right, hc12, hc21, hc11, hc22]
    ring
  rw [hlin, hc_sq, inner_fbmMovingAverageLp_eq hH₂0 hH₂1 hH₂0 hH₂1 kind 1 σ₂ σ₂ s t]

/-- Cross-covariance `Cov(Z₁(t), Z₂(s))` of moving-average bivariate fractional Brownian motion
for `0 < H₁, H₂ < 1`. -/
theorem bivariateFbm_covariance_fst_snd (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ s t : ℝ) :
    cov[fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1,
        fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).2;
        P₁.prod P₂] =
      bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  let U₁t : Ω₁ × Ω₂ → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₁ H₁ t) ω.1
  let U₁s : Ω₁ × Ω₂ → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ s) ω.1
  let U₂s : Ω₁ × Ω₂ → ℝ := fun ω ↦
    twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ s) ω.2
  have hm1t : MemLp U₁t 2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have hm1s : MemLp U₁s 2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have hm2s : MemLp U₂s 2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_snd
  have hc12 : cov[U₁t, U₂s; P₁.prod P₂] = 0 :=
    (indepFun_prod (Lp.stronglyMeasurable _).measurable
      (Lp.stronglyMeasurable _).measurable).covariance_eq_zero hm1t hm2s
  have hc11 : cov[U₁t, U₁s; P₁.prod P₂] =
      ∫ x : ℝ, fbmMovingAverageLp kind σ₁ H₁ t x * fbmMovingAverageLp kind σ₂ H₂ s x := by
    rw [covariance_comp_measurePreserving_real measurePreserving_fst (Lp.memLp _) (Lp.memLp _),
      twoSidedWienerIntegral_covariance_eq]
  let c : ℝ := Real.sqrt (1 - ρ ^ 2)
  change cov[U₁t, ρ • U₁s + c • U₂s; P₁.prod P₂] = _
  rw [covariance_add_right hm1t (hm1s.const_smul ρ) (hm2s.const_smul c),
    covariance_smul_right, covariance_smul_right, hc12, mul_zero, add_zero, hc11,
    inner_fbmMovingAverageLp_eq hH₁0 hH₁1 hH₂0 hH₂1 kind ρ σ₁ σ₂ s t]

/-- Transposed cross-covariance `Cov(Z₂(t), Z₁(s))` of moving-average bivariate fractional
Brownian motion for `0 < H₁, H₂ < 1`. -/
theorem bivariateFbm_covariance_snd_fst (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ s t : ℝ) :
    cov[fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2,
        fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).1;
        P₁.prod P₂] =
      bivariateFbmCov kind H₂ H₁ ρ σ₂ σ₁ s t := by
  rw [covariance_comm,
    bivariateFbm_covariance_fst_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
      ρ σ₁ σ₂ t s,
    bivariateFbmCov_swap]

/-- Discrete-time bivariate fractional Gaussian noise is a joint `ℝ × ℝ`-valued Gaussian
stochastic process on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem bivariateFgn_isGaussianProcess (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    IsGaussianProcess
      (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂)
      (P₁.prod P₂) := by
  classical
  refine (bivariateFbm_isGaussianProcess hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁
    σ₂).of_isGaussianProcess fun n ↦ ?_
  let I : Finset ℝ := {(n : ℝ) + 1, (n : ℝ)}
  let L : (I → ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun x ↦ x ⟨(n : ℝ) + 1, by simp [I]⟩ - x ⟨(n : ℝ), by simp [I]⟩
      map_add' := fun x y ↦ by simp; abel
      map_smul' := fun c x ↦ by simp [smul_sub] }
  exact ⟨I, L, fun ω ↦ by simp [L, bivariateFgn_apply, Finset.restrict_def]⟩

private lemma covariance_increment_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X Y : ℝ → α → ℝ}
    (hX : ∀ u, MemLp (X u) 2 μ) (hY : ∀ u, MemLp (Y u) 2 μ) (t s : ℤ) :
    cov[fun ω ↦ X ((t : ℝ) + 1) ω - X (t : ℝ) ω,
        fun ω ↦ Y ((s : ℝ) + 1) ω - Y (s : ℝ) ω; μ] =
      cov[X ((t : ℝ) + 1), Y ((s : ℝ) + 1); μ] - cov[X ((t : ℝ) + 1), Y (s : ℝ); μ] -
      cov[X (t : ℝ), Y ((s : ℝ) + 1); μ] + cov[X (t : ℝ), Y (s : ℝ); μ] := by
  change cov[X ((t : ℝ) + 1) - X (t : ℝ), Y ((s : ℝ) + 1) - Y (s : ℝ); μ] = _
  rw [covariance_sub_left (hX ((t : ℝ) + 1)) (hX (t : ℝ)) ((hY ((s : ℝ) + 1)).sub (hY (s : ℝ))),
    covariance_sub_right (hX ((t : ℝ) + 1)) (hY ((s : ℝ) + 1)) (hY (s : ℝ)),
    covariance_sub_right (hX (t : ℝ)) (hY ((s : ℝ) + 1)) (hY (s : ℝ))]
  ring

/-- Auto-covariance of the first component of discrete-time bivariate fractional Gaussian noise at
times `t, s : ℤ`. -/
theorem bivariateFgn_covariance_fst_fst (kind : BivariateFbmKind) {H₁ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (H₂ ρ σ₁ σ₂ : ℝ) (t s : ℤ) :
    cov[fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1,
        fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).1;
        P₁.prod P₂] =
      bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ (t - s) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFgn_apply, Prod.fst_sub]
  rw [covariance_increment_sub
    (memLp_bivariateFbm_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂)
    (memLp_bivariateFbm_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂) t s]
  simp only [bivariateFbm_covariance_fst_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1]
  exact bivariateFbmCov_increment_eq_bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ t s

/-- Auto-covariance of the second component of discrete-time bivariate fractional Gaussian noise at
times `t, s : ℤ` when `|ρ| ≤ 1`. -/
theorem bivariateFgn_covariance_snd_snd (kind : BivariateFbmKind) (H₁ : ℝ) {H₂ : ℝ}
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (t s : ℤ) :
    cov[fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2,
        fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).2;
        P₁.prod P₂] =
      bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ (t - s) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFgn_apply, Prod.snd_sub]
  rw [covariance_increment_sub
    (memLp_bivariateFbm_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂)
    (memLp_bivariateFbm_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂) t s]
  simp only [bivariateFbm_covariance_snd_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ hH₂0
    hH₂1 hρ]
  exact bivariateFbmCov_increment_eq_bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ t s

/-- Cross-covariance `Cov(b₁(t), b₂(s))` of discrete-time bivariate fractional Gaussian noise at
times `t, s : ℤ`. -/
theorem bivariateFgn_covariance_fst_snd (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ : ℝ) (t s : ℤ) :
    cov[fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1,
        fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).2;
        P₁.prod P₂] =
      bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (t - s) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFgn_apply, Prod.fst_sub, Prod.snd_sub]
  rw [covariance_increment_sub
    (memLp_bivariateFbm_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂)
    (memLp_bivariateFbm_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂) t s]
  simp only [bivariateFbm_covariance_fst_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1
    hH₂0 hH₂1]
  exact bivariateFbmCov_increment_eq_bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ t s

/-- Transposed cross-covariance `Cov(b₂(t), b₁(s))` of discrete-time bivariate fractional Gaussian
noise at times `t, s : ℤ`. -/
theorem bivariateFgn_covariance_snd_fst (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ : ℝ) (t s : ℤ) :
    cov[fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2,
        fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ s ω).1;
        P₁.prod P₂] =
      bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ (t - s) := by
  rw [covariance_comm,
    bivariateFgn_covariance_fst_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
      ρ σ₁ σ₂ s t,
    ← neg_sub t s, bivariateFgnCov_neg_swap]

private lemma isWeaklyStationary_of_increment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : ℝ → α → ℝ} {γ : ℤ → ℝ} (hZ : ∀ u, MemLp (Z u) 2 μ)
    (hmean : ∀ u, ∫ ω, Z u ω ∂μ = 0)
    (hcov : ∀ t s : ℤ,
      cov[fun ω ↦ Z ((t : ℝ) + 1) ω - Z (t : ℝ) ω,
          fun ω ↦ Z ((s : ℝ) + 1) ω - Z (s : ℝ) ω; μ] = γ (t - s)) :
    IsWeaklyStationary (fun n ω ↦ Z ((n : ℝ) + 1) ω - Z (n : ℝ) ω) μ := by
  rw [isWeaklyStationary_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun t s ↦ ?_⟩
  · exact (hZ ((n : ℝ) + 1)).sub (hZ (n : ℝ))
  · have hz (m : ℤ) : ∫ ω, (Z ((m : ℝ) + 1) ω - Z (m : ℝ) ω) ∂μ = 0 := by
      rw [integral_sub ((hZ ((m : ℝ) + 1)).integrable one_le_two)
        ((hZ (m : ℝ)).integrable one_le_two), hmean, hmean, sub_self]
    rw [hz n, hz 0]
  · rw [hcov t s, hcov (t - s) 0, sub_zero]

/-- The first coordinate process of discrete-time bivariate fractional Gaussian noise is weakly
stationary on `(Ω₁ × Ω₂, P₁.prod P₂)` for `0 < H₁ < 1`. -/
theorem bivariateFgn_fst_isWeaklyStationary (kind : BivariateFbmKind) {H₁ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (H₂ ρ σ₁ σ₂ : ℝ) :
    IsWeaklyStationary
      (fun n ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1)
      (P₁.prod P₂) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  have hmean (u : ℝ) :
      ∫ ω, (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω).1
        ∂(P₁.prod P₂) = 0 := by
    have hp := bivariateFbm_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ
      σ₁ σ₂ u
    rw [show (fun ω ↦ bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω) =
        fun ω ↦ ((bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω).1,
          (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω).2) from rfl,
      integral_pair
        ((memLp_bivariateFbm_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
          u).integrable one_le_two)
        ((memLp_bivariateFbm_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
          u).integrable one_le_two)] at hp
    exact (Prod.mk.inj hp).1
  simpa only [bivariateFgn_apply, Prod.fst_sub] using isWeaklyStationary_of_increment
    (memLp_bivariateFbm_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂) hmean
    fun t s ↦ by
      simpa only [bivariateFgn_apply, Prod.fst_sub] using
        bivariateFgn_covariance_fst_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 H₂ ρ
          σ₁ σ₂ t s

/-- The second coordinate process of discrete-time bivariate fractional Gaussian noise is weakly
stationary on `(Ω₁ × Ω₂, P₁.prod P₂)` for `0 < H₂ < 1` and `|ρ| ≤ 1`. -/
theorem bivariateFgn_snd_isWeaklyStationary (kind : BivariateFbmKind) (H₁ : ℝ) {H₂ : ℝ}
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) :
    IsWeaklyStationary
      (fun n ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2)
      (P₁.prod P₂) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  have hmean (u : ℝ) :
      ∫ ω, (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω).2
        ∂(P₁.prod P₂) = 0 := by
    have hp := bivariateFbm_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ
      σ₁ σ₂ u
    rw [show (fun ω ↦ bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω) =
        fun ω ↦ ((bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω).1,
          (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ u ω).2) from rfl,
      integral_pair
        ((memLp_bivariateFbm_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
          u).integrable one_le_two)
        ((memLp_bivariateFbm_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
          u).integrable one_le_two)] at hp
    exact (Prod.mk.inj hp).2
  simpa only [bivariateFgn_apply, Prod.snd_sub] using isWeaklyStationary_of_increment
    (memLp_bivariateFbm_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂) hmean
    fun t s ↦ by
      simpa only [bivariateFgn_apply, Prod.snd_sub] using
        bivariateFgn_covariance_snd_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ hH₂0 hH₂1 hρ
          σ₁ σ₂ t s

end StochasticProperties

/-! ### 4. Large-Lag Asymptotics of `bivariateFgnCov` -/

/-- Exact asymptotic prefactor governing the `h ^ (H₁ + H₂ - 2)` power-law decay of
`bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h` as `h → +∞` across all `H₁, H₂`. -/
noncomputable def bivariateFgnAsymptoticConst (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) : ℝ :=
  if H₁ + H₂ = 1 then
    -(σ₁ * σ₂ * bivariateFbmEta kind H₁ H₂ ρ / 2)
  else
    σ₁ * σ₂ * (bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ) *
      ((H₁ + H₂) * (H₁ + H₂ - 1) / 2)

theorem bivariateFgnAsymptoticConst_def :
    bivariateFgnAsymptoticConst = fun kind H₁ H₂ ρ σ₁ σ₂ ↦
      if H₁ + H₂ = 1 then
        -(σ₁ * σ₂ * bivariateFbmEta kind H₁ H₂ ρ / 2)
      else
        σ₁ * σ₂ * (bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ) *
          ((H₁ + H₂) * (H₁ + H₂ - 1) / 2) := by
  rfl

@[simp, grind =]
theorem bivariateFgnAsymptoticConst_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    bivariateFgnAsymptoticConst kind H₁ H₂ ρ σ₁ σ₂ =
      if H₁ + H₂ = 1 then
        -(σ₁ * σ₂ * bivariateFbmEta kind H₁ H₂ ρ / 2)
      else
        σ₁ * σ₂ * (bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ) *
          ((H₁ + H₂) * (H₁ + H₂ - 1) / 2) := by
  rfl

/-- At equal Hurst parameters `H₁ = H₂ = H ∈ (0, 1)`, `bivariateFgnAsymptoticConst` simplifies to
`σ₁ * σ₂ * ρ * ((2 * H) * (2 * H - 1) / 2)` (including at `H = 1 / 2`). -/
theorem bivariateFgnAsymptoticConst_self {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (kind : BivariateFbmKind) (ρ σ₁ σ₂ : ℝ) :
    bivariateFgnAsymptoticConst kind H H ρ σ₁ σ₂ =
      σ₁ * σ₂ * ρ * ((2 * H) * (2 * H - 1) / 2) := by
  rw [bivariateFgnAsymptoticConst_apply, bivariateFbmEta_self_eq_zero,
    bivariateFbmRho_self hH0 hH1]
  split_ifs with h1
  · rw [show 2 * H - 1 = 0 by linarith]; ring
  · ring

/-- For the well-balanced representation, `bivariateFgnAsymptoticConst` simplifies for all
`H₁, H₂, ρ, σ₁, σ₂` to `σ₁ * σ₂ * bivariateFbmRho .wellBalanced H₁ H₂ ρ *
((H₁ + H₂) * (H₁ + H₂ - 1) / 2)`. -/
theorem bivariateFgnAsymptoticConst_wellBalanced (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    bivariateFgnAsymptoticConst .wellBalanced H₁ H₂ ρ σ₁ σ₂ =
      σ₁ * σ₂ * bivariateFbmRho .wellBalanced H₁ H₂ ρ * ((H₁ + H₂) * (H₁ + H₂ - 1) / 2) := by
  rw [bivariateFgnAsymptoticConst_apply]
  simp only [bivariateFbmEta_apply, mul_zero, zero_div, neg_zero, sub_zero]
  split_ifs with h1
  · rw [h1, sub_self, mul_zero, zero_div, mul_zero]
  · rfl

private lemma tendsto_even_second_diff_nhdsGT {f f' : ℝ → ℝ} {c : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hff' : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' x) x)
    (hfd2 : HasDerivAt f' (2 * c) 0) :
    Tendsto (fun x : ℝ ↦ f x / x ^ 2) (𝓝[>] 0) (𝓝 c) := by
  have hf_lim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt f 0 := (hff' 0 (by norm_num)).continuousAt
    simpa only [hf0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg_lim : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc2 : ContinuousAt (fun x : ℝ ↦ x ^ 2) 0 := (continuous_pow 2).continuousAt
    simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds
  have hff'_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt f (f' x) x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact hff' x ⟨by linarith [hx.1], hx.2⟩
  have hgg'_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
    Eventually.of_forall fun x ↦ by simpa using hasDerivAt_pow 2 x
  have hg'_ne : ∀ᶠ x in 𝓝[>] (0 : ℝ), 2 * x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    linarith
  have hsl : Tendsto (fun x : ℝ ↦ f' x / x) (𝓝[>] 0) (𝓝 (2 * c)) := by
    have h := hfd2.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    simpa [hf'0, smul_eq_mul, div_eq_inv_mul] using h
  have hslope : Tendsto (fun x : ℝ ↦ f' x / (2 * x)) (𝓝[>] 0) (𝓝 c) := by
    have hdiv2 := hsl.div_const 2
    rw [mul_div_cancel_left₀ c two_ne_zero] at hdiv2
    exact hdiv2.congr fun x ↦ by rw [div_div, mul_comm x 2]
  exact HasDerivAt.lhopital_zero_nhdsGT hff'_ev hgg'_ev hg'_ne hf_lim hg_lim hslope

private lemma tendsto_rpow_second_diff_nhdsGT (p : ℝ) :
    Tendsto (fun x : ℝ ↦ ((1 + x) ^ p + (1 - x) ^ p - 2) / x ^ 2) (𝓝[>] 0)
      (𝓝 (p * (p - 1))) := by
  refine tendsto_even_second_diff_nhdsGT
    (f' := fun x ↦ p * (1 + x) ^ (p - 1) - p * (1 - x) ^ (p - 1))
    (by norm_num) (by norm_num) (fun x hx ↦ ?_) ?_
  · have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x :=
      (((hasDerivAt_id' x).const_add 1).rpow_const (Or.inl h1.ne')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ p) (-(p * (1 - x) ^ (p - 1))) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).rpow_const
        (Or.inl h2.ne')).congr_deriv (by simp)
    exact ((hd1.add hd2).sub_const 2).congr_deriv (by ring)
  · have hd1 : HasDerivAt (fun y : ℝ ↦ p * (1 + y) ^ (p - 1)) (p * (p - 1)) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := p - 1)
        (Or.inl (by norm_num))).const_mul p).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun y : ℝ ↦ p * (1 - y) ^ (p - 1)) (-(p * (p - 1))) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0)).rpow_const
        (p := p - 1) (Or.inl (by norm_num))).const_mul p).congr_deriv (by norm_num; ring)
    exact (hd1.sub hd2).congr_deriv (by ring)

private lemma tendsto_log_second_diff_nhdsGT :
    Tendsto (fun x : ℝ ↦ ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / x ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_even_second_diff_nhdsGT (f' := fun x ↦ Real.log (1 + x) - Real.log (1 - x))
    (by simp) (by simp) (fun x hx ↦ ?_) ?_
  · have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x :=
      (((hasDerivAt_id' x).const_add 1).mul
        (((hasDerivAt_id' x).const_add 1).log h1)).congr_deriv (by field_simp [h1])
    have hd2' : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
        (-Real.log (1 - x) - 1) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).mul
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).log h2)).congr_deriv
        (by dsimp; field_simp [h2]; ring)
    exact (hd1.add hd2').congr_deriv (by ring)
  · have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0)).log
        (by norm_num)).congr_deriv (by dsimp; norm_num)
    exact (hd1.sub hd2).congr_deriv (by norm_num)

/-- **Exact large-lag power-law asymptotics of `bivariateFgnCov`.** For all `H₁, H₂ ∈ ℝ`,
`bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h = bivariateFgnAsymptoticConst kind H₁ H₂ ρ σ₁ σ₂ *
h ^ (H₁ + H₂ - 2) + o(h ^ (H₁ + H₂ - 2))` as `h → ∞` in `ℕ`. -/
theorem tendsto_bivariateFgnCov_asymptotic (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Tendsto
      (fun h : ℕ ↦
        (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h -
            bivariateFgnAsymptoticConst kind H₁ H₂ ρ σ₁ σ₂ * (h : ℝ) ^ (H₁ + H₂ - 2)) /
          (h : ℝ) ^ (H₁ + H₂ - 2))
      atTop (𝓝 0) := by
  have hinv_gt : Tendsto (fun h : ℕ ↦ (h : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with h hh
    exact inv_pos.mpr (Nat.cast_pos.mpr hh)
  by_cases hp1 : H₁ + H₂ = 1
  · let A : ℝ := -(σ₁ * σ₂ * bivariateFbmEta kind H₁ H₂ ρ / 2)
    have hsub := ((tendsto_log_second_diff_nhdsGT.comp hinv_gt).const_mul A).sub_const A
    rw [mul_one, sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with h hh
    have hh_ge2 : (2 : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hh
    have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
    have hh_add : 0 < (h : ℝ) + 1 := by linarith
    have hh_sub : 0 < (h : ℝ) - 1 := by linarith
    have h1x : 0 < 1 + (h : ℝ)⁻¹ := by positivity
    have h2x : 0 < 1 - (h : ℝ)⁻¹ := by
      have : (h : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hh_ge2
      linarith
    simp only [Function.comp_apply, bivariateFgnCov_apply, bivariateFgnAsymptoticConst_apply,
      bivariateFbmWeight_apply, Int.cast_natCast, hp1, ↓reduceIte, Real.rpow_one,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
      Real.sign_of_pos hh_add, Real.sign_of_pos hh_sub, Real.sign_of_pos hh0,
      abs_of_pos hh_add, abs_of_pos hh_sub, abs_of_pos hh0, mul_one]
    have hlog1 : Real.log ((h : ℝ) + 1) = Real.log (h : ℝ) + Real.log (1 + (h : ℝ)⁻¹) := by
      rw [← Real.log_mul hh0.ne' h1x.ne']; congr 1; field_simp [hh0.ne']
    have hlog2 : Real.log ((h : ℝ) - 1) = Real.log (h : ℝ) + Real.log (1 - (h : ℝ)⁻¹) := by
      rw [← Real.log_mul hh0.ne' h2x.ne']; congr 1; field_simp [hh0.ne']
    rw [hlog1, hlog2]
    dsimp [A]
    field_simp [hh0.ne']
    ring
  · let C : ℝ := σ₁ * σ₂ * (bivariateFbmRho kind H₁ H₂ ρ - bivariateFbmEta kind H₁ H₂ ρ) / 2
    have hsub := (((tendsto_rpow_second_diff_nhdsGT (H₁ + H₂)).comp hinv_gt).const_mul C).sub_const
      (C * ((H₁ + H₂) * (H₁ + H₂ - 1)))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with h hh
    have hh_ge2 : (2 : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hh
    have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
    have hh_add : 0 < (h : ℝ) + 1 := by linarith
    have hh_sub : 0 < (h : ℝ) - 1 := by linarith
    have h1x : 0 ≤ 1 + (h : ℝ)⁻¹ := by positivity
    have h2x : 0 ≤ 1 - (h : ℝ)⁻¹ := by
      have : (h : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hh_ge2
      linarith
    simp only [Function.comp_apply, bivariateFgnCov_apply, bivariateFgnAsymptoticConst_apply,
      bivariateFbmWeight_apply, Int.cast_natCast, hp1, ↓reduceIte,
      Real.sign_of_pos hh_add, Real.sign_of_pos hh_sub, Real.sign_of_pos hh0,
      abs_of_pos hh_add, abs_of_pos hh_sub, abs_of_pos hh0, mul_one]
    have hr1 : ((h : ℝ) + 1) ^ (H₁ + H₂) = (h : ℝ) ^ (H₁ + H₂) * (1 + (h : ℝ)⁻¹) ^ (H₁ + H₂) := by
      rw [← Real.mul_rpow hh0.le h1x]; congr 1; field_simp [hh0.ne']
    have hr2 : ((h : ℝ) - 1) ^ (H₁ + H₂) = (h : ℝ) ^ (H₁ + H₂) * (1 - (h : ℝ)⁻¹) ^ (H₁ + H₂) := by
      rw [← Real.mul_rpow hh0.le h2x]; congr 1; field_simp [hh0.ne']
    have hr3 : (h : ℝ) ^ (H₁ + H₂ - 2) = (h : ℝ) ^ (H₁ + H₂) * ((h : ℝ)⁻¹) ^ 2 := by
      rw [inv_pow, ← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_neg hh0.le,
        ← Real.rpow_add hh0, Nat.cast_ofNat]
      ring_nf
    have hpow_ne : (h : ℝ) ^ (H₁ + H₂) ≠ 0 := (Real.rpow_pos_of_pos hh0 (H₁ + H₂)).ne'
    rw [hr1, hr2, hr3]
    dsimp [C]
    field_simp [hh0.ne', hpow_ne]

/-- **Power-law `O(h^{H₁ + H₂ - 2})` upper bound for `bivariateFgnCov` across all
`H₁, H₂ ∈ ℝ` (including `H₁ + H₂ = 1`).** -/
theorem isBigO_bivariateFgnCov (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    (fun h : ℕ ↦ bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h) =O[atTop]
      (fun h : ℕ ↦ (h : ℝ) ^ (H₁ + H₂ - 2)) := by
  let g : ℕ → ℝ := fun h ↦ (h : ℝ) ^ (H₁ + H₂ - 2)
  let c : ℝ := bivariateFgnAsymptoticConst kind H₁ H₂ ρ σ₁ σ₂
  have htend := tendsto_bivariateFgnCov_asymptotic kind H₁ H₂ ρ σ₁ σ₂
  have hsmall : (fun h : ℕ ↦ bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h - c * g h) =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · exact htend
    · filter_upwards [eventually_ge_atTop 1] with h hh hgh
      exact absurd hgh (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hh) _).ne'
  have hcg : (fun h : ℕ ↦ c * g h) =O[atTop] g :=
    (Asymptotics.isBigO_refl g atTop).const_mul_left c
  simpa only [sub_add_cancel] using hsmall.isBigO.add hcg

end ProbabilityTheory
