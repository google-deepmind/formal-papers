module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums

/-!
# Entire Normalized Bessel Functions and Backstepping Goursat Kernels

This module develops the smooth entire normalized modified Bessel functions
`normalizedBesselI n ζ` and the unified one-parameter backstepping Goursat kernel
`goursatKernel σ u v` together with its exact partial derivatives, Goursat wave PDE,
Volterra resolvent identity, and exact invertibility of upper and shifted lower Volterra
backstepping operators.

## Main declarations

* `PDE.Backstepping.normalizedBesselI`: entire normalized Bessel function
  `2⁻¹ ^ n * (Complex.regularizedHGFun 0 {n + 1} (ζ / 4)).re`, with zero values,
  Bessel `I_n` and `J_n` identifications, positivity on `[0, ∞)`, exact derivatives,
  `C^∞` regularity, three-term recurrence, and `HasDerivAt` for `Real.besselI n t / t ^ n`.
* `PDE.Backstepping.goursatKernel`, `goursatKernelDu`, `goursatKernelDv`,
  `goursatKernelDuu`, `goursatKernelDvv`, `goursatKernelDuv`: the unified backstepping
  Goursat kernel `σ * u * normalizedBesselI 1 (σ * (v ^ 2 - u ^ 2))` and its closed-form
  first and second partial derivatives, all `C^∞` on `ℝ × ℝ`.
* `PDE.Backstepping.goursatKernel_goursat_pde`,
  `PDE.Backstepping.deriv_deriv_goursatKernel_sub`: the Goursat wave PDE
  `K_{uu} - K_{vv} = -σ * K`.
* `PDE.Backstepping.goursatKernel_resolvent`, `goursatKernel_resolvent_symm`,
  `goursatKernel_resolvent_deriv_snd`: exact Volterra resolvent identity for opposite
  parameters `σ` and `-σ`, proved via characteristic coordinates from the Goursat PDE.
* `PDE.Backstepping.volterra_upper_inv`, `PDE.Backstepping.volterra_lower_shifted_inv`:
  exact pointwise inversion identities for upper and shifted lower Volterra backstepping
  operators on continuous functions.

All results are proved under standard Lean axioms.

## References

* Shumon Koga, Miroslav Krstic, *State Estimation of the Stefan PDE: A Tutorial on Design and
  Applications to Polar Ice and Batteries*, arXiv:2111.11617 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace PDE.Backstepping

/-! ### 1. Entire Normalized Bessel Function `normalizedBesselI` -/

/-- The entire normalized modified Bessel function
`normalizedBesselI n ζ = 2⁻¹ ^ n * Re(₀F̃₁(; n + 1; ζ / 4))`, which smoothly extends
`Real.besselI n √ζ / (√ζ) ^ n` for `ζ > 0` and `Real.besselJ n √(-ζ) / (√(-ζ)) ^ n` for
`ζ < 0` across `ζ = 0`. -/
def normalizedBesselI (n : ℕ) (ζ : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n *
    (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)} ((ζ / 4 : ℝ) : ℂ)).re

/-- Definitional unfolding of `normalizedBesselI`. -/
theorem normalizedBesselI_def (n : ℕ) (ζ : ℝ) :
    normalizedBesselI n ζ =
      (2 : ℝ)⁻¹ ^ n *
        (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)} ((ζ / 4 : ℝ) : ℂ)).re := by
  rfl

/-- Value of `normalizedBesselI n` at `0`. -/
theorem normalizedBesselI_zero (n : ℕ) :
    normalizedBesselI n 0 = ((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ := by
  rw [normalizedBesselI_def]
  have hcast : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
  have hzero : (((0 : ℝ) / 4 : ℝ) : ℂ) = 0 := by simp
  rw [hcast, hzero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, inv_pow, mul_inv]

/-- Value of `normalizedBesselI 0` at `0`. -/
@[simp]
theorem normalizedBesselI_zero_zero : normalizedBesselI 0 0 = 1 := by
  rw [normalizedBesselI_zero]; norm_num

/-- Value of `normalizedBesselI 1` at `0`. -/
@[simp]
theorem normalizedBesselI_one_zero : normalizedBesselI 1 0 = 1 / 2 := by
  rw [normalizedBesselI_zero]; norm_num

/-- Value of `normalizedBesselI 2` at `0`. -/
@[simp]
theorem normalizedBesselI_two_zero : normalizedBesselI 2 0 = 1 / 8 := by
  rw [normalizedBesselI_zero]; norm_num [Nat.factorial]

/-- Value of `normalizedBesselI 3` at `0`. -/
@[simp]
theorem normalizedBesselI_three_zero : normalizedBesselI 3 0 = 1 / 48 := by
  rw [normalizedBesselI_zero]; norm_num [Nat.factorial]

/-- Identification of `normalizedBesselI n (z ^ 2)` with `Real.besselI n z / z ^ n`
for positive `z`. -/
theorem normalizedBesselI_sq_eq_besselI_div (n : ℕ) {z : ℝ} (hz : 0 < z) :
    normalizedBesselI n (z ^ 2) = Real.besselI n z / z ^ n := by
  rw [normalizedBesselI_def, Real.besselI_eq_rpow_mul]
  have hzn : (z : ℝ) ^ n ≠ 0 := pow_ne_zero n hz.ne'
  have hrpow : (z / 2) ^ (n : ℝ) = (z / 2) ^ n := Real.rpow_natCast (z / 2) n
  have harg : (((z / 2) ^ 2 : ℝ) : ℂ) = ((z ^ 2 / 4 : ℝ) : ℂ) := by
    congr 1; ring
  have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by norm_cast
  rw [hrpow, harg, hcast, div_pow, inv_pow]
  field_simp [hzn]

/-- Identification of `normalizedBesselI n (-(w ^ 2))` with `Real.besselJ n w / w ^ n`
for positive `w`. -/
theorem normalizedBesselI_neg_sq_eq_besselJ_div (n : ℕ) {w : ℝ} (hw : 0 < w) :
    normalizedBesselI n (-(w ^ 2)) = Real.besselJ n w / w ^ n := by
  rw [normalizedBesselI_def, Real.besselJ_eq_re]
  have hdef := congrFun (congrFun Complex.besselJ_def ((n : ℝ) : ℂ)) (w : ℂ)
  rw [hdef]
  have hpow : ((w : ℂ) / 2) ^ ((n : ℝ) : ℂ) = (((w / 2) ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_natCast, Complex.cpow_natCast]
    push_cast
    rfl
  have harg : -((w : ℂ) / 2) ^ 2 = ((-(w ^ 2) / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hcast : ((n : ℝ) : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by norm_cast
  rw [hpow, harg, hcast, Complex.re_ofReal_mul]
  have hwn : w ^ n ≠ 0 := pow_ne_zero n hw.ne'
  rw [div_pow, inv_pow]
  field_simp [hwn]

/-- Strict positivity of `normalizedBesselI n` on `[0, ∞)`. -/
theorem normalizedBesselI_pos_of_nonneg (n : ℕ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    0 < normalizedBesselI n ζ := by
  rcases hζ.eq_or_lt with rfl | hpos
  · rw [normalizedBesselI_zero]
    positivity
  · have hsq : Real.sqrt ζ ^ 2 = ζ := Real.sq_sqrt hpos.le
    rw [← hsq, normalizedBesselI_sq_eq_besselI_div n (Real.sqrt_pos.mpr hpos)]
    have hb : 0 < Real.besselI (n : ℝ) (Real.sqrt ζ) :=
      Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Real.sqrt_pos.mpr hpos)
    positivity

/-- Derivative of `normalizedBesselI n` at every `ζ : ℝ`. -/
theorem hasDerivAt_normalizedBesselI (n : ℕ) (ζ : ℝ) :
    HasDerivAt (normalizedBesselI n) ((1 / 2 : ℝ) * normalizedBesselI (n + 1) ζ) ζ := by
  have hinner : HasDerivAt (fun x : ℝ ↦ x / 4) (1 / 4 : ℝ) ζ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ζ).div_const (4 : ℝ)
  have hreg :=
    Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re ((n + 1 : ℕ) : ℝ) (ζ / 4)
  have hcomp := (hreg.comp ζ hinner).const_mul ((2 : ℝ)⁻¹ ^ n)
  dsimp only [Function.comp_def] at hcomp
  have hfun : (fun x : ℝ ↦ (2 : ℝ)⁻¹ ^ n *
      (Complex.regularizedHGFun 0 {(((n + 1 : ℕ) : ℝ) : ℂ)} ((x / 4 : ℝ) : ℂ)).re) =
      normalizedBesselI n := by
    ext x
    rw [normalizedBesselI_def]
    simp only [Complex.ofReal_natCast]
  have hval : (2 : ℝ)⁻¹ ^ n *
      ((Complex.regularizedHGFun 0 {(((n + 1 : ℕ) : ℝ) : ℂ) + 1} ((ζ / 4 : ℝ) : ℂ)).re *
        (1 / 4 : ℝ)) =
      (1 / 2 : ℝ) * normalizedBesselI (n + 1) ζ := by
    rw [normalizedBesselI_def]
    have hcast : (((n + 1 : ℕ) : ℝ) : ℂ) + 1 = ((n + 1 + 1 : ℕ) : ℂ) := by norm_cast
    rw [hcast, pow_succ]
    ring
  rw [hfun, hval] at hcomp
  exact hcomp

/-- Closed-form `deriv` of `normalizedBesselI n`. -/
theorem deriv_normalizedBesselI (n : ℕ) (ζ : ℝ) :
    deriv (normalizedBesselI n) ζ = (1 / 2 : ℝ) * normalizedBesselI (n + 1) ζ :=
  (hasDerivAt_normalizedBesselI n ζ).deriv

/-- Continuity of `normalizedBesselI n` on `ℝ`. -/
theorem continuous_normalizedBesselI (n : ℕ) : Continuous (normalizedBesselI n) :=
  Differentiable.continuous fun ζ ↦ (hasDerivAt_normalizedBesselI n ζ).differentiableAt

private lemma contDiff_nat_normalizedBesselI :
    ∀ k n : ℕ, ContDiff ℝ k (normalizedBesselI n)
  | 0, n => contDiff_zero.mpr (continuous_normalizedBesselI n)
  | k + 1, n => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun ζ ↦ (hasDerivAt_normalizedBesselI n ζ).differentiableAt, by simp, ?_⟩
    have hEq : deriv (normalizedBesselI n) = fun ζ ↦ (1 / 2 : ℝ) * normalizedBesselI (n + 1) ζ :=
      funext (deriv_normalizedBesselI n)
    rw [hEq]
    exact contDiff_const.mul (contDiff_nat_normalizedBesselI k (n + 1))

/-- Smoothness (`C^∞`) of `normalizedBesselI n` on `ℝ`. -/
theorem contDiff_normalizedBesselI (n : ℕ) : ContDiff ℝ ∞ (normalizedBesselI n) :=
  contDiff_infty.mpr fun k ↦ contDiff_nat_normalizedBesselI k n

/-- Three-term contiguous recurrence for `normalizedBesselI`. -/
theorem normalizedBesselI_recurrence (n : ℕ) (ζ : ℝ) :
    2 * ((n + 1 : ℕ) : ℝ) * normalizedBesselI (n + 1) ζ +
      ζ * normalizedBesselI (n + 2) ζ = normalizedBesselI n ζ := by
  have h := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul
    ((n + 1 : ℕ) : ℂ) ((ζ / 4 : ℝ) : ℂ)
  have hre := congrArg Complex.re h
  simp only [Complex.add_re] at hre
  have h1 : (((n + 1 : ℕ) : ℂ) *
      Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ) + 1} ((ζ / 4 : ℝ) : ℂ)).re =
      ((n + 1 : ℕ) : ℝ) *
        (Complex.regularizedHGFun 0 {((n + 1 + 1 : ℕ) : ℂ)} ((ζ / 4 : ℝ) : ℂ)).re := by
    have hcast2 : ((n + 1 : ℕ) : ℂ) + 1 = ((n + 1 + 1 : ℕ) : ℂ) := by norm_cast
    have hcast : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hcast2, hcast, Complex.re_ofReal_mul]
  have h2 : (((ζ / 4 : ℝ) : ℂ) *
      Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ) + 2} ((ζ / 4 : ℝ) : ℂ)).re =
      (ζ / 4 : ℝ) *
        (Complex.regularizedHGFun 0 {((n + 2 + 1 : ℕ) : ℂ)} ((ζ / 4 : ℝ) : ℂ)).re := by
    have hcast2 : ((n + 1 : ℕ) : ℂ) + 2 = ((n + 2 + 1 : ℕ) : ℂ) := by norm_cast
    rw [hcast2, Complex.re_ofReal_mul]
  rw [h1, h2] at hre
  simp only [normalizedBesselI_def, pow_succ]
  linear_combination -(2 : ℝ)⁻¹ ^ n * hre

/-- Derivative of `t ↦ Real.besselI n t / t ^ n` at any `z > 0`. -/
theorem hasDerivAt_besselI_div_pow (n : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ Real.besselI n t / t ^ n) (Real.besselI (n + 1) z / z ^ n) z := by
  have hsq := (hasDerivAt_normalizedBesselI n (z ^ 2)).comp z (hasDerivAt_pow 2 z)
  have hev : (fun t ↦ Real.besselI n t / t ^ n) =ᶠ[𝓝 z]
      ((normalizedBesselI n) ∘ fun t : ℝ ↦ t ^ 2) := by
    filter_upwards [eventually_gt_nhds hz] with t ht
    exact (normalizedBesselI_sq_eq_besselI_div n ht).symm
  refine (hsq.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [normalizedBesselI_sq_eq_besselI_div (n + 1) hz, pow_succ, Nat.cast_add, Nat.cast_one]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hzn : z ≠ 0 := hz.ne'
  field_simp [hzn]

/-! ### 2. Unified Backstepping Goursat Kernel and Partial Derivatives -/

/-- Unified smooth backstepping Goursat kernel
`K(σ, u, v) = σ * u * normalizedBesselI 1 (σ * (v ^ 2 - u ^ 2))`. -/
def goursatKernel (σ u v : ℝ) : ℝ :=
  σ * u * normalizedBesselI 1 (σ * (v ^ 2 - u ^ 2))

/-- First partial derivative `∂_u K(σ, u, v)` of the backstepping Goursat kernel. -/
def goursatKernelDu (σ u v : ℝ) : ℝ :=
  σ * normalizedBesselI 1 (σ * (v ^ 2 - u ^ 2)) -
    σ ^ 2 * u ^ 2 * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2))

/-- First partial derivative `∂_v K(σ, u, v)` of the backstepping Goursat kernel. -/
def goursatKernelDv (σ u v : ℝ) : ℝ :=
  σ ^ 2 * u * v * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2))

/-- Second partial derivative `∂_u² K(σ, u, v)` of the backstepping Goursat kernel. -/
def goursatKernelDuu (σ u v : ℝ) : ℝ :=
  -3 * σ ^ 2 * u * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) +
    σ ^ 3 * u ^ 3 * normalizedBesselI 3 (σ * (v ^ 2 - u ^ 2))

/-- Second partial derivative `∂_v² K(σ, u, v)` of the backstepping Goursat kernel. -/
def goursatKernelDvv (σ u v : ℝ) : ℝ :=
  σ ^ 2 * u * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) +
    σ ^ 3 * u * v ^ 2 * normalizedBesselI 3 (σ * (v ^ 2 - u ^ 2))

/-- Mixed second partial derivative `∂_v ∂_u K(σ, u, v) = ∂_u ∂_v K(σ, u, v)`. -/
def goursatKernelDuv (σ u v : ℝ) : ℝ :=
  σ ^ 2 * v * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) -
    σ ^ 3 * u ^ 2 * v * normalizedBesselI 3 (σ * (v ^ 2 - u ^ 2))

/-- Definitional unfolding of `goursatKernel`. -/
theorem goursatKernel_def (σ u v : ℝ) :
    goursatKernel σ u v = σ * u * normalizedBesselI 1 (σ * (v ^ 2 - u ^ 2)) := by
  rfl

/-- Definitional unfolding of `goursatKernelDu`. -/
theorem goursatKernelDu_def (σ u v : ℝ) :
    goursatKernelDu σ u v =
      σ * normalizedBesselI 1 (σ * (v ^ 2 - u ^ 2)) -
        σ ^ 2 * u ^ 2 * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) := by
  rfl

/-- Definitional unfolding of `goursatKernelDv`. -/
theorem goursatKernelDv_def (σ u v : ℝ) :
    goursatKernelDv σ u v =
      σ ^ 2 * u * v * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) := by
  rfl

/-- Definitional unfolding of `goursatKernelDuu`. -/
theorem goursatKernelDuu_def (σ u v : ℝ) :
    goursatKernelDuu σ u v =
      -3 * σ ^ 2 * u * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) +
        σ ^ 3 * u ^ 3 * normalizedBesselI 3 (σ * (v ^ 2 - u ^ 2)) := by
  rfl

/-- Definitional unfolding of `goursatKernelDvv`. -/
theorem goursatKernelDvv_def (σ u v : ℝ) :
    goursatKernelDvv σ u v =
      σ ^ 2 * u * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) +
        σ ^ 3 * u * v ^ 2 * normalizedBesselI 3 (σ * (v ^ 2 - u ^ 2)) := by
  rfl

/-- Definitional unfolding of `goursatKernelDuv`. -/
theorem goursatKernelDuv_def (σ u v : ℝ) :
    goursatKernelDuv σ u v =
      σ ^ 2 * v * normalizedBesselI 2 (σ * (v ^ 2 - u ^ 2)) -
        σ ^ 3 * u ^ 2 * v * normalizedBesselI 3 (σ * (v ^ 2 - u ^ 2)) := by
  rfl

/-- Boundary vanishing of `goursatKernel` at `u = 0`. -/
@[simp]
theorem goursatKernel_zero_left (σ v : ℝ) : goursatKernel σ 0 v = 0 := by
  simp [goursatKernel_def]

/-- Vanishing of `goursatKernel` when the parameter `σ = 0`. -/
@[simp]
theorem goursatKernel_zero_param (u v : ℝ) : goursatKernel 0 u v = 0 := by
  simp [goursatKernel_def]

/-- Diagonal evaluation of `goursatKernel`. -/
@[simp]
theorem goursatKernel_diag (σ u : ℝ) : goursatKernel σ u u = (σ / 2) * u := by
  rw [goursatKernel_def, sub_self, mul_zero, normalizedBesselI_one_zero]
  ring

/-- Oddness of `goursatKernel` under simultaneous negation of `(u, v)`. -/
@[simp]
theorem goursatKernel_neg_args (σ u v : ℝ) :
    goursatKernel σ (-u) (-v) = -goursatKernel σ u v := by
  simp only [goursatKernel_def, neg_sq]
  ring

/-- Boundary vanishing of `goursatKernelDv` at `u = 0`. -/
@[simp]
theorem goursatKernelDv_zero_left (σ v : ℝ) : goursatKernelDv σ 0 v = 0 := by
  simp [goursatKernelDv_def]

/-- Diagonal evaluation of `goursatKernelDu`. -/
@[simp]
theorem goursatKernelDu_diag (σ u : ℝ) :
    goursatKernelDu σ u u = σ / 2 - σ ^ 2 * u ^ 2 / 8 := by
  rw [goursatKernelDu_def, sub_self, mul_zero, normalizedBesselI_one_zero,
    normalizedBesselI_two_zero]
  ring

/-- Diagonal evaluation of `goursatKernelDv`. -/
@[simp]
theorem goursatKernelDv_diag (σ u : ℝ) :
    goursatKernelDv σ u u = σ ^ 2 * u ^ 2 / 8 := by
  rw [goursatKernelDv_def, sub_self, mul_zero, normalizedBesselI_two_zero]
  ring

/-- Sum of diagonal first partials `K_u(σ, u, u) + K_v(σ, u, u) = σ / 2`. -/
theorem goursatKernelDu_add_Dv_diag (σ u : ℝ) :
    goursatKernelDu σ u u + goursatKernelDv σ u u = σ / 2 := by
  rw [goursatKernelDu_diag, goursatKernelDv_diag]
  ring

/-- Modified Bessel `I₁` representation of `goursatKernel` where `σ * (v ^ 2 - u ^ 2) > 0`. -/
theorem goursatKernel_eq_besselI {σ u v : ℝ} (h : 0 < σ * (v ^ 2 - u ^ 2)) :
    goursatKernel σ u v =
      σ * u * (Real.besselI 1 (Real.sqrt (σ * (v ^ 2 - u ^ 2))) /
        Real.sqrt (σ * (v ^ 2 - u ^ 2))) := by
  rw [goursatKernel_def]
  have hsq : Real.sqrt (σ * (v ^ 2 - u ^ 2)) ^ 2 = σ * (v ^ 2 - u ^ 2) := Real.sq_sqrt h.le
  have hb := normalizedBesselI_sq_eq_besselI_div 1 (Real.sqrt_pos.mpr h)
  rw [hsq, pow_one, Nat.cast_one] at hb
  rw [hb]

/-- Ordinary Bessel `J₁` representation of `goursatKernel` where `(-σ) * (v ^ 2 - u ^ 2) > 0`. -/
theorem goursatKernel_eq_besselJ {σ u v : ℝ} (h : 0 < (-σ) * (v ^ 2 - u ^ 2)) :
    goursatKernel σ u v =
      σ * u * (Real.besselJ 1 (Real.sqrt ((-σ) * (v ^ 2 - u ^ 2))) /
        Real.sqrt ((-σ) * (v ^ 2 - u ^ 2))) := by
  rw [goursatKernel_def]
  have hsq : -(Real.sqrt ((-σ) * (v ^ 2 - u ^ 2)) ^ 2) = σ * (v ^ 2 - u ^ 2) := by
    rw [Real.sq_sqrt h.le]; ring
  have hb := normalizedBesselI_neg_sq_eq_besselJ_div 1 (Real.sqrt_pos.mpr h)
  rw [hsq, pow_one, Nat.cast_one] at hb
  rw [hb]

/-- Modified Bessel `I₂` representation of `goursatKernelDv` where `σ * (v ^ 2 - u ^ 2) > 0`. -/
theorem goursatKernelDv_eq_besselI {σ u v : ℝ} (h : 0 < σ * (v ^ 2 - u ^ 2)) :
    goursatKernelDv σ u v =
      σ ^ 2 * u * v * (Real.besselI 2 (Real.sqrt (σ * (v ^ 2 - u ^ 2))) /
        (σ * (v ^ 2 - u ^ 2))) := by
  rw [goursatKernelDv_def]
  have hsq : Real.sqrt (σ * (v ^ 2 - u ^ 2)) ^ 2 = σ * (v ^ 2 - u ^ 2) := Real.sq_sqrt h.le
  have hb := normalizedBesselI_sq_eq_besselI_div 2 (Real.sqrt_pos.mpr h)
  rw [hsq, Nat.cast_ofNat] at hb
  rw [hb]

private lemma contDiff_phase (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ σ * (p.2 ^ 2 - p.1 ^ 2)) :=
  contDiff_const.mul ((contDiff_snd.pow 2).sub (contDiff_fst.pow 2))

private lemma contDiff_normalizedBesselI_phase (n : ℕ) (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ normalizedBesselI n (σ * (p.2 ^ 2 - p.1 ^ 2))) :=
  (contDiff_normalizedBesselI n).comp (contDiff_phase σ)

/-- Smoothness (`C^∞`) of `goursatKernel σ` on `ℝ × ℝ`. -/
theorem contDiff_goursatKernel (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ goursatKernel σ p.1 p.2) := by
  simpa only [goursatKernel_def] using
    (contDiff_const.mul contDiff_fst).mul (contDiff_normalizedBesselI_phase 1 σ)

/-- Smoothness (`C^∞`) of `goursatKernelDu σ` on `ℝ × ℝ`. -/
theorem contDiff_goursatKernelDu (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ goursatKernelDu σ p.1 p.2) := by
  simpa only [goursatKernelDu_def] using
    (contDiff_const.mul (contDiff_normalizedBesselI_phase 1 σ)).sub
      ((contDiff_const.mul (contDiff_fst.pow 2)).mul (contDiff_normalizedBesselI_phase 2 σ))

/-- Smoothness (`C^∞`) of `goursatKernelDv σ` on `ℝ × ℝ`. -/
theorem contDiff_goursatKernelDv (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ goursatKernelDv σ p.1 p.2) := by
  simpa only [goursatKernelDv_def] using
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd).mul
      (contDiff_normalizedBesselI_phase 2 σ)

/-- Smoothness (`C^∞`) of `goursatKernelDuu σ` on `ℝ × ℝ`. -/
theorem contDiff_goursatKernelDuu (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ goursatKernelDuu σ p.1 p.2) := by
  simpa only [goursatKernelDuu_def] using
    ((contDiff_const.mul contDiff_fst).mul (contDiff_normalizedBesselI_phase 2 σ)).add
      ((contDiff_const.mul (contDiff_fst.pow 3)).mul (contDiff_normalizedBesselI_phase 3 σ))

/-- Smoothness (`C^∞`) of `goursatKernelDvv σ` on `ℝ × ℝ`. -/
theorem contDiff_goursatKernelDvv (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ goursatKernelDvv σ p.1 p.2) := by
  simpa only [goursatKernelDvv_def] using
    ((contDiff_const.mul contDiff_fst).mul (contDiff_normalizedBesselI_phase 2 σ)).add
      (((contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 2)).mul
        (contDiff_normalizedBesselI_phase 3 σ))

/-- Smoothness (`C^∞`) of `goursatKernelDuv σ` on `ℝ × ℝ`. -/
theorem contDiff_goursatKernelDuv (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ goursatKernelDuv σ p.1 p.2) := by
  simpa only [goursatKernelDuv_def] using
    ((contDiff_const.mul contDiff_snd).mul (contDiff_normalizedBesselI_phase 2 σ)).sub
      (((contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_snd).mul
        (contDiff_normalizedBesselI_phase 3 σ))

/-- Smoothness (`C^∞`) of `K_u + K_v` on `ℝ × ℝ`. -/
theorem contDiff_goursatKernelDu_add_Dv (σ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ goursatKernelDu σ p.1 p.2 + goursatKernelDv σ p.1 p.2) :=
  (contDiff_goursatKernelDu σ).add (contDiff_goursatKernelDv σ)

/-- Continuity of `goursatKernel σ` on `ℝ × ℝ`. -/
theorem continuous_goursatKernel (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ goursatKernel σ p.1 p.2) :=
  (contDiff_goursatKernel σ).continuous

/-- Continuity of `goursatKernelDu σ` on `ℝ × ℝ`. -/
theorem continuous_goursatKernelDu (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ goursatKernelDu σ p.1 p.2) :=
  (contDiff_goursatKernelDu σ).continuous

/-- Continuity of `goursatKernelDv σ` on `ℝ × ℝ`. -/
theorem continuous_goursatKernelDv (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ goursatKernelDv σ p.1 p.2) :=
  (contDiff_goursatKernelDv σ).continuous

/-- Continuity of `goursatKernelDuu σ` on `ℝ × ℝ`. -/
theorem continuous_goursatKernelDuu (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ goursatKernelDuu σ p.1 p.2) :=
  (contDiff_goursatKernelDuu σ).continuous

/-- Continuity of `goursatKernelDvv σ` on `ℝ × ℝ`. -/
theorem continuous_goursatKernelDvv (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ goursatKernelDvv σ p.1 p.2) :=
  (contDiff_goursatKernelDvv σ).continuous

/-- Continuity of `goursatKernelDuv σ` on `ℝ × ℝ`. -/
theorem continuous_goursatKernelDuv (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ goursatKernelDuv σ p.1 p.2) :=
  (contDiff_goursatKernelDuv σ).continuous

private lemma hasDerivAt_normalizedBesselI_phase_fst (n : ℕ) (σ u v : ℝ) :
    HasDerivAt (fun x ↦ normalizedBesselI n (σ * (v ^ 2 - x ^ 2)))
      (-(σ * u) * normalizedBesselI (n + 1) (σ * (v ^ 2 - u ^ 2))) u := by
  have hph : HasDerivAt (fun x ↦ σ * (v ^ 2 - x ^ 2)) (σ * (0 - 2 * u)) u := by
    simpa using ((hasDerivAt_const u (v ^ 2)).sub (hasDerivAt_pow 2 u)).const_mul σ
  refine ((hasDerivAt_normalizedBesselI n (σ * (v ^ 2 - u ^ 2))).comp u hph).congr_deriv ?_
  ring

private lemma hasDerivAt_normalizedBesselI_phase_snd (n : ℕ) (σ u v : ℝ) :
    HasDerivAt (fun y ↦ normalizedBesselI n (σ * (y ^ 2 - u ^ 2)))
      ((σ * v) * normalizedBesselI (n + 1) (σ * (v ^ 2 - u ^ 2))) v := by
  have hph : HasDerivAt (fun y ↦ σ * (y ^ 2 - u ^ 2)) (σ * (2 * v - 0)) v := by
    simpa using ((hasDerivAt_pow 2 v).sub (hasDerivAt_const v (u ^ 2))).const_mul σ
  refine ((hasDerivAt_normalizedBesselI n (σ * (v ^ 2 - u ^ 2))).comp v hph).congr_deriv ?_
  ring

/-- First partial derivative of `goursatKernel` with respect to `u`. -/
theorem hasDerivAt_goursatKernel_fst (σ u v : ℝ) :
    HasDerivAt (fun x ↦ goursatKernel σ x v) (goursatKernelDu σ u v) u := by
  simp only [goursatKernel_def, goursatKernelDu_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ σ * x) (σ * 1) u := (hasDerivAt_id u).const_mul σ
  have h2 := hasDerivAt_normalizedBesselI_phase_fst 1 σ u v
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- `deriv` form of `hasDerivAt_goursatKernel_fst`. -/
theorem deriv_goursatKernel_fst (σ u v : ℝ) :
    deriv (fun x ↦ goursatKernel σ x v) u = goursatKernelDu σ u v :=
  (hasDerivAt_goursatKernel_fst σ u v).deriv

/-- First partial derivative of `goursatKernel` with respect to `v`. -/
theorem hasDerivAt_goursatKernel_snd (σ u v : ℝ) :
    HasDerivAt (fun y ↦ goursatKernel σ u y) (goursatKernelDv σ u v) v := by
  simp only [goursatKernel_def, goursatKernelDv_def]
  have h := (hasDerivAt_normalizedBesselI_phase_snd 1 σ u v).const_mul (σ * u)
  refine h.congr_deriv ?_
  ring

/-- `deriv` form of `hasDerivAt_goursatKernel_snd`. -/
theorem deriv_goursatKernel_snd (σ u v : ℝ) :
    deriv (fun y ↦ goursatKernel σ u y) v = goursatKernelDv σ u v :=
  (hasDerivAt_goursatKernel_snd σ u v).deriv

/-- Second partial derivative `∂_u (K_u) = K_{uu}`. -/
theorem hasDerivAt_goursatKernelDu_fst (σ u v : ℝ) :
    HasDerivAt (fun x ↦ goursatKernelDu σ x v) (goursatKernelDuu σ u v) u := by
  simp only [goursatKernelDu_def, goursatKernelDuu_def]
  have h1 := (hasDerivAt_normalizedBesselI_phase_fst 1 σ u v).const_mul σ
  have h2a : HasDerivAt (fun x : ℝ ↦ σ ^ 2 * x ^ 2) (σ ^ 2 * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (σ ^ 2)
  have h2b := hasDerivAt_normalizedBesselI_phase_fst 2 σ u v
  refine (h1.sub (h2a.mul h2b)).congr_deriv ?_
  ring

/-- `deriv` form of `hasDerivAt_goursatKernelDu_fst`. -/
theorem deriv_goursatKernelDu_fst (σ u v : ℝ) :
    deriv (fun x ↦ goursatKernelDu σ x v) u = goursatKernelDuu σ u v :=
  (hasDerivAt_goursatKernelDu_fst σ u v).deriv

/-- Mixed partial derivative `∂_v (K_u) = K_{uv}`. -/
theorem hasDerivAt_goursatKernelDu_snd (σ u v : ℝ) :
    HasDerivAt (fun y ↦ goursatKernelDu σ u y) (goursatKernelDuv σ u v) v := by
  simp only [goursatKernelDu_def, goursatKernelDuv_def]
  have h1 := (hasDerivAt_normalizedBesselI_phase_snd 1 σ u v).const_mul σ
  have h2 := (hasDerivAt_normalizedBesselI_phase_snd 2 σ u v).const_mul (σ ^ 2 * u ^ 2)
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- `deriv` form of `hasDerivAt_goursatKernelDu_snd`. -/
theorem deriv_goursatKernelDu_snd (σ u v : ℝ) :
    deriv (fun y ↦ goursatKernelDu σ u y) v = goursatKernelDuv σ u v :=
  (hasDerivAt_goursatKernelDu_snd σ u v).deriv

/-- Mixed partial derivative `∂_u (K_v) = K_{uv}`. -/
theorem hasDerivAt_goursatKernelDv_fst (σ u v : ℝ) :
    HasDerivAt (fun x ↦ goursatKernelDv σ x v) (goursatKernelDuv σ u v) u := by
  simp only [goursatKernelDv_def, goursatKernelDuv_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ σ ^ 2 * x * v) (σ ^ 2 * 1 * v) u :=
    ((hasDerivAt_id u).const_mul (σ ^ 2)).mul_const v
  have h2 := hasDerivAt_normalizedBesselI_phase_fst 2 σ u v
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- `deriv` form of `hasDerivAt_goursatKernelDv_fst`. -/
theorem deriv_goursatKernelDv_fst (σ u v : ℝ) :
    deriv (fun x ↦ goursatKernelDv σ x v) u = goursatKernelDuv σ u v :=
  (hasDerivAt_goursatKernelDv_fst σ u v).deriv

/-- Second partial derivative `∂_v (K_v) = K_{vv}`. -/
theorem hasDerivAt_goursatKernelDv_snd (σ u v : ℝ) :
    HasDerivAt (fun y ↦ goursatKernelDv σ u y) (goursatKernelDvv σ u v) v := by
  simp only [goursatKernelDv_def, goursatKernelDvv_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ σ ^ 2 * u * y) (σ ^ 2 * u * 1) v :=
    (hasDerivAt_id v).const_mul (σ ^ 2 * u)
  have h2 := hasDerivAt_normalizedBesselI_phase_snd 2 σ u v
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- `deriv` form of `hasDerivAt_goursatKernelDv_snd`. -/
theorem deriv_goursatKernelDv_snd (σ u v : ℝ) :
    deriv (fun y ↦ goursatKernelDv σ u y) v = goursatKernelDvv σ u v :=
  (hasDerivAt_goursatKernelDv_snd σ u v).deriv

/-- First partial derivative of `K_u + K_v` with respect to `u`. -/
theorem hasDerivAt_goursatKernelDu_add_Dv_fst (σ u v : ℝ) :
    HasDerivAt (fun x ↦ goursatKernelDu σ x v + goursatKernelDv σ x v)
      (goursatKernelDuu σ u v + goursatKernelDuv σ u v) u :=
  (hasDerivAt_goursatKernelDu_fst σ u v).add (hasDerivAt_goursatKernelDv_fst σ u v)

/-- First partial derivative of `K_u + K_v` with respect to `v`. -/
theorem hasDerivAt_goursatKernelDu_add_Dv_snd (σ u v : ℝ) :
    HasDerivAt (fun y ↦ goursatKernelDu σ u y + goursatKernelDv σ u y)
      (goursatKernelDuv σ u v + goursatKernelDvv σ u v) v :=
  (hasDerivAt_goursatKernelDu_snd σ u v).add (hasDerivAt_goursatKernelDv_snd σ u v)

/-- The Goursat wave PDE `K_{uu}(σ, u, v) - K_{vv}(σ, u, v) = -σ * K(σ, u, v)`. -/
theorem goursatKernel_goursat_pde (σ u v : ℝ) :
    goursatKernelDuu σ u v - goursatKernelDvv σ u v = -σ * goursatKernel σ u v := by
  have hrec := normalizedBesselI_recurrence 1 (σ * (v ^ 2 - u ^ 2))
  simp only [Nat.cast_add, Nat.cast_one] at hrec
  rw [goursatKernelDuu_def, goursatKernelDvv_def, goursatKernel_def]
  linear_combination -σ ^ 2 * u * hrec

/-- Iterated `deriv` form of the Goursat wave PDE `K_{uu} - K_{vv} = -σ * K`. -/
theorem deriv_deriv_goursatKernel_sub (σ u v : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ goursatKernel σ y v) x) u -
      deriv (fun y ↦ deriv (fun z ↦ goursatKernel σ u z) y) v =
      -σ * goursatKernel σ u v := by
  have h1 : (fun x ↦ deriv (fun y ↦ goursatKernel σ y v) x) = fun x ↦ goursatKernelDu σ x v :=
    funext fun x ↦ deriv_goursatKernel_fst σ x v
  have h2 : (fun y ↦ deriv (fun z ↦ goursatKernel σ u z) y) = fun y ↦ goursatKernelDv σ u y :=
    funext fun y ↦ deriv_goursatKernel_snd σ u y
  rw [h1, h2, deriv_goursatKernelDu_fst, deriv_goursatKernelDv_snd]
  exact goursatKernel_goursat_pde σ u v

/-! ### 3. Exact Volterra Resolvent Identity & Invertibility -/

private lemma hasDerivAt_integral_lower_id {F Ft : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hFt : Continuous (Function.uncurry Ft))
    (hd : ∀ x t, HasDerivAt (fun τ ↦ F x τ) (Ft x t) t) (b t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in t..b, F x t) (-F t₀ t₀ + ∫ x in t₀..b, Ft x t₀) t₀ := by
  let A : ℝ := min (t₀ - 1) b
  let B : ℝ := max (t₀ + 1) b
  have hmem : ∀ᶠ t in 𝓝 t₀, t ∈ Icc A B := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    exact ⟨le_trans (min_le_left _ _) ht.1.le, le_trans ht.2.le (le_max_left _ _)⟩
  have hb : b ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
  have h := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn (A := A) (B := B)
    (δ := 1) zero_lt_one hF.continuousOn hFt.continuousOn (fun x _ t _ ↦ hd x t)
    hb hmem (hasDerivAt_id t₀)
  simpa using h

private lemma hasDerivAt_integral_upper_id {F Ft : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hFt : Continuous (Function.uncurry Ft))
    (hd : ∀ x t, HasDerivAt (fun τ ↦ F x τ) (Ft x t) t) (a t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in a..t, F x t) (F t₀ t₀ + ∫ x in a..t₀, Ft x t₀) t₀ := by
  let A : ℝ := min (t₀ - 1) a
  let B : ℝ := max (t₀ + 1) a
  have hmem : ∀ᶠ t in 𝓝 t₀, t ∈ Icc A B := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    exact ⟨le_trans (min_le_left _ _) ht.1.le, le_trans ht.2.le (le_max_left _ _)⟩
  have ha : a ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
  have h := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn (A := A) (B := B)
    (δ := 1) zero_lt_one hF.continuousOn hFt.continuousOn (fun x _ t _ ↦ hd x t)
    ha hmem (hasDerivAt_id t₀)
  simpa using h

private lemma continuous_intervalIntegral_prod {H : ℝ × ℝ → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) :
    Continuous fun p : ℝ × ℝ ↦ ∫ z in p.1..p.2, H p z := by
  have hEq : (fun p : ℝ × ℝ ↦ ∫ z in p.1..p.2, H p z) =
      fun p : ℝ × ℝ ↦ (∫ z in (0 : ℝ)..p.2, H p z) - (∫ z in (0 : ℝ)..p.1, H p z) := by
    ext p
    have hcont : Continuous (H p) := hH.comp (continuous_const.prodMk continuous_id)
    have h1 : IntervalIntegrable (H p) volume (0 : ℝ) p.1 := hcont.intervalIntegrable (0 : ℝ) p.1
    have h2 : IntervalIntegrable (H p) volume p.1 p.2 := hcont.intervalIntegrable p.1 p.2
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [hEq]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      hH continuous_snd).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      hH continuous_fst)

private lemma exists_mem_uIcc_sub_eq_mul {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (x₀ x₁ : ℝ) :
    ∃ c ∈ Set.uIcc x₀ x₁, f x₁ - f x₀ = f' c * (x₁ - x₀) := by
  rcases lt_trichotomy x₀ x₁ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    refine ⟨c, ?_, ?_⟩
    · rw [Set.uIcc_of_le hlt.le]
      exact ⟨hc.1.le, hc.2.le⟩
    · have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hslope
      linarith
  · exact ⟨x₀, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    refine ⟨c, ?_, ?_⟩
    · rw [Set.uIcc_of_ge hgt.le]
      exact ⟨hc.1.le, hc.2.le⟩
    · have hne : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hne] at hslope
      linarith

private lemma hasDerivAt_comp_pair {G Gu Gv : ℝ → ℝ → ℝ}
    (hGu : ∀ u v, HasDerivAt (fun x ↦ G x v) (Gu u v) u)
    (hGv : ∀ u v, HasDerivAt (fun y ↦ G u y) (Gv u v) v)
    (hGu_cont : Continuous (Function.uncurry Gu))
    {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ G (a s) (b s)) (Gu (a t) (b t) * a' + Gv (a t) (b t) * b') t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hchoice : ∀ s : ℝ, ∃ c ∈ Set.uIcc (a t) (a s),
      G (a s) (b s) - G (a t) (b s) = Gu c (b s) * (a s - a t) :=
    fun s ↦ exists_mem_uIcc_sub_eq_mul (fun x ↦ hGu x (b s)) (a t) (a s)
  choose c hc_mem hc_eq using hchoice
  have hc_tend : Tendsto c (𝓝[≠] t) (𝓝 (a t)) := by
    have ha_t : Tendsto a (𝓝[≠] t) (𝓝 (a t)) :=
      ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := a t)).min ha_t)
      (by simpa using (tendsto_const_nhds (x := a t)).max ha_t)
      (fun s ↦ (hc_mem s).1) (fun s ↦ (hc_mem s).2)
  have hb_t : Tendsto b (𝓝[≠] t) (𝓝 (b t)) := hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hGu_tend : Tendsto (fun s ↦ Gu (c s) (b s)) (𝓝[≠] t) (𝓝 (Gu (a t) (b t))) :=
    (hGu_cont.tendsto (a t, b t)).comp (hc_tend.prodMk_nhds hb_t)
  have ha_slope : Tendsto (slope a t) (𝓝[≠] t) (𝓝 a') := hasDerivAt_iff_tendsto_slope.mp ha
  have h1 : Tendsto (fun s ↦ Gu (c s) (b s) * slope a t s) (𝓝[≠] t) (𝓝 (Gu (a t) (b t) * a')) :=
    hGu_tend.mul ha_slope
  have h2 : Tendsto (slope (fun s ↦ G (a t) (b s)) t) (𝓝[≠] t) (𝓝 (Gv (a t) (b t) * b')) :=
    hasDerivAt_iff_tendsto_slope.mp ((hGv (a t) (b t)).comp t hb)
  refine (h1.add h2).congr fun s ↦ ?_
  simp only [slope_def_field, div_eq_inv_mul]
  rw [show G (a s) (b s) - G (a t) (b t) =
    (G (a s) (b s) - G (a t) (b s)) + (G (a t) (b s) - G (a t) (b t)) by ring, hc_eq s]
  ring

private def resolventGap (σ u v : ℝ) : ℝ :=
  goursatKernel σ u v + goursatKernel (-σ) u v +
    ∫ z in u..v, goursatKernel σ u z * goursatKernel (-σ) z v

private def resolventGapDu (σ u v : ℝ) : ℝ :=
  goursatKernelDu σ u v + goursatKernelDu (-σ) u v -
    goursatKernel σ u u * goursatKernel (-σ) u v +
    ∫ z in u..v, goursatKernelDu σ u z * goursatKernel (-σ) z v

private def resolventGapDv (σ u v : ℝ) : ℝ :=
  goursatKernelDv σ u v + goursatKernelDv (-σ) u v +
    goursatKernel σ u v * goursatKernel (-σ) v v +
    ∫ z in u..v, goursatKernel σ u z * goursatKernelDv (-σ) z v

private def resolventGapDuu (σ u v : ℝ) : ℝ :=
  goursatKernelDuu σ u v + goursatKernelDuu (-σ) u v -
    ((σ / 2) * goursatKernel (-σ) u v + goursatKernel σ u u * goursatKernelDu (-σ) u v) -
    goursatKernelDu σ u u * goursatKernel (-σ) u v +
    ∫ z in u..v, goursatKernelDuu σ u z * goursatKernel (-σ) z v

private def resolventGapDvv (σ u v : ℝ) : ℝ :=
  goursatKernelDvv σ u v + goursatKernelDvv (-σ) u v +
    (goursatKernelDv σ u v * goursatKernel (-σ) v v +
      goursatKernel σ u v * (-σ / 2)) +
    goursatKernel σ u v * goursatKernelDv (-σ) v v +
    ∫ z in u..v, goursatKernel σ u z * goursatKernelDvv (-σ) z v

private def resolventGapDuv (σ u v : ℝ) : ℝ :=
  goursatKernelDuv σ u v + goursatKernelDuv (-σ) u v -
    goursatKernel σ u u * goursatKernelDv (-σ) u v +
    goursatKernelDu σ u v * goursatKernel (-σ) v v +
    ∫ z in u..v, goursatKernelDu σ u z * goursatKernelDv (-σ) z v

private lemma hasDerivAt_resolventGap_fst (σ u v : ℝ) :
    HasDerivAt (fun x ↦ resolventGap σ x v) (resolventGapDu σ u v) u := by
  have h1 := (hasDerivAt_goursatKernel_fst σ u v).add (hasDerivAt_goursatKernel_fst (-σ) u v)
  have hF : Continuous (Function.uncurry fun z x ↦
      goursatKernel σ x z * goursatKernel (-σ) z v) :=
    ((continuous_goursatKernel σ).comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_goursatKernel (-σ)).comp (continuous_fst.prodMk continuous_const))
  have hFt : Continuous (Function.uncurry fun z x ↦
      goursatKernelDu σ x z * goursatKernel (-σ) z v) :=
    ((continuous_goursatKernelDu σ).comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_goursatKernel (-σ)).comp (continuous_fst.prodMk continuous_const))
  have h2 := hasDerivAt_integral_lower_id hF hFt
    (fun z x ↦ (hasDerivAt_goursatKernel_fst σ x z).mul_const (goursatKernel (-σ) z v)) v u
  refine (h1.add h2).congr_deriv ?_
  unfold resolventGapDu
  ring

private lemma hasDerivAt_resolventGap_snd (σ u v : ℝ) :
    HasDerivAt (fun y ↦ resolventGap σ u y) (resolventGapDv σ u v) v := by
  have h1 := (hasDerivAt_goursatKernel_snd σ u v).add (hasDerivAt_goursatKernel_snd (-σ) u v)
  have hF : Continuous (Function.uncurry fun z y ↦
      goursatKernel σ u z * goursatKernel (-σ) z y) :=
    ((continuous_goursatKernel σ).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernel (-σ)).comp (continuous_fst.prodMk continuous_snd))
  have hFt : Continuous (Function.uncurry fun z y ↦
      goursatKernel σ u z * goursatKernelDv (-σ) z y) :=
    ((continuous_goursatKernel σ).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernelDv (-σ)).comp (continuous_fst.prodMk continuous_snd))
  have h2 := hasDerivAt_integral_upper_id hF hFt
    (fun z y ↦ (hasDerivAt_goursatKernel_snd (-σ) z y).const_mul (goursatKernel σ u z)) u v
  refine (h1.add h2).congr_deriv ?_
  unfold resolventGapDv
  ring

private lemma hasDerivAt_resolventGapDu_fst (σ u v : ℝ) :
    HasDerivAt (fun x ↦ resolventGapDu σ x v) (resolventGapDuu σ u v) u := by
  have h1 := (hasDerivAt_goursatKernelDu_fst σ u v).add
    (hasDerivAt_goursatKernelDu_fst (-σ) u v)
  have hdiag : HasDerivAt (fun x ↦ goursatKernel σ x x) (σ / 2) u := by
    have hEq : (fun x ↦ goursatKernel σ x x) = fun x ↦ (σ / 2) * x :=
      funext (goursatKernel_diag σ)
    rw [hEq]
    simpa using (hasDerivAt_id u).const_mul (σ / 2)
  have hprod := hdiag.mul (hasDerivAt_goursatKernel_fst (-σ) u v)
  have hF : Continuous (Function.uncurry fun z x ↦
      goursatKernelDu σ x z * goursatKernel (-σ) z v) :=
    ((continuous_goursatKernelDu σ).comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_goursatKernel (-σ)).comp (continuous_fst.prodMk continuous_const))
  have hFt : Continuous (Function.uncurry fun z x ↦
      goursatKernelDuu σ x z * goursatKernel (-σ) z v) :=
    ((continuous_goursatKernelDuu σ).comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_goursatKernel (-σ)).comp (continuous_fst.prodMk continuous_const))
  have h3 := hasDerivAt_integral_lower_id hF hFt
    (fun z x ↦ (hasDerivAt_goursatKernelDu_fst σ x z).mul_const (goursatKernel (-σ) z v)) v u
  refine ((h1.sub hprod).add h3).congr_deriv ?_
  unfold resolventGapDuu
  ring

private lemma hasDerivAt_resolventGapDu_snd (σ u v : ℝ) :
    HasDerivAt (fun y ↦ resolventGapDu σ u y) (resolventGapDuv σ u v) v := by
  have h1 := (hasDerivAt_goursatKernelDu_snd σ u v).add
    (hasDerivAt_goursatKernelDu_snd (-σ) u v)
  have h2 := (hasDerivAt_goursatKernel_snd (-σ) u v).const_mul (goursatKernel σ u u)
  have hF : Continuous (Function.uncurry fun z y ↦
      goursatKernelDu σ u z * goursatKernel (-σ) z y) :=
    ((continuous_goursatKernelDu σ).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernel (-σ)).comp (continuous_fst.prodMk continuous_snd))
  have hFt : Continuous (Function.uncurry fun z y ↦
      goursatKernelDu σ u z * goursatKernelDv (-σ) z y) :=
    ((continuous_goursatKernelDu σ).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernelDv (-σ)).comp (continuous_fst.prodMk continuous_snd))
  have h3 := hasDerivAt_integral_upper_id hF hFt
    (fun z y ↦ (hasDerivAt_goursatKernel_snd (-σ) z y).const_mul (goursatKernelDu σ u z)) u v
  refine ((h1.sub h2).add h3).congr_deriv ?_
  unfold resolventGapDuv
  ring

private lemma hasDerivAt_resolventGapDv_fst (σ u v : ℝ) :
    HasDerivAt (fun x ↦ resolventGapDv σ x v) (resolventGapDuv σ u v) u := by
  have h1 := (hasDerivAt_goursatKernelDv_fst σ u v).add
    (hasDerivAt_goursatKernelDv_fst (-σ) u v)
  have h2 := (hasDerivAt_goursatKernel_fst σ u v).mul_const (goursatKernel (-σ) v v)
  have hF : Continuous (Function.uncurry fun z x ↦
      goursatKernel σ x z * goursatKernelDv (-σ) z v) :=
    ((continuous_goursatKernel σ).comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_goursatKernelDv (-σ)).comp (continuous_fst.prodMk continuous_const))
  have hFt : Continuous (Function.uncurry fun z x ↦
      goursatKernelDu σ x z * goursatKernelDv (-σ) z v) :=
    ((continuous_goursatKernelDu σ).comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_goursatKernelDv (-σ)).comp (continuous_fst.prodMk continuous_const))
  have h3 := hasDerivAt_integral_lower_id hF hFt
    (fun z x ↦ (hasDerivAt_goursatKernel_fst σ x z).mul_const (goursatKernelDv (-σ) z v)) v u
  refine ((h1.add h2).add h3).congr_deriv ?_
  unfold resolventGapDuv
  ring

private lemma hasDerivAt_resolventGapDv_snd (σ u v : ℝ) :
    HasDerivAt (fun y ↦ resolventGapDv σ u y) (resolventGapDvv σ u v) v := by
  have h1 := (hasDerivAt_goursatKernelDv_snd σ u v).add
    (hasDerivAt_goursatKernelDv_snd (-σ) u v)
  have hdiag : HasDerivAt (fun y ↦ goursatKernel (-σ) y y) (-σ / 2) v := by
    have hEq : (fun y ↦ goursatKernel (-σ) y y) = fun y ↦ (-σ / 2) * y :=
      funext (goursatKernel_diag (-σ))
    rw [hEq]
    simpa using (hasDerivAt_id v).const_mul (-σ / 2)
  have hprod := (hasDerivAt_goursatKernel_snd σ u v).mul hdiag
  have hF : Continuous (Function.uncurry fun z y ↦
      goursatKernel σ u z * goursatKernelDv (-σ) z y) :=
    ((continuous_goursatKernel σ).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernelDv (-σ)).comp (continuous_fst.prodMk continuous_snd))
  have hFt : Continuous (Function.uncurry fun z y ↦
      goursatKernel σ u z * goursatKernelDvv (-σ) z y) :=
    ((continuous_goursatKernel σ).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernelDvv (-σ)).comp (continuous_fst.prodMk continuous_snd))
  have h3 := hasDerivAt_integral_upper_id hF hFt
    (fun z y ↦ (hasDerivAt_goursatKernelDv_snd (-σ) z y).const_mul (goursatKernel σ u z)) u v
  refine ((h1.add hprod).add h3).congr_deriv ?_
  unfold resolventGapDvv
  ring

private lemma continuous_resolventGapDu (σ : ℝ) :
    Continuous (Function.uncurry (resolventGapDu σ)) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      goursatKernelDu σ p.1 p.2 + goursatKernelDu (-σ) p.1 p.2 -
        goursatKernel σ p.1 p.1 * goursatKernel (-σ) p.1 p.2) :=
    ((continuous_goursatKernelDu σ).add (continuous_goursatKernelDu (-σ))).sub
      (((continuous_goursatKernel σ).comp (continuous_fst.prodMk continuous_fst)).mul
        (continuous_goursatKernel (-σ)))
  have hH : Continuous (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦
      goursatKernelDu σ p.1 z * goursatKernel (-σ) z p.2) :=
    ((continuous_goursatKernelDu σ).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      ((continuous_goursatKernel (-σ)).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  exact h1.add (continuous_intervalIntegral_prod hH)

private lemma continuous_resolventGapDuu_add_Duv (σ : ℝ) :
    Continuous (Function.uncurry fun u v ↦ resolventGapDuu σ u v + resolventGapDuv σ u v) := by
  have hDuu : Continuous (Function.uncurry (resolventGapDuu σ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦
        goursatKernelDuu σ p.1 p.2 + goursatKernelDuu (-σ) p.1 p.2 -
          ((σ / 2) * goursatKernel (-σ) p.1 p.2 +
            goursatKernel σ p.1 p.1 * goursatKernelDu (-σ) p.1 p.2) -
          goursatKernelDu σ p.1 p.1 * goursatKernel (-σ) p.1 p.2) :=
      ((((continuous_goursatKernelDuu σ).add (continuous_goursatKernelDuu (-σ))).sub
        ((continuous_const.mul (continuous_goursatKernel (-σ))).add
          (((continuous_goursatKernel σ).comp (continuous_fst.prodMk continuous_fst)).mul
            (continuous_goursatKernelDu (-σ))))).sub
        (((continuous_goursatKernelDu σ).comp (continuous_fst.prodMk continuous_fst)).mul
          (continuous_goursatKernel (-σ))))
    have hH : Continuous (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦
        goursatKernelDuu σ p.1 z * goursatKernel (-σ) z p.2) :=
      ((continuous_goursatKernelDuu σ).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        ((continuous_goursatKernel (-σ)).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    exact h1.add (continuous_intervalIntegral_prod hH)
  have hDuv : Continuous (Function.uncurry (resolventGapDuv σ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦
        goursatKernelDuv σ p.1 p.2 + goursatKernelDuv (-σ) p.1 p.2 -
          goursatKernel σ p.1 p.1 * goursatKernelDv (-σ) p.1 p.2 +
          goursatKernelDu σ p.1 p.2 * goursatKernel (-σ) p.2 p.2) :=
      (((continuous_goursatKernelDuv σ).add (continuous_goursatKernelDuv (-σ))).sub
        (((continuous_goursatKernel σ).comp (continuous_fst.prodMk continuous_fst)).mul
          (continuous_goursatKernelDv (-σ)))).add
        ((continuous_goursatKernelDu σ).mul
          ((continuous_goursatKernel (-σ)).comp (continuous_snd.prodMk continuous_snd)))
    have hH : Continuous (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦
        goursatKernelDu σ p.1 z * goursatKernelDv (-σ) z p.2) :=
      ((continuous_goursatKernelDu σ).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        ((continuous_goursatKernelDv (-σ)).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    exact h1.add (continuous_intervalIntegral_prod hH)
  exact hDuu.add hDuv

private lemma resolventGap_wave_pde (σ u v : ℝ) :
    resolventGapDuu σ u v - resolventGapDvv σ u v = 0 := by
  let W : ℝ → ℝ := fun z ↦
    goursatKernelDv σ u z * goursatKernel (-σ) z v -
      goursatKernel σ u z * goursatKernelDu (-σ) z v
  let dW : ℝ → ℝ := fun z ↦
    goursatKernelDuu σ u z * goursatKernel (-σ) z v -
      goursatKernel σ u z * goursatKernelDvv (-σ) z v
  have hW_deriv : ∀ z, HasDerivAt W (dW z) z := by
    intro z
    have h1 := (hasDerivAt_goursatKernelDv_snd σ u z).mul
      (hasDerivAt_goursatKernel_fst (-σ) z v)
    have h2 := (hasDerivAt_goursatKernel_snd σ u z).mul
      (hasDerivAt_goursatKernelDu_fst (-σ) z v)
    refine (h1.sub h2).congr_deriv ?_
    have hp1 := goursatKernel_goursat_pde σ u z
    have hp2 := goursatKernel_goursat_pde (-σ) z v
    dsimp only [dW]
    linear_combination -goursatKernel (-σ) z v * hp1 - goursatKernel σ u z * hp2
  have hdW_cont : Continuous dW :=
    (((continuous_goursatKernelDuu σ).comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_goursatKernel (-σ)).comp (continuous_id.prodMk continuous_const))).sub
      (((continuous_goursatKernel σ).comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_goursatKernelDvv (-σ)).comp (continuous_id.prodMk continuous_const)))
  have hFTC : ∫ z in u..v, dW z = W v - W u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hW_deriv z)
      (hdW_cont.intervalIntegrable u v)
  have hint1 : IntervalIntegrable (fun z ↦ goursatKernelDuu σ u z * goursatKernel (-σ) z v)
      volume u v := by
    have hc : Continuous fun z ↦ goursatKernelDuu σ u z * goursatKernel (-σ) z v :=
      ((continuous_goursatKernelDuu σ).comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_goursatKernel (-σ)).comp (continuous_id.prodMk continuous_const))
    exact hc.intervalIntegrable u v
  have hint2 : IntervalIntegrable (fun z ↦ goursatKernel σ u z * goursatKernelDvv (-σ) z v)
      volume u v := by
    have hc : Continuous fun z ↦ goursatKernel σ u z * goursatKernelDvv (-σ) z v :=
      ((continuous_goursatKernel σ).comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_goursatKernelDvv (-σ)).comp (continuous_id.prodMk continuous_const))
    exact hc.intervalIntegrable u v
  have hsub_int : (∫ z in u..v, goursatKernelDuu σ u z * goursatKernel (-σ) z v) -
      (∫ z in u..v, goursatKernel σ u z * goursatKernelDvv (-σ) z v) = W v - W u := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    exact hFTC
  have hp1 := goursatKernel_goursat_pde σ u v
  have hp2 := goursatKernel_goursat_pde (-σ) u v
  have hd1 := goursatKernelDu_add_Dv_diag σ u
  have hd2 := goursatKernelDu_add_Dv_diag (-σ) v
  unfold resolventGapDuu resolventGapDvv
  dsimp only [W] at hsub_int
  linear_combination hp1 + hp2 + hsub_int - goursatKernel (-σ) u v * hd1 -
    goursatKernel σ u v * hd2

/-- Exact Volterra resolvent identity connecting `goursatKernel σ` and `goursatKernel (-σ)`. -/
theorem goursatKernel_resolvent (σ u v : ℝ) :
    goursatKernel σ u v + goursatKernel (-σ) u v +
      ∫ z in u..v, goursatKernel σ u z * goursatKernel (-σ) z v = 0 := by
  change resolventGap σ u v = 0
  let φ : ℝ → ℝ → ℝ := fun ξ η ↦ resolventGap σ ((ξ + η) / 2) ((ξ - η) / 2)
  let ψ : ℝ → ℝ → ℝ := fun ξ η ↦
    (resolventGapDu σ ((ξ + η) / 2) ((ξ - η) / 2) +
      resolventGapDv σ ((ξ + η) / 2) ((ξ - η) / 2)) / 2
  have hφ_diag : ∀ ξ, φ ξ 0 = 0 := by
    intro ξ
    simp only [φ, resolventGap, add_zero, sub_zero, intervalIntegral.integral_same,
      goursatKernel_diag]
    ring
  have hφ_zero_left : ∀ η, φ (-η) η = 0 := by
    intro η
    simp [φ, resolventGap]
  have hφ_deriv_ξ : ∀ ξ η, HasDerivAt (fun x ↦ φ x η) (ψ ξ η) ξ := by
    intro ξ η
    have ha : HasDerivAt (fun x : ℝ ↦ (x + η) / 2) (1 / 2 : ℝ) ξ := by
      simpa using ((hasDerivAt_id ξ).add_const η).div_const (2 : ℝ)
    have hb : HasDerivAt (fun x : ℝ ↦ (x - η) / 2) (1 / 2 : ℝ) ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const η).div_const (2 : ℝ)
    refine (hasDerivAt_comp_pair (hasDerivAt_resolventGap_fst σ)
      (hasDerivAt_resolventGap_snd σ) (continuous_resolventGapDu σ) ha hb).congr_deriv ?_
    dsimp only [ψ]
    ring
  have hψ_zero_at_zero : ∀ ξ, ψ ξ 0 = 0 := by
    intro ξ
    have hconst : HasDerivAt (fun x ↦ φ x 0) 0 ξ := by
      have hEq : (fun x ↦ φ x 0) = fun _ ↦ 0 := funext hφ_diag
      rw [hEq]
      exact hasDerivAt_const ξ (0 : ℝ)
    exact (hφ_deriv_ξ ξ 0).unique hconst
  have hψ_deriv_η : ∀ ξ η, HasDerivAt (fun y ↦ ψ ξ y) 0 η := by
    intro ξ η
    have ha : HasDerivAt (fun y : ℝ ↦ (ξ + y) / 2) (1 / 2 : ℝ) η := by
      simpa using ((hasDerivAt_id η).const_add ξ).div_const (2 : ℝ)
    have hb : HasDerivAt (fun y : ℝ ↦ (ξ - y) / 2) (-1 / 2 : ℝ) η :=
      ((hasDerivAt_id η).const_sub ξ).div_const (2 : ℝ)
    have hG := hasDerivAt_comp_pair
      (fun x y ↦ (hasDerivAt_resolventGapDu_fst σ x y).add (hasDerivAt_resolventGapDv_fst σ x y))
      (fun x y ↦ (hasDerivAt_resolventGapDu_snd σ x y).add (hasDerivAt_resolventGapDv_snd σ x y))
      (continuous_resolventGapDuu_add_Duv σ) ha hb
    refine (hG.div_const 2).congr_deriv ?_
    have hwave := resolventGap_wave_pde σ ((ξ + η) / 2) ((ξ - η) / 2)
    linear_combination hwave / 4
  have hψ_zero : ∀ ξ η, ψ ξ η = 0 := by
    intro ξ η
    have hconst := is_const_of_deriv_eq_zero (fun y ↦ (hψ_deriv_η ξ y).differentiableAt)
      (fun y ↦ (hψ_deriv_η ξ y).deriv) η 0
    rw [hconst, hψ_zero_at_zero ξ]
  have hφ_zero : ∀ ξ η, φ ξ η = 0 := by
    intro ξ η
    have hd : ∀ x, HasDerivAt (fun s ↦ φ s η) 0 x := fun x ↦ by
      simpa [hψ_zero x η] using hφ_deriv_ξ x η
    have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv) ξ (-η)
    rw [hconst, hφ_zero_left η]
  have hu : ((u + v) + (u - v)) / 2 = u := by ring
  have hv : ((u + v) - (u - v)) / 2 = v := by ring
  simpa only [φ, hu, hv] using hφ_zero (u + v) (u - v)

/-- Symmetric form of the exact Volterra resolvent identity with `-σ` on the left and `σ` on
the right inside the convolution integral. -/
theorem goursatKernel_resolvent_symm (σ u v : ℝ) :
    goursatKernel σ u v + goursatKernel (-σ) u v +
      ∫ z in u..v, goursatKernel (-σ) u z * goursatKernel σ z v = 0 := by
  have h := goursatKernel_resolvent (-σ) u v
  rw [neg_neg] at h
  linarith

/-- Derivative of the symmetric Volterra resolvent identity with respect to its upper endpoint. -/
theorem goursatKernel_resolvent_deriv_snd (σ x H : ℝ) :
    goursatKernelDv σ x H + goursatKernelDv (-σ) x H +
      goursatKernel (-σ) x H * goursatKernel σ H H +
      ∫ y in x..H, goursatKernel (-σ) x y * goursatKernelDv σ y H = 0 := by
  have hzero : HasDerivAt (fun v ↦ goursatKernel σ x v + goursatKernel (-σ) x v +
      ∫ y in x..v, goursatKernel (-σ) x y * goursatKernel σ y v) 0 H := by
    have hEq : (fun v ↦ goursatKernel σ x v + goursatKernel (-σ) x v +
        ∫ y in x..v, goursatKernel (-σ) x y * goursatKernel σ y v) = fun _ ↦ 0 :=
      funext (goursatKernel_resolvent_symm σ x)
    rw [hEq]
    exact hasDerivAt_const H (0 : ℝ)
  have h1 := (hasDerivAt_goursatKernel_snd σ x H).add (hasDerivAt_goursatKernel_snd (-σ) x H)
  have hF : Continuous (Function.uncurry fun y v ↦
      goursatKernel (-σ) x y * goursatKernel σ y v) :=
    ((continuous_goursatKernel (-σ)).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernel σ).comp (continuous_fst.prodMk continuous_snd))
  have hFt : Continuous (Function.uncurry fun y v ↦
      goursatKernel (-σ) x y * goursatKernelDv σ y v) :=
    ((continuous_goursatKernel (-σ)).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_goursatKernelDv σ).comp (continuous_fst.prodMk continuous_snd))
  have h2 := hasDerivAt_integral_upper_id hF hFt
    (fun y v ↦ (hasDerivAt_goursatKernel_snd σ y v).const_mul (goursatKernel (-σ) x y)) x H
  have heq := (h1.add h2).unique hzero
  linarith

private lemma intervalIntegral_integral_swap_triangle_le {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc a b)) :
    (∫ y in a..b, ∫ z in y..b, g y z) = ∫ z in a..b, ∫ y in a..z, g y z := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let G : ℝ × ℝ → ℝ := T.indicator (Function.uncurry g)
  have hT_meas : MeasurableSet T := (isClosed_le continuous_fst continuous_snd).measurableSet
  have hIoc_sub : Ioc a b ×ˢ Ioc a b ⊆ Icc a b ×ˢ Icc a b :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hg_int : Integrable (Function.uncurry g) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact ((hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hIoc_sub)
  have hG_int : Integrable G (μ.prod μ) := hg_int.indicator hT_meas
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ)
    (f := fun y z ↦ G (y, z)) hG_int
  have hlhs : (∫ y in a..b, ∫ z in y..b, g y z) = ∫ y, ∫ z, G (y, z) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hyb : y ≤ b := hy.2
    rw [intervalIntegral.integral_of_le hyb]
    have hset : Ioc a b ∩ Ici y = Icc y b := by
      ext z
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, hzb⟩, hyz⟩; exact ⟨hyz, hzb⟩
      · rintro ⟨hyz, hzb⟩; exact ⟨⟨lt_of_lt_of_le hy.1 hyz, hzb⟩, hyz⟩
    have hind : (fun z ↦ G (y, z)) = (Ici y).indicator (g y) := by
      ext z
      by_cases h : y ≤ z <;> simp [G, T, h]
    rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_comm, hset, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hrhs : (∫ z in a..b, ∫ y in a..z, g y z) = ∫ z, ∫ y, G (y, z) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have haz : a ≤ z := hz.1.le
    rw [intervalIntegral.integral_of_le haz]
    have hset : Ioc a b ∩ Iic z = Ioc a z := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨hay, _⟩, hyz⟩; exact ⟨hay, hyz⟩
      · rintro ⟨hay, hyz⟩; exact ⟨⟨hay, le_trans hyz hz.2⟩, hyz⟩
    have hind : (fun y ↦ G (y, z)) = (Iic z).indicator (fun y ↦ g y z) := by
      ext y
      by_cases h : y ≤ z <;> simp [G, T, h]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, hset]
  rw [hlhs, hrhs, hswap]

private lemma intervalIntegral_integral_swap_triangle {a b : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.uIcc a b ×ˢ Set.uIcc a b)) :
    (∫ y in a..b, ∫ z in y..b, g y z) = ∫ z in a..b, ∫ y in a..z, g y z := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hg
    exact intervalIntegral_integral_swap_triangle_le hab hg
  · rw [Set.uIcc_of_ge hba] at hg
    have hg_swap : ContinuousOn (Function.uncurry fun z y ↦ g y z) (Icc b a ×ˢ Icc b a) := by
      have hcomm : (Function.uncurry fun z y ↦ g y z) =
          (Function.uncurry g) ∘ Prod.swap := rfl
      rw [hcomm]
      exact hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hsw := intervalIntegral_integral_swap_triangle_le hba hg_swap
    calc
      (∫ y in a..b, ∫ z in y..b, g y z)
          = -∫ y in b..a, -(∫ z in b..y, g y z) := by
            rw [intervalIntegral.integral_symm b a]
            congr 1
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            rw [intervalIntegral.integral_symm b y]
      _ = ∫ y in b..a, ∫ z in b..y, g y z := by
            rw [intervalIntegral.integral_neg, neg_neg]
      _ = ∫ z in b..a, ∫ y in z..a, g y z := hsw.symm
      _ = -∫ z in a..b, -(∫ y in a..z, g y z) := by
            rw [intervalIntegral.integral_symm a b]
            congr 1
            refine intervalIntegral.integral_congr fun z _ ↦ ?_
            rw [intervalIntegral.integral_symm a z]
      _ = ∫ z in a..b, ∫ y in a..z, g y z := by
            rw [intervalIntegral.integral_neg, neg_neg]

/-- Exact inversion identity for the upper Volterra backstepping operator with kernel
`goursatKernel σ` on continuous functions. -/
theorem volterra_upper_inv {σ H : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 H)) {x : ℝ} (hx : x ∈ Set.uIcc 0 H) :
    (f x + ∫ z in x..H, goursatKernel σ x z * f z) +
      ∫ y in x..H, goursatKernel (-σ) x y *
        (f y + ∫ z in y..H, goursatKernel σ y z * f z) = f x := by
  have hsub : Set.uIcc x H ⊆ Set.uIcc 0 H := Set.uIcc_subset_uIcc hx Set.right_mem_uIcc
  have hf_xH : ContinuousOn f (Set.uIcc x H) := hf.mono hsub
  have hg_cont : ContinuousOn (Function.uncurry fun y z ↦
      goursatKernel (-σ) x y * (goursatKernel σ y z * f z))
      (Set.uIcc x H ×ˢ Set.uIcc x H) := by
    refine (((continuous_goursatKernel (-σ)).comp
      (continuous_const.prodMk continuous_fst)).continuousOn).mul ?_
    exact ((continuous_goursatKernel σ).continuousOn).mul
      (hf_xH.comp continuous_snd.continuousOn fun p hp ↦ hp.2)
  have hsplit : (∫ y in x..H, goursatKernel (-σ) x y *
        (f y + ∫ z in y..H, goursatKernel σ y z * f z)) =
      (∫ y in x..H, goursatKernel (-σ) x y * f y) +
        (∫ y in x..H, ∫ z in y..H,
          goursatKernel (-σ) x y * (goursatKernel σ y z * f z)) := by
    have h1 : IntervalIntegrable (fun y ↦ goursatKernel (-σ) x y * f y) volume x H :=
      (((continuous_goursatKernel (-σ)).comp
        (continuous_const.prodMk continuous_id)).continuousOn.mul hf_xH).intervalIntegrable
    have h2_cont : ContinuousOn (fun y ↦ ∫ z in y..H,
        goursatKernel (-σ) x y * (goursatKernel σ y z * f z)) (Set.uIcc x H) := by
      have h_eq : Set.uIcc x H = Icc (min x H) (max x H) := rfl
      rw [h_eq] at hg_cont ⊢
      have h_swap : ContinuousOn (Function.uncurry fun z y ↦
          goursatKernel (-σ) x y * (goursatKernel σ y z * f z))
          (Icc (min x H) (max x H) ×ˢ Icc (min x H) (max x H)) := by
        have hc : (Function.uncurry fun z y ↦
            goursatKernel (-σ) x y * (goursatKernel σ y z * f z)) =
            (Function.uncurry fun y z ↦
              goursatKernel (-σ) x y * (goursatKernel σ y z * f z)) ∘ Prod.swap := rfl
        rw [hc]
        exact hg_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
      exact intervalIntegral.continuousOn_integral_of_continuousOn h_swap
        continuousOn_id continuousOn_const (fun _ hy ↦ hy) (fun _ _ ↦ Set.right_mem_uIcc)
    have h2 : IntervalIntegrable (fun y ↦ goursatKernel (-σ) x y *
        ∫ z in y..H, goursatKernel σ y z * f z) volume x H := by
      have hfun : (fun y ↦ goursatKernel (-σ) x y *
          ∫ z in y..H, goursatKernel σ y z * f z) =
          fun y ↦ ∫ z in y..H, goursatKernel (-σ) x y * (goursatKernel σ y z * f z) := by
        ext y
        exact (intervalIntegral.integral_const_mul _ _).symm
      rw [hfun]
      exact h2_cont.intervalIntegrable
    have hcongr : (∫ y in x..H, goursatKernel (-σ) x y *
        (f y + ∫ z in y..H, goursatKernel σ y z * f z)) =
        (∫ y in x..H, (goursatKernel (-σ) x y * f y +
          goursatKernel (-σ) x y * ∫ z in y..H, goursatKernel σ y z * f z)) :=
      intervalIntegral.integral_congr fun y _ ↦ mul_add _ _ _
    rw [hcongr, intervalIntegral.integral_add h1 h2]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  rw [hsplit, intervalIntegral_integral_swap_triangle hg_cont]
  have hfactor : (∫ z in x..H, ∫ y in x..z,
      goursatKernel (-σ) x y * (goursatKernel σ y z * f z)) =
      ∫ z in x..H, (∫ y in x..z, goursatKernel (-σ) x y * goursatKernel σ y z) * f z := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  rw [hfactor]
  have hi1 : IntervalIntegrable (fun z ↦ goursatKernel σ x z * f z) volume x H :=
    (((continuous_goursatKernel σ).comp
      (continuous_const.prodMk continuous_id)).continuousOn.mul hf_xH).intervalIntegrable
  have hi2 : IntervalIntegrable (fun z ↦ goursatKernel (-σ) x z * f z) volume x H :=
    (((continuous_goursatKernel (-σ)).comp
      (continuous_const.prodMk continuous_id)).continuousOn.mul hf_xH).intervalIntegrable
  have hconv_cont : Continuous (fun z ↦
      ∫ y in x..z, goursatKernel (-σ) x y * goursatKernel σ y z) := by
    have hH : Continuous (Function.uncurry fun (z : ℝ) (y : ℝ) ↦
        goursatKernel (-σ) x y * goursatKernel σ y z) :=
      ((continuous_goursatKernel (-σ)).comp (continuous_const.prodMk continuous_snd)).mul
        ((continuous_goursatKernel σ).comp (continuous_snd.prodMk continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH continuous_id
  have hi3 : IntervalIntegrable (fun z ↦
      (∫ y in x..z, goursatKernel (-σ) x y * goursatKernel σ y z) * f z) volume x H :=
    (hconv_cont.continuousOn.mul hf_xH).intervalIntegrable
  have hcomb : (∫ z in x..H, goursatKernel σ x z * f z) +
      ((∫ z in x..H, goursatKernel (-σ) x z * f z) +
        ∫ z in x..H, (∫ y in x..z, goursatKernel (-σ) x y * goursatKernel σ y z) * f z) = 0 := by
    rw [← intervalIntegral.integral_add hi2 hi3,
      ← intervalIntegral.integral_add hi1 (hi2.add hi3)]
    have hzero : (fun z ↦ goursatKernel σ x z * f z +
        (goursatKernel (-σ) x z * f z +
          (∫ y in x..z, goursatKernel (-σ) x y * goursatKernel σ y z) * f z)) = fun _ ↦ 0 := by
      ext z
      have hres := goursatKernel_resolvent_symm σ x z
      linear_combination f z * hres
    rw [hzero, intervalIntegral.integral_zero]
  linarith

/-- Exact inversion identity for the shifted lower Volterra backstepping operator on
continuous functions. -/
theorem volterra_lower_shifted_inv {σ s : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 s)) {x : ℝ} (hx : x ∈ Set.uIcc 0 s) :
    (f x + ∫ z in (0 : ℝ)..x, goursatKernel σ (s - x) (s - z) * f z) +
      ∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s - x) (s - y) *
        (f y + ∫ z in (0 : ℝ)..y, goursatKernel σ (s - y) (s - z) * f z) = f x := by
  let g : ℝ → ℝ := fun u ↦ f (s - u)
  have hmaps : MapsTo (fun u ↦ s - u) (Set.uIcc 0 s) (Set.uIcc 0 s) := by
    intro u hu
    rcases le_total 0 s with hs | hs
    · rw [Set.uIcc_of_le hs] at hu ⊢
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · rw [Set.uIcc_of_ge hs] at hu ⊢
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hg : ContinuousOn g (Set.uIcc 0 s) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hinv := volterra_upper_inv (σ := σ) (H := s) hg (hmaps hx)
  have hsub1 : (∫ w in (s - x)..s, goursatKernel σ (s - x) w * g w) =
      ∫ z in (0 : ℝ)..x, goursatKernel σ (s - x) (s - z) * f z := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun w ↦ goursatKernel σ (s - x) w * f (s - w)) s (a := 0) (b := x)
    simpa [g, sub_sub_cancel] using h.symm
  have hsub2 : (∫ v in (s - x)..s, goursatKernel (-σ) (s - x) v *
        (g v + ∫ w in v..s, goursatKernel σ v w * g w)) =
      ∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s - x) (s - y) *
        (f y + ∫ z in (0 : ℝ)..y, goursatKernel σ (s - y) (s - z) * f z) := by
    have houter := intervalIntegral.integral_comp_sub_left
      (fun v ↦ goursatKernel (-σ) (s - x) v *
        (g v + ∫ w in v..s, goursatKernel σ v w * g w)) s (a := 0) (b := x)
    simp only [sub_zero] at houter
    rw [← houter]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hinner := intervalIntegral.integral_comp_sub_left
      (fun w ↦ goursatKernel σ (s - y) w * f (s - w)) s (a := 0) (b := y)
    simp only [sub_zero, sub_sub_cancel] at hinner
    simp only [g, sub_sub_cancel]
    rw [hinner]
  rw [hsub1, hsub2] at hinv
  simpa only [g, sub_sub_cancel] using hinv

end PDE.Backstepping
