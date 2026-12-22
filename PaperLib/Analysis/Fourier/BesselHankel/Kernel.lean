/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Defs
public import PaperLib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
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
# Canonical Unitary Hankel Kernel, Gaussian Formula, and Weber's Second Exponential Integral

Defines the canonical unitary 1D and `N`-dimensional Hankel kernels (`hankelKernel1D`,
`hankelKernel`) using the `L²`-unitary normalization
`φ̃_α(z) = z^{-(α - 1)/2} J_{(α - 1)/2}(z)` (extended continuously to `z = 0` with value
`(2^{(α - 1)/2} Γ((α + 1)/2))⁻¹`), and proves:

* Regularized hypergeometric representation `hankelKernel1D_eq_regularizedHGFun`, global power
  series `hasSum_hankelKernel1D`, continuity on `[0, ∞)` (`continuousOn_hankelKernel1D`),
  measurability, and exact `α = 0` specialization `hankelKernel1D 0 z = √(2 / π) * cos z`.
* Growth bounds: exponential bound `abs_hankelKernel1D_le_exp` for all `-1 < α` and uniform bound
  `abs_hankelKernel1D_le_const` for `0 ≤ α`.
* Integral transforms `hankelIntegral1D` and `hankelIntegral`.
* **Gaussian Hankel formula** (`integral_exp_neg_mul_sq_mul_hankelKernel1D`).
* **Weber's second exponential integral** (`integral_exp_neg_mul_sq_mul_hankelKernel1D_mul`):
  `∫ ξ in Ioi 0, exp (-t * ξ^2) * φ̃_α(x ξ) * φ̃_α(y ξ) * ξ^α = besselHeatKernel1D α t x y`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Canonical Unitary 1D and `N`-Dimensional Hankel Kernels -/

/-- Canonical unitary 1D Hankel kernel `φ̃_α(z) = z^{-(α-1)/2} J_{(α-1)/2}(z)`, extended by
continuity to `z = 0` with value `(2^{(α-1)/2} Γ((α+1)/2))⁻¹`. -/
def hankelKernel1D (α z : ℝ) : ℝ :=
  if z = 0 then (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
  else z ^ (-(α - 1) / 2) * Real.besselJ ((α - 1) / 2) z

/-- Definitional unfolding of `hankelKernel1D`. -/
theorem hankelKernel1D_def (α z : ℝ) :
    hankelKernel1D α z =
      if z = 0 then (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
      else z ^ (-(α - 1) / 2) * Real.besselJ ((α - 1) / 2) z := rfl

/-- Value of `hankelKernel1D` at `z = 0`. -/
@[simp] theorem hankelKernel1D_zero (α : ℝ) :
    hankelKernel1D α 0 = (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹ := by
  simp [hankelKernel1D_def]

/-- Value of `hankelKernel1D` for `z ≠ 0`. -/
theorem hankelKernel1D_of_ne_zero (α : ℝ) {z : ℝ} (hz : z ≠ 0) :
    hankelKernel1D α z = z ^ (-(α - 1) / 2) * Real.besselJ ((α - 1) / 2) z := by
  simp [hankelKernel1D_def, hz]

/-- Regularized hypergeometric representation of `hankelKernel1D α z` for ALL `0 ≤ z`. -/
theorem hankelKernel1D_eq_regularizedHGFun (α : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    hankelKernel1D α z =
      (2 : ℝ) ^ (-((α - 1) / 2)) *
        (Complex.regularizedHGFun 0 {(((α + 1) / 2 : ℝ) : ℂ)} ((-((z / 2) ^ 2) : ℝ) : ℂ)).re := by
  rcases hz.eq_or_lt with rfl | hz0
  · rw [hankelKernel1D_zero, zero_div, zero_pow two_ne_zero, neg_zero,
      Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re,
      Real.rpow_neg two_pos.le, mul_inv]
  · rw [hankelKernel1D_of_ne_zero α hz0.ne', Real.besselJ_eq_rpow_mul,
      show (α - 1) / 2 + 1 = (α + 1) / 2 by ring, ← mul_assoc, div_eq_mul_inv z 2,
      Real.mul_rpow hz0.le (by positivity : (0 : ℝ) ≤ 2⁻¹),
      show -(α - 1) / 2 = -((α - 1) / 2) by ring, ← mul_assoc, ← Real.rpow_add hz0,
      neg_add_cancel, Real.rpow_zero, one_mul, Real.inv_rpow two_pos.le,
      ← Real.rpow_neg two_pos.le]

/-- Continuity of `hankelKernel1D α` on `[0, ∞)`. -/
theorem continuousOn_hankelKernel1D (α : ℝ) : ContinuousOn (hankelKernel1D α) (Set.Ici 0) := by
  have hmap : Continuous fun z : ℝ ↦ ((α + 1) / 2, -((z / 2) ^ 2)) :=
    continuous_const.prodMk (((continuous_id.div_const 2).pow 2).neg)
  have hreg := Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp hmap
  exact (continuous_const.mul hreg).continuousOn.congr fun z hz ↦
    hankelKernel1D_eq_regularizedHGFun α hz

/-- Measurability of `hankelKernel1D α` on `ℝ`. -/
theorem measurable_hankelKernel1D (α : ℝ) : Measurable (hankelKernel1D α) := by
  have heq : hankelKernel1D α = fun z ↦
      if z = 0 then (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
      else z ^ (-(α - 1) / 2) * ((z / 2) ^ ((α - 1) / 2) *
        (Complex.regularizedHGFun 0 {(((α + 1) / 2 : ℝ) : ℂ)}
          ((-((z / 2) ^ 2) : ℝ) : ℂ)).re) := by
    ext z; rw [hankelKernel1D_def]
    split_ifs
    · rfl
    · rw [Real.besselJ_eq_rpow_mul, show (α - 1) / 2 + 1 = (α + 1) / 2 by ring]
  rw [heq]
  have hmap : Continuous fun z : ℝ ↦ ((α + 1) / 2, -((z / 2) ^ 2)) :=
    continuous_const.prodMk (((continuous_id.div_const 2).pow 2).neg)
  have hreg := (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp hmap).measurable
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_id.pow_const _).mul (((measurable_id.div_const 2).pow_const _).mul hreg))

/-- Global power-series expansion of `hankelKernel1D α z` for all `0 ≤ z`. -/
theorem hasSum_hankelKernel1D (α : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    HasSum (fun m : ℕ ↦
        (-1 : ℝ) ^ m * (2 : ℝ) ^ (-((α - 1) / 2)) * (z / 2) ^ (2 * m) /
          ((m ! : ℝ) * Real.Gamma ((α + 1) / 2 + m)))
      (hankelKernel1D α z) := by
  rw [hankelKernel1D_eq_regularizedHGFun α hz]
  refine ((Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re ((α + 1) / 2)
    (-((z / 2) ^ 2))).mul_left ((2 : ℝ) ^ (-((α - 1) / 2)))).congr_fun fun m ↦ ?_
  rw [neg_pow ((z / 2) ^ 2) m, ← pow_mul]; ring

/-- Specialization at `α = 0`: `hankelKernel1D 0 z = √(2 / π) * cos z` for `0 ≤ z`
(the canonical unitary cosine-transform kernel). -/
theorem hankelKernel1D_zero_param {z : ℝ} (hz : 0 ≤ z) :
    hankelKernel1D 0 z = Real.sqrt (2 / Real.pi) * Real.cos z := by
  rcases hz.eq_or_lt with rfl | hz0
  · rw [hankelKernel1D_zero, show ((0 : ℝ) - 1) / 2 = -(1 / 2) by norm_num,
      show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow, Real.cos_zero, mul_one,
      mul_inv, inv_inv, Real.sqrt_div two_pos.le, div_eq_mul_inv]
  · rw [hankelKernel1D_of_ne_zero 0 hz0.ne', show ((0 : ℝ) - 1) / 2 = -1 / 2 by norm_num,
      show -((0 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.besselJ_neg_one_half hz0,
      ← Real.sqrt_eq_rpow, ← mul_assoc, ← Real.sqrt_mul hz0.le]
    congr 2; field_simp [hz0.ne', Real.pi_ne_zero]

private theorem gamma_add_nat_ge {r : ℝ} (hr : 0 < r) (m : ℕ) :
    Real.Gamma r * (min r 1) ^ m * (m ! : ℝ) ≤ Real.Gamma (r + m) := by
  set δ : ℝ := min r 1
  have hδpos : 0 < δ := lt_min hr zero_lt_one
  induction m with
  | zero => simp
  | succ k ih =>
    have hΓk : 0 < r + (k : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hΓk.ne', pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hstep : δ * ((k : ℝ) + 1) ≤ r + (k : ℝ) := by
      have h1 : δ * (k : ℝ) ≤ 1 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right r 1) (Nat.cast_nonneg k)
      linarith [min_le_left r 1]
    calc Real.Gamma r * (δ ^ k * δ) * (((k : ℝ) + 1) * (k ! : ℝ))
        = (δ * ((k : ℝ) + 1)) * (Real.Gamma r * δ ^ k * (k ! : ℝ)) := by ring
      _ ≤ (r + (k : ℝ)) * Real.Gamma (r + k) := mul_le_mul hstep ih (by positivity) hΓk.le

private theorem four_pow_mul_sq_factorial_ge (m : ℕ) :
    ((2 * m)! : ℝ) ≤ (4 : ℝ) ^ m * ((m ! : ℝ) ^ 2) := by
  have hch : (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow (2 * m) m
  have hnat : (2 * m).choose m * (m ! * m !) = (2 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, mul_assoc] at h; exact h
  have hcast : ((2 * m).choose m : ℝ) * ((m ! : ℝ) * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
    exact_mod_cast hnat
  have hpow : (2 ^ (2 * m) : ℝ) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  rw [← hcast, sq, ← hpow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (by positivity)

/-- Exponential growth bound on `hankelKernel1D α z` valid for ALL `-1 < α` and `0 ≤ z`. -/
theorem abs_hankelKernel1D_le_exp {α : ℝ} (hα : -1 < α) {z : ℝ} (hz : 0 ≤ z) :
    |hankelKernel1D α z| ≤
      (2 : ℝ) ^ (-((α - 1) / 2)) / Real.Gamma ((α + 1) / 2) *
        Real.exp (z / Real.sqrt (min ((α + 1) / 2) 1)) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  set δ : ℝ := min r 1
  have hδ : 0 < δ := lt_min hr zero_lt_one
  set C : ℝ := (2 : ℝ) ^ (-((α - 1) / 2)) / Real.Gamma r
  have hC : 0 ≤ C := div_nonneg (Real.rpow_nonneg two_pos.le _) (Real.Gamma_pos_of_pos hr).le
  set u : ℝ := z / Real.sqrt δ
  have hu : 0 ≤ u := div_nonneg hz (Real.sqrt_pos.mpr hδ).le
  have hseries := hasSum_hankelKernel1D α hz
  have hterm (m : ℕ) :
      |(-1 : ℝ) ^ m * (2 : ℝ) ^ (-((α - 1) / 2)) * (z / 2) ^ (2 * m) /
        ((m ! : ℝ) * Real.Gamma (r + m))| ≤ C * (u ^ (2 * m) / ((2 * m)! : ℝ)) := by
    have hΓm : 0 < Real.Gamma (r + m) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.rpow_nonneg two_pos.le _), abs_of_nonneg (by positivity),
      abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) hΓm)]
    have hlow : Real.Gamma r * δ ^ m * (m ! : ℝ) ^ 2 ≤ (m ! : ℝ) * Real.Gamma (r + m) := by
      have h1 := mul_le_mul_of_nonneg_left (gamma_add_nat_ge hr m)
        (Nat.cast_nonneg (α := ℝ) m !)
      linarith [show (m ! : ℝ) * (Real.Gamma r * δ ^ m * (m ! : ℝ)) =
        Real.Gamma r * δ ^ m * (m ! : ℝ) ^ 2 by ring]
    have hnum : (z / 2) ^ (2 * m) = z ^ (2 * m) / (4 : ℝ) ^ m := by
      rw [div_pow, pow_mul (2 : ℝ) 2 m]; norm_num
    have hu_pow : u ^ (2 * m) = z ^ (2 * m) / δ ^ m := by
      dsimp [u]; rw [div_pow, pow_mul (Real.sqrt δ) 2 m, Real.sq_sqrt hδ.le]
    have hden_pos : 0 < Real.Gamma r * δ ^ m * (m ! : ℝ) ^ 2 :=
      mul_pos (mul_pos (Real.Gamma_pos_of_pos hr) (pow_pos hδ m)) (by positivity)
    calc (2 : ℝ) ^ (-((α - 1) / 2)) * (z / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m))
        ≤ (2 : ℝ) ^ (-((α - 1) / 2)) * (z / 2) ^ (2 * m) /
            (Real.Gamma r * δ ^ m * (m ! : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hlow
      _ = C * (z ^ (2 * m) / δ ^ m / ((4 : ℝ) ^ m * (m ! : ℝ) ^ 2)) := by
          dsimp [C]; rw [hnum]; field_simp [(Real.Gamma_pos_of_pos hr).ne', (pow_pos hδ m).ne']
      _ ≤ C * (u ^ (2 * m) / ((2 * m)! : ℝ)) := by
          rw [hu_pow]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (four_pow_mul_sq_factorial_ge m)) hC
  have hexp_sum : HasSum (fun k : ℕ ↦ u ^ k / (k ! : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have heven_sum : Summable (fun m : ℕ ↦ u ^ (2 * m) / ((2 * m)! : ℝ)) :=
    hexp_sum.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have heven_le : ∑' m : ℕ, u ^ (2 * m) / ((2 * m)! : ℝ) ≤ Real.exp u := by
    rw [← hexp_sum.tsum_eq]
    exact heven_sum.tsum_le_tsum_of_inj (fun m ↦ 2 * m) (mul_right_injective₀ two_ne_zero)
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hexp_sum.summable
  have hnorm_term (m : ℕ) :
      ‖(-1 : ℝ) ^ m * (2 : ℝ) ^ (-((α - 1) / 2)) * (z / 2) ^ (2 * m) /
        ((m ! : ℝ) * Real.Gamma (r + m))‖ ≤ C * (u ^ (2 * m) / ((2 * m)! : ℝ)) := by
    rw [Real.norm_eq_abs]; exact hterm m
  have hsum_abs : Summable fun m : ℕ ↦
      ‖(-1 : ℝ) ^ m * (2 : ℝ) ^ (-((α - 1) / 2)) * (z / 2) ^ (2 * m) /
        ((m ! : ℝ) * Real.Gamma (r + m))‖ :=
    (heven_sum.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_term
  have hnorm_le : ‖hankelKernel1D α z‖ ≤ ∑' m : ℕ, C * (u ^ (2 * m) / ((2 * m)! : ℝ)) := by
    rw [← hseries.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_abs).trans
      (hsum_abs.tsum_le_tsum hnorm_term (heven_sum.mul_left C))
  calc |hankelKernel1D α z| = ‖hankelKernel1D α z‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * ∑' m : ℕ, u ^ (2 * m) / ((2 * m)! : ℝ) := by rwa [tsum_mul_left] at hnorm_le
    _ ≤ C * Real.exp u := mul_le_mul_of_nonneg_left heven_le hC

/-- Uniform bound on `hankelKernel1D α z` for `0 ≤ α` and `0 ≤ z`. -/
theorem abs_hankelKernel1D_le_const {α : ℝ} (hα : 0 ≤ α) {z : ℝ} (hz : 0 ≤ z) :
    |hankelKernel1D α z| ≤ (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹ := by
  have hΓpos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rcases hz.eq_or_lt with rfl | hz0
  · rw [hankelKernel1D_zero, abs_of_nonneg (by positivity)]
  rcases hα.eq_or_lt with rfl | hαpos
  · rw [hankelKernel1D_zero_param hz0.le, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      show ((0 : ℝ) - 1) / 2 = -(1 / 2) by norm_num, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow,
      mul_inv, inv_inv, ← div_eq_mul_inv, ← Real.sqrt_div two_pos.le]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one z)
  · rw [hankelKernel1D_of_ne_zero α hz0.ne', abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
    have hJ := Real.abs_besselJ_le_div_Gamma (ν := (α - 1) / 2) (by linarith) hz0
    rw [show (α - 1) / 2 + 1 = (α + 1) / 2 by ring] at hJ
    calc z ^ (-(α - 1) / 2) * |Real.besselJ ((α - 1) / 2) z|
        ≤ z ^ (-(α - 1) / 2) * ((z / 2) ^ ((α - 1) / 2) / Real.Gamma ((α + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hz0.le _)
      _ = (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹ := by
          rw [div_eq_mul_inv z 2, Real.mul_rpow hz0.le (by positivity),
            Real.inv_rpow two_pos.le, show -(α - 1) / 2 = -((α - 1) / 2) by ring,
            ← mul_div_assoc, ← mul_assoc, ← Real.rpow_add hz0, neg_add_cancel,
            Real.rpow_zero, one_mul, mul_inv, div_eq_mul_inv, mul_comm]

/-- Multidimensional unitary Hankel kernel `φ̃_α(x, ξ) = ∏_{j=1}^N φ̃_{α_j}(x_j ξ_j)`. -/
def hankelKernel {N : ℕ} (α : Fin N → ℝ) (x ξ : PosOrthant N) : ℝ :=
  ∏ j : Fin N, hankelKernel1D (α j) (x.val j * ξ.val j)

/-- Definitional unfolding of `hankelKernel`. -/
theorem hankelKernel_def {N : ℕ} (α : Fin N → ℝ) (x ξ : PosOrthant N) :
    hankelKernel α x ξ = ∏ j : Fin N, hankelKernel1D (α j) (x.val j * ξ.val j) := rfl

/-- In dimension `0`, the empty product `hankelKernel` equals `1`. -/
@[simp] theorem hankelKernel_zero_dim (α : Fin 0 → ℝ) (x ξ : PosOrthant 0) :
    hankelKernel α x ξ = 1 := by simp [hankelKernel_def]

/-- Symmetry of `hankelKernel` in `x` and `ξ`. -/
theorem hankelKernel_comm {N : ℕ} (α : Fin N → ℝ) (x ξ : PosOrthant N) :
    hankelKernel α x ξ = hankelKernel α ξ x :=
  Finset.prod_congr rfl fun j _ ↦ by rw [mul_comm]

/-- Joint measurability of `hankelKernel α` on `PosOrthant N × PosOrthant N`. -/
theorem measurable_hankelKernel {N : ℕ} (α : Fin N → ℝ) :
    Measurable fun p : PosOrthant N × PosOrthant N ↦ hankelKernel α p.1 p.2 := by
  simp only [hankelKernel_def]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_hankelKernel1D (α j)).comp
      ((((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal).measurable.comp
        measurable_fst).mul (((EuclideanSpace.proj j).continuous.comp
          continuous_subtypeVal).measurable.comp measurable_snd))

/-- One-dimensional integral Hankel transform on `(0, ∞)` with weight `x^α`. -/
def hankelIntegral1D (α : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ)

/-- Definitional unfolding of `hankelIntegral1D`. -/
theorem hankelIntegral1D_def (α : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    hankelIntegral1D α f ξ =
      ∫ x in Set.Ioi (0 : ℝ), f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ) := rfl

/-- Multidimensional integral Hankel transform on `PosOrthant N` against `besselMeasure α`. -/
def hankelIntegral {N : ℕ} (α : Fin N → ℝ) (f : PosOrthant N → ℂ) (ξ : PosOrthant N) : ℂ :=
  ∫ x : PosOrthant N, f x * (hankelKernel α x ξ : ℂ) ∂(besselMeasure α)

/-- Definitional unfolding of `hankelIntegral`. -/
theorem hankelIntegral_def {N : ℕ} (α : Fin N → ℝ) (f : PosOrthant N → ℂ) (ξ : PosOrthant N) :
    hankelIntegral α f ξ =
      ∫ x : PosOrthant N, f x * (hankelKernel α x ξ : ℂ) ∂(besselMeasure α) := rfl

/-! ### 2. Gaussian Hankel Formula -/

/-- **Gaussian Hankel formula**: for `-1 < α`, `0 < a`, and `0 ≤ ξ`,
`∫ x in Ioi 0, exp (-a * x^2) * hankelKernel1D α (x * ξ) * x^α =
(2 * a)^(-(α + 1)/2) * exp (-ξ^2 / (4 * a))`. -/
theorem integral_exp_neg_mul_sq_mul_hankelKernel1D {α a ξ : ℝ} (hα : -1 < α) (ha : 0 < a)
    (hξ : 0 ≤ ξ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α =
      (2 * a) ^ (-(α + 1) / 2) * Real.exp (-ξ ^ 2 / (4 * a)) := by
  set β : ℝ := (α - 1) / 2; set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let F (m : ℕ) (x : ℝ) : ℝ :=
    (-1 : ℝ) ^ m * (2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) *
      (x ^ (2 * (m : ℝ) + α) * Real.exp (-a * x ^ 2))
  let bound (m : ℕ) (x : ℝ) : ℝ :=
    (2 : ℝ) ^ (-β) * (ξ / 2) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (r + m)) *
      (x ^ (2 * (m : ℝ) + α) * Real.exp (-a * x ^ 2))
  have hF_meas (m : ℕ) : AEStronglyMeasurable (F m) (volume.restrict (Set.Ioi 0)) :=
    (by dsimp [F]; fun_prop : Measurable (F m)).aestronglyMeasurable
  have hbound_nn (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ bound m x := by
    have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < r + m)
    dsimp [bound]; positivity
  have hF_le (m : ℕ) : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ‖F m x‖ ≤ bound m x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_eq_abs, show F m x = (-1 : ℝ) ^ m * bound m x by dsimp [F, bound]; ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hbound_nn m hx0)]
  have hterm_int (m : ℕ) : ∫ x in Set.Ioi (0 : ℝ), bound m x =
      (2 * a) ^ (-r) * ((ξ ^ 2 / (4 * a)) ^ m / (m ! : ℝ)) := by
    have hγ : -1 < 2 * (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
    dsimp [bound]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_sq_Ioi hγ ha,
      show (2 * (m : ℝ) + α + 1) / 2 = r + m by dsimp [r]; ring,
      show -(2 * (m : ℝ) + α + 1) / 2 = -(r + m) by dsimp [r]; ring]
    have hΓ : Real.Gamma (r + m) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have h2r : (2 : ℝ) ^ (-β) * 2⁻¹ = (2 : ℝ) ^ (-r) := by
      rw [show -r = -β + (-1) by dsimp [r, β]; ring, Real.rpow_add two_pos, Real.rpow_neg_one]
    have har : a ^ (-(r + (m : ℝ))) = a ^ (-r) * (a ^ m)⁻¹ := by
      rw [show -(r + (m : ℝ)) = -r + (-(m : ℝ)) by ring, Real.rpow_add ha,
        Real.rpow_neg ha.le (m : ℝ), Real.rpow_natCast]
    have h2a : (2 * a) ^ (-r) = (2 : ℝ) ^ (-r) * a ^ (-r) := Real.mul_rpow two_pos.le ha.le
    have hξp : (ξ / 2) ^ (2 * m) = ξ ^ (2 * m) / (4 : ℝ) ^ m := by
      rw [div_pow, pow_mul (2 : ℝ) 2 m]; norm_num
    rw [h2a, ← h2r, har, hξp, div_pow, ← pow_mul, mul_pow]
    field_simp [hΓ, (pow_pos ha m).ne']
  have hbound_summable : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), Summable fun m ↦ bound m x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hs := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re r
      ((x * ξ / 2) ^ 2)).summable.mul_left ((2 : ℝ) ^ (-β) * (x ^ α * Real.exp (-a * x ^ 2)))
    refine hs.congr fun m ↦ ?_
    dsimp [bound]
    have hxp : x ^ (2 * (m : ℝ) + α) = x ^ (2 * m) * x ^ α := by
      rw [Real.rpow_add hx0, show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hxp, ← pow_mul, show (x * ξ / 2) ^ (2 * m) = x ^ (2 * m) * (ξ / 2) ^ (2 * m) by
      rw [← mul_pow]; congr 1; ring]
    ring
  have hbound_int : Integrable (fun x ↦ ∑' m, bound m x) (volume.restrict (Set.Ioi 0)) := by
    refine ⟨(Measurable.tsum fun m ↦ (by dsimp [bound]; fun_prop : Measurable (bound m)))
      |>.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x in Set.Ioi (0 : ℝ), ‖∑' m, bound m x‖ₑ =
        ∫⁻ x in Set.Ioi (0 : ℝ), ∑' m, ENNReal.ofReal (bound m x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hbound_summable] with x hx hxs
      rw [Real.eNorm_eq_ofReal (tsum_nonneg fun m ↦ hbound_nn m (mem_Ioi.mp hx)),
        ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hbound_nn m (mem_Ioi.mp hx)) hxs]
    rw [heq, lintegral_tsum]
    · have hli (m : ℕ) : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (bound m x) =
          ENNReal.ofReal ((2 * a) ^ (-r) * ((ξ ^ 2 / (4 * a)) ^ m / (m ! : ℝ))) := by
        have hint : IntegrableOn (bound m) (Set.Ioi 0) volume := by
          dsimp [bound]
          exact (integrableOn_rpow_mul_exp_neg_mul_sq ha
            (by linarith [Nat.cast_nonneg (α := ℝ) m])).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hbound_nn m (mem_Ioi.mp hx)),
          hterm_int m]
      simp_rw [hli]
      have hexp0 : HasSum (fun m : ℕ ↦ (ξ ^ 2 / (4 * a)) ^ m / (m ! : ℝ))
          (Real.exp (ξ ^ 2 / (4 * a))) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (ξ ^ 2 / (4 * a))
      have hexp := hexp0.mul_left ((2 * a) ^ (-r))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hexp.summable, hexp.tsum_eq]
      exact ENNReal.ofReal_lt_top
    · intro m
      exact (ENNReal.measurable_ofReal.comp (by dsimp [bound]; fun_prop)).aemeasurable
  have hlim : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      HasSum (fun m ↦ F m x) (Real.exp (-a * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hs := ((hasSum_hankelKernel1D α (mul_nonneg hx0.le hξ)).mul_left
      (Real.exp (-a * x ^ 2))).mul_right (x ^ α)
    refine hs.congr_fun fun m ↦ ?_
    dsimp [F]
    have hxp : x ^ (2 * (m : ℝ) + α) = x ^ (2 * m) * x ^ α := by
      rw [Real.rpow_add hx0, show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hxp, show (x * ξ / 2) ^ (2 * m) = x ^ (2 * m) * (ξ / 2) ^ (2 * m) by
      rw [← mul_pow]; congr 1; ring]
    ring
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le hbound_summable
    hbound_int hlim
  have hval (m : ℕ) : ∫ x in Set.Ioi (0 : ℝ), F m x =
      (2 * a) ^ (-r) * ((-ξ ^ 2 / (4 * a)) ^ m / (m ! : ℝ)) := by
    have hF_eq : F m = fun x ↦ (-1 : ℝ) ^ m * bound m x := funext fun x ↦ by dsimp [F, bound]; ring
    rw [hF_eq, integral_const_mul, hterm_int m,
      show -ξ ^ 2 / (4 * a) = (-1 : ℝ) * (ξ ^ 2 / (4 * a)) by ring, mul_pow]
    ring
  have hexp0_neg : HasSum (fun m : ℕ ↦ (-ξ ^ 2 / (4 * a)) ^ m / (m ! : ℝ))
      (Real.exp (-ξ ^ 2 / (4 * a))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-ξ ^ 2 / (4 * a))
  have hexp_neg := hexp0_neg.mul_left ((2 * a) ^ (-r))
  have hdom2 : HasSum (fun m : ℕ ↦ (2 * a) ^ (-r) * ((-ξ ^ 2 / (4 * a)) ^ m / (m ! : ℝ)))
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * hankelKernel1D α (x * ξ) * x ^ α) :=
    hdom.congr_fun fun m ↦ (hval m).symm
  rw [show -(α + 1) / 2 = -r by dsimp [r]; ring]
  exact hdom2.unique hexp_neg

/-! ### 3. Chu–Vandermonde Pochhammer Identity and Weber's Second Exponential Integral -/

private lemma nat_descFactorial_succ_left (k m : ℕ) :
    ((k + 1).descFactorial m : ℝ) =
      (k.descFactorial m : ℝ) + (m : ℝ) * (k.descFactorial (m - 1) : ℝ) := by
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_succ, mul_add,
        Nat.factorial_succ]
      ring)

private lemma chu_vandermonde_pochhammer :
    ∀ (k : ℕ) (c : ℝ) (j : ℕ),
      ∑ m ∈ Finset.range (j + 1),
        (j.choose m : ℝ) * (k.descFactorial m : ℝ) * (ascPochhammer ℝ (j - m)).eval (c + m) =
      (ascPochhammer ℝ j).eval (c + k) := by
  intro k
  induction k with
  | zero =>
    intro c j
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      have h0 : Nat.descFactorial 0 m = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hm)
      simp [h0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h
  | succ k ih =>
    intro c j
    cases j with
    | zero => simp
    | succ j' =>
      have hsplit :
          ∑ m ∈ Finset.range (j' + 2),
            ((j' + 1).choose m : ℝ) * ((k + 1).descFactorial m : ℝ) *
              (ascPochhammer ℝ (j' + 1 - m)).eval (c + m) =
          (∑ m ∈ Finset.range (j' + 2),
            ((j' + 1).choose m : ℝ) * (k.descFactorial m : ℝ) *
              (ascPochhammer ℝ (j' + 1 - m)).eval (c + m)) +
          ∑ r ∈ Finset.range (j' + 1),
            ((j' + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) * (k.descFactorial r : ℝ) *
              (ascPochhammer ℝ (j' - r)).eval (c + (r + 1 : ℕ)) := by
        have hterm (m : ℕ) :
            ((j' + 1).choose m : ℝ) * ((k + 1).descFactorial m : ℝ) *
              (ascPochhammer ℝ (j' + 1 - m)).eval (c + m) =
            ((j' + 1).choose m : ℝ) * (k.descFactorial m : ℝ) *
              (ascPochhammer ℝ (j' + 1 - m)).eval (c + m) +
            ((j' + 1).choose m : ℝ) * (m : ℝ) * (k.descFactorial (m - 1) : ℝ) *
              (ascPochhammer ℝ (j' + 1 - m)).eval (c + m) := by
          rw [nat_descFactorial_succ_left]; ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero, Nat.cast_add, Nat.cast_one]
      have hsecond :
          ∑ r ∈ Finset.range (j' + 1),
            ((j' + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) * (k.descFactorial r : ℝ) *
              (ascPochhammer ℝ (j' - r)).eval (c + (r + 1 : ℕ)) =
          ((j' : ℝ) + 1) * (ascPochhammer ℝ j').eval (c + 1 + k) := by
        have hch (r : ℕ) :
            ((j' + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
              ((j' : ℝ) + 1) * (j'.choose r : ℝ) := by
          exact_mod_cast (by have h := Nat.add_one_mul_choose_eq j' r; linarith)
        rw [← ih (c + 1) j', Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hch r, show c + ((r + 1 : ℕ) : ℝ) = c + 1 + (r : ℝ) by push_cast; ring]
        ring
      rw [hsplit, ih c (j' + 1), hsecond]
      have hL : (ascPochhammer ℝ (j' + 1)).eval (c + k) =
          (c + k) * (ascPochhammer ℝ j').eval (c + k + 1) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hR : (ascPochhammer ℝ (j' + 1)).eval (c + (k + 1 : ℕ)) =
          (c + k + 1 + j') * (ascPochhammer ℝ j').eval (c + k + 1) := by
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast,
          show c + ((k + 1 : ℕ) : ℝ) = c + k + 1 by push_cast; ring]
        ring
      rw [show c + 1 + (k : ℝ) = c + k + 1 by ring, hL, hR]
      ring

private lemma gamma_add_nat_eq_ascPochhammer {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Real.Gamma (c + n) = (ascPochhammer ℝ n).eval c * Real.Gamma c := by
  have hne : ∀ k : ℕ, c ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (div_eq_iff (Real.Gamma_pos_of_pos hc).ne').mp (Real.Gamma_add_nat_div_Gamma_eq c hne)

private lemma gamma_chu_vandermonde {c : ℝ} (hc : 0 < c) (j k : ℕ) :
    Real.Gamma (c + j + k) / ((j ! : ℝ) * (k ! : ℝ) * Real.Gamma (c + j) * Real.Gamma (c + k)) =
      ∑ m : Fin (min j k + 1),
        (((m.val ! : ℝ) * ((j - m.val)! : ℝ) * ((k - m.val)! : ℝ) *
          Real.Gamma (c + m.val)))⁻¹ := by
  have hcv := chu_vandermonde_pochhammer k c j
  have hΓk : 0 < Real.Gamma (c + k) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hΓj : 0 < Real.Gamma (c + j) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have htrim :
      ∑ m ∈ Finset.range (j + 1),
        (j.choose m : ℝ) * (k.descFactorial m : ℝ) * (ascPochhammer ℝ (j - m)).eval (c + m) =
      ∑ m ∈ Finset.range (min j k + 1),
        (j.choose m : ℝ) * (k.descFactorial m : ℝ) * (ascPochhammer ℝ (j - m)).eval (c + m) := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left j k)))
      fun m hm hnot ↦ ?_).symm
    have hgt : k < m := by simp only [Finset.mem_range] at hm hnot; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
  rw [htrim, ← Fin.sum_univ_eq_sum_range] at hcv
  have hLHS : Real.Gamma (c + j + k) =
      (ascPochhammer ℝ j).eval (c + k) * Real.Gamma (c + k) := by
    rw [show c + (j : ℝ) + (k : ℝ) = (c + k) + j by ring]
    exact gamma_add_nat_eq_ascPochhammer (by linarith [Nat.cast_nonneg (α := ℝ) k]) j
  rw [hLHS, ← hcv, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmj : m.val ≤ j := by omega
  have hmk : m.val ≤ k := by omega
  have hΓm : 0 < Real.Gamma (c + m.val) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m.val])
  have hpoch : (ascPochhammer ℝ (j - m.val)).eval (c + m.val) * Real.Gamma (c + m.val) =
      Real.Gamma (c + j) := by
    have h := gamma_add_nat_eq_ascPochhammer
      (by linarith [Nat.cast_nonneg (α := ℝ) m.val] : 0 < c + m.val) (j - m.val)
    rw [show c + (m.val : ℝ) + ((j - m.val : ℕ) : ℝ) = c + (j : ℝ) by
      rw [Nat.cast_sub hmj]; ring] at h
    exact h.symm
  have hch_nat : j.choose m.val * (m.val ! * (j - m.val)!) = j ! := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hmj
  have hdf_nat : k.descFactorial m.val * (k - m.val)! = k ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (m.val !)]
    exact Nat.choose_mul_factorial_mul_factorial hmk
  have hne : (j ! : ℝ) ≠ 0 := by positivity
  have hne2 : (k ! : ℝ) ≠ 0 := by positivity
  have hne3 : (m.val ! : ℝ) ≠ 0 := by positivity
  have hne4 : ((j - m.val)! : ℝ) ≠ 0 := by positivity
  have hne5 : ((k - m.val)! : ℝ) ≠ 0 := by positivity
  have hpoch_eq : (ascPochhammer ℝ (j - m.val)).eval (c + m.val) =
      Real.Gamma (c + j) / Real.Gamma (c + m.val) := eq_div_of_mul_eq hΓm.ne' hpoch
  have hch_eq : (j.choose m.val : ℝ) = (j ! : ℝ) / ((m.val ! : ℝ) * ((j - m.val)! : ℝ)) :=
    eq_div_of_mul_eq (mul_ne_zero hne3 hne4) (by exact_mod_cast hch_nat)
  have hdf_eq : (k.descFactorial m.val : ℝ) = (k ! : ℝ) / ((k - m.val)! : ℝ) :=
    eq_div_of_mul_eq hne5 (by exact_mod_cast hdf_nat)
  rw [hpoch_eq, hch_eq, hdf_eq]
  field_simp [hne, hne2, hne3, hne4, hne5, hΓk.ne', hΓj.ne', hΓm.ne']

private def tripleIndexEquiv :
    (Σ jk : ℕ × ℕ, Fin (min jk.1 jk.2 + 1)) ≃ ℕ × ℕ × ℕ where
  toFun s := (s.2.val, s.1.1 - s.2.val, s.1.2 - s.2.val)
  invFun t := ⟨⟨t.1 + t.2.1, t.1 + t.2.2⟩, ⟨t.1, by omega⟩⟩
  left_inv := fun ⟨⟨j, k⟩, ⟨m, hm⟩⟩ ↦ by
    refine Sigma.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
  right_inv := fun ⟨m, p, q⟩ ↦ by ext <;> dsimp <;> omega

private lemma hasSum_mul_of_norm {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {A B : ℝ}
    (hf : HasSum f A) (hg : HasSum g B)
    (hfa : Summable fun i ↦ ‖f i‖) (hga : Summable fun j ↦ ‖g j‖) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (A * B) :=
  hf.mul hg (Summable.of_norm (by
    simp_rw [norm_mul]
    exact hfa.mul_of_nonneg hga (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)))

private lemma hasSum_prod_triple {f g h : ℕ → ℝ} {A B C : ℝ}
    (hf : HasSum f A) (hg : HasSum g B) (hh : HasSum h C)
    (hfa : Summable fun m ↦ ‖f m‖) (hga : Summable fun p ↦ ‖g p‖) (hha : Summable fun q ↦ ‖h q‖) :
    HasSum (fun t : ℕ × ℕ × ℕ ↦ f t.1 * g t.2.1 * h t.2.2) (A * B * C) := by
  have hgh := hasSum_mul_of_norm hg hh hga hha
  have hgha : Summable fun pq : ℕ × ℕ ↦ ‖g pq.1 * h pq.2‖ := by
    simp_rw [norm_mul]
    exact hga.mul_of_nonneg hha (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  simpa [mul_assoc] using hasSum_mul_of_norm hf hgh hfa hgha

/-- **Weber's second exponential integral**: for `-1 < α`, `0 < t`, `0 < x`, and `0 < y`,
`∫ ξ in Ioi 0, exp (-t * ξ^2) * φ̃_α(x ξ) * φ̃_α(y ξ) * ξ^α = besselHeatKernel1D α t x y`. -/
theorem integral_exp_neg_mul_sq_mul_hankelKernel1D_mul {α t x y : ℝ} (hα : -1 < α)
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    ∫ ξ in Set.Ioi (0 : ℝ),
        Real.exp (-t * ξ ^ 2) * hankelKernel1D α (x * ξ) * hankelKernel1D α (y * ξ) * ξ ^ α =
      besselHeatKernel1D α t x y := by
  set β : ℝ := (α - 1) / 2; set c : ℝ := (α + 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have h4t : 0 < 4 * t := by positivity
  let pref : ℝ := (2 : ℝ) ^ (-(2 * β)) * 2⁻¹ * t ^ (-c)
  let aM (m : ℕ) : ℝ := (x * y / (4 * t)) ^ (2 * m) / ((m ! : ℝ) * Real.Gamma (c + m))
  let aP (p : ℕ) : ℝ := (x ^ 2 / (4 * t)) ^ p / (p ! : ℝ)
  let aQ (q : ℕ) : ℝ := (y ^ 2 / (4 * t)) ^ q / (q ! : ℝ)
  let sP (p : ℕ) : ℝ := (-x ^ 2 / (4 * t)) ^ p / (p ! : ℝ)
  let sQ (q : ℕ) : ℝ := (-y ^ 2 / (4 * t)) ^ q / (q ! : ℝ)
  have haM_nn (m : ℕ) : 0 ≤ aM m := by
    have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < c + m)
    dsimp [aM]; positivity
  have haM_sum : HasSum aM
      (Complex.regularizedHGFun 0 {(c : ℂ)} (((x * y / (4 * t)) ^ 2 : ℝ) : ℂ)).re := by
    refine (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re c
      ((x * y / (4 * t)) ^ 2)).congr_fun fun m ↦ by dsimp [aM]; rw [← pow_mul]
  have haP_sum : HasSum aP (Real.exp (x ^ 2 / (4 * t))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have haQ_sum : HasSum aQ (Real.exp (y ^ 2 / (4 * t))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hsP_sum : HasSum sP (Real.exp (-x ^ 2 / (4 * t))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hsQ_sum : HasSum sQ (Real.exp (-y ^ 2 / (4 * t))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have haM_norm : Summable fun m ↦ ‖aM m‖ :=
    haM_sum.summable.congr fun m ↦ (Real.norm_of_nonneg (haM_nn m)).symm
  have haP_norm : Summable fun p ↦ ‖aP p‖ :=
    haP_sum.summable.congr fun p ↦ (Real.norm_of_nonneg (by dsimp [aP]; positivity)).symm
  have haQ_norm : Summable fun q ↦ ‖aQ q‖ :=
    haQ_sum.summable.congr fun q ↦ (Real.norm_of_nonneg (by dsimp [aQ]; positivity)).symm
  have hsP_norm : Summable fun p ↦ ‖sP p‖ := haP_norm.congr fun p ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [sP, aP]
    rw [abs_div, abs_div, abs_pow, abs_pow,
      show -x ^ 2 / (4 * t) = -(x ^ 2 / (4 * t)) by ring, abs_neg]
  have hsQ_norm : Summable fun q ↦ ‖sQ q‖ := haQ_norm.congr fun q ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [sQ, aQ]
    rw [abs_div, abs_div, abs_pow, abs_pow,
      show -y ^ 2 / (4 * t) = -(y ^ 2 / (4 * t)) by ring, abs_neg]
  have htriple_pos := (hasSum_prod_triple haM_sum haP_sum haQ_sum haM_norm haP_norm haQ_norm)
    |>.mul_left pref
  have htriple_signed := (hasSum_prod_triple haM_sum hsP_sum hsQ_sum haM_norm hsP_norm hsQ_norm)
    |>.mul_left pref
  let F (jk : ℕ × ℕ) (ξ : ℝ) : ℝ :=
    (2 : ℝ) ^ (-(2 * β)) *
      ((-1 : ℝ) ^ jk.1 * (x / 2) ^ (2 * jk.1) / ((jk.1 ! : ℝ) * Real.Gamma (c + jk.1))) *
      ((-1 : ℝ) ^ jk.2 * (y / 2) ^ (2 * jk.2) / ((jk.2 ! : ℝ) * Real.Gamma (c + jk.2))) *
      (ξ ^ (2 * (jk.1 : ℝ) + 2 * (jk.2 : ℝ) + α) * Real.exp (-t * ξ ^ 2))
  let bound (jk : ℕ × ℕ) (ξ : ℝ) : ℝ :=
    (2 : ℝ) ^ (-(2 * β)) *
      ((x / 2) ^ (2 * jk.1) / ((jk.1 ! : ℝ) * Real.Gamma (c + jk.1))) *
      ((y / 2) ^ (2 * jk.2) / ((jk.2 ! : ℝ) * Real.Gamma (c + jk.2))) *
      (ξ ^ (2 * (jk.1 : ℝ) + 2 * (jk.2 : ℝ) + α) * Real.exp (-t * ξ ^ 2))
  have hbound_int_eq (jk : ℕ × ℕ) :
      ∫ ξ in Set.Ioi (0 : ℝ), bound jk ξ =
        ∑ m : Fin (min jk.1 jk.2 + 1),
          pref * (aM m.val * aP (jk.1 - m.val) * aQ (jk.2 - m.val)) := by
    have hγ : -1 < 2 * (jk.1 : ℝ) + 2 * (jk.2 : ℝ) + α := by
      linarith [Nat.cast_nonneg (α := ℝ) jk.1, Nat.cast_nonneg (α := ℝ) jk.2]
    dsimp [bound]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_sq_Ioi hγ ht,
      show (2 * (jk.1 : ℝ) + 2 * (jk.2 : ℝ) + α + 1) / 2 = c + jk.1 + jk.2 by dsimp [c]; ring,
      show -(2 * (jk.1 : ℝ) + 2 * (jk.2 : ℝ) + α + 1) / 2 = -(c + jk.1 + jk.2) by dsimp [c]; ring]
    have htp : t ^ (-(c + (jk.1 : ℝ) + (jk.2 : ℝ))) =
        t ^ (-c) * (t ^ jk.1)⁻¹ * (t ^ jk.2)⁻¹ := by
      rw [show -(c + (jk.1 : ℝ) + (jk.2 : ℝ)) = (-c) + (-(jk.1 : ℝ)) + (-(jk.2 : ℝ)) by ring,
        Real.rpow_add ht, Real.rpow_add ht, Real.rpow_neg ht.le (jk.1 : ℝ),
        Real.rpow_neg ht.le (jk.2 : ℝ), Real.rpow_natCast, Real.rpow_natCast]
    have hxp : (x / 2) ^ (2 * jk.1) = x ^ (2 * jk.1) / (4 : ℝ) ^ jk.1 := by
      rw [div_pow, pow_mul (2 : ℝ) 2]; norm_num
    have hyp : (y / 2) ^ (2 * jk.2) = y ^ (2 * jk.2) / (4 : ℝ) ^ jk.2 := by
      rw [div_pow, pow_mul (2 : ℝ) 2]; norm_num
    have hstep :
        (2 : ℝ) ^ (-(2 * β)) *
          ((x / 2) ^ (2 * jk.1) / ((jk.1 ! : ℝ) * Real.Gamma (c + jk.1))) *
          ((y / 2) ^ (2 * jk.2) / ((jk.2 ! : ℝ) * Real.Gamma (c + jk.2))) *
          (2⁻¹ * t ^ (-(c + (jk.1 : ℝ) + (jk.2 : ℝ))) * Real.Gamma (c + jk.1 + jk.2)) =
        pref * ((x ^ 2 / (4 * t)) ^ jk.1 * (y ^ 2 / (4 * t)) ^ jk.2) *
          (Real.Gamma (c + jk.1 + jk.2) /
            ((jk.1 ! : ℝ) * (jk.2 ! : ℝ) * Real.Gamma (c + jk.1) * Real.Gamma (c + jk.2))) := by
      dsimp [pref]; rw [htp, hxp, hyp, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_pow, mul_pow]
      have h1 : Real.Gamma (c + jk.1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) jk.1])).ne'
      have h2 : Real.Gamma (c + jk.2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) jk.2])).ne'
      field_simp [h1, h2, ht.ne']
    rw [hstep, gamma_chu_vandermonde hc jk.1 jk.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmj : m.val + (jk.1 - m.val) = jk.1 := by omega
    have hmk : m.val + (jk.2 - m.val) = jk.2 := by omega
    have hpow1 : (x ^ 2 / (4 * t)) ^ jk.1 =
        (x ^ 2 / (4 * t)) ^ m.val * (x ^ 2 / (4 * t)) ^ (jk.1 - m.val) := by rw [← pow_add, hmj]
    have hpow2 : (y ^ 2 / (4 * t)) ^ jk.2 =
        (y ^ 2 / (4 * t)) ^ m.val * (y ^ 2 / (4 * t)) ^ (jk.2 - m.val) := by rw [← pow_add, hmk]
    have hxy4 : (x * y / (4 * t)) ^ (2 * m.val) =
        (x ^ 2 / (4 * t)) ^ m.val * (y ^ 2 / (4 * t)) ^ m.val := by
      rw [← mul_pow, pow_mul, div_pow, mul_pow, div_mul_div_comm, ← mul_pow]
      congr 1; ring
    dsimp [aM, aP, aQ]; rw [hpow1, hpow2, hxy4]; ring
  have hF_int_eq (jk : ℕ × ℕ) :
      ∫ ξ in Set.Ioi (0 : ℝ), F jk ξ =
        ∑ m : Fin (min jk.1 jk.2 + 1),
          pref * (aM m.val * sP (jk.1 - m.val) * sQ (jk.2 - m.val)) := by
    have hF_eq : F jk = fun ξ ↦ (-1 : ℝ) ^ (jk.1 + jk.2) * bound jk ξ := funext fun ξ ↦ by
      dsimp [F, bound]; rw [pow_add]; ring
    rw [hF_eq, integral_const_mul, hbound_int_eq jk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpar : (-1 : ℝ) ^ (jk.1 + jk.2) =
        (-1 : ℝ) ^ (jk.1 - m.val) * (-1 : ℝ) ^ (jk.2 - m.val) := by
      rw [show jk.1 + jk.2 = 2 * m.val + (jk.1 - m.val) + (jk.2 - m.val) by omega,
        pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    dsimp [sP, sQ, aP, aQ]
    rw [show -x ^ 2 / (4 * t) = (-1 : ℝ) * (x ^ 2 / (4 * t)) by ring,
      show -y ^ 2 / (4 * t) = (-1 : ℝ) * (y ^ 2 / (4 * t)) by ring,
      mul_pow, mul_pow, hpar]
    ring
  have hsig_pos : HasSum (fun s : Σ jk : ℕ × ℕ, Fin (min jk.1 jk.2 + 1) ↦
      pref * (aM s.2.val * aP (s.1.1 - s.2.val) * aQ (s.1.2 - s.2.val)))
      (pref * ((Complex.regularizedHGFun 0 {(c : ℂ)} (((x * y / (4 * t)) ^ 2 : ℝ) : ℂ)).re *
        Real.exp (x ^ 2 / (4 * t)) * Real.exp (y ^ 2 / (4 * t)))) :=
    tripleIndexEquiv.hasSum_iff.mpr htriple_pos
  have hsig_signed : HasSum (fun s : Σ jk : ℕ × ℕ, Fin (min jk.1 jk.2 + 1) ↦
      pref * (aM s.2.val * sP (s.1.1 - s.2.val) * sQ (s.1.2 - s.2.val)))
      (pref * ((Complex.regularizedHGFun 0 {(c : ℂ)} (((x * y / (4 * t)) ^ 2 : ℝ) : ℂ)).re *
        Real.exp (-x ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (4 * t)))) :=
    tripleIndexEquiv.hasSum_iff.mpr htriple_signed
  have hbound_sum_int : Summable fun jk : ℕ × ℕ ↦ ∫ ξ in Set.Ioi (0 : ℝ), bound jk ξ := by
    simp_rw [hbound_int_eq]; exact (hsig_pos.sigma fun _ ↦ hasSum_fintype _).summable
  have hF_sum_val : HasSum (fun jk : ℕ × ℕ ↦ ∫ ξ in Set.Ioi (0 : ℝ), F jk ξ)
      (besselHeatKernel1D α t x y) := by
    have hsum := hsig_signed.sigma fun _ ↦ hasSum_fintype _
    have htarget :
        pref * ((Complex.regularizedHGFun 0 {(c : ℂ)} (((x * y / (4 * t)) ^ 2 : ℝ) : ℂ)).re *
          Real.exp (-x ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (4 * t))) =
        besselHeatKernel1D α t x y := by
      have hI : Real.besselI β (x * y / (2 * t)) =
          (x * y / (4 * t)) ^ β *
            (Complex.regularizedHGFun 0 {(c : ℂ)} (((x * y / (4 * t)) ^ 2 : ℝ) : ℂ)).re := by
        have h := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re c
          ((x * y / (4 * t)) ^ 2)).mul_left ((x * y / (4 * t)) ^ β)
        refine (Real.hasSum_besselI β (x * y / (2 * t))).unique (h.congr_fun fun m ↦ ?_)
        have hxy4t : 0 < x * y / (4 * t) := by positivity
        rw [show x * y / (2 * t) / 2 = x * y / (4 * t) by ring,
          show 2 * (m : ℝ) + β = β + ((2 * m : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hxy4t, Real.rpow_natCast, ← pow_mul,
          show (m : ℝ) + β + 1 = c + m by dsimp [c, β]; ring]
        ring
      have hpow : (2 * t)⁻¹ * (x * y) ^ (-β) * (x * y / (4 * t)) ^ β = pref := by
        have hxy : 0 < x * y := mul_pos hx hy
        have hcan : (x * y) ^ (-β) * (x * y) ^ β = 1 := by
          rw [← Real.rpow_add hxy, neg_add_cancel, Real.rpow_zero]
        have h4tβ : (4 * t) ^ β = (2 : ℝ) ^ (2 * β) * t ^ β := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) ht.le,
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
        have hdiv : (x * y / (4 * t)) ^ β = (x * y) ^ β * ((2 : ℝ) ^ (2 * β) * t ^ β)⁻¹ := by
          rw [div_eq_mul_inv, Real.mul_rpow hxy.le (by positivity), Real.inv_rpow h4t.le, h4tβ]
        rw [hdiv, show (2 * t)⁻¹ * (x * y) ^ (-β) * ((x * y) ^ β * ((2 : ℝ) ^ (2 * β) * t ^ β)⁻¹) =
          (2 * t)⁻¹ * ((x * y) ^ (-β) * (x * y) ^ β) * ((2 : ℝ) ^ (2 * β) * t ^ β)⁻¹ by ring,
          hcan, mul_one, mul_inv, mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_neg ht.le]
        dsimp [pref]
        rw [show -c = -β + (-1) by dsimp [c, β]; ring, Real.rpow_add ht, Real.rpow_neg_one]
        ring
      have hexp : Real.exp (-x ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (4 * t)) =
          Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) := by rw [← Real.exp_add]; congr 1; ring
      rw [besselHeatKernel1D_def, show (α - 1) / 2 = β by rfl, show -(α - 1) / 2 = -β by
        dsimp [β]; ring, hI, ← hexp]
      linear_combination -(Complex.regularizedHGFun 0 {(c : ℂ)}
        (((x * y / (4 * t)) ^ 2 : ℝ) : ℂ)).re *
        Real.exp (-x ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (4 * t)) * hpow
    rw [htarget] at hsum
    exact hsum.congr_fun fun jk ↦ hF_int_eq jk
  have hF_meas (jk : ℕ × ℕ) : AEStronglyMeasurable (F jk) (volume.restrict (Set.Ioi 0)) :=
    (by dsimp [F]; fun_prop : Measurable (F jk)).aestronglyMeasurable
  have hbound_nn (jk : ℕ × ℕ) {ξ : ℝ} (hξ : 0 < ξ) : 0 ≤ bound jk ξ := by
    have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) jk.1] : 0 < c + jk.1)
    have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) jk.2] : 0 < c + jk.2)
    dsimp [bound]; positivity
  have hF_le (jk : ℕ × ℕ) : ∀ᵐ ξ ∂volume.restrict (Set.Ioi 0), ‖F jk ξ‖ ≤ bound jk ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [Real.norm_eq_abs, show F jk ξ = (-1 : ℝ) ^ (jk.1 + jk.2) * bound jk ξ by
        dsimp [F, bound]; rw [pow_add]; ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hbound_nn jk (mem_Ioi.mp hξ))]
  have hbound_summable : ∀ᵐ ξ ∂volume.restrict (Set.Ioi 0), Summable fun jk ↦ bound jk ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ0 : 0 < ξ := mem_Ioi.mp hξ
    have hs1 : Summable fun j : ℕ ↦
        (x * ξ / 2) ^ (2 * j) / ((j ! : ℝ) * Real.Gamma (c + j)) :=
      (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re c
        ((x * ξ / 2) ^ 2)).summable.congr fun j ↦ by rw [← pow_mul]
    have hs2 : Summable fun k : ℕ ↦
        (y * ξ / 2) ^ (2 * k) / ((k ! : ℝ) * Real.Gamma (c + k)) :=
      (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re c
        ((y * ξ / 2) ^ 2)).summable.congr fun k ↦ by rw [← pow_mul]
    have hprod := (hs1.mul_of_nonneg hs2
      (fun j ↦ by
        have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j] : 0 < c + j)
        positivity)
      (fun k ↦ by
        have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < c + k)
        positivity)).mul_left ((2 : ℝ) ^ (-(2 * β)) * (ξ ^ α * Real.exp (-t * ξ ^ 2)))
    refine hprod.congr fun jk ↦ ?_
    dsimp [bound]
    have hpow : ξ ^ (2 * (jk.1 : ℝ) + 2 * (jk.2 : ℝ) + α) =
        ξ ^ (2 * jk.1) * ξ ^ (2 * jk.2) * ξ ^ α := by
      rw [Real.rpow_add hξ0, Real.rpow_add hξ0,
        show 2 * (jk.1 : ℝ) = ((2 * jk.1 : ℕ) : ℝ) by push_cast; ring,
        show 2 * (jk.2 : ℝ) = ((2 * jk.2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [hpow,
      show (x * ξ / 2) ^ (2 * jk.1) = (x / 2) ^ (2 * jk.1) * ξ ^ (2 * jk.1) by
        rw [← mul_pow]; congr 1; ring,
      show (y * ξ / 2) ^ (2 * jk.2) = (y / 2) ^ (2 * jk.2) * ξ ^ (2 * jk.2) by
        rw [← mul_pow]; congr 1; ring]
    ring
  have hbound_int : Integrable (fun ξ ↦ ∑' jk, bound jk ξ) (volume.restrict (Set.Ioi 0)) := by
    refine ⟨(Measurable.tsum fun jk ↦ (by dsimp [bound]; fun_prop : Measurable (bound jk)))
      |>.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ ξ in Set.Ioi (0 : ℝ), ‖∑' jk, bound jk ξ‖ₑ =
        ∫⁻ ξ in Set.Ioi (0 : ℝ), ∑' jk, ENNReal.ofReal (bound jk ξ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hbound_summable] with ξ hξ hξs
      rw [Real.eNorm_eq_ofReal (tsum_nonneg fun jk ↦ hbound_nn jk (mem_Ioi.mp hξ)),
        ENNReal.ofReal_tsum_of_nonneg (fun jk ↦ hbound_nn jk (mem_Ioi.mp hξ)) hξs]
    rw [heq, lintegral_tsum]
    · have hli (jk : ℕ × ℕ) : ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (bound jk ξ) =
          ENNReal.ofReal (∫ ξ in Set.Ioi (0 : ℝ), bound jk ξ) := by
        have hint : IntegrableOn (bound jk) (Set.Ioi 0) volume := by
          dsimp [bound]
          exact (integrableOn_rpow_mul_exp_neg_mul_sq ht
            (by linarith [Nat.cast_nonneg (α := ℝ) jk.1,
              Nat.cast_nonneg (α := ℝ) jk.2])).const_mul _
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦
            hbound_nn jk (mem_Ioi.mp hξ))).symm
      simp_rw [hli]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun jk ↦ setIntegral_nonneg measurableSet_Ioi fun ξ hξ ↦ hbound_nn jk (mem_Ioi.mp hξ))
        hbound_sum_int]
      exact ENNReal.ofReal_lt_top
    · intro jk
      exact (ENNReal.measurable_ofReal.comp (by dsimp [bound]; fun_prop)).aemeasurable
  have hlim : ∀ᵐ ξ ∂volume.restrict (Set.Ioi 0),
      HasSum (fun jk ↦ F jk ξ)
        (Real.exp (-t * ξ ^ 2) * hankelKernel1D α (x * ξ) * hankelKernel1D α (y * ξ) * ξ ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ0 : 0 < ξ := mem_Ioi.mp hξ
    have hs1 := hasSum_hankelKernel1D α (mul_pos hx hξ0).le
    have hs2 := hasSum_hankelKernel1D α (mul_pos hy hξ0).le
    have ha1 : Summable fun j : ℕ ↦
        ‖(-1 : ℝ) ^ j * (2 : ℝ) ^ (-β) * (x * ξ / 2) ^ (2 * j) /
          ((j ! : ℝ) * Real.Gamma (c + j))‖ := by
      have h := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re c
        ((x * ξ / 2) ^ 2)).summable.mul_left ((2 : ℝ) ^ (-β))
      refine h.congr fun j ↦ ?_
      have hΓ := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j] : 0 < c + j)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Real.rpow_nonneg two_pos.le _), abs_of_nonneg (by positivity),
        abs_of_pos (mul_pos (by positivity) hΓ), ← pow_mul]; ring
    have ha2 : Summable fun k : ℕ ↦
        ‖(-1 : ℝ) ^ k * (2 : ℝ) ^ (-β) * (y * ξ / 2) ^ (2 * k) /
          ((k ! : ℝ) * Real.Gamma (c + k))‖ := by
      have h := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re c
        ((y * ξ / 2) ^ 2)).summable.mul_left ((2 : ℝ) ^ (-β))
      refine h.congr fun k ↦ ?_
      have hΓ := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < c + k)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Real.rpow_nonneg two_pos.le _), abs_of_nonneg (by positivity),
        abs_of_pos (mul_pos (by positivity) hΓ), ← pow_mul]; ring
    have hmul := ((hasSum_mul_of_norm hs1 hs2 ha1 ha2).mul_left (Real.exp (-t * ξ ^ 2))).mul_right
      (ξ ^ α)
    rw [show Real.exp (-t * ξ ^ 2) * (hankelKernel1D α (x * ξ) * hankelKernel1D α (y * ξ)) * ξ ^ α =
      Real.exp (-t * ξ ^ 2) * hankelKernel1D α (x * ξ) * hankelKernel1D α (y * ξ) * ξ ^ α by
        ring] at hmul
    refine hmul.congr_fun fun jk ↦ ?_
    dsimp [F]
    have h2β : (2 : ℝ) ^ (-β) * (2 : ℝ) ^ (-β) = (2 : ℝ) ^ (-(2 * β)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hpow : ξ ^ (2 * (jk.1 : ℝ) + 2 * (jk.2 : ℝ) + α) =
        ξ ^ (2 * jk.1) * ξ ^ (2 * jk.2) * ξ ^ α := by
      rw [Real.rpow_add hξ0, Real.rpow_add hξ0,
        show 2 * (jk.1 : ℝ) = ((2 * jk.1 : ℕ) : ℝ) by push_cast; ring,
        show 2 * (jk.2 : ℝ) = ((2 * jk.2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [hpow,
      show (x * ξ / 2) ^ (2 * jk.1) = (x / 2) ^ (2 * jk.1) * ξ ^ (2 * jk.1) by
        rw [← mul_pow]; congr 1; ring,
      show (y * ξ / 2) ^ (2 * jk.2) = (y / 2) ^ (2 * jk.2) * ξ ^ (2 * jk.2) by
        rw [← mul_pow]; congr 1; ring, ← h2β]
    ring
  exact (hasSum_integral_of_dominated_convergence bound hF_meas hF_le hbound_summable
    hbound_int hlim).unique hF_sum_val

end MeasureTheory
