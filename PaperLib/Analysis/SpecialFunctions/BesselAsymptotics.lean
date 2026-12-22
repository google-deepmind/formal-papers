/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.GammaDeriv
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
# Asymptotics and Quantitative Bounds for Bessel Functions `J_ν` and `K_μ`

Global asymptotic bounds, near-origin limits, quantitative remainder estimates, exponential
far-field screening, and sharpness results for the Bessel function of the first kind `Real.besselJ`
and Macdonald's modified Bessel function of the second kind `Real.besselK`, all proved under
standard Lean axioms:

1. **Global Sonin–Pólya bound for `J_ν`** (all `ν : ℝ`, `1 ≤ x`): `|J_ν(x)| ≤ C * x ^ (-1 / 2)`,
   proved via monotonicity of the Sonin–Pólya energy functionals on `u(x) = √x * J_ν(x)` solving
   the Liouville normal-form ODE `u'' + (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * u = 0`.
2. **Small-argument continuity and right limit for `J_ν`** (all `ν : ℝ`):
   `x ^ (-ν) * J_ν(x) → (2 ^ ν * Γ(ν + 1))⁻¹` as `x → 0⁺`, together with continuity on `(0, ∞)`.
3. **Combined global bound for `J_ν`** (`-1 < ν`, `0 < x`):
   `|x ^ (-ν) * J_ν(x)| ≤ C * (1 + x) ^ (-ν - 1 / 2)` for all `x > 0`, together with exponent
   sharpness at `ν = -1 / 2` verified at `x = 2 * π * k`.
4. **Near-origin Euler–Mascheroni logarithmic asymptotic for `K_0`**:
   `K_0(z) + log (z / 2) → -γ` as `z → 0⁺`, where `γ = Real.eulerMascheroniConstant`.
5. **Quantitative near-origin bounds and dipole cancellation for `1 - z K_1(z)`**:
   `0 ≤ 1 - z K_1(z) ≤ 2 z ^ 2 log (1 / z) + z ^ 3` on `(0, 1 / 2]` and
   `(1 - z K_1(z)) / z → 0` as `z → 0⁺`.
6. **Large-argument exponential screening for `K_μ`** (all `μ : ℝ`):
   `e ^ z * K_μ(z) → 0` as `z → +∞`.

## Main results

* `PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all`,
  `PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half`: global Sonin–Pólya bound
  `|J_ν(x)| ≤ C * x ^ (-1 / 2)` for `1 ≤ x`.
* `PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero`: right limit
  `x ^ (-ν) * J_ν(x) → (2 ^ ν * Γ(ν + 1))⁻¹` as `x → 0⁺`.
* `PaperLib.Real.continuousOn_rpow_neg_mul_besselJ`: continuity of
  `x ↦ x ^ (-ν) * J_ν(x)` on `(0, ∞)`.
* `PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le`: combined global bound
  `|x ^ (-ν) * J_ν(x)| ≤ C * (1 + x) ^ (-ν - 1 / 2)` for `-1 < ν` and `0 < x`.
* `PaperLib.Real.not_exists_abs_sqrt_mul_besselJ_neg_one_half_le`: sharpness of the decay
  exponent at `ν = -1 / 2`.
* `PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero`: exact Euler–Mascheroni logarithmic
  asymptotic `K_0(z) + log (z / 2) → -γ` as `z → 0⁺`.
* `PaperLib.Real.one_sub_mul_besselK_one_bounds`: quantitative near-origin remainder bounds
  `0 ≤ 1 - z K_1(z) ≤ 2 z ^ 2 log (1 / z) + z ^ 3` on `(0, 1 / 2]`.
* `PaperLib.Real.tendsto_one_sub_mul_besselK_one_div_nhdsGT_zero`: near-origin dipole cancellation
  limit `(1 - z K_1(z)) / z → 0` as `z → 0⁺`.
* `PaperLib.Real.tendsto_exp_mul_besselK_atTop`: large-argument exponential screening limit
  `e ^ z * K_μ(z) → 0` as `z → +∞`.

## References

* R. Wong, *Asymptotic Approximations of Integrals*, SIAM, 2001, `doi:10.1137/1.9780898719260`.
* E. T. Copson, *Asymptotic Expansions*, Cambridge University Press, 1965,
  `doi:10.1017/cbo9780511526121`.
* L. J. Landau, *Bessel Functions: Monotonicity and Bounds*, J. London Math. Soc. (2000),
  `doi:10.1112/s0024610799008352`.
* I. Krasikov, *Uniform Bounds for Bessel Functions*, J. Appl. Anal. (2006),
  `doi:10.1515/jaa.2006.83`.
* I. Krasikov, *Approximations for the Bessel and Airy functions with an explicit error term*,
  LMS J. Comput. Math. (2014), `doi:10.1112/s1461157013000351`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9781107325937`.
* W. Magnus, F. Oberhettinger, and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, Springer Berlin Heidelberg, 1966, `doi:10.1007/978-3-662-11761-3`.
* R. Finn and D. R. Smith, *On the stationary solutions of the Navier-Stokes equations in two
  dimensions*, Arch. Ration. Mech. Anal. (1967), `doi:10.1007/bf00281420`.

## Tags

Bessel function, modified Bessel function, Macdonald function, Sonin-Polya bound, asymptotics,
Euler-Mascheroni constant, exponential screening
-/

public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology Real

namespace PaperLib.Real

/-! ### Liouville normal form and Sonin–Pólya bound for `Real.besselJ` (`1 ≤ x`) -/

private lemma hasDerivAt_besselJ_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ deriv (besselJ ν) y) (deriv (deriv (besselJ ν)) x) x := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 x] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselJ_eq_sub_div ν hy
  have hd : HasDerivAt (fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2)
      (((besselJ ((ν - 1) - 1) x - besselJ ((ν - 1) + 1) x) / 2 -
        (besselJ ((ν + 1) - 1) x - besselJ ((ν + 1) + 1) x) / 2) / 2) x :=
    ((hasDerivAt_besselJ_div (ν - 1) hx).sub (hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2
  have hd' := hd.congr_of_eventuallyEq hev
  simpa only [hd'.deriv] using hd'

private lemma continuousOn_deriv_besselJ (ν : ℝ) : ContinuousOn (deriv (besselJ ν)) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_besselJ_of_pos ν hx).continuousAt.continuousWithinAt

private lemma continuousOn_besselJ (ν : ℝ) : ContinuousOn (besselJ ν) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_besselJ ν hx).continuousAt.continuousWithinAt

private lemma liouville_ode_sqrt_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    let u : ℝ → ℝ := fun y ↦ √y * besselJ ν y
    let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y
    HasDerivAt u (u' x) x ∧
      HasDerivAt u' (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * u x) x := by
  intro u u'
  have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hu : HasDerivAt u (u' x) x :=
    (hasDerivAt_sqrt hx.ne').mul (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * x * √x))) x := by
    refine ((((hasDerivAt_sqrt hx.ne').const_mul 2).inv
      (mul_ne_zero two_ne_zero hs)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  have hu' : HasDerivAt u' (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * u x) x := by
    refine ((hd_inv.mul (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt).add
      ((hasDerivAt_sqrt hx.ne').mul (hasDerivAt_besselJ_of_pos ν hx))).congr_deriv ?_
    have hode := sq_mul_deriv_deriv_besselJ_add ν hx
    dsimp only [u]
    field_simp [hx.ne', hs]
    rw [sq_sqrt hx.le]
    linear_combination 8 * x * hode
  exact ⟨hu, hu'⟩

/-- Unconditional **Sonin–Pólya large-argument bound** for `Real.besselJ`: for every `ν : ℝ`,
there exists `C > 0` such that `|J_ν(x)| ≤ C * x ^ (-1 / 2)` for all `1 ≤ x`. -/
theorem exists_abs_besselJ_le_rpow_neg_half_all (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |besselJ ν x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  let a : ℝ := ν ^ 2 - 1 / 4
  let u : ℝ → ℝ := fun y ↦ √y * besselJ ν y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y
  let q : ℝ → ℝ := fun y ↦ 1 - a / y ^ 2
  have hu_cont : ContinuousOn u (Ioi 0) :=
    continuous_sqrt.continuousOn.mul (continuousOn_besselJ ν)
  have hu'_cont : ContinuousOn u' (Ioi 0) := by
    refine (ContinuousOn.mul ?_ (continuousOn_besselJ ν)).add
      (continuous_sqrt.continuousOn.mul (continuousOn_deriv_besselJ ν))
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul continuous_sqrt.continuousOn)
      fun y hy ↦ mul_ne_zero two_ne_zero (sqrt_pos.mpr hy).ne'
  have hq_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt q (2 * a / y ^ 3) y := fun {y} hy ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y)
    have hd : HasDerivAt (fun t : ℝ ↦ a / t ^ 2) (-(a * (2 * y) / (y ^ 2) ^ 2)) y :=
      ((hp.inv (pow_ne_zero 2 hy.ne')).const_mul a).congr_deriv (by ring)
    refine (hd.const_sub 1).congr_deriv ?_
    field_simp [hy.ne']
  by_cases ha : a ≤ 0
  · let E₁ : ℝ → ℝ := fun y ↦ q y * (u y) ^ 2 + (u' y) ^ 2
    have hE₁_deriv : ∀ y ∈ Ici (1 : ℝ), HasDerivAt E₁ ((2 * a / y ^ 3) * (u y) ^ 2) y :=
      fun y hy ↦ by
        have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
        have hode := liouville_ode_sqrt_mul_besselJ ν hy0
        have hd_q : HasDerivAt (fun t ↦ q t * (u t) ^ 2)
            ((2 * a / y ^ 3) * (u y) ^ 2 + q y * (2 * u y * u' y)) y :=
          (hq_deriv hy0).mul ((hode.1.pow 2).congr_deriv (by ring))
        have hd_u' : HasDerivAt (fun t ↦ (u' t) ^ 2)
            (2 * u' y * (-(1 - a / y ^ 2) * u y)) y :=
          (hode.2.pow 2).congr_deriv (by dsimp [a]; ring)
        refine (hd_q.add hd_u').congr_deriv ?_
        dsimp [q]; ring
    have hE₁_anti : AntitoneOn E₁ (Ici 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) ?_
        (fun y hy ↦ (hE₁_deriv y (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ ?_
      · exact ((ContinuousOn.sub continuousOn_const (ContinuousOn.div continuousOn_const
          (by fun_prop) fun y hy ↦ pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hy).ne')).mul
          ((hu_cont.mono fun _ hy ↦ lt_of_lt_of_le zero_lt_one hy).pow 2)).add
          ((hu'_cont.mono fun _ hy ↦ lt_of_lt_of_le zero_lt_one hy).pow 2)
      · have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (interior_subset hy)
        have : 2 * a / y ^ 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
    let C : ℝ := √(max (E₁ 1) 1)
    refine ⟨C, sqrt_pos.mpr (lt_max_of_lt_right zero_lt_one), fun x hx1 ↦ ?_⟩
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hq_ge : 1 ≤ q x := by
      dsimp [q]
      have : a / x ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha (by positivity)
      linarith
    have hu_sq : (u x) ^ 2 ≤ E₁ x := by
      calc (u x) ^ 2
          = 1 * (u x) ^ 2 := (one_mul _).symm
        _ ≤ q x * (u x) ^ 2 := mul_le_mul_of_nonneg_right hq_ge (sq_nonneg _)
        _ ≤ q x * (u x) ^ 2 + (u' x) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hE_le : E₁ x ≤ E₁ 1 := hE₁_anti (mem_Ici.mpr le_rfl) hx1 hx1
    have hsq_le : (u x) ^ 2 ≤ C ^ 2 := by
      rw [sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
      exact (hu_sq.trans hE_le).trans (le_max_left _ _)
    have hu_abs : |u x| ≤ C := abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (sqrt_nonneg _))
    rw [show |u x| = √x * |besselJ ν x| by dsimp [u]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]]
      at hu_abs
    have hx_neg : x ^ (-(1 / 2 : ℝ)) = (√x)⁻¹ := by
      rw [rpow_neg hx.le, ← sqrt_eq_rpow]
    rw [hx_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀' (sqrt_pos.mpr hx)).mpr hu_abs
  · push Not at ha
    let x₀ : ℝ := max 1 (√(2 * a))
    have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
    have hq_ge_half : ∀ {y : ℝ}, x₀ ≤ y → 1 / 2 ≤ q y := fun {y} hy ↦ by
      have hy0 : 0 < y := hx₀_pos.trans_le hy
      have hsq : 2 * a ≤ y ^ 2 := by
        have hle : √(2 * a) ≤ y := (le_max_right _ _).trans hy
        calc 2 * a
            = (√(2 * a)) ^ 2 := (sq_sqrt (by linarith)).symm
          _ ≤ y ^ 2 := sq_le_sq' (by linarith [sqrt_nonneg (2 * a)]) hle
      have hdiv : a / y ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : 0 < y ^ 2)]
        linarith
      dsimp [q]; linarith
    let E₂ : ℝ → ℝ := fun y ↦ (u y) ^ 2 + (u' y) ^ 2 / q y
    have hE₂_deriv : ∀ y ∈ Ici x₀,
        HasDerivAt E₂ (-((u' y) ^ 2 * (2 * a / y ^ 3) / (q y) ^ 2)) y := fun y hy ↦ by
      have hy0 : 0 < y := hx₀_pos.trans_le hy
      have hqy : 0 < q y := lt_of_lt_of_le (by norm_num) (hq_ge_half hy)
      have hode := liouville_ode_sqrt_mul_besselJ ν hy0
      have hd_u : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * u y * u' y) y :=
        (hode.1.pow 2).congr_deriv (by ring)
      have hd_u'2 : HasDerivAt (fun t ↦ (u' t) ^ 2) (2 * u' y * (-(1 - a / y ^ 2) * u y)) y :=
        (hode.2.pow 2).congr_deriv (by dsimp [a]; ring)
      have hd_div : HasDerivAt (fun t ↦ (u' t) ^ 2 / q t)
          ((2 * u' y * (-(1 - a / y ^ 2) * u y) * q y - (u' y) ^ 2 * (2 * a / y ^ 3)) /
            (q y) ^ 2) y :=
        hd_u'2.div (hq_deriv hy0) hqy.ne'
      refine (hd_u.add hd_div).congr_deriv ?_
      change 2 * u y * u' y + (2 * u' y * (-q y * u y) * q y - u' y ^ 2 * (2 * a / y ^ 3)) /
          q y ^ 2 = -(u' y ^ 2 * (2 * a / y ^ 3) / q y ^ 2)
      field_simp [hqy.ne']; ring
    have hE₂_anti : AntitoneOn E₂ (Ici x₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀) ?_
        (fun y hy ↦ (hE₂_deriv y (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ ?_
      · have hq_cont : ContinuousOn q (Ici x₀) :=
          continuousOn_const.sub (continuousOn_const.div (by fun_prop)
            fun y hy ↦ pow_ne_zero 2 (hx₀_pos.trans_le (mem_Ici.mp hy)).ne')
        refine ((hu_cont.mono fun y (hy : y ∈ Ici x₀) ↦ hx₀_pos.trans_le hy).pow 2).add
          (((hu'_cont.mono fun y (hy : y ∈ Ici x₀) ↦ hx₀_pos.trans_le hy).pow 2).div hq_cont
            fun y hy ↦ (lt_of_lt_of_le (by norm_num) (hq_ge_half hy)).ne')
      · have hy0 : 0 < y := hx₀_pos.trans_le (interior_subset hy)
        have hqy : 0 < q y := lt_of_lt_of_le (by norm_num) (hq_ge_half (interior_subset hy))
        have hpos : 0 ≤ (u' y) ^ 2 * (2 * a / y ^ 3) / (q y) ^ 2 := by positivity
        linarith
    have hIcc_ne : (Icc (1 : ℝ) x₀).Nonempty := ⟨1, left_mem_Icc.mpr hx₀_ge1⟩
    have hu_Icc : ContinuousOn (fun y ↦ |u y|) (Icc 1 x₀) :=
      (hu_cont.mono fun y (hy : y ∈ Icc 1 x₀) ↦ lt_of_lt_of_le zero_lt_one hy.1).abs
    obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hu_Icc
    let C₁ : ℝ := max (|u xm|) 1
    let C₂ : ℝ := √(max (E₂ x₀) 1)
    let C : ℝ := max C₁ C₂
    have hC₁ : 0 < C₁ := lt_max_of_lt_right zero_lt_one
    refine ⟨C, lt_max_of_lt_left hC₁, fun x hx1 ↦ ?_⟩
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hu_abs : |u x| ≤ C := by
      by_cases hxx₀ : x ≤ x₀
      · exact (hxm ⟨hx1, hxx₀⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
      · push Not at hxx₀
        have hqx : 0 < q x := lt_of_lt_of_le (by norm_num) (hq_ge_half hxx₀.le)
        have hu_sq : (u x) ^ 2 ≤ E₂ x :=
          le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hqx.le)
        have hE_le : E₂ x ≤ E₂ x₀ := hE₂_anti (mem_Ici.mpr le_rfl) hxx₀.le hxx₀.le
        have hsq_le : (u x) ^ 2 ≤ C₂ ^ 2 := by
          rw [sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
          exact (hu_sq.trans hE_le).trans (le_max_left _ _)
        exact (abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (sqrt_nonneg _))).trans (le_max_right _ _)
    rw [show |u x| = √x * |besselJ ν x| by dsimp [u]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]]
      at hu_abs
    have hx_neg : x ^ (-(1 / 2 : ℝ)) = (√x)⁻¹ := by
      rw [rpow_neg hx.le, ← sqrt_eq_rpow]
    rw [hx_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀' (sqrt_pos.mpr hx)).mpr hu_abs

/-- **Sonin–Pólya large-argument bound** for `Real.besselJ`: for `-1 < ν`, there exists `C > 0`
such that `|J_ν(x)| ≤ C * x ^ (-1 / 2)` for all `1 ≤ x`. -/
theorem exists_abs_besselJ_le_rpow_neg_half {ν : ℝ} (_hν : -1 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |besselJ ν x| ≤ C * x ^ (-(1 / 2 : ℝ)) :=
  exists_abs_besselJ_le_rpow_neg_half_all ν

/-! ### Small-argument continuity, right limit at `0⁺`, and global bound for `Real.besselJ` -/

private lemma continuous_regularizedHGFun_besselJ (ν : ℝ) :
    Continuous fun x : ℝ ↦
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re :=
  Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
    (f := fun x : ℝ ↦ (ν + 1, -(x / 2) ^ 2)) (by fun_prop)

/-- Right limit at `0`: `x ^ (-ν) * J_ν(x) → (2 ^ ν * Γ(ν + 1))⁻¹` as `x → 0⁺`, for every real
order `ν`. -/
theorem tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-ν) * besselJ ν x) (𝓝[>] 0)
      (𝓝 (2 ^ ν * Gamma (ν + 1))⁻¹) := by
  let g : ℝ → ℝ := fun x ↦
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re
  have hg_cont : Continuous g := continuous_regularizedHGFun_besselJ ν
  have hg0 : g 0 = (Gamma (ν + 1))⁻¹ := by
    dsimp [g]
    have hzero : (-(0 / 2 : ℝ) ^ 2 : ℝ) = 0 := by norm_num
    rw [hzero, Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  have hlim_g : Tendsto (fun x : ℝ ↦ 2 ^ (-ν) * g x) (𝓝[>] 0)
      (𝓝 (2 ^ ν * Gamma (ν + 1))⁻¹) := by
    have h : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hm := h.const_mul (2 ^ (-ν : ℝ))
    rw [hg0, rpow_neg zero_le_two] at hm
    simpa only [rpow_neg zero_le_two, mul_inv, mul_comm (Gamma (ν + 1))⁻¹] using hm
  refine hlim_g.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only [g]
  rw [besselJ_eq_rpow_mul, div_rpow hx.le zero_le_two,
    show x ^ (-ν) * (x ^ ν / 2 ^ ν *
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re) =
      (x ^ (-ν) * x ^ ν) * (2 ^ ν)⁻¹ *
        (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re by ring,
    ← rpow_add hx, neg_add_cancel, rpow_zero, one_mul, ← rpow_neg zero_le_two]

/-- Continuity of `x ↦ x ^ (-ν) * J_ν(x)` on `(0, ∞)` for every real order `ν`. -/
theorem continuousOn_rpow_neg_mul_besselJ (ν : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ (-ν) * besselJ ν x) (Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul
    (continuousOn_besselJ ν)

/-- Combined global bound for `Real.besselJ`: for `-1 < ν`, there exists `C > 0` such that
`|x ^ (-ν) * J_ν(x)| ≤ C * (1 + x) ^ (-ν - 1 / 2)` for all `0 < x`. -/
theorem exists_abs_rpow_neg_mul_besselJ_le {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → |x ^ (-ν) * besselJ ν x| ≤ C * (1 + x) ^ (-ν - 1 / 2) := by
  let g : ℝ → ℝ := fun x ↦ 2 ^ (-ν) *
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_regularizedHGFun_besselJ ν)
  have hg_eq : ∀ {x : ℝ}, 0 < x → x ^ (-ν) * besselJ ν x = g x := fun {x} hx ↦ by
    dsimp only [g]
    rw [besselJ_eq_rpow_mul, div_rpow hx.le zero_le_two,
      show x ^ (-ν) * (x ^ ν / 2 ^ ν *
        (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re) =
        (x ^ (-ν) * x ^ ν) * (2 ^ ν)⁻¹ *
          (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-(x / 2) ^ 2 : ℝ)).re by ring,
      ← rpow_add hx, neg_add_cancel, rpow_zero, one_mul, ← rpow_neg zero_le_two]
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) hg_cont.abs.continuousOn
  let M₀ : ℝ := max |g xm| 1
  obtain ⟨C₁, hC₁, hJ₁⟩ := exists_abs_besselJ_le_rpow_neg_half hν
  let C : ℝ := max (M₀ * max 1 ((2 : ℝ) ^ (ν + 1 / 2))) (C₁ * max 1 ((2 : ℝ) ^ (ν + 1 / 2)))
  have hM₀ : 0 < M₀ := lt_max_of_lt_right zero_lt_one
  have hmax2 : (0 : ℝ) < max 1 ((2 : ℝ) ^ (ν + 1 / 2)) := lt_max_of_lt_left zero_lt_one
  refine ⟨C, lt_max_of_lt_left (mul_pos hM₀ hmax2), fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ 1
  · have h1x_pos : 0 < 1 + x := by linarith
    have h1x_le : 1 + x ≤ 2 := by linarith
    have hpow_ge : (max 1 ((2 : ℝ) ^ (ν + 1 / 2)))⁻¹ ≤ (1 + x) ^ (-ν - 1 / 2) := by
      rw [show -ν - 1 / 2 = -(ν + 1 / 2) by ring, rpow_neg h1x_pos.le]
      refine inv_anti₀ (rpow_pos_of_pos h1x_pos _) ?_
      rcases le_or_gt 0 (ν + 1 / 2) with hα | hα
      · exact (rpow_le_rpow h1x_pos.le h1x_le hα).trans (le_max_right _ _)
      · have h1 : (1 + x) ^ (ν + 1 / 2) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) hα.le
        exact h1.trans (le_max_left _ _)
    have hgx : |x ^ (-ν) * besselJ ν x| ≤ M₀ := by
      rw [hg_eq hx]
      exact (hxm ⟨hx.le, hx1⟩).trans (le_max_left _ _)
    calc |x ^ (-ν) * besselJ ν x|
        ≤ M₀ := hgx
      _ = (M₀ * max 1 ((2 : ℝ) ^ (ν + 1 / 2))) * (max 1 ((2 : ℝ) ^ (ν + 1 / 2)))⁻¹ := by
          rw [mul_inv_cancel_right₀ hmax2.ne']
      _ ≤ C * (1 + x) ^ (-ν - 1 / 2) :=
          mul_le_mul (le_max_left _ _) hpow_ge (inv_nonneg.mpr hmax2.le)
            (le_trans (mul_pos hM₀ hmax2).le (le_max_left _ _))
  · push Not at hx1
    have h1x_pos : 0 < 1 + x := by linarith
    have h1x_x : (1 + x) / x ≤ 2 := by
      rw [div_le_iff₀ hx]; linarith
    have hpow_cmp : x ^ (-ν - 1 / 2) ≤ max 1 ((2 : ℝ) ^ (ν + 1 / 2)) * (1 + x) ^ (-ν - 1 / 2) := by
      have heq : x ^ (-ν - 1 / 2) = ((1 + x) / x) ^ (ν + 1 / 2) * (1 + x) ^ (-ν - 1 / 2) := by
        rw [div_rpow h1x_pos.le hx.le, show -ν - 1 / 2 = -(ν + 1 / 2) by ring, rpow_neg h1x_pos.le,
          rpow_neg hx.le]
        field_simp [(rpow_pos_of_pos hx _).ne', (rpow_pos_of_pos h1x_pos _).ne']
      have hratio : ((1 + x) / x) ^ (ν + 1 / 2) ≤ max 1 ((2 : ℝ) ^ (ν + 1 / 2)) := by
        rcases le_or_gt 0 (ν + 1 / 2) with hα | hα
        · exact (rpow_le_rpow (by positivity) h1x_x hα).trans (le_max_right _ _)
        · exact (rpow_le_one_of_one_le_of_nonpos ((one_le_div hx).mpr (by linarith)) hα.le).trans
            (le_max_left _ _)
      rw [heq]
      exact mul_le_mul_of_nonneg_right hratio (rpow_nonneg h1x_pos.le _)
    have hcomb : x ^ (-ν) * x ^ (-(1 / 2 : ℝ)) = x ^ (-ν - 1 / 2) := by
      rw [← rpow_add hx]; congr 1
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos hx _)]
    calc x ^ (-ν) * |besselJ ν x|
        ≤ x ^ (-ν) * (C₁ * x ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hJ₁ x hx1.le) (rpow_nonneg hx.le _)
      _ = C₁ * (x ^ (-ν) * x ^ (-(1 / 2 : ℝ))) := by ring
      _ = C₁ * x ^ (-ν - 1 / 2) := by rw [hcomb]
      _ ≤ C₁ * (max 1 ((2 : ℝ) ^ (ν + 1 / 2)) * (1 + x) ^ (-ν - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hpow_cmp hC₁.le
      _ = (C₁ * max 1 ((2 : ℝ) ^ (ν + 1 / 2))) * (1 + x) ^ (-ν - 1 / 2) := by ring
      _ ≤ C * (1 + x) ^ (-ν - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg h1x_pos.le _)

/-! ### Sharpness of decay exponent for `Real.besselJ` at `ν = -1 / 2` -/

/-- Sharpness of the decay exponent `-ν - 1 / 2`: at `ν = -1 / 2` (so `-ν - 1 / 2 = 0`), for
every `ε > 0` there is no constant `C` such that
`|x ^ (1 / 2) * J_{-1/2}(x)| ≤ C * (1 + x) ^ (-ε)` for all `x > 0`. -/
theorem not_exists_abs_sqrt_mul_besselJ_neg_one_half_le {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 0 < x → |x ^ (1 / 2 : ℝ) * besselJ (-1 / 2) x| ≤ C * (1 + x) ^ (-ε) := by
  rintro ⟨C, hbd⟩
  have hL : ∀ k : ℕ, 1 ≤ k → √(2 / π) ≤ C * (1 + 2 * π * k) ^ (-ε) := fun k hk ↦ by
    have hx : 0 < 2 * π * (k : ℝ) := by positivity
    have hval := hbd (2 * π * k) hx
    have hcos : cos (2 * π * k) = 1 := by
      simpa [mul_comm (k : ℝ) (2 * π)] using cos_nat_mul_two_pi k
    have hJ : (2 * π * (k : ℝ)) ^ (1 / 2 : ℝ) * besselJ (-1 / 2) (2 * π * k) = √(2 / π) := by
      rw [besselJ_neg_one_half hx, hcos, mul_one, ← sqrt_eq_rpow,
        ← sqrt_mul (by positivity : 0 ≤ 2 * π * k)]
      congr 1; field_simp [pi_ne_zero, (Nat.cast_pos.mpr hk).ne']
    rwa [hJ, abs_of_pos (sqrt_pos.mpr (by positivity))] at hval
  have htend : Tendsto (fun k : ℕ ↦ C * (1 + 2 * π * ((k + 1 : ℕ) : ℝ)) ^ (-ε)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ 1 + 2 * π * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (by positivity))
    have hpow : Tendsto (fun k : ℕ ↦ (1 + 2 * π * ((k + 1 : ℕ) : ℝ)) ^ (-ε)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hε).comp hbase
    simpa only [mul_zero] using hpow.const_mul C
  have hge : √(2 / π) ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun k ↦ hL (k + 1) (Nat.succ_pos k))
  linarith [sqrt_pos.mpr (by positivity : 0 < 2 / π)]

/-! ### Asymptotics and quantitative bounds for Macdonald's modified Bessel functions -/

private lemma besselK_zero_eq_integral_Ioi_half {z : ℝ} (hz : 0 < z) :
    besselK 0 z = ∫ u in Ioi (z / 2), exp (-u - z ^ 2 / (4 * u)) / u := by
  have hz2 : 0 < z / 2 := half_pos hz
  have himg : (fun t : ℝ ↦ (z / 2) * exp t) '' Ioi (0 : ℝ) = Ioi (z / 2) := by
    ext u; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨t, ht, rfl⟩
      exact (lt_mul_iff_one_lt_right hz2).mpr (one_lt_exp_iff.mpr ht)
    · intro hu
      refine ⟨log (u / (z / 2)), log_pos ((one_lt_div hz2).mpr hu), ?_⟩
      rw [exp_log (div_pos (hz2.trans hu) hz2), mul_div_cancel₀ _ hz2.ne']
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_exp t).const_mul (z / 2)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ exp_injective (mul_left_cancel₀ hz2.ne' h)), besselK_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp_pos : 0 < (z / 2) * exp t := mul_pos hz2 (exp_pos t)
  rw [smul_eq_mul, abs_of_pos hexp_pos, zero_mul, cosh_zero, mul_one,
    mul_div_cancel₀ _ hexp_pos.ne']
  congr 1
  rw [cosh_eq, exp_neg]
  field_simp [(exp_pos t).ne', hz.ne']; ring

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ ↦ log u * exp (-u)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ 2 * (u ^ ((-1 : ℝ) / 2) * exp (-1 * u ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < (-1 : ℝ) / 2)
      one_pos one_pos).const_mul 2
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (1 : ℝ) * exp (-1 * u ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < (1 : ℝ)) one_pos one_pos
  refine (h1.add h2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Pi.add_apply, rpow_one, neg_one_mul, ← mul_assoc, norm_eq_abs, abs_mul, abs_exp, ← add_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (exp_pos _).le
  · have hlb := neg_rpow_div_le_log hu.le one_half_pos
    rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by ring, div_eq_mul_inv,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hlb
    linarith [hu.le]
  · linarith [log_le_self hu.le, rpow_nonneg hu.le ((-1 : ℝ) / 2)]

private lemma integrableOn_exp_neg_div_Ioi_aux {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ exp (-u) / u) (Ioi a) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ exp (-u)) (Ioi a) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).mono_set (Ioi_subset_Ioi ha.le) |>.congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  refine (hexp.const_mul a⁻¹).mono' (Measurable.aestronglyMeasurable
    ((measurable_exp.comp measurable_neg).div measurable_id)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
  have hu0 : 0 < u := ha.trans hu
  rw [norm_eq_abs, abs_of_pos (div_pos (exp_pos _) hu0), div_eq_mul_inv, mul_comm a⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hu.le) (exp_pos _).le

private lemma integral_exp_neg_div_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi a, exp (-u) / u = -exp (-a) * log a + ∫ u in Ioi a, log u * exp (-u) := by
  have hd : ∀ u ∈ Ici a, HasDerivAt (fun w ↦ exp (-w) * log w)
      (exp (-u) / u - log u * exp (-u)) u := fun u (hu : a ≤ u) ↦
    (((hasDerivAt_neg u).exp).mul (hasDerivAt_log (ha.trans_le hu).ne')).congr_deriv (by ring)
  have hint1 := integrableOn_exp_neg_div_Ioi_aux ha
  have hint2 : IntegrableOn (fun u : ℝ ↦ log u * exp (-u)) (Ioi a) :=
    integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi ha.le)
  have htop : Tendsto (fun w : ℝ ↦ exp (-w) * log w) atTop (𝓝 0) := by
    have hlim : Tendsto (fun w : ℝ ↦ w ^ (1 : ℝ) * exp (-1 * w)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    have hw0 : 0 < w := zero_lt_one.trans_le hw
    rw [norm_eq_abs, abs_mul, abs_exp, abs_of_nonneg (log_nonneg hw), rpow_one, neg_one_mul,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (log_le_self hw0.le) (exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint1.sub hint2) htop
  rw [integral_sub hint1 hint2, zero_sub] at hftc
  linarith

/-- **Near-origin logarithmic asymptotic of `K_0`**:
`K_0(z) + log (z / 2) → -γ` as `z → 0⁺`, where `γ` is the Euler–Mascheroni constant. -/
theorem tendsto_besselK_zero_add_log_nhdsGT_zero :
    Tendsto (fun z : ℝ ↦ besselK 0 z + log (z / 2)) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  have hhalf_gt : Tendsto (fun z : ℝ ↦ z / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hz ↦ half_pos hz⟩
  have hprim : Tendsto (fun z : ℝ ↦ ∫ u in Ioi (z / 2), log u * exp (-u)) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), log u * exp (-u))) :=
    integrableOn_log_mul_exp_neg_Ioi.continuousWithinAt_Ici_primitive_Ioi.tendsto.comp
      (hhalf_gt.mono_right (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have hlog_rem : Tendsto (fun z : ℝ ↦ (1 - exp (-(z / 2))) * log (z / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun w : ℝ ↦ log w * w) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hnorm0 : Tendsto (fun z : ℝ ↦ ‖log (z / 2) * (z / 2)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hmul.comp hhalf_gt).norm
    refine squeeze_zero_norm' ?_ hnorm0
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    have hz2 : 0 < z / 2 := half_pos hz
    have h1 : 0 ≤ 1 - exp (-(z / 2)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - exp (-(z / 2)) ≤ z / 2 := by linarith [add_one_le_exp (-(z / 2))]
    rw [norm_mul, norm_mul, _root_.Real.norm_of_nonneg h1, _root_.Real.norm_of_nonneg hz2.le,
      mul_comm ‖log (z / 2)‖]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hI2 : Tendsto (fun z : ℝ ↦
      ∫ u in Ioi (z / 2), (exp (-u - z ^ 2 / (4 * u)) - exp (-u)) / u) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun z : ℝ ↦ z / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    have hz2 : 0 < z / 2 := half_pos hz
    have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi (z / 2)) :=
      (integrableOn_Ioi_rpow_iff hz2).mpr (by norm_num)
    have hmaj_int : IntegrableOn (fun u : ℝ ↦ (z ^ 2 / 4) * u ^ (-2 : ℝ)) (Ioi (z / 2)) :=
      hrpow_int.const_mul (z ^ 2 / 4)
    have hmaj_val : ∫ u in Ioi (z / 2), (z ^ 2 / 4) * u ^ (-2 : ℝ) = z / 2 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz2,
        show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
      field_simp [hz.ne']; ring
    refine (norm_integral_le_of_norm_le hmaj_int ?_).trans_eq hmaj_val
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : z / 2 < u)
    have hu0 : 0 < u := hz2.trans hu
    have hq : 0 ≤ z ^ 2 / (4 * u) := by positivity
    have hexp1 : exp (-(z ^ 2 / (4 * u))) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hexp2 : 1 - exp (-(z ^ 2 / (4 * u))) ≤ z ^ 2 / (4 * u) := by
      linarith [add_one_le_exp (-(z ^ 2 / (4 * u)))]
    have heq : (exp (-u - z ^ 2 / (4 * u)) - exp (-u)) / u =
        -(exp (-u) * (1 - exp (-(z ^ 2 / (4 * u)))) / u) := by
      rw [show -u - z ^ 2 / (4 * u) = -u + -(z ^ 2 / (4 * u)) by ring, exp_add]
      ring
    rw [heq, norm_neg, _root_.Real.norm_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr hexp1)) hu0.le)]
    have hexpu : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hnum : exp (-u) * (1 - exp (-(z ^ 2 / (4 * u)))) ≤ z ^ 2 / (4 * u) := by
      calc exp (-u) * (1 - exp (-(z ^ 2 / (4 * u))))
          ≤ 1 * (z ^ 2 / (4 * u)) := mul_le_mul hexpu hexp2 (sub_nonneg.mpr hexp1) zero_le_one
        _ = z ^ 2 / (4 * u) := one_mul _
    calc exp (-u) * (1 - exp (-(z ^ 2 / (4 * u)))) / u
        ≤ (z ^ 2 / (4 * u)) / u := div_le_div_of_nonneg_right hnum hu0.le
      _ = (z ^ 2 / 4) * u ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hu0.le, rpow_natCast]
          field_simp [hu0.ne']
  rw [eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  have hsum := (hI2.add hlog_rem).add hprim
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have hz2 : 0 < z / 2 := half_pos hz
  have hint_tot : IntegrableOn (fun u : ℝ ↦ exp (-u - z ^ 2 / (4 * u)) / u) (Ioi (z / 2)) := by
    refine (integrableOn_exp_neg_div_Ioi_aux hz2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : z / 2 < u)
    have hu0 : 0 < u := hz2.trans hu
    have hq : 0 ≤ z ^ 2 / (4 * u) := by positivity
    rw [norm_eq_abs, abs_of_pos (div_pos (exp_pos _) hu0)]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) hu0.le
  have hint_e := integrableOn_exp_neg_div_Ioi_aux hz2
  have hsplit : (∫ u in Ioi (z / 2), (exp (-u - z ^ 2 / (4 * u)) - exp (-u)) / u) =
      besselK 0 z - ∫ u in Ioi (z / 2), exp (-u) / u := by
    simp_rw [sub_div]
    rw [integral_sub hint_tot hint_e, besselK_zero_eq_integral_Ioi_half hz]
  rw [hsplit, integral_exp_neg_div_Ioi hz2]
  ring

private lemma integral_Ioi_mul_cosh_mul_exp_neg_mul_sinh {z : ℝ} (hz : 0 < z) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ z * cosh t * exp (-z * sinh t)) (Ioi a) ∧
      ∫ t in Ioi a, z * cosh t * exp (-z * sinh t) = exp (-z * sinh a) := by
  have hd : ∀ t ∈ Ici a, HasDerivAt (fun u ↦ -exp (-z * sinh u))
      (z * cosh t * exp (-z * sinh t)) t := fun t _ ↦
    ((((hasDerivAt_sinh t).const_mul (-z)).exp).neg).congr_deriv (by ring)
  have hnn : ∀ t ∈ Ioi a, 0 ≤ z * cosh t * exp (-z * sinh t) := fun t _ ↦ by
    have := cosh_pos t
    positivity
  have htop : Tendsto (fun u ↦ -exp (-z * sinh u)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun u ↦ exp (-(z * u))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [norm_neg, _root_.Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by nlinarith [self_le_sinh_iff.mpr hu])
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn htop,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn htop⟩

/-- **Quantitative near-origin remainder bounds for `1 - z K_1(z)`**: for `0 < z ≤ 1 / 2`,
`0 ≤ 1 - z K_1(z) ≤ 2 z^2 log(1 / z) + z^3`. -/
theorem one_sub_mul_besselK_one_bounds {z : ℝ} (hz : 0 < z) (hz_le : z ≤ 1 / 2) :
    0 ≤ 1 - z * besselK 1 z ∧
      1 - z * besselK 1 z ≤ 2 * z ^ 2 * log (1 / z) + z ^ 3 := by
  set f1 : ℝ → ℝ := fun t ↦ z * cosh t * exp (-z * sinh t)
  set f2 : ℝ → ℝ := fun t ↦ z * cosh t * exp (-z * cosh t)
  have hf1_int : IntegrableOn f1 (Ioi 0) := (integral_Ioi_mul_cosh_mul_exp_neg_mul_sinh hz 0).1
  have hf1_val : ∫ t in Ioi (0 : ℝ), f1 t = 1 := by
    simpa [f1] using (integral_Ioi_mul_cosh_mul_exp_neg_mul_sinh hz 0).2
  have hf2_int : IntegrableOn f2 (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ z * (exp (-z * cosh t) * cosh (1 * t))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hz).const_mul z
    exact IntegrableOn.congr_fun h1 (fun t _ ↦ by dsimp [f2]; rw [one_mul]; ring) measurableSet_Ioi
  have hf2_val : ∫ t in Ioi (0 : ℝ), f2 t = z * besselK 1 z := by
    rw [besselK_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [f2]; rw [one_mul]; ring
  have hle_pt : ∀ t, f2 t ≤ f1 t := fun t ↦ by
    dsimp [f1, f2]
    have hsc : sinh t ≤ cosh t := by rw [sinh_eq, cosh_eq]; linarith [exp_pos (-t)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith))
      (mul_nonneg hz.le (cosh_pos t).le)
  have hint_eq : 1 - z * besselK 1 z = ∫ t in Ioi (0 : ℝ), (f1 t - f2 t) := by
    rw [integral_sub hf1_int hf2_int, hf1_val, hf2_val]
  have hnonneg : 0 ≤ 1 - z * besselK 1 z := by
    rw [hint_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ sub_nonneg.mpr (hle_pt t)
  refine ⟨hnonneg, ?_⟩
  set T : ℝ := 2 * log (1 / z)
  have h1z : 2 ≤ 1 / z := by rw [le_div_iff₀ hz]; linarith
  have hlog2 : 1 / 2 ≤ log (1 / z) := by
    have hlog_ge : log 2 ≤ log (1 / z) := log_le_log two_pos h1z
    have hexp_half : exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (exp (1 / 2 : ℝ)) ^ 2 = exp 1 := by rw [← exp_natCast_mul]; norm_num
      nlinarith [exp_one_lt_d9, exp_pos (1 / 2 : ℝ)]
    have hhalf_le : (1 / 2 : ℝ) ≤ log 2 := (le_log_iff_exp_le two_pos).mpr hexp_half
    linarith
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hdiff_int : IntegrableOn (fun t ↦ f1 t - f2 t) (Ioi 0) := hf1_int.sub hf2_int
  have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
  have hsplit : 1 - z * besselK 1 z =
      (∫ t in Ioc 0 T, (f1 t - f2 t)) + ∫ t in Ioi T, (f1 t - f2 t) := by
    rw [hint_eq, hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hdiff_int.mono_set Ioc_subset_Ioi_self) (hdiff_int.mono_set (Ioi_subset_Ioi hT_pos.le))]
  have hpt_bound : ∀ t : ℝ, f1 t - f2 t ≤ f1 t * (z * exp (-t)) := fun t ↦ by
    dsimp [f1, f2]
    have hcs_eq : cosh t - sinh t = exp (-t) := by rw [cosh_eq, sinh_eq]; ring
    have hexp_diff : 1 - exp (-(z * exp (-t))) ≤ z * exp (-t) := by
      linarith [add_one_le_exp (-(z * exp (-t)))]
    have hrew : z * cosh t * exp (-z * sinh t) - z * cosh t * exp (-z * cosh t) =
        (z * cosh t * exp (-z * sinh t)) * (1 - exp (-(z * exp (-t)))) := by
      have hc : -z * cosh t = -z * sinh t + -(z * exp (-t)) := by rw [← hcs_eq]; ring
      rw [hc, exp_add]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hexp_diff
      (mul_nonneg (mul_nonneg hz.le (cosh_pos t).le) (exp_pos _).le)
  have hhead : ∫ t in Ioc 0 T, (f1 t - f2 t) ≤ 2 * z ^ 2 * log (1 / z) := by
    let g : ℝ → ℝ := fun t ↦ (z ^ 2 / 2) * (1 + exp (-2 * t))
    have hg_cont : Continuous g := by fun_prop
    have hg_int : IntegrableOn g (Ioc 0 T) := hg_cont.integrableOn_Ioc
    have hle_g : ∫ t in Ioc 0 T, (f1 t - f2 t) ≤ ∫ t in Ioc 0 T, g t := by
      refine setIntegral_mono_on (hdiff_int.mono_set Ioc_subset_Ioi_self) hg_int
        measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 ≤ t := ht.1.le
      have hexp_s : exp (-z * sinh t) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [sinh_nonneg_iff.mpr ht0])
      have hce : cosh t * exp (-t) = (1 + exp (-2 * t)) / 2 := by
        have h1 : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        have h2 : exp (-t) * exp (-t) = exp (-2 * t) := by rw [← exp_add]; congr 1; ring
        rw [cosh_eq]; linear_combination (h1 + h2) / 2
      calc f1 t - f2 t ≤ f1 t * (z * exp (-t)) := hpt_bound t
        _ = (z ^ 2 * (cosh t * exp (-t))) * exp (-z * sinh t) := by dsimp [f1]; ring
        _ ≤ (z ^ 2 * (cosh t * exp (-t))) * 1 :=
            mul_le_mul_of_nonneg_left hexp_s (by positivity)
        _ = g t := by dsimp [g]; rw [hce]; ring
    have hd_G : ∀ t ∈ uIcc 0 T, HasDerivAt (fun u ↦ (z ^ 2 / 2) * (u - exp (-2 * u) / 2))
        (g t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (-2 * u)) (-2 * exp (-2 * t)) t :=
        (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
      exact (((hasDerivAt_id' t).sub (h1.div_const 2)).const_mul (z ^ 2 / 2)).congr_deriv
        (by dsimp [g]; ring)
    have hftc : ∫ t in Ioc 0 T, g t =
        (z ^ 2 / 2) * (T - exp (-2 * T) / 2) - (z ^ 2 / 2) * (0 - exp (-2 * 0) / 2) := by
      rw [← intervalIntegral.integral_of_le hT_pos.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd_G (hg_cont.intervalIntegrable 0 T)
    have hexp_pos : 0 ≤ exp (-2 * T) := (exp_pos _).le
    have hval_le : ∫ t in Ioc 0 T, g t ≤ z ^ 2 * log (1 / z) + z ^ 2 / 4 := by
      rw [hftc, mul_zero, exp_zero]
      dsimp [T]
      nlinarith [sq_nonneg z]
    have hquarter : z ^ 2 / 4 ≤ z ^ 2 * log (1 / z) := by nlinarith [sq_nonneg z]
    linarith
  have htail : ∫ t in Ioi T, (f1 t - f2 t) ≤ z ^ 3 := by
    have hmaj_int : IntegrableOn (fun t ↦ z ^ 3 * f1 t) (Ioi T) :=
      ((integral_Ioi_mul_cosh_mul_exp_neg_mul_sinh hz T).1).const_mul (z ^ 3)
    have hle_m : ∫ t in Ioi T, (f1 t - f2 t) ≤ ∫ t in Ioi T, z ^ 3 * f1 t := by
      refine setIntegral_mono_on (hdiff_int.mono_set (Ioi_subset_Ioi hT_pos.le)) hmaj_int
        measurableSet_Ioi fun t (ht : T < t) ↦ ?_
      have hexpT : exp (-t) ≤ z ^ 2 := by
        have h1 : exp (-t) ≤ exp (-T) := exp_le_exp.mpr (by linarith)
        have h2 : exp (-T) = z ^ 2 := by
          dsimp [T]
          rw [show -(2 * log (1 / z)) = (-2 : ℝ) * log (1 / z) by ring, mul_comm (-2 : ℝ),
            exp_mul, exp_log (by positivity), show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            rpow_neg (by positivity), rpow_natCast, one_div, inv_pow, inv_inv]
        exact h1.trans_eq h2
      calc f1 t - f2 t ≤ f1 t * (z * exp (-t)) := hpt_bound t
        _ ≤ f1 t * (z * z ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpT hz.le) ?_
            dsimp [f1]; positivity
        _ = z ^ 3 * f1 t := by ring
    have hval_m : ∫ t in Ioi T, z ^ 3 * f1 t = z ^ 3 * exp (-z * sinh T) := by
      rw [integral_const_mul, (integral_Ioi_mul_cosh_mul_exp_neg_mul_sinh hz T).2]
    have hexp_le1 : exp (-z * sinh T) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [sinh_nonneg_iff.mpr hT_pos.le])
    calc ∫ t in Ioi T, (f1 t - f2 t) ≤ z ^ 3 * exp (-z * sinh T) := hle_m.trans_eq hval_m
      _ ≤ z ^ 3 * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = z ^ 3 := mul_one _
  linarith

/-- Near-origin dipole cancellation limit `(1 - z K_1(z)) / z → 0` as `z → 0⁺`. -/
theorem tendsto_one_sub_mul_besselK_one_div_nhdsGT_zero :
    Tendsto (fun z : ℝ ↦ (1 - z * besselK 1 z) / z) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun z : ℝ ↦ -2 * (log z * z ^ (1 : ℝ)) + z ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ -2 * (log z * z ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).const_mul (-2)
    have h2 : Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h1.add h2
  refine squeeze_zero' ?_ ?_ hmul
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with z (hz : 0 < z) (hz_lt : z < 1 / 2)
    exact div_nonneg (one_sub_mul_besselK_one_bounds hz hz_lt.le).1 hz.le
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with z (hz : 0 < z) (hz_lt : z < 1 / 2)
    have hb := (one_sub_mul_besselK_one_bounds hz hz_lt.le).2
    calc (1 - z * besselK 1 z) / z
        ≤ (2 * z ^ 2 * log (1 / z) + z ^ 3) / z := div_le_div_of_nonneg_right hb hz.le
      _ = -2 * (log z * z ^ (1 : ℝ)) + z ^ 2 := by
          rw [one_div, log_inv, rpow_one]
          field_simp [hz.ne']

/-- **Exponential screening limit of `K_μ`**: `e^z K_μ(z) → 0` as `z → +∞`. -/
theorem tendsto_exp_mul_besselK_atTop (μ : ℝ) :
    Tendsto (fun z : ℝ ↦ exp z * besselK μ z) atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun z t ↦ exp (-z * (cosh t - 1)) * cosh (μ * t)
  let bound : ℝ → ℝ := fun t ↦ exp (-(cosh t - 1)) * cosh (μ * t)
  have hb_int : IntegrableOn bound (Ioi 0) := by
    have h1 := (integrableOn_exp_neg_mul_cosh_mul_cosh μ one_pos).const_mul (exp 1)
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [bound]; rw [← mul_assoc, ← exp_add]; congr 2; ring
  have hdom : Tendsto (fun z : ℝ ↦ ∫ t in Ioi (0 : ℝ), F z t) atTop
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_
      hb_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      dsimp [F, bound]
      have hc1 : 0 ≤ cosh t - 1 := sub_nonneg.mpr (one_le_cosh t)
      rw [abs_of_pos (mul_pos (exp_pos _) (cosh_pos _))]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (cosh_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp [F]
      have hc_pos : 0 < cosh t - 1 := sub_pos.mpr ((one_lt_cosh).mpr ht.ne')
      have hexp : Tendsto (fun z : ℝ ↦ exp (-((cosh t - 1) * z))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc_pos)
      simpa [mul_comm, neg_mul] using hexp.mul_const (cosh (μ * t))
  rw [integral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _
  rw [besselK_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp [F]; rw [← mul_assoc, ← exp_add]; congr 2; ring

end PaperLib.Real

end
