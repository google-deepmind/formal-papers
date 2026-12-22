module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rational Chebyshev Collocation Maps, Mapped Differentiation Matrices, and Complex-Path Decay

Algebraic, real-order, analytic chain-rule, spectral collocation, and complex-path exponential
decay theory for rational Chebyshev--Gauss--Lobatto (CGL) coordinate maps on half-lines and
complex exterior contours:

1. **Rational half-line / complex-path coordinate maps (`Polynomial.Chebyshev`)**:
   `chebyshevRightMap` and `chebyshevLeftMap` together with their rational inverses
   `chebyshevRightInv` and `chebyshevLeftInv` over any field `𝕜`, reflection symmetries,
   interface values at `±1`, two-sided inverse identities away from characteristic `2` and the
   poles (`s = ±1`, `ζ ± (y ∓ d) = 0`), strict monotonicity and asymptotic blow-up on `ℝ`, and
   exact `Set.BijOn` characterizations `bijOn_chebyshevRightMap_iff` and
   `bijOn_chebyshevLeftMap_iff` (`↔ 0 < ζ`).
2. **Analytic chain-rule derivatives**: over any nontrivially normed field `𝕜`, first and second
   derivatives of `chebyshevRightMap`, `chebyshevLeftMap`, `chebyshevRightInv`, and
   `chebyshevLeftInv`, together with composition chain rules `deriv_comp_chebyshevRightInv`,
   `iteratedDeriv_two_comp_chebyshevRightInv`, `deriv_comp_chebyshevLeftInv`, and
   `iteratedDeriv_two_comp_chebyshevLeftInv` for scalar functions `g : 𝕜 → 𝕜`.
3. **Mapped CGL differentiation matrices and polynomial pullback exactness**: first- and
   second-order CGL differentiation matrices `cglDiffMatrix₁` and `cglDiffMatrix₂`,
   second-derivative Lagrange basis evaluation (`cglDiffMatrix₂_eq_basis_second_deriv`) and exact
   polynomial differentiation over `ℝ[X]` and `ℂ[X]`, mapped complex-path nodes `rightMappedNode`
   and `leftMappedNode`, mapped differentiation matrices `rightMappedDiffMatrix₁` /
   `rightMappedDiffMatrix₂` and `leftMappedDiffMatrix₁` / `leftMappedDiffMatrix₂`, and exact
   rational-pullback differentiation theorems at non-infinite nodes (`k.val < N - 1` on the
   right, `0 < k.val` on the left).
4. **Complex-path exponential decay and Helmholtz analytic continuation**: closed-form modulus
   `norm_cexp_complexPath_eq`, sharp exponential decay equivalence
   `tendsto_norm_cexp_complexPath_atTop_iff` (`↔ 0 < k_y.re * ζ.im + k_y.im * ζ.re`), pure
   imaginary specialization `tendsto_norm_cexp_complexPath_pureImag_atTop_iff` (`↔ 0 < k_y.re`),
   physical-axis divergence for `k_y.im < 0`, and global complex Helmholtz preservation.
5. **Non-vacuity and sharpness witnesses**: positive `ζ = 1` bijection witness and `ζ = 0, -1`
   sharpness counterexamples; `N = 3, d = 1 / 2, ζ = 10 * Complex.I` mapped differentiation and
   pullback witness; and `k_y = 1 - Complex.I` physical-divergence vs. complex-path-decay witness.

## Main declarations

* Rational coordinate maps and bijectivity: `Polynomial.Chebyshev.chebyshevRightMap`,
  `Polynomial.Chebyshev.chebyshevRightMap_def`, `Polynomial.Chebyshev.chebyshevRightMap_apply`,
  `Polynomial.Chebyshev.chebyshevLeftMap`, `Polynomial.Chebyshev.chebyshevLeftMap_def`,
  `Polynomial.Chebyshev.chebyshevLeftMap_apply`, `Polynomial.Chebyshev.chebyshevRightInv`,
  `Polynomial.Chebyshev.chebyshevRightInv_def`, `Polynomial.Chebyshev.chebyshevRightInv_apply`,
  `Polynomial.Chebyshev.chebyshevLeftInv`, `Polynomial.Chebyshev.chebyshevLeftInv_def`,
  `Polynomial.Chebyshev.chebyshevLeftInv_apply`,
  `Polynomial.Chebyshev.chebyshevLeftMap_eq_neg_chebyshevRightMap_neg`,
  `Polynomial.Chebyshev.chebyshevLeftInv_eq_neg_chebyshevRightInv_neg`,
  `Polynomial.Chebyshev.chebyshevRightMap_neg_one`, `Polynomial.Chebyshev.chebyshevLeftMap_one`,
  `Polynomial.Chebyshev.zeta_add_chebyshevRightMap_sub`,
  `Polynomial.Chebyshev.zeta_sub_chebyshevLeftMap_add`,
  `Polynomial.Chebyshev.zeta_add_chebyshevRightMap_sub_ne_zero`,
  `Polynomial.Chebyshev.zeta_sub_chebyshevLeftMap_add_ne_zero`,
  `Polynomial.Chebyshev.chebyshevRightInv_chebyshevRightMap`,
  `Polynomial.Chebyshev.chebyshevRightMap_chebyshevRightInv`,
  `Polynomial.Chebyshev.chebyshevLeftInv_chebyshevLeftMap`,
  `Polynomial.Chebyshev.chebyshevLeftMap_chebyshevLeftInv`,
  `Polynomial.Chebyshev.chebyshevRightMap_strictMonoOn`,
  `Polynomial.Chebyshev.chebyshevLeftMap_strictMonoOn`,
  `Polynomial.Chebyshev.bijOn_chebyshevRightMap_iff`,
  `Polynomial.Chebyshev.bijOn_chebyshevLeftMap_iff`,
  `Polynomial.Chebyshev.tendsto_chebyshevRightMap_nhdsWithin_one`,
  `Polynomial.Chebyshev.tendsto_chebyshevLeftMap_nhdsWithin_neg_one`.
* Analytic derivatives and chain rules: `Polynomial.Chebyshev.hasDerivAt_chebyshevRightMap`,
  `Polynomial.Chebyshev.hasDerivAt_chebyshevRightInv`,
  `Polynomial.Chebyshev.contDiffAt_chebyshevRightInv`,
  `Polynomial.Chebyshev.iteratedDeriv_two_chebyshevRightInv`,
  `Polynomial.Chebyshev.hasDerivAt_chebyshevLeftMap`,
  `Polynomial.Chebyshev.hasDerivAt_chebyshevLeftInv`,
  `Polynomial.Chebyshev.contDiffAt_chebyshevLeftInv`,
  `Polynomial.Chebyshev.iteratedDeriv_two_chebyshevLeftInv`,
  `Polynomial.Chebyshev.deriv_comp_chebyshevRightInv`,
  `Polynomial.Chebyshev.iteratedDeriv_two_comp_chebyshevRightInv`,
  `Polynomial.Chebyshev.deriv_comp_chebyshevLeftInv`,
  `Polynomial.Chebyshev.iteratedDeriv_two_comp_chebyshevLeftInv`.
* CGL and mapped differentiation matrices: `Polynomial.Chebyshev.cglDiffMatrix₁`,
  `Polynomial.Chebyshev.cglDiffMatrix₁_def`, `Polynomial.Chebyshev.cglDiffMatrix₁_apply`,
  `Polynomial.Chebyshev.cglDiffMatrix₂`, `Polynomial.Chebyshev.cglDiffMatrix₂_def`,
  `Polynomial.Chebyshev.cglDiffMatrix₂_apply`,
  `Polynomial.Chebyshev.cglDiffMatrix₂_eq_basis_second_deriv`,
  `Polynomial.Chebyshev.cglDiffMatrix₁_mulVec_eval_poly`,
  `Polynomial.Chebyshev.cglDiffMatrix₂_mulVec_eval_poly`,
  `Polynomial.Chebyshev.cglDiffMatrix₁_map_ofReal_mulVec_eval_poly`,
  `Polynomial.Chebyshev.cglDiffMatrix₂_map_ofReal_mulVec_eval_poly`,
  `Polynomial.Chebyshev.rightMappedNode`, `Polynomial.Chebyshev.rightMappedNode_def`,
  `Polynomial.Chebyshev.rightMappedNode_apply`, `Polynomial.Chebyshev.leftMappedNode`,
  `Polynomial.Chebyshev.leftMappedNode_def`, `Polynomial.Chebyshev.leftMappedNode_apply`,
  `Polynomial.Chebyshev.rightMappedNode_zero`, `Polynomial.Chebyshev.leftMappedNode_last`,
  `Polynomial.Chebyshev.zeta_add_rightMappedNode_sub_ne_zero`,
  `Polynomial.Chebyshev.zeta_sub_leftMappedNode_add_ne_zero`,
  `Polynomial.Chebyshev.chebyshevRightInv_rightMappedNode`,
  `Polynomial.Chebyshev.chebyshevLeftInv_leftMappedNode`,
  `Polynomial.Chebyshev.rightMappedDiffMatrix₁`, `Polynomial.Chebyshev.rightMappedDiffMatrix₁_def`,
  `Polynomial.Chebyshev.rightMappedDiffMatrix₁_apply`,
  `Polynomial.Chebyshev.rightMappedDiffMatrix₂`, `Polynomial.Chebyshev.rightMappedDiffMatrix₂_def`,
  `Polynomial.Chebyshev.rightMappedDiffMatrix₂_apply`,
  `Polynomial.Chebyshev.leftMappedDiffMatrix₁`, `Polynomial.Chebyshev.leftMappedDiffMatrix₁_def`,
  `Polynomial.Chebyshev.leftMappedDiffMatrix₁_apply`,
  `Polynomial.Chebyshev.leftMappedDiffMatrix₂`, `Polynomial.Chebyshev.leftMappedDiffMatrix₂_def`,
  `Polynomial.Chebyshev.leftMappedDiffMatrix₂_apply`,
  `Polynomial.Chebyshev.rightMappedDiffMatrix₁_mulVec_eval_poly`,
  `Polynomial.Chebyshev.rightMappedDiffMatrix₂_mulVec_eval_poly`,
  `Polynomial.Chebyshev.leftMappedDiffMatrix₁_mulVec_eval_poly`,
  `Polynomial.Chebyshev.leftMappedDiffMatrix₂_mulVec_eval_poly`.
* Complex-path exponential decay and Helmholtz continuation:
  `Polynomial.Chebyshev.norm_cexp_complexPath_eq`,
  `Polynomial.Chebyshev.tendsto_norm_cexp_complexPath_atTop_iff`,
  `Polynomial.Chebyshev.tendsto_norm_cexp_complexPath_pureImag_atTop_iff`,
  `Polynomial.Chebyshev.tendsto_norm_cexp_realPath_atTop_of_im_neg`,
  `Polynomial.Chebyshev.cexp_helmholtz_analyticContinuation`.
* Non-vacuity and sharpness witnesses:
  `Polynomial.Chebyshev.bijOn_chebyshevMap_one_witness`,
  `Polynomial.Chebyshev.not_bijOn_chebyshevMap_sharpness_witness`,
  `Polynomial.Chebyshev.rightMappedDiff_three_witness`,
  `Polynomial.Chebyshev.complexPath_decay_divergent_mode_witness`.

## References

* Evripides Georgiades, Michael J. S. Lowe, Richard V. Craster, *Computing leaky Lamb waves for
  waveguides between elastic half-spaces using spectral collocation*, arXiv:2306.10064 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial.Chebyshev

open Polynomial
open scoped ContDiff Matrix Topology

/-! ### Section 1: Rational Half-Line / Complex-Path Maps and Exact `BijOn` -/

section FieldMaps

/-- Rational coordinate map from `[-1, 1)` to `[d, ∞)` (over `ℝ` with `ζ > 0`) or a complex ray
(over `ℂ`): `chebyshevRightMap d ζ s = d + ζ * ((1 + s) / (1 - s))`. -/
def chebyshevRightMap {𝕜 : Type*} [Field 𝕜] (d ζ s : 𝕜) : 𝕜 :=
  d + ζ * ((1 + s) / (1 - s))

/-- Definitional unfolding of `Polynomial.Chebyshev.chebyshevRightMap`. -/
theorem chebyshevRightMap_def {𝕜 : Type*} [Field 𝕜] (d ζ : 𝕜) :
    chebyshevRightMap d ζ = fun s ↦ d + ζ * ((1 + s) / (1 - s)) :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.chebyshevRightMap`. -/
@[simp, grind =]
theorem chebyshevRightMap_apply {𝕜 : Type*} [Field 𝕜] (d ζ s : 𝕜) :
    chebyshevRightMap d ζ s = d + ζ * ((1 + s) / (1 - s)) :=
  rfl

/-- Rational coordinate map from `(-1, 1]` to `(-∞, -d]` (over `ℝ` with `ζ > 0`) or a complex
ray (over `ℂ`): `chebyshevLeftMap d ζ s = -d - ζ * ((1 - s) / (1 + s))`. -/
def chebyshevLeftMap {𝕜 : Type*} [Field 𝕜] (d ζ s : 𝕜) : 𝕜 :=
  -d - ζ * ((1 - s) / (1 + s))

/-- Definitional unfolding of `Polynomial.Chebyshev.chebyshevLeftMap`. -/
theorem chebyshevLeftMap_def {𝕜 : Type*} [Field 𝕜] (d ζ : 𝕜) :
    chebyshevLeftMap d ζ = fun s ↦ -d - ζ * ((1 - s) / (1 + s)) :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.chebyshevLeftMap`. -/
@[simp, grind =]
theorem chebyshevLeftMap_apply {𝕜 : Type*} [Field 𝕜] (d ζ s : 𝕜) :
    chebyshevLeftMap d ζ s = -d - ζ * ((1 - s) / (1 + s)) :=
  rfl

/-- Rational inverse of `chebyshevRightMap d ζ`:
`chebyshevRightInv d ζ y = ((y - d) - ζ) / ((y - d) + ζ)`. -/
def chebyshevRightInv {𝕜 : Type*} [Field 𝕜] (d ζ y : 𝕜) : 𝕜 :=
  ((y - d) - ζ) / ((y - d) + ζ)

/-- Definitional unfolding of `Polynomial.Chebyshev.chebyshevRightInv`. -/
theorem chebyshevRightInv_def {𝕜 : Type*} [Field 𝕜] (d ζ : 𝕜) :
    chebyshevRightInv d ζ = fun y ↦ ((y - d) - ζ) / ((y - d) + ζ) :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.chebyshevRightInv`. -/
@[simp, grind =]
theorem chebyshevRightInv_apply {𝕜 : Type*} [Field 𝕜] (d ζ y : 𝕜) :
    chebyshevRightInv d ζ y = ((y - d) - ζ) / ((y - d) + ζ) :=
  rfl

/-- Rational inverse of `chebyshevLeftMap d ζ`:
`chebyshevLeftInv d ζ y = (ζ + (y + d)) / (ζ - (y + d))`. -/
def chebyshevLeftInv {𝕜 : Type*} [Field 𝕜] (d ζ y : 𝕜) : 𝕜 :=
  (ζ + (y + d)) / (ζ - (y + d))

/-- Definitional unfolding of `Polynomial.Chebyshev.chebyshevLeftInv`. -/
theorem chebyshevLeftInv_def {𝕜 : Type*} [Field 𝕜] (d ζ : 𝕜) :
    chebyshevLeftInv d ζ = fun y ↦ (ζ + (y + d)) / (ζ - (y + d)) :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.chebyshevLeftInv`. -/
@[simp, grind =]
theorem chebyshevLeftInv_apply {𝕜 : Type*} [Field 𝕜] (d ζ y : 𝕜) :
    chebyshevLeftInv d ζ y = (ζ + (y + d)) / (ζ - (y + d)) :=
  rfl

/-- Algebraic reflection symmetry linking `chebyshevLeftMap` and `chebyshevRightMap` over any
field `𝕜`. -/
theorem chebyshevLeftMap_eq_neg_chebyshevRightMap_neg {𝕜 : Type*} [Field 𝕜] (d ζ s : 𝕜) :
    chebyshevLeftMap d ζ s = -chebyshevRightMap d ζ (-s) := by
  simp only [chebyshevLeftMap_apply, chebyshevRightMap_apply]
  ring_nf

/-- Algebraic reflection symmetry linking `chebyshevLeftInv` and `chebyshevRightInv` over any
field `𝕜`. -/
theorem chebyshevLeftInv_eq_neg_chebyshevRightInv_neg {𝕜 : Type*} [Field 𝕜] (d ζ y : 𝕜) :
    chebyshevLeftInv d ζ y = -chebyshevRightInv d ζ (-y) := by
  simp only [chebyshevLeftInv_apply, chebyshevRightInv_apply]
  rw [neg_div']
  congr 1 <;> ring

/-- Interface evaluation of `chebyshevRightMap` at the left Chebyshev endpoint `s = -1`. -/
theorem chebyshevRightMap_neg_one {𝕜 : Type*} [Field 𝕜] (d ζ : 𝕜) :
    chebyshevRightMap d ζ (-1) = d := by
  simp

/-- Interface evaluation of `chebyshevLeftMap` at the right Chebyshev endpoint `s = 1`. -/
theorem chebyshevLeftMap_one {𝕜 : Type*} [Field 𝕜] (d ζ : 𝕜) :
    chebyshevLeftMap d ζ 1 = -d := by
  simp

/-- Denominator identity for `chebyshevRightInv` evaluated at `chebyshevRightMap d ζ s` when
`s ≠ 1`. -/
theorem zeta_add_chebyshevRightMap_sub {𝕜 : Type*} [Field 𝕜] {d ζ s : 𝕜} (hs : s ≠ 1) :
    ζ + (chebyshevRightMap d ζ s - d) = 2 * ζ / (1 - s) := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  rw [chebyshevRightMap_apply, show ζ + (d + ζ * ((1 + s) / (1 - s)) - d) =
    ζ * (1 + (1 + s) / (1 - s)) by ring, one_add_div h1s]
  have hnum : 1 - s + (1 + s) = 2 := by ring
  rw [hnum, mul_div_assoc', mul_comm ζ 2]

/-- Denominator identity for `chebyshevLeftInv` evaluated at `chebyshevLeftMap d ζ s` when
`s ≠ -1`. -/
theorem zeta_sub_chebyshevLeftMap_add {𝕜 : Type*} [Field 𝕜] {d ζ s : 𝕜} (hs : s ≠ -1) :
    ζ - (chebyshevLeftMap d ζ s + d) = 2 * ζ / (1 + s) := by
  have hs' : -s ≠ 1 := fun h ↦ hs (neg_eq_iff_eq_neg.mp h)
  have h := zeta_add_chebyshevRightMap_sub (d := d) (ζ := ζ) hs'
  rw [chebyshevLeftMap_eq_neg_chebyshevRightMap_neg]
  convert h using 1 <;> ring

/-- Nonvanishing of the right-inverse denominator at `chebyshevRightMap d ζ s` when `(2 : 𝕜) ≠ 0`,
`ζ ≠ 0`, and `s ≠ 1`. -/
theorem zeta_add_chebyshevRightMap_sub_ne_zero {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {d ζ s : 𝕜} (hζ : ζ ≠ 0) (hs : s ≠ 1) :
    ζ + (chebyshevRightMap d ζ s - d) ≠ 0 := by
  rw [zeta_add_chebyshevRightMap_sub hs]
  exact div_ne_zero (mul_ne_zero two_ne_zero hζ) (sub_ne_zero.mpr hs.symm)

/-- Nonvanishing of the left-inverse denominator at `chebyshevLeftMap d ζ s` when `(2 : 𝕜) ≠ 0`,
`ζ ≠ 0`, and `s ≠ -1`. -/
theorem zeta_sub_chebyshevLeftMap_add_ne_zero {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {d ζ s : 𝕜} (hζ : ζ ≠ 0) (hs : s ≠ -1) :
    ζ - (chebyshevLeftMap d ζ s + d) ≠ 0 := by
  rw [zeta_sub_chebyshevLeftMap_add hs]
  have h1s : 1 + s ≠ 0 := fun h ↦ hs (eq_neg_of_add_eq_zero_right h)
  exact div_ne_zero (mul_ne_zero two_ne_zero hζ) h1s

/-- Left-inverse identity for `chebyshevRightMap`: when `(2 : 𝕜) ≠ 0`, `ζ ≠ 0`, and `s ≠ 1`,
`chebyshevRightInv d ζ (chebyshevRightMap d ζ s) = s`. -/
theorem chebyshevRightInv_chebyshevRightMap {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {d ζ s : 𝕜} (hζ : ζ ≠ 0) (hs : s ≠ 1) :
    chebyshevRightInv d ζ (chebyshevRightMap d ζ s) = s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hden : (chebyshevRightMap d ζ s - d) + ζ = 2 * ζ / (1 - s) := by
    rw [add_comm]
    exact zeta_add_chebyshevRightMap_sub hs
  have hnum : (chebyshevRightMap d ζ s - d) - ζ = 2 * ζ * s / (1 - s) := by
    rw [chebyshevRightMap_apply, show d + ζ * ((1 + s) / (1 - s)) - d - ζ =
      ζ * ((1 + s) / (1 - s) - 1) by ring, div_sub_one h1s]
    have h2s : 1 + s - (1 - s) = 2 * s := by ring
    rw [h2s, mul_div_assoc']
    congr 1
    ring
  rw [chebyshevRightInv_apply, hnum, hden, div_div_div_cancel_right₀ h1s]
  exact mul_div_cancel_left₀ s (mul_ne_zero two_ne_zero hζ)

/-- Right-inverse identity for `chebyshevRightMap`: when `(2 : 𝕜) ≠ 0`, `ζ ≠ 0`, and
`ζ + (y - d) ≠ 0`, `chebyshevRightMap d ζ (chebyshevRightInv d ζ y) = y`. -/
theorem chebyshevRightMap_chebyshevRightInv {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {d ζ y : 𝕜} (hζ : ζ ≠ 0) (hy : ζ + (y - d) ≠ 0) :
    chebyshevRightMap d ζ (chebyshevRightInv d ζ y) = y := by
  have hy' : (y - d) + ζ ≠ 0 := by rwa [add_comm]
  have hadd : 1 + chebyshevRightInv d ζ y = 2 * (y - d) / ((y - d) + ζ) := by
    rw [chebyshevRightInv_apply, one_add_div hy']
    congr 1
    ring
  have hsub : 1 - chebyshevRightInv d ζ y = 2 * ζ / ((y - d) + ζ) := by
    rw [chebyshevRightInv_apply, one_sub_div hy']
    congr 1
    ring
  rw [chebyshevRightMap_apply, hadd, hsub, div_div_div_cancel_right₀ hy',
    mul_div_mul_left _ _ two_ne_zero, mul_div_cancel₀ _ hζ, add_sub_cancel]

/-- Left-inverse identity for `chebyshevLeftMap`: when `(2 : 𝕜) ≠ 0`, `ζ ≠ 0`, and `s ≠ -1`,
`chebyshevLeftInv d ζ (chebyshevLeftMap d ζ s) = s`. -/
theorem chebyshevLeftInv_chebyshevLeftMap {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {d ζ s : 𝕜} (hζ : ζ ≠ 0) (hs : s ≠ -1) :
    chebyshevLeftInv d ζ (chebyshevLeftMap d ζ s) = s := by
  have hs' : -s ≠ 1 := fun h ↦ hs (neg_eq_iff_eq_neg.mp h)
  rw [chebyshevLeftMap_eq_neg_chebyshevRightMap_neg, chebyshevLeftInv_eq_neg_chebyshevRightInv_neg,
    neg_neg, chebyshevRightInv_chebyshevRightMap hζ hs', neg_neg]

/-- Right-inverse identity for `chebyshevLeftMap`: when `(2 : 𝕜) ≠ 0`, `ζ ≠ 0`, and
`ζ - (y + d) ≠ 0`, `chebyshevLeftMap d ζ (chebyshevLeftInv d ζ y) = y`. -/
theorem chebyshevLeftMap_chebyshevLeftInv {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {d ζ y : 𝕜} (hζ : ζ ≠ 0) (hy : ζ - (y + d) ≠ 0) :
    chebyshevLeftMap d ζ (chebyshevLeftInv d ζ y) = y := by
  have hy' : ζ + (-y - d) ≠ 0 := by convert hy using 1; ring
  rw [chebyshevLeftInv_eq_neg_chebyshevRightInv_neg, chebyshevLeftMap_eq_neg_chebyshevRightMap_neg,
    neg_neg, chebyshevRightMap_chebyshevRightInv hζ hy', neg_neg]

end FieldMaps

section RealBijOn

/-- For `0 < ζ`, `chebyshevRightMap d ζ` is strictly increasing on `(-∞, 1)`. -/
theorem chebyshevRightMap_strictMonoOn {d ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (chebyshevRightMap d ζ) (Set.Iio 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 : 0 < 1 - s₁ := sub_pos.mpr hs₁
  have h2 : 0 < 1 - s₂ := sub_pos.mpr hs₂
  rw [chebyshevRightMap_apply, chebyshevRightMap_apply]
  have hdiff :
      (d + ζ * ((1 + s₂) / (1 - s₂))) - (d + ζ * ((1 + s₁) / (1 - s₁))) =
        2 * ζ * (s₂ - s₁) / ((1 - s₁) * (1 - s₂)) := by
    field_simp [h1.ne', h2.ne']
    ring
  have hpos : 0 < 2 * ζ * (s₂ - s₁) / ((1 - s₁) * (1 - s₂)) :=
    div_pos (mul_pos (mul_pos two_pos hζ) (sub_pos.mpr hlt)) (mul_pos h1 h2)
  linarith

/-- For `0 < ζ`, `chebyshevLeftMap d ζ` is strictly increasing on `(-1, ∞)`. -/
theorem chebyshevLeftMap_strictMonoOn {d ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (chebyshevLeftMap d ζ) (Set.Ioi (-1)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 : -s₁ ∈ Set.Iio (1 : ℝ) := neg_lt.mpr hs₁
  have h2 : -s₂ ∈ Set.Iio (1 : ℝ) := neg_lt.mpr hs₂
  rw [chebyshevLeftMap_eq_neg_chebyshevRightMap_neg,
    chebyshevLeftMap_eq_neg_chebyshevRightMap_neg, neg_lt_neg_iff]
  exact chebyshevRightMap_strictMonoOn hζ h2 h1 (neg_lt_neg hlt)

/-- Exact bijectivity characterization of `chebyshevRightMap`: `chebyshevRightMap d ζ` maps
`[-1, 1)` bijectively onto `[d, ∞)` if and only if `0 < ζ`. -/
theorem bijOn_chebyshevRightMap_iff (d ζ : ℝ) :
    Set.BijOn (chebyshevRightMap d ζ) (Set.Ico (-1 : ℝ) 1) (Set.Ici d) ↔ 0 < ζ := by
  constructor
  · intro hbij
    have h0 : (0 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hm1 : (-1 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hge : d ≤ chebyshevRightMap d ζ 0 := hbij.mapsTo h0
    have hζ_nonneg : 0 ≤ ζ := by
      rw [chebyshevRightMap_apply] at hge
      linarith
    refine lt_of_le_of_ne hζ_nonneg ?_
    intro hζ0
    have heq : chebyshevRightMap d ζ (-1) = chebyshevRightMap d ζ 0 := by simp [← hζ0]
    have hne : (-1 : ℝ) = 0 := hbij.injOn hm1 h0 heq
    norm_num at hne
  · intro hζ
    refine ⟨?_, (chebyshevRightMap_strictMonoOn hζ).injOn.mono Set.Ico_subset_Iio_self, ?_⟩
    · intro s hs
      have hnum : 0 ≤ 1 + s := by linarith [hs.1]
      have hden : 0 < 1 - s := by linarith [hs.2]
      rw [Set.mem_Ici, chebyshevRightMap_apply]
      have hterm : 0 ≤ ζ * ((1 + s) / (1 - s)) := mul_nonneg hζ.le (div_nonneg hnum hden.le)
      linarith
    · intro y hy
      have hy_ge : d ≤ y := hy
      have hden : 0 < ζ + (y - d) := by linarith
      refine ⟨chebyshevRightInv d ζ y, ⟨?_, ?_⟩,
        chebyshevRightMap_chebyshevRightInv hζ.ne' hden.ne'⟩
      · rw [chebyshevRightInv_apply, le_div_iff₀ (by linarith)]
        linarith
      · rw [chebyshevRightInv_apply, div_lt_one (by linarith)]
        linarith

/-- Exact bijectivity characterization of `chebyshevLeftMap`: `chebyshevLeftMap d ζ` maps
`(-1, 1]` bijectively onto `(-∞, -d]` if and only if `0 < ζ`. -/
theorem bijOn_chebyshevLeftMap_iff (d ζ : ℝ) :
    Set.BijOn (chebyshevLeftMap d ζ) (Set.Ioc (-1 : ℝ) 1) (Set.Iic (-d)) ↔ 0 < ζ := by
  constructor
  · intro hbij
    have h0 : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1 : (1 : ℝ) ∈ Set.Ioc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hle : chebyshevLeftMap d ζ 0 ≤ -d := hbij.mapsTo h0
    have hζ_nonneg : 0 ≤ ζ := by
      rw [chebyshevLeftMap_apply] at hle
      linarith
    refine lt_of_le_of_ne hζ_nonneg ?_
    intro hζ0
    have heq : chebyshevLeftMap d ζ 0 = chebyshevLeftMap d ζ 1 := by simp [← hζ0]
    have hne : (0 : ℝ) = 1 := hbij.injOn h0 h1 heq
    norm_num at hne
  · intro hζ
    refine ⟨?_, (chebyshevLeftMap_strictMonoOn hζ).injOn.mono Set.Ioc_subset_Ioi_self, ?_⟩
    · intro s hs
      have hnum : 0 ≤ 1 - s := by linarith [hs.2]
      have hden : 0 < 1 + s := by linarith [hs.1]
      rw [Set.mem_Iic, chebyshevLeftMap_apply]
      have hterm : 0 ≤ ζ * ((1 - s) / (1 + s)) := mul_nonneg hζ.le (div_nonneg hnum hden.le)
      linarith
    · intro y hy
      have hy_le : y ≤ -d := hy
      have hden : 0 < ζ - (y + d) := by linarith
      refine ⟨chebyshevLeftInv d ζ y, ⟨?_, ?_⟩,
        chebyshevLeftMap_chebyshevLeftInv hζ.ne' hden.ne'⟩
      · rw [chebyshevLeftInv_apply, lt_div_iff₀ hden]
        linarith
      · rw [chebyshevLeftInv_apply, div_le_one hden]
        linarith

/-- For `0 < ζ`, `chebyshevRightMap d ζ s → +∞` as `s → 1⁻`. -/
theorem tendsto_chebyshevRightMap_nhdsWithin_one {d ζ : ℝ} (hζ : 0 < ζ) :
    Filter.Tendsto (chebyshevRightMap d ζ) (𝓝[<] 1) Filter.atTop := by
  have hsub : Filter.Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun s : ℝ ↦ 1 - s) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have hinv : Filter.Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (𝓝[<] 1) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hadd : Filter.Tendsto (fun s : ℝ ↦ 1 + s) (𝓝[<] 1) (𝓝 2) := by
    have h0 : ContinuousAt (fun s : ℝ ↦ 1 + s) 1 :=
      (continuous_const.add continuous_id).continuousAt
    simpa [one_add_one_eq_two] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hquo : Filter.Tendsto (fun s : ℝ ↦ (1 + s) / (1 - s)) (𝓝[<] 1) Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop two_pos hadd hinv
  have hmul : Filter.Tendsto (fun s : ℝ ↦ ζ * ((1 + s) / (1 - s))) (𝓝[<] 1) Filter.atTop :=
    hquo.const_mul_atTop hζ
  simpa [chebyshevRightMap_def] using Filter.tendsto_atTop_add_const_left _ d hmul

/-- For `0 < ζ`, `chebyshevLeftMap d ζ s → -∞` as `s → (-1)⁺`. -/
theorem tendsto_chebyshevLeftMap_nhdsWithin_neg_one {d ζ : ℝ} (hζ : 0 < ζ) :
    Filter.Tendsto (chebyshevLeftMap d ζ) (𝓝[>] (-1)) Filter.atBot := by
  have hneg : Filter.Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (-1)) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ ↦ -s) := continuous_neg
      simpa using (hc.continuousAt (x := (-1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_lt.mpr hs
  have hmain :
      Filter.Tendsto (fun s : ℝ ↦ -chebyshevRightMap d ζ (-s)) (𝓝[>] (-1)) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp ((tendsto_chebyshevRightMap_nhdsWithin_one hζ).comp hneg)
  have heq : chebyshevLeftMap d ζ = fun s : ℝ ↦ -chebyshevRightMap d ζ (-s) :=
    _root_.funext (chebyshevLeftMap_eq_neg_chebyshevRightMap_neg d ζ)
  rwa [heq]

end RealBijOn

/-! ### Section 2: Analytic Chain-Rule Derivatives (`ℝ` and `ℂ`) -/

section AnalyticDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- First derivative of `chebyshevRightMap d ζ` at any `s ≠ 1`: `2 * ζ / (1 - s) ^ 2`. -/
theorem hasDerivAt_chebyshevRightMap (d ζ s : 𝕜) (hs : s ≠ 1) :
    HasDerivAt (chebyshevRightMap d ζ) (2 * ζ / (1 - s) ^ 2) s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hnum : HasDerivAt (fun w : 𝕜 ↦ 1 + w) 1 s := (hasDerivAt_id s).const_add 1
  have hden : HasDerivAt (fun w : 𝕜 ↦ 1 - w) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have hfull := (((hnum.div hden h1s).const_mul ζ).const_add d)
  rw [chebyshevRightMap_def]
  convert hfull using 1
  ring

/-- First derivative of `chebyshevRightInv d ζ` at any `y` with `ζ + (y - d) ≠ 0`:
`2 * ζ / (ζ + (y - d)) ^ 2`. -/
theorem hasDerivAt_chebyshevRightInv (d ζ y : 𝕜) (hy : ζ + (y - d) ≠ 0) :
    HasDerivAt (chebyshevRightInv d ζ) (2 * ζ / (ζ + (y - d)) ^ 2) y := by
  have hy' : (y - d) + ζ ≠ 0 := by rwa [add_comm]
  have hnum : HasDerivAt (fun w : 𝕜 ↦ (w - d) - ζ) 1 y :=
    ((hasDerivAt_id y).sub_const d).sub_const ζ
  have hden : HasDerivAt (fun w : 𝕜 ↦ (w - d) + ζ) 1 y :=
    ((hasDerivAt_id y).sub_const d).add_const ζ
  have hdiv := hnum.div hden hy'
  rw [chebyshevRightInv_def]
  convert hdiv using 1
  ring

/-- Higher smoothness (`ContDiffAt 𝕜 n`) of `chebyshevRightInv d ζ` away from the pole
`ζ + (y - d) = 0`. -/
theorem contDiffAt_chebyshevRightInv (n : ℕ∞ω) (d ζ y : 𝕜) (hy : ζ + (y - d) ≠ 0) :
    ContDiffAt 𝕜 n (chebyshevRightInv d ζ) y := by
  have hy' : (y - d) + ζ ≠ 0 := by rwa [add_comm]
  have hnum : ContDiffAt 𝕜 n (fun w : 𝕜 ↦ (w - d) - ζ) y :=
    (contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const
  have hden : ContDiffAt 𝕜 n (fun w : 𝕜 ↦ (w - d) + ζ) y :=
    (contDiffAt_id.sub contDiffAt_const).add contDiffAt_const
  rw [chebyshevRightInv_def]
  exact hnum.div hden hy'

/-- Second iterated derivative of `chebyshevRightInv d ζ` at any `y` with `ζ + (y - d) ≠ 0`:
`-4 * ζ / (ζ + (y - d)) ^ 3`. -/
theorem iteratedDeriv_two_chebyshevRightInv (d ζ y : 𝕜) (hy : ζ + (y - d) ≠ 0) :
    iteratedDeriv 2 (chebyshevRightInv d ζ) y = -4 * ζ / (ζ + (y - d)) ^ 3 := by
  have hcont : ContinuousAt (fun w : 𝕜 ↦ ζ + (w - d)) y :=
    (continuous_const.add (continuous_id.sub continuous_const)).continuousAt
  have hev : deriv (chebyshevRightInv d ζ) =ᶠ[𝓝 y]
      fun w : 𝕜 ↦ 2 * ζ / (ζ + (w - d)) ^ 2 := by
    filter_upwards [hcont.eventually_ne hy] with w hw
    exact (hasDerivAt_chebyshevRightInv d ζ w hw).deriv
  have hden : HasDerivAt (fun w : 𝕜 ↦ (ζ + (w - d)) ^ 2) (2 * (ζ + (y - d)) ^ 1 * 1) y :=
    (((hasDerivAt_id y).sub_const d).const_add ζ).pow 2
  have hq :
      HasDerivAt (fun w : 𝕜 ↦ 2 * ζ / (ζ + (w - d)) ^ 2)
        ((0 * (ζ + (y - d)) ^ 2 - 2 * ζ * (2 * (ζ + (y - d)) ^ 1 * 1)) /
          ((ζ + (y - d)) ^ 2) ^ 2) y :=
    (hasDerivAt_const y (2 * ζ)).div hden (pow_ne_zero 2 hy)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hq.deriv]
  field_simp [hy]
  ring

/-- First derivative of `chebyshevLeftMap d ζ` at any `s ≠ -1`: `2 * ζ / (1 + s) ^ 2`. -/
theorem hasDerivAt_chebyshevLeftMap (d ζ s : 𝕜) (hs : s ≠ -1) :
    HasDerivAt (chebyshevLeftMap d ζ) (2 * ζ / (1 + s) ^ 2) s := by
  have hs' : -s ≠ 1 := fun h ↦ hs (neg_eq_iff_eq_neg.mp h)
  have hneg := ((hasDerivAt_chebyshevRightMap d ζ (-s) hs').comp s (hasDerivAt_neg s)).neg
  have hfun : (-chebyshevRightMap d ζ ∘ Neg.neg) = chebyshevLeftMap d ζ :=
    _root_.funext fun w ↦ (chebyshevLeftMap_eq_neg_chebyshevRightMap_neg d ζ w).symm
  rw [hfun] at hneg
  convert hneg using 1
  ring

/-- First derivative of `chebyshevLeftInv d ζ` at any `y` with `ζ - (y + d) ≠ 0`:
`2 * ζ / (ζ - (y + d)) ^ 2`. -/
theorem hasDerivAt_chebyshevLeftInv (d ζ y : 𝕜) (hy : ζ - (y + d) ≠ 0) :
    HasDerivAt (chebyshevLeftInv d ζ) (2 * ζ / (ζ - (y + d)) ^ 2) y := by
  have hy' : ζ + (-y - d) ≠ 0 := by convert hy using 1; ring
  have hneg := ((hasDerivAt_chebyshevRightInv d ζ (-y) hy').comp y (hasDerivAt_neg y)).neg
  have hfun : (-chebyshevRightInv d ζ ∘ Neg.neg) = chebyshevLeftInv d ζ :=
    _root_.funext fun w ↦ (chebyshevLeftInv_eq_neg_chebyshevRightInv_neg d ζ w).symm
  rw [hfun] at hneg
  convert hneg using 1
  have hsq : (ζ + (-y - d)) ^ 2 = (ζ - (y + d)) ^ 2 := by ring
  rw [hsq]
  ring

/-- Higher smoothness (`ContDiffAt 𝕜 n`) of `chebyshevLeftInv d ζ` away from the pole
`ζ - (y + d) = 0`. -/
theorem contDiffAt_chebyshevLeftInv (n : ℕ∞ω) (d ζ y : 𝕜) (hy : ζ - (y + d) ≠ 0) :
    ContDiffAt 𝕜 n (chebyshevLeftInv d ζ) y := by
  have hnum : ContDiffAt 𝕜 n (fun w : 𝕜 ↦ ζ + (w + d)) y :=
    contDiffAt_const.add (contDiffAt_id.add contDiffAt_const)
  have hden : ContDiffAt 𝕜 n (fun w : 𝕜 ↦ ζ - (w + d)) y :=
    contDiffAt_const.sub (contDiffAt_id.add contDiffAt_const)
  rw [chebyshevLeftInv_def]
  exact hnum.div hden hy

/-- Second iterated derivative of `chebyshevLeftInv d ζ` at any `y` with `ζ - (y + d) ≠ 0`:
`4 * ζ / (ζ - (y + d)) ^ 3`. -/
theorem iteratedDeriv_two_chebyshevLeftInv (d ζ y : 𝕜) (hy : ζ - (y + d) ≠ 0) :
    iteratedDeriv 2 (chebyshevLeftInv d ζ) y = 4 * ζ / (ζ - (y + d)) ^ 3 := by
  have hcont : ContinuousAt (fun w : 𝕜 ↦ ζ - (w + d)) y :=
    (continuous_const.sub (continuous_id.add continuous_const)).continuousAt
  have hev : deriv (chebyshevLeftInv d ζ) =ᶠ[𝓝 y]
      fun w : 𝕜 ↦ 2 * ζ / (ζ - (w + d)) ^ 2 := by
    filter_upwards [hcont.eventually_ne hy] with w hw
    exact (hasDerivAt_chebyshevLeftInv d ζ w hw).deriv
  have hlin : HasDerivAt (fun w : 𝕜 ↦ ζ - (w + d)) (-1) y := by
    simpa using ((hasDerivAt_id y).add_const d).const_sub ζ
  have hden : HasDerivAt (fun w : 𝕜 ↦ (ζ - (w + d)) ^ 2)
      (2 * (ζ - (y + d)) ^ 1 * (-1)) y :=
    hlin.pow 2
  have hq :
      HasDerivAt (fun w : 𝕜 ↦ 2 * ζ / (ζ - (w + d)) ^ 2)
        ((0 * (ζ - (y + d)) ^ 2 - 2 * ζ * (2 * (ζ - (y + d)) ^ 1 * (-1))) /
          ((ζ - (y + d)) ^ 2) ^ 2) y :=
    (hasDerivAt_const y (2 * ζ)).div hden (pow_ne_zero 2 hy)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hq.deriv]
  field_simp [hy]
  ring

/-- First-derivative chain rule for scalar composition `w ↦ g (chebyshevRightInv d ζ w)` at `y`
when `ζ + (y - d) ≠ 0` and `g` is differentiable at `chebyshevRightInv d ζ y`. -/
theorem deriv_comp_chebyshevRightInv {g : 𝕜 → 𝕜} {d ζ y : 𝕜}
    (hy : ζ + (y - d) ≠ 0) (hg : DifferentiableAt 𝕜 g (chebyshevRightInv d ζ y)) :
    deriv (fun w ↦ g (chebyshevRightInv d ζ w)) y =
      (2 * ζ / (ζ + (y - d)) ^ 2) * deriv g (chebyshevRightInv d ζ y) := by
  have h := (hg.hasDerivAt.comp y (hasDerivAt_chebyshevRightInv d ζ y hy)).deriv
  change deriv (fun w ↦ g (chebyshevRightInv d ζ w)) y = _ at h
  rw [h, mul_comm]

/-- Second-derivative chain rule for scalar composition `w ↦ g (chebyshevRightInv d ζ w)` at `y`
when `ζ + (y - d) ≠ 0` and `g` is `C^2` at `chebyshevRightInv d ζ y`. -/
theorem iteratedDeriv_two_comp_chebyshevRightInv {g : 𝕜 → 𝕜} {d ζ y : 𝕜}
    (hy : ζ + (y - d) ≠ 0) (hg : ContDiffAt 𝕜 2 g (chebyshevRightInv d ζ y)) :
    iteratedDeriv 2 (fun w ↦ g (chebyshevRightInv d ζ w)) y =
      (-4 * ζ / (ζ + (y - d)) ^ 3) * deriv g (chebyshevRightInv d ζ y) +
        (4 * ζ ^ 2 / (ζ + (y - d)) ^ 4) * iteratedDeriv 2 g (chebyshevRightInv d ζ y) := by
  have hcomp := iteratedDeriv_comp_two hg (contDiffAt_chebyshevRightInv 2 d ζ y hy)
  change iteratedDeriv 2 (fun w ↦ g (chebyshevRightInv d ζ w)) y = _ at hcomp
  have hsq : (2 * ζ / (ζ + (y - d)) ^ 2) ^ 2 = 4 * ζ ^ 2 / (ζ + (y - d)) ^ 4 := by
    rw [div_pow, ← pow_mul]
    ring
  rw [hcomp, (hasDerivAt_chebyshevRightInv d ζ y hy).deriv, hsq,
    iteratedDeriv_two_chebyshevRightInv d ζ y hy]
  ring

/-- First-derivative chain rule for scalar composition `w ↦ g (chebyshevLeftInv d ζ w)` at `y`
when `ζ - (y + d) ≠ 0` and `g` is differentiable at `chebyshevLeftInv d ζ y`. -/
theorem deriv_comp_chebyshevLeftInv {g : 𝕜 → 𝕜} {d ζ y : 𝕜}
    (hy : ζ - (y + d) ≠ 0) (hg : DifferentiableAt 𝕜 g (chebyshevLeftInv d ζ y)) :
    deriv (fun w ↦ g (chebyshevLeftInv d ζ w)) y =
      (2 * ζ / (ζ - (y + d)) ^ 2) * deriv g (chebyshevLeftInv d ζ y) := by
  have h := (hg.hasDerivAt.comp y (hasDerivAt_chebyshevLeftInv d ζ y hy)).deriv
  change deriv (fun w ↦ g (chebyshevLeftInv d ζ w)) y = _ at h
  rw [h, mul_comm]

/-- Second-derivative chain rule for scalar composition `w ↦ g (chebyshevLeftInv d ζ w)` at `y`
when `ζ - (y + d) ≠ 0` and `g` is `C^2` at `chebyshevLeftInv d ζ y`. -/
theorem iteratedDeriv_two_comp_chebyshevLeftInv {g : 𝕜 → 𝕜} {d ζ y : 𝕜}
    (hy : ζ - (y + d) ≠ 0) (hg : ContDiffAt 𝕜 2 g (chebyshevLeftInv d ζ y)) :
    iteratedDeriv 2 (fun w ↦ g (chebyshevLeftInv d ζ w)) y =
      (4 * ζ / (ζ - (y + d)) ^ 3) * deriv g (chebyshevLeftInv d ζ y) +
        (4 * ζ ^ 2 / (ζ - (y + d)) ^ 4) * iteratedDeriv 2 g (chebyshevLeftInv d ζ y) := by
  have hcomp := iteratedDeriv_comp_two hg (contDiffAt_chebyshevLeftInv 2 d ζ y hy)
  change iteratedDeriv 2 (fun w ↦ g (chebyshevLeftInv d ζ w)) y = _ at hcomp
  have hsq : (2 * ζ / (ζ - (y + d)) ^ 2) ^ 2 = 4 * ζ ^ 2 / (ζ - (y + d)) ^ 4 := by
    rw [div_pow, ← pow_mul]
    ring
  rw [hcomp, (hasDerivAt_chebyshevLeftInv d ζ y hy).deriv, hsq,
    iteratedDeriv_two_chebyshevLeftInv d ζ y hy]
  ring

end AnalyticDerivatives

/-! ### Section 3: Mapped CGL Differentiation Matrices & Polynomial Pullback Exactness -/

section MappedDiffMatrices

/-- First-order Chebyshev--Gauss--Lobatto collocation differentiation matrix on `cglNode N`. -/
noncomputable def cglDiffMatrix₁ (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Lagrange.collocationDiffMatrix (cglNode N) (cglNode N)

/-- Definitional unfolding of `Polynomial.Chebyshev.cglDiffMatrix₁`. -/
theorem cglDiffMatrix₁_def (N : ℕ) :
    cglDiffMatrix₁ N = Lagrange.collocationDiffMatrix (cglNode N) (cglNode N) :=
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.cglDiffMatrix₁`. -/
@[simp, grind =]
theorem cglDiffMatrix₁_apply (N : ℕ) (j i : Fin N) :
    cglDiffMatrix₁ N j i =
      (Lagrange.basis Finset.univ (cglNode N) i).derivative.eval (cglNode N j) := by
  rw [cglDiffMatrix₁_def, Lagrange.collocationDiffMatrix_apply]

/-- Second-order Chebyshev--Gauss--Lobatto collocation differentiation matrix
`cglDiffMatrix₂ N = cglDiffMatrix₁ N * cglDiffMatrix₁ N`. -/
noncomputable def cglDiffMatrix₂ (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  cglDiffMatrix₁ N * cglDiffMatrix₁ N

/-- Definitional unfolding of `Polynomial.Chebyshev.cglDiffMatrix₂`. -/
theorem cglDiffMatrix₂_def (N : ℕ) :
    cglDiffMatrix₂ N = cglDiffMatrix₁ N * cglDiffMatrix₁ N :=
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.cglDiffMatrix₂`. -/
@[simp, grind =]
theorem cglDiffMatrix₂_apply (N : ℕ) (j i : Fin N) :
    cglDiffMatrix₂ N j i = ∑ k : Fin N, cglDiffMatrix₁ N j k * cglDiffMatrix₁ N k i := by
  rw [cglDiffMatrix₂_def, Matrix.mul_apply]

/-- For `2 ≤ N`, the `(j, i)` entry of `cglDiffMatrix₂ N` equals the second derivative of the
`i`-th Lagrange basis polynomial evaluated at `cglNode N j`. -/
theorem cglDiffMatrix₂_eq_basis_second_deriv {N : ℕ} (hN : 2 ≤ N) (j i : Fin N) :
    (cglDiffMatrix₂ N) j i =
      (Lagrange.basis Finset.univ (cglNode N) i).derivative.derivative.eval (cglNode N j) := by
  have hdeg_basis :
      (Lagrange.basis Finset.univ (cglNode N) i).degree = ((N - 1 : ℕ) : WithBot ℕ) := by
    simpa using Lagrange.degree_basis (injective_cglNode hN).injOn (Finset.mem_univ i)
  have hdeg_deriv :
      (Lagrange.basis Finset.univ (cglNode N) i).derivative.degree < (N : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_derivative_le ?_
    rw [hdeg_basis]
    exact_mod_cast (by omega : N - 1 < N)
  have hcol :=
    Lagrange.collocationDiffMatrix_mulVec_eval_poly (injective_cglNode hN) (cglNode N) hdeg_deriv
  have hj := congrFun hcol j
  simp only [Matrix.mulVec, dotProduct, Lagrange.collocationDiffMatrix_apply] at hj
  rw [cglDiffMatrix₂_apply]
  simpa only [cglDiffMatrix₁_apply] using hj

/-- Exact first-order polynomial differentiation for `cglDiffMatrix₁` over `ℝ[X]` when
`p.degree < N`. -/
theorem cglDiffMatrix₁_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) {p : ℝ[X]} (hp : p.degree < N) :
    cglDiffMatrix₁ N *ᵥ (fun i ↦ p.eval (cglNode N i)) =
      fun j ↦ p.derivative.eval (cglNode N j) := by
  rw [cglDiffMatrix₁_def]
  exact Lagrange.collocationDiffMatrix_mulVec_eval_poly (injective_cglNode hN) (cglNode N) hp

/-- Exact second-order polynomial differentiation for `cglDiffMatrix₂` over `ℝ[X]` when
`p.degree < N`. -/
theorem cglDiffMatrix₂_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) {p : ℝ[X]} (hp : p.degree < N) :
    cglDiffMatrix₂ N *ᵥ (fun i ↦ p.eval (cglNode N i)) =
      fun j ↦ p.derivative.derivative.eval (cglNode N j) := by
  have hp' : p.derivative.degree < N := lt_of_le_of_lt Polynomial.degree_derivative_le hp
  rw [cglDiffMatrix₂_def, ← Matrix.mulVec_mulVec, cglDiffMatrix₁_mulVec_eval_poly hN hp,
    cglDiffMatrix₁_mulVec_eval_poly hN hp']

private lemma lagrange_basis_map_ofReal {N : ℕ} (i : Fin N) :
    (Lagrange.basis Finset.univ (cglNode N) i).map Complex.ofRealHom =
      Lagrange.basis Finset.univ (fun k ↦ (cglNode N k : ℂ)) i := by
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod]

private lemma cglDiffMatrix₁_map_ofReal_apply {N : ℕ} (j i : Fin N) :
    ((cglDiffMatrix₁ N).map Complex.ofReal) j i =
      (Lagrange.basis Finset.univ (fun k ↦ (cglNode N k : ℂ)) i).derivative.eval
        (cglNode N j : ℂ) := by
  rw [Matrix.map_apply, cglDiffMatrix₁_apply]
  have hmap :
      Complex.ofRealHom ((Lagrange.basis Finset.univ (cglNode N) i).derivative.eval (cglNode N j)) =
        ((Lagrange.basis Finset.univ (cglNode N) i).map Complex.ofRealHom).derivative.eval
          (Complex.ofRealHom (cglNode N j)) := by
    rw [← Polynomial.eval_map_apply, Polynomial.derivative_map]
  simpa only [Complex.coe_algebraMap, Complex.ofRealHom_eq_coe, lagrange_basis_map_ofReal] using
    hmap

/-- Exact first-order polynomial differentiation for `(cglDiffMatrix₁ N).map Complex.ofReal` over
`ℂ[X]` when `p.degree < N`. -/
theorem cglDiffMatrix₁_map_ofReal_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) {p : ℂ[X]}
    (hp : p.degree < N) :
    (cglDiffMatrix₁ N).map Complex.ofReal *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ)) =
      fun j ↦ p.derivative.eval (cglNode N j : ℂ) := by
  have hinj : Function.Injective (fun k : Fin N ↦ (cglNode N k : ℂ)) :=
    Complex.ofReal_injective.comp (injective_cglNode hN)
  have hdeg : p.degree < (Finset.univ : Finset (Fin N)).card := by simpa using hp
  ext j
  simp only [Matrix.mulVec, dotProduct, cglDiffMatrix₁_map_ofReal_apply]
  simpa [mul_comm] using
    Lagrange.eval_derivative_interpolate_eq_sum hinj.injOn hdeg (cglNode N j : ℂ)

/-- Exact second-order polynomial differentiation for `(cglDiffMatrix₂ N).map Complex.ofReal` over
`ℂ[X]` when `p.degree < N`. -/
theorem cglDiffMatrix₂_map_ofReal_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) {p : ℂ[X]}
    (hp : p.degree < N) :
    (cglDiffMatrix₂ N).map Complex.ofReal *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ)) =
      fun j ↦ p.derivative.derivative.eval (cglNode N j : ℂ) := by
  have hmap_mul :
      (cglDiffMatrix₂ N).map Complex.ofReal =
        (cglDiffMatrix₁ N).map Complex.ofReal * (cglDiffMatrix₁ N).map Complex.ofReal := by
    rw [cglDiffMatrix₂_def]
    ext j i
    simp [Matrix.mul_apply]
  have hp' : p.derivative.degree < N := lt_of_le_of_lt Polynomial.degree_derivative_le hp
  rw [hmap_mul, ← Matrix.mulVec_mulVec, cglDiffMatrix₁_map_ofReal_mulVec_eval_poly hN hp,
    cglDiffMatrix₁_map_ofReal_mulVec_eval_poly hN hp']

/-- Complex-path CGL nodes mapped to the right exterior ray starting at `d` with scaling `ζ`. -/
noncomputable def rightMappedNode (N : ℕ) (d : ℝ) (ζ : ℂ) (k : Fin N) : ℂ :=
  chebyshevRightMap (d : ℂ) ζ (cglNode N k : ℂ)

/-- Definitional unfolding of `Polynomial.Chebyshev.rightMappedNode`. -/
theorem rightMappedNode_def (N : ℕ) (d : ℝ) (ζ : ℂ) :
    rightMappedNode N d ζ = fun k ↦ chebyshevRightMap (d : ℂ) ζ (cglNode N k : ℂ) :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.rightMappedNode`. -/
@[simp, grind =]
theorem rightMappedNode_apply (N : ℕ) (d : ℝ) (ζ : ℂ) (k : Fin N) :
    rightMappedNode N d ζ k = chebyshevRightMap (d : ℂ) ζ (cglNode N k : ℂ) :=
  rfl

/-- Complex-path CGL nodes mapped to the left exterior ray starting at `-d` with scaling `ζ`. -/
noncomputable def leftMappedNode (N : ℕ) (d : ℝ) (ζ : ℂ) (k : Fin N) : ℂ :=
  chebyshevLeftMap (d : ℂ) ζ (cglNode N k : ℂ)

/-- Definitional unfolding of `Polynomial.Chebyshev.leftMappedNode`. -/
theorem leftMappedNode_def (N : ℕ) (d : ℝ) (ζ : ℂ) :
    leftMappedNode N d ζ = fun k ↦ chebyshevLeftMap (d : ℂ) ζ (cglNode N k : ℂ) :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.leftMappedNode`. -/
@[simp, grind =]
theorem leftMappedNode_apply (N : ℕ) (d : ℝ) (ζ : ℂ) (k : Fin N) :
    leftMappedNode N d ζ k = chebyshevLeftMap (d : ℂ) ζ (cglNode N k : ℂ) :=
  rfl

/-- For `2 ≤ N`, the initial right-mapped CGL node (`k = 0`) sits at the interface `(d : ℂ)`. -/
theorem rightMappedNode_zero {N : ℕ} (hN : 2 ≤ N) (d : ℝ) (ζ : ℂ) :
    rightMappedNode N d ζ ⟨0, by omega⟩ = (d : ℂ) := by
  rw [rightMappedNode_apply, cglNode_zero hN, Complex.ofReal_neg, Complex.ofReal_one,
    chebyshevRightMap_neg_one]

/-- For `2 ≤ N`, the final left-mapped CGL node (`k = N - 1`) sits at the interface `-(d : ℂ)`. -/
theorem leftMappedNode_last {N : ℕ} (hN : 2 ≤ N) (d : ℝ) (ζ : ℂ) :
    leftMappedNode N d ζ ⟨N - 1, by omega⟩ = -(d : ℂ) := by
  rw [leftMappedNode_apply, cglNode_last hN, Complex.ofReal_one, chebyshevLeftMap_one]

/-- Non-singularity of the right-mapped denominator `ζ + (y_k - d)` for `2 ≤ N`, `ζ ≠ 0`, and
every non-infinite node `k.val < N - 1`. -/
theorem zeta_add_rightMappedNode_sub_ne_zero {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {k : Fin N} (hk : k.val < N - 1) :
    ζ + (rightMappedNode N d ζ k - (d : ℂ)) ≠ 0 := by
  have hk_lt : cglNode N k < 1 := by
    rw [← cglNode_last hN]
    exact strictMono_cglNode hN hk
  have hs : (cglNode N k : ℂ) ≠ 1 := by
    intro heq
    have hR : cglNode N k = 1 := Complex.ofReal_injective (by simpa using heq)
    linarith
  exact zeta_add_chebyshevRightMap_sub_ne_zero hζ hs

/-- Non-singularity of the left-mapped denominator `ζ - (y_k + d)` for `2 ≤ N`, `ζ ≠ 0`, and
every non-infinite node `0 < k.val`. -/
theorem zeta_sub_leftMappedNode_add_ne_zero {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {k : Fin N} (hk : 0 < k.val) :
    ζ - (leftMappedNode N d ζ k + (d : ℂ)) ≠ 0 := by
  have hk_gt : (-1 : ℝ) < cglNode N k := by
    rw [← cglNode_zero hN]
    exact strictMono_cglNode hN hk
  have hs : (cglNode N k : ℂ) ≠ -1 := by
    intro heq
    have hR : cglNode N k = -1 := Complex.ofReal_injective (by simpa using heq)
    linarith
  exact zeta_sub_chebyshevLeftMap_add_ne_zero hζ hs

/-- Exact rational inversion at non-infinite right-mapped CGL nodes (`k.val < N - 1`). -/
theorem chebyshevRightInv_rightMappedNode {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {k : Fin N} (hk : k.val < N - 1) :
    chebyshevRightInv (d : ℂ) ζ (rightMappedNode N d ζ k) = (cglNode N k : ℂ) := by
  have hk_lt : cglNode N k < 1 := by
    rw [← cglNode_last hN]
    exact strictMono_cglNode hN hk
  have hs : (cglNode N k : ℂ) ≠ 1 := by
    intro heq
    exact hk_lt.ne (Complex.ofReal_injective (by simpa using heq))
  exact chebyshevRightInv_chebyshevRightMap hζ hs

/-- Exact rational inversion at non-infinite left-mapped CGL nodes (`0 < k.val`). -/
theorem chebyshevLeftInv_leftMappedNode {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {k : Fin N} (hk : 0 < k.val) :
    chebyshevLeftInv (d : ℂ) ζ (leftMappedNode N d ζ k) = (cglNode N k : ℂ) := by
  have hk_gt : (-1 : ℝ) < cglNode N k := by
    rw [← cglNode_zero hN]
    exact strictMono_cglNode hN hk
  have hs : (cglNode N k : ℂ) ≠ -1 := by
    intro heq
    exact hk_gt.ne' (Complex.ofReal_injective (by simpa using heq))
  exact chebyshevLeftInv_chebyshevLeftMap hζ hs

/-- First-order chain-rule differentiation matrix along the right mapped rational contour. -/
noncomputable def rightMappedDiffMatrix₁ (N : ℕ) (d : ℝ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ 2 * ζ / (ζ + (rightMappedNode N d ζ k - (d : ℂ))) ^ 2) *
    (cglDiffMatrix₁ N).map Complex.ofReal

/-- Definitional unfolding of `Polynomial.Chebyshev.rightMappedDiffMatrix₁`. -/
theorem rightMappedDiffMatrix₁_def (N : ℕ) (d : ℝ) (ζ : ℂ) :
    rightMappedDiffMatrix₁ N d ζ =
      Matrix.diagonal (fun k ↦ 2 * ζ / (ζ + (rightMappedNode N d ζ k - (d : ℂ))) ^ 2) *
        (cglDiffMatrix₁ N).map Complex.ofReal :=
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.rightMappedDiffMatrix₁`. -/
@[simp, grind =]
theorem rightMappedDiffMatrix₁_apply (N : ℕ) (d : ℝ) (ζ : ℂ) (j i : Fin N) :
    rightMappedDiffMatrix₁ N d ζ j i =
      (2 * ζ / (ζ + (rightMappedNode N d ζ j - (d : ℂ))) ^ 2) * (cglDiffMatrix₁ N j i : ℂ) := by
  rw [rightMappedDiffMatrix₁_def, Matrix.diagonal_mul, Matrix.map_apply]

/-- Second-order chain-rule differentiation matrix along the right mapped rational contour. -/
noncomputable def rightMappedDiffMatrix₂ (N : ℕ) (d : ℝ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ -4 * ζ / (ζ + (rightMappedNode N d ζ k - (d : ℂ))) ^ 3) *
      (cglDiffMatrix₁ N).map Complex.ofReal +
    Matrix.diagonal (fun k ↦ 4 * ζ ^ 2 / (ζ + (rightMappedNode N d ζ k - (d : ℂ))) ^ 4) *
      (cglDiffMatrix₂ N).map Complex.ofReal

/-- Definitional unfolding of `Polynomial.Chebyshev.rightMappedDiffMatrix₂`. -/
theorem rightMappedDiffMatrix₂_def (N : ℕ) (d : ℝ) (ζ : ℂ) :
    rightMappedDiffMatrix₂ N d ζ =
      Matrix.diagonal (fun k ↦ -4 * ζ / (ζ + (rightMappedNode N d ζ k - (d : ℂ))) ^ 3) *
          (cglDiffMatrix₁ N).map Complex.ofReal +
        Matrix.diagonal (fun k ↦ 4 * ζ ^ 2 / (ζ + (rightMappedNode N d ζ k - (d : ℂ))) ^ 4) *
          (cglDiffMatrix₂ N).map Complex.ofReal :=
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.rightMappedDiffMatrix₂`. -/
@[simp, grind =]
theorem rightMappedDiffMatrix₂_apply (N : ℕ) (d : ℝ) (ζ : ℂ) (j i : Fin N) :
    rightMappedDiffMatrix₂ N d ζ j i =
      (-4 * ζ / (ζ + (rightMappedNode N d ζ j - (d : ℂ))) ^ 3) * (cglDiffMatrix₁ N j i : ℂ) +
        (4 * ζ ^ 2 / (ζ + (rightMappedNode N d ζ j - (d : ℂ))) ^ 4) *
          (cglDiffMatrix₂ N j i : ℂ) := by
  rw [rightMappedDiffMatrix₂_def, Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.map_apply, Matrix.map_apply]

/-- First-order chain-rule differentiation matrix along the left mapped rational contour. -/
noncomputable def leftMappedDiffMatrix₁ (N : ℕ) (d : ℝ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ 2 * ζ / (ζ - (leftMappedNode N d ζ k + (d : ℂ))) ^ 2) *
    (cglDiffMatrix₁ N).map Complex.ofReal

/-- Definitional unfolding of `Polynomial.Chebyshev.leftMappedDiffMatrix₁`. -/
theorem leftMappedDiffMatrix₁_def (N : ℕ) (d : ℝ) (ζ : ℂ) :
    leftMappedDiffMatrix₁ N d ζ =
      Matrix.diagonal (fun k ↦ 2 * ζ / (ζ - (leftMappedNode N d ζ k + (d : ℂ))) ^ 2) *
        (cglDiffMatrix₁ N).map Complex.ofReal :=
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.leftMappedDiffMatrix₁`. -/
@[simp, grind =]
theorem leftMappedDiffMatrix₁_apply (N : ℕ) (d : ℝ) (ζ : ℂ) (j i : Fin N) :
    leftMappedDiffMatrix₁ N d ζ j i =
      (2 * ζ / (ζ - (leftMappedNode N d ζ j + (d : ℂ))) ^ 2) * (cglDiffMatrix₁ N j i : ℂ) := by
  rw [leftMappedDiffMatrix₁_def, Matrix.diagonal_mul, Matrix.map_apply]

/-- Second-order chain-rule differentiation matrix along the left mapped rational contour. -/
noncomputable def leftMappedDiffMatrix₂ (N : ℕ) (d : ℝ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ 4 * ζ / (ζ - (leftMappedNode N d ζ k + (d : ℂ))) ^ 3) *
      (cglDiffMatrix₁ N).map Complex.ofReal +
    Matrix.diagonal (fun k ↦ 4 * ζ ^ 2 / (ζ - (leftMappedNode N d ζ k + (d : ℂ))) ^ 4) *
      (cglDiffMatrix₂ N).map Complex.ofReal

/-- Definitional unfolding of `Polynomial.Chebyshev.leftMappedDiffMatrix₂`. -/
theorem leftMappedDiffMatrix₂_def (N : ℕ) (d : ℝ) (ζ : ℂ) :
    leftMappedDiffMatrix₂ N d ζ =
      Matrix.diagonal (fun k ↦ 4 * ζ / (ζ - (leftMappedNode N d ζ k + (d : ℂ))) ^ 3) *
          (cglDiffMatrix₁ N).map Complex.ofReal +
        Matrix.diagonal (fun k ↦ 4 * ζ ^ 2 / (ζ - (leftMappedNode N d ζ k + (d : ℂ))) ^ 4) *
          (cglDiffMatrix₂ N).map Complex.ofReal :=
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.leftMappedDiffMatrix₂`. -/
@[simp, grind =]
theorem leftMappedDiffMatrix₂_apply (N : ℕ) (d : ℝ) (ζ : ℂ) (j i : Fin N) :
    leftMappedDiffMatrix₂ N d ζ j i =
      (4 * ζ / (ζ - (leftMappedNode N d ζ j + (d : ℂ))) ^ 3) * (cglDiffMatrix₁ N j i : ℂ) +
        (4 * ζ ^ 2 / (ζ - (leftMappedNode N d ζ j + (d : ℂ))) ^ 4) *
          (cglDiffMatrix₂ N j i : ℂ) := by
  rw [leftMappedDiffMatrix₂_def, Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.map_apply, Matrix.map_apply]

private lemma deriv_eval_complex (p : ℂ[X]) (s : ℂ) :
    deriv (fun z : ℂ ↦ p.eval z) s = p.derivative.eval s :=
  p.deriv

private lemma iteratedDeriv_two_eval_complex (p : ℂ[X]) (s : ℂ) :
    iteratedDeriv 2 (fun z : ℂ ↦ p.eval z) s = p.derivative.derivative.eval s := by
  have h1 : deriv (fun z : ℂ ↦ p.eval z) = fun z : ℂ ↦ p.derivative.eval z := by
    ext z
    exact p.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_eval_complex]

/-- Exact first-order rational-pullback differentiation at non-infinite right-mapped CGL nodes
(`k.val < N - 1`) for every polynomial `p : ℂ[X]` with `p.degree < N`. -/
theorem rightMappedDiffMatrix₁_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : k.val < N - 1) :
    (rightMappedDiffMatrix₁ N d ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      deriv (fun y : ℂ ↦ p.eval (chebyshevRightInv (d : ℂ) ζ y)) (rightMappedNode N d ζ k) := by
  have hy_ne := zeta_add_rightMappedNode_sub_ne_zero hN d hζ hk
  have hinv := chebyshevRightInv_rightMappedNode hN d hζ hk
  rw [rightMappedDiffMatrix₁_def, ← Matrix.mulVec_mulVec,
    cglDiffMatrix₁_map_ofReal_mulVec_eval_poly hN hp, Matrix.mulVec_diagonal,
    ← deriv_eval_complex, ← hinv]
  exact (deriv_comp_chebyshevRightInv hy_ne p.differentiableAt).symm

/-- Exact second-order rational-pullback differentiation at non-infinite right-mapped CGL nodes
(`k.val < N - 1`) for every polynomial `p : ℂ[X]` with `p.degree < N`. -/
theorem rightMappedDiffMatrix₂_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : k.val < N - 1) :
    (rightMappedDiffMatrix₂ N d ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      iteratedDeriv 2 (fun y : ℂ ↦ p.eval (chebyshevRightInv (d : ℂ) ζ y))
        (rightMappedNode N d ζ k) := by
  have hy_ne := zeta_add_rightMappedNode_sub_ne_zero hN d hζ hk
  have hinv := chebyshevRightInv_rightMappedNode hN d hζ hk
  have hp_cd : ContDiffAt ℂ 2 (fun z : ℂ ↦ p.eval z)
      (chebyshevRightInv (d : ℂ) ζ (rightMappedNode N d ζ k)) := by
    simpa using (p.contDiff_aeval (𝕜 := ℂ) 2).contDiffAt
  rw [rightMappedDiffMatrix₂_def, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, cglDiffMatrix₁_map_ofReal_mulVec_eval_poly hN hp,
    cglDiffMatrix₂_map_ofReal_mulVec_eval_poly hN hp, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, ← deriv_eval_complex, ← iteratedDeriv_two_eval_complex, ← hinv]
  exact (iteratedDeriv_two_comp_chebyshevRightInv hy_ne hp_cd).symm

/-- Exact first-order rational-pullback differentiation at non-infinite left-mapped CGL nodes
(`0 < k.val`) for every polynomial `p : ℂ[X]` with `p.degree < N`. -/
theorem leftMappedDiffMatrix₁_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : 0 < k.val) :
    (leftMappedDiffMatrix₁ N d ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      deriv (fun y : ℂ ↦ p.eval (chebyshevLeftInv (d : ℂ) ζ y)) (leftMappedNode N d ζ k) := by
  have hy_ne := zeta_sub_leftMappedNode_add_ne_zero hN d hζ hk
  have hinv := chebyshevLeftInv_leftMappedNode hN d hζ hk
  rw [leftMappedDiffMatrix₁_def, ← Matrix.mulVec_mulVec,
    cglDiffMatrix₁_map_ofReal_mulVec_eval_poly hN hp, Matrix.mulVec_diagonal,
    ← deriv_eval_complex, ← hinv]
  exact (deriv_comp_chebyshevLeftInv hy_ne p.differentiableAt).symm

/-- Exact second-order rational-pullback differentiation at non-infinite left-mapped CGL nodes
(`0 < k.val`) for every polynomial `p : ℂ[X]` with `p.degree < N`. -/
theorem leftMappedDiffMatrix₂_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : 0 < k.val) :
    (leftMappedDiffMatrix₂ N d ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      iteratedDeriv 2 (fun y : ℂ ↦ p.eval (chebyshevLeftInv (d : ℂ) ζ y))
        (leftMappedNode N d ζ k) := by
  have hy_ne := zeta_sub_leftMappedNode_add_ne_zero hN d hζ hk
  have hinv := chebyshevLeftInv_leftMappedNode hN d hζ hk
  have hp_cd : ContDiffAt ℂ 2 (fun z : ℂ ↦ p.eval z)
      (chebyshevLeftInv (d : ℂ) ζ (leftMappedNode N d ζ k)) := by
    simpa using (p.contDiff_aeval (𝕜 := ℂ) 2).contDiffAt
  rw [leftMappedDiffMatrix₂_def, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, cglDiffMatrix₁_map_ofReal_mulVec_eval_poly hN hp,
    cglDiffMatrix₂_map_ofReal_mulVec_eval_poly hN hp, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, ← deriv_eval_complex, ← iteratedDeriv_two_eval_complex, ← hinv]
  exact (iteratedDeriv_two_comp_chebyshevLeftInv hy_ne hp_cd).symm

end MappedDiffMatrices

/-! ### Section 4: Complex-Path Exponential Decay and Analytic Continuation -/

section ComplexPathDecay

/-- Exact modulus of a complex plane wave `t ↦ Complex.exp (Complex.I * k_y * ζ * t)` along the
scaled complex ray `t ↦ d + ζ * t`. -/
theorem norm_cexp_complexPath_eq (k_y ζ : ℂ) (t : ℝ) :
    ‖Complex.exp (Complex.I * k_y * ζ * (t : ℂ))‖ =
      Real.exp (-(k_y.re * ζ.im + k_y.im * ζ.re) * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Sharp characterization of exponential decay along `t ↦ d + ζ * t` as `t → ∞`:
`‖Complex.exp (Complex.I * k_y * ζ * t)‖ → 0` if and only if `0 < k_y.re * ζ.im + k_y.im * ζ.re`.
-/
theorem tendsto_norm_cexp_complexPath_atTop_iff (k_y ζ : ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖Complex.exp (Complex.I * k_y * ζ * (t : ℂ))‖) Filter.atTop (𝓝 0) ↔
      0 < k_y.re * ζ.im + k_y.im * ζ.re := by
  simp_rw [norm_cexp_complexPath_eq]
  set c : ℝ := k_y.re * ζ.im + k_y.im * ζ.re
  constructor
  · intro ht
    by_contra hc
    have hle : c ≤ 0 := not_lt.mp hc
    have h1 : Filter.Eventually (fun t : ℝ ↦ (1 : ℝ) ≤ Real.exp (-c * t)) Filter.atTop := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht0
      exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hle) ht0)
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht h1
    linarith
  · intro hc
    have hlin : Filter.Tendsto (fun t : ℝ ↦ -c * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    exact Real.tendsto_exp_atBot.comp hlin

/-- Specialization of complex-path decay to pure-imaginary exterior scaling `ζ = η * Complex.I`
with `0 < η`: exponential decay holds if and only if `0 < k_y.re`, independently of the sign of
`k_y.im`. -/
theorem tendsto_norm_cexp_complexPath_pureImag_atTop_iff (k_y : ℂ) {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto
        (fun t : ℝ ↦ ‖Complex.exp (Complex.I * k_y * ((η : ℂ) * Complex.I) * (t : ℂ))‖)
        Filter.atTop (𝓝 0) ↔
      0 < k_y.re := by
  rw [tendsto_norm_cexp_complexPath_atTop_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact mul_pos_iff_of_pos_right hη

/-- Physical-axis divergence (`ζ = 1`) for complex wavenumbers with `k_y.im < 0`:
`‖Complex.exp (Complex.I * k_y * t)‖ → +∞` as `t → ∞`. -/
theorem tendsto_norm_cexp_realPath_atTop_of_im_neg {k_y : ℂ} (hk : k_y.im < 0) :
    Filter.Tendsto (fun t : ℝ ↦ ‖Complex.exp (Complex.I * k_y * (t : ℂ))‖)
      Filter.atTop Filter.atTop := by
  have hnorm : ∀ t : ℝ, ‖Complex.exp (Complex.I * k_y * (t : ℂ))‖ = Real.exp (-k_y.im * t) := by
    intro t
    have h := norm_cexp_complexPath_eq k_y 1 t
    simpa only [mul_one, Complex.one_im, mul_zero, Complex.one_re, zero_add] using h
  simp_rw [hnorm]
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -k_y.im * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (neg_pos.mpr hk)
  exact Real.tendsto_exp_atTop.comp hlin

/-- Global analytic continuation of the outgoing Helmholtz mode
`u y' = Complex.exp (Complex.I * k_y * (y' - d))`: it satisfies `u'' + k_y ^ 2 * u = 0` everywhere
on `ℂ`, attains `1` at `y' = d`, and restricts along `y' = d + ζ * t` to
`Complex.exp (Complex.I * k_y * ζ * t)`. -/
theorem cexp_helmholtz_analyticContinuation (k_y ζ : ℂ) (d : ℝ) :
    let u : ℂ → ℂ := fun y' ↦ Complex.exp (Complex.I * k_y * (y' - (d : ℂ)))
    (∀ y' : ℂ, iteratedDeriv 2 u y' + k_y ^ 2 * u y' = 0) ∧
      u (d : ℂ) = 1 ∧
      ∀ t : ℝ, u ((d : ℂ) + ζ * (t : ℂ)) = Complex.exp (Complex.I * k_y * ζ * (t : ℂ)) := by
  intro u
  have hderiv1 : ∀ y' : ℂ, HasDerivAt u ((Complex.I * k_y) * u y') y' := by
    intro y'
    have harg : HasDerivAt (fun w : ℂ ↦ Complex.I * k_y * (w - (d : ℂ))) (Complex.I * k_y) y' := by
      simpa using ((hasDerivAt_id y').sub_const (d : ℂ)).const_mul (Complex.I * k_y)
    have hcomp := (Complex.hasDerivAt_exp (Complex.I * k_y * (y' - (d : ℂ)))).comp y' harg
    change HasDerivAt u (u y' * (Complex.I * k_y)) y' at hcomp
    rwa [mul_comm] at hcomp
  refine ⟨fun y' ↦ ?_, ?_, fun t ↦ ?_⟩
  · have hfn : deriv u = fun w : ℂ ↦ (Complex.I * k_y) * u w := by
      ext w
      exact (hderiv1 w).deriv
    have hderiv2 : HasDerivAt (fun w : ℂ ↦ (Complex.I * k_y) * u w)
        ((Complex.I * k_y) * ((Complex.I * k_y) * u y')) y' :=
      (hderiv1 y').const_mul (Complex.I * k_y)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfn, hderiv2.deriv]
    have hI2 : (Complex.I * k_y) * (Complex.I * k_y) = -(k_y ^ 2) := by
      calc
        (Complex.I * k_y) * (Complex.I * k_y) = Complex.I ^ 2 * k_y ^ 2 := by ring
        _ = -(k_y ^ 2) := by rw [Complex.I_sq]; ring
    rw [← mul_assoc, hI2]
    ring
  · simp [u]
  · simp [u, mul_assoc]

end ComplexPathDecay

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `ζ = 1` bijectivity witness for both `chebyshevRightMap` (`[-1, 1) → [d, ∞)`) and
`chebyshevLeftMap` (`(-1, 1] → (-∞, -d]`). -/
theorem bijOn_chebyshevMap_one_witness (d : ℝ) :
    Set.BijOn (chebyshevRightMap d (1 : ℝ)) (Set.Ico (-1 : ℝ) 1) (Set.Ici d) ∧
      Set.BijOn (chebyshevLeftMap d (1 : ℝ)) (Set.Ioc (-1 : ℝ) 1) (Set.Iic (-d)) :=
  ⟨(bijOn_chebyshevRightMap_iff d 1).mpr one_pos,
   (bijOn_chebyshevLeftMap_iff d 1).mpr one_pos⟩

/-- Sharpness witness showing `0 < ζ` cannot be relaxed to `ζ = 0` or `ζ = -1` in either
`bijOn_chebyshevRightMap_iff` or `bijOn_chebyshevLeftMap_iff`. -/
theorem not_bijOn_chebyshevMap_sharpness_witness (d : ℝ) :
    ¬ Set.BijOn (chebyshevRightMap d (0 : ℝ)) (Set.Ico (-1 : ℝ) 1) (Set.Ici d) ∧
      ¬ Set.BijOn (chebyshevRightMap d (-1 : ℝ)) (Set.Ico (-1 : ℝ) 1) (Set.Ici d) ∧
      ¬ Set.BijOn (chebyshevLeftMap d (0 : ℝ)) (Set.Ioc (-1 : ℝ) 1) (Set.Iic (-d)) ∧
      ¬ Set.BijOn (chebyshevLeftMap d (-1 : ℝ)) (Set.Ioc (-1 : ℝ) 1) (Set.Iic (-d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bijOn_chebyshevRightMap_iff]; norm_num
  · rw [bijOn_chebyshevRightMap_iff]; norm_num
  · rw [bijOn_chebyshevLeftMap_iff]; norm_num
  · rw [bijOn_chebyshevLeftMap_iff]; norm_num

private lemma cglDiffMatrix₁_three_entries :
    cglDiffMatrix₁ 3 0 0 = -3 / 2 ∧ cglDiffMatrix₁ 3 0 1 = 2 ∧ cglDiffMatrix₁ 3 0 2 = -1 / 2 ∧
      cglDiffMatrix₁ 3 1 0 = -1 / 2 ∧ cglDiffMatrix₁ 3 1 1 = 0 ∧ cglDiffMatrix₁ 3 1 2 = 1 / 2 ∧
      cglDiffMatrix₁ 3 2 0 = 1 / 2 ∧ cglDiffMatrix₁ 3 2 1 = -2 ∧ cglDiffMatrix₁ 3 2 2 = 3 / 2 := by
  let τ : Fin 3 → ℝ := cglNode 3
  have hcgl := cglNode_three_eq.1
  have her0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have her1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have her2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hinj : Function.Injective τ := injective_cglNode (N := 3) (by omega)
  have hbasis_eval : ∀ (i j₁ j₂ : Fin 3), (Finset.univ : Finset (Fin 3)).erase i = {j₁, j₂} →
      j₁ ≠ j₂ → i ≠ j₁ → i ≠ j₂ → ∀ x : ℝ,
        (Lagrange.basis Finset.univ τ i).derivative.eval x =
          ((x - τ j₁) + (x - τ j₂)) / ((τ i - τ j₁) * (τ i - τ j₂)) := by
    intro i j₁ j₂ her hne hi1 hi2 x
    have hprod : Lagrange.basis Finset.univ τ i =
        Lagrange.basisDivisor (τ i) (τ j₁) * Lagrange.basisDivisor (τ i) (τ j₂) := by
      simp only [Lagrange.basis, her]
      rw [Finset.prod_pair hne]
    have hne1 : τ i - τ j₁ ≠ 0 := sub_ne_zero.mpr (hinj.ne hi1)
    have hne2 : τ i - τ j₂ ≠ 0 := sub_ne_zero.mpr (hinj.ne hi2)
    rw [hprod]
    simp only [Lagrange.basisDivisor, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_zero, zero_mul]
    field_simp [hne1, hne2]
    ring
  have hd0 : ∀ x : ℝ, (Lagrange.basis Finset.univ τ 0).derivative.eval x = x - 1 / 2 := by
    intro x
    rw [hbasis_eval 0 1 2 her0 (by decide) (by decide) (by decide) x]
    simp only [τ, hcgl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    ring
  have hd1 : ∀ x : ℝ, (Lagrange.basis Finset.univ τ 1).derivative.eval x = -2 * x := by
    intro x
    rw [hbasis_eval 1 0 2 her1 (by decide) (by decide) (by decide) x]
    simp only [τ, hcgl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    ring
  have hd2 : ∀ x : ℝ, (Lagrange.basis Finset.univ τ 2).derivative.eval x = x + 1 / 2 := by
    intro x
    rw [hbasis_eval 2 0 1 her2 (by decide) (by decide) (by decide) x]
    simp only [τ, hcgl, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  simp only [cglDiffMatrix₁_apply]
  change (Lagrange.basis Finset.univ τ 0).derivative.eval (τ 0) = -3 / 2 ∧
    (Lagrange.basis Finset.univ τ 1).derivative.eval (τ 0) = 2 ∧
    (Lagrange.basis Finset.univ τ 2).derivative.eval (τ 0) = -1 / 2 ∧
    (Lagrange.basis Finset.univ τ 0).derivative.eval (τ 1) = -1 / 2 ∧
    (Lagrange.basis Finset.univ τ 1).derivative.eval (τ 1) = 0 ∧
    (Lagrange.basis Finset.univ τ 2).derivative.eval (τ 1) = 1 / 2 ∧
    (Lagrange.basis Finset.univ τ 0).derivative.eval (τ 2) = 1 / 2 ∧
    (Lagrange.basis Finset.univ τ 1).derivative.eval (τ 2) = -2 ∧
    (Lagrange.basis Finset.univ τ 2).derivative.eval (τ 2) = 3 / 2
  rw [hd0, hd1, hd2, hd0, hd1, hd2, hd0, hd1, hd2]
  simp only [τ, hcgl]
  norm_num

/-- Explicit `N = 3`, `d = 1 / 2`, `ζ = 10 * Complex.I` mapped node and differentiation witness:
computes the finite complex-path nodes `(1 / 2, 1 / 2 + 10 * I)` at indices `0, 1`, row-`0`
differentiation entries, and exact pullback differentiation of `X ^ 2` at both interior-to-infinity
nodes `k = 0, 1`. -/
theorem rightMappedDiff_three_witness :
    let d : ℝ := 1 / 2
    let ζ : ℂ := 10 * Complex.I
    let p : ℂ[X] := Polynomial.X ^ 2
    rightMappedNode 3 d ζ 0 = (1 / 2 : ℂ) ∧
      rightMappedNode 3 d ζ 1 = (1 / 2 : ℂ) + 10 * Complex.I ∧
      rightMappedDiffMatrix₁ 3 d ζ 0 0 = 3 * Complex.I / 10 ∧
      rightMappedDiffMatrix₂ 3 d ζ 0 0 = -(1 / 10 : ℂ) ∧
      (rightMappedDiffMatrix₁ 3 d ζ *ᵥ (fun i ↦ p.eval (cglNode 3 i : ℂ))) 0 =
        2 * Complex.I / 5 ∧
      (rightMappedDiffMatrix₂ 3 d ζ *ᵥ (fun i ↦ p.eval (cglNode 3 i : ℂ))) 0 =
        -(4 / 25 : ℂ) ∧
      (rightMappedDiffMatrix₁ 3 d ζ *ᵥ (fun i ↦ p.eval (cglNode 3 i : ℂ))) 1 =
        deriv (fun y : ℂ ↦ p.eval (chebyshevRightInv (d : ℂ) ζ y))
          (rightMappedNode 3 d ζ 1) ∧
      (rightMappedDiffMatrix₂ 3 d ζ *ᵥ (fun i ↦ p.eval (cglNode 3 i : ℂ))) 1 =
        iteratedDeriv 2 (fun y : ℂ ↦ p.eval (chebyshevRightInv (d : ℂ) ζ y))
          (rightMappedNode 3 d ζ 1) := by
  intro d ζ p
  have hcgl := cglNode_three_eq.1
  have hn0 : rightMappedNode 3 d ζ 0 = (1 / 2 : ℂ) := by
    simp [d]
  have hn1 : rightMappedNode 3 d ζ 1 = (1 / 2 : ℂ) + 10 * Complex.I := by
    rw [rightMappedNode_apply, chebyshevRightMap_apply, hcgl]
    simp [d, ζ]
  have ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := cglDiffMatrix₁_three_entries
  have hd2_00 : cglDiffMatrix₂ 3 0 0 = 1 := by
    rw [cglDiffMatrix₂_apply, Fin.sum_univ_three, h00, h10, h20, h01, h02]
    norm_num
  have hden0 : ζ + (rightMappedNode 3 d ζ 0 - (d : ℂ)) = ζ := by
    rw [hn0]
    simp [d]
  have hζ2 : ζ ^ 2 = -100 := by
    rw [show ζ = 10 * Complex.I from rfl, mul_pow, Complex.I_sq]
    norm_num
  have hζ3 : ζ ^ 3 = -1000 * Complex.I := by
    rw [pow_succ, hζ2]
    ring
  have hζ4 : ζ ^ 4 = 10000 := by
    calc
      ζ ^ 4 = ζ ^ 2 * ζ ^ 2 := by ring
      _ = (-100) * (-100) := by rw [hζ2]
      _ = 10000 := by norm_num
  have hM1_00 : rightMappedDiffMatrix₁ 3 d ζ 0 0 = 3 * Complex.I / 10 := by
    rw [rightMappedDiffMatrix₁_apply, hden0, h00, hζ2]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [show ζ = 10 * Complex.I from rfl]
    ring
  have hM2_00 : rightMappedDiffMatrix₂ 3 d ζ 0 0 = -(1 / 10 : ℂ) := by
    rw [rightMappedDiffMatrix₂_apply, hden0, h00, hd2_00, hζ2, hζ3, hζ4]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [show ζ = 10 * Complex.I from rfl]
    field_simp [Complex.I_ne_zero]
    ring
  have hζ : ζ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    norm_num [ζ] at him
  have hp_deg : p.degree < (3 : ℕ) := by
    simp only [p, Polynomial.degree_X_pow]
    exact_mod_cast (by omega : 2 < 3)
  have hpull1_1 := rightMappedDiffMatrix₁_mulVec_eval_poly (N := 3) (by omega) d hζ hp_deg
    (k := 1) (by decide)
  have hpull2_1 := rightMappedDiffMatrix₂_mulVec_eval_poly (N := 3) (by omega) d hζ hp_deg
    (k := 1) (by decide)
  have hval_p1_0 : (rightMappedDiffMatrix₁ 3 d ζ *ᵥ (fun i ↦ p.eval (cglNode 3 i : ℂ))) 0 =
      2 * Complex.I / 5 := by
    rw [rightMappedDiffMatrix₁_def, ← Matrix.mulVec_mulVec,
      cglDiffMatrix₁_map_ofReal_mulVec_eval_poly (by omega) hp_deg, Matrix.mulVec_diagonal, hden0]
    have hder : p.derivative = 2 * Polynomial.X := by
      simp [p]
      ring
    rw [hder, hcgl, hζ2]
    simp only [Matrix.cons_val_zero, Complex.ofReal_neg, Complex.ofReal_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [show ζ = 10 * Complex.I from rfl]
    ring
  have hval_p2_0 : (rightMappedDiffMatrix₂ 3 d ζ *ᵥ (fun i ↦ p.eval (cglNode 3 i : ℂ))) 0 =
      -(4 / 25 : ℂ) := by
    rw [rightMappedDiffMatrix₂_def, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, cglDiffMatrix₁_map_ofReal_mulVec_eval_poly (by omega) hp_deg,
      cglDiffMatrix₂_map_ofReal_mulVec_eval_poly (by omega) hp_deg, Matrix.mulVec_diagonal,
      Matrix.mulVec_diagonal, hden0]
    have hder1 : p.derivative = 2 * Polynomial.X := by
      simp [p]
      ring
    have hder2 : p.derivative.derivative = 2 := by
      rw [hder1]
      simp
    rw [hder2, hder1, hcgl, hζ2, hζ3, hζ4]
    simp only [Matrix.cons_val_zero, Complex.ofReal_neg, Complex.ofReal_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [show ζ = 10 * Complex.I from rfl]
    field_simp [Complex.I_ne_zero]
    ring
  exact ⟨hn0, hn1, hM1_00, hM2_00, hval_p1_0, hval_p2_0, hpull1_1, hpull2_1⟩

/-- Concrete divergent-mode complex-path witness: for `k_y = 1 - Complex.I` (`k_y.im = -1 < 0`),
the physical-axis wave `t ↦ Complex.exp (Complex.I * k_y * t)` diverges to `+∞` in modulus as
`t → ∞`, whereas along the scaled complex ray `ζ = 10 * Complex.I` its modulus equals
`Real.exp (-10 * t)` and decays exponentially to `0`. -/
theorem complexPath_decay_divergent_mode_witness :
    let k_y : ℂ := 1 - Complex.I
    let ζ : ℂ := 10 * Complex.I
    k_y.im < 0 ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖Complex.exp (Complex.I * k_y * (t : ℂ))‖)
        Filter.atTop Filter.atTop ∧
      (∀ t : ℝ, ‖Complex.exp (Complex.I * k_y * ζ * (t : ℂ))‖ = Real.exp (-10 * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖Complex.exp (Complex.I * k_y * ζ * (t : ℂ))‖)
        Filter.atTop (𝓝 0) := by
  intro k_y ζ
  have him : k_y.im < 0 := by norm_num [k_y]
  have hre : 0 < k_y.re := by norm_num [k_y]
  have hnorm : ∀ t : ℝ, ‖Complex.exp (Complex.I * k_y * ζ * (t : ℂ))‖ = Real.exp (-10 * t) := by
    intro t
    rw [norm_cexp_complexPath_eq]
    congr 1
    norm_num [k_y, ζ]
  have hdec :
      Filter.Tendsto (fun t : ℝ ↦ ‖Complex.exp (Complex.I * k_y * ζ * (t : ℂ))‖)
        Filter.atTop (𝓝 0) :=
    (tendsto_norm_cexp_complexPath_pureImag_atTop_iff k_y (η := 10) (by norm_num)).mpr hre
  exact ⟨him, tendsto_norm_cexp_realPath_atTop_of_im_neg him, hnorm, hdec⟩

end Witnesses

end Polynomial.Chebyshev
