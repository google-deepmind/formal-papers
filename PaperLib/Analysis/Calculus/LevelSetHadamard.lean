/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Global Level-Set Hadamard Quotient Theorem

This module develops the intrinsic global level-set Hadamard quotient
`Analysis.levelSetQuotient φ F` of a map `F : E → G` along a regular zero level set
`{x ∈ U | φ x = 0}` of a scalar function `φ : E → ℝ` on an open subset `U` of a real Hilbert
space `E`, valued in a real Banach space `G`.

At points where `φ x ≠ 0`, `Analysis.levelSetQuotient φ F x` is `(φ x)⁻¹ • F x`, while along
`{φ = 0}` it is given intrinsically via the Riesz gradient `∇ φ x` by
`(‖∇ φ x‖ ^ 2)⁻¹ • fderiv ℝ F x (∇ φ x)`. Whenever `φ, F ∈ C^{k+1}(U)` (`k : ℕ∞`), `F` vanishes
on `{x ∈ U | φ x = 0}`, and `fderiv ℝ φ x ≠ 0` along that zero set, `Analysis.levelSetQuotient φ F`
is `C^k` on `U` (`Analysis.contDiffOn_levelSetQuotient`) and satisfies
`φ x • Analysis.levelSetQuotient φ F x = F x`.

The proof straightens `φ` locally near each regular zero point via the complemented-kernel
implicit function homeomorphism (`TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`), applies the
fundamental theorem of calculus along normal rays to represent the pullback as a parametric integral
regular of class `C^k` (`TauCeti.contDiffOn_integral_smul_of_contDiffOn`), and identifies the
quotient along the zero locus even at `k = 0` via first-order Fréchet differentiation of zero-level
products.

## Main declarations

* `Analysis.levelSetQuotient`: the intrinsic global level-set Hadamard quotient.
* `Analysis.levelSetQuotient_def`, `Analysis.levelSetQuotient_of_ne_zero`,
  `Analysis.levelSetQuotient_of_eq_zero`, `Analysis.smul_levelSetQuotient_eq`,
  `Analysis.mul_levelSetQuotient_eq`, `Analysis.levelSetQuotient_zero`,
  `Analysis.levelSetQuotient_fun_zero`, `Analysis.levelSetQuotient_neg`,
  `Analysis.levelSetQuotient_fun_neg`, `Analysis.levelSetQuotient_add`,
  `Analysis.levelSetQuotient_sub`, `Analysis.levelSetQuotient_smul`,
  `Analysis.levelSetQuotient_fun_smul`, `Analysis.levelSetQuotient_smul_fun`,
  `Analysis.levelSetQuotient_comp_clm`, `Analysis.levelSetQuotient_congr`,
  `Analysis.levelSetQuotient_real_of_eq_zero`, `Analysis.levelSetQuotient_real_eq_div`:
  unfolding, algebraic linearity, scaling, composition, congruence, and 1D specializations.
* `Analysis.hasFDerivAt_smul_of_eq_zero`, `Analysis.levelSetQuotient_eq_of_eventuallyEq_smul`:
  Fréchet derivative of a product `φ • g` at a zero of `φ` with only continuity of `g`.
* `Analysis.contDiffAt_levelSetQuotient`, `Analysis.contDiffOn_levelSetQuotient`,
  `Analysis.continuousOn_levelSetQuotient`, `Analysis.contDiff_levelSetQuotient`: global `C^k`
  regularity of `Analysis.levelSetQuotient φ F`.
* `Analysis.locallyLipschitzOn_levelSetQuotient`,
  `Analysis.exists_lipschitzOnWith_levelSetQuotient`,
  `Analysis.exists_norm_levelSetQuotient_sub_le`, `Analysis.exists_norm_le_levelSetQuotient`:
  local and compact Lipschitz and uniform norm bounds.
* `Analysis.exists_unitCircle_levelSetQuotient_witness`,
  `Analysis.exists_unitCircle_vec_levelSetQuotient_witness`,
  `Analysis.not_continuousAt_levelSetQuotient_sq_zero`,
  `Analysis.not_continuousAt_levelSetQuotient_nonvanishing_zero`: concrete non-vacuity and
  hypothesis-sharpness witnesses in Lean under standard Lean axioms.

## References

* Michel Duprez, Vanessa Lleras, Alexei Lozinski, Vincent Vigon, Lisl Weynans, *phi-FD, a second
  order finite difference scheme for geometries defined by a level-set function: the Neumann
  case*, arXiv:2609.28313 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient NNReal Topology unitInterval

namespace Analysis

/-! ### 1. Definition and algebraic API for `levelSetQuotient` -/

section DefinitionAndAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The intrinsic global level-set Hadamard quotient of `F : E → G` by `φ : E → ℝ`.
Off the zero set `{φ = 0}` it equals `(φ x)⁻¹ • F x`; on `{φ = 0}` it equals the directional
derivative of `F` along the unit-normalized normal `(‖∇ φ x‖ ^ 2)⁻¹ • ∇ φ x`. -/
@[expose] noncomputable def levelSetQuotient (φ : E → ℝ) (F : E → G) (x : E) : G :=
  if φ x ≠ 0 then (φ x)⁻¹ • F x else (‖gradient φ x‖ ^ 2)⁻¹ • fderiv ℝ F x (gradient φ x)

/-- Definitional unfolding of `levelSetQuotient`. -/
theorem levelSetQuotient_def (φ : E → ℝ) (F : E → G) (x : E) :
    levelSetQuotient φ F x =
      if φ x ≠ 0 then (φ x)⁻¹ • F x
      else (‖gradient φ x‖ ^ 2)⁻¹ • fderiv ℝ F x (gradient φ x) :=
  rfl

/-- Evaluation of `levelSetQuotient` away from the zero set `{φ = 0}`. -/
@[simp]
theorem levelSetQuotient_of_ne_zero {φ : E → ℝ} (F : E → G) {x : E} (hx : φ x ≠ 0) :
    levelSetQuotient φ F x = (φ x)⁻¹ • F x := by
  simp [levelSetQuotient, hx]

/-- Evaluation of `levelSetQuotient` along the zero set `{φ = 0}`. -/
@[simp]
theorem levelSetQuotient_of_eq_zero {φ : E → ℝ} (F : E → G) {x : E} (hx : φ x = 0) :
    levelSetQuotient φ F x = (‖gradient φ x‖ ^ 2)⁻¹ • fderiv ℝ F x (gradient φ x) := by
  simp [levelSetQuotient, hx]

/-- Global factorization identity `φ x • levelSetQuotient φ F x = F x` whenever `φ x = 0`
implies `F x = 0`. -/
theorem smul_levelSetQuotient_eq {φ : E → ℝ} {F : E → G} {x : E}
    (hvan : φ x = 0 → F x = 0) :
    φ x • levelSetQuotient φ F x = F x := by
  by_cases hx : φ x = 0
  · simp [hx, hvan hx]
  · simp [levelSetQuotient_of_ne_zero F hx, smul_smul, mul_inv_cancel₀ hx]

/-- Scalar multiplication identity `φ x * levelSetQuotient φ f x = f x` when `G = ℝ`. -/
theorem mul_levelSetQuotient_eq {φ f : E → ℝ} {x : E} (hvan : φ x = 0 → f x = 0) :
    φ x * levelSetQuotient φ f x = f x :=
  smul_levelSetQuotient_eq hvan

/-- The level-set quotient of the zero function vanishes identically. -/
@[simp, grind =]
theorem levelSetQuotient_zero (φ : E → ℝ) (x : E) :
    levelSetQuotient φ (0 : E → G) x = 0 := by
  by_cases hx : φ x = 0
  · simp [hx]
  · simp [hx]

/-- The level-set quotient of `fun _ ↦ (0 : G)` vanishes identically. -/
theorem levelSetQuotient_fun_zero (φ : E → ℝ) (x : E) :
    levelSetQuotient φ (fun _ ↦ (0 : G)) x = 0 :=
  levelSetQuotient_zero φ x

/-- The level-set quotient commutes with pointwise negation. -/
@[simp, grind =]
theorem levelSetQuotient_neg (φ : E → ℝ) (F : E → G) (x : E) :
    levelSetQuotient φ (-F) x = -levelSetQuotient φ F x := by
  by_cases hx : φ x = 0
  · simp [hx, fderiv_neg]
  · simp [hx]

/-- Function-form negation rule for `levelSetQuotient`. -/
theorem levelSetQuotient_fun_neg (φ : E → ℝ) (F : E → G) (x : E) :
    levelSetQuotient φ (fun y ↦ -F y) x = -levelSetQuotient φ F x :=
  levelSetQuotient_neg φ F x

/-- Additivity of `levelSetQuotient` under differentiability on `{φ = 0}`. -/
theorem levelSetQuotient_add {φ : E → ℝ} {F₁ F₂ : E → G} {x : E}
    (hF₁ : φ x = 0 → DifferentiableAt ℝ F₁ x) (hF₂ : φ x = 0 → DifferentiableAt ℝ F₂ x) :
    levelSetQuotient φ (F₁ + F₂) x = levelSetQuotient φ F₁ x + levelSetQuotient φ F₂ x := by
  by_cases hx : φ x = 0
  · simp [hx, fderiv_add (hF₁ hx) (hF₂ hx), smul_add]
  · simp [hx, smul_add]

/-- Subtractivity of `levelSetQuotient` under differentiability on `{φ = 0}`. -/
theorem levelSetQuotient_sub {φ : E → ℝ} {F₁ F₂ : E → G} {x : E}
    (hF₁ : φ x = 0 → DifferentiableAt ℝ F₁ x) (hF₂ : φ x = 0 → DifferentiableAt ℝ F₂ x) :
    levelSetQuotient φ (F₁ - F₂) x = levelSetQuotient φ F₁ x - levelSetQuotient φ F₂ x := by
  by_cases hx : φ x = 0
  · simp [hx, fderiv_sub (hF₁ hx) (hF₂ hx), smul_sub]
  · simp [hx, smul_sub]

/-- Homogeneity of `levelSetQuotient` under constant real scalar multiplication. -/
@[simp, grind =]
theorem levelSetQuotient_smul (φ : E → ℝ) (c : ℝ) (F : E → G) (x : E) :
    levelSetQuotient φ (c • F) x = c • levelSetQuotient φ F x := by
  by_cases hx : φ x = 0
  · simp [hx, fderiv_const_smul_field, smul_comm c]
  · simp [hx, smul_comm c]

/-- Function-form constant scaling rule for `levelSetQuotient`. -/
theorem levelSetQuotient_fun_smul (φ : E → ℝ) (c : ℝ) (F : E → G) (x : E) :
    levelSetQuotient φ (fun y ↦ c • F y) x = c • levelSetQuotient φ F x :=
  levelSetQuotient_smul φ c F x

/-- Variable scalar multiplication rule for `levelSetQuotient` when `F` vanishes at zeros of `φ`. -/
theorem levelSetQuotient_smul_fun {φ ψ : E → ℝ} {F : E → G} {x : E}
    (hvan : φ x = 0 → F x = 0)
    (hψ : φ x = 0 → DifferentiableAt ℝ ψ x)
    (hF : φ x = 0 → DifferentiableAt ℝ F x) :
    levelSetQuotient φ (fun y ↦ ψ y • F y) x = ψ x • levelSetQuotient φ F x := by
  by_cases hx : φ x = 0
  · have hfd : fderiv ℝ (fun y ↦ ψ y • F y) x =
        ψ x • fderiv ℝ F x + (fderiv ℝ ψ x).smulRight (F x) :=
      ((hψ hx).hasFDerivAt.smul (hF hx).hasFDerivAt).fderiv
    simp [hx, hfd, hvan hx, smul_comm (ψ x)]
  · simp [hx, smul_comm (ψ x)]

/-- Commutation of `levelSetQuotient` with post-composition by a continuous linear map. -/
theorem levelSetQuotient_comp_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : G →L[ℝ] H) {φ : E → ℝ} {F : E → G} {x : E}
    (hF : φ x = 0 → DifferentiableAt ℝ F x) :
    levelSetQuotient φ (fun y ↦ T (F y)) x = T (levelSetQuotient φ F x) := by
  by_cases hx : φ x = 0
  · have hfd : fderiv ℝ (fun y ↦ T (F y)) x = T.comp (fderiv ℝ F x) :=
      (T.hasFDerivAt.comp x (hF hx).hasFDerivAt).fderiv
    simp [hx, hfd, map_smul]
  · simp [hx, map_smul]

/-- Local congruence: if `φ₁ =ᶠ[𝓝 x] φ₂` and `F₁ =ᶠ[𝓝 x] F₂`, then their level-set quotients
agree at `x`. -/
theorem levelSetQuotient_congr {φ₁ φ₂ : E → ℝ} {F₁ F₂ : E → G} {x : E}
    (hφ : φ₁ =ᶠ[𝓝 x] φ₂) (hF : F₁ =ᶠ[𝓝 x] F₂) :
    levelSetQuotient φ₁ F₁ x = levelSetQuotient φ₂ F₂ x := by
  have hφx : φ₁ x = φ₂ x := hφ.eq_of_nhds
  have hFx : F₁ x = F₂ x := hF.eq_of_nhds
  have hgrad : gradient φ₁ x = gradient φ₂ x := hφ.gradient_eq
  have hDF : fderiv ℝ F₁ x = fderiv ℝ F₂ x := hF.fderiv_eq
  simp only [levelSetQuotient_def, hφx, hFx, hgrad, hDF]

/-- One-dimensional specialization at a simple zero: when `E = ℝ`, `φ x = 0`, and
`deriv φ x ≠ 0`, `levelSetQuotient φ F x = (deriv φ x)⁻¹ • deriv F x`. -/
theorem levelSetQuotient_real_of_eq_zero {φ : ℝ → ℝ} (F : ℝ → G) {x : ℝ}
    (hx : φ x = 0) (hd : deriv φ x ≠ 0) :
    levelSetQuotient φ F x = (deriv φ x)⁻¹ • deriv F x := by
  have hgrad : gradient φ x = deriv φ x := gradient_eq_deriv'
  have hnorm : ‖gradient φ x‖ ^ 2 = deriv φ x ^ 2 := by
    rw [hgrad, Real.norm_eq_abs, sq_abs]
  have hfderiv : fderiv ℝ F x (gradient φ x) = deriv φ x • deriv F x := by
    rw [hgrad]
    by_cases hF : DifferentiableAt ℝ F x
    · rw [hF.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
    · simp [fderiv_zero_of_not_differentiableAt hF, deriv_zero_of_not_differentiableAt hF]
  rw [levelSetQuotient_of_eq_zero F hx, hnorm, hfderiv, smul_smul, pow_two, mul_inv,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- One-dimensional scalar specialization `ℝ → ℝ`: away from zeros of `φ`,
`levelSetQuotient φ f x = f x / φ x`, and at a simple zero `deriv f x / deriv φ x`. -/
theorem levelSetQuotient_real_eq_div {φ f : ℝ → ℝ} {x : ℝ}
    (hd : φ x = 0 → deriv φ x ≠ 0) :
    levelSetQuotient φ f x = if φ x ≠ 0 then f x / φ x else deriv f x / deriv φ x := by
  split_ifs with hx
  · rw [levelSetQuotient_of_ne_zero f hx, smul_eq_mul, div_eq_inv_mul]
  · push Not at hx
    rw [levelSetQuotient_real_of_eq_zero f hx (hd hx), smul_eq_mul, div_eq_inv_mul]

end DefinitionAndAlgebra

/-! ### 2. Zero-level product differentiation and quotient recovery -/

section ZeroProductDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At a zero `x` of `φ : E → ℝ`, the product `y ↦ φ y • g y` is Fréchet differentiable with
derivative `φ'.smulRight (g x)` whenever `φ` has derivative `φ'` at `x` and `g` is merely
continuous at `x` (no differentiability of `g` is required). -/
theorem hasFDerivAt_smul_of_eq_zero {φ : E → ℝ} {g : E → G} {φ' : E →L[ℝ] ℝ} {x : E}
    (hφ0 : φ x = 0) (hφ : HasFDerivAt φ φ' x) (hg : ContinuousAt g x) :
    HasFDerivAt (fun y ↦ φ y • g y) (φ'.smulRight (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set ε₁ : ℝ := c / (2 * (‖g x‖ + 1))
  set ε₂ : ℝ := c / (2 * (‖φ'‖ + 1))
  have hg_pos : (0 : ℝ) < ‖g x‖ + 1 := by positivity
  have hφ'_pos : (0 : ℝ) < ‖φ'‖ + 1 := by positivity
  have hε₁ : 0 < ε₁ := div_pos hc (by positivity)
  have hε₂ : 0 < ε₂ := div_pos hc (by positivity)
  have hφ_ev : ∀ᶠ y in 𝓝 x, ‖φ y - φ x - φ' (y - x)‖ ≤ ε₁ * ‖y - x‖ :=
    Asymptotics.isLittleO_iff.mp hφ.isLittleO hε₁
  have hg_ev : ∀ᶠ y in 𝓝 x, dist (g y) (g x) < min 1 ε₂ :=
    hg.tendsto (Metric.ball_mem_nhds (g x) (lt_min one_pos hε₂))
  filter_upwards [hφ_ev, hg_ev] with y hyφ hyg
  rw [dist_eq_norm] at hyg
  have hgy_sub : ‖g y - g x‖ ≤ ε₂ := (le_of_lt hyg).trans (min_le_right _ _)
  have hgy_norm : ‖g y‖ ≤ ‖g x‖ + 1 := by
    have h1 : ‖g y - g x‖ ≤ 1 := (le_of_lt hyg).trans (min_le_left _ _)
    calc ‖g y‖ = ‖(g y - g x) + g x‖ := by congr 1; abel
      _ ≤ ‖g y - g x‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ 1 + ‖g x‖ := by gcongr
      _ = ‖g x‖ + 1 := add_comm _ _
  have hsplit : φ y • g y - φ x • g x - (φ'.smulRight (g x)) (y - x) =
      (φ y - φ x - φ' (y - x)) • g y + φ' (y - x) • (g y - g x) := by
    simp only [hφ0, zero_smul, sub_zero, ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]
    abel
  calc ‖φ y • g y - φ x • g x - (φ'.smulRight (g x)) (y - x)‖
      = ‖(φ y - φ x - φ' (y - x)) • g y + φ' (y - x) • (g y - g x)‖ := congrArg norm hsplit
    _ ≤ ‖(φ y - φ x - φ' (y - x)) • g y‖ + ‖φ' (y - x) • (g y - g x)‖ := norm_add_le _ _
    _ = ‖φ y - φ x - φ' (y - x)‖ * ‖g y‖ + ‖φ' (y - x)‖ * ‖g y - g x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ (ε₁ * ‖y - x‖) * (‖g x‖ + 1) + (‖φ'‖ * ‖y - x‖) * ε₂ := by
        gcongr
        exact φ'.le_opNorm (y - x)
    _ ≤ (c / 2) * ‖y - x‖ + (c / 2) * ‖y - x‖ := by
        have h1 : ε₁ * ‖y - x‖ * (‖g x‖ + 1) = (c / 2) * ‖y - x‖ := by
          dsimp only [ε₁]
          field_simp [hg_pos.ne']
        have h2 : ‖φ'‖ * ‖y - x‖ * ε₂ ≤ (c / 2) * ‖y - x‖ := by
          have hle : ‖φ'‖ * ε₂ ≤ c / 2 := by
            dsimp only [ε₂]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg φ']
          calc ‖φ'‖ * ‖y - x‖ * ε₂ = (‖φ'‖ * ε₂) * ‖y - x‖ := by ring
            _ ≤ (c / 2) * ‖y - x‖ := by gcongr
        linarith
    _ = c * ‖y - x‖ := by ring

end ZeroProductDeriv

section QuotientRecovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `F =ᶠ[𝓝 x] fun y ↦ φ y • g y` with `g` continuous at `x`, and at zeros of `φ` we have
`DifferentiableAt ℝ φ x` and `fderiv ℝ φ x ≠ 0`, then `levelSetQuotient φ F x = g x`. -/
theorem levelSetQuotient_eq_of_eventuallyEq_smul {φ : E → ℝ} {F g : E → G} {x : E}
    (hF : F =ᶠ[𝓝 x] fun y ↦ φ y • g y) (hg : ContinuousAt g x)
    (hφ : φ x = 0 → DifferentiableAt ℝ φ x ∧ fderiv ℝ φ x ≠ 0) :
    levelSetQuotient φ F x = g x := by
  by_cases hx : φ x = 0
  · obtain ⟨hφ_diff, hφ_ne⟩ := hφ hx
    have hgrad_ne : gradient φ x ≠ 0 := by
      rwa [ne_eq, TauCeti.gradient_eq_zero_iff]
    have hnorm_ne : ‖gradient φ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad_ne)
    have hfd_prod : HasFDerivAt (fun y ↦ φ y • g y)
        ((fderiv ℝ φ x).smulRight (g x)) x :=
      hasFDerivAt_smul_of_eq_zero hx hφ_diff.hasFDerivAt hg
    have hfd_F : fderiv ℝ F x = (fderiv ℝ φ x).smulRight (g x) := by
      rw [hF.fderiv_eq, hfd_prod.fderiv]
    rw [levelSetQuotient_of_eq_zero F hx, hfd_F, ContinuousLinearMap.smulRight_apply,
      ← inner_gradient_left (𝕜 := ℝ) (f := φ), real_inner_self_eq_norm_sq, smul_smul,
      inv_mul_cancel₀ hnorm_ne, one_smul]
  · rw [levelSetQuotient_of_ne_zero F hx, hF.eq_of_nhds, smul_smul, inv_mul_cancel₀ hx, one_smul]

end QuotientRecovery

/-! ### 3. Main global `C^k` regularity theorem and compact Lipschitz corollaries -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Local `C^k` regularity at `a ∈ U` of the global level-set Hadamard quotient
`levelSetQuotient φ F`. -/
theorem contDiffAt_levelSetQuotient {U : Set E} {φ : E → ℝ} {F : E → G} {a : E} {k : ℕ∞}
    (hU : IsOpen U) (ha : a ∈ U)
    (hφ : ContDiffOn ℝ (k + 1) φ U) (hF : ContDiffOn ℝ (k + 1) F U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x ∈ U, φ x = 0 → F x = 0) :
    ContDiffAt ℝ k (levelSetQuotient φ F) a := by
  have hk_le : (k : ℕ∞ω) ≤ (k : ℕ∞ω) + 1 := le_self_add
  have hφa : ContDiffAt ℝ (k + 1) φ a := hφ.contDiffAt (hU.mem_nhds ha)
  have hFa : ContDiffAt ℝ (k + 1) F a := hF.contDiffAt (hU.mem_nhds ha)
  by_cases hφ0 : φ a = 0
  · -- Case `φ a = 0`: straighten `φ` via the complemented-kernel implicit function theorem.
    set L : E →L[ℝ] ℝ := fderiv ℝ φ a
    have hL_ne : L ≠ 0 := hgrad a ha hφ0
    have hrange : LinearMap.range (L : E →ₗ[ℝ] ℝ) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      have hv : ∃ v : E, L v ≠ 0 := by
        by_contra! hall
        exact hL_ne (ContinuousLinearMap.ext hall)
      obtain ⟨v, hv⟩ := hv
      refine ⟨(r / L v) • v, ?_⟩
      change L ((r / L v) • v) = r
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hv]
    have hker : (LinearMap.ker (L : E →ₗ[ℝ] ℝ)).ClosedComplemented :=
      L.ker_closedComplemented_of_finiteDimensional_range
    have : CompleteSpace (LinearMap.ker (L : E →ₗ[ℝ] ℝ)) := hker.isClosed.completeSpace_coe
    have hk_ne : ((k : ℕ∞ω) + 1) ≠ 0 := by simp
    have hstrict : HasStrictFDerivAt φ L a := hφa.hasStrictFDerivAt_fderiv hk_ne
    set Φ := hstrict.implicitToOpenPartialHomeomorphOfComplemented φ L hrange hker
    have hΦ_self : Φ a = (0, 0) := by
      rw [hstrict.implicitToOpenPartialHomeomorphOfComplemented_self hrange hker, hφ0]
    have hΦ_symm_self : Φ.symm (0, 0) = a := by
      have hs := hstrict.implicitToOpenPartialHomeomorphOfComplemented_symm_self hrange hker
      rwa [hφ0] at hs
    have htarget0 : ((0 : ℝ), (0 : LinearMap.ker (L : E →ₗ[ℝ] ℝ))) ∈ Φ.target := by
      have ht := hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_target hrange hker
      rwa [hφ0] at ht
    -- Choose a product ball `B = ball 0 ε ×ˢ ball 0 ε ⊆ Φ.target` whose `Φ.symm`-image lands
    -- inside `U ∩ hstrict.implicitCoordSource hrange hker`.
    have hnhds_S :
        Φ.target ∩ Φ.symm ⁻¹' (U ∩ hstrict.implicitCoordSource hrange hker) ∈
          𝓝 ((0 : ℝ), (0 : LinearMap.ker (L : E →ₗ[ℝ] ℝ))) := by
      refine Filter.inter_mem (Φ.open_target.mem_nhds htarget0) ?_
      have hopen_good : IsOpen (U ∩ hstrict.implicitCoordSource hrange hker) :=
        hU.inter (hstrict.isOpen_implicitCoordSource hrange hker)
      have ha_good : a ∈ U ∩ hstrict.implicitCoordSource hrange hker :=
        ⟨ha, hstrict.mem_implicitCoordSource hrange hker⟩
      exact (Φ.continuousAt_symm htarget0).preimage_mem_nhds
        (hopen_good.mem_nhds (by simpa [hΦ_symm_self] using ha_good))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds_S
    set B : Set (ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ)) := ball (0 : ℝ) ε ×ˢ ball 0 ε
    have hB_open : IsOpen B := isOpen_ball.prod isOpen_ball
    have hB_sub : ∀ p ∈ B, p ∈ Φ.target ∧ Φ.symm p ∈ U ∧
        Φ.symm p ∈ hstrict.implicitCoordSource hrange hker := by
      intro p hp
      change p ∈ ball (0 : ℝ) ε ×ˢ ball (0 : LinearMap.ker (L : E →ₗ[ℝ] ℝ)) ε at hp
      rw [ball_prod_same] at hp
      have hpS := hball hp
      exact ⟨hpS.1, hpS.2.1, hpS.2.2⟩
    -- Smoothness of `G_map = F ∘ Φ.symm` on `B`, vanishing along `{0} × ball 0 ε`.
    have hΦsymm_cd : ContDiffOn ℝ (k + 1) Φ.symm B := by
      intro p hp
      obtain ⟨hpt, hpU, hpc⟩ := hB_sub p hp
      exact (hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem
        hrange hker hpt hpc (hφ.contDiffAt (hU.mem_nhds hpU))).contDiffWithinAt
    set G_map : ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ) → G := fun p ↦ F (Φ.symm p)
    have hG_cd : ContDiffOn ℝ (k + 1) G_map B :=
      hF.comp hΦsymm_cd fun p hp ↦ (hB_sub p hp).2.1
    have hG_zero : ∀ w ∈ ball (0 : LinearMap.ker (L : E →ₗ[ℝ] ℝ)) ε, G_map (0, w) = 0 := by
      intro w hw
      have h0w : ((0 : ℝ), w) ∈ B := ⟨mem_ball_self hε, hw⟩
      obtain ⟨hpt, hpU, _⟩ := hB_sub (0, w) h0w
      have hφ_eq0 : φ (Φ.symm (0, w)) = 0 := by
        have hfst := hstrict.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker
          (Φ.symm (0, w))
        have hright := congrArg Prod.fst (Φ.right_inv hpt)
        exact hfst.symm.trans hright
      exact hvan _ hpU hφ_eq0
    -- Define the averaged normal derivative `Q(s, w) = ∫ t in 0..1, D G_map (t * s, w) (1, 0)`.
    set v₀ : ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ) := (1, 0)
    set D_G : ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ) → G := fun p ↦ fderiv ℝ G_map p v₀
    have hD_G_cd : ContDiffOn ℝ k D_G B := by
      have hfd : ContDiffOn ℝ k (fderiv ℝ G_map) B := hG_cd.fderiv_of_isOpen hB_open le_rfl
      exact hfd.clm_apply contDiffOn_const
    set Q : ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ) → G :=
      fun p ↦ ∫ t in (0 : ℝ)..1, D_G (t * p.1, p.2)
    have hQ_cd : ContDiffOn ℝ k Q B := by
      let ψ : (ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ)) × ℝ → ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ) :=
        fun q ↦ (q.2 * q.1.1, q.1.2)
      have hψ_cd : ContDiff ℝ ∞ ψ := by
        refine (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
          (contDiff_snd.comp contDiff_fst)
      set W : Set ((ℝ × LinearMap.ker (L : E →ₗ[ℝ] ℝ)) × ℝ) := ψ ⁻¹' B
      have hW_open : IsOpen W := hB_open.preimage hψ_cd.continuous
      have hInt_cd : ContDiffOn ℝ k (D_G ∘ ψ) W :=
        hD_G_cd.comp (hψ_cd.of_le (mod_cast le_top)).contDiffOn fun _ hq ↦ hq
      have hBW : ∀ p ∈ B, ∀ t : I, (p, (t : ℝ)) ∈ W := by
        intro p hp t
        change p ∈ ball (0 : ℝ) ε ×ˢ ball (0 : LinearMap.ker (L : E →ₗ[ℝ] ℝ)) ε at hp
        rw [mem_prod, mem_ball_zero_iff] at hp
        refine ⟨?_, hp.2⟩
        rw [mem_ball_zero_iff]
        calc ‖(t : ℝ) * p.1‖ = |(t : ℝ)| * ‖p.1‖ := by rw [norm_mul, Real.norm_eq_abs]
          _ ≤ 1 * ‖p.1‖ := by gcongr; rw [abs_of_nonneg t.property.1]; exact t.property.2
          _ < ε := by simpa using hp.1
      have hreg := TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (μ := (volume : Measure I)) (g := fun _ : I ↦ (1 : ℝ)) (integrable_const 1)
        continuous_subtypeVal hW_open hInt_cd hBW
      refine hreg.congr fun p _ ↦ ?_
      change Q p = ∫ y : I, (1 : ℝ) • D_G ((y : ℝ) * p.1, p.2)
      simp only [one_smul]
      exact TauCeti.intervalIntegral_eq_integral_unitInterval (fun t ↦ D_G (t * p.1, p.2))
    -- Fundamental theorem of calculus along `t ↦ G_map (t * s, w)` gives
    -- `G_map (s, w) = s • Q(s, w)`.
    have hG_eq_smul_Q : ∀ p ∈ B, G_map p = p.1 • Q p := by
      intro p hp
      have hp_mem : p.1 ∈ ball (0 : ℝ) ε ∧ p.2 ∈ ball (0 : LinearMap.ker (L : E →ₗ[ℝ] ℝ)) ε :=
        hp
      have hline : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t * p.1, p.2) ∈ B := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        refine ⟨?_, hp_mem.2⟩
        rw [mem_ball_zero_iff]
        have hp1 : ‖p.1‖ < ε := mem_ball_zero_iff.mp hp_mem.1
        calc ‖t * p.1‖ = |t| * ‖p.1‖ := by rw [norm_mul, Real.norm_eq_abs]
          _ ≤ 1 * ‖p.1‖ := by gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
          _ < ε := by simpa using hp1
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ G_map (s * p.1, p.2)) (p.1 • D_G (t * p.1, p.2)) t := by
        intro t ht
        have hG_at : ContDiffAt ℝ (k + 1) G_map (t * p.1, p.2) :=
          hG_cd.contDiffAt (hB_open.mem_nhds (hline t ht))
        have hG_fderiv : HasFDerivAt G_map (fderiv ℝ G_map (t * p.1, p.2)) (t * p.1, p.2) :=
          (hG_at.differentiableAt hk_ne).hasFDerivAt
        have hγ : HasDerivAt (fun s : ℝ ↦ (s * p.1, p.2)) (p.1 • v₀) t := by
          have hsmul := ((hasDerivAt_id t).smul_const (p.1 • v₀)).add_const
            ((0 : ℝ), p.2)
          convert hsmul using 1
          · ext s <;> simp [v₀]
          · simp
        have hcomp := hG_fderiv.comp_hasDerivAt t hγ
        change HasDerivAt (fun s : ℝ ↦ G_map (s * p.1, p.2))
          (fderiv ℝ G_map (t * p.1, p.2) (p.1 • v₀)) t at hcomp
        simpa only [D_G, map_smul] using hcomp
      have hint : IntervalIntegrable (fun t : ℝ ↦ p.1 • D_G (t * p.1, p.2)) volume 0 1 := by
        apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        refine ContinuousOn.const_smul ?_ p.1
        exact hD_G_cd.continuousOn.comp
          ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn
          fun t ht ↦ hline t (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [intervalIntegral.integral_smul] at hftc
      have h0 : G_map (0 * p.1, p.2) = 0 := by simpa using hG_zero p.2 hp_mem.2
      change p.1 • Q p = G_map (1 * p.1, p.2) - G_map (0 * p.1, p.2) at hftc
      rw [one_mul, h0, sub_zero] at hftc
      exact hftc.symm
    -- Pull back along `Φ`: on the open neighborhood `W₀ = Φ.source ∩ Φ ⁻¹' B ⊆ U` of `a`,
    -- `F x = φ x • Q (Φ x)`, and `Q ∘ Φ` equals `levelSetQuotient φ F` on `W₀`.
    set W₀ : Set E := Φ.source ∩ Φ ⁻¹' B
    have hW₀_open : IsOpen W₀ := Φ.isOpen_inter_preimage hB_open
    have ha_W₀ : a ∈ W₀ := by
      refine ⟨hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker, ?_⟩
      change Φ a ∈ B
      rw [hΦ_self]
      exact ⟨mem_ball_self hε, mem_ball_self hε⟩
    have hW₀_sub_U : W₀ ⊆ U := by
      intro x hx
      have hsymm := (hB_sub (Φ x) hx.2).2.1
      rwa [Φ.left_inv hx.1] at hsymm
    have hQΦ_cd : ∀ x ∈ W₀, ContDiffAt ℝ k (fun y ↦ Q (Φ y)) x := by
      intro x hx
      have hx_U : x ∈ U := hW₀_sub_U hx
      have hQ_at : ContDiffAt ℝ k Q (Φ x) := hQ_cd.contDiffAt (hB_open.mem_nhds hx.2)
      have hΦ_at : ContDiffAt ℝ k Φ x :=
        (hstrict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented
          (hφ.contDiffAt (hU.mem_nhds hx_U)) hrange hker).of_le hk_le
      exact hQ_at.comp x hΦ_at
    have heq_on_W₀ : ∀ x ∈ W₀, levelSetQuotient φ F x = Q (Φ x) := by
      intro x hx
      have hx_U : x ∈ U := hW₀_sub_U hx
      have hF_ev : F =ᶠ[𝓝 x] fun y ↦ φ y • Q (Φ y) := by
        filter_upwards [hW₀_open.mem_nhds hx] with y hy
        have h1 : F y = G_map (Φ y) := by dsimp only [G_map]; rw [Φ.left_inv hy.1]
        have h2 := hG_eq_smul_Q (Φ y) hy.2
        have h3 : (Φ y).1 = φ y :=
          hstrict.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker y
        rw [h1, h2, h3]
      refine levelSetQuotient_eq_of_eventuallyEq_smul hF_ev (hQΦ_cd x hx).continuousAt ?_
      intro hφx
      have hφx_at : ContDiffAt ℝ (k + 1) φ x := hφ.contDiffAt (hU.mem_nhds hx_U)
      exact ⟨hφx_at.differentiableAt hk_ne, hgrad x hx_U hφx⟩
    have hcong : levelSetQuotient φ F =ᶠ[𝓝 a] fun y ↦ Q (Φ y) :=
      eventually_of_mem (hW₀_open.mem_nhds ha_W₀) heq_on_W₀
    exact (hQΦ_cd a ha_W₀).congr_of_eventuallyEq hcong
  · -- Case `φ a ≠ 0`: near `a`, `levelSetQuotient φ F` agrees with `(φ x)⁻¹ • F x`.
    have hne_ev : ∀ᶠ x in 𝓝 a, φ x ≠ 0 := hφa.continuousAt.eventually_ne hφ0
    have hcong : levelSetQuotient φ F =ᶠ[𝓝 a] fun x ↦ (φ x)⁻¹ • F x :=
      hne_ev.mono fun x hx ↦ levelSetQuotient_of_ne_zero F hx
    exact (((hφa.inv hφ0).smul hFa).of_le hk_le).congr_of_eventuallyEq hcong

/-- **Global level-set Hadamard quotient theorem.**
If `U ⊆ E` is open, `φ : E → ℝ` and `F : E → G` are `C^{k+1}` on `U` (`k : ℕ∞`),
`fderiv ℝ φ x ≠ 0` at every zero of `φ` in `U`, and `F` vanishes at every zero of `φ` in `U`,
then `levelSetQuotient φ F` is `C^k` on `U`. -/
theorem contDiffOn_levelSetQuotient {U : Set E} {φ : E → ℝ} {F : E → G} {k : ℕ∞}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ (k + 1) φ U) (hF : ContDiffOn ℝ (k + 1) F U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x ∈ U, φ x = 0 → F x = 0) :
    ContDiffOn ℝ k (levelSetQuotient φ F) U :=
  hU.contDiffOn_iff.mpr fun _ ha ↦ contDiffAt_levelSetQuotient hU ha hφ hF hgrad hvan

/-- Continuity (`k = 0`) specialization of `contDiffOn_levelSetQuotient`. -/
theorem continuousOn_levelSetQuotient {U : Set E} {φ : E → ℝ} {F : E → G}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (hF : ContDiffOn ℝ 1 F U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x ∈ U, φ x = 0 → F x = 0) :
    ContinuousOn (levelSetQuotient φ F) U :=
  (contDiffOn_levelSetQuotient (k := 0) hU hφ hF hgrad hvan).continuousOn

/-- Global (`U = Set.univ`) specialization of `contDiffOn_levelSetQuotient`. -/
theorem contDiff_levelSetQuotient {φ : E → ℝ} {F : E → G} {k : ℕ∞}
    (hφ : ContDiff ℝ (k + 1) φ) (hF : ContDiff ℝ (k + 1) F)
    (hgrad : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x, φ x = 0 → F x = 0) :
    ContDiff ℝ k (levelSetQuotient φ F) :=
  contDiffOn_univ.mp <|
    contDiffOn_levelSetQuotient isOpen_univ hφ.contDiffOn hF.contDiffOn
      (fun x _ ↦ hgrad x) (fun x _ ↦ hvan x)

/-- If `φ` and `F` are `C^2` on an open set `U` and `φ` has nonvanishing derivative along its
zero set where `F` vanishes, then `levelSetQuotient φ F` is locally Lipschitz on `U`. -/
theorem locallyLipschitzOn_levelSetQuotient {U : Set E} {φ : E → ℝ} {F : E → G}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hF : ContDiffOn ℝ 2 F U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x ∈ U, φ x = 0 → F x = 0) :
    LocallyLipschitzOn U (levelSetQuotient φ F) := by
  have hcd : ContDiffOn ℝ 1 (levelSetQuotient φ F) U :=
    contDiffOn_levelSetQuotient (k := 1) hU hφ hF hgrad hvan
  intro x hx
  obtain ⟨L, t, ht, hLt⟩ := (hcd.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨L, t, nhdsWithin_le_nhds ht, hLt⟩

/-- **Compact Lipschitz corollary.** Under `C^2` regularity of `φ` and `F` on an open set `U`,
the level-set quotient `levelSetQuotient φ F` is Lipschitz on every compact subset `K ⊆ U`. -/
theorem exists_lipschitzOnWith_levelSetQuotient {U K : Set E} {φ : E → ℝ} {F : E → G}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hF : ContDiffOn ℝ 2 F U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x ∈ U, φ x = 0 → F x = 0) :
    ∃ L : ℝ≥0, LipschitzOnWith L (levelSetQuotient φ F) K :=
  ((locallyLipschitzOn_levelSetQuotient hU hφ hF hgrad hvan).mono
    hKU).exists_lipschitzOnWith_of_compact hK

/-- **Compact Lipschitz norm inequality.** Under `C^2` regularity of `φ` and `F` on an open set
`U`, on any compact subset `K ⊆ U` there exists `C ≥ 0` such that
`‖levelSetQuotient φ F x - levelSetQuotient φ F y‖ ≤ C * ‖x - y‖` for all `x, y ∈ K`. -/
theorem exists_norm_levelSetQuotient_sub_le {U K : Set E} {φ : E → ℝ} {F : E → G}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hF : ContDiffOn ℝ 2 F U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x ∈ U, φ x = 0 → F x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖levelSetQuotient φ F x - levelSetQuotient φ F y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_levelSetQuotient hU hK hKU hφ hF hgrad hvan
  refine ⟨L, L.coe_nonneg, fun x hx y hy ↦ ?_⟩
  simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy

/-- **Compact uniform norm bound.** Under `C^1` regularity of `φ` and `F` on an open set `U`,
`levelSetQuotient φ F` is bounded in norm on every compact subset `K ⊆ U`. -/
theorem exists_norm_le_levelSetQuotient {U K : Set E} {φ : E → ℝ} {F : E → G}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (hF : ContDiffOn ℝ 1 F U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hvan : ∀ x ∈ U, φ x = 0 → F x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖levelSetQuotient φ F x‖ ≤ C := by
  have hcont : ContinuousOn (levelSetQuotient φ F) K :=
    (continuousOn_levelSetQuotient hU hφ hF hgrad hvan).mono hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨max C 0, le_max_right C 0, fun x hx ↦ (hC x hx).trans (le_max_left C 0)⟩

end Regularity

/-! ### 4. Concrete non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private lemma not_continuousAt_zero_of_eq_inv {q : ℝ → ℝ} (hq : ∀ x : ℝ, 0 < x → q x = x⁻¹) :
    ¬ ContinuousAt q 0 := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set x : ℝ := min (δ / 2) (1 / (|q 0| + 2))
  have hx_pos : 0 < x := lt_min (half_pos hδ) (by positivity)
  have hx_lt_δ : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hx_le : x ≤ 1 / (|q 0| + 2) := min_le_right _ _
  have hinv_ge : |q 0| + 2 ≤ x⁻¹ := by
    rw [← one_div]
    refine (le_div_iff₀ hx_pos).mpr ?_
    exact (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans_eq
      (mul_one_div_cancel (by positivity))
  have hdist_lt : |x⁻¹ - q 0| < 1 := by
    simpa only [hq x hx_pos, Real.dist_eq] using hball hx_lt_δ
  have htri : x⁻¹ - |q 0| ≤ |x⁻¹ - q 0| := by
    have h1 : x⁻¹ = (x⁻¹ - q 0) + q 0 := by ring
    have h2 := norm_add_le (x⁻¹ - q 0) (q 0)
    rw [← h1, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
      at h2
    linarith
  linarith

private lemma unitCircle_fderiv_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    fderiv ℝ (fun y ↦ ‖y‖ ^ 2 - 1) x ≠ 0 := by
  have hgx : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1) x = (2 : ℝ) • x := by
    have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1) ((2 : ℝ) • x) x := by
      simpa using
        ((TauCeti.hasGradientAt_norm_sq_sub
          (0 : EuclideanSpace ℝ (Fin 2)) x).hasFDerivAt.sub_const 1).hasGradientAt
    exact h0.gradient
  rw [ne_eq, ← TauCeti.gradient_eq_zero_iff, hgx]
  exact smul_ne_zero two_ne_zero hx

/-- **Non-vacuity witness on the planar unit circle (scalar codomain).**
On `E = EuclideanSpace ℝ (Fin 2)` and `U = {x | x ≠ 0}`, `φ(x) = ‖x‖^2 - 1` and
`F(x) = (‖x‖^2 - 1) * (x₀ + x₁)` satisfy all hypotheses of `contDiffOn_levelSetQuotient`, have
a nonempty zero locus inside `U`, yield a `C^∞` quotient on `U` equal everywhere on `U` to
`x₀ + x₁`, and factor `F = φ * levelSetQuotient φ F` globally. -/
theorem exists_unitCircle_levelSetQuotient_witness :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) * (x 0 + x 1)
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x ≠ 0}
    IsOpen U ∧
      (∃ x ∈ U, φ x = 0) ∧
      ContDiffOn ℝ ∞ φ U ∧
      ContDiffOn ℝ ∞ F U ∧
      (∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0) ∧
      (∀ x ∈ U, φ x = 0 → F x = 0) ∧
      ContDiffOn ℝ ∞ (levelSetQuotient φ F) U ∧
      (∀ x, φ x * levelSetQuotient φ F x = F x) ∧
      (∀ x ∈ U, levelSetQuotient φ F x = x 0 + x 1) := by
  dsimp only
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + x 1
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) * (x 0 + x 1)
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x ≠ 0}
  have hU : IsOpen U := isOpen_ne
  have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_norm_sq ℝ).sub contDiff_const
  have hg_cd : ContDiff ℝ ∞ g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.add
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hF_cd : ContDiff ℝ ∞ F := hφ_cd.mul hg_cd
  have hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0 := fun x hx _ ↦ unitCircle_fderiv_ne_zero hx
  have hvan : ∀ x ∈ U, φ x = 0 → F x = 0 := by
    intro x _ hx
    change φ x * g x = 0
    rw [hx, zero_mul]
  have hne : ∃ x ∈ U, φ x = 0 := by
    refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0
    · simp [φ, EuclideanSpace.real_norm_sq_eq]
  have hq_cd : ContDiffOn ℝ ∞ (levelSetQuotient φ F) U :=
    contDiffOn_levelSetQuotient hU hφ_cd.contDiffOn hF_cd.contDiffOn hgrad hvan
  have hfac : ∀ x, φ x * levelSetQuotient φ F x = F x := by
    intro x
    exact mul_levelSetQuotient_eq fun hx ↦ by change φ x * g x = 0; rw [hx, zero_mul]
  have heq : ∀ x ∈ U, levelSetQuotient φ F x = g x := by
    intro x hx
    refine levelSetQuotient_eq_of_eventuallyEq_smul (Filter.Eventually.of_forall fun _ ↦ rfl)
      hg_cd.continuous.continuousAt fun hφx ↦
        ⟨hφ_cd.differentiable (by simp) x, hgrad x hx hφx⟩
  exact ⟨hU, hne, hφ_cd.contDiffOn, hF_cd.contDiffOn, hgrad, hvan, hq_cd, hfac, heq⟩

/-- **Non-vacuity witness on the planar unit circle (vector codomain).**
On `E = EuclideanSpace ℝ (Fin 2)` and `U = {x | x ≠ 0}`, the vector-valued map
`F(x) = (‖x‖^2 - 1) • x` has `C^∞` quotient `levelSetQuotient φ F x = x` on `U`. -/
theorem exists_unitCircle_vec_levelSetQuotient_witness :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (‖x‖ ^ 2 - 1) • x
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x ≠ 0}
    ContDiffOn ℝ ∞ (levelSetQuotient φ F) U ∧
      (∀ x, φ x • levelSetQuotient φ F x = F x) ∧
      (∀ x ∈ U, levelSetQuotient φ F x = x) := by
  dsimp only
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (‖x‖ ^ 2 - 1) • x
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x ≠ 0}
  have hU : IsOpen U := isOpen_ne
  have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_norm_sq ℝ).sub contDiff_const
  have hF_cd : ContDiff ℝ ∞ F := hφ_cd.smul contDiff_id
  have hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0 := fun x hx _ ↦ unitCircle_fderiv_ne_zero hx
  have hvan : ∀ x ∈ U, φ x = 0 → F x = 0 := by
    intro x _ hx
    change φ x • x = 0
    rw [hx, zero_smul]
  have hq_cd : ContDiffOn ℝ ∞ (levelSetQuotient φ F) U :=
    contDiffOn_levelSetQuotient hU hφ_cd.contDiffOn hF_cd.contDiffOn hgrad hvan
  have hfac : ∀ x, φ x • levelSetQuotient φ F x = F x := fun x ↦
    smul_levelSetQuotient_eq fun hx ↦ by change φ x • x = 0; rw [hx, zero_smul]
  have heq : ∀ x ∈ U, levelSetQuotient φ F x = x := by
    intro x hx
    refine levelSetQuotient_eq_of_eventuallyEq_smul (Filter.Eventually.of_forall fun _ ↦ rfl)
      continuous_id.continuousAt fun hφx ↦ ⟨hφ_cd.differentiable (by simp) x, hgrad x hx hφx⟩
  exact ⟨hq_cd, hfac, heq⟩

/-- **Sharpness counterexample for nonvanishing derivative (`fderiv φ x ≠ 0`).**
On `ℝ`, `φ(x) = x^2` and `F(x) = x` are globally `C^∞` and satisfy `φ(x) = 0 → F(x) = 0`, yet
`levelSetQuotient φ F` equals `x⁻¹` for `x ≠ 0` and fails to be continuous at `0`. -/
theorem not_continuousAt_levelSetQuotient_sq_zero :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let F : ℝ → ℝ := fun x ↦ x
    ContDiffOn ℝ ⊤ φ Set.univ ∧
      ContDiffOn ℝ ⊤ F Set.univ ∧
      (∀ x, φ x = 0 → F x = 0) ∧
      ¬ ContinuousAt (levelSetQuotient φ F) 0 := by
  dsimp only
  set φ : ℝ → ℝ := fun x ↦ x ^ 2
  set F : ℝ → ℝ := fun x ↦ x
  refine ⟨(contDiff_id.pow 2).contDiffOn, contDiff_id.contDiffOn, fun _ hx ↦ sq_eq_zero_iff.mp hx,
    not_continuousAt_zero_of_eq_inv fun x hx_pos ↦ ?_⟩
  have hφx : φ x ≠ 0 := pow_ne_zero 2 hx_pos.ne'
  rw [levelSetQuotient_of_ne_zero F hφx, smul_eq_mul]
  change (x ^ 2)⁻¹ * x = x⁻¹
  field_simp [hx_pos.ne']

/-- **Sharpness counterexample for vanishing along `{φ = 0}`.**
On `ℝ`, `φ(x) = x` and `F(x) = 1` are globally `C^∞` and satisfy `fderiv ℝ φ x ≠ 0`, yet
`levelSetQuotient φ F` equals `x⁻¹` for `x ≠ 0` and fails to be continuous at `0`. -/
theorem not_continuousAt_levelSetQuotient_nonvanishing_zero :
    let φ : ℝ → ℝ := fun x ↦ x
    let F : ℝ → ℝ := fun _ ↦ 1
    ContDiffOn ℝ ⊤ φ Set.univ ∧
      ContDiffOn ℝ ⊤ F Set.univ ∧
      (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) ∧
      ¬ ContinuousAt (levelSetQuotient φ F) 0 := by
  dsimp only
  set φ : ℝ → ℝ := fun x ↦ x
  set F : ℝ → ℝ := fun _ ↦ 1
  refine ⟨contDiff_id.contDiffOn, contDiff_const.contDiffOn, ?_,
    not_continuousAt_zero_of_eq_inv fun x hx_pos ↦ ?_⟩
  · intro x _ h0
    have h1 := DFunLike.congr_fun h0 1
    simp [φ] at h1
  · have hφx : φ x ≠ 0 := hx_pos.ne'
    rw [levelSetQuotient_of_ne_zero F hφx, smul_eq_mul]
    change x⁻¹ * 1 = x⁻¹
    rw [mul_one]

end Witnesses

end Analysis
