/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Quadratic Upper Smoothness and Composite Gradient Error Inequalities

Coordinate-free foundations on real inner product spaces `E` for smooth functions modeled via
the quadratic upper bound and deterministic gradient oracles combining relative and absolute
errors:

- `PaperLib.Optimization.HasQuadSmooth`: strict positivity `0 < L`, global Fréchet differentiability
  `HasFDerivAt f (innerSL ℝ (g x)) x`, and `f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2`,
  bridged to `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, `StrongConvexOn`, and
  Hilbert-space `gradient f`.
- `PaperLib.Optimization.IsCompositeGradError`: relative–absolute gradient error
  `0 ≤ α ∧ α < 1 ∧ 0 ≤ δ ∧ ∀ x, ‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ`, with monotonicity,
  purely relative (`δ = 0`) and purely absolute (`α = 0`) specializations, and constructive
  vector-field decomposition `PaperLib.Optimization.exists_compositeGradError_decomp`.
- Composite-error pairing and norm inequalities and one-step inexact gradient descent
  `PaperLib.Optimization.quadSmooth_inexact_step_le`.
- Boundary sharpness result `PaperLib.Optimization.not_isCompositeGradError_zero_oracle`.

## Main definitions

- `PaperLib.Optimization.HasQuadSmooth`: global quadratic `L`-smoothness (`0 < L`) of `(f, g)`.
- `PaperLib.Optimization.IsCompositeGradError`: composite relative–absolute deterministic gradient
  error condition `‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ` (`0 ≤ α < 1`, `0 ≤ δ`).

## Main results

- `PaperLib.Optimization.hasQuadSmooth_def`, `PaperLib.Optimization.hasQuadSmooth_iff`,
  `PaperLib.Optimization.HasQuadSmooth.of_hasLipschitzGrad`,
  `PaperLib.Optimization.HasQuadSmooth.mono`,
  `PaperLib.Optimization.HasQuadSmooth.grad_eq_zero_of_isMin`,
  `PaperLib.Optimization.HasQuadSmooth.sub_le_half_mul_norm_sub_sq_of_isMin`,
  `PaperLib.Optimization.HasQuadSmooth.le_of_isPolyakLojasiewicz`,
  `PaperLib.Optimization.HasQuadSmooth.le_of_strongConvexOn`,
  `PaperLib.Optimization.hasQuadSmooth_gradient_iff`.
- `PaperLib.Optimization.isCompositeGradError_def`,
  `PaperLib.Optimization.isCompositeGradError_iff`,
  `PaperLib.Optimization.IsCompositeGradError.mono`,
  `PaperLib.Optimization.isCompositeGradError_relative_iff`,
  `PaperLib.Optimization.isCompositeGradError_absolute_iff`,
  `PaperLib.Optimization.exists_compositeGradError_decomp`.
- `PaperLib.Optimization.inner_le_half_fenchel`, `PaperLib.Optimization.sub_sq_ge_half_sq_sub_sq`,
  `PaperLib.Optimization.norm_inexact_sub_ge`, `PaperLib.Optimization.norm_inexact_le`,
  `PaperLib.Optimization.norm_grad_sub_le_inexact`,
  `PaperLib.Optimization.norm_grad_le_inexact_add`,
  `PaperLib.Optimization.norm_inexact_sq_ge`, `PaperLib.Optimization.norm_inexact_sq_le`,
  `PaperLib.Optimization.norm_grad_sq_ge_inexact`, `PaperLib.Optimization.norm_grad_sq_le_inexact`,
  `PaperLib.Optimization.norm_inexact_sub_grad_le_inexact`,
  `PaperLib.Optimization.inner_grad_inexact_ge`,
  `PaperLib.Optimization.quadSmooth_inexact_step_le_of_nonneg`,
  `PaperLib.Optimization.quadSmooth_inexact_step_le`.
- `PaperLib.Optimization.not_isCompositeGradError_zero_oracle`.

## References

- Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018.
  DOI: `10.1007/978-3-319-91578-4`
- Amir Beck, *First-Order Methods in Optimization*, Society for Industrial and Applied Mathematics,
  2017. DOI: `10.1137/1.9781611974997`
- Olivier Devolder, François Glineur, and Yurii Nesterov, *First-order methods of smooth convex
  optimization with inexact oracle*, Mathematical Programming (2014).
  DOI: `10.1007/s10107-013-0677-5`
- Mark Schmidt, Nicolas Le Roux, and Francis Bach, *Convergence Rates of Inexact Proximal-Gradient
  Methods for Convex Optimization*, Advances in Neural Information Processing Systems 24 (2011).
* Artem Vasin, Alexander Tyurin, Alexander Gasnikov, *Adaptive First-Order Methods with
  Composite Gradient Error*, arXiv:2610.24863 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set TauCeti
open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

section SmoothnessAndError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Quadratic upper smoothness -/

/-- Quadratic `L`-smoothness (`0 < L`) of `(f, g)` on a real inner product space `E`:
`f` has Fréchet derivative `innerSL ℝ (g x)` everywhere and satisfies the global quadratic upper
model `f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2`. -/
def HasQuadSmooth (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 < L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖x - y‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.HasQuadSmooth`. -/
theorem hasQuadSmooth_def (L : ℝ) (f : E → ℝ) (g : E → E) :
    HasQuadSmooth L f g =
      (0 < L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖x - y‖ ^ 2) := by
  rfl

/-- Equivalence characterization of `PaperLib.Optimization.HasQuadSmooth`. -/
theorem hasQuadSmooth_iff {L : ℝ} {f : E → ℝ} {g : E → E} :
    HasQuadSmooth L f g ↔
      0 < L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖x - y‖ ^ 2 := by
  rfl

namespace HasQuadSmooth

/-- Positivity `0 < L` extracted from `HasQuadSmooth`. -/
theorem lip_pos {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasQuadSmooth L f g) : 0 < L := h.1

/-- Fréchet differentiability with inner-product derivative `innerSL ℝ (g x)`. -/
theorem hasFDerivAt {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasQuadSmooth L f g) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.1 x

/-- Everywhere differentiability of `f` under `HasQuadSmooth`. -/
theorem differentiable {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasQuadSmooth L f g) :
    Differentiable ℝ f := fun x ↦ (h.hasFDerivAt x).differentiableAt

/-- Quadratic upper bound `f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖x - y‖ ^ 2`. -/
theorem apply_le {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasQuadSmooth L f g) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖x - y‖ ^ 2 := h.2.2 x y

/-- Every `L`-Lipschitz-gradient pair with `0 < L` satisfies `HasQuadSmooth L f g`. -/
theorem of_hasLipschitzGrad {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) : HasQuadSmooth L f g :=
  ⟨hL, h.hasFDerivAt, fun x y ↦ by
    simpa only [norm_sub_rev x y] using h.apply_le_add_inner_add_div_norm_sq x y⟩

/-- Monotonicity of `HasQuadSmooth` in the smoothness parameter `L ≤ L'`. -/
theorem mono {L L' : ℝ} {f : E → ℝ} {g : E → E} (h : HasQuadSmooth L f g) (hLL' : L ≤ L') :
    HasQuadSmooth L' f g :=
  ⟨h.lip_pos.trans_le hLL', h.hasFDerivAt, fun x y ↦ by
    have hle := h.apply_le x y
    have hsq : L / 2 * ‖x - y‖ ^ 2 ≤ L' / 2 * ‖x - y‖ ^ 2 := by
      gcongr
    linarith⟩

/-- Fermat stationarity `g xStar = 0` at any global minimizer `xStar` of a `HasQuadSmooth`
function `f`. -/
theorem grad_eq_zero_of_isMin {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasQuadSmooth L f g)
    {xStar : E} (hmin : IsMinOn f univ xStar) : g xStar = 0 := by
  have hloc : IsLocalMin f xStar :=
    Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (h.hasFDerivAt xStar)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- Suboptimality growth bound `f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2` at any global
minimizer `xStar` of a `HasQuadSmooth` function `f`. -/
theorem sub_le_half_mul_norm_sub_sq_of_isMin {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasQuadSmooth L f g) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2 := by
  have hle := h.apply_le xStar x
  rw [h.grad_eq_zero_of_isMin hmin, inner_zero_left, add_zero, norm_sub_rev] at hle
  linarith

/-- Under `HasQuadSmooth L f g` and `IsPolyakLojasiewicz μ fStar f g`, either `f` is identically
equal to `fStar` or `μ ≤ L`. -/
theorem le_of_isPolyakLojasiewicz {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasQuadSmooth L f g) (hpl : IsPolyakLojasiewicz μ fStar f g) :
    (∀ x : E, f x = fStar) ∨ μ ≤ L := by
  by_cases hconst : ∀ x : E, f x = fStar
  · exact Or.inl hconst
  · right
    push Not at hconst
    obtain ⟨x₀, hx₀⟩ := hconst
    have hfx₀ : fStar < f x₀ := lt_of_le_of_ne (hpl.le_apply x₀) (Ne.symm hx₀)
    have hgnz : 0 < ‖g x₀‖ ^ 2 :=
      lt_of_lt_of_le (mul_pos (mul_pos two_pos hpl.pos) (sub_pos.mpr hfx₀))
        (hpl.two_mul_sub_le_norm_sq x₀)
    have hstep := hs.apply_le x₀ (x₀ - L⁻¹ • g x₀)
    have hdiff : x₀ - (x₀ - L⁻¹ • g x₀) = L⁻¹ • g x₀ := by abel
    have hdiff' : (x₀ - L⁻¹ • g x₀) - x₀ = -(L⁻¹ • g x₀) := by abel
    rw [hdiff', inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.lip_pos.le), mul_pow] at hstep
    have hLne : L ≠ 0 := hs.lip_pos.ne'
    have hlow : fStar ≤ f (x₀ - L⁻¹ • g x₀) := hpl.le_apply _
    have hpl0 := hpl.two_mul_sub_le_norm_sq x₀
    have halg : -(L⁻¹ * ‖g x₀‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖g x₀‖ ^ 2) =
        -(1 / (2 * L) * ‖g x₀‖ ^ 2) := by
      field_simp
      ring
    have hcomb : 1 / (2 * L) * ‖g x₀‖ ^ 2 ≤ 1 / (2 * μ) * ‖g x₀‖ ^ 2 := by
      have h1 : 1 / (2 * L) * ‖g x₀‖ ^ 2 ≤ f x₀ - fStar := by linarith
      have h2 : f x₀ - fStar ≤ 1 / (2 * μ) * ‖g x₀‖ ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos two_pos hpl.pos)]
        linarith
      exact h1.trans h2
    have hdiv : 1 / (2 * L) ≤ 1 / (2 * μ) := by nlinarith
    rw [one_div_le_one_div (mul_pos two_pos hs.lip_pos) (mul_pos two_pos hpl.pos)] at hdiv
    linarith

/-- On any nontrivial real inner product space, `μ`-strong convexity and quadratic `L`-smoothness
imply `μ ≤ L`. -/
theorem le_of_strongConvexOn [Nontrivial E] {L μ : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasQuadSmooth L f g) (hconv : StrongConvexOn univ μ f) : μ ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hs.hasFDerivAt 0) v
  have hupp := hs.apply_le 0 v
  rw [zero_sub, norm_neg] at hupp
  rw [sub_zero] at hlow hupp
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

end HasQuadSmooth

/-- Characterization of `HasQuadSmooth L f (gradient f)` on a real Hilbert space. -/
theorem hasQuadSmooth_gradient_iff [CompleteSpace E] {L : ℝ} {f : E → ℝ} :
    HasQuadSmooth L f (gradient f) ↔
      0 < L ∧ Differentiable ℝ f ∧
        ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖x - y‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.lip_pos, h.differentiable, h.apply_le⟩, fun ⟨hL, hd, hquad⟩ ↦ ?_⟩
  refine ⟨hL, fun x ↦ ?_, hquad⟩
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hd x).hasGradientAt

end SmoothnessAndError

section NormedError

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Composite relative and absolute gradient error model -/

/-- Composite gradient error condition: `0 ≤ α < 1`, `0 ≤ δ`, and
`‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ` for all `x : E`. -/
def IsCompositeGradError (α δ : ℝ) (g gTilde : E → E) : Prop :=
  0 ≤ α ∧ α < 1 ∧ 0 ≤ δ ∧ ∀ x : E, ‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ

/-- Definitional unfolding of `PaperLib.Optimization.IsCompositeGradError`. -/
theorem isCompositeGradError_def (α δ : ℝ) (g gTilde : E → E) :
    IsCompositeGradError α δ g gTilde =
      (0 ≤ α ∧ α < 1 ∧ 0 ≤ δ ∧ ∀ x : E, ‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ) := by
  rfl

/-- Equivalence characterization of `PaperLib.Optimization.IsCompositeGradError`. -/
theorem isCompositeGradError_iff {α δ : ℝ} {g gTilde : E → E} :
    IsCompositeGradError α δ g gTilde ↔
      0 ≤ α ∧ α < 1 ∧ 0 ≤ δ ∧ ∀ x : E, ‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ := by
  rfl

namespace IsCompositeGradError

/-- Nonnegativity `0 ≤ α` of the relative error factor. -/
theorem alpha_nonneg {α δ : ℝ} {g gTilde : E → E} (h : IsCompositeGradError α δ g gTilde) :
    0 ≤ α := h.1

/-- Strict upper bound `α < 1` on the relative error factor. -/
theorem alpha_lt_one {α δ : ℝ} {g gTilde : E → E} (h : IsCompositeGradError α δ g gTilde) :
    α < 1 := h.2.1

/-- Nonnegativity `0 ≤ δ` of the absolute error bound. -/
theorem delta_nonneg {α δ : ℝ} {g gTilde : E → E} (h : IsCompositeGradError α δ g gTilde) :
    0 ≤ δ := h.2.2.1

/-- Pointwise composite gradient error inequality `‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ`. -/
theorem bound {α δ : ℝ} {g gTilde : E → E} (h : IsCompositeGradError α δ g gTilde) (x : E) :
    ‖gTilde x - g x‖ ≤ α * ‖g x‖ + δ := h.2.2.2 x

/-- Monotonicity of `IsCompositeGradError` under `α ≤ α' < 1` and `δ ≤ δ'`. -/
theorem mono {α α' δ δ' : ℝ} {g gTilde : E → E} (h : IsCompositeGradError α δ g gTilde)
    (hα : α ≤ α') (hα' : α' < 1) (hδ : δ ≤ δ') :
    IsCompositeGradError α' δ' g gTilde := by
  refine ⟨h.alpha_nonneg.trans hα, hα', h.delta_nonneg.trans hδ, fun x ↦ ?_⟩
  have hx := h.bound x
  have hmul : α * ‖g x‖ ≤ α' * ‖g x‖ := mul_le_mul_of_nonneg_right hα (norm_nonneg _)
  linarith

end IsCompositeGradError

/-- Purely relative gradient error (`δ = 0`) is the `δ = 0` case of `IsCompositeGradError`. -/
theorem isCompositeGradError_relative_iff {α : ℝ} {g gTilde : E → E} :
    IsCompositeGradError α 0 g gTilde ↔
      0 ≤ α ∧ α < 1 ∧ ∀ x : E, ‖gTilde x - g x‖ ≤ α * ‖g x‖ := by
  simp [isCompositeGradError_iff]

/-- Purely absolute gradient error (`α = 0`) is the `α = 0` case of `IsCompositeGradError`. -/
theorem isCompositeGradError_absolute_iff {δ : ℝ} {g gTilde : E → E} :
    IsCompositeGradError 0 δ g gTilde ↔ 0 ≤ δ ∧ ∀ x : E, ‖gTilde x - g x‖ ≤ δ := by
  simp [isCompositeGradError_iff]

/-- Constructive vector-field decomposition: if `IsCompositeGradError α δ g gTilde`, there exist
`ζa ζr : E → E` such that `gTilde x - g x = ζa x + ζr x`, `‖ζa x‖ ≤ δ`, and
`‖ζr x‖ ≤ α * ‖g x‖` for all `x : E`. -/
theorem exists_compositeGradError_decomp [NormedSpace ℝ E] {α δ : ℝ} {g gTilde : E → E}
    (h : IsCompositeGradError α δ g gTilde) :
    ∃ ζa ζr : E → E, ∀ x : E,
      gTilde x - g x = ζa x + ζr x ∧ ‖ζa x‖ ≤ δ ∧ ‖ζr x‖ ≤ α * ‖g x‖ := by
  classical
  refine ⟨fun x ↦ if ‖gTilde x - g x‖ ≤ α * ‖g x‖ then 0
      else (1 - α * ‖g x‖ / ‖gTilde x - g x‖) • (gTilde x - g x),
    fun x ↦ if ‖gTilde x - g x‖ ≤ α * ‖g x‖ then gTilde x - g x
      else (α * ‖g x‖ / ‖gTilde x - g x‖) • (gTilde x - g x),
    fun x ↦ ?_⟩
  by_cases hle : ‖gTilde x - g x‖ ≤ α * ‖g x‖
  · simp [hle, h.delta_nonneg]
  · have hlt : α * ‖g x‖ < ‖gTilde x - g x‖ := lt_of_not_ge hle
    have hαg : 0 ≤ α * ‖g x‖ := mul_nonneg h.alpha_nonneg (norm_nonneg _)
    have he_pos : 0 < ‖gTilde x - g x‖ := hαg.trans_lt hlt
    have hratio_le : α * ‖g x‖ / ‖gTilde x - g x‖ ≤ 1 := (div_le_one he_pos).mpr hlt.le
    have h1_nn : 0 ≤ 1 - α * ‖g x‖ / ‖gTilde x - g x‖ := sub_nonneg.mpr hratio_le
    have hratio_nn : 0 ≤ α * ‖g x‖ / ‖gTilde x - g x‖ := div_nonneg hαg he_pos.le
    simp only [hle, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [← add_smul, sub_add_cancel, one_smul]
    · rw [norm_smul, Real.norm_of_nonneg h1_nn, sub_mul, one_mul,
        div_mul_cancel₀ _ he_pos.ne']
      linarith [h.bound x]
    · rw [norm_smul, Real.norm_of_nonneg hratio_nn, div_mul_cancel₀ _ he_pos.ne']

end NormedError

/-! ### Elementary and composite-error norm and pairing inequalities -/

section InnerInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fenchel--Young inner product inequality: for all `u v : E` and `0 < lam`,
`⟪u, v⟫_ℝ ≤ lam / 2 * ‖u‖ ^ 2 + 1 / (2 * lam) * ‖v‖ ^ 2`. -/
theorem inner_le_half_fenchel {lam : ℝ} (hlam : 0 < lam) (u v : E) :
    ⟪u, v⟫ ≤ lam / 2 * ‖u‖ ^ 2 + 1 / (2 * lam) * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖Real.sqrt lam • u - (Real.sqrt lam)⁻¹ • v‖ ^ 2 := sq_nonneg _
  have hslam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hslam.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hslam.le), real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.sq_sqrt hlam.le, inv_pow,
    Real.sq_sqrt hlam.le] at hsq
  have hcancel : Real.sqrt lam * (Real.sqrt lam)⁻¹ = 1 := mul_inv_cancel₀ hslam.ne'
  have hcross : 2 * (Real.sqrt lam * ((Real.sqrt lam)⁻¹ * ⟪u, v⟫)) = 2 * ⟪u, v⟫ := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc 2, hcancel, mul_one]
  have hrhs : lam / 2 * ‖u‖ ^ 2 + 1 / (2 * lam) * ‖v‖ ^ 2 =
      (lam * ‖u‖ ^ 2 + lam⁻¹ * ‖v‖ ^ 2) / 2 := by
    field_simp [hlam.ne']
  linarith

end InnerInequalities

/-- Elementary squared-difference lower bound: for all `a b : ℝ`,
`(a - b) ^ 2 ≥ 1 / 2 * a ^ 2 - b ^ 2`. -/
theorem sub_sq_ge_half_sq_sub_sq (a b : ℝ) :
    1 / 2 * a ^ 2 - b ^ 2 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b)]

section ErrorBounds

section NormedBounds

variable {E : Type*} [NormedAddCommGroup E] {α δ : ℝ} {g gTilde : E → E}

/-- Lower bound `(1 - α) * ‖g x‖ - δ ≤ ‖gTilde x‖`. -/
theorem norm_inexact_sub_ge (h : IsCompositeGradError α δ g gTilde) (x : E) :
    (1 - α) * ‖g x‖ - δ ≤ ‖gTilde x‖ := by
  have htri : ‖g x‖ - ‖gTilde x - g x‖ ≤ ‖gTilde x‖ := by
    have h1 := norm_add_le (gTilde x) (g x - gTilde x)
    have hadd : gTilde x + (g x - gTilde x) = g x := by abel
    rw [hadd, norm_sub_rev] at h1
    linarith
  linarith [h.bound x]

/-- Upper bound `‖gTilde x‖ ≤ (1 + α) * ‖g x‖ + δ`. -/
theorem norm_inexact_le (h : IsCompositeGradError α δ g gTilde) (x : E) :
    ‖gTilde x‖ ≤ (1 + α) * ‖g x‖ + δ := by
  have htri : ‖gTilde x‖ ≤ ‖g x‖ + ‖gTilde x - g x‖ := by
    have h1 := norm_add_le (g x) (gTilde x - g x)
    have hadd : g x + (gTilde x - g x) = gTilde x := by abel
    rwa [hadd] at h1
  linarith [h.bound x]

/-- Lower bound `(‖gTilde x‖ - δ) / (1 + α) ≤ ‖g x‖`. -/
theorem norm_grad_sub_le_inexact (h : IsCompositeGradError α δ g gTilde) (x : E) :
    (‖gTilde x‖ - δ) / (1 + α) ≤ ‖g x‖ := by
  have h1p : 0 < 1 + α := by linarith [h.alpha_nonneg]
  rw [div_le_iff₀ h1p, mul_comm]
  linarith [norm_inexact_le h x]

/-- Upper bound `‖g x‖ ≤ (‖gTilde x‖ + δ) / (1 - α)`. -/
theorem norm_grad_le_inexact_add (h : IsCompositeGradError α δ g gTilde) (x : E) :
    ‖g x‖ ≤ (‖gTilde x‖ + δ) / (1 - α) := by
  have h1m : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  rw [le_div_iff₀ h1m, mul_comm]
  linarith [norm_inexact_sub_ge h x]

/-- Squared lower bound `1 / 2 * (1 - α) ^ 2 * ‖g x‖ ^ 2 - δ ^ 2 ≤ ‖gTilde x‖ ^ 2`. -/
theorem norm_inexact_sq_ge (h : IsCompositeGradError α δ g gTilde) (x : E) :
    1 / 2 * (1 - α) ^ 2 * ‖g x‖ ^ 2 - δ ^ 2 ≤ ‖gTilde x‖ ^ 2 := by
  have hlin := norm_inexact_sub_ge h x
  have ha : 0 ≤ (1 - α) * ‖g x‖ :=
    mul_nonneg (sub_nonneg.mpr h.alpha_lt_one.le) (norm_nonneg _)
  by_cases hneg : (1 - α) * ‖g x‖ - δ ≤ 0
  · have hle : (1 - α) * ‖g x‖ ≤ δ := sub_nonpos.mp hneg
    have hsq : ((1 - α) * ‖g x‖) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ ha hle 2
    nlinarith [sq_nonneg ‖gTilde x‖]
  · push Not at hneg
    have hsq : ((1 - α) * ‖g x‖ - δ) ^ 2 ≤ ‖gTilde x‖ ^ 2 :=
      pow_le_pow_left₀ hneg.le hlin 2
    have hlb := sub_sq_ge_half_sq_sub_sq ((1 - α) * ‖g x‖) δ
    nlinarith

/-- Squared upper bound `‖gTilde x‖ ^ 2 ≤ 2 * (1 + α) ^ 2 * ‖g x‖ ^ 2 + 2 * δ ^ 2`. -/
theorem norm_inexact_sq_le (h : IsCompositeGradError α δ g gTilde) (x : E) :
    ‖gTilde x‖ ^ 2 ≤ 2 * (1 + α) ^ 2 * ‖g x‖ ^ 2 + 2 * δ ^ 2 := by
  have hlin := norm_inexact_le h x
  have hsq : ‖gTilde x‖ ^ 2 ≤ ((1 + α) * ‖g x‖ + δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlin 2
  nlinarith [sq_nonneg ((1 + α) * ‖g x‖ - δ)]

/-- Squared lower bound for the true gradient:
`‖gTilde x‖ ^ 2 / (2 * (1 + α) ^ 2) - δ ^ 2 / (1 + α) ^ 2 ≤ ‖g x‖ ^ 2`. -/
theorem norm_grad_sq_ge_inexact (h : IsCompositeGradError α δ g gTilde) (x : E) :
    ‖gTilde x‖ ^ 2 / (2 * (1 + α) ^ 2) - δ ^ 2 / (1 + α) ^ 2 ≤ ‖g x‖ ^ 2 := by
  have h1p : 0 < 1 + α := by linarith [h.alpha_nonneg]
  have hsq := norm_inexact_sq_le h x
  have hden : 0 < 2 * (1 + α) ^ 2 := by positivity
  rw [sub_le_iff_le_add]
  have halg : ‖gTilde x‖ ^ 2 / (2 * (1 + α) ^ 2) ≤
      ‖g x‖ ^ 2 + δ ^ 2 / (1 + α) ^ 2 := by
    rw [div_le_iff₀ hden]
    have hmul : (‖g x‖ ^ 2 + δ ^ 2 / (1 + α) ^ 2) * (2 * (1 + α) ^ 2) =
        2 * (1 + α) ^ 2 * ‖g x‖ ^ 2 + 2 * δ ^ 2 := by
      field_simp [h1p.ne']
    linarith
  exact halg

/-- Squared upper bound for the true gradient:
`‖g x‖ ^ 2 ≤ 2 / (1 - α) ^ 2 * ‖gTilde x‖ ^ 2 + 2 / (1 - α) ^ 2 * δ ^ 2`. -/
theorem norm_grad_sq_le_inexact (h : IsCompositeGradError α δ g gTilde) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 / (1 - α) ^ 2 * ‖gTilde x‖ ^ 2 + 2 / (1 - α) ^ 2 * δ ^ 2 := by
  have h1m : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  have hsq := norm_inexact_sq_ge h x
  have hpos : 0 < (1 - α) ^ 2 := sq_pos_of_pos h1m
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 / (1 - α) ^ 2 by positivity)
  have halg1 : 2 / (1 - α) ^ 2 * (1 / 2 * (1 - α) ^ 2 * ‖g x‖ ^ 2 - δ ^ 2) =
      ‖g x‖ ^ 2 - 2 / (1 - α) ^ 2 * δ ^ 2 := by
    field_simp [hpos.ne']
  linarith

/-- Error bound expressed in terms of the inexact gradient norm:
`‖gTilde x - g x‖ ≤ α / (1 - α) * ‖gTilde x‖ + δ / (1 - α)`. -/
theorem norm_inexact_sub_grad_le_inexact (h : IsCompositeGradError α δ g gTilde) (x : E) :
    ‖gTilde x - g x‖ ≤ α / (1 - α) * ‖gTilde x‖ + δ / (1 - α) := by
  have h1m : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  have hb := h.bound x
  have hg := norm_grad_le_inexact_add h x
  have hmul := mul_le_mul_of_nonneg_left hg h.alpha_nonneg
  have halg : α * ((‖gTilde x‖ + δ) / (1 - α)) + δ =
      α / (1 - α) * ‖gTilde x‖ + δ / (1 - α) := by
    field_simp [h1m.ne']
    ring
  linarith

end NormedBounds

section InnerErrorBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α δ : ℝ} {g gTilde : E → E}

/-- Inner-product lower bound between true and inexact gradients:
`(1 - α) / (4 * (1 + α) ^ 2) * ‖gTilde x‖ ^ 2 - δ ^ 2 / (1 - α) ≤ ⟪g x, gTilde x⟫_ℝ`. -/
theorem inner_grad_inexact_ge (h : IsCompositeGradError α δ g gTilde) (x : E) :
    (1 - α) / (4 * (1 + α) ^ 2) * ‖gTilde x‖ ^ 2 - δ ^ 2 / (1 - α) ≤ ⟪g x, gTilde x⟫ := by
  obtain ⟨ζa, ζr, hdec⟩ := exists_compositeGradError_decomp h
  obtain ⟨heq, ha, hr⟩ := hdec x
  have hgtilde : gTilde x = g x + ζa x + ζr x := by
    rw [add_assoc, ← heq]
    abel
  have h1m : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  have h1p : 0 < 1 + α := by linarith [h.alpha_nonneg]
  have hfen := inner_le_half_fenchel h1m (g x) (-ζa x)
  rw [inner_neg_right, norm_neg] at hfen
  have ha_sq : ‖ζa x‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have ha_bound : -⟪g x, ζa x⟫ ≤ (1 - α) / 2 * ‖g x‖ ^ 2 + δ ^ 2 / (2 * (1 - α)) := by
    have hdiv : 1 / (2 * (1 - α)) * ‖ζa x‖ ^ 2 ≤ δ ^ 2 / (2 * (1 - α)) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right ha_sq (by positivity)
    linarith
  have hr_bound : -⟪g x, ζr x⟫ ≤ α * ‖g x‖ ^ 2 := by
    have hcs : ⟪g x, -ζr x⟫ ≤ ‖g x‖ * ‖-ζr x‖ := real_inner_le_norm _ _
    rw [inner_neg_right, norm_neg] at hcs
    have hmul : ‖g x‖ * ‖ζr x‖ ≤ ‖g x‖ * (α * ‖g x‖) :=
      mul_le_mul_of_nonneg_left hr (norm_nonneg _)
    nlinarith
  have hinner_split : ⟪g x, gTilde x⟫ =
      ‖g x‖ ^ 2 - (-⟪g x, ζa x⟫) - (-⟪g x, ζr x⟫) := by
    rw [hgtilde, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hstep1 : (1 - α) / 2 * ‖g x‖ ^ 2 - δ ^ 2 / (2 * (1 - α)) ≤ ⟪g x, gTilde x⟫ := by
    linarith
  have hgsq := norm_grad_sq_ge_inexact h x
  have hstep2 : (1 - α) / 2 * (‖gTilde x‖ ^ 2 / (2 * (1 + α) ^ 2) - δ ^ 2 / (1 + α) ^ 2) -
      δ ^ 2 / (2 * (1 - α)) ≤ ⟪g x, gTilde x⟫ := by
    linarith [hstep1, mul_le_mul_of_nonneg_left hgsq (div_nonneg h1m.le two_pos.le)]
  have hcoef_eq : (1 - α) / 2 * (‖gTilde x‖ ^ 2 / (2 * (1 + α) ^ 2)) =
      (1 - α) / (4 * (1 + α) ^ 2) * ‖gTilde x‖ ^ 2 := by
    field_simp [h1p.ne']
    ring
  have herr_le : (1 - α) / 2 * (δ ^ 2 / (1 + α) ^ 2) + δ ^ 2 / (2 * (1 - α)) ≤
      δ ^ 2 / (1 - α) := by
    have hfrac_le : (1 - α) / (1 + α) ^ 2 ≤ 1 / (1 - α) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1p) h1m]
      have hsq_le : (1 - α) ^ 2 ≤ (1 + α) ^ 2 := by nlinarith [h.alpha_nonneg]
      linarith
    have hmul : (1 - α) / 2 * (δ ^ 2 / (1 + α) ^ 2) =
        ((1 - α) / (1 + α) ^ 2) * (δ ^ 2 / 2) := by ring
    have hmul2 : δ ^ 2 / (2 * (1 - α)) = (1 / (1 - α)) * (δ ^ 2 / 2) := by
      field_simp [h1m.ne']
    have hmul3 : δ ^ 2 / (1 - α) = (1 / (1 - α)) * (δ ^ 2 / 2) +
        (1 / (1 - α)) * (δ ^ 2 / 2) := by
      field_simp [h1m.ne']
      ring
    nlinarith [sq_nonneg δ]
  linarith

/-- General one-step inexact gradient descent inequality under `HasQuadSmooth` and
`IsCompositeGradError` for any nonnegative stepsize `0 ≤ h`:
`f (y - h • gTilde y) ≤ f y - h * ((1 - α) / (4 * (1 + α) ^ 2) - L / 2 * h) * ‖gTilde y‖ ^ 2 +`
`h * δ ^ 2 / (1 - α)`. -/
theorem quadSmooth_inexact_step_le_of_nonneg {L h : ℝ} {f : E → ℝ} {g gTilde : E → E}
    (hs : HasQuadSmooth L f g) (herr : IsCompositeGradError α δ g gTilde) (hh : 0 ≤ h) (y : E) :
    f (y - h • gTilde y) ≤
      f y - h * ((1 - α) / (4 * (1 + α) ^ 2) - L / 2 * h) * ‖gTilde y‖ ^ 2 +
        h * δ ^ 2 / (1 - α) := by
  have hquad := hs.apply_le y (y - h • gTilde y)
  have hdiff1 : (y - h • gTilde y) - y = -(h • gTilde y) := by abel
  have hdiff2 : y - (y - h • gTilde y) = h • gTilde y := by abel
  rw [hdiff1, inner_neg_right, real_inner_smul_right, hdiff2, norm_smul,
    Real.norm_of_nonneg hh, mul_pow] at hquad
  have hdot := inner_grad_inexact_ge herr y
  have hmul_dot := mul_le_mul_of_nonneg_left hdot hh
  have halg : -(h * ((1 - α) / (4 * (1 + α) ^ 2) * ‖gTilde y‖ ^ 2 - δ ^ 2 / (1 - α))) +
      L / 2 * (h ^ 2 * ‖gTilde y‖ ^ 2) =
      -(h * ((1 - α) / (4 * (1 + α) ^ 2) - L / 2 * h) * ‖gTilde y‖ ^ 2) +
        h * δ ^ 2 / (1 - α) := by
    ring
  linarith

/-- One-step inexact gradient descent inequality under `HasQuadSmooth` and
`IsCompositeGradError`: for `x = y - ((1 - α) / ((1 + α) ^ 2 * (4 * L))) • gTilde y`,
`f x ≤ f y - (1 - α) ^ 2 / ((1 + α) ^ 4 * (32 * L)) * ‖gTilde y‖ ^ 2 +`
`δ ^ 2 / (4 * (1 + α) ^ 2 * L)`. -/
theorem quadSmooth_inexact_step_le {L : ℝ} {f : E → ℝ} {g gTilde : E → E}
    (hs : HasQuadSmooth L f g) (herr : IsCompositeGradError α δ g gTilde) (y : E) :
    f (y - ((1 - α) / ((1 + α) ^ 2 * (4 * L))) • gTilde y) ≤
      f y - (1 - α) ^ 2 / ((1 + α) ^ 4 * (32 * L)) * ‖gTilde y‖ ^ 2 +
        δ ^ 2 / (4 * (1 + α) ^ 2 * L) := by
  have h1m : 0 < 1 - α := sub_pos.mpr herr.alpha_lt_one
  have h1p : 0 < 1 + α := by linarith [herr.alpha_nonneg]
  have hL : 0 < L := hs.lip_pos
  set h : ℝ := (1 - α) / ((1 + α) ^ 2 * (4 * L))
  have hh_nn : 0 ≤ h := by dsimp only [h]; positivity
  have hstep := quadSmooth_inexact_step_le_of_nonneg hs herr hh_nn y
  have halg : -(h * ((1 - α) / (4 * (1 + α) ^ 2) - L / 2 * h) * ‖gTilde y‖ ^ 2) +
      h * δ ^ 2 / (1 - α) =
      -((1 - α) ^ 2 / ((1 + α) ^ 4 * (32 * L)) * ‖gTilde y‖ ^ 2) +
        δ ^ 2 / (4 * (1 + α) ^ 2 * L) := by
    dsimp only [h]
    field_simp [h1m.ne', h1p.ne', hL.ne']
    ring
  linarith

end InnerErrorBounds

end ErrorBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Positive non-vacuity witness on any nontrivial real inner product space `E`:
`f x = ‖x‖ ^ 2 / 2` with `g x = x` is quadratically `1`-smooth and `1`-strongly convex, and
`gTilde x = (1 + α) • x + v` (with `‖v‖ ≤ δ`) satisfies `IsCompositeGradError α δ g gTilde`
for every `0 ≤ α < 1` and `0 ≤ δ`. -/
example [Nontrivial E] {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ : 0 ≤ δ) :
    ∃ (f : E → ℝ) (g gTilde : E → E),
      HasQuadSmooth 1 f g ∧ StrongConvexOn univ 1 f ∧
        IsCompositeGradError α δ g gTilde ∧
        (∀ x : E, g x = x) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := (δ / ‖v‖) • v
  have hu : ‖u‖ = δ := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  refine ⟨fun x ↦ ‖x‖ ^ 2 / 2, id, fun x ↦ (1 + α) • x + u, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · refine HasQuadSmooth.of_hasLipschitzGrad one_pos ?_
    exact hasLipschitzGrad_half_norm_sq
  · rw [strongConvexOn_iff_convex]
    have hzero : (fun x : E ↦ ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x
      ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · refine ⟨hα0, hα1, hδ, fun x ↦ ?_⟩
    have hdiff : ((1 + α) • x + u) - id x = α • x + u := by
      dsimp only [id]
      rw [add_smul, one_smul]
      abel
    rw [hdiff]
    calc ‖α • x + u‖ ≤ ‖α • x‖ + ‖u‖ := norm_add_le _ _
      _ = α * ‖x‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hα0, hu]

/-- Sharpness witness on any nontrivial real inner product space `E`: the zero oracle
`gTilde = 0` for `g = id` has relative error `1` and fails `IsCompositeGradError α δ id 0` for
every `0 ≤ α < 1` and `0 ≤ δ`. -/
theorem not_isCompositeGradError_zero_oracle [Nontrivial E] :
    ∀ α δ : ℝ, ¬ IsCompositeGradError α δ (id : E → E) 0 := by
  intro α δ h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1m : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  set t : ℝ := (δ + 1) / ((1 - α) * ‖v‖)
  have ht_pos : 0 < t := div_pos (by linarith [h.delta_nonneg]) (mul_pos h1m hv_pos)
  have hb := h.bound (t • v)
  simp only [Pi.zero_apply, zero_sub, norm_neg, id_eq, norm_smul,
    Real.norm_of_nonneg ht_pos.le] at hb
  have hmul : t * ((1 - α) * ‖v‖) = δ + 1 := by
    dsimp only [t]
    exact div_mul_cancel₀ _ (mul_pos h1m hv_pos).ne'
  linarith

end Witnesses

end PaperLib.Optimization
