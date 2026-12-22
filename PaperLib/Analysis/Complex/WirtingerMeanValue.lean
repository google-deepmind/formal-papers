/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Inner

/-!
# Wirtinger Integral Mean Value Theorem and Real-Valued Hermitian Calculus

This module extends `TauCeti.Analysis.Complex.Wirtinger.Basic` with:

1. **Integral Wirtinger Mean Value Theorem**: for any real-valued function `φ : V → ℝ` on a
   complex normed space that is real-differentiable along a segment `[y, x]` with
   interval-integrable directional derivative, the increment `φ x - φ y` equals twice the real
   part of the line integral of either Wirtinger derivative `∂(ofReal ∘ φ)` or
   `\bar∂(ofReal ∘ φ)` along `[y, x]`.
2. **Real inner-product Wirtinger gradients and descent majorization**: when `φ` has a Wirtinger
   gradient `g : V → V` on a complex inner-product space (`fderiv ℝ φ z v = 2 * (⟪g z, v⟫_ℂ).re`),
   yielding `φ x - φ y = 2 ∫₀¹ ⟪x - y, g(y + t(x - y))⟫_ℂ.re dt` and quadratic majorization under
   Lipschitz variation of `g` along the segment.
3. **Complex squared inner-product and radial-composition derivatives**: exact strict Fréchet
   derivatives and Wirtinger derivatives of `x ↦ ‖⟪a, x⟫_ℂ‖ ^ 2` and `x ↦ ψ (‖⟪a, x⟫_ℂ‖ ^ 2)` on
   arbitrary complex inner-product spaces (without requiring `InnerProductSpace ℝ V`).
4. **Non-vacuity and sharpness witnesses**: verification on `z ↦ ‖z‖ ^ 2` and non-differentiability
   of `z ↦ ‖z‖` at `0`.

## Main declarations

* `Complex.integral_wirtingerDeriv_add_conjWirtingerDeriv_eq_sub`
* `Complex.two_mul_integral_re_conjWirtingerDeriv_eq_sub`
* `Complex.two_mul_integral_re_wirtingerDeriv_eq_sub`
* `Complex.two_mul_integral_re_inner_eq_sub`
* `Complex.le_add_two_re_inner_add_mul_norm_sq`
* `Complex.hasStrictFDerivAt_normSq_inner`, `Complex.fderiv_normSq_inner_apply`
* `Complex.hasFDerivAt_comp_normSq_inner`, `Complex.fderiv_comp_normSq_inner_apply`
* `Complex.conjWirtingerDeriv_ofReal_eq_inner`, `Complex.wirtingerDeriv_ofReal_eq_inner`
* `Complex.conjWirtingerDeriv_ofReal_comp_normSq_inner_apply`,
  `Complex.wirtingerDeriv_ofReal_comp_normSq_inner_apply`
* `Complex.exists_nontrivial_wirtingerMeanValue_witness`,
  `Complex.not_differentiableAt_norm_complex_zero`

## References

* Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan Liu, *Robust sparse phase retrieval: statistical
  guarantee, optimality theory and convergent algorithm*, arXiv:2505.23273 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Complex ComplexConjugate Filter MeasureTheory TauCeti
open scoped InnerProductSpace RealInnerProductSpace

namespace Complex

section NormedMVT

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma two_mul_re_conjWirtingerDeriv_ofReal_eq_fderiv {φ : V → ℝ} {z v : V}
    (hφ : DifferentiableAt ℝ φ z) :
    2 * (conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) z v).re = fderiv ℝ φ z v := by
  have hcomp : fderiv ℝ (fun w ↦ (φ w : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ φ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  rw [conjWirtingerDeriv_apply, hcomp]
  have hv1 : Complex.ofRealCLM (fderiv ℝ φ z v) = ((fderiv ℝ φ z v : ℝ) : ℂ) := rfl
  have hv2 : Complex.ofRealCLM (fderiv ℝ φ z (I • v)) = ((fderiv ℝ φ z (I • v) : ℝ) : ℂ) := rfl
  rw [ContinuousLinearMap.comp_apply, hv1, ContinuousLinearMap.comp_apply, hv2]
  have hre : ((2 : ℂ)⁻¹ • ((fderiv ℝ φ z v : ℂ) + I • (fderiv ℝ φ z (I • v) : ℂ))).re =
      (1 / 2 : ℝ) * fderiv ℝ φ z v := by
    rw [smul_eq_mul, smul_eq_mul]
    simp [mul_re, add_re, inv_re]
  rw [hre]
  ring

private lemma two_mul_re_wirtingerDeriv_ofReal_eq_fderiv {φ : V → ℝ} {z v : V}
    (hφ : DifferentiableAt ℝ φ z) :
    2 * (wirtingerDeriv (fun w ↦ (φ w : ℂ)) z v).re = fderiv ℝ φ z v := by
  have hcomp : fderiv ℝ (fun w ↦ (φ w : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ φ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  rw [wirtingerDeriv_apply, hcomp]
  have hv1 : Complex.ofRealCLM (fderiv ℝ φ z v) = ((fderiv ℝ φ z v : ℝ) : ℂ) := rfl
  have hv2 : Complex.ofRealCLM (fderiv ℝ φ z (I • v)) = ((fderiv ℝ φ z (I • v) : ℝ) : ℂ) := rfl
  rw [ContinuousLinearMap.comp_apply, hv1, ContinuousLinearMap.comp_apply, hv2]
  have hre : ((2 : ℂ)⁻¹ • ((fderiv ℝ φ z v : ℂ) - I • (fderiv ℝ φ z (I • v) : ℂ))).re =
      (1 / 2 : ℝ) * fderiv ℝ φ z v := by
    rw [smul_eq_mul, smul_eq_mul]
    simp [mul_re, sub_re, inv_re]
  rw [hre]
  ring

/-- For a real-valued function `φ : V → ℝ` differentiable along `[y, x]` with interval-integrable
directional derivative of `ofReal ∘ φ`, the complex increment `(φ x - φ y : ℂ)` equals the line
integral of `∂(ofReal ∘ φ) + \bar∂(ofReal ∘ φ)`. -/
theorem integral_wirtingerDeriv_add_conjWirtingerDeriv_eq_sub
    {φ : V → ℝ} {x y : V}
    (hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      DifferentiableAt ℝ φ (y + t • (x - y)))
    (hint : IntervalIntegrable
      (fun t : ℝ ↦
        wirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y) +
          conjWirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y))
      volume 0 1) :
    ∫ t in (0 : ℝ)..1,
      (wirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y) +
        conjWirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y)) =
      ((φ x - φ y : ℝ) : ℂ) := by
  let γ : ℝ → V := fun t ↦ y + t • (x - y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (φ (γ s) : ℂ))
        (wirtingerDeriv (fun z ↦ (φ z : ℂ)) (γ t) (x - y) +
          conjWirtingerDeriv (fun z ↦ (φ z : ℂ)) (γ t) (x - y)) t := fun t ht ↦ by
    rw [wirtingerDeriv_add_conjWirtingerDeriv]
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp (γ t)
      (hdiff t ht).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    simpa [Function.comp_def, ← (Complex.ofRealCLM.hasFDerivAt.comp (γ t)
      (hdiff t ht).hasFDerivAt).fderiv] using hcomp
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint
  simpa [γ, one_smul, zero_smul, add_sub_cancel] using heq

/-- **Wirtinger Integral Mean Value Theorem (conjugate form)**: for `φ : V → ℝ` differentiable
along `[y, x]` with interval-integrable conjugate Wirtinger derivative along the segment,
`2 * ∫₀¹ Re (\bar∂(ofReal ∘ φ)(y + t(x - y))(x - y)) dt = φ x - φ y`. -/
theorem two_mul_integral_re_conjWirtingerDeriv_eq_sub
    {φ : V → ℝ} {x y : V}
    (hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ φ (y + t • (x - y)))
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ (conjWirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y)).re)
      volume 0 1) :
    2 * ∫ t in (0 : ℝ)..1,
        (conjWirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y)).re =
      φ x - φ y := by
  let γ : ℝ → V := fun t ↦ y + t • (x - y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ φ (γ s))
        (2 * (conjWirtingerDeriv (fun z ↦ (φ z : ℂ)) (γ t) (x - y)).re) t := fun t ht ↦ by
    rw [two_mul_re_conjWirtingerDeriv_ofReal_eq_fderiv (hdiff t ht)]
    exact (hdiff t ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hint.const_mul 2)
  rw [intervalIntegral.integral_const_mul] at heq
  simpa [γ, one_smul, zero_smul, add_sub_cancel] using heq

/-- **Wirtinger Integral Mean Value Theorem (holomorphic form)**: for `φ : V → ℝ` differentiable
along `[y, x]` with interval-integrable Wirtinger derivative along the segment,
`2 * ∫₀¹ Re (∂(ofReal ∘ φ)(y + t(x - y))(x - y)) dt = φ x - φ y`. -/
theorem two_mul_integral_re_wirtingerDeriv_eq_sub
    {φ : V → ℝ} {x y : V}
    (hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ φ (y + t • (x - y)))
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ (wirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y)).re)
      volume 0 1) :
    2 * ∫ t in (0 : ℝ)..1,
        (wirtingerDeriv (fun z ↦ (φ z : ℂ)) (y + t • (x - y)) (x - y)).re =
      φ x - φ y := by
  let γ : ℝ → V := fun t ↦ y + t • (x - y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ φ (γ s))
        (2 * (wirtingerDeriv (fun z ↦ (φ z : ℂ)) (γ t) (x - y)).re) t := fun t ht ↦ by
    rw [two_mul_re_wirtingerDeriv_ofReal_eq_fderiv (hdiff t ht)]
    exact (hdiff t ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hint.const_mul 2)
  rw [intervalIntegral.integral_const_mul] at heq
  simpa [γ, one_smul, zero_smul, add_sub_cancel] using heq

end NormedMVT

section InnerProductWirtinger

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Exact real Fréchet derivative of `z ↦ ‖⟪a, z⟫_ℂ‖ ^ 2` on a complex inner-product space:
its strict derivative at `x` in direction `v` is
`(2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ (⟪a, x⟫_ℂ • a)).restrictScalars ℝ)`. -/
theorem hasStrictFDerivAt_normSq_inner (a x : V) :
    HasStrictFDerivAt (fun z : V ↦ ‖⟪a, z⟫_ℂ‖ ^ 2)
      ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ (⟪a, x⟫_ℂ • a)).restrictScalars ℝ)) x := by
  let L : V →L[ℝ] ℂ := (innerSL ℂ a).restrictScalars ℝ
  have hL : HasStrictFDerivAt (fun z : V ↦ ⟪a, z⟫_ℂ) L x := L.hasStrictFDerivAt
  have hsq : HasStrictFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ ⟪a, x⟫_ℂ) ⟪a, x⟫_ℂ :=
    hasStrictFDerivAt_norm_sq ⟪a, x⟫_ℂ
  have hcomp := hsq.comp x hL
  convert hcomp using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, L,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    reCLM_apply, inner_smul_left, smul_eq_mul, Complex.inner, mul_re, conj_re, conj_im]
  ring

/-- Pointwise evaluation of the real Fréchet derivative of `z ↦ ‖⟪a, z⟫_ℂ‖ ^ 2`. -/
theorem fderiv_normSq_inner_apply (a x v : V) :
    fderiv ℝ (fun z : V ↦ ‖⟪a, z⟫_ℂ‖ ^ 2) x v = 2 * (⟪⟪a, x⟫_ℂ • a, v⟫_ℂ).re := by
  rw [(hasStrictFDerivAt_normSq_inner a x).hasFDerivAt.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul]

/-- Chain rule for `z ↦ ψ (‖⟪a, z⟫_ℂ‖ ^ 2)` when `ψ : ℝ → ℝ` has derivative `c` at
`‖⟪a, x⟫_ℂ‖ ^ 2`. -/
theorem hasFDerivAt_comp_normSq_inner {ψ : ℝ → ℝ} {c : ℝ} {a x : V}
    (hψ : HasDerivAt ψ c (‖⟪a, x⟫_ℂ‖ ^ 2)) :
    HasFDerivAt (fun z : V ↦ ψ (‖⟪a, z⟫_ℂ‖ ^ 2))
      ((2 * c) • Complex.reCLM.comp ((innerSL ℂ (⟪a, x⟫_ℂ • a)).restrictScalars ℝ)) x := by
  have hcomp := hψ.comp_hasFDerivAt x (hasStrictFDerivAt_normSq_inner a x).hasFDerivAt
  rwa [smul_smul, mul_comm c 2] at hcomp

/-- Pointwise derivative of `z ↦ ψ (‖⟪a, z⟫_ℂ‖ ^ 2)` in direction `v`. -/
theorem fderiv_comp_normSq_inner_apply {ψ : ℝ → ℝ} {c : ℝ} {a x : V}
    (hψ : HasDerivAt ψ c (‖⟪a, x⟫_ℂ‖ ^ 2)) (v : V) :
    fderiv ℝ (fun z : V ↦ ψ (‖⟪a, z⟫_ℂ‖ ^ 2)) x v =
      2 * c * (⟪⟪a, x⟫_ℂ • a, v⟫_ℂ).re := by
  rw [(hasFDerivAt_comp_normSq_inner hψ).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul]

/-- If `φ : V → ℝ` is real-differentiable at `x` with `fderiv ℝ φ x v = 2 * (⟪g, v⟫_ℂ).re` for
all `v`, then `\bar∂(ofReal ∘ φ)(x) v = ⟪v, g⟫_ℂ`. -/
theorem conjWirtingerDeriv_ofReal_eq_inner {φ : V → ℝ} {x g : V}
    (hφ : DifferentiableAt ℝ φ x) (hgrad : ∀ v : V, fderiv ℝ φ x v = 2 * (⟪g, v⟫_ℂ).re)
    (v : V) :
    conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) x v = ⟪v, g⟫_ℂ := by
  have hcomp : fderiv ℝ (fun w ↦ (φ w : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ φ x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  rw [conjWirtingerDeriv_apply, hcomp]
  have h1 : Complex.ofRealCLM (fderiv ℝ φ x v) = ((2 * (⟪g, v⟫_ℂ).re : ℝ) : ℂ) := by
    rw [hgrad v]; rfl
  have h2 : Complex.ofRealCLM (fderiv ℝ φ x (I • v)) = ((2 * (⟪g, I • v⟫_ℂ).re : ℝ) : ℂ) := by
    rw [hgrad (I • v)]; rfl
  rw [ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.comp_apply, h2]
  have hiv : ⟪g, I • v⟫_ℂ = I * ⟪g, v⟫_ℂ := inner_smul_right g v I
  have hre : (⟪v, g⟫_ℂ).re = (⟪g, v⟫_ℂ).re :=
    (congr_arg Complex.re (inner_conj_symm v g)).symm.trans (conj_re _)
  have him : (⟪v, g⟫_ℂ).im = -(⟪g, v⟫_ℂ).im :=
    (congr_arg Complex.im (inner_conj_symm v g)).symm.trans (conj_im _)
  rw [hiv, smul_eq_mul, smul_eq_mul]
  apply Complex.ext
  · rw [hre]; simp [mul_re, mul_im]
  · rw [him]; simp [mul_re, mul_im]

/-- If `φ : V → ℝ` is real-differentiable at `x` with `fderiv ℝ φ x v = 2 * (⟪g, v⟫_ℂ).re` for
all `v`, then `∂(ofReal ∘ φ)(x) v = ⟪g, v⟫_ℂ`. -/
theorem wirtingerDeriv_ofReal_eq_inner {φ : V → ℝ} {x g : V}
    (hφ : DifferentiableAt ℝ φ x) (hgrad : ∀ v : V, fderiv ℝ φ x v = 2 * (⟪g, v⟫_ℂ).re)
    (v : V) :
    wirtingerDeriv (fun w ↦ (φ w : ℂ)) x v = ⟪g, v⟫_ℂ := by
  have hconj := conjWirtingerDeriv_ofReal_eq_inner hφ hgrad v
  have hsum := wirtingerDeriv_add_conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) x v
  have hcomp_eq : fderiv ℝ (fun w ↦ (φ w : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ φ x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  have hcomp : fderiv ℝ (fun w ↦ (φ w : ℂ)) x v = ((2 * (⟪g, v⟫_ℂ).re : ℝ) : ℂ) := by
    rw [hcomp_eq, ContinuousLinearMap.comp_apply, hgrad v]; rfl
  rw [hconj, hcomp] at hsum
  have hsub : wirtingerDeriv (fun w ↦ (φ w : ℂ)) x v =
      ((2 * (⟪g, v⟫_ℂ).re : ℝ) : ℂ) - ⟪v, g⟫_ℂ := eq_sub_of_add_eq hsum
  have hre : (⟪v, g⟫_ℂ).re = (⟪g, v⟫_ℂ).re :=
    (congr_arg Complex.re (inner_conj_symm v g)).symm.trans (conj_re _)
  have him : (⟪v, g⟫_ℂ).im = -(⟪g, v⟫_ℂ).im :=
    (congr_arg Complex.im (inner_conj_symm v g)).symm.trans (conj_im _)
  rw [hsub]
  apply Complex.ext
  · simp [hre]; ring
  · simp [him]

/-- Conjugate Wirtinger derivative of `z ↦ (ψ (‖⟪a, z⟫_ℂ‖ ^ 2) : ℂ)` at `x` in direction `v`:
`⟪v, (c : ℂ) • (⟪a, x⟫_ℂ • a)⟫_ℂ`. -/
theorem conjWirtingerDeriv_ofReal_comp_normSq_inner_apply {ψ : ℝ → ℝ} {c : ℝ} {a x : V}
    (hψ : HasDerivAt ψ c (‖⟪a, x⟫_ℂ‖ ^ 2)) (v : V) :
    conjWirtingerDeriv (fun w : V ↦ (ψ (‖⟪a, w⟫_ℂ‖ ^ 2) : ℂ)) x v =
      ⟪v, (c : ℂ) • (⟪a, x⟫_ℂ • a)⟫_ℂ := by
  refine conjWirtingerDeriv_ofReal_eq_inner (hasFDerivAt_comp_normSq_inner hψ).differentiableAt
    (fun w ↦ ?_) v
  simp only [fderiv_comp_normSq_inner_apply hψ w, inner_smul_left, conj_ofReal, mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero]
  ring

/-- Wirtinger derivative of `z ↦ (ψ (‖⟪a, z⟫_ℂ‖ ^ 2) : ℂ)` at `x` in direction `v`:
`⟪(c : ℂ) • (⟪a, x⟫_ℂ • a), v⟫_ℂ`. -/
theorem wirtingerDeriv_ofReal_comp_normSq_inner_apply {ψ : ℝ → ℝ} {c : ℝ} {a x : V}
    (hψ : HasDerivAt ψ c (‖⟪a, x⟫_ℂ‖ ^ 2)) (v : V) :
    wirtingerDeriv (fun w : V ↦ (ψ (‖⟪a, w⟫_ℂ‖ ^ 2) : ℂ)) x v =
      ⟪(c : ℂ) • (⟪a, x⟫_ℂ • a), v⟫_ℂ := by
  refine wirtingerDeriv_ofReal_eq_inner (hasFDerivAt_comp_normSq_inner hψ).differentiableAt
    (fun w ↦ ?_) v
  simp only [fderiv_comp_normSq_inner_apply hψ w, inner_smul_left, conj_ofReal, mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero]
  ring

/-- **Sun--Qu--Wright / Wirtinger integral identity**: if `φ : V → ℝ` is differentiable along
`[y, x]` with Wirtinger gradient `g : V → V` (`fderiv ℝ φ z v = 2 * (⟪g z, v⟫_ℂ).re`),
and `t ↦ (⟪x - y, g (y + t • (x - y))⟫_ℂ).re` is interval-integrable on `[0, 1]`, then
`φ x - φ y = 2 ∫₀¹ (⟪x - y, g (y + t • (x - y))⟫_ℂ).re dt`. -/
theorem two_mul_integral_re_inner_eq_sub {φ : V → ℝ} {g : V → V} {x y : V}
    (hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ φ (y + t • (x - y)))
    (hgrad : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ v : V,
      fderiv ℝ φ (y + t • (x - y)) v = 2 * (⟪g (y + t • (x - y)), v⟫_ℂ).re)
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ (⟪x - y, g (y + t • (x - y))⟫_ℂ).re) volume 0 1) :
    2 * ∫ t in (0 : ℝ)..1, (⟪x - y, g (y + t • (x - y))⟫_ℂ).re = φ x - φ y := by
  have hint' : IntervalIntegrable
      (fun t : ℝ ↦ (conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) (y + t • (x - y)) (x - y)).re)
      volume 0 1 := by
    refine hint.congr fun t ht ↦ ?_
    have ht_icc : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc ht
    rw [conjWirtingerDeriv_ofReal_eq_inner (hdiff t ht_icc) (hgrad t ht_icc) (x - y)]
  have hmvt := two_mul_integral_re_conjWirtingerDeriv_eq_sub hdiff hint'
  rw [← hmvt]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [conjWirtingerDeriv_ofReal_eq_inner (hdiff t ht) (hgrad t ht) (x - y)]

/-- **Wirtinger quadratic descent majorization**: if `φ : V → ℝ` has Wirtinger gradient `g : V → V`
along `[y, x]` that is continuous on `[0, 1]` and satisfies
`‖g (y + t • (x - y)) - g y‖ ≤ L * t * ‖x - y‖` for all `t ∈ [0, 1]`, then
`φ x ≤ φ y + 2 * (⟪g y, x - y⟫_ℂ).re + L * ‖x - y‖ ^ 2`. -/
theorem le_add_two_re_inner_add_mul_norm_sq {φ : V → ℝ} {g : V → V} {x y : V} {L : ℝ}
    (hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ φ (y + t • (x - y)))
    (hgrad : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ v : V,
      fderiv ℝ φ (y + t • (x - y)) v = 2 * (⟪g (y + t • (x - y)), v⟫_ℂ).re)
    (hcont : ContinuousOn (fun t : ℝ ↦ g (y + t • (x - y))) (Set.uIcc 0 1))
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g (y + t • (x - y)) - g y‖ ≤ L * t * ‖x - y‖) :
    φ x ≤ φ y + 2 * (⟪g y, x - y⟫_ℂ).re + L * ‖x - y‖ ^ 2 := by
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (⟪x - y, g (y + t • (x - y))⟫_ℂ).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn (continuousOn_const.inner hcont)).intervalIntegrable
  have hmvt := two_mul_integral_re_inner_eq_sub hdiff hgrad hint
  have hsplit : (fun t : ℝ ↦ (⟪x - y, g (y + t • (x - y))⟫_ℂ).re) =
      fun t : ℝ ↦ (⟪g y, x - y⟫_ℂ).re + (⟪x - y, g (y + t • (x - y)) - g y⟫_ℂ).re := by
    funext t
    have hsymm : (⟪g y, x - y⟫_ℂ).re = (⟪x - y, g y⟫_ℂ).re :=
      (conj_re ⟪g y, x - y⟫_ℂ).symm.trans (congr_arg Complex.re (inner_conj_symm (x - y) (g y)))
    have hsub : ⟪x - y, g (y + t • (x - y)) - g y⟫_ℂ =
        ⟪x - y, g (y + t • (x - y))⟫_ℂ - ⟪x - y, g y⟫_ℂ := inner_sub_right _ _ _
    rw [hsymm, hsub, sub_re]
    ring
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ (⟪x - y, g (y + t • (x - y)) - g y⟫_ℂ).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      (continuousOn_const.inner (hcont.sub continuousOn_const))).intervalIntegrable
  have hbound : ∫ t in (0 : ℝ)..1, (⟪x - y, g (y + t • (x - y)) - g y⟫_ℂ).re ≤
      (L / 2) * ‖x - y‖ ^ 2 := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (⟪x - y, g (y + t • (x - y)) - g y⟫_ℂ).re ≤ (L * ‖x - y‖ ^ 2) * t := fun t ht ↦ by
      calc (⟪x - y, g (y + t • (x - y)) - g y⟫_ℂ).re
          ≤ ‖⟪x - y, g (y + t • (x - y)) - g y⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖x - y‖ * ‖g (y + t • (x - y)) - g y‖ := norm_inner_le_norm _ _
        _ ≤ ‖x - y‖ * (L * t * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (hlip t ht) (norm_nonneg _)
        _ = (L * ‖x - y‖ ^ 2) * t := by ring
    have hrhs_int : IntervalIntegrable (fun t : ℝ ↦ (L * ‖x - y‖ ^ 2) * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hle := intervalIntegral.integral_mono_on (by norm_num) hint_diff hrhs_int hpt
    have hid_int : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t)
        (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      simpa using hftc
    have hrhs_val : ∫ t in (0 : ℝ)..1, (L * ‖x - y‖ ^ 2) * t = (L / 2) * ‖x - y‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, hid_int]
      ring
    linarith
  rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const hint_diff,
    intervalIntegral.integral_const, sub_zero, one_smul] at hmvt
  linarith

end InnerProductWirtinger

section Witnesses

/-- `[Nontrivial]` positive witness: on `ℂ`, the quadratic function `z ↦ ‖z‖ ^ 2` satisfies the
Wirtinger gradient identity with `g(z) = z` and the exact integral MVT between `y = 1` and
`x = 1 + I`. -/
theorem exists_nontrivial_wirtingerMeanValue_witness :
    ∃ (φ : ℂ → ℝ) (g : ℂ → ℂ) (x y : ℂ),
      Nontrivial ℂ ∧ x ≠ y ∧
      (∀ z : ℂ, DifferentiableAt ℝ φ z ∧ ∀ v : ℂ, fderiv ℝ φ z v = 2 * (⟪g z, v⟫_ℂ).re) ∧
      2 * ∫ t in (0 : ℝ)..1, (⟪x - y, g (y + t • (x - y))⟫_ℂ).re = φ x - φ y := by
  let φ : ℂ → ℝ := fun z ↦ ‖⟪(1 : ℂ), z⟫_ℂ‖ ^ 2
  let g : ℂ → ℂ := fun z ↦ z
  refine ⟨φ, g, 1 + I, 1, inferInstance, by simp, fun z ↦ ⟨?_, fun v ↦ ?_⟩, ?_⟩
  · exact (hasStrictFDerivAt_normSq_inner (1 : ℂ) z).differentiableAt
  · rw [fderiv_normSq_inner_apply (1 : ℂ) z v]
    simp [g]
  · refine two_mul_integral_re_inner_eq_sub
      (fun t _ ↦ (hasStrictFDerivAt_normSq_inner (1 : ℂ) _).differentiableAt)
      (fun t _ v ↦ by rw [fderiv_normSq_inner_apply]; simp [g])
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.inner (by fun_prop))).intervalIntegrable

/-- `[Nontrivial]` sharpness witness: the non-smooth radial norm `z ↦ ‖z‖` on `ℂ` fails real
differentiability at `0`, so the `C¹` Wirtinger integral MVT hypotheses do not apply at `0`. -/
theorem not_differentiableAt_norm_complex_zero : ¬ DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖) 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    have hcomp : DifferentiableAt ℝ ((fun z : ℂ ↦ ‖z‖) ∘ Complex.ofRealCLM) 0 :=
      DifferentiableAt.comp (f := Complex.ofRealCLM) (0 : ℝ) h
        (Complex.ofRealCLM.differentiableAt (x := (0 : ℝ)))
    refine hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    change |t| = ‖Complex.ofRealCLM t‖
    rw [Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
  exact not_differentiableAt_abs_zero h1

end Witnesses

end Complex
