module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Helmholtz Fundamental Solution and Low-Frequency Remainder Bounds

This module develops the three-dimensional Helmholtz fundamental solution
$G^{(\kappa)}(x, y) = e^{-i\kappa \|x - y\|} / (4\pi \|x - y\|)$ on $\mathbb{R}^3$, its static
Laplace limit $G^{(0)}$, its static-extracted dynamic remainder $G_{\mathrm{ext}}^{(\kappa)}$,
exact classical spatial gradients away from the diagonal $x = y$, and sharp uniform low-frequency
remainder and Taylor bounds under standard Lean axioms.

## Main declarations

* `BoundaryElement.helmholtzGreen`, `BoundaryElement.staticGreen`,
  `BoundaryElement.extractedGreen`, `BoundaryElement.helmholtzGreen_sub_staticGreen`.
* `BoundaryElement.extractedGradFactor`, `BoundaryElement.helmholtzGreenGrad`,
  `BoundaryElement.staticGreenGrad`, `BoundaryElement.extractedGreenGrad`,
  `BoundaryElement.helmholtzGreenGrad_sub_staticGreenGrad`.
* `BoundaryElement.classicalGradScalar3C_helmholtzGreen`,
  `BoundaryElement.classicalGradScalar3C_staticGreen`,
  `BoundaryElement.classicalGradScalar3C_extractedGreen`.
* `BoundaryElement.hasDerivAt_extractedGradFactor`,
  `BoundaryElement.norm_extractedGradFactor_le`,
  `BoundaryElement.norm_extractedGradFactor_sub_half_sq_le`,
  `BoundaryElement.norm_helmholtzGradFactor_taylor_le`,
  `BoundaryElement.norm_extractedGreenGrad_le`,
  `BoundaryElement.norm_extractedGreenGrad_le_all`,
  `BoundaryElement.norm_helmholtzGreenGrad_taylor_le`,
  `BoundaryElement.isBigO_extractedGreenGrad_sq`,
  `BoundaryElement.isBigO_inv_I_kappa_smul_extractedGreenGrad`,
  `BoundaryElement.isBigO_extractedGreenGrad_sq_wavenumber`,
  `BoundaryElement.isBigO_inv_I_kappa_smul_extractedGreenGrad_wavenumber`.

## References

* Chien V. Le, Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field
  Computation with the MFIE, Müller, and Multitrace Müller Integral Equations*, arXiv:2608.08314
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BoundaryElement

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Helmholtz Fundamental Solution and Static Extraction -/

section GreenKernel

/-- Three-dimensional Helmholtz fundamental solution
$G^{(\kappa)}(x, y) = e^{-i\kappa \|x - y\|} / (4\pi \|x - y\|)$. -/
noncomputable def helmholtzGreen (κ : ℂ) (x y : Euclid3) : ℂ :=
  Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ))

/-- Definitional expansion of `helmholtzGreen`. -/
lemma helmholtzGreen_def (κ : ℂ) (x y : Euclid3) :
    helmholtzGreen κ x y =
      Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  rfl

/-- Three-dimensional static (Laplace) fundamental solution
$G^{(0)}(x, y) = 1 / (4\pi \|x - y\|)$. -/
noncomputable def staticGreen (x y : Euclid3) : ℂ :=
  1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ))

/-- Definitional expansion of `staticGreen`. -/
lemma staticGreen_def (x y : Euclid3) :
    staticGreen x y = 1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  rfl

/-- Static-extracted dynamic remainder of the three-dimensional Helmholtz Green kernel,
$G_{\mathrm{ext}}^{(\kappa)}(x, y) = (e^{-i\kappa \|x - y\|} - 1) / (4\pi \|x - y\|)$. -/
noncomputable def extractedGreen (κ : ℂ) (x y : Euclid3) : ℂ :=
  (Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)) - 1) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ))

/-- Definitional expansion of `extractedGreen`. -/
lemma extractedGreen_def (κ : ℂ) (x y : Euclid3) :
    extractedGreen κ x y =
      (Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)) - 1) /
        (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  rfl

/-- Diagonal vanishing of `helmholtzGreen` under standard division-by-zero totalization. -/
@[simp, grind =]
lemma helmholtzGreen_self (κ : ℂ) (x : Euclid3) : helmholtzGreen κ x x = 0 := by
  simp [helmholtzGreen_def]

/-- Diagonal vanishing of `staticGreen` under standard division-by-zero totalization. -/
@[simp, grind =]
lemma staticGreen_self (x : Euclid3) : staticGreen x x = 0 := by
  simp [staticGreen_def]

/-- Diagonal vanishing of `extractedGreen` under standard division-by-zero totalization. -/
@[simp, grind =]
lemma extractedGreen_self (κ : ℂ) (x : Euclid3) : extractedGreen κ x x = 0 := by
  simp [extractedGreen_def]

/-- At zero wavenumber, the Helmholtz Green kernel reduces to the static Green kernel. -/
@[simp, grind =]
lemma helmholtzGreen_zero (x y : Euclid3) : helmholtzGreen 0 x y = staticGreen x y := by
  simp [helmholtzGreen_def, staticGreen_def]

/-- At zero wavenumber, the static-extracted Green kernel vanishes identically. -/
@[simp, grind =]
lemma extractedGreen_zero (x y : Euclid3) : extractedGreen 0 x y = 0 := by
  simp [extractedGreen_def]

/-- Static extraction identity
$G^{(\kappa)}(x, y) - G^{(0)}(x, y) = G_{\mathrm{ext}}^{(\kappa)}(x, y)$. -/
@[simp, grind =]
lemma helmholtzGreen_sub_staticGreen (κ : ℂ) (x y : Euclid3) :
    helmholtzGreen κ x y - staticGreen x y = extractedGreen κ x y := by
  simp only [helmholtzGreen_def, staticGreen_def, extractedGreen_def, sub_div]

/-- Symmetry $G^{(\kappa)}(x, y) = G^{(\kappa)}(y, x)$ of the Helmholtz Green kernel. -/
lemma helmholtzGreen_symm (κ : ℂ) (x y : Euclid3) :
    helmholtzGreen κ x y = helmholtzGreen κ y x := by
  simp only [helmholtzGreen_def, norm_sub_rev]

/-- Symmetry $G^{(0)}(x, y) = G^{(0)}(y, x)$ of the static Green kernel. -/
lemma staticGreen_symm (x y : Euclid3) : staticGreen x y = staticGreen y x := by
  simp only [staticGreen_def, norm_sub_rev]

/-- Symmetry $G_{\mathrm{ext}}^{(\kappa)}(x, y) = G_{\mathrm{ext}}^{(\kappa)}(y, x)$ of the
static-extracted Green kernel. -/
lemma extractedGreen_symm (κ : ℂ) (x y : Euclid3) :
    extractedGreen κ x y = extractedGreen κ y x := by
  simp only [extractedGreen_def, norm_sub_rev]

/-- Dimensionless static-extracted gradient factor
$g(z) = (1 + iz)(e^{-iz} - 1) + iz$. -/
noncomputable def extractedGradFactor (z : ℂ) : ℂ :=
  (1 + Complex.I * z) * (Complex.exp (-Complex.I * z) - 1) + Complex.I * z

/-- Definitional expansion of `extractedGradFactor`. -/
lemma extractedGradFactor_def (z : ℂ) :
    extractedGradFactor z =
      (1 + Complex.I * z) * (Complex.exp (-Complex.I * z) - 1) + Complex.I * z := by
  rfl

/-- At $z = 0$, the static-extracted gradient factor vanishes. -/
@[simp, grind =]
lemma extractedGradFactor_zero : extractedGradFactor 0 = 0 := by
  simp [extractedGradFactor_def]

/-- Algebraic identity $(1 + iz) e^{-iz} - 1 = g(z)$. -/
lemma one_add_I_mul_exp_sub_one (z : ℂ) :
    (1 + Complex.I * z) * Complex.exp (-Complex.I * z) - 1 = extractedGradFactor z := by
  rw [extractedGradFactor_def]
  ring

/-- Explicit spatial gradient expression for the three-dimensional Helmholtz Green kernel,
$-\frac{1}{4\pi \|x - y\|^3} (1 + i\kappa \|x - y\|) e^{-i\kappa \|x - y\|} (x - y)$. -/
noncomputable def helmholtzGreenGrad (κ : ℂ) (x y : Euclid3) : Vec3C :=
  (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
    ((1 + Complex.I * κ * (‖x - y‖ : ℂ)) * Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)))) •
    realToVec3C (x - y)

/-- Definitional expansion of `helmholtzGreenGrad`. -/
lemma helmholtzGreenGrad_def (κ : ℂ) (x y : Euclid3) :
    helmholtzGreenGrad κ x y =
      (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
        ((1 + Complex.I * κ * (‖x - y‖ : ℂ)) *
          Complex.exp (-Complex.I * κ * (‖x - y‖ : ℂ)))) •
        realToVec3C (x - y) := by
  rfl

/-- Explicit spatial gradient expression for the three-dimensional static Green kernel,
$-\frac{1}{4\pi \|x - y\|^3} (x - y)$. -/
noncomputable def staticGreenGrad (x y : Euclid3) : Vec3C :=
  (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3))) • realToVec3C (x - y)

/-- Definitional expansion of `staticGreenGrad`. -/
lemma staticGreenGrad_def (x y : Euclid3) :
    staticGreenGrad x y =
      (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3))) • realToVec3C (x - y) := by
  rfl

/-- Explicit spatial gradient expression for the static-extracted Helmholtz Green kernel,
$-\frac{1}{4\pi \|x - y\|^3} g(\kappa \|x - y\|) (x - y)$. -/
noncomputable def extractedGreenGrad (κ : ℂ) (x y : Euclid3) : Vec3C :=
  (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
    extractedGradFactor (κ * (‖x - y‖ : ℂ))) • realToVec3C (x - y)

/-- Definitional expansion of `extractedGreenGrad`. -/
lemma extractedGreenGrad_def (κ : ℂ) (x y : Euclid3) :
    extractedGreenGrad κ x y =
      (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
        extractedGradFactor (κ * (‖x - y‖ : ℂ))) • realToVec3C (x - y) := by
  rfl

/-- Diagonal vanishing of `helmholtzGreenGrad`. -/
@[simp, grind =]
lemma helmholtzGreenGrad_self (κ : ℂ) (x : Euclid3) : helmholtzGreenGrad κ x x = 0 := by
  simp [helmholtzGreenGrad_def]

/-- Diagonal vanishing of `staticGreenGrad`. -/
@[simp, grind =]
lemma staticGreenGrad_self (x : Euclid3) : staticGreenGrad x x = 0 := by
  simp [staticGreenGrad_def]

/-- Diagonal vanishing of `extractedGreenGrad`. -/
@[simp, grind =]
lemma extractedGreenGrad_self (κ : ℂ) (x : Euclid3) : extractedGreenGrad κ x x = 0 := by
  simp [extractedGreenGrad_def]

/-- At zero wavenumber, `helmholtzGreenGrad` reduces to `staticGreenGrad`. -/
@[simp, grind =]
lemma helmholtzGreenGrad_zero (x y : Euclid3) :
    helmholtzGreenGrad 0 x y = staticGreenGrad x y := by
  simp [helmholtzGreenGrad_def, staticGreenGrad_def]

/-- At zero wavenumber, `extractedGreenGrad` vanishes identically. -/
@[simp, grind =]
lemma extractedGreenGrad_zero (x y : Euclid3) : extractedGreenGrad 0 x y = 0 := by
  simp [extractedGreenGrad_def]

/-- Static extraction identity for the explicit Green-kernel gradients:
$\nabla_x G^{(\kappa)}(x, y) - \nabla_x G^{(0)}(x, y)
= \nabla_x G_{\mathrm{ext}}^{(\kappa)}(x, y)$. -/
@[simp, grind =]
theorem helmholtzGreenGrad_sub_staticGreenGrad (κ : ℂ) (x y : Euclid3) :
    helmholtzGreenGrad κ x y - staticGreenGrad x y = extractedGreenGrad κ x y := by
  rw [helmholtzGreenGrad_def, staticGreenGrad_def, extractedGreenGrad_def, ← sub_smul]
  congr 1
  have hfac := one_add_I_mul_exp_sub_one (κ * (‖x - y‖ : ℂ))
  have hmul : Complex.I * (κ * (‖x - y‖ : ℂ)) = Complex.I * κ * (‖x - y‖ : ℂ) := by ring
  have hneg : -Complex.I * (κ * (‖x - y‖ : ℂ)) = -Complex.I * κ * (‖x - y‖ : ℂ) := by ring
  rw [hmul, hneg] at hfac
  rw [← hfac]
  ring

/-- Antisymmetry $\nabla_x G^{(\kappa)}(y, x) = -\nabla_x G^{(\kappa)}(x, y)$. -/
lemma helmholtzGreenGrad_symm (κ : ℂ) (x y : Euclid3) :
    helmholtzGreenGrad κ y x = -helmholtzGreenGrad κ x y := by
  ext j
  simp only [helmholtzGreenGrad_def, norm_sub_rev, PiLp.smul_apply, PiLp.neg_apply,
    realToVec3C_apply, PiLp.sub_apply, smul_eq_mul, Complex.ofReal_sub]
  ring

/-- Antisymmetry $\nabla_x G^{(0)}(y, x) = -\nabla_x G^{(0)}(x, y)$. -/
lemma staticGreenGrad_symm (x y : Euclid3) : staticGreenGrad y x = -staticGreenGrad x y := by
  simpa using helmholtzGreenGrad_symm 0 x y

/-- Antisymmetry
$\nabla_x G_{\mathrm{ext}}^{(\kappa)}(y, x) = -\nabla_x G_{\mathrm{ext}}^{(\kappa)}(x, y)$. -/
lemma extractedGreenGrad_symm (κ : ℂ) (x y : Euclid3) :
    extractedGreenGrad κ y x = -extractedGreenGrad κ x y := by
  rw [← helmholtzGreenGrad_sub_staticGreenGrad, ← helmholtzGreenGrad_sub_staticGreenGrad,
    helmholtzGreenGrad_symm, staticGreenGrad_symm, neg_sub_neg, neg_sub]

end GreenKernel

/-! ### Exact Classical Spatial Gradients Away from the Diagonal -/

section GreenKernelGradient

private lemma hasFDerivAt_norm_sub {x y : Euclid3} (hxy : x ≠ y) :
    HasFDerivAt (fun p : Euclid3 ↦ ‖p - y‖)
      ((‖x - y‖⁻¹ : ℝ) • innerSL ℝ (x - y)) x := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsub
  have hsq : HasFDerivAt (fun p : Euclid3 ↦ ‖p - y‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ Euclid3 - 0)) x :=
    ((hasFDerivAt_id x).sub (hasFDerivAt_const y x)).norm_sq
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x - y‖ ^ 2))) (‖x - y‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have hfun : Real.sqrt ∘ (fun p : Euclid3 ↦ ‖p - y‖ ^ 2) = fun p : Euclid3 ↦ ‖p - y‖ := by
    ext p
    exact Real.sqrt_sq (norm_nonneg (p - y))
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    sub_zero, Real.sqrt_sq hnorm_pos.le, smul_eq_mul]
  field_simp [hnorm_pos.ne']
  ring

private lemma classicalGradScalar3C_radial {f : ℝ → ℂ} {f' : ℂ} {x y : Euclid3} (hxy : x ≠ y)
    (hf : HasDerivAt f f' ‖x - y‖) :
    classicalGradScalar3C (fun p ↦ f ‖p - y‖) x =
      (f' / (‖x - y‖ : ℂ)) • realToVec3C (x - y) := by
  have hnorm : HasFDerivAt (fun p : Euclid3 ↦ ‖p - y‖)
      ((‖x - y‖⁻¹ : ℝ) • innerSL ℝ (x - y)) x := hasFDerivAt_norm_sub hxy
  have hcomp : HasFDerivAt (fun p : Euclid3 ↦ f ‖p - y‖)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f').comp
        ((‖x - y‖⁻¹ : ℝ) • innerSL ℝ (x - y))) x :=
    hf.hasFDerivAt.comp x hnorm
  ext j
  rw [classicalGradScalar3C_apply, partialDerivComplex_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, PiLp.smul_apply,
    realToVec3C_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

private lemma hasDerivAt_helmholtzRadial (κ : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-Complex.I * κ * (t : ℂ)) / (4 * (Real.pi : ℂ) * (t : ℂ)))
      (-(1 / (4 * (Real.pi : ℂ) * (r : ℂ) ^ 2)) *
        ((1 + Complex.I * κ * (r : ℂ)) * Complex.exp (-Complex.I * κ * (r : ℂ)))) r := by
  have hcast : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
  have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * κ * (t : ℂ)) (-Complex.I * κ) r := by
    simpa using hcast.const_mul (-Complex.I * κ)
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * κ * (t : ℂ)))
      (Complex.exp (-Complex.I * κ * (r : ℂ)) * (-Complex.I * κ)) r := harg.cexp
  have hden : HasDerivAt (fun t : ℝ ↦ 4 * (Real.pi : ℂ) * (t : ℂ)) (4 * (Real.pi : ℂ)) r := by
    simpa using hcast.const_mul (4 * (Real.pi : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hden_ne : 4 * (Real.pi : ℂ) * (r : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) hrC
  convert hexp.div hden hden_ne using 1
  field_simp [hpi, hrC]
  ring

/-- Exact classical spatial gradient of the three-dimensional Helmholtz Green kernel away from
the diagonal: $\nabla_x G^{(\kappa)}(x, y)$ equals `helmholtzGreenGrad κ x y` for $x \ne y$. -/
theorem classicalGradScalar3C_helmholtzGreen (κ : ℂ) {x y : Euclid3} (hxy : x ≠ y) :
    classicalGradScalar3C (fun p ↦ helmholtzGreen κ p y) x = helmholtzGreenGrad κ x y := by
  have hr : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hrC : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hgrad := classicalGradScalar3C_radial hxy (hasDerivAt_helmholtzRadial κ hr)
  rw [show (fun p ↦ helmholtzGreen κ p y) =
      fun p ↦ Complex.exp (-Complex.I * κ * (‖p - y‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖p - y‖ : ℂ)) from rfl,
    hgrad, helmholtzGreenGrad_def]
  congr 1
  field_simp [hpi, hrC]

/-- Exact classical spatial gradient of the three-dimensional static Green kernel away from the
diagonal: $\nabla_x G^{(0)}(x, y)$ equals `staticGreenGrad x y` for $x \ne y$. -/
theorem classicalGradScalar3C_staticGreen {x y : Euclid3} (hxy : x ≠ y) :
    classicalGradScalar3C (fun p ↦ staticGreen p y) x = staticGreenGrad x y := by
  simpa only [helmholtzGreen_zero, helmholtzGreenGrad_zero] using
    classicalGradScalar3C_helmholtzGreen 0 hxy

/-- Exact classical spatial gradient of the static-extracted Helmholtz Green kernel away from the
diagonal: $\nabla_x G_{\mathrm{ext}}^{(\kappa)}(x, y)$ equals `extractedGreenGrad κ x y` for
$x \ne y$. -/
theorem classicalGradScalar3C_extractedGreen (κ : ℂ) {x y : Euclid3} (hxy : x ≠ y) :
    classicalGradScalar3C (fun p ↦ extractedGreen κ p y) x = extractedGreenGrad κ x y := by
  have hr : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hsub := (hasDerivAt_helmholtzRadial κ hr).sub (hasDerivAt_helmholtzRadial 0 hr)
  have hrad := classicalGradScalar3C_radial hxy hsub
  have hfun : (fun p : Euclid3 ↦ extractedGreen κ p y) =
      fun p : Euclid3 ↦
        ((fun t : ℝ ↦ Complex.exp (-Complex.I * κ * (t : ℂ)) / (4 * (Real.pi : ℂ) * (t : ℂ))) -
          fun t : ℝ ↦ Complex.exp (-Complex.I * 0 * (t : ℂ)) /
            (4 * (Real.pi : ℂ) * (t : ℂ))) ‖p - y‖ := by
    ext p
    simp [extractedGreen_def, sub_div]
  rw [hfun, hrad, ← helmholtzGreenGrad_sub_staticGreenGrad,
    helmholtzGreenGrad_def, staticGreenGrad_def, ← sub_smul]
  congr 1
  have hrC : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one]
  field_simp [hpi, hrC]

end GreenKernelGradient

/-! ### Sharp Low-Frequency Remainder Bounds and Asymptotics -/

section LowFrequencyBounds

private lemma norm_cexp_neg_I_mul_real (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-t)

private lemma norm_le_of_hasDerivAt_bound {F F' : ℝ → ℂ} {C : ℝ} {n : ℕ}
    (hF0 : F 0 = 0) (hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t) (hcont : Continuous F')
    (hbound : ∀ t : ℝ, ‖F' t‖ ≤ C * |t| ^ n) (z : ℝ) :
    ‖F z‖ ≤ C * |z| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hint_ftc : ∫ t in (0 : ℝ)..z, F' t = F z - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable _ _)
  rw [hF0, sub_zero] at hint_ftc
  rw [← hint_ftc]
  rcases le_total 0 z with hz | hz
  · have h1 : ‖∫ t in (0 : ℝ)..z, F' t‖ ≤ ∫ t in (0 : ℝ)..z, ‖F' t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hz
    have h2 : ∫ t in (0 : ℝ)..z, ‖F' t‖ ≤ ∫ t in (0 : ℝ)..z, C * t ^ n := by
      refine intervalIntegral.integral_mono_on hz (hcont.norm.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _) fun t ht ↦ ?_
      simpa only [abs_of_nonneg ht.1] using hbound t
    have h3 : ∫ t in (0 : ℝ)..z, C * t ^ n = C * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, mul_div_assoc, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg hz]
    linarith
  · rw [intervalIntegral.integral_symm, norm_neg]
    have h1 : ‖∫ t in z..(0 : ℝ), F' t‖ ≤ ∫ t in z..(0 : ℝ), ‖F' t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hz
    have h2 : ∫ t in z..(0 : ℝ), ‖F' t‖ ≤ ∫ t in z..(0 : ℝ), C * (-t) ^ n := by
      refine intervalIntegral.integral_mono_on hz (hcont.norm.intervalIntegrable _ _)
        ((continuous_const.mul ((continuous_neg).pow n)).intervalIntegrable _ _) fun t ht ↦ ?_
      simpa only [abs_of_nonpos ht.2] using hbound t
    have h3 : ∫ t in z..(0 : ℝ), C * (-t) ^ n = C * (-z) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun s : ℝ ↦ s ^ n), neg_zero, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, mul_div_assoc, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonpos hz]
    linarith

private lemma norm_cexp_neg_I_sub_one_le (z : ℝ) :
    ‖Complex.exp (-Complex.I * (z : ℂ)) - 1‖ ≤ |z| := by
  have h := norm_le_of_hasDerivAt_bound
    (F := fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) - 1)
    (F' := fun t : ℝ ↦ -Complex.I * Complex.exp (-Complex.I * (t : ℂ)))
    (C := 1) (n := 0)
    (by simp)
    (fun t ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)
      convert (harg.cexp).sub_const 1 using 1
      ring)
    (by fun_prop)
    (fun t ↦ by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul, pow_zero]
      exact (norm_cexp_neg_I_mul_real t).le)
    z
  simpa using h

private lemma norm_cexp_neg_I_sub_one_add_I_le (z : ℝ) :
    ‖Complex.exp (-Complex.I * (z : ℂ)) - 1 + Complex.I * (z : ℂ)‖ ≤ z ^ 2 / 2 := by
  have h := norm_le_of_hasDerivAt_bound
    (F := fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) - 1 + Complex.I * (t : ℂ))
    (F' := fun t : ℝ ↦ -Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) - 1))
    (C := 1) (n := 1)
    (by simp)
    (fun t ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
      convert ((harg.cexp).sub_const 1).add hlin using 1
      ring)
    (by fun_prop)
    (fun t ↦ by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul, pow_one]
      exact norm_cexp_neg_I_sub_one_le t)
    z
  norm_num [sq_abs] at h
  rw [← neg_mul] at h
  exact h

/-- Exact derivative $g'(z) = z e^{-iz}$ of the static-extracted gradient factor
$g(z) = (1 + iz)(e^{-iz} - 1) + iz$ for real $z \in \mathbb{R}$. -/
theorem hasDerivAt_extractedGradFactor (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ extractedGradFactor (t : ℂ))
      ((z : ℂ) * Complex.exp (-Complex.I * (z : ℂ))) z := by
  have hcast : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) z := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Complex.I * (t : ℂ)) Complex.I z := by
    simpa using (hcast.const_mul Complex.I).const_add 1
  have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ)) (-Complex.I) z := by
    simpa using hcast.const_mul (-Complex.I)
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) - 1)
      (Complex.exp (-Complex.I * (z : ℂ)) * (-Complex.I)) z :=
    (harg.cexp).sub_const 1
  have h3 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I z := by
    simpa using hcast.const_mul Complex.I
  have hmul := (h1.mul h2).add h3
  have hfun : (fun t : ℝ ↦ extractedGradFactor (t : ℂ)) =
      fun t : ℝ ↦ (1 + Complex.I * (t : ℂ)) * (Complex.exp (-Complex.I * (t : ℂ)) - 1) +
        Complex.I * (t : ℂ) := rfl
  rw [hfun]
  convert hmul using 1
  calc
    (z : ℂ) * Complex.exp (-Complex.I * (z : ℂ))
        = (z : ℂ) * Complex.exp (-Complex.I * (z : ℂ)) * (-(Complex.I * Complex.I)) := by
          rw [Complex.I_mul_I]
          ring
    _ = Complex.I * (Complex.exp (-Complex.I * (z : ℂ)) - 1) +
          (1 + Complex.I * (z : ℂ)) * (Complex.exp (-Complex.I * (z : ℂ)) * -Complex.I) +
          Complex.I := by ring

/-- Sharp quadratic bound $|g(z)| \le z^2 / 2$ for the static-extracted gradient factor on
$\mathbb{R}$. -/
theorem norm_extractedGradFactor_le (z : ℝ) : ‖extractedGradFactor (z : ℂ)‖ ≤ z ^ 2 / 2 := by
  have h := norm_le_of_hasDerivAt_bound
    (F := fun t : ℝ ↦ extractedGradFactor (t : ℂ))
    (F' := fun t : ℝ ↦ (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ)))
    (C := 1) (n := 1)
    (by simp)
    hasDerivAt_extractedGradFactor
    (by fun_prop)
    (fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul, pow_one,
        norm_cexp_neg_I_mul_real, mul_one])
    z
  norm_num [sq_abs] at h
  exact h

/-- Sharp cubic remainder bound $|g(z) - z^2 / 2| \le |z|^3 / 3$ for the static-extracted gradient
factor on $\mathbb{R}$. -/
theorem norm_extractedGradFactor_sub_half_sq_le (z : ℝ) :
    ‖extractedGradFactor (z : ℂ) - (z : ℂ) ^ 2 / 2‖ ≤ |z| ^ 3 / 3 := by
  have h := norm_le_of_hasDerivAt_bound
    (F := fun t : ℝ ↦ extractedGradFactor (t : ℂ) - (t : ℂ) ^ 2 / 2)
    (F' := fun t : ℝ ↦ (t : ℂ) * (Complex.exp (-Complex.I * (t : ℂ)) - 1))
    (C := 1) (n := 2)
    (by simp)
    (fun t ↦ by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 / 2) (t : ℂ) t := by
        have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ) ^ (2 - 1) * 1) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).pow 2
        convert hpow.div_const 2 using 1
        ring
      convert (hasDerivAt_extractedGradFactor t).sub hsq using 1
      ring)
    (by fun_prop)
    (fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul, sq]
      exact mul_le_mul_of_nonneg_left (norm_cexp_neg_I_sub_one_le t) (abs_nonneg t))
    z
  norm_num at h
  exact h

/-- Sharp quartic Taylor remainder bound
$|(1 + iz)e^{-iz} - (1 + z^2 / 2 - i z^3 / 3)| \le z^4 / 8$ for real $z \in \mathbb{R}$. -/
theorem norm_helmholtzGradFactor_taylor_le (z : ℝ) :
    ‖(1 + Complex.I * (z : ℂ)) * Complex.exp (-Complex.I * (z : ℂ)) -
      (1 + (z : ℂ) ^ 2 / 2 - Complex.I * (z : ℂ) ^ 3 / 3)‖ ≤ z ^ 4 / 8 := by
  have h := norm_le_of_hasDerivAt_bound
    (F := fun t : ℝ ↦ (1 + Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) -
      (1 + (t : ℂ) ^ 2 / 2 - Complex.I * (t : ℂ) ^ 3 / 3))
    (F' := fun t : ℝ ↦ (t : ℂ) * (Complex.exp (-Complex.I * (t : ℂ)) - 1 + Complex.I * (t : ℂ)))
    (C := 1 / 2) (n := 3)
    (by simp)
    (fun t ↦ by
      have hrew : (fun s : ℝ ↦ (1 + Complex.I * (s : ℂ)) * Complex.exp (-Complex.I * (s : ℂ)) -
          (1 + (s : ℂ) ^ 2 / 2 - Complex.I * (s : ℂ) ^ 3 / 3)) =
          fun s : ℝ ↦ extractedGradFactor (s : ℂ) - (s : ℂ) ^ 2 / 2 +
            Complex.I * (s : ℂ) ^ 3 / 3 := by
        ext s
        rw [← one_add_I_mul_exp_sub_one]
        ring
      rw [hrew]
      have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 / 2) (t : ℂ) t := by
        have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ) ^ (2 - 1) * 1) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).pow 2
        convert hpow.div_const 2 using 1
        ring
      have hcu : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) ^ 3 / 3)
          (Complex.I * (t : ℂ) ^ 2) t := by
        have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 3) (3 * (t : ℂ) ^ (3 - 1) * 1) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).pow 3
        convert (hpow.const_mul Complex.I).div_const 3 using 1
        ring
      convert ((hasDerivAt_extractedGradFactor t).sub hsq).add hcu using 1
      ring)
    (by fun_prop)
    (fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle := mul_le_mul_of_nonneg_left (norm_cexp_neg_I_sub_one_add_I_le t) (abs_nonneg t)
      have heq : |t| * (t ^ 2 / 2) = 1 / 2 * |t| ^ 3 := by
        rw [← sq_abs t]
        ring
      linarith)
    z
  have h4 : |z| ^ (3 + 1) = z ^ 4 := by
    rw [show 3 + 1 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  norm_num [h4] at h
  rw [← neg_mul] at h
  linarith

/-- Distance-independent uniform low-frequency bound
$\|\nabla_x G_{\mathrm{ext}}^{(\kappa)}(x, y)\|_2 \le \kappa^2 / (8\pi)$ for every real
$\kappa \in \mathbb{R}$ and $x \ne y$ in $\mathbb{R}^3$. -/
theorem norm_extractedGreenGrad_le (κ : ℝ) {x y : Euclid3} (hxy : x ≠ y) :
    ‖extractedGreenGrad (κ : ℂ) x y‖ ≤ κ ^ 2 / (8 * Real.pi) := by
  have hR : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [extractedGreenGrad_def, norm_smul, norm_realToVec3C, norm_mul, norm_neg, norm_div, norm_one,
    norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos hR]
  have hfac : ‖extractedGradFactor ((κ : ℂ) * (‖x - y‖ : ℂ))‖ ≤ (κ * ‖x - y‖) ^ 2 / 2 := by
    rw [← Complex.ofReal_mul]
    exact norm_extractedGradFactor_le (κ * ‖x - y‖)
  calc
    1 / (4 * Real.pi * ‖x - y‖ ^ 3) *
        ‖extractedGradFactor ((κ : ℂ) * (‖x - y‖ : ℂ))‖ * ‖x - y‖
        ≤ 1 / (4 * Real.pi * ‖x - y‖ ^ 3) * ((κ * ‖x - y‖) ^ 2 / 2) * ‖x - y‖ := by
          gcongr
    _ = κ ^ 2 / (8 * Real.pi) := by
          field_simp [hR.ne', hpi.ne']
          ring

/-- Distance-independent uniform low-frequency bound
$\|\nabla_x G_{\mathrm{ext}}^{(\kappa)}(x, y)\|_2 \le \kappa^2 / (8\pi)$ for every real
$\kappa \in \mathbb{R}$ and all $x, y \in \mathbb{R}^3$ (including the diagonal $x = y$). -/
theorem norm_extractedGreenGrad_le_all (κ : ℝ) (x y : Euclid3) :
    ‖extractedGreenGrad (κ : ℂ) x y‖ ≤ κ ^ 2 / (8 * Real.pi) := by
  by_cases hxy : x = y
  · subst hxy
    rw [extractedGreenGrad_self, norm_zero]
    exact div_nonneg (sq_nonneg κ) (mul_nonneg (by norm_num) Real.pi_pos.le)
  · exact norm_extractedGreenGrad_le κ hxy

/-- Low-frequency Taylor approximation bound for the Helmholtz Green gradient:
$\|\nabla_x G^{(\kappa)}(x, y) + \frac{x - y}{4\pi R^3}(1 + \frac{\kappa^2 R^2}{2}
- \frac{i\kappa^3 R^3}{3})\|_2 \le \kappa^4 R^2 / (32\pi)$ for real $\kappa$ and $x \ne y$. -/
theorem norm_helmholtzGreenGrad_taylor_le (κ : ℝ) {x y : Euclid3} (hxy : x ≠ y) :
    ‖helmholtzGreenGrad (κ : ℂ) x y +
      ((1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
        (1 + (κ : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 / 2 -
          Complex.I * (κ : ℂ) ^ 3 * (‖x - y‖ : ℂ) ^ 3 / 3)) • realToVec3C (x - y)‖ ≤
      κ ^ 4 * ‖x - y‖ ^ 2 / (32 * Real.pi) := by
  have hR : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [helmholtzGreenGrad_def, ← add_smul]
  have hcombine :
      -(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
          ((1 + Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ)) *
            Complex.exp (-Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ))) +
        1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3) *
          (1 + (κ : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 / 2 -
            Complex.I * (κ : ℂ) ^ 3 * (‖x - y‖ : ℂ) ^ 3 / 3) =
      -(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
        ((1 + Complex.I * ((κ * ‖x - y‖ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((κ * ‖x - y‖ : ℝ) : ℂ)) -
          (1 + ((κ * ‖x - y‖ : ℝ) : ℂ) ^ 2 / 2 -
            Complex.I * ((κ * ‖x - y‖ : ℝ) : ℂ) ^ 3 / 3)) := by
    push_cast
    ring_nf
  rw [hcombine, norm_smul, norm_realToVec3C, norm_mul, norm_neg, norm_div, norm_one, norm_mul,
    norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos hR]
  have htay := norm_helmholtzGradFactor_taylor_le (κ * ‖x - y‖)
  calc
    1 / (4 * Real.pi * ‖x - y‖ ^ 3) *
        ‖(1 + Complex.I * ((κ * ‖x - y‖ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((κ * ‖x - y‖ : ℝ) : ℂ)) -
          (1 + ((κ * ‖x - y‖ : ℝ) : ℂ) ^ 2 / 2 -
            Complex.I * ((κ * ‖x - y‖ : ℝ) : ℂ) ^ 3 / 3)‖ * ‖x - y‖
        ≤ 1 / (4 * Real.pi * ‖x - y‖ ^ 3) * ((κ * ‖x - y‖) ^ 4 / 8) * ‖x - y‖ := by
          gcongr
    _ = κ ^ 4 * ‖x - y‖ ^ 2 / (32 * Real.pi) := by
          field_simp [hR.ne', hpi.ne']
          ring

/-- Low-frequency quadratic scaling
$\nabla_x G_{\mathrm{ext}}^{(\omega / c)}(x, y) = \mathcal{O}(\omega^2)$ as $\omega \to 0^+$. -/
theorem isBigO_extractedGreenGrad_sq {c : ℝ} (hc : 0 < c) {x y : Euclid3} (hxy : x ≠ y) :
    (fun ω : ℝ ↦ extractedGreenGrad ((ω / c : ℝ) : ℂ) x y) =O[𝓝[>] (0 : ℝ)]
      (fun ω : ℝ ↦ ω ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / (8 * Real.pi * c ^ 2)) ?_
  filter_upwards with ω
  have hle := norm_extractedGreenGrad_le (ω / c) hxy
  have heq : (ω / c) ^ 2 / (8 * Real.pi) = 1 / (8 * Real.pi * c ^ 2) * ‖ω ^ 2‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
    field_simp [hc.ne', Real.pi_ne_zero]
  linarith

/-- Low-frequency linear scaling $(i\omega/c)^{-1} \nabla_x G_{\mathrm{ext}}^{(\omega / c)}(x, y)
= \mathcal{O}(\omega)$ as $\omega \to 0^+$. -/
theorem isBigO_inv_I_kappa_smul_extractedGreenGrad {c : ℝ} (hc : 0 < c) {x y : Euclid3}
    (hxy : x ≠ y) :
    (fun ω : ℝ ↦ (Complex.I * ((ω / c : ℝ) : ℂ))⁻¹ • extractedGreenGrad ((ω / c : ℝ) : ℂ) x y)
      =O[𝓝[>] (0 : ℝ)] (fun ω : ℝ ↦ ω) := by
  refine Asymptotics.IsBigO.of_bound (1 / (8 * Real.pi * c)) ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  have hκ : 0 < ω / c := div_pos hω hc
  rw [norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hκ, Real.norm_eq_abs, abs_of_pos hω]
  calc
    (ω / c)⁻¹ * ‖extractedGreenGrad ((ω / c : ℝ) : ℂ) x y‖
        ≤ (ω / c)⁻¹ * ((ω / c) ^ 2 / (8 * Real.pi)) := by
          gcongr
          exact norm_extractedGreenGrad_le (ω / c) hxy
    _ = 1 / (8 * Real.pi * c) * ω := by
          field_simp [hω.ne', hc.ne', Real.pi_ne_zero]

/-- Low-frequency quadratic scaling in the wavenumber:
$\nabla_x G_{\mathrm{ext}}^{(\kappa)}(x, y) = \mathcal{O}(\kappa^2)$ as $\kappa \to 0$. -/
theorem isBigO_extractedGreenGrad_sq_wavenumber (x y : Euclid3) :
    (fun κ : ℝ ↦ extractedGreenGrad (κ : ℂ) x y) =O[𝓝 (0 : ℝ)]
      (fun κ : ℝ ↦ κ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / (8 * Real.pi)) ?_
  filter_upwards with κ
  have hle := norm_extractedGreenGrad_le_all κ x y
  have heq : κ ^ 2 / (8 * Real.pi) = 1 / (8 * Real.pi) * ‖κ ^ 2‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg κ)]
    ring
  linarith

/-- Low-frequency linear scaling in the wavenumber:
$(i\kappa)^{-1} \nabla_x G_{\mathrm{ext}}^{(\kappa)}(x, y) = \mathcal{O}(\kappa)$ as
$\kappa \to 0$. -/
theorem isBigO_inv_I_kappa_smul_extractedGreenGrad_wavenumber (x y : Euclid3) :
    (fun κ : ℝ ↦ (Complex.I * (κ : ℂ))⁻¹ • extractedGreenGrad (κ : ℂ) x y)
      =O[𝓝 (0 : ℝ)] (fun κ : ℝ ↦ κ) := by
  refine Asymptotics.IsBigO.of_bound (1 / (8 * Real.pi)) ?_
  filter_upwards with κ
  by_cases hκ : κ = 0
  · subst hκ
    simp
  · have hpos : 0 < |κ| := abs_pos.mpr hκ
    simp only [norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      |κ|⁻¹ * ‖extractedGreenGrad (κ : ℂ) x y‖
          ≤ |κ|⁻¹ * (κ ^ 2 / (8 * Real.pi)) := by
            gcongr
            exact norm_extractedGreenGrad_le_all κ x y
      _ = (|κ|⁻¹ * |κ|) * (1 / (8 * Real.pi) * |κ|) := by
            rw [← sq_abs κ]
            ring
      _ = 1 / (8 * Real.pi) * |κ| := by
            rw [inv_mul_cancel₀ hpos.ne', one_mul]

end LowFrequencyBounds

end BoundaryElement
