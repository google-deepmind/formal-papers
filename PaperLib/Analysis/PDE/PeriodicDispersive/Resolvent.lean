/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Periodic Resolvents for Dispersive Differential Operators

This module constructs and analyzes periodic resolvent operators for first-order, second-order
Helmholtz, and fourth-order Rosenau/biharmonic differential operators on `ℝ`, together with
regularity, uniqueness, dispersive evolution equivalences, and explicit trigonometric evaluations.

## Main declarations

* **First-order periodic resolvents (complex and real)**:
  `PeriodicDispersive.firstOrderPeriodicResolvent`,
  `PeriodicDispersive.firstOrderPeriodicResolvent_def`,
  `PeriodicDispersive.firstOrderPeriodicResolvent_apply`,
  `PeriodicDispersive.periodic_firstOrderPeriodicResolvent`,
  `PeriodicDispersive.hasDerivAt_firstOrderPeriodicResolvent`,
  `PeriodicDispersive.contDiff_firstOrderPeriodicResolvent`,
  `PeriodicDispersive.contDiffOn_firstOrderPeriodicResolvent_prod`,
  `PeriodicDispersive.realFirstOrderResolvent`,
  `PeriodicDispersive.realFirstOrderResolvent_def`,
  `PeriodicDispersive.realFirstOrderResolvent_apply`,
  `PeriodicDispersive.periodic_realFirstOrderResolvent`,
  `PeriodicDispersive.hasDerivAt_realFirstOrderResolvent`,
  `PeriodicDispersive.contDiff_realFirstOrderResolvent`,
  `PeriodicDispersive.contDiffOn_realFirstOrderResolvent_prod`.
* **Periodic Helmholtz inverse `(1 - μ ∂ₓ²)⁻¹`**:
  `PeriodicDispersive.periodicHelmholtzInv`,
  `PeriodicDispersive.periodicHelmholtzInv_def`,
  `PeriodicDispersive.periodic_periodicHelmholtzInv`,
  `PeriodicDispersive.helmholtz_periodicHelmholtzInv`,
  `PeriodicDispersive.contDiff_periodicHelmholtzInv`,
  `PeriodicDispersive.contDiffOn_periodicHelmholtzInv_prod`,
  `PeriodicDispersive.eq_of_helmholtz_sub_eq_zero`,
  `PeriodicDispersive.eq_periodicHelmholtzInv_of_eq`,
  `PeriodicDispersive.helmholtz_evolution_iff`.
* **Periodic fourth-order Rosenau inverse `(1 + ∂ₓ⁴)⁻¹`**:
  `PeriodicDispersive.periodicBiharmonicInv`,
  `PeriodicDispersive.periodicBiharmonicInv_def`,
  `PeriodicDispersive.periodic_periodicBiharmonicInv`,
  `PeriodicDispersive.biharmonic_periodicBiharmonicInv`,
  `PeriodicDispersive.contDiff_periodicBiharmonicInv`,
  `PeriodicDispersive.contDiffOn_periodicBiharmonicInv_prod`,
  `PeriodicDispersive.eq_of_biharmonic_add_eq_zero`,
  `PeriodicDispersive.eq_periodicBiharmonicInv_of_eq`,
  `PeriodicDispersive.biharmonic_evolution_iff`.
* **Exact evaluations and sharpness witnesses**:
  `PeriodicDispersive.periodicHelmholtzInv_cos`,
  `PeriodicDispersive.periodicBiharmonicInv_cos`,
  `PeriodicDispersive.exists_helmholtz_kernel_nontrivial_of_neg`.

## Source correspondence

Standard periodic resolvent calculus for dispersive partial differential equations: factorization
of `(1 - μ ∂ₓ²)⁻¹` and `(1 + ∂ₓ⁴)⁻¹` into first-order periodic resolvents
`(\zeta - \partial_x)^{-1}` with `\mathrm{Re}(\zeta) \neq 0`, convolution representation on
`[0, T]`, parametric smoothness on `I × ℝ`, and `L²`-energy uniqueness on the torus `ℝ / Tℤ`.

## References

* Qifeng Zhang, Tong Yan, Guang-hua Gao, *The energy method for high-order invariants in shallow
  water wave equations*, arXiv:2301.00990 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PeriodicDispersive

/-! ### Complex and real first-order periodic resolvents -/

/-- The complex first-order periodic resolvent `(ζ - ∂ₓ)⁻¹ f` on `T`-periodic functions. -/
def firstOrderPeriodicResolvent (ζ : ℂ) (T : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Complex.exp (ζ * x) / (1 - Complex.exp (-ζ * T))) *
    ∫ y in x..(x + T), Complex.exp (-ζ * y) * f y

/-- Definitional equality for `firstOrderPeriodicResolvent`. -/
theorem firstOrderPeriodicResolvent_def (ζ : ℂ) (T : ℝ) (f : ℝ → ℂ) :
    firstOrderPeriodicResolvent ζ T f = fun x : ℝ ↦
      (Complex.exp (ζ * x) / (1 - Complex.exp (-ζ * T))) *
        ∫ y in x..(x + T), Complex.exp (-ζ * y) * f y := by
  funext x
  rw [firstOrderPeriodicResolvent]

/-- Pointwise evaluation of `firstOrderPeriodicResolvent`. -/
@[simp, grind =]
theorem firstOrderPeriodicResolvent_apply (ζ : ℂ) (T : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    firstOrderPeriodicResolvent ζ T f x =
      (Complex.exp (ζ * x) / (1 - Complex.exp (-ζ * T))) *
        ∫ y in x..(x + T), Complex.exp (-ζ * y) * f y := by
  rw [firstOrderPeriodicResolvent]

private lemma firstOrderPeriodicResolvent_eq_convolution (ζ : ℂ) (T : ℝ) (f : ℝ → ℂ)
    (x : ℝ) :
    firstOrderPeriodicResolvent ζ T f x =
      (1 - Complex.exp (-ζ * T))⁻¹ *
        ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z) := by
  rw [firstOrderPeriodicResolvent_apply]
  have hint : (∫ y in x..(x + T), Complex.exp (-ζ * y) * f y) =
      Complex.exp (-ζ * x) * ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun y : ℝ ↦ Complex.exp (-ζ * y) * f y) x (a := 0) (b := T)
    rw [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    have hexp : Complex.exp (-ζ * ((x + z : ℝ) : ℂ)) =
        Complex.exp (-ζ * x) * Complex.exp (-ζ * z) := by
      push_cast
      rw [mul_add, Complex.exp_add]
    rw [hexp, mul_assoc]
  rw [hint]
  have hzero : ζ * (x : ℂ) + -ζ * (x : ℂ) = 0 := by ring
  have hcancel : Complex.exp (ζ * x) * Complex.exp (-ζ * x) = 1 := by
    rw [← Complex.exp_add, hzero, Complex.exp_zero]
  calc
    (Complex.exp (ζ * x) / (1 - Complex.exp (-ζ * T))) *
        (Complex.exp (-ζ * x) * ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z))
      = (1 - Complex.exp (-ζ * T))⁻¹ *
          ((Complex.exp (ζ * x) * Complex.exp (-ζ * x)) *
            ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z)) := by
        ring
    _ = (1 - Complex.exp (-ζ * T))⁻¹ *
          ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z) := by
        rw [hcancel, one_mul]

private lemma periodic_firstOrderPeriodicResolvent_aux (ζ : ℂ) (T : ℝ) {f : ℝ → ℂ}
    (hper : Function.Periodic f T) :
    Function.Periodic (firstOrderPeriodicResolvent ζ T f) T := fun x ↦ by
  rw [firstOrderPeriodicResolvent_eq_convolution, firstOrderPeriodicResolvent_eq_convolution]
  have hint : (∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + T + z)) =
      ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z) :=
    intervalIntegral.integral_congr fun z _ ↦ by rw [add_right_comm, hper (x + z)]
  rw [hint]

/-- If `f : ℝ → ℂ` is `T`-periodic, then `firstOrderPeriodicResolvent ζ T f` is `T`-periodic. -/
theorem periodic_firstOrderPeriodicResolvent {ζ : ℂ} {T : ℝ} {f : ℝ → ℂ}
    (hper : Function.Periodic f T) :
    Function.Periodic (firstOrderPeriodicResolvent ζ T f) T :=
  periodic_firstOrderPeriodicResolvent_aux ζ T hper

private lemma one_sub_exp_neg_mul_ne_zero {ζ : ℂ} {T : ℝ} (hζ : ζ.re ≠ 0) (hT : T ≠ 0) :
    1 - Complex.exp (-ζ * T) ≠ 0 := by
  intro h
  have hexp : Complex.exp (-ζ * T) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖Complex.exp (-ζ * T)‖ = 1 := by rw [hexp, norm_one]
  rw [Complex.norm_exp] at hnorm
  have hre : (-ζ * (T : ℂ)).re = -ζ.re * T := by simp
  rw [hre, Real.exp_eq_one_iff] at hnorm
  exact absurd hnorm (mul_ne_zero (neg_ne_zero.mpr hζ) hT)

/-- For `ζ.re ≠ 0`, `T ≠ 0`, and `f : ℝ → ℂ` continuous and `T`-periodic,
`u = firstOrderPeriodicResolvent ζ T f` satisfies `u'(x) = ζ * u(x) - f(x)`. -/
theorem hasDerivAt_firstOrderPeriodicResolvent {ζ : ℂ} {T : ℝ}
    (hζ : ζ.re ≠ 0) (hT : T ≠ 0) {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f T) (x : ℝ) :
    HasDerivAt (firstOrderPeriodicResolvent ζ T f)
      (ζ * firstOrderPeriodicResolvent ζ T f x - f x) x := by
  set g : ℝ → ℂ := fun y ↦ Complex.exp (-ζ * y) * f y
  have hg : Continuous g := by fun_prop
  set H : ℝ → ℂ := fun y ↦ ∫ t in y..(y + T), g t
  have hH_eq : H = fun y ↦ (∫ t in (0 : ℝ)..(y + T), g t) - ∫ t in (0 : ℝ)..y, g t := by
    ext y
    exact (intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable 0 (y + T)) (hg.intervalIntegrable 0 y)).symm
  have hG1 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..(y + T), g t) (g (x + T)) x := by
    have hbase := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (x + T))
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hshift : HasDerivAt (fun y : ℝ ↦ y + T) 1 x := by
      simpa using (hasDerivAt_id x).add_const T
    have hcomp := hbase.scomp x hshift
    simpa [Function.comp_def] using hcomp
  have hG2 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hg_shift : g (x + T) = Complex.exp (-ζ * T) * g x := by
    simp only [g, hper x]
    have hexp : Complex.exp (-ζ * ((x + T : ℝ) : ℂ)) =
        Complex.exp (-ζ * T) * Complex.exp (-ζ * x) := by
      push_cast
      rw [mul_add, Complex.exp_add, mul_comm (Complex.exp (-ζ * x))]
    rw [hexp, mul_assoc]
  have hH : HasDerivAt H (-(1 - Complex.exp (-ζ * T)) * g x) x := by
    rw [hH_eq]
    refine (hG1.sub hG2).congr_deriv ?_
    rw [hg_shift]
    ring
  have hexp_deriv : HasDerivAt (fun y : ℝ ↦ Complex.exp (ζ * y))
      (ζ * Complex.exp (ζ * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ ζ * (y : ℂ)) ζ x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ζ
    simpa [mul_comm] using hlin.cexp
  set c : ℂ := 1 - Complex.exp (-ζ * T)
  have hc : c ≠ 0 := one_sub_exp_neg_mul_ne_zero hζ hT
  have hres_eq : firstOrderPeriodicResolvent ζ T f =
      fun y : ℝ ↦ (Complex.exp (ζ * y) / c) * H y := by
    ext y
    exact firstOrderPeriodicResolvent_apply ζ T f y
  rw [hres_eq]
  refine ((hexp_deriv.div_const c).mul hH).congr_deriv ?_
  have hzero : ζ * (x : ℂ) + -ζ * (x : ℂ) = 0 := by ring
  have hexp_cancel : Complex.exp (ζ * x) * Complex.exp (-ζ * x) = 1 := by
    rw [← Complex.exp_add, hzero, Complex.exp_zero]
  have hterm2 : (Complex.exp (ζ * x) / c) * (-c * g x) = -f x := by
    calc
      (Complex.exp (ζ * x) / c) * (-c * g x)
        = -(c / c) * ((Complex.exp (ζ * x) * Complex.exp (-ζ * x)) * f x) := by
          dsimp only [g]
          ring
      _ = -f x := by
          rw [div_self hc, hexp_cancel]
          ring
  dsimp only
  rw [hterm2]
  ring

/-- If `f : ℝ → ℂ` is `C^n` and `T`-periodic with `ζ.re ≠ 0` and `T ≠ 0`, then
`firstOrderPeriodicResolvent ζ T f` is `C^(n + 1)`. -/
theorem contDiff_firstOrderPeriodicResolvent {n : ℕ} {ζ : ℂ} {T : ℝ}
    (hζ : ζ.re ≠ 0) (hT : T ≠ 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ n f) (hper : Function.Periodic f T) :
    ContDiff ℝ (n + 1) (firstOrderPeriodicResolvent ζ T f) := by
  have hderiv := hasDerivAt_firstOrderPeriodicResolvent hζ hT hf.continuous hper
  have hdiff : Differentiable ℝ (firstOrderPeriodicResolvent ζ T f) :=
    fun x ↦ (hderiv x).differentiableAt
  have hderiv_eq : deriv (firstOrderPeriodicResolvent ζ T f) =
      fun x ↦ ζ * firstOrderPeriodicResolvent ζ T f x - f x :=
    funext fun x ↦ (hderiv x).deriv
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, contDiff_one_iff_deriv]
    refine ⟨hdiff, ?_⟩
    rw [hderiv_eq]
    exact (continuous_const.mul hdiff.continuous).sub hf.continuous
  | succ n ih =>
    have ih' : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (firstOrderPeriodicResolvent ζ T f) := by
      simpa using ih (hf.of_le (by exact_mod_cast Nat.le_succ n))
    rw [contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
    rw [hderiv_eq]
    exact (contDiff_const.mul ih').sub hf

private lemma contDiffOn_integral_unitInterval {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {G : (ℝ × ℝ) × ℝ → ℂ}
    (hG : ContDiffOn ℝ n G ((I ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, G (p, s)) (I ×ˢ Set.univ) := by
  have hres : ContDiffOn ℝ (n : ℕ∞)
      (fun p : ℝ × ℝ ↦
        ∫ s : unitInterval, (1 : ℝ) • G (p, s.val) ∂(volume : Measure unitInterval))
      (I ×ˢ Set.univ) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (E := ℝ × ℝ) (P := ℝ) (n := (n : ℕ∞))
      (μ := (volume : Measure unitInterval)) (g := fun _ : unitInterval ↦ (1 : ℝ))
      (F := G) (W := (I ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ))
      (integrable_const (1 : ℝ)) continuous_subtypeVal
      ((hI.prod isOpen_univ).prod isOpen_univ)
      (hG.of_le (by exact_mod_cast le_rfl)) (fun p hp _ ↦ ⟨hp, Set.mem_univ _⟩)
  refine (hres.congr fun p _ ↦ ?_).of_le (by exact_mod_cast le_rfl)
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
  simp only [one_smul]

/-- If `Function.uncurry u` is `C^n` on `I ×ˢ Set.univ` with `I` open and `T ≠ 0`, then
`(t, x) ↦ firstOrderPeriodicResolvent ζ T (u t) x` is `C^n` on `I ×ˢ Set.univ`. -/
theorem contDiffOn_firstOrderPeriodicResolvent_prod {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {ζ : ℂ} {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ firstOrderPeriodicResolvent ζ T (u p.1) p.2)
      (I ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × ℝ ↦ firstOrderPeriodicResolvent ζ T (u p.1) p.2) =
      fun p : ℝ × ℝ ↦ ((1 - Complex.exp (-ζ * T))⁻¹ * (T : ℂ)) *
        ∫ s in (0 : ℝ)..1, Complex.exp (-ζ * ((T * s : ℝ) : ℂ)) * u p.1 (p.2 + T * s) := by
    ext p
    rw [firstOrderPeriodicResolvent_eq_convolution]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun z : ℝ ↦ Complex.exp (-ζ * z) * u p.1 (p.2 + z)) hT (a := 0) (b := 1)
    rw [mul_zero, mul_one] at hsub
    rw [hsub, Complex.real_smul, Complex.ofReal_inv]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
    rw [mul_assoc, ← mul_assoc (T : ℂ), mul_inv_cancel₀ hT_ne, one_mul]
  rw [heq]
  set W : Set ((ℝ × ℝ) × ℝ) := (I ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)
  set G : (ℝ × ℝ) × ℝ → ℂ := fun q ↦
    Complex.exp (-ζ * ((T * q.2 : ℝ) : ℂ)) * u q.1.1 (q.1.2 + T * q.2)
  have hmap : ContDiff ℝ ⊤ (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 + T * q.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))
  have hmap_on : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 + T * q.2)) W :=
    hmap.contDiffOn.of_le le_top
  have hu_comp : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ u q.1.1 (q.1.2 + T * q.2)) W :=
    hu.comp hmap_on fun q hq ↦ ⟨hq.1.1, Set.mem_univ _⟩
  have hexp : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ Complex.exp (-ζ * ((T * q.2 : ℝ) : ℂ))) W :=
    (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)))).contDiffOn.of_le le_top
  have hG : ContDiffOn ℝ n G W := hexp.mul hu_comp
  exact contDiffOn_const.mul (contDiffOn_integral_unitInterval hI hG)

/-- The real first-order periodic resolvent `(r - ∂ₓ)⁻¹ f` on `T`-periodic real functions. -/
def realFirstOrderResolvent (r T : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (firstOrderPeriodicResolvent (r : ℂ) T (fun y ↦ (f y : ℂ)) x).re

/-- Definitional equality for `realFirstOrderResolvent`. -/
theorem realFirstOrderResolvent_def (r T : ℝ) (f : ℝ → ℝ) :
    realFirstOrderResolvent r T f = fun x ↦
      (firstOrderPeriodicResolvent (r : ℂ) T (fun y ↦ (f y : ℂ)) x).re := by
  funext x
  rw [realFirstOrderResolvent]

/-- Pointwise evaluation of `realFirstOrderResolvent`. -/
@[simp, grind =]
theorem realFirstOrderResolvent_apply (r T : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    realFirstOrderResolvent r T f x =
      (firstOrderPeriodicResolvent (r : ℂ) T (fun y ↦ (f y : ℂ)) x).re := by
  rw [realFirstOrderResolvent]

private lemma periodic_realFirstOrderResolvent_aux (r T : ℝ) {f : ℝ → ℝ}
    (hper : Function.Periodic f T) :
    Function.Periodic (realFirstOrderResolvent r T f) T := fun x ↦ by
  simp only [realFirstOrderResolvent_apply]
  rw [periodic_firstOrderPeriodicResolvent_aux (r : ℂ) T (fun y ↦ by simp [hper y]) x]

/-- If `f : ℝ → ℝ` is `T`-periodic, then `realFirstOrderResolvent r T f` is `T`-periodic. -/
theorem periodic_realFirstOrderResolvent {r T : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f T) :
    Function.Periodic (realFirstOrderResolvent r T f) T :=
  periodic_realFirstOrderResolvent_aux r T hper

/-- For `r ≠ 0`, `T ≠ 0`, and `f : ℝ → ℝ` continuous and `T`-periodic,
`u = realFirstOrderResolvent r T f` satisfies `u'(x) = r * u(x) - f(x)`. -/
theorem hasDerivAt_realFirstOrderResolvent {r T : ℝ} (hr : r ≠ 0) (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f T) (x : ℝ) :
    HasDerivAt (realFirstOrderResolvent r T f)
      (r * realFirstOrderResolvent r T f x - f x) x := by
  have hr_re : ((r : ℂ)).re ≠ 0 := by simpa using hr
  set gC : ℝ → ℂ := firstOrderPeriodicResolvent (r : ℂ) T (fun z ↦ (f z : ℂ))
  have hc : HasDerivAt gC ((r : ℂ) * gC x - (f x : ℂ)) x :=
    hasDerivAt_firstOrderPeriodicResolvent hr_re hT
      (Complex.continuous_ofReal.comp hf) (fun y ↦ by simp [hper y]) x
  have hre : HasDerivAt (fun y ↦ (gC y).re) (((r : ℂ) * gC x - (f x : ℂ)).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have heq : (fun y ↦ (gC y).re) = realFirstOrderResolvent r T f :=
    (realFirstOrderResolvent_def r T f).symm
  rw [heq] at hre
  refine hre.congr_deriv ?_
  simp [gC]

/-- If `f : ℝ → ℝ` is `C^n` and `T`-periodic with `r ≠ 0` and `T ≠ 0`, then
`realFirstOrderResolvent r T f` is `C^(n + 1)`. -/
theorem contDiff_realFirstOrderResolvent {n : ℕ} {r T : ℝ} (hr : r ≠ 0) (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (hper : Function.Periodic f T) :
    ContDiff ℝ (n + 1) (realFirstOrderResolvent r T f) := by
  have hr_re : ((r : ℂ)).re ≠ 0 := by simpa using hr
  have hc := contDiff_firstOrderPeriodicResolvent (n := n) hr_re hT
    (Complex.ofRealCLM.contDiff.comp hf) (fun y ↦ by simp [hper y])
  rw [realFirstOrderResolvent_def]
  exact Complex.reCLM.contDiff.comp hc

/-- If `Function.uncurry u` is `C^n` on `I ×ˢ Set.univ` with `I` open and `T ≠ 0`, then
`(t, x) ↦ realFirstOrderResolvent r T (u t) x` is `C^n` on `I ×ˢ Set.univ`. -/
theorem contDiffOn_realFirstOrderResolvent_prod {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {r T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ realFirstOrderResolvent r T (u p.1) p.2)
      (I ×ˢ Set.univ) := by
  have huC : ContDiffOn ℝ n (Function.uncurry fun t x ↦ (u t x : ℂ)) (I ×ˢ Set.univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hu
  have hc := contDiffOn_firstOrderPeriodicResolvent_prod (n := n) hI (ζ := (r : ℂ)) hT huC
  simp_rw [realFirstOrderResolvent_apply]
  exact Complex.reCLM.contDiff.comp_contDiffOn hc

/-! ### Periodic Helmholtz inverse `(1 - μ ∂ₓ²)⁻¹` -/

/-- The periodic Helmholtz inverse `(1 - μ ∂ₓ²)⁻¹ f` on `T`-periodic functions for `μ > 0`,
defined by composing `realFirstOrderResolvent (-r) T` and `realFirstOrderResolvent r T` with
`r = (Real.sqrt μ)⁻¹`. -/
def periodicHelmholtzInv (μ T : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let r := (Real.sqrt μ)⁻¹
  (-μ⁻¹) * realFirstOrderResolvent r T (realFirstOrderResolvent (-r) T f) x

/-- Definitional equality for `periodicHelmholtzInv`. -/
theorem periodicHelmholtzInv_def (μ T : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodicHelmholtzInv μ T f x =
      -μ⁻¹ * realFirstOrderResolvent (Real.sqrt μ)⁻¹ T
        (realFirstOrderResolvent (-(Real.sqrt μ)⁻¹) T f) x := by
  rw [periodicHelmholtzInv]

/-- If `f : ℝ → ℝ` is `T`-periodic, then `periodicHelmholtzInv μ T f` is `T`-periodic. -/
theorem periodic_periodicHelmholtzInv {μ T : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f T) :
    Function.Periodic (periodicHelmholtzInv μ T f) T := fun x ↦ by
  simp only [periodicHelmholtzInv_def]
  rw [periodic_realFirstOrderResolvent_aux _ T
    (periodic_realFirstOrderResolvent_aux _ T hper) x]

/-- For `0 < μ`, `T ≠ 0`, and `f : ℝ → ℝ` continuous and `T`-periodic,
`u = periodicHelmholtzInv μ T f` satisfies `u(x) - μ * u''(x) = f(x)`. -/
theorem helmholtz_periodicHelmholtzInv {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f T) (x : ℝ) :
    periodicHelmholtzInv μ T f x - μ * iteratedDeriv 2 (periodicHelmholtzInv μ T f) x = f x := by
  set r : ℝ := (Real.sqrt μ)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'
  set g : ℝ → ℝ := realFirstOrderResolvent (-r) T f
  have hg_cd : ContDiff ℝ 1 g :=
    contDiff_realFirstOrderResolvent (neg_ne_zero.mpr hr) hT (contDiff_zero.mpr hf) hper
  have hg_per : Function.Periodic g T := periodic_realFirstOrderResolvent hper
  have hg_deriv : ∀ y, HasDerivAt g (-r * g y - f y) y :=
    hasDerivAt_realFirstOrderResolvent (neg_ne_zero.mpr hr) hT hf hper
  set w : ℝ → ℝ := realFirstOrderResolvent r T g
  have hw_deriv : ∀ y, HasDerivAt w (r * w y - g y) y :=
    hasDerivAt_realFirstOrderResolvent hr hT hg_cd.continuous hg_per
  have hw_d2 : HasDerivAt (deriv w) (r * (r * w x - g x) - (-r * g x - f x)) x := by
    have hdw_eq : deriv w = fun y ↦ r * w y - g y := funext fun y ↦ (hw_deriv y).deriv
    rw [hdw_eq]
    exact ((hw_deriv x).const_mul r).sub (hg_deriv x)
  have hw_it2 : iteratedDeriv 2 w x = r ^ 2 * w x + f x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hw_d2.deriv]
    ring
  have hu_eq : periodicHelmholtzInv μ T f = fun y ↦ -μ⁻¹ * w y := by
    ext y
    exact periodicHelmholtzInv_def μ T f y
  rw [hu_eq]
  have hit2 : iteratedDeriv 2 (fun y ↦ -μ⁻¹ * w y) x = -μ⁻¹ * iteratedDeriv 2 w x :=
    iteratedDeriv_const_mul_field (-μ⁻¹) w
  rw [hit2, hw_it2]
  have hr2 : r ^ 2 = μ⁻¹ := by
    simp only [r, inv_pow, Real.sq_sqrt hμ.le]
  rw [hr2]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  field_simp [hμ_ne]
  ring

/-- If `f : ℝ → ℝ` is `C^n` and `T`-periodic with `0 < μ` and `T ≠ 0`, then
`periodicHelmholtzInv μ T f` is `C^(n + 2)`. -/
theorem contDiff_periodicHelmholtzInv {n : ℕ} {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (hper : Function.Periodic f T) :
    ContDiff ℝ (n + 2) (periodicHelmholtzInv μ T f) := by
  set r : ℝ := (Real.sqrt μ)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'
  set g : ℝ → ℝ := realFirstOrderResolvent (-r) T f
  have hg_cd : ContDiff ℝ (n + 1) g :=
    contDiff_realFirstOrderResolvent (neg_ne_zero.mpr hr) hT hf hper
  have hg_per : Function.Periodic g T := periodic_realFirstOrderResolvent hper
  have hw_cd : ContDiff ℝ ((n + 1 : ℕ) + 1) (realFirstOrderResolvent r T g) :=
    contDiff_realFirstOrderResolvent (n := n + 1) hr hT hg_cd hg_per
  have hu_eq : periodicHelmholtzInv μ T f = fun y ↦ -μ⁻¹ * realFirstOrderResolvent r T g y := by
    ext y
    exact periodicHelmholtzInv_def μ T f y
  rw [hu_eq]
  have hcast : ((n : WithTop ℕ∞) + 2) = (((n + 1 : ℕ) : WithTop ℕ∞) + 1) := by
    push_cast
    ring
  rw [hcast]
  exact contDiff_const.mul hw_cd

/-- If `Function.uncurry u` is `C^n` on `I ×ˢ Set.univ` with `I` open and `T ≠ 0`, then
`(t, x) ↦ periodicHelmholtzInv μ T (u t) x` is `C^n` on `I ×ˢ Set.univ`. -/
theorem contDiffOn_periodicHelmholtzInv_prod {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {μ T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ periodicHelmholtzInv μ T (u p.1) p.2) (I ×ˢ Set.univ) := by
  set r : ℝ := (Real.sqrt μ)⁻¹
  set v : ℝ → ℝ → ℝ := fun t x ↦ realFirstOrderResolvent (-r) T (u t) x
  have hv_cd : ContDiffOn ℝ n (Function.uncurry v) (I ×ˢ Set.univ) :=
    contDiffOn_realFirstOrderResolvent_prod hI hT hu
  have hw_cd : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ realFirstOrderResolvent r T (v p.1) p.2)
      (I ×ˢ Set.univ) :=
    contDiffOn_realFirstOrderResolvent_prod hI hT hv_cd
  have hu_eq : (fun p : ℝ × ℝ ↦ periodicHelmholtzInv μ T (u p.1) p.2) =
      fun p : ℝ × ℝ ↦ -μ⁻¹ * realFirstOrderResolvent r T (v p.1) p.2 := by
    ext p
    exact periodicHelmholtzInv_def μ T (u p.1) p.2
  rw [hu_eq]
  exact contDiffOn_const.mul hw_cd

private lemma periodic_eq_zero_of_integral_sq_add_nonneg_eq_zero {g h : ℝ → ℝ} {T : ℝ}
    (hT_pos : 0 < T) (hg_cont : Continuous g) (hh_cont : Continuous h)
    (hper : Function.Periodic g T) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hint : ∫ x in (0 : ℝ)..T, (g x ^ 2 + h x) = 0) :
    g = 0 := by
  have hsum_cont : Continuous (fun x ↦ g x ^ 2 + h x) := (hg_cont.pow 2).add hh_cont
  have h_ae : (fun x ↦ g x ^ 2 + h x) =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 := by
    refine (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ add_nonneg (sq_nonneg _) (hh_nonneg x))
      hsum_cont.integrableOn_Ioc).mp ?_
    rwa [← intervalIntegral.integral_of_le hT_pos.le]
  have h_eqOn : Set.EqOn (fun x ↦ g x ^ 2 + h x) 0 (Set.Ioc 0 T) :=
    MeasureTheory.Measure.eqOn_Ioc_of_ae_eq volume h_ae hsum_cont.continuousOn continuousOn_const
  ext x
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ioc hT_pos x 0
  rw [zero_add] at hy
  have hy0 : g y ^ 2 + h y = 0 := h_eqOn hy
  have hgy2 : g y ^ 2 ≤ 0 := by linarith [hh_nonneg y]
  have hgy : g y = 0 := sq_eq_zero_iff.mp (le_antisymm hgy2 (sq_nonneg _))
  exact hxy.trans hgy

/-- Uniqueness for the periodic Helmholtz equation `(1 - μ ∂ₓ²) g = 0` on `C²` `T`-periodic
functions when `0 < μ` and `T ≠ 0`. -/
theorem eq_of_helmholtz_sub_eq_zero {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hper : Function.Periodic g T)
    (heq : ∀ x, g x - μ * iteratedDeriv 2 g x = 0) :
    g = 0 := by
  wlog hT_pos : 0 < T
  · have hT_neg : 0 < -T := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hT_pos) hT)
    exact this hμ hT_neg.ne' hg hper.neg heq hT_neg
  have hint_eq := intervalIntegral_helmholtz_self_eq (μ := μ) hg hper
  have hint_lhs : (∫ x in (0 : ℝ)..T, (g x - μ * iteratedDeriv 2 g x) * g x) = 0 := by
    simp [heq]
  have hd1 : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.continuous_iteratedDeriv 1 (by norm_num)
  exact periodic_eq_zero_of_integral_sq_add_nonneg_eq_zero hT_pos hg.continuous
    ((hd1.pow 2).const_mul μ) hper (fun x ↦ mul_nonneg hμ.le (sq_nonneg _))
    (hint_eq.symm.trans hint_lhs)

/-- Characterization of `periodicHelmholtzInv`: any `C²` `T`-periodic solution of `g - μ g'' = f`
with `0 < μ` and `T ≠ 0` equals `periodicHelmholtzInv μ T f`. -/
theorem eq_periodicHelmholtzInv_of_eq {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0)
    {g f : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hper : Function.Periodic g T)
    (heq : ∀ x, g x - μ * iteratedDeriv 2 g x = f x) :
    g = periodicHelmholtzInv μ T f := by
  have hf_eq : f = fun x ↦ g x - μ * iteratedDeriv 2 g x := funext fun x ↦ (heq x).symm
  have hd2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 le_rfl
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact hg.continuous.sub (hd2.const_mul μ)
  have hf_per : Function.Periodic f T := by
    rw [hf_eq]
    exact fun x ↦ by simp [hper x, (hper.iteratedDeriv 2) x]
  set w : ℝ → ℝ := periodicHelmholtzInv μ T f
  have hw_cd : ContDiff ℝ 2 w :=
    contDiff_periodicHelmholtzInv (n := 0) hμ hT (contDiff_zero.mpr hf_cont) hf_per
  have hw_per : Function.Periodic w T := periodic_periodicHelmholtzInv hf_per
  have hw_eq : ∀ x, w x - μ * iteratedDeriv 2 w x = f x :=
    helmholtz_periodicHelmholtzInv hμ hT hf_cont hf_per
  have hdiff_zero : g - w = 0 := by
    refine eq_of_helmholtz_sub_eq_zero hμ hT (hg.sub hw_cd) (hper.sub hw_per) fun x ↦ ?_
    have hit2 : iteratedDeriv 2 (g - w) x = iteratedDeriv 2 g x - iteratedDeriv 2 w x :=
      iteratedDeriv_sub hg.contDiffAt hw_cd.contDiffAt
    simp only [Pi.sub_apply, hit2]
    linarith [heq x, hw_eq x]
  exact sub_eq_zero.mp hdiff_zero

private lemma contDiff_deriv_fst_of_contDiffOn {m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ (m + 1) (Function.uncurry u) (I ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (fun x ↦ deriv (fun s ↦ u s x) t) := by
  have hW : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  have hu' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (Function.uncurry u) (I ×ˢ Set.univ) := by
    exact_mod_cast hu
  have hfderiv : ContDiffOn ℝ m
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) (I ×ˢ Set.univ) :=
    (hu'.fderiv_of_isOpen hW le_rfl).clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hslice_on : ContDiffOn ℝ m
      (fun x : ℝ ↦ fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) Set.univ :=
    hfderiv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ ↦ ⟨ht, Set.mem_univ x⟩
  refine contDiffOn_univ.mp (hslice_on.congr fun x _ ↦ ?_)
  have hdiff : DifferentiableAt ℝ (Function.uncurry u) (t, x) :=
    (hu.differentiableOn (by simp) (t, x) ⟨ht, Set.mem_univ x⟩).differentiableAt
      (hW.mem_nhds ⟨ht, Set.mem_univ x⟩)
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma periodic_deriv_fst {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hper : ∀ t, Function.Periodic (u t) T) (t : ℝ) :
    Function.Periodic (fun x ↦ deriv (fun s ↦ u s x) t) T := fun x ↦ by
  simp only [hper _ x]

/-- Dispersive evolution equivalence for the periodic Helmholtz operator: on an open time interval
`I`, `(1 - μ ∂ₓ²) u_t + f_x = 0` is equivalent to `u_t + ∂ₓ (1 - μ ∂ₓ²)⁻¹ f = 0`. -/
theorem helmholtz_evolution_iff {I : Set ℝ} (hI : IsOpen I) {μ T : ℝ} (hμ : 0 < μ)
    (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hperu : ∀ t, Function.Periodic (u t) T)
    {f : ℝ → ℝ → ℝ} (hf : ∀ t ∈ I, ContDiff ℝ 1 (f t))
    (hperf : ∀ t, Function.Periodic (f t) T) {t : ℝ} (ht : t ∈ I) :
    (∀ x, deriv (fun s ↦ u s x) t - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
        deriv (f t) x = 0) ↔
      (∀ x, deriv (fun s ↦ u s x) t + deriv (periodicHelmholtzInv μ T (f t)) x = 0) := by
  set u_t : ℝ → ℝ := fun x ↦ deriv (fun s ↦ u s x) t
  have hu_cd : ContDiff ℝ 2 u_t := contDiff_deriv_fst_of_contDiffOn hI hu ht
  have hu_per : Function.Periodic u_t T := periodic_deriv_fst hperu t
  have hcomm : ∀ x, deriv (fun s ↦ iteratedDeriv 2 (u s) x) t = iteratedDeriv 2 u_t x :=
    fun x ↦ (hasDerivAt_iteratedDeriv_snd_of_contDiffOn hI hu ht x).deriv
  set w : ℝ → ℝ := periodicHelmholtzInv μ T (f t)
  have hw_cd : ContDiff ℝ 3 w :=
    contDiff_periodicHelmholtzInv (n := 1) hμ hT (hf t ht) (hperf t)
  have hw_per : Function.Periodic w T := periodic_periodicHelmholtzInv (hperf t)
  have hw_eq : (w - fun y ↦ μ * iteratedDeriv 2 w y) = f t :=
    funext (helmholtz_periodicHelmholtzInv hμ hT (hf t ht).continuous (hperf t))
  set w' : ℝ → ℝ := deriv w
  have hw'_cd : ContDiff ℝ 2 w' := hw_cd.deriv'
  have hw'_per : Function.Periodic w' T := hw_per.deriv
  have hw'_eq : ∀ x, w' x - μ * iteratedDeriv 2 w' x = deriv (f t) x := fun x ↦ by
    have h1 : HasDerivAt w (w' x) x :=
      (hw_cd.differentiable (by norm_num) x).hasDerivAt
    have h2_eq : iteratedDeriv 2 w' x = deriv (iteratedDeriv 2 w) x := by
      rw [← iteratedDeriv_succ', iteratedDeriv_succ]
    have h2 : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 2 w' x) x := by
      rw [h2_eq]
      exact (hw_cd.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
    have h12 := (h1.sub (h2.const_mul μ)).deriv
    rw [hw_eq] at h12
    exact h12.symm
  set v : ℝ → ℝ := u_t + w'
  have hv_cd : ContDiff ℝ 2 v := hu_cd.add hw'_cd
  have hv_per : Function.Periodic v T := hu_per.add hw'_per
  have hv_eq : ∀ x, v x - μ * iteratedDeriv 2 v x =
      u_t x - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t + deriv (f t) x := fun x ↦ by
    have hit2 : iteratedDeriv 2 v x = iteratedDeriv 2 u_t x + iteratedDeriv 2 w' x :=
      iteratedDeriv_add hu_cd.contDiffAt hw'_cd.contDiffAt
    simp only [v, Pi.add_apply, hit2, hcomm x]
    linarith [hw'_eq x]
  constructor
  · intro h x
    have hv_zero : v = 0 := eq_of_helmholtz_sub_eq_zero hμ hT hv_cd hv_per fun y ↦ by
      rw [hv_eq y]
      exact h y
    exact congr_fun hv_zero x
  · intro h x
    have hv_zero : v = 0 := funext h
    have hv_sub : v x - μ * iteratedDeriv 2 v x = 0 := by
      simp [hv_zero]
    rwa [hv_eq x] at hv_sub

/-! ### Periodic fourth-order Rosenau inverse `(1 + ∂ₓ⁴)⁻¹` -/

/-- The periodic fourth-order Rosenau/biharmonic inverse `(1 + ∂ₓ⁴)⁻¹ f` on `T`-periodic
functions, defined via composing `firstOrderPeriodicResolvent` across the four fourth roots of
`-1`. -/
def periodicBiharmonicInv (T : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  let ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  (firstOrderPeriodicResolvent ζ₁ T
    (firstOrderPeriodicResolvent (-ζ₁) T
      (firstOrderPeriodicResolvent ζ₀ T
        (firstOrderPeriodicResolvent (-ζ₀) T (fun y ↦ (f y : ℂ))))) x).re

/-- Definitional equality for `periodicBiharmonicInv`. -/
theorem periodicBiharmonicInv_def (T : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodicBiharmonicInv T f x =
      (firstOrderPeriodicResolvent ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩ T
        (firstOrderPeriodicResolvent (-⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩) T
          (firstOrderPeriodicResolvent ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩ T
            (firstOrderPeriodicResolvent (-⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩) T
              (fun y ↦ (f y : ℂ))))) x).re := by
  rw [periodicBiharmonicInv]

/-- If `f : ℝ → ℝ` is `T`-periodic, then `periodicBiharmonicInv T f` is `T`-periodic. -/
theorem periodic_periodicBiharmonicInv {T : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f T) :
    Function.Periodic (periodicBiharmonicInv T f) T := fun x ↦ by
  set ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  set ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  have h0 : Function.Periodic (fun y ↦ (f y : ℂ)) T := fun y ↦ by
    dsimp only
    rw [hper y]
  have h1 := periodic_firstOrderPeriodicResolvent_aux (-ζ₀) T h0
  have h2 := periodic_firstOrderPeriodicResolvent_aux ζ₀ T h1
  have h3 := periodic_firstOrderPeriodicResolvent_aux (-ζ₁) T h2
  have h4 := periodic_firstOrderPeriodicResolvent_aux ζ₁ T h3
  rw [periodicBiharmonicInv_def, periodicBiharmonicInv_def]
  exact congrArg Complex.re (h4 x)

private lemma secondOrderComplexResolvent_spec {k : ℕ} {ζ : ℂ} {T : ℝ}
    (hζ : ζ.re ≠ 0) (hT : T ≠ 0) {h : ℝ → ℂ}
    (hh_cd : ContDiff ℝ k h) (hh_per : Function.Periodic h T) :
    let v := firstOrderPeriodicResolvent ζ T (firstOrderPeriodicResolvent (-ζ) T h)
    ContDiff ℝ (k + 2) v ∧ Function.Periodic v T ∧
      ∀ x, iteratedDeriv 2 v x = ζ ^ 2 * v x + h x := by
  set g : ℝ → ℂ := firstOrderPeriodicResolvent (-ζ) T h
  have hnegζ : (-ζ).re ≠ 0 := by simp [hζ]
  have hg_cd : ContDiff ℝ (k + 1) g :=
    contDiff_firstOrderPeriodicResolvent hnegζ hT hh_cd hh_per
  have hg_per : Function.Periodic g T :=
    periodic_firstOrderPeriodicResolvent hh_per
  have hg_deriv : ∀ y, HasDerivAt g (-ζ * g y - h y) y :=
    hasDerivAt_firstOrderPeriodicResolvent hnegζ hT hh_cd.continuous hh_per
  set v : ℝ → ℂ := firstOrderPeriodicResolvent ζ T g
  have hv_cd : ContDiff ℝ (k + 2) v := by
    have hcast : ((k : WithTop ℕ∞) + 2) = (((k + 1 : ℕ) : WithTop ℕ∞) + 1) := by
      push_cast
      ring
    rw [hcast]
    exact contDiff_firstOrderPeriodicResolvent (n := k + 1) hζ hT hg_cd hg_per
  have hv_per : Function.Periodic v T :=
    periodic_firstOrderPeriodicResolvent hg_per
  have hv_deriv : ∀ y, HasDerivAt v (ζ * v y - g y) y :=
    hasDerivAt_firstOrderPeriodicResolvent hζ hT hg_cd.continuous hg_per
  refine ⟨hv_cd, hv_per, fun x ↦ ?_⟩
  have hv_d2 : HasDerivAt (deriv v) (ζ * (ζ * v x - g x) - (-ζ * g x - h x)) x := by
    have hdv_eq : deriv v = fun y ↦ ζ * v y - g y := funext fun y ↦ (hv_deriv y).deriv
    rw [hdv_eq]
    exact ((hv_deriv x).const_mul ζ).sub (hg_deriv x)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hv_d2.deriv]
  ring

private lemma zeta0_sq :
    (⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩ : ℂ) ^ 2 = Complex.I := by
  rw [sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re]
    ring
  · simp only [Complex.mul_im, one_div, Complex.I_im]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num

private lemma zeta1_sq :
    (⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩ : ℂ) ^ 2 = -Complex.I := by
  rw [sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.neg_re, Complex.I_re]
    ring
  · simp only [Complex.mul_im, one_div, Complex.neg_im, Complex.I_im]
    ring_nf
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num

private lemma iteratedDeriv_re {k : ℕ} {w : ℝ → ℂ} (hw : ContDiff ℝ k w) (x : ℝ) :
    iteratedDeriv k (fun y ↦ (w y).re) x = (iteratedDeriv k w x).re := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hw_k : ContDiff ℝ k w := hw.of_le (by exact_mod_cast Nat.le_succ k)
    have hit_eq : iteratedDeriv k (fun y ↦ (w y).re) = fun y ↦ (iteratedDeriv k w y).re :=
      funext fun y ↦ ih hw_k y
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hit_eq]
    have hdiff : HasDerivAt (iteratedDeriv k w) (deriv (iteratedDeriv k w) x) x :=
      (hw.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) x).hasDerivAt
    have hre : HasDerivAt (fun y ↦ (iteratedDeriv k w y).re)
        (deriv (iteratedDeriv k w) x).re x := by
      convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiff <;> rfl
    exact hre.deriv

/-- For `T ≠ 0` and `f : ℝ → ℝ` continuous and `T`-periodic, `u = periodicBiharmonicInv T f`
satisfies `u(x) + u''''(x) = f(x)`. -/
theorem biharmonic_periodicBiharmonicInv {T : ℝ} (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f T) (x : ℝ) :
    periodicBiharmonicInv T f x + iteratedDeriv 4 (periodicBiharmonicInv T f) x = f x := by
  set ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  set ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  have hζ₀ : ζ₀.re ≠ 0 := by positivity
  have hζ₁ : ζ₁.re ≠ 0 := neg_ne_zero.mpr (by positivity)
  set F : ℝ → ℂ := fun y ↦ (f y : ℂ)
  have hF_cd : ContDiff ℝ 0 F := contDiff_zero.mpr (Complex.continuous_ofReal.comp hf)
  have hF_per : Function.Periodic F T := fun y ↦ by simp [F, hper y]
  obtain ⟨hv_cd, hv_per, hv_eq⟩ := secondOrderComplexResolvent_spec hζ₀ hT hF_cd hF_per
  set v : ℝ → ℂ := firstOrderPeriodicResolvent ζ₀ T (firstOrderPeriodicResolvent (-ζ₀) T F)
  obtain ⟨hw_cd, _, hw_eq⟩ := secondOrderComplexResolvent_spec hζ₁ hT hv_cd hv_per
  set w : ℝ → ℂ := firstOrderPeriodicResolvent ζ₁ T (firstOrderPeriodicResolvent (-ζ₁) T v)
  have hw_it4 : iteratedDeriv 4 w x = -w x + F x := by
    have hit_split : iteratedDeriv 4 w x = iteratedDeriv 2 (iteratedDeriv 2 w) x := by
      simp only [iteratedDeriv_eq_iterate]
      rfl
    have hit2_eq : iteratedDeriv 2 w = fun y ↦ -Complex.I * w y + v y := by
      ext y
      rw [hw_eq y, zeta1_sq]
    rw [hit_split, hit2_eq]
    have hw2 : ContDiff ℝ 2 w := hw_cd.of_le (by norm_num)
    have hv2 : ContDiff ℝ 2 v := hv_cd
    rw [iteratedDeriv_fun_add (contDiff_const.mul hw2).contDiffAt hv2.contDiffAt,
      iteratedDeriv_const_mul_field (-Complex.I) w]
    rw [hw_eq x, hv_eq x, zeta0_sq, zeta1_sq]
    ring_nf
    simp [Complex.I_sq]
  have hu_eq : periodicBiharmonicInv T f = fun y ↦ (w y).re := by
    ext y
    exact periodicBiharmonicInv_def T f y
  rw [hu_eq, iteratedDeriv_re hw_cd x, ← Complex.add_re, add_comm (w x), hw_it4]
  dsimp only [F]
  simp

/-- If `f : ℝ → ℝ` is `C^n` and `T`-periodic with `T ≠ 0`, then `periodicBiharmonicInv T f` is
`C^(n + 4)`. -/
theorem contDiff_periodicBiharmonicInv {n : ℕ} {T : ℝ} (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (hper : Function.Periodic f T) :
    ContDiff ℝ (n + 4) (periodicBiharmonicInv T f) := by
  set ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  set ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  have hζ₀ : ζ₀.re ≠ 0 := by positivity
  have hζ₁ : ζ₁.re ≠ 0 := neg_ne_zero.mpr (by positivity)
  set F : ℝ → ℂ := fun y ↦ (f y : ℂ)
  have hF_cd : ContDiff ℝ n F := Complex.ofRealCLM.contDiff.comp hf
  have hF_per : Function.Periodic F T := fun y ↦ by simp [F, hper y]
  obtain ⟨hv_cd, hv_per, _⟩ := secondOrderComplexResolvent_spec hζ₀ hT hF_cd hF_per
  obtain ⟨hw_cd, _, _⟩ := secondOrderComplexResolvent_spec hζ₁ hT hv_cd hv_per
  have hu_eq : periodicBiharmonicInv T f = fun y ↦
      (firstOrderPeriodicResolvent ζ₁ T (firstOrderPeriodicResolvent (-ζ₁) T
        (firstOrderPeriodicResolvent ζ₀ T (firstOrderPeriodicResolvent (-ζ₀) T F))) y).re := by
    ext y
    exact periodicBiharmonicInv_def T f y
  rw [hu_eq]
  have hcast : ((n : WithTop ℕ∞) + 4) = (((n + 2 : ℕ) : WithTop ℕ∞) + 2) := by
    push_cast
    ring
  rw [hcast]
  exact Complex.reCLM.contDiff.comp hw_cd

/-- If `Function.uncurry u` is `C^n` on `I ×ˢ Set.univ` with `I` open and `T ≠ 0`, then
`(t, x) ↦ periodicBiharmonicInv T (u t) x` is `C^n` on `I ×ˢ Set.univ`. -/
theorem contDiffOn_periodicBiharmonicInv_prod {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ periodicBiharmonicInv T (u p.1) p.2) (I ×ˢ Set.univ) := by
  set ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  set ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  have step : ∀ (ζ : ℂ) (v : ℝ → ℝ → ℂ),
      ContDiffOn ℝ n (Function.uncurry v) (I ×ˢ Set.univ) →
      ContDiffOn ℝ n (Function.uncurry fun t x ↦ firstOrderPeriodicResolvent ζ T (v t) x)
        (I ×ˢ Set.univ) :=
    fun ζ v hv ↦ contDiffOn_firstOrderPeriodicResolvent_prod hI hT hv
  have hv0 : ContDiffOn ℝ n (Function.uncurry fun t x ↦ (u t x : ℂ)) (I ×ˢ Set.univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hu
  have hv1 := step (-ζ₀) _ hv0
  have hv2 := step ζ₀ _ hv1
  have hv3 := step (-ζ₁) _ hv2
  have hv4 := step ζ₁ _ hv3
  have hu_eq : (fun p : ℝ × ℝ ↦ periodicBiharmonicInv T (u p.1) p.2) =
      fun p : ℝ × ℝ ↦
        (firstOrderPeriodicResolvent ζ₁ T (firstOrderPeriodicResolvent (-ζ₁) T
          (firstOrderPeriodicResolvent ζ₀ T (firstOrderPeriodicResolvent (-ζ₀) T
            (fun y ↦ (u p.1 y : ℂ))))) p.2).re := by
    ext p
    exact periodicBiharmonicInv_def T (u p.1) p.2
  rw [hu_eq]
  exact Complex.reCLM.contDiff.comp_contDiffOn hv4

/-- Uniqueness for the periodic biharmonic equation `(1 + ∂ₓ⁴) g = 0` on `C⁴` `T`-periodic
functions when `T ≠ 0`. -/
theorem eq_of_biharmonic_add_eq_zero {T : ℝ} (hT : T ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 4 g) (hper : Function.Periodic g T)
    (heq : ∀ x, g x + iteratedDeriv 4 g x = 0) :
    g = 0 := by
  wlog hT_pos : 0 < T
  · have hT_neg : 0 < -T := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hT_pos) hT)
    exact this hT_neg.ne' hg hper.neg heq hT_neg
  have hint_eq := intervalIntegral_biharmonic_self_eq hg hper
  have hint_lhs : (∫ x in (0 : ℝ)..T, (g x + iteratedDeriv 4 g x) * g x) = 0 := by
    simp [heq]
  have hd2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 (by norm_num)
  exact periodic_eq_zero_of_integral_sq_add_nonneg_eq_zero hT_pos hg.continuous
    (hd2.pow 2) hper (fun x ↦ sq_nonneg _) (hint_eq.symm.trans hint_lhs)

/-- Characterization of `periodicBiharmonicInv`: any `C⁴` `T`-periodic solution of `g + g'''' = f`
with `T ≠ 0` equals `periodicBiharmonicInv T f`. -/
theorem eq_periodicBiharmonicInv_of_eq {T : ℝ} (hT : T ≠ 0) {g f : ℝ → ℝ}
    (hg : ContDiff ℝ 4 g) (hper : Function.Periodic g T)
    (heq : ∀ x, g x + iteratedDeriv 4 g x = f x) :
    g = periodicBiharmonicInv T f := by
  have hf_eq : f = fun x ↦ g x + iteratedDeriv 4 g x := funext fun x ↦ (heq x).symm
  have hd4 : Continuous (iteratedDeriv 4 g) := hg.continuous_iteratedDeriv 4 le_rfl
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact hg.continuous.add hd4
  have hf_per : Function.Periodic f T := by
    rw [hf_eq]
    exact hper.add (hper.iteratedDeriv 4)
  set w : ℝ → ℝ := periodicBiharmonicInv T f
  have hw_cd : ContDiff ℝ 4 w :=
    contDiff_periodicBiharmonicInv (n := 0) hT (contDiff_zero.mpr hf_cont) hf_per
  have hw_per : Function.Periodic w T := periodic_periodicBiharmonicInv hf_per
  have hw_eq : ∀ x, w x + iteratedDeriv 4 w x = f x :=
    biharmonic_periodicBiharmonicInv hT hf_cont hf_per
  have hdiff_zero : g - w = 0 := by
    refine eq_of_biharmonic_add_eq_zero hT (hg.sub hw_cd) (hper.sub hw_per) fun x ↦ ?_
    have hit4 : iteratedDeriv 4 (g - w) x = iteratedDeriv 4 g x - iteratedDeriv 4 w x :=
      iteratedDeriv_sub hg.contDiffAt hw_cd.contDiffAt
    simp only [Pi.sub_apply, hit4]
    linarith [heq x, hw_eq x]
  exact sub_eq_zero.mp hdiff_zero

/-- Dispersive evolution equivalence for the periodic biharmonic operator: on an open time interval
`I`, `(1 + ∂ₓ⁴) u_t + f_x = 0` is equivalent to `u_t + ∂ₓ (1 + ∂ₓ⁴)⁻¹ f = 0`. -/
theorem biharmonic_evolution_iff {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 5 (Function.uncurry u) (I ×ˢ Set.univ))
    (hperu : ∀ t, Function.Periodic (u t) T)
    {f : ℝ → ℝ → ℝ} (hf : ∀ t ∈ I, ContDiff ℝ 1 (f t))
    (hperf : ∀ t, Function.Periodic (f t) T) {t : ℝ} (ht : t ∈ I) :
    (∀ x, deriv (fun s ↦ u s x) t + deriv (fun s ↦ iteratedDeriv 4 (u s) x) t +
        deriv (f t) x = 0) ↔
      (∀ x, deriv (fun s ↦ u s x) t + deriv (periodicBiharmonicInv T (f t)) x = 0) := by
  set u_t : ℝ → ℝ := fun x ↦ deriv (fun s ↦ u s x) t
  have hu_cd : ContDiff ℝ 4 u_t := contDiff_deriv_fst_of_contDiffOn hI hu ht
  have hu_per : Function.Periodic u_t T := periodic_deriv_fst hperu t
  have hcomm : ∀ x, deriv (fun s ↦ iteratedDeriv 4 (u s) x) t = iteratedDeriv 4 u_t x :=
    fun x ↦ (hasDerivAt_iteratedDeriv_snd_of_contDiffOn hI hu ht x).deriv
  set w : ℝ → ℝ := periodicBiharmonicInv T (f t)
  have hw_cd : ContDiff ℝ 5 w :=
    contDiff_periodicBiharmonicInv (n := 1) hT (hf t ht) (hperf t)
  have hw_per : Function.Periodic w T := periodic_periodicBiharmonicInv (hperf t)
  have hw_eq : (w + iteratedDeriv 4 w) = f t :=
    funext (biharmonic_periodicBiharmonicInv hT (hf t ht).continuous (hperf t))
  set w' : ℝ → ℝ := deriv w
  have hw'_cd : ContDiff ℝ 4 w' := hw_cd.deriv'
  have hw'_per : Function.Periodic w' T := hw_per.deriv
  have hw'_eq : ∀ x, w' x + iteratedDeriv 4 w' x = deriv (f t) x := fun x ↦ by
    have h1 : HasDerivAt w (w' x) x :=
      (hw_cd.differentiable (by norm_num) x).hasDerivAt
    have h4_eq : iteratedDeriv 4 w' x = deriv (iteratedDeriv 4 w) x := by
      rw [← iteratedDeriv_succ', iteratedDeriv_succ]
    have h4 : HasDerivAt (iteratedDeriv 4 w) (iteratedDeriv 4 w' x) x := by
      rw [h4_eq]
      exact (hw_cd.differentiable_iteratedDeriv 4 (by norm_num) x).hasDerivAt
    have h14 := (h1.add h4).deriv
    rw [hw_eq] at h14
    exact h14.symm
  set v : ℝ → ℝ := u_t + w'
  have hv_cd : ContDiff ℝ 4 v := hu_cd.add hw'_cd
  have hv_per : Function.Periodic v T := hu_per.add hw'_per
  have hv_eq : ∀ x, v x + iteratedDeriv 4 v x =
      u_t x + deriv (fun s ↦ iteratedDeriv 4 (u s) x) t + deriv (f t) x := fun x ↦ by
    have hit4 : iteratedDeriv 4 v x = iteratedDeriv 4 u_t x + iteratedDeriv 4 w' x :=
      iteratedDeriv_add hu_cd.contDiffAt hw'_cd.contDiffAt
    simp only [v, Pi.add_apply, hit4, hcomm x]
    linarith [hw'_eq x]
  constructor
  · intro h x
    have hv_zero : v = 0 := eq_of_biharmonic_add_eq_zero hT hv_cd hv_per fun y ↦ by
      rw [hv_eq y]
      exact h y
    exact congr_fun hv_zero x
  · intro h x
    have hv_zero : v = 0 := funext h
    have hv_add : v x + iteratedDeriv 4 v x = 0 := by
      simp [hv_zero]
    rwa [hv_eq x] at hv_add

/-! ### Exact evaluations and sharpness witnesses -/

private lemma iteratedDeriv_two_cos (x : ℝ) :
    iteratedDeriv 2 Real.cos x = -Real.cos x := by
  have h1 : deriv Real.cos = fun y ↦ -Real.sin y := funext fun y ↦ Real.deriv_cos
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv.fun_neg, Real.deriv_sin]

private lemma iteratedDeriv_four_cos (x : ℝ) :
    iteratedDeriv 4 Real.cos x = Real.cos x := by
  have hit2 : iteratedDeriv 2 Real.cos = -Real.cos := funext iteratedDeriv_two_cos
  have hsplit : iteratedDeriv 4 Real.cos x = iteratedDeriv 2 (iteratedDeriv 2 Real.cos) x := by
    simp only [iteratedDeriv_eq_iterate]
    rfl
  rw [hsplit, hit2, iteratedDeriv_neg, iteratedDeriv_two_cos, neg_neg]

/-- Exact evaluation of `periodicHelmholtzInv μ (2 * π)` on `Real.cos` for `0 < μ`. -/
theorem periodicHelmholtzInv_cos {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    periodicHelmholtzInv μ (2 * Real.pi) Real.cos x = (1 + μ)⁻¹ * Real.cos x := by
  set g : ℝ → ℝ := fun y ↦ (1 + μ)⁻¹ * Real.cos y
  have hg_cd : ContDiff ℝ 2 g := contDiff_const.mul (Real.contDiff_cos (n := 2))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun y ↦ by
    simp [g, Real.cos_periodic y]
  have hg_eq : ∀ y, g y - μ * iteratedDeriv 2 g y = Real.cos y := fun y ↦ by
    simp only [g, iteratedDeriv_const_mul_field, iteratedDeriv_two_cos]
    have h1μ : 1 + μ ≠ 0 := by positivity
    field_simp [h1μ]
    ring
  have hsol : g = periodicHelmholtzInv μ (2 * Real.pi) Real.cos :=
    eq_periodicHelmholtzInv_of_eq hμ Real.two_pi_pos.ne' hg_cd hg_per hg_eq
  exact (congr_fun hsol x).symm

/-- Exact evaluation of `periodicBiharmonicInv (2 * π)` on `Real.cos`. -/
theorem periodicBiharmonicInv_cos (x : ℝ) :
    periodicBiharmonicInv (2 * Real.pi) Real.cos x = (1 / 2) * Real.cos x := by
  set g : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * Real.cos y
  have hg_cd : ContDiff ℝ 4 g := contDiff_const.mul (Real.contDiff_cos (n := 4))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun y ↦ by
    simp [g, Real.cos_periodic y]
  have hg_eq : ∀ y, g y + iteratedDeriv 4 g y = Real.cos y := fun y ↦ by
    simp only [g, iteratedDeriv_const_mul_field, iteratedDeriv_four_cos]
    ring
  have hsol : g = periodicBiharmonicInv (2 * Real.pi) Real.cos :=
    eq_periodicBiharmonicInv_of_eq Real.two_pi_pos.ne' hg_cd hg_per hg_eq
  exact (congr_fun hsol x).symm

/-- Sharpness witness for `0 < μ`: at `μ = -1`, `1 - μ ∂ₓ² = 1 + ∂ₓ²` has a nontrivial smooth
`2π`-periodic kernel element `Real.cos`. -/
theorem exists_helmholtz_kernel_nontrivial_of_neg :
    ∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ Function.Periodic g (2 * Real.pi) ∧
      (∀ x, g x - (-1 : ℝ) * iteratedDeriv 2 g x = 0) ∧ g 0 ≠ 0 := by
  refine ⟨Real.cos, Real.contDiff_cos, Real.cos_periodic, fun x ↦ ?_, by simp⟩
  rw [iteratedDeriv_two_cos]
  ring

end PeriodicDispersive

end
