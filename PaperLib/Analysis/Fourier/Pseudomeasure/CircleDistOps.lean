/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Pseudomeasure.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Circle Operations, Smooth Multiplication, Conjugation, and Convergence for Periodic Distributions

Extends the canonical periodic test-function space `Fourier.SmoothTwoPiFun` and distribution space
`Fourier.PeriodicDist` (from `PaperLib.Analysis.Fourier.Pseudomeasure.Defs`) with algebraic
operations (`smoothOne`, `smoothMul`, `smoothConj`), weak-$\ast$ distributional convergence
(`PeriodicDist.TendstoInDist`), general-dimension Fourier pairing (`hasSum_fourierCoeffDist_mul`),
smooth multiplication (`PeriodicDist.mulSmooth`) and conjugation (`PeriodicDist.conjDist`), and
one-dimensional circle specialization (`twoPi1ToUnit`, `circleFunOfSmooth`, `smoothOfCircleFun`,
`radialSlice`, `smoothAngDeriv`, `smoothSupNorm`, `PeriodicDist.ofCircleIntegrable`).

## Main declarations

* `Fourier.twoPi1ToUnit`, `Fourier.unitToTwoPi1`, `Fourier.measurePreserving_twoPi1ToUnit`,
  `Fourier.measurePreserving_unitToTwoPi1`: 1D measure-preserving scaling isomorphism between
  `TwoPiTorus 1` and `UnitAddCircle`.
* `Fourier.smoothOne`, `Fourier.smoothMul`, `Fourier.smoothConj`, `Fourier.smoothSupNorm`:
  unit, pointwise product, conjugation, and uniform norm on `SmoothTwoPiFun d`.
* `Fourier.circleFunOfSmooth`, `Fourier.smoothOfCircleFun`, `Fourier.radialSlice`,
  `Fourier.smoothAngDeriv`, `Fourier.fourierCoeff_radialSlice`: unit-circle realization of
  `SmoothTwoPiFun 1`, angular derivatives, holomorphic radial slices, and exact $C^N$-norm
  equivalence with `TauCeti.UnitAddTorus.DerivBound`.
* `Fourier.PeriodicDist.TendstoInDist`, `Fourier.PeriodicDist.hasSum_fourierCoeffDist_mul`,
  `Fourier.PeriodicDist.mulSmooth`, `Fourier.PeriodicDist.conjDist`: weak-$\ast$ convergence,
  Fourier series pairing, smooth multiplication, coanalytic/analytic Fourier support preservation,
  and distributional conjugation.
* `Fourier.PeriodicDist.ofCircleIntegrable`,
  `Fourier.PeriodicDist.tendstoInDist_ofCircleIntegrable_of_L1`,
  `Fourier.PeriodicDist.tendstoInDist_ofCircleIntegrable_of_L2`: $L^1$/$L^2$ embeddings on
  `UnitAddCircle` into `PeriodicDist 1 E`.

## References

* Thomas Ransford, *On the coefficient formula for de Branges-Rovnyak norms*, arXiv:2605.30114
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal NNReal Real

namespace Fourier

/-! ### 1. Algebraic Operations and Uniform Norm on `SmoothTwoPiFun` -/

section SmoothOps

variable {d : ℕ}

/-- Constant `1` function as an element of `SmoothTwoPiFun d`. -/
def smoothOne : SmoothTwoPiFun d :=
  ⟨fun _ ↦ 1, mem_smoothTwoPiFun.mpr contDiff_const⟩

@[simp]
theorem coe_smoothOne : ((smoothOne : SmoothTwoPiFun d) : TwoPiTorus d → ℂ) = 1 := by rfl

/-- Pointwise multiplication on `SmoothTwoPiFun d`. -/
def smoothMul (φ ψ : SmoothTwoPiFun d) : SmoothTwoPiFun d :=
  ⟨(φ : TwoPiTorus d → ℂ) * (ψ : TwoPiTorus d → ℂ),
    (mem_smoothTwoPiFun.1 φ.property).mul (mem_smoothTwoPiFun.1 ψ.property)⟩

@[simp]
theorem coe_smoothMul (φ ψ : SmoothTwoPiFun d) :
    ((smoothMul φ ψ : SmoothTwoPiFun d) : TwoPiTorus d → ℂ) =
      (φ : TwoPiTorus d → ℂ) * (ψ : TwoPiTorus d → ℂ) := by rfl

theorem smoothMul_comm (φ ψ : SmoothTwoPiFun d) : smoothMul φ ψ = smoothMul ψ φ := by
  ext x; simp [mul_comm]

theorem smoothMul_assoc (φ ψ χ : SmoothTwoPiFun d) :
    smoothMul (smoothMul φ ψ) χ = smoothMul φ (smoothMul ψ χ) := by
  ext x; simp [mul_assoc]

theorem smoothMul_add (φ ψ₁ ψ₂ : SmoothTwoPiFun d) :
    smoothMul φ (ψ₁ + ψ₂) = smoothMul φ ψ₁ + smoothMul φ ψ₂ := by
  ext x; simp [mul_add]

theorem add_smoothMul (φ₁ φ₂ ψ : SmoothTwoPiFun d) :
    smoothMul (φ₁ + φ₂) ψ = smoothMul φ₁ ψ + smoothMul φ₂ ψ := by
  ext x; simp [add_mul]

@[simp]
theorem smoothMul_smul_right (φ : SmoothTwoPiFun d) (c : ℂ) (ψ : SmoothTwoPiFun d) :
    smoothMul φ (c • ψ) = c • smoothMul φ ψ := by
  ext x; simp [mul_left_comm]

@[simp]
theorem smul_smoothMul_left (c : ℂ) (φ ψ : SmoothTwoPiFun d) :
    smoothMul (c • φ) ψ = c • smoothMul φ ψ := by
  ext x; simp [mul_assoc]

@[simp]
theorem smoothOne_mul (φ : SmoothTwoPiFun d) : smoothMul smoothOne φ = φ := by
  ext x; simp

@[simp]
theorem smoothMul_one (φ : SmoothTwoPiFun d) : smoothMul φ smoothOne = φ := by
  ext x; simp

/-- Pointwise complex conjugation on `SmoothTwoPiFun d`. -/
def smoothConj (φ : SmoothTwoPiFun d) : SmoothTwoPiFun d :=
  ⟨fun x ↦ star ((φ : TwoPiTorus d → ℂ) x),
    Complex.conjCLE.contDiff.comp (mem_smoothTwoPiFun.1 φ.property)⟩

@[simp]
theorem coe_smoothConj (φ : SmoothTwoPiFun d) :
    ((smoothConj φ : SmoothTwoPiFun d) : TwoPiTorus d → ℂ) =
      fun x ↦ star ((φ : TwoPiTorus d → ℂ) x) := by rfl

@[simp]
theorem smoothConj_smoothConj (φ : SmoothTwoPiFun d) : smoothConj (smoothConj φ) = φ := by
  ext x; simp

@[simp]
theorem smoothConj_add (φ ψ : SmoothTwoPiFun d) :
    smoothConj (φ + ψ) = smoothConj φ + smoothConj ψ := by
  ext x; simp

@[simp]
theorem smoothConj_smul (c : ℂ) (φ : SmoothTwoPiFun d) :
    smoothConj (c • φ) = star c • smoothConj φ := by
  ext x; simp

@[simp]
theorem smoothConj_twoPiCharSmooth (k : Fin d → ℤ) :
    smoothConj (twoPiCharSmooth k) = twoPiCharSmooth (-k) := by
  ext x
  simp only [coe_smoothConj, coe_twoPiCharSmooth, Complex.star_def, twoPiChar_neg]

/-- Uniform ($L^\infty$) norm of `φ : SmoothTwoPiFun d`. -/
def smoothSupNorm (φ : SmoothTwoPiFun d) : ℝ :=
  sSup (Set.range fun x : TwoPiTorus d ↦ ‖(φ : TwoPiTorus d → ℂ) x‖)

theorem smoothSupNorm_def (φ : SmoothTwoPiFun d) :
    smoothSupNorm φ = sSup (Set.range fun x : TwoPiTorus d ↦ ‖(φ : TwoPiTorus d → ℂ) x‖) := by rfl

private lemma bddAbove_range_norm_smooth (φ : SmoothTwoPiFun d) :
    BddAbove (Set.range fun x : TwoPiTorus d ↦ ‖(φ : TwoPiTorus d → ℂ) x‖) :=
  (isCompact_range (continuous_of_mem_smoothTwoPiFun φ).norm).bddAbove

theorem norm_apply_le_smoothSupNorm (φ : SmoothTwoPiFun d) (x : TwoPiTorus d) :
    ‖(φ : TwoPiTorus d → ℂ) x‖ ≤ smoothSupNorm φ := by
  rw [smoothSupNorm_def]
  exact le_csSup (bddAbove_range_norm_smooth φ) (Set.mem_range_self x)

theorem smoothSupNorm_le_iff {φ : SmoothTwoPiFun d} {M : ℝ} :
    smoothSupNorm φ ≤ M ↔ ∀ x : TwoPiTorus d, ‖(φ : TwoPiTorus d → ℂ) x‖ ≤ M := by
  rw [smoothSupNorm_def]
  exact ⟨fun h x ↦ (le_csSup (bddAbove_range_norm_smooth φ) (Set.mem_range_self x)).trans h,
    fun h ↦ csSup_le ⟨‖(φ : TwoPiTorus d → ℂ) 0‖, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact h x)⟩

theorem smoothSupNorm_nonneg (φ : SmoothTwoPiFun d) : 0 ≤ smoothSupNorm φ :=
  (norm_nonneg ((φ : TwoPiTorus d → ℂ) 0)).trans (norm_apply_le_smoothSupNorm φ 0)

@[simp]
theorem smoothSupNorm_zero : smoothSupNorm (0 : SmoothTwoPiFun d) = 0 :=
  le_antisymm (smoothSupNorm_le_iff.mpr fun _ ↦ by simp) (smoothSupNorm_nonneg 0)

@[simp]
theorem smoothSupNorm_neg (φ : SmoothTwoPiFun d) : smoothSupNorm (-φ) = smoothSupNorm φ :=
  le_antisymm
    (smoothSupNorm_le_iff.mpr fun x ↦ by simpa using norm_apply_le_smoothSupNorm φ x)
    (smoothSupNorm_le_iff.mpr fun x ↦ by simpa using norm_apply_le_smoothSupNorm (-φ) x)

@[simp]
theorem smoothSupNorm_smoothConj (φ : SmoothTwoPiFun d) :
    smoothSupNorm (smoothConj φ) = smoothSupNorm φ :=
  le_antisymm
    (smoothSupNorm_le_iff.mpr fun x ↦ by simpa using norm_apply_le_smoothSupNorm φ x)
    (smoothSupNorm_le_iff.mpr fun x ↦ by simpa using norm_apply_le_smoothSupNorm (smoothConj φ) x)

theorem smoothSupNorm_smul (c : ℂ) (φ : SmoothTwoPiFun d) :
    smoothSupNorm (c • φ) = ‖c‖ * smoothSupNorm φ := by
  apply le_antisymm
  · refine smoothSupNorm_le_iff.mpr fun x ↦ ?_
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_smoothSupNorm φ x) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos]
      refine smoothSupNorm_le_iff.mpr fun x ↦ ?_
      rw [le_div_iff₀' hpos, ← norm_mul]
      simpa [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] using
        norm_apply_le_smoothSupNorm (c • φ) x

theorem smoothSupNorm_add_le (φ ψ : SmoothTwoPiFun d) :
    smoothSupNorm (φ + ψ) ≤ smoothSupNorm φ + smoothSupNorm ψ :=
  smoothSupNorm_le_iff.mpr fun x ↦
    (norm_add_le ((φ : TwoPiTorus d → ℂ) x) ((ψ : TwoPiTorus d → ℂ) x)).trans
      (add_le_add (norm_apply_le_smoothSupNorm φ x) (norm_apply_le_smoothSupNorm ψ x))

theorem smoothSupNorm_smoothMul_le (φ ψ : SmoothTwoPiFun d) :
    smoothSupNorm (smoothMul φ ψ) ≤ smoothSupNorm φ * smoothSupNorm ψ :=
  smoothSupNorm_le_iff.mpr fun x ↦ by
    simp only [coe_smoothMul, Pi.mul_apply, norm_mul]
    exact mul_le_mul (norm_apply_le_smoothSupNorm φ x) (norm_apply_le_smoothSupNorm ψ x)
      (norm_nonneg _) (smoothSupNorm_nonneg φ)

@[simp]
theorem smoothSupNorm_twoPiCharSmooth (k : Fin d → ℤ) :
    smoothSupNorm (twoPiCharSmooth k) = 1 :=
  le_antisymm
    (smoothSupNorm_le_iff.mpr fun x ↦ by
      rw [coe_twoPiCharSmooth, norm_twoPiChar_apply])
    (by
      have h0 := norm_apply_le_smoothSupNorm (twoPiCharSmooth k) 0
      rwa [coe_twoPiCharSmooth, norm_twoPiChar_apply] at h0)

end SmoothOps

/-! ### 2. One-Dimensional Circle Scaling, Angular Derivatives, and Radial Slices -/

section OneDimCircle

/-- Continuous additive equivalence identifying `TwoPiTorus 1` with `UnitAddCircle`. -/
def twoPi1ToUnit : TwoPiTorus 1 ≃ₜ+ UnitAddCircle where
  toAddEquiv := (twoPiToUnit 1).toAddEquiv.trans (AddEquiv.funUnique (Fin 1) UnitAddCircle)
  continuous_toFun := (continuous_apply 0).comp (twoPiToUnit 1).continuous
  continuous_invFun := (twoPiToUnit 1).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

/-- Continuous additive equivalence identifying `UnitAddCircle` with `TwoPiTorus 1`. -/
def unitToTwoPi1 : UnitAddCircle ≃ₜ+ TwoPiTorus 1 :=
  twoPi1ToUnit.symm

@[simp]
theorem twoPi1ToUnit_apply (x : TwoPiTorus 1) :
    twoPi1ToUnit x = twoPiToUnit 1 x 0 := by rfl

theorem unitToTwoPi1_eq (t : UnitAddCircle) :
    unitToTwoPi1 t = (twoPiToUnit 1).symm (fun _ ↦ t) := by rfl

@[simp]
theorem unitToTwoPi1_apply (t : UnitAddCircle) (i : Fin 1) :
    unitToTwoPi1 t i = (twoPiToUnit 1).symm (fun _ ↦ t) i := by rfl

@[simp]
theorem twoPi1ToUnit_symm : twoPi1ToUnit.symm = unitToTwoPi1 := by rfl

@[simp]
theorem unitToTwoPi1_symm : unitToTwoPi1.symm = twoPi1ToUnit := by rfl

@[simp]
theorem twoPiToUnit_unitToTwoPi1 (t : UnitAddCircle) :
    twoPiToUnit 1 (unitToTwoPi1 t) = fun _ : Fin 1 ↦ t := by
  have h : twoPi1ToUnit (unitToTwoPi1 t) = t := twoPi1ToUnit.apply_symm_apply t
  ext i
  fin_cases i
  exact h

theorem twoPi1ToUnit_unitToTwoPi1 (t : UnitAddCircle) :
    twoPi1ToUnit (unitToTwoPi1 t) = t :=
  twoPi1ToUnit.apply_symm_apply t

theorem unitToTwoPi1_twoPi1ToUnit (x : TwoPiTorus 1) :
    unitToTwoPi1 (twoPi1ToUnit x) = x :=
  twoPi1ToUnit.symm_apply_apply x

theorem unitToTwoPi1_coe (x : ℝ) :
    unitToTwoPi1 (x : UnitAddCircle) =
      fun _ : Fin 1 ↦ ((2 * π * x : ℝ) : AddCircle (2 * π)) := by
  refine twoPi1ToUnit.injective ?_
  rw [twoPi1ToUnit_unitToTwoPi1, twoPi1ToUnit_apply, twoPiToUnit_apply,
    AddCircle.equivAddCircle_apply_mk]
  have hpi : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  congr 1
  field_simp [hpi]

/-- `twoPi1ToUnit` pushes `twoPiHaarMeasure 1` forward to `AddCircle.haarAddCircle`. -/
theorem measurePreserving_twoPi1ToUnit :
    MeasurePreserving twoPi1ToUnit (twoPiHaarMeasure 1) (AddCircle.haarAddCircle (T := 1)) := by
  have h1 : MeasurePreserving (twoPiToUnit 1) (twoPiHaarMeasure 1)
      (volume : Measure (UnitAddTorus (Fin 1))) := measurePreserving_twoPiToUnit 1
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (AddCircle.haarAddCircle (T := 1)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  exact h2.comp h1

/-- `unitToTwoPi1` pushes `AddCircle.haarAddCircle` forward to `twoPiHaarMeasure 1`. -/
theorem measurePreserving_unitToTwoPi1 :
    MeasurePreserving unitToTwoPi1 (AddCircle.haarAddCircle (T := 1)) (twoPiHaarMeasure 1) := by
  let e : TwoPiTorus 1 ≃ᵐ UnitAddCircle := twoPi1ToUnit.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (twoPiHaarMeasure 1) (AddCircle.haarAddCircle (T := 1)) :=
    measurePreserving_twoPi1ToUnit
  exact he.symm

/-- View `φ : SmoothTwoPiFun 1` as a function `UnitAddCircle → ℂ`. -/
def circleFunOfSmooth (φ : SmoothTwoPiFun 1) (t : UnitAddCircle) : ℂ :=
  (φ : TwoPiTorus 1 → ℂ) (unitToTwoPi1 t)

theorem circleFunOfSmooth_def (φ : SmoothTwoPiFun 1) :
    circleFunOfSmooth φ = fun t ↦ (φ : TwoPiTorus 1 → ℂ) (unitToTwoPi1 t) := by rfl

@[simp]
theorem circleFunOfSmooth_apply (φ : SmoothTwoPiFun 1) (t : UnitAddCircle) :
    circleFunOfSmooth φ t = (φ : TwoPiTorus 1 → ℂ) (unitToTwoPi1 t) := by rfl

@[simp]
theorem circleFunOfSmooth_zero : circleFunOfSmooth (0 : SmoothTwoPiFun 1) = 0 := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_one : circleFunOfSmooth (smoothOne : SmoothTwoPiFun 1) = 1 := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_add (φ ψ : SmoothTwoPiFun 1) :
    circleFunOfSmooth (φ + ψ) = circleFunOfSmooth φ + circleFunOfSmooth ψ := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_neg (φ : SmoothTwoPiFun 1) :
    circleFunOfSmooth (-φ) = -circleFunOfSmooth φ := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_sub (φ ψ : SmoothTwoPiFun 1) :
    circleFunOfSmooth (φ - ψ) = circleFunOfSmooth φ - circleFunOfSmooth ψ := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_smul (c : ℂ) (φ : SmoothTwoPiFun 1) :
    circleFunOfSmooth (c • φ) = c • circleFunOfSmooth φ := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_mul (φ ψ : SmoothTwoPiFun 1) :
    circleFunOfSmooth (smoothMul φ ψ) = circleFunOfSmooth φ * circleFunOfSmooth ψ := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_conj (φ : SmoothTwoPiFun 1) :
    circleFunOfSmooth (smoothConj φ) = star (circleFunOfSmooth φ) := by
  ext t; simp [circleFunOfSmooth]

@[simp]
theorem circleFunOfSmooth_twoPiCharSmooth (n : ℤ) :
    circleFunOfSmooth (twoPiCharSmooth (fun _ : Fin 1 ↦ n)) =
      fun t : UnitAddCircle ↦ AddCircle.fourier (T := 1) n t := by
  ext t
  rw [circleFunOfSmooth_apply, coe_twoPiCharSmooth, twoPiChar_eq_mFourier_comp,
    twoPiToUnit_unitToTwoPi1]
  change (∏ j : Fin 1, AddCircle.fourier (T := 1) n t) = AddCircle.fourier (T := 1) n t
  simp

theorem circleFunOfSmooth_injective : Function.Injective circleFunOfSmooth := by
  intro φ ψ h
  ext x
  have h1 := congrFun h (twoPi1ToUnit x)
  simpa only [circleFunOfSmooth_apply, unitToTwoPi1_twoPi1ToUnit] using h1

theorem continuous_circleFunOfSmooth (φ : SmoothTwoPiFun 1) : Continuous (circleFunOfSmooth φ) :=
  (continuous_of_mem_smoothTwoPiFun φ).comp unitToTwoPi1.continuous

theorem integrable_circleFunOfSmooth (φ : SmoothTwoPiFun 1) :
    Integrable (circleFunOfSmooth φ) (AddCircle.haarAddCircle (T := 1)) :=
  (continuous_circleFunOfSmooth φ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem contDiff_circleFunOfSmooth_lift (φ : SmoothTwoPiFun 1) :
    ContDiff ℝ ∞ fun x : ℝ ↦ circleFunOfSmooth φ (x : UnitAddCircle) := by
  have heq : (fun x : ℝ ↦ circleFunOfSmooth φ (x : UnitAddCircle)) =
      (fun y : Fin 1 → ℝ ↦
        (smoothTwoPiLinearEquiv 1 φ : UnitAddTorus (Fin 1) → ℂ) fun i ↦ (y i : UnitAddCircle)) ∘
        fun x : ℝ ↦ fun _ : Fin 1 ↦ x := by
    funext x
    rw [Function.comp_apply, circleFunOfSmooth_apply, unitToTwoPi1_eq,
      smoothTwoPiLinearEquiv_apply]
  rw [heq]
  exact (TauCeti.UnitAddTorus.mem_smoothFunctions.1 (smoothTwoPiLinearEquiv 1 φ).property).comp
    (contDiff_pi.2 fun _ ↦ contDiff_id)

/-- Lift a smooth $1$-periodic function on `UnitAddCircle` to `SmoothTwoPiFun 1`. -/
def smoothOfCircleFun (f : UnitAddCircle → ℂ)
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f (x : UnitAddCircle)) : SmoothTwoPiFun 1 :=
  ⟨f ∘ twoPi1ToUnit, by
    rw [mem_smoothTwoPiFun]
    have heq : (fun x : Fin 1 → ℝ ↦ (f ∘ twoPi1ToUnit) fun j ↦ (x j : AddCircle (2 * π))) =
        (fun y : ℝ ↦ f (y : UnitAddCircle)) ∘ fun x : Fin 1 → ℝ ↦ x 0 * (2 * π)⁻¹ := by
      funext x
      simp [twoPi1ToUnit_apply]
    rw [heq]
    exact hf.comp ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).mul contDiff_const)⟩

@[simp]
theorem circleFunOfSmooth_smoothOfCircleFun (f : UnitAddCircle → ℂ)
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f (x : UnitAddCircle)) :
    circleFunOfSmooth (smoothOfCircleFun f hf) = f := by
  ext t; simp [circleFunOfSmooth, smoothOfCircleFun]

@[simp]
theorem smoothOfCircleFun_circleFunOfSmooth (φ : SmoothTwoPiFun 1) :
    smoothOfCircleFun (circleFunOfSmooth φ) (contDiff_circleFunOfSmooth_lift φ) = φ :=
  circleFunOfSmooth_injective (circleFunOfSmooth_smoothOfCircleFun _ _)

theorem mFourierCoeff_smoothTwoPiLinearEquiv_eq_fourierCoeff (φ : SmoothTwoPiFun 1) (n : ℤ) :
    UnitAddTorus.mFourierCoeff (smoothTwoPiLinearEquiv 1 φ : UnitAddTorus (Fin 1) → ℂ)
        (fun _ : Fin 1 ↦ n) =
      AddCircle.fourierCoeff (circleFunOfSmooth φ) n := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have heq : (fun y : UnitAddTorus (Fin 1) ↦
      UnitAddTorus.mFourier (-(fun _ : Fin 1 ↦ n)) y •
        (smoothTwoPiLinearEquiv 1 φ : UnitAddTorus (Fin 1) → ℂ) y) =
      fun y : UnitAddTorus (Fin 1) ↦
        (AddCircle.fourier (T := 1) (-n) (y 0) • circleFunOfSmooth φ (y 0)) := by
    funext y
    have hy : (twoPiToUnit 1).symm y = unitToTwoPi1 (y 0) :=
      congrArg (twoPiToUnit 1).symm (funext fun j ↦ by fin_cases j; rfl)
    rw [smoothTwoPiLinearEquiv_apply, hy, circleFunOfSmooth_apply]
    change (∏ j : Fin 1, AddCircle.fourier (T := 1) (-n) (y j)) • _ = _
    simp
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, heq,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1))
    (Fin 1)).integral_comp' (g := fun t ↦ AddCircle.fourier (T := 1) (-n) t • circleFunOfSmooth φ t)

/-- Smooth boundary slice `t ↦ f (r * e^{2π i t})` ($0 \le r < 1$) in `SmoothTwoPiFun 1`. -/
def radialSlice {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : SmoothTwoPiFun 1 :=
  smoothOfCircleFun (fun t : UnitAddCircle ↦ f ((r : ℂ) * (AddCircle.toCircle t : ℂ))) (by
    have hcdR : ContDiffOn ℝ (⊤ : ℕ∞) f (ball (0 : ℂ) 1) :=
      (((hf.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).of_le
        le_top).restrict_scalars ℝ
    let γ : ℝ → ℂ := fun x ↦ (r : ℂ) * Complex.exp ((2 * π * I) * (x : ℂ))
    have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ ↦ (r : ℂ)).mul
        (Complex.contDiff_exp.comp
          ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ ↦ 2 * π * I).mul
            Complex.ofRealCLM.contDiff))
    have hγ_mem : ∀ x : ℝ, γ x ∈ ball (0 : ℂ) 1 := fun x ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        show (2 * π * I) * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hfun : (fun x : ℝ ↦ f ((r : ℂ) * (AddCircle.toCircle (x : UnitAddCircle) : ℂ))) =
        f ∘ γ := by
      funext x; have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      rw [← AddCircle.fourier_one, AddCircle.fourier_coe_apply]; dsimp [γ]; congr 2; simp
    rw [hfun]; exact hcdR.comp_contDiff hγ_cd hγ_mem)

theorem circleFunOfSmooth_radialSlice {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    circleFunOfSmooth (radialSlice hf hr0 hr1) t = f ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
  congrFun (circleFunOfSmooth_smoothOfCircleFun _ _) t

/-- The $j$-th angular derivative $\partial_\theta^j \varphi$ of `φ : SmoothTwoPiFun 1`, realized by
iterating `smoothPartialDeriv 0`. -/
def smoothAngDeriv (j : ℕ) : SmoothTwoPiFun 1 →ₗ[ℂ] SmoothTwoPiFun 1 :=
  (smoothPartialDeriv (d := 1) 0) ^ j

@[simp]
theorem smoothAngDeriv_zero (φ : SmoothTwoPiFun 1) : smoothAngDeriv 0 φ = φ := by rfl

theorem smoothAngDeriv_succ (j : ℕ) (φ : SmoothTwoPiFun 1) :
    smoothAngDeriv (j + 1) φ = smoothPartialDeriv 0 (smoothAngDeriv j φ) := by
  change ((smoothPartialDeriv (d := 1) 0) ^ (j + 1)) φ = _
  rw [pow_succ']
  rfl

theorem smoothAngDeriv_angDeriv (i j : ℕ) (φ : SmoothTwoPiFun 1) :
    smoothAngDeriv i (smoothAngDeriv j φ) = smoothAngDeriv (i + j) φ := by
  change (((smoothPartialDeriv (d := 1) 0) ^ i) * ((smoothPartialDeriv (d := 1) 0) ^ j)) φ =
    ((smoothPartialDeriv (d := 1) 0) ^ (i + j)) φ
  rw [← pow_add]

@[simp]
theorem smoothAngDeriv_twoPiCharSmooth (j : ℕ) (n : ℤ) :
    smoothAngDeriv j (twoPiCharSmooth (fun _ : Fin 1 ↦ n)) =
      (I * (n : ℂ)) ^ j • twoPiCharSmooth (fun _ : Fin 1 ↦ n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [smoothAngDeriv_succ, ih, map_smul, smoothPartialDeriv_twoPiCharSmooth, smul_smul,
      ← pow_succ]

private lemma contDiffAt_iteratedDeriv_circleFun {φ : SmoothTwoPiFun 1} (j : ℕ) (x : ℝ) :
    DifferentiableAt ℝ
      (iteratedDeriv j fun y : ℝ ↦ circleFunOfSmooth φ (y : UnitAddCircle)) x :=
  ((contDiff_circleFunOfSmooth_lift φ).differentiable_iteratedDeriv j
    (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j))).differentiableAt

theorem circleFunOfSmooth_smoothAngDeriv_coe (j : ℕ) (φ : SmoothTwoPiFun 1) (x : ℝ) :
    circleFunOfSmooth (smoothAngDeriv j φ) (x : UnitAddCircle) =
      (2 * π : ℂ)⁻¹ ^ j *
        iteratedDeriv j (fun y : ℝ ↦ circleFunOfSmooth φ (y : UnitAddCircle)) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h1 : ∀ (χ : SmoothTwoPiFun 1) (t : ℝ),
        circleFunOfSmooth (smoothPartialDeriv 0 χ) (t : UnitAddCircle) =
          (2 * π : ℂ)⁻¹ * deriv (fun y : ℝ ↦ circleFunOfSmooth χ (y : UnitAddCircle)) t := by
      intro χ t
      let ψ := smoothTwoPiLinearEquiv 1 χ
      let F : (Fin 1 → ℝ) → ℂ := fun y ↦
        (ψ : UnitAddTorus (Fin 1) → ℂ) fun i ↦ (y i : UnitAddCircle)
      have hF : ContDiff ℝ ∞ F := TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ.property
      have hline : UnitAddTorus.lineDeriv (ψ : UnitAddTorus (Fin 1) → ℂ) (Pi.single 0 1)
          (fun _ : Fin 1 ↦ (t : UnitAddCircle)) =
          fderiv ℝ F (fun _ : Fin 1 ↦ t) (Pi.single 0 1) := by
        simpa using UnitAddTorus.lineDeriv_coe (d := Fin 1) (f := (ψ : UnitAddTorus (Fin 1) → ℂ))
          (fun _ ↦ t) (Pi.single 0 1) (hF.differentiable (by simp) _)
      let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single 0 1)
      have hcomp : (fun y : ℝ ↦ circleFunOfSmooth χ (y : UnitAddCircle)) = F ∘ L := by
        funext y
        simp only [Function.comp_apply, circleFunOfSmooth_apply, L, F, ψ,
          smoothTwoPiLinearEquiv_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self]
        rw [unitToTwoPi1_eq]
        exact congrArg (fun z ↦ (χ : TwoPiTorus 1 → ℂ) ((twoPiToUnit 1).symm z))
          (funext fun i ↦ by fin_cases i; simp)
      have hLt : L t = fun _ : Fin 1 ↦ t := by
        ext i; fin_cases i; simp [L, one_apply_eq_self]
      have hderiv : deriv (fun y : ℝ ↦ circleFunOfSmooth χ (y : UnitAddCircle)) t =
          fderiv ℝ F (fun _ : Fin 1 ↦ t) (Pi.single 0 1) := by
        have hL1 : HasDerivAt L (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ) t := by
          rw [show (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ) = L 1 by
            ext i; fin_cases i; simp [L, one_apply_eq_self]]
          exact L.hasDerivAt
        have hf : HasDerivAt (fun y : ℝ ↦ circleFunOfSmooth χ (y : UnitAddCircle))
            (fderiv ℝ F (L t) (Pi.single 0 1)) t := by
          rw [hcomp]
          exact (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hL1
        rw [hLt] at hf
        exact hf.deriv
      rw [circleFunOfSmooth_apply, unitToTwoPi1_eq, ← smoothTwoPiLinearEquiv_apply 1]
      have hsp : smoothPartialDeriv (d := 1) 0 χ = (smoothTwoPiLinearEquiv 1).symm
          ⟨((2 * π : ℝ) : ℂ)⁻¹ • UnitAddTorus.lineDeriv
            (ψ : UnitAddTorus (Fin 1) → ℂ) (Pi.single 0 1),
            Submodule.smul_mem _ _ (UnitAddTorus.lineDeriv_mem_smoothFunctions ψ.property _)⟩ := rfl
      rw [hsp, LinearEquiv.apply_symm_apply]
      change ((2 * π : ℝ) : ℂ)⁻¹ • UnitAddTorus.lineDeriv (ψ : UnitAddTorus (Fin 1) → ℂ)
        (Pi.single 0 1) (fun _ ↦ (t : UnitAddCircle)) = _
      rw [hline, hderiv, smul_eq_mul]; push_cast; rfl
    rw [smoothAngDeriv_succ, h1 (smoothAngDeriv j φ) x,
      show (fun y : ℝ ↦ circleFunOfSmooth (smoothAngDeriv j φ) (y : UnitAddCircle)) =
        fun y : ℝ ↦ (2 * π : ℂ)⁻¹ ^ j *
          iteratedDeriv j (fun z : ℝ ↦ circleFunOfSmooth φ (z : UnitAddCircle)) y from
        funext (ih ·),
      deriv_const_mul _ (contDiffAt_iteratedDeriv_circleFun j x),
      ← iteratedDeriv_succ, pow_succ']
    ring

@[simp]
theorem smoothAngDeriv_smoothConj (j : ℕ) (φ : SmoothTwoPiFun 1) :
    smoothAngDeriv j (smoothConj φ) = smoothConj (smoothAngDeriv j φ) := by
  apply circleFunOfSmooth_injective
  ext t
  induction t using QuotientAddGroup.induction_on with | H x =>
  rw [circleFunOfSmooth_conj, Pi.star_apply, circleFunOfSmooth_smoothAngDeriv_coe,
    circleFunOfSmooth_smoothAngDeriv_coe, Complex.star_def, map_mul, map_pow, map_inv₀]
  have hpi : starRingEnd ℂ (2 * (π : ℂ)) = 2 * (π : ℂ) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal]
  have hlift : (fun y : ℝ ↦ circleFunOfSmooth (smoothConj φ) (y : UnitAddCircle)) =
      fun y : ℝ ↦ Complex.conjCLE (circleFunOfSmooth φ (y : UnitAddCircle)) := by
    funext y; rfl
  have hit : ∀ k : ℕ, ∀ z : ℝ,
      iteratedDeriv k (fun y : ℝ ↦ Complex.conjCLE (circleFunOfSmooth φ (y : UnitAddCircle))) z =
        Complex.conjCLE
          (iteratedDeriv k (fun y : ℝ ↦ circleFunOfSmooth φ (y : UnitAddCircle)) z) := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [iteratedDeriv_succ, iteratedDeriv_succ, funext (ih ·)]
      exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
        (contDiffAt_iteratedDeriv_circleFun k z).hasDerivAt).deriv
  rw [hlift, hit j x, hpi]
  rfl

theorem fourierCoeff_circleFunOfSmooth_angDeriv (φ : SmoothTwoPiFun 1) (j : ℕ) (n : ℤ) :
    AddCircle.fourierCoeff (circleFunOfSmooth (smoothAngDeriv j φ)) n =
      (I * (n : ℂ)) ^ j * AddCircle.fourierCoeff (circleFunOfSmooth φ) n := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : ∀ χ : SmoothTwoPiFun 1,
        AddCircle.fourierCoeff (circleFunOfSmooth (smoothPartialDeriv 0 χ)) n =
          (I * (n : ℂ)) * AddCircle.fourierCoeff (circleFunOfSmooth χ) n := by
      intro χ
      rw [← mFourierCoeff_smoothTwoPiLinearEquiv_eq_fourierCoeff,
        ← mFourierCoeff_smoothTwoPiLinearEquiv_eq_fourierCoeff]
      have hline : (smoothTwoPiLinearEquiv 1 (smoothPartialDeriv 0 χ) :
          UnitAddTorus (Fin 1) → ℂ) =
          ((2 * π : ℝ) : ℂ)⁻¹ • UnitAddTorus.lineDeriv
            (smoothTwoPiLinearEquiv 1 χ : UnitAddTorus (Fin 1) → ℂ) (Pi.single 0 1) := by
        have hsp : smoothPartialDeriv (d := 1) 0 χ = (smoothTwoPiLinearEquiv 1).symm
            ⟨((2 * π : ℝ) : ℂ)⁻¹ • UnitAddTorus.lineDeriv
              (smoothTwoPiLinearEquiv 1 χ : UnitAddTorus (Fin 1) → ℂ) (Pi.single 0 1),
              Submodule.smul_mem _ _ (UnitAddTorus.lineDeriv_mem_smoothFunctions
                (smoothTwoPiLinearEquiv 1 χ).property _)⟩ := rfl
        rw [hsp, LinearEquiv.apply_symm_apply]
      rw [hline, UnitAddTorus.mFourierCoeff_smul,
        UnitAddTorus.mFourierCoeff_lineDeriv
          ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
            (smoothTwoPiLinearEquiv 1 χ).property).of_le (by simp))]
      simp only [Fin.sum_univ_one, Pi.single_eq_same, smul_eq_mul, Complex.ofReal_one, mul_one]
      have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [smoothAngDeriv_succ, h1 (smoothAngDeriv j φ), ih, pow_succ']; ring

theorem norm_fourierCoeff_circleFunOfSmooth_le_smoothSupNorm (φ : SmoothTwoPiFun 1) (n : ℤ) :
    ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) n‖ ≤ smoothSupNorm φ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.fourierCoeff]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    ∫ t : UnitAddCircle, ‖AddCircle.fourier (T := 1) (-n) t • circleFunOfSmooth φ t‖
        ∂AddCircle.haarAddCircle
        ≤ ∫ _ : UnitAddCircle, smoothSupNorm φ ∂AddCircle.haarAddCircle := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, circleFunOfSmooth_apply]
          exact norm_apply_le_smoothSupNorm φ (unitToTwoPi1 t)
    _ = smoothSupNorm φ := by simp

theorem pow_mul_norm_fourierCoeff_circleFunOfSmooth_le (φ : SmoothTwoPiFun 1) (k : ℕ) (n : ℤ) :
    |(n : ℝ)| ^ k * ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) n‖ ≤
      smoothSupNorm (smoothAngDeriv k φ) := by
  have h := norm_fourierCoeff_circleFunOfSmooth_le_smoothSupNorm (smoothAngDeriv k φ) n
  rwa [fourierCoeff_circleFunOfSmooth_angDeriv, norm_mul, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_intCast] at h

theorem smoothSupNorm_smoothAngDeriv_twoPiCharSmooth (j : ℕ) (n : ℤ) :
    smoothSupNorm (smoothAngDeriv j (twoPiCharSmooth (fun _ : Fin 1 ↦ n))) = |(n : ℝ)| ^ j := by
  rw [smoothAngDeriv_twoPiCharSmooth, smoothSupNorm_smul, smoothSupNorm_twoPiCharSmooth, mul_one,
    norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]

private lemma norm_iteratedFDeriv_eq_pow_mul_smoothAngDeriv (φ : SmoothTwoPiFun 1) (j : ℕ)
    (x : Fin 1 → ℝ) :
    ‖iteratedFDeriv ℝ j (fun y : Fin 1 → ℝ ↦
        (smoothTwoPiLinearEquiv 1 φ : UnitAddTorus (Fin 1) → ℂ) fun i ↦ (y i : UnitAddCircle)) x‖ =
      (2 * π) ^ j * ‖circleFunOfSmooth (smoothAngDeriv j φ) ((x 0 : ℝ) : UnitAddCircle)‖ := by
  let ψ := smoothTwoPiLinearEquiv 1 φ
  let F : (Fin 1 → ℝ) → ℂ := fun y ↦ (ψ : UnitAddTorus (Fin 1) → ℂ) fun i ↦ (y i : UnitAddCircle)
  let f : ℝ → ℂ := fun t ↦ circleFunOfSmooth φ (t : UnitAddCircle)
  have hf_cd : ContDiff ℝ ∞ f := contDiff_circleFunOfSmooth_lift φ
  have hF_cd : ContDiff ℝ ∞ F := TauCeti.UnitAddTorus.mem_smoothFunctions.1 ψ.property
  let P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ ↦ 1)
  have hP_norm : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]; exact norm_le_pi_norm y 0
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
    rw [one_mul, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      pi_norm_le_iff_of_nonneg (norm_nonneg t)]
    intro i; simp [Real.norm_eq_abs]
  have hF_eq : F = f ∘ P := by
    funext y
    simp only [Function.comp_apply, F, f, P, ContinuousLinearMap.proj_apply,
      circleFunOfSmooth_apply, ψ, smoothTwoPiLinearEquiv_apply]
    rw [unitToTwoPi1_eq]
    exact congrArg (fun z ↦ (φ : TwoPiTorus 1 → ℂ) ((twoPiToUnit 1).symm z))
      (funext fun i ↦ by fin_cases i; rfl)
  have hf_eq : f = F ∘ L := by
    funext t
    simp only [Function.comp_apply, F, f, L, circleFunOfSmooth_apply, ψ,
      smoothTwoPiLinearEquiv_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rw [unitToTwoPi1_eq]
    exact congrArg (fun z ↦ (φ : TwoPiTorus 1 → ℂ) ((twoPiToUnit 1).symm z))
      (funext fun i ↦ by fin_cases i; simp)
  have hle : ‖iteratedFDeriv ℝ j F x‖ ≤ ‖iteratedDeriv j f (x 0)‖ := by
    rw [hF_eq, P.iteratedFDeriv_comp_right hf_cd x (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show P x = x 0 from rfl, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg P) hP_norm)
  have hge : ‖iteratedDeriv j f (x 0)‖ ≤ ‖iteratedFDeriv ℝ j F x‖ := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf_eq,
      L.iteratedFDeriv_comp_right hF_cd (x 0) (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show L (x 0) = x by ext i; fin_cases i; simp [L]]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL_norm)
  rw [le_antisymm hle hge, show iteratedDeriv j f (x 0) =
      (2 * π : ℂ) ^ j * circleFunOfSmooth (smoothAngDeriv j φ) ((x 0 : ℝ) : UnitAddCircle) by
    dsimp only [f]
    have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [circleFunOfSmooth_smoothAngDeriv_coe, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hpi, one_pow, one_mul], norm_mul, norm_pow, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

theorem derivBound_of_forall_smoothSupNorm_smoothAngDeriv {φ : SmoothTwoPiFun 1} {N : ℕ} {M : ℝ}
    (hM : ∀ j ≤ N, smoothSupNorm (smoothAngDeriv j φ) ≤ M) :
    TauCeti.UnitAddTorus.DerivBound N ((2 * π) ^ N * M)
      (smoothTwoPiLinearEquiv 1 φ : UnitAddTorus (Fin 1) → ℂ) := by
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  rw [norm_iteratedFDeriv_eq_pow_mul_smoothAngDeriv]
  have hpi_ge : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hpow : (2 * π) ^ j ≤ (2 * π) ^ N := pow_le_pow_right₀ hpi_ge hj
  have hsup : ‖circleFunOfSmooth (smoothAngDeriv j φ) ((x 0 : ℝ) : UnitAddCircle)‖ ≤ M :=
    (norm_apply_le_smoothSupNorm (smoothAngDeriv j φ) _).trans (hM j hj)
  exact mul_le_mul hpow hsup (norm_nonneg _) (by positivity)

theorem smoothSupNorm_smoothAngDeriv_le_of_derivBound {φ : SmoothTwoPiFun 1} {N : ℕ} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound N M
      (smoothTwoPiLinearEquiv 1 φ : UnitAddTorus (Fin 1) → ℂ)) {j : ℕ} (hj : j ≤ N) :
    smoothSupNorm (smoothAngDeriv j φ) ≤ M := by
  refine smoothSupNorm_le_iff.mpr fun z ↦ ?_
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (twoPi1ToUnit z)
  have hz : z = unitToTwoPi1 (t : UnitAddCircle) := by
    rw [ht, unitToTwoPi1_twoPi1ToUnit]
  have h1 : (1 : ℝ) ≤ (2 * π) ^ j := one_le_pow₀ (by linarith [Real.two_le_pi])
  have hnorm : ‖(smoothAngDeriv j φ : TwoPiTorus 1 → ℂ) z‖ ≤
      (2 * π) ^ j * ‖circleFunOfSmooth (smoothAngDeriv j φ) (t : UnitAddCircle)‖ := by
    rw [hz, ← circleFunOfSmooth_apply]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  refine hnorm.trans ?_
  rw [← norm_iteratedFDeriv_eq_pow_mul_smoothAngDeriv φ j (fun _ ↦ t)]
  exact hM.norm_iteratedFDeriv_le hj (fun _ ↦ t)

/-- Fourier coefficients of the radial slice `t ↦ φ (r * e^{2π i t})` ($0 \le r < 1$) of a
holomorphic function `φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem fourierCoeff_radialSlice {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℤ) :
    AddCircle.fourierCoeff (circleFunOfSmooth (radialSlice hφ hr0 hr1)) n =
      if 0 ≤ n then (r : ℂ) ^ n.toNat * ((n.toNat.factorial : ℂ)⁻¹ * iteratedDeriv n.toNat φ 0)
      else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rcases hr0.eq_or_lt with rfl | hr_pos
  · have hconst : circleFunOfSmooth (radialSlice hφ le_rfl hr1) = fun _ ↦ φ 0 := funext fun t ↦ by
      rw [circleFunOfSmooth_radialSlice, Complex.ofReal_zero, zero_mul]
    rw [hconst, AddCircle.fourierCoeff_const]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · split_ifs with hn
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
        simp [hn0, hk]
      · simp [hn0]
  · let R : ℝ≥0 := ⟨r, hr0⟩
    have hR_pos : 0 < R := hr_pos
    have hcb : DifferentiableOn ℂ φ (closedBall (0 : ℂ) R) :=
      hφ.mono (closedBall_subset_ball hr1)
    have hhaar : ∀ g : ℂ → ℂ,
        (∫ t : UnitAddCircle, g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂AddCircle.haarAddCircle) =
          (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 r θ) := fun g ↦ by
      have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g 0 r
      simp only [add_zero] at h1
      rw [h1, Real.circleAverage_def, Complex.real_smul]
      push_cast; rfl
    split_ifs with hn
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp only [Int.toNat_natCast]
      have hfps := hcb.hasFPowerSeriesOnBall hR_pos
      have hcoeff : (cauchyPowerSeries φ 0 r).coeff m =
          (m.factorial : ℂ)⁻¹ * iteratedDeriv m φ 0 := by
        have hsmul := hfps.factorial_smul 1 m
        rw [← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at hsmul
        change (m.factorial : ℂ) * (cauchyPowerSeries φ 0 r).coeff m = iteratedDeriv m φ 0 at hsmul
        have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [← hsmul]
        field_simp [hm0]
      have hcauchy := TauCeti.coeff_cauchyPowerSeries φ 0 hr_pos.ne' m
      simp only [smul_eq_mul] at hcauchy
      rw [hcoeff] at hcauchy
      have hint_eq : (r : ℂ) ^ (-(m : ℤ)) *
            AddCircle.fourierCoeff (circleFunOfSmooth (radialSlice hφ hr0 hr1)) m =
          (m.factorial : ℂ)⁻¹ * iteratedDeriv m φ 0 := by
        rw [hcauchy, ← hhaar (fun z : ℂ ↦ z ^ (-(m : ℤ)) * φ z), AddCircle.fourierCoeff,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [circleFunOfSmooth_radialSlice, smul_eq_mul, AddCircle.fourier_apply,
          AddCircle.toCircle_zsmul, Circle.coe_zpow, mul_zpow]
        ring
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      calc
        AddCircle.fourierCoeff (circleFunOfSmooth (radialSlice hφ hr0 hr1)) m
            = (r : ℂ) ^ (m : ℤ) * ((r : ℂ) ^ (-(m : ℤ)) *
                AddCircle.fourierCoeff (circleFunOfSmooth (radialSlice hφ hr0 hr1)) m) := by
              rw [← mul_assoc, ← zpow_add₀ hrC, add_neg_cancel, zpow_zero, one_mul]
        _ = (r : ℂ) ^ m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m φ 0) := by
              rw [hint_eq, zpow_natCast]
    · have hk : 0 < -n := by omega
      have hdiff_cl : DiffContOnCl ℂ φ (ball (0 : ℂ) r) :=
        ⟨hcb.mono ball_subset_closedBall,
          hcb.continuousOn.mono (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩
      have hzero := hdiff_cl.intervalIntegral_circleMap_zpow_smul_eq_zero hr_pos.le hk
      have hint0 : (r : ℂ) ^ (-n) *
            AddCircle.fourierCoeff (circleFunOfSmooth (radialSlice hφ hr0 hr1)) n = 0 := by
        have h2 := congrArg ((2 * π : ℂ)⁻¹ * ·) hzero
        simp only [mul_zero, smul_eq_mul] at h2
        rw [← hhaar (fun z : ℂ ↦ z ^ (-n) * φ z)] at h2
        rw [← h2, AddCircle.fourierCoeff, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [circleFunOfSmooth_radialSlice, smul_eq_mul, AddCircle.fourier_apply,
          AddCircle.toCircle_zsmul, Circle.coe_zpow, mul_zpow]
        ring
      have hrC : (r : ℂ) ^ (-n) ≠ 0 := zpow_ne_zero (-n) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      exact (mul_eq_zero.mp hint0).resolve_left hrC

end OneDimCircle

/-! ### 3. Periodic Distribution Operations: Convergence, Pairing, Multiplication, Conjugation -/

namespace PeriodicDist

section GeneralDim

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Construct a 1D periodic distribution from a linear map bounded by finitely many
angular-derivative uniform norms on `SmoothTwoPiFun 1`. -/
def ofAngDerivBound (T : SmoothTwoPiFun 1 →ₗ[ℂ] E)
    (hT : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ ψ : SmoothTwoPiFun 1,
        ‖T ψ‖ ≤ C * ∑ j ∈ Finset.range (k + 1), smoothSupNorm (smoothAngDeriv j ψ)) :
    PeriodicDist 1 E where
  toLinearMap := T
  bound' := by
    obtain ⟨C, k, hC, hb⟩ := hT
    refine ⟨C * (k + 1 : ℝ), k, fun ψ M hM ↦ ?_⟩
    have hsum : ∑ j ∈ Finset.range (k + 1), smoothSupNorm (smoothAngDeriv j ψ) ≤
        (k + 1 : ℝ) * M := by
      calc ∑ j ∈ Finset.range (k + 1), smoothSupNorm (smoothAngDeriv j ψ)
          ≤ ∑ _ ∈ Finset.range (k + 1), M := Finset.sum_le_sum fun j hj ↦
            smoothSupNorm_smoothAngDeriv_le_of_derivBound hM
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = (k + 1 : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (hb ψ).trans ((mul_le_mul_of_nonneg_left hsum hC).trans_eq (mul_assoc _ _ _).symm)

@[simp]
theorem ofAngDerivBound_apply (T : SmoothTwoPiFun 1 →ₗ[ℂ] E)
    (hT : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ ψ : SmoothTwoPiFun 1,
        ‖T ψ‖ ≤ C * ∑ j ∈ Finset.range (k + 1), smoothSupNorm (smoothAngDeriv j ψ))
    (ψ : SmoothTwoPiFun 1) :
    ofAngDerivBound T hT ψ = T ψ := by rfl

/-- Any `u : PeriodicDist 1 E` is bounded by finitely many angular-derivative uniform norms. -/
theorem exists_bound_smoothAngDeriv (u : PeriodicDist 1 E) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ ψ : SmoothTwoPiFun 1,
      ‖u ψ‖ ≤ C * ∑ j ∈ Finset.range (k + 1), smoothSupNorm (smoothAngDeriv j ψ) := by
  obtain ⟨C₀, k, hu⟩ := u.bound'
  refine ⟨max C₀ 0 * (2 * π) ^ k, k, by positivity, fun ψ ↦ ?_⟩
  let S : ℝ := ∑ j ∈ Finset.range (k + 1), smoothSupNorm (smoothAngDeriv j ψ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ smoothSupNorm_nonneg _
  have hdb : TauCeti.UnitAddTorus.DerivBound k ((2 * π) ^ k * S)
      (smoothTwoPiLinearEquiv 1 ψ : UnitAddTorus (Fin 1) → ℂ) :=
    derivBound_of_forall_smoothSupNorm_smoothAngDeriv fun j hj ↦
      Finset.single_le_sum (fun i _ ↦ smoothSupNorm_nonneg (smoothAngDeriv i ψ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (hu ψ _ hdb).trans ((mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
    (mul_nonneg (by positivity) hS)).trans_eq (mul_assoc _ _ _).symm)

/-- Weak-$\ast$ distributional convergence in `PeriodicDist d E`. -/
def TendstoInDist {α : Type*} (u : α → PeriodicDist d E) (l : Filter α)
    (v : PeriodicDist d E) : Prop :=
  ∀ φ : SmoothTwoPiFun d, Tendsto (fun i ↦ u i φ) l (𝓝 (v φ))

theorem tendstoInDist_def {α : Type*} (u : α → PeriodicDist d E) (l : Filter α)
    (v : PeriodicDist d E) :
    TendstoInDist u l v ↔ ∀ φ : SmoothTwoPiFun d, Tendsto (fun i ↦ u i φ) l (𝓝 (v φ)) :=
  Iff.rfl

@[simp]
theorem tendstoInDist_iff {α : Type*} {u : α → PeriodicDist d E} {l : Filter α}
    {v : PeriodicDist d E} :
    TendstoInDist u l v ↔ ∀ φ : SmoothTwoPiFun d, Tendsto (fun i ↦ u i φ) l (𝓝 (v φ)) :=
  Iff.rfl

theorem tendstoInDist_const {α : Type*} (v : PeriodicDist d E) (l : Filter α) :
    TendstoInDist (fun _ ↦ v) l v := fun _ ↦ tendsto_const_nhds

theorem TendstoInDist.add {α : Type*} {u₁ u₂ : α → PeriodicDist d E} {l : Filter α}
    {v₁ v₂ : PeriodicDist d E} (h₁ : TendstoInDist u₁ l v₁) (h₂ : TendstoInDist u₂ l v₂) :
    TendstoInDist (fun i ↦ u₁ i + u₂ i) l (v₁ + v₂) :=
  fun φ ↦ (h₁ φ).add (h₂ φ)

theorem TendstoInDist.neg {α : Type*} {u : α → PeriodicDist d E} {l : Filter α}
    {v : PeriodicDist d E} (h : TendstoInDist u l v) :
    TendstoInDist (fun i ↦ -u i) l (-v) :=
  fun φ ↦ (h φ).neg

theorem TendstoInDist.sub {α : Type*} {u₁ u₂ : α → PeriodicDist d E} {l : Filter α}
    {v₁ v₂ : PeriodicDist d E} (h₁ : TendstoInDist u₁ l v₁) (h₂ : TendstoInDist u₂ l v₂) :
    TendstoInDist (fun i ↦ u₁ i - u₂ i) l (v₁ - v₂) :=
  fun φ ↦ (h₁ φ).sub (h₂ φ)

theorem TendstoInDist.smul {α : Type*} (c : ℂ) {u : α → PeriodicDist d E} {l : Filter α}
    {v : PeriodicDist d E} (h : TendstoInDist u l v) :
    TendstoInDist (fun i ↦ c • u i) l (c • v) :=
  fun φ ↦ tendsto_const_nhds.smul (h φ)

theorem TendstoInDist.unique {α : Type*} {u : α → PeriodicDist d E} {l : Filter α} [l.NeBot]
    {v₁ v₂ : PeriodicDist d E} (h₁ : TendstoInDist u l v₁) (h₂ : TendstoInDist u l v₂) :
    v₁ = v₂ := by
  ext φ; exact tendsto_nhds_unique (h₁ φ) (h₂ φ)

theorem TendstoInDist.fourierCoeffDist {α : Type*} {u : α → PeriodicDist d E} {l : Filter α}
    {v : PeriodicDist d E} (h : TendstoInDist u l v) (k : Fin d → ℤ) :
    Tendsto (fun i ↦ Fourier.fourierCoeffDist (u i) k) l (𝓝 (Fourier.fourierCoeffDist v k)) :=
  h (twoPiCharSmooth (-k))

/-- Unconditional Fourier series pairing expansion for `u : PeriodicDist d E` and
`φ : SmoothTwoPiFun d`. -/
theorem hasSum_fourierCoeffDist_mul (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    HasSum (fun k : Fin d → ℤ ↦
      UnitAddTorus.mFourierCoeff (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) (-k) •
        Fourier.fourierCoeffDist u k) (u φ) := by
  obtain ⟨C, N, hu⟩ := u.bound'
  let e := smoothTwoPiLinearEquiv d
  let T : TauCeti.UnitAddTorus.smoothFunctions (Fin d) →ₗ[ℂ] E :=
    u.toLinearMap.comp e.symm.toLinearMap
  have hT : ∀ (v : TauCeti.UnitAddTorus.smoothFunctions (Fin d)) (M : ℝ),
      TauCeti.UnitAddTorus.DerivBound N M (v : UnitAddTorus (Fin d) → ℂ) → ‖T v‖ ≤ C * M :=
    fun v M hM ↦ hu (e.symm v) M (by simpa [e] using hM)
  have hsum := T.hasSum_mFourierCoeff_smul_apply hT (e φ)
  rw [show T (e φ) = u φ by simp [T, e]] at hsum
  rw [← (Equiv.neg (Fin d → ℤ)).hasSum_iff] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, T, e, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, PeriodicDist.toLinearMap_apply,
    smoothTwoPiLinearEquiv_symm_mFourierSmooth, Fourier.fourierCoeffDist_def]

theorem apply_eq_tsum_fourierCoeffDist (u : PeriodicDist d E) (φ : SmoothTwoPiFun d) :
    u φ = ∑' k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) (-k) •
        Fourier.fourierCoeffDist u k :=
  (hasSum_fourierCoeffDist_mul u φ).tsum_eq.symm

/-- One-dimensional series representation of `u : PeriodicDist 1 ℂ` against
`φ : SmoothTwoPiFun 1`. -/
theorem hasSum_fourierCoeffDist_circle_mul (u : PeriodicDist 1 ℂ) (φ : SmoothTwoPiFun 1) :
    HasSum (fun n : ℤ ↦
      Fourier.fourierCoeffDist u (fun _ ↦ n) * AddCircle.fourierCoeff (circleFunOfSmooth φ) (-n))
      (u φ) := by
  let e : ℤ ≃ (Fin 1 → ℤ) := Equiv.funUnique (Fin 1) ℤ |>.symm
  have h := (e.hasSum_iff).mpr (hasSum_fourierCoeffDist_mul u φ)
  refine h.congr_fun fun n ↦ ?_
  have hn : e n = fun _ : Fin 1 ↦ n := rfl
  rw [Function.comp_apply, hn, show -(fun _ : Fin 1 ↦ n) = fun _ : Fin 1 ↦ -n by rfl,
    mFourierCoeff_smoothTwoPiLinearEquiv_eq_fourierCoeff, smul_eq_mul, mul_comm]

theorem apply_eq_tsum_fourierCoeffDist_circle (u : PeriodicDist 1 ℂ) (φ : SmoothTwoPiFun 1) :
    u φ = ∑' n : ℤ,
      Fourier.fourierCoeffDist u (fun _ ↦ n) * AddCircle.fourierCoeff (circleFunOfSmooth φ) (-n) :=
  (hasSum_fourierCoeffDist_circle_mul u φ).tsum_eq.symm

/-- Multiplication of a periodic distribution `u : PeriodicDist d E` by a smooth test function
`φ : SmoothTwoPiFun d`, defined by `(u.mulSmooth φ) ψ = u (smoothMul φ ψ)`. -/
def mulSmooth (φ : SmoothTwoPiFun d) (u : PeriodicDist d E) : PeriodicDist d E where
  toLinearMap :=
    { toFun := fun ψ ↦ u (smoothMul φ ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by rw [smoothMul_add, map_add_dist]
      map_smul' := fun c ψ ↦ by rw [smoothMul_smul_right, map_smul_dist]; simp }
  bound' := by
    obtain ⟨C, N, hu⟩ := u.bound'
    obtain ⟨Mφ, hMφ⟩ :=
      TauCeti.UnitAddTorus.exists_derivBound (smoothTwoPiLinearEquiv d φ).property N
    have hMφ_nn : 0 ≤ Mφ := hMφ.nonneg
    refine ⟨max C 0 * ((2 : ℝ) ^ N * Mφ), N, fun ψ M hM ↦ ?_⟩
    have hdb : TauCeti.UnitAddTorus.DerivBound N ((2 : ℝ) ^ N * Mφ * M)
        (smoothTwoPiLinearEquiv d (smoothMul φ ψ) : UnitAddTorus (Fin d) → ℂ) := by
      rw [TauCeti.UnitAddTorus.derivBound_iff]
      intro j hj x
      let F : (Fin d → ℝ) → ℂ := fun y ↦
        (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) fun i ↦ (y i : UnitAddCircle)
      let G : (Fin d → ℝ) → ℂ := fun y ↦
        (smoothTwoPiLinearEquiv d ψ : UnitAddTorus (Fin d) → ℂ) fun i ↦ (y i : UnitAddCircle)
      have hF : ContDiff ℝ ∞ F := TauCeti.UnitAddTorus.mem_smoothFunctions.1
        (smoothTwoPiLinearEquiv d φ).property
      have hG : ContDiff ℝ ∞ G := TauCeti.UnitAddTorus.mem_smoothFunctions.1
        (smoothTwoPiLinearEquiv d ψ).property
      have hprod : (fun y : Fin d → ℝ ↦
          (smoothTwoPiLinearEquiv d (smoothMul φ ψ) : UnitAddTorus (Fin d) → ℂ)
            fun i ↦ (y i : UnitAddCircle)) = fun y ↦ F y * G y := by
        funext y
        simp [F, G, smoothTwoPiLinearEquiv_apply, coe_smoothMul]
      rw [hprod]
      have hle := norm_iteratedFDeriv_mul_le hF hG x (WithTop.coe_le_coe.2 le_top) (n := j)
      refine hle.trans ?_
      calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i F x‖ *
              ‖iteratedFDeriv ℝ (j - i) G x‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mφ * M := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (hMφ.norm_iteratedFDeriv_le (hi_le.trans hj) x) (Nat.cast_nonneg _))
              (hM.norm_iteratedFDeriv_le ((Nat.sub_le j i).trans hj) x)
              (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Mφ * M) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (2 : ℝ) ^ j * (Mφ * M) := by
            have hsum_ch : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
              exact_mod_cast Nat.sum_range_choose j
            rw [hsum_ch]
        _ ≤ (2 : ℝ) ^ N * Mφ * M := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj)
              (mul_nonneg hMφ_nn hM.nonneg)
    exact (hu (smoothMul φ ψ) _ hdb).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by positivity) hM.nonneg)).trans_eq (by ring))

theorem mulSmooth_def (φ : SmoothTwoPiFun d) (u : PeriodicDist d E) (ψ : SmoothTwoPiFun d) :
    u.mulSmooth φ ψ = u (smoothMul φ ψ) := by rfl

@[simp]
theorem mulSmooth_apply (φ : SmoothTwoPiFun d) (u : PeriodicDist d E) (ψ : SmoothTwoPiFun d) :
    u.mulSmooth φ ψ = u (smoothMul φ ψ) := by rfl

theorem TendstoInDist.mulSmooth {α : Type*} (φ : SmoothTwoPiFun d)
    {u : α → PeriodicDist d E} {l : Filter α} {v : PeriodicDist d E} (h : TendstoInDist u l v) :
    TendstoInDist (fun i ↦ (u i).mulSmooth φ) l (v.mulSmooth φ) :=
  fun ψ ↦ h (smoothMul φ ψ)

/-- Complex conjugation `conjDist u` of `u : PeriodicDist d ℂ`, defined by
`u.conjDist φ = star (u (smoothConj φ))`. -/
def conjDist (u : PeriodicDist d ℂ) : PeriodicDist d ℂ where
  toLinearMap :=
    { toFun := fun φ ↦ star (u (smoothConj φ))
      map_add' := fun φ ψ ↦ by rw [smoothConj_add, map_add_dist, star_add]
      map_smul' := fun c φ ↦ by
        rw [smoothConj_smul, map_smul_dist, smul_eq_mul, star_mul', star_star]; rfl }
  bound' := by
    obtain ⟨C, N, hu⟩ := u.bound'
    refine ⟨C, N, fun φ M hM ↦ ?_⟩
    have hconj : TauCeti.UnitAddTorus.DerivBound N M
        (smoothTwoPiLinearEquiv d (smoothConj φ) : UnitAddTorus (Fin d) → ℂ) := by
      rw [TauCeti.UnitAddTorus.derivBound_iff]
      intro j hj x
      have heq : (fun y : Fin d → ℝ ↦
          (smoothTwoPiLinearEquiv d (smoothConj φ) : UnitAddTorus (Fin d) → ℂ)
            fun i ↦ (y i : UnitAddCircle)) =
          Complex.conjCLE.toContinuousLinearMap ∘ fun y : Fin d → ℝ ↦
            (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ)
              fun i ↦ (y i : UnitAddCircle) := by
        funext y
        simp only [Function.comp_apply, smoothTwoPiLinearEquiv_apply, coe_smoothConj]
        rfl
      rw [heq]
      have hcd : ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦
          (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) fun i ↦ (y i : UnitAddCircle)) :=
        TauCeti.UnitAddTorus.mem_smoothFunctions.1 (smoothTwoPiLinearEquiv d φ).property
      rw [Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left (hcd.contDiffAt (x := x))
        (WithTop.coe_le_coe.2 le_top)]
      have hnorm_le : ‖(Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hnorm_le).trans (hM.norm_iteratedFDeriv_le hj x))
    change ‖star (u (smoothConj φ))‖ ≤ C * M
    rw [norm_star]
    exact hu (smoothConj φ) M hconj

theorem conjDist_def (u : PeriodicDist d ℂ) (φ : SmoothTwoPiFun d) :
    u.conjDist φ = star (u (smoothConj φ)) := by rfl

@[simp]
theorem conjDist_apply (u : PeriodicDist d ℂ) (φ : SmoothTwoPiFun d) :
    u.conjDist φ = star (u (smoothConj φ)) := by rfl

@[simp]
theorem conjDist_conjDist (u : PeriodicDist d ℂ) : u.conjDist.conjDist = u := by
  ext φ; simp

end GeneralDim

end PeriodicDist

section GeneralFourierOps

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[simp]
theorem fourierCoeffDist_conjDist (u : PeriodicDist d ℂ) (k : Fin d → ℤ) :
    fourierCoeffDist u.conjDist k = star (fourierCoeffDist u (-k)) := by
  rw [fourierCoeffDist_def, PeriodicDist.conjDist_apply, smoothConj_twoPiCharSmooth, neg_neg,
    fourierCoeffDist_def]
  simp

private lemma mFourierCoeff_smoothMul_char {φ : SmoothTwoPiFun d} (m n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (smoothTwoPiLinearEquiv d (smoothMul φ (twoPiCharSmooth (-m))) :
          UnitAddTorus (Fin d) → ℂ) (-n) =
      UnitAddTorus.mFourierCoeff (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ)
        (m - n) := by
  have heq : (smoothTwoPiLinearEquiv d (smoothMul φ (twoPiCharSmooth (-m))) :
      UnitAddTorus (Fin d) → ℂ) =
      fun y ↦ (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) y *
        UnitAddTorus.mFourier (-m) y := by
    funext y
    simp only [smoothTwoPiLinearEquiv_apply, coe_smoothMul, Pi.mul_apply, coe_twoPiCharSmooth,
      twoPiChar_eq_mFourier_comp, ContinuousAddEquiv.apply_symm_apply]
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  rw [heq]
  have hkey : -(m - n) = -(-n) + -m := by ext i; dsimp; omega
  have hmul : UnitAddTorus.mFourier (-(m - n)) y =
      UnitAddTorus.mFourier (-(-n)) y * UnitAddTorus.mFourier (-m) y := by
    rw [hkey, UnitAddTorus.mFourier_add]
  dsimp only
  rw [hmul, smul_eq_mul, smul_eq_mul]
  ring

/-- Fourier convolution formula for smooth multiplication on `PeriodicDist d E`. -/
theorem fourierCoeffDist_mulSmooth (φ : SmoothTwoPiFun d) (u : PeriodicDist d E)
    (m : Fin d → ℤ) :
    fourierCoeffDist (u.mulSmooth φ) m =
      ∑' n : Fin d → ℤ, UnitAddTorus.mFourierCoeff
        (smoothTwoPiLinearEquiv d φ : UnitAddTorus (Fin d) → ℂ) (m - n) •
          fourierCoeffDist u n := by
  rw [fourierCoeffDist_def, PeriodicDist.mulSmooth_apply,
    PeriodicDist.apply_eq_tsum_fourierCoeffDist]
  exact tsum_congr fun n ↦ by rw [mFourierCoeff_smoothMul_char]

/-- One-dimensional Fourier convolution formula for smooth multiplication on `PeriodicDist 1 ℂ`. -/
theorem fourierCoeffDist_mulSmooth_circle (φ : SmoothTwoPiFun 1) (u : PeriodicDist 1 ℂ)
    (m : ℤ) :
    fourierCoeffDist (u.mulSmooth φ) (fun _ ↦ m) =
      ∑' n : ℤ, AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) *
        fourierCoeffDist u (fun _ ↦ n) := by
  rw [fourierCoeffDist_mulSmooth]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hn : e n = fun _ : Fin 1 ↦ n := rfl
  rw [hn, show (fun _ : Fin 1 ↦ m) - (fun _ : Fin 1 ↦ n) = fun _ : Fin 1 ↦ m - n by rfl,
    mFourierCoeff_smoothTwoPiLinearEquiv_eq_fourierCoeff, smul_eq_mul]

/-- Coanalytic Fourier support preservation: if `φ` has vanishing positive Fourier modes and
`u : PeriodicDist 1 ℂ` has vanishing nonnegative modes, then `u.mulSmooth φ` has vanishing
nonnegative modes. -/
theorem fourierCoeffDist_mulSmooth_eq_zero_of_coanalytic {φ : SmoothTwoPiFun 1}
    {u : PeriodicDist 1 ℂ}
    (hφ : ∀ k : ℤ, 0 < k → AddCircle.fourierCoeff (circleFunOfSmooth φ) k = 0)
    (hu : ∀ n : ℤ, 0 ≤ n → fourierCoeffDist u (fun _ ↦ n) = 0) {m : ℤ} (hm : 0 ≤ m) :
    fourierCoeffDist (u.mulSmooth φ) (fun _ ↦ m) = 0 := by
  rw [fourierCoeffDist_mulSmooth_circle]
  have h0 : ∀ n : ℤ, AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) *
      fourierCoeffDist u (fun _ ↦ n) = 0 := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · rw [hu n hn, mul_zero]
    · rw [hφ (m - n) (by omega), zero_mul]
  simp only [h0, tsum_zero]

/-- Conjugate-analytic Fourier support preservation: if `α : SmoothTwoPiFun 1` has vanishing
negative Fourier modes and `u : PeriodicDist 1 ℂ` has vanishing nonnegative modes, then
`u.mulSmooth (smoothConj α)` has vanishing nonnegative modes. -/
theorem fourierCoeffDist_mulSmooth_conj_eq_zero_of_analytic {α : SmoothTwoPiFun 1}
    {u : PeriodicDist 1 ℂ}
    (hα : ∀ k : ℤ, k < 0 → AddCircle.fourierCoeff (circleFunOfSmooth α) k = 0)
    (hu : ∀ n : ℤ, 0 ≤ n → fourierCoeffDist u (fun _ ↦ n) = 0) {m : ℤ} (hm : 0 ≤ m) :
    fourierCoeffDist (u.mulSmooth (smoothConj α)) (fun _ ↦ m) = 0 := by
  refine fourierCoeffDist_mulSmooth_eq_zero_of_coanalytic (fun k hk ↦ ?_) hu hm
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hst : AddCircle.fourierCoeff (circleFunOfSmooth (smoothConj α)) k =
      star (AddCircle.fourierCoeff (circleFunOfSmooth α) (-k)) := by
    rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, Complex.star_def,
      ← integral_conj (μ := AddCircle.haarAddCircle (T := 1))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hf' : star (AddCircle.fourier (T := 1) (-(-k)) t) = AddCircle.fourier (T := 1) (-k) t := by
      rw [neg_neg, Complex.star_def, AddCircle.fourier_neg]
    dsimp only
    rw [circleFunOfSmooth_conj, Pi.star_apply, smul_eq_mul, smul_eq_mul, map_mul,
      ← Complex.star_def, hf', Complex.star_def]
  rw [hst, hα (-k) (by omega), star_zero]

end GeneralFourierOps

/-! ### 4. Circle $L^1$ and $L^2$ Embeddings into `PeriodicDist 1 E` -/

namespace PeriodicDist

section CircleIntegrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Embed a Haar-integrable function `f : UnitAddCircle → E` into `PeriodicDist 1 E`. -/
def ofCircleIntegrable {f : UnitAddCircle → E}
    (hf : Integrable f (AddCircle.haarAddCircle (T := 1))) : PeriodicDist 1 E :=
  ofIntegrableFun ((measurePreserving_twoPi1ToUnit.integrable_comp_emb
    twoPi1ToUnit.toHomeomorph.measurableEmbedding).mpr hf)

@[simp]
theorem ofCircleIntegrable_apply {f : UnitAddCircle → E}
    (hf : Integrable f (AddCircle.haarAddCircle (T := 1))) (φ : SmoothTwoPiFun 1) :
    ofCircleIntegrable hf φ =
      ∫ t : UnitAddCircle, circleFunOfSmooth φ t • f t ∂AddCircle.haarAddCircle := by
  change ∫ x : TwoPiTorus 1, (φ : TwoPiTorus 1 → ℂ) x • f (twoPi1ToUnit x) ∂twoPiHaarMeasure 1 = _
  have heq : (fun x : TwoPiTorus 1 ↦ (φ : TwoPiTorus 1 → ℂ) x • f (twoPi1ToUnit x)) =
      (fun t : UnitAddCircle ↦ circleFunOfSmooth φ t • f t) ∘ twoPi1ToUnit := by
    funext x
    simp only [Function.comp_apply, circleFunOfSmooth_apply, unitToTwoPi1_twoPi1ToUnit]
  rw [heq]
  have hmp : MeasurePreserving twoPi1ToUnit.toHomeomorph.toMeasurableEquiv
      (twoPiHaarMeasure 1) (AddCircle.haarAddCircle (T := 1)) := measurePreserving_twoPi1ToUnit
  exact hmp.integral_comp' (g := fun t : UnitAddCircle ↦ circleFunOfSmooth φ t • f t)

@[simp]
theorem conjDist_ofCircleIntegrable {f : UnitAddCircle → ℂ}
    (hf : Integrable f (AddCircle.haarAddCircle (T := 1))) :
    (ofCircleIntegrable hf).conjDist = ofCircleIntegrable (f := star f)
      ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hf).congr
        (Eventually.of_forall fun _ ↦ by simp)) := by
  ext φ
  simp only [PeriodicDist.toLinearMap_apply, PeriodicDist.conjDist_apply,
    ofCircleIntegrable_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [Pi.star_apply]

/-- Convergence in $L^1(\mathbb{T})$ implies distributional convergence in `PeriodicDist 1 E`. -/
theorem tendstoInDist_ofCircleIntegrable_of_L1 {α : Type*} {f : α → UnitAddCircle → E}
    {g : UnitAddCircle → E} {l : Filter α}
    (hf : ∀ i, Integrable (f i) (AddCircle.haarAddCircle (T := 1)))
    (hg : Integrable g (AddCircle.haarAddCircle (T := 1)))
    (hlim : Tendsto
      (fun i ↦ ∫ t : UnitAddCircle, ‖f i t - g t‖ ∂AddCircle.haarAddCircle) l (𝓝 0)) :
    TendstoInDist (fun i ↦ ofCircleIntegrable (hf i)) l (ofCircleIntegrable hg) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro φ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa using hlim.mul_const (smoothSupNorm φ))
  have hint (h : UnitAddCircle → E) (hh : Integrable h (AddCircle.haarAddCircle (T := 1))) :
      Integrable (fun t : UnitAddCircle ↦ circleFunOfSmooth φ t • h t)
        (AddCircle.haarAddCircle (T := 1)) := by
    refine (hh.norm.const_mul (smoothSupNorm φ)).mono'
      ((continuous_circleFunOfSmooth φ).aestronglyMeasurable.smul hh.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, circleFunOfSmooth_apply]
    exact mul_le_mul_of_nonneg_right (norm_apply_le_smoothSupNorm φ (unitToTwoPi1 t))
      (norm_nonneg _)
  have hsub : ofCircleIntegrable (hf i) φ - ofCircleIntegrable hg φ =
      ∫ t : UnitAddCircle, circleFunOfSmooth φ t • (f i t - g t) ∂AddCircle.haarAddCircle := by
    rw [ofCircleIntegrable_apply, ofCircleIntegrable_apply,
      ← integral_sub (hint (f i) (hf i)) (hint g hg)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)
  rw [hsub]
  calc ‖∫ t : UnitAddCircle, circleFunOfSmooth φ t • (f i t - g t) ∂AddCircle.haarAddCircle‖
      ≤ ∫ t : UnitAddCircle, ‖circleFunOfSmooth φ t • (f i t - g t)‖ ∂AddCircle.haarAddCircle :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : UnitAddCircle, smoothSupNorm φ * ‖f i t - g t‖ ∂AddCircle.haarAddCircle := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hf i).sub hg).norm.const_mul (smoothSupNorm φ)) (Eventually.of_forall fun t ↦ ?_)
        dsimp only; rw [norm_smul, circleFunOfSmooth_apply]
        exact mul_le_mul_of_nonneg_right (norm_apply_le_smoothSupNorm φ (unitToTwoPi1 t))
          (norm_nonneg _)
    _ = (∫ t : UnitAddCircle, ‖f i t - g t‖ ∂AddCircle.haarAddCircle) * smoothSupNorm φ := by
        rw [integral_const_mul, mul_comm]

/-- Convergence in $L^2(\mathbb{T})$ implies distributional convergence in `PeriodicDist 1 E`. -/
theorem tendstoInDist_ofCircleIntegrable_of_L2 {α : Type*} {f : α → UnitAddCircle → E}
    {g : UnitAddCircle → E} {l : Filter α}
    (hf : ∀ i, MemLp (f i) 2 (AddCircle.haarAddCircle (T := 1)))
    (hg : MemLp g 2 (AddCircle.haarAddCircle (T := 1)))
    (hlim : Tendsto
      (fun i ↦ ∫ t : UnitAddCircle, ‖f i t - g t‖ ^ 2 ∂AddCircle.haarAddCircle) l (𝓝 0)) :
    TendstoInDist (fun i ↦ ofCircleIntegrable ((hf i).integrable one_le_two)) l
      (ofCircleIntegrable (hg.integrable one_le_two)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine tendstoInDist_ofCircleIntegrable_of_L1 _ _ ?_
  have hsqrt : Tendsto
      (fun i ↦ Real.sqrt (∫ t : UnitAddCircle, ‖f i t - g t‖ ^ 2 ∂AddCircle.haarAddCircle))
      l (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hlim
    simpa [Function.comp_def] using hc
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsqrt
  let h : UnitAddCircle → ℝ := fun t ↦ ‖f i t - g t‖
  have hh_int : Integrable h AddCircle.haarAddCircle :=
    ((hf i).sub hg).integrable one_le_two |>.norm
  have hh2_int : Integrable (fun t ↦ h t ^ 2) AddCircle.haarAddCircle := by
    simpa [h] using ((hf i).sub hg).integrable_norm_pow two_ne_zero
  set m : ℝ := ∫ t : UnitAddCircle, h t ∂AddCircle.haarAddCircle
  have hnonneg : 0 ≤ ∫ t : UnitAddCircle, (h t - m) ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun t : UnitAddCircle ↦ (h t - m) ^ 2) =
      fun t ↦ h t ^ 2 - (2 * m * h t - m ^ 2) := funext fun _ ↦ by ring
  have hlin_int : Integrable (fun t : UnitAddCircle ↦ 2 * m * h t - m ^ 2)
      AddCircle.haarAddCircle := (hh_int.const_mul (2 * m)).sub (integrable_const (m ^ 2))
  rw [hexp, integral_sub hh2_int hlin_int,
    integral_sub (hh_int.const_mul (2 * m)) (integrable_const (m ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  exact Real.le_sqrt_of_sq_le (by nlinarith)

end CircleIntegrable

end PeriodicDist

section CircleIntegrableFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[simp]
theorem fourierCoeffDist_ofCircleIntegrable {f : UnitAddCircle → E}
    (hf : Integrable f (AddCircle.haarAddCircle (T := 1))) (n : ℤ) :
    fourierCoeffDist (PeriodicDist.ofCircleIntegrable hf) (fun _ ↦ n) =
      AddCircle.fourierCoeff f n := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeffDist_def, PeriodicDist.ofCircleIntegrable_apply, AddCircle.fourierCoeff]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hn : -(fun _ : Fin 1 ↦ n) = fun _ : Fin 1 ↦ -n := rfl
  rw [hn, circleFunOfSmooth_twoPiCharSmooth]

end CircleIntegrableFourier

end Fourier

end

