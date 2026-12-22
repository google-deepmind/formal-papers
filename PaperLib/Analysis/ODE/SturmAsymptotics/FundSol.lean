module

public import PaperLib.Analysis.ODE.ParametricLinear

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Canonical Fundamental Solutions, Volterra Representation, and Bounds for Sturm–Liouville ODEs

This module develops the canonical entire fundamental solutions `C(x, λ)` and `S(x, λ)` of the
one-dimensional Schrödinger / Sturm–Liouville differential equation `-y''(x) + q(x) y(x) = λ y(x)`
on `[0, 1]` for a continuous real potential `q : ℝ → ℝ`:

1. **Clamped generator and canonical propagator**: clamping `q` from `[0, 1]` to `ℝ` via
   `TauCeti.extendIcc`, defining the trace-free generator matrix `ODE.sturmGenMat`, the global left
   Dyson fundamental matrix `ODE.sturmPropMat`, the four canonical matrix entries `ODE.sturmCos`,
   `ODE.sturmCosDeriv`, `ODE.sturmSin`, `ODE.sturmSinDeriv`, and the asymptotic phase/potential
   integrals `ODE.sturmHalfInt` and `ODE.sturmSecondCoeff`.
2. **Fundamental ODE properties**: initial values at `x = 0`, spatial differentiation globally and
   on `[0, 1]`, constant unit Wronskian via the Liouville–Jacobi determinant identity, uniqueness of
   general `[0, 1]` solutions, complex conjugation symmetry and realness on `ℝ`, and entire complex
   differentiability and analyticity in `λ` via the Duhamel Fréchet derivative.
3. **Volterra integral representation and Grönwall bounds**: exact Volterra–Duhamel integral
   equations at `λ = k ^ 2` (`k ≠ 0`) and uniform exponential Grönwall bounds for `1 ≤ ‖k‖`, along
   with closed-form evaluations for the free potential `q = 0`.

## Main declarations

* `ODE.sturmClampPot`, `ODE.sturmClampPot_def`, `ODE.sturmClampPot_apply`,
  `ODE.sturmClampPot_of_mem`, `ODE.sturmClampPot_eqOn_Icc`, `ODE.continuous_sturmClampPot`.
* `ODE.sturmGenMat`, `ODE.sturmGenMat_def`, `ODE.sturmGenMat_apply`, `ODE.trace_sturmGenMat`,
  `ODE.continuous_sturmGenMat`.
* `ODE.sturmPropMat`, `ODE.sturmPropMat_def`, `ODE.sturmPropMat_zero`, `ODE.sturmCos`,
  `ODE.sturmCos_def`, `ODE.sturmCos_zero`, `ODE.sturmCosDeriv`, `ODE.sturmCosDeriv_def`,
  `ODE.sturmCosDeriv_zero`, `ODE.sturmSin`, `ODE.sturmSin_def`, `ODE.sturmSin_zero`,
  `ODE.sturmSinDeriv`, `ODE.sturmSinDeriv_def`, `ODE.sturmSinDeriv_zero`.
* `ODE.sturmHalfInt`, `ODE.sturmHalfInt_def`, `ODE.sturmHalfInt_zero`,
  `ODE.sturmSecondCoeff`, `ODE.sturmSecondCoeff_def`, `ODE.sturmSecondCoeff_zero`.
* `ODE.hasDerivAt_sturmPropMat`, `ODE.hasDerivAt_sturmCos`, `ODE.hasDerivAt_sturmCosDeriv`,
  `ODE.hasDerivAt_sturmCosDeriv_of_mem`, `ODE.hasDerivAt_sturmSin`,
  `ODE.hasDerivAt_sturmSinDeriv`, `ODE.hasDerivAt_sturmSinDeriv_of_mem`,
  `ODE.hasDerivWithinAt_sturmCos`, `ODE.hasDerivWithinAt_sturmCosDeriv`,
  `ODE.hasDerivWithinAt_sturmSin`, `ODE.hasDerivWithinAt_sturmSinDeriv`.
* `ODE.det_sturmPropMat`, `ODE.sturm_wronskian_eq_one`,
  `ODE.eq_sturmCos_add_sturmSin_of_hasDerivWithinAt`,
  `ODE.eq_sturmCosDeriv_add_sturmSinDeriv_of_hasDerivWithinAt`.
* `ODE.sturmPropMat_conj`, `ODE.sturmCos_conj`, `ODE.sturmCosDeriv_conj`, `ODE.sturmSin_conj`,
  `ODE.sturmSinDeriv_conj`, `ODE.sturmCos_ofReal_im`, `ODE.sturmCosDeriv_ofReal_im`,
  `ODE.sturmSin_ofReal_im`, `ODE.sturmSinDeriv_ofReal_im`.
* `ODE.hasDerivAt_sturmPropMat_lam`, `ODE.differentiable_sturmPropMat_lam`,
  `ODE.differentiable_sturmCos`, `ODE.differentiable_sturmCosDeriv`, `ODE.differentiable_sturmSin`,
  `ODE.differentiable_sturmSinDeriv`, `ODE.analyticOnNhd_sturmCos`,
  `ODE.analyticOnNhd_sturmCosDeriv`, `ODE.analyticOnNhd_sturmSin`,
  `ODE.analyticOnNhd_sturmSinDeriv`.
* `ODE.sturmCos_eq_volterra`, `ODE.sturmSin_eq_volterra`, `ODE.sturmCosDeriv_eq_volterra`,
  `ODE.sturmSinDeriv_eq_volterra`, `ODE.norm_sturmCos_le`, `ODE.norm_sturmSin_le`,
  `ODE.norm_sturmCosDeriv_le`, `ODE.norm_sturmSinDeriv_le`.
* `ODE.sturmCos_zero_pot`, `ODE.sturmSin_zero_pot`, `ODE.sturmCosDeriv_zero_pot`,
  `ODE.sturmSinDeriv_zero_pot`.

## References

* A. Sinan Ozkan, İbrahim Adalar, *Inverse nodal problems for Sturm-Liouville equation with
  nonlocal boundary conditions*, arXiv:2202.03336 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

namespace ODE

/-! ### Clamped Potential, Generator Matrix, and Canonical Fundamental Solutions -/

section Definitions

/-- Constant clamping extension of a potential `q : ℝ → ℝ` from `[0, 1]` to `ℝ`, agreeing with
`q` on `[0, 1]`, with `q 0` for `x ≤ 0`, and with `q 1` for `1 ≤ x`. -/
noncomputable def sturmClampPot (q : ℝ → ℝ) : ℝ → ℝ :=
  TauCeti.extendIcc 0 1 zero_le_one q

/-- Function-level unfolding of `ODE.sturmClampPot`. -/
theorem sturmClampPot_def (q : ℝ → ℝ) :
    sturmClampPot q = TauCeti.extendIcc 0 1 zero_le_one q := by rfl

/-- Pointwise evaluation of `ODE.sturmClampPot`. -/
@[simp, grind =]
theorem sturmClampPot_apply (q : ℝ → ℝ) (x : ℝ) :
    sturmClampPot q x = TauCeti.extendIcc 0 1 zero_le_one q x := by rfl

/-- On `[0, 1]`, `ODE.sturmClampPot q` agrees pointwise with `q`. -/
theorem sturmClampPot_of_mem (q : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    sturmClampPot q x = q x :=
  TauCeti.extendIcc_of_mem zero_le_one q hx

/-- On `[0, 1]`, `ODE.sturmClampPot q` agrees with `q` as a `Set.EqOn` equality. -/
theorem sturmClampPot_eqOn_Icc (q : ℝ → ℝ) : EqOn (sturmClampPot q) q (Icc 0 1) :=
  TauCeti.extendIcc_eqOn_Icc zero_le_one q

/-- For `x ≤ 0`, `ODE.sturmClampPot q x` equals `q 0`. -/
theorem sturmClampPot_of_le_zero (q : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    sturmClampPot q x = q 0 :=
  TauCeti.extendIcc_of_le_left zero_le_one q hx

/-- For `1 ≤ x`, `ODE.sturmClampPot q x` equals `q 1`. -/
theorem sturmClampPot_of_one_le (q : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    sturmClampPot q x = q 1 :=
  TauCeti.extendIcc_of_right_le zero_le_one q hx

/-- If `q : ℝ → ℝ` is continuous on `[0, 1]`, its clamping extension `ODE.sturmClampPot q` is
globally continuous on `ℝ`. -/
theorem continuous_sturmClampPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    Continuous (sturmClampPot q) :=
  TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hq

/-- The `2 × 2` complex generator matrix path `[[0, 1], [q~(x) - lam, 0]]` for the first-order
Sturm–Liouville system associated with `-y'' + q y = lam y`. -/
noncomputable def sturmGenMat (q : ℝ → ℝ) (lam : ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then (sturmClampPot q x : ℂ) - lam
    else 0

/-- Entrywise `Matrix.of` unfolding of `ODE.sturmGenMat`. -/
theorem sturmGenMat_def (q : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    sturmGenMat q lam x =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 0 then (sturmClampPot q x : ℂ) - lam
        else 0 := by rfl

/-- Entrywise evaluation of `ODE.sturmGenMat`. -/
@[simp, grind =]
theorem sturmGenMat_apply (q : ℝ → ℝ) (lam : ℂ) (x : ℝ) (i j : Fin 2) :
    sturmGenMat q lam x i j =
      if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then (sturmClampPot q x : ℂ) - lam
      else 0 := by rfl

/-- The generator matrix `ODE.sturmGenMat q lam x` is trace-free. -/
@[simp]
theorem trace_sturmGenMat (q : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    (sturmGenMat q lam x).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- If `q` is continuous on `[0, 1]`, then `x ↦ ODE.sturmGenMat q lam x` is globally continuous
on `ℝ` for every `lam : ℂ`. -/
theorem continuous_sturmGenMat {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    Continuous (sturmGenMat q lam) := by
  have hc : Continuous (fun x ↦ (sturmClampPot q x : ℂ) - lam) :=
    (Complex.continuous_ofReal.comp (continuous_sturmClampPot hq)).sub continuous_const
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [sturmGenMat_apply, Fin.isValue]
  · exact continuous_const
  · exact continuous_const
  · exact hc
  · exact continuous_const

/-- Entrywise complex conjugation commutes with `ODE.sturmGenMat` on the spectral parameter. -/
theorem sturmGenMat_conj (q : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    (sturmGenMat q lam x).map (starRingEnd ℂ) = sturmGenMat q (starRingEnd ℂ lam) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The canonical `2 × 2` fundamental propagator matrix `Y(x, lam)` solving
`Y'(x, lam) = sturmGenMat q lam x * Y(x, lam)` with `Y(0, lam) = 1`. -/
noncomputable def sturmPropMat (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.dysonSeriesLeft (sturmGenMat q lam) x

/-- Dyson-series unfolding of `ODE.sturmPropMat`. -/
theorem sturmPropMat_def (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    sturmPropMat q x lam = TauCeti.dysonSeriesLeft (sturmGenMat q lam) x := by rfl

/-- At `x = 0`, the fundamental matrix `ODE.sturmPropMat` equals the identity matrix `1`. -/
@[simp]
theorem sturmPropMat_zero (q : ℝ → ℝ) (lam : ℂ) : sturmPropMat q 0 lam = 1 :=
  TauCeti.dysonSeriesLeft_zero (sturmGenMat q lam)

/-- Spatial continuity of `x ↦ ODE.sturmPropMat q x lam` for `q` continuous on `[0, 1]`. -/
theorem continuous_sturmPropMat {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    Continuous (fun x ↦ sturmPropMat q x lam) :=
  TauCeti.continuous_dysonSeriesLeft (continuous_sturmGenMat hq lam)

/-- For `q` continuous on `[0, 1]`, `ODE.sturmPropMat q x lam` is a unit in
`Matrix (Fin 2) (Fin 2) ℂ` at every `x : ℝ` and `lam : ℂ`. -/
theorem isUnit_sturmPropMat {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    IsUnit (sturmPropMat q x lam) :=
  TauCeti.isUnit_dysonSeriesLeft (continuous_sturmGenMat hq lam) x

/-- Canonical cosine-type fundamental solution `C(x, lam) := Y_{00}(x, lam)` satisfying
`C(0, lam) = 1` and `C'(0, lam) = 0`. -/
noncomputable def sturmCos (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  sturmPropMat q x lam 0 0

/-- Matrix-entry unfolding of `ODE.sturmCos`. -/
theorem sturmCos_def (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    sturmCos q x lam = sturmPropMat q x lam 0 0 := by rfl

/-- At `x = 0`, `ODE.sturmCos` equals `1`. -/
@[simp]
theorem sturmCos_zero (q : ℝ → ℝ) (lam : ℂ) : sturmCos q 0 lam = 1 := by
  simp [sturmCos_def]

/-- Spatial derivative `C'(x, lam) := Y_{10}(x, lam)` of `ODE.sturmCos`. -/
noncomputable def sturmCosDeriv (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  sturmPropMat q x lam 1 0

/-- Matrix-entry unfolding of `ODE.sturmCosDeriv`. -/
theorem sturmCosDeriv_def (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    sturmCosDeriv q x lam = sturmPropMat q x lam 1 0 := by rfl

/-- At `x = 0`, `ODE.sturmCosDeriv` equals `0`. -/
@[simp]
theorem sturmCosDeriv_zero (q : ℝ → ℝ) (lam : ℂ) : sturmCosDeriv q 0 lam = 0 := by
  simp [sturmCosDeriv_def]

/-- Canonical sine-type fundamental solution `S(x, lam) := Y_{01}(x, lam)` satisfying
`S(0, lam) = 0` and `S'(0, lam) = 1`. -/
noncomputable def sturmSin (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  sturmPropMat q x lam 0 1

/-- Matrix-entry unfolding of `ODE.sturmSin`. -/
theorem sturmSin_def (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    sturmSin q x lam = sturmPropMat q x lam 0 1 := by rfl

/-- At `x = 0`, `ODE.sturmSin` equals `0`. -/
@[simp]
theorem sturmSin_zero (q : ℝ → ℝ) (lam : ℂ) : sturmSin q 0 lam = 0 := by
  simp [sturmSin_def]

/-- Spatial derivative `S'(x, lam) := Y_{11}(x, lam)` of `ODE.sturmSin`. -/
noncomputable def sturmSinDeriv (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  sturmPropMat q x lam 1 1

/-- Matrix-entry unfolding of `ODE.sturmSinDeriv`. -/
theorem sturmSinDeriv_def (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    sturmSinDeriv q x lam = sturmPropMat q x lam 1 1 := by rfl

/-- At `x = 0`, `ODE.sturmSinDeriv` equals `1`. -/
@[simp]
theorem sturmSinDeriv_zero (q : ℝ → ℝ) (lam : ℂ) : sturmSinDeriv q 0 lam = 1 := by
  simp [sturmSinDeriv_def]

/-- Half-integral of the potential `Q(x) := (1 / 2) * ∫ t in 0..x, q t` appearing in the first-order
high-frequency asymptotic correction. -/
noncomputable def sturmHalfInt (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, q t

/-- Unfolded integral definition of `ODE.sturmHalfInt`. -/
theorem sturmHalfInt_def (q : ℝ → ℝ) (x : ℝ) :
    sturmHalfInt q x = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, q t := by rfl

/-- At `x = 0`, `ODE.sturmHalfInt` equals `0`. -/
@[simp]
theorem sturmHalfInt_zero (q : ℝ → ℝ) : sturmHalfInt q 0 = 0 := by
  simp [sturmHalfInt_def]

/-- Second-order asymptotic coefficient
`q₁(x) := (q x - q 0) / 4 - (1 / 2) * (sturmHalfInt q x) ^ 2` appearing at order `k ^ (-2)`. -/
noncomputable def sturmSecondCoeff (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (q x - q 0) / 4 - (1 / 2 : ℝ) * (sturmHalfInt q x) ^ 2

/-- Unfolded formula for `ODE.sturmSecondCoeff`. -/
theorem sturmSecondCoeff_def (q : ℝ → ℝ) (x : ℝ) :
    sturmSecondCoeff q x = (q x - q 0) / 4 - (1 / 2 : ℝ) * (sturmHalfInt q x) ^ 2 := by rfl

/-- At `x = 0`, `ODE.sturmSecondCoeff` equals `0`. -/
@[simp]
theorem sturmSecondCoeff_zero (q : ℝ → ℝ) : sturmSecondCoeff q 0 = 0 := by
  simp [sturmSecondCoeff_def]

end Definitions

/-! ### Fundamental ODE Properties, Wronskian, Symmetry, and Entire Analyticity -/

section BasicProperties

private noncomputable def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      rw [one_mul]
      have h1 : ‖A i j‖₊ ≤ ∑ k : Fin 2, ‖A i k‖₊ := by
        fin_cases j <;> simp [Fin.sum_univ_two]
      have h2 : ∑ k : Fin 2, ‖A i k‖₊ ≤ Finset.univ.sup fun r ↦ ∑ k : Fin 2, ‖A r k‖₊ :=
        Finset.le_sup (f := fun r ↦ ∑ k : Fin 2, ‖A r k‖₊) (Finset.mem_univ i)
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast h1.trans h2

private noncomputable def matrixConjCLE :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.map (starRingEnd ℂ)
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun r A ↦ by ext i j; simp }
    1 fun A ↦ by
      rw [one_mul, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
      simp [Matrix.map_apply]

private lemma sturmGenMat_mul_apply (q : ℝ → ℝ) (lam : ℂ) (x : ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (sturmGenMat q lam x * B) i j =
      if i = 0 then B 1 j else ((sturmClampPot q x : ℂ) - lam) * B 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- **Matrix differential equation for `ODE.sturmPropMat`.** For `q` continuous on `[0, 1]`,
`x ↦ sturmPropMat q x lam` has derivative `sturmGenMat q lam x * sturmPropMat q x lam` at every
`x : ℝ`. -/
theorem hasDerivAt_sturmPropMat {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    HasDerivAt (fun t ↦ sturmPropMat q t lam) (sturmGenMat q lam x * sturmPropMat q x lam) x :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_sturmGenMat hq lam) x

private lemma hasDerivAt_sturmPropMat_entry {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (x : ℝ) (lam : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t ↦ sturmPropMat q t lam i j)
      ((sturmGenMat q lam x * sturmPropMat q x lam) i j) x :=
  ((entryCLM i j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_sturmPropMat hq x lam)

/-- Spatial derivative of `ODE.sturmCos`: at every `x : ℝ`, `∂ₓ C(x, lam) = C'(x, lam)`. -/
theorem hasDerivAt_sturmCos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    HasDerivAt (fun t ↦ sturmCos q t lam) (sturmCosDeriv q x lam) x := by
  simpa [sturmCos_def, sturmCosDeriv_def, sturmGenMat_mul_apply] using
    hasDerivAt_sturmPropMat_entry hq x lam 0 0

/-- Spatial derivative of `ODE.sturmCosDeriv` globally on `ℝ`, using the clamped potential
`ODE.sturmClampPot q x`. -/
theorem hasDerivAt_sturmCosDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    HasDerivAt (fun t ↦ sturmCosDeriv q t lam)
      (((sturmClampPot q x : ℂ) - lam) * sturmCos q x lam) x := by
  simpa [sturmCos_def, sturmCosDeriv_def, sturmGenMat_mul_apply] using
    hasDerivAt_sturmPropMat_entry hq x lam 1 0

/-- Spatial derivative of `ODE.sturmCosDeriv` on `[0, 1]`, using `q x` directly. -/
theorem hasDerivAt_sturmCosDeriv_of_mem {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    HasDerivAt (fun t ↦ sturmCosDeriv q t lam) (((q x : ℂ) - lam) * sturmCos q x lam) x := by
  simpa only [sturmClampPot_of_mem q hx] using hasDerivAt_sturmCosDeriv hq x lam

/-- Spatial derivative of `ODE.sturmSin`: at every `x : ℝ`, `∂ₓ S(x, lam) = S'(x, lam)`. -/
theorem hasDerivAt_sturmSin {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    HasDerivAt (fun t ↦ sturmSin q t lam) (sturmSinDeriv q x lam) x := by
  simpa [sturmSin_def, sturmSinDeriv_def, sturmGenMat_mul_apply] using
    hasDerivAt_sturmPropMat_entry hq x lam 0 1

/-- Spatial derivative of `ODE.sturmSinDeriv` globally on `ℝ`, using the clamped potential
`ODE.sturmClampPot q x`. -/
theorem hasDerivAt_sturmSinDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    HasDerivAt (fun t ↦ sturmSinDeriv q t lam)
      (((sturmClampPot q x : ℂ) - lam) * sturmSin q x lam) x := by
  simpa [sturmSin_def, sturmSinDeriv_def, sturmGenMat_mul_apply] using
    hasDerivAt_sturmPropMat_entry hq x lam 1 1

/-- Spatial derivative of `ODE.sturmSinDeriv` on `[0, 1]`, using `q x` directly. -/
theorem hasDerivAt_sturmSinDeriv_of_mem {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    HasDerivAt (fun t ↦ sturmSinDeriv q t lam) (((q x : ℂ) - lam) * sturmSin q x lam) x := by
  simpa only [sturmClampPot_of_mem q hx] using hasDerivAt_sturmSinDeriv hq x lam

/-- Within-`[0, 1]` spatial derivative of `ODE.sturmCos`. -/
theorem hasDerivWithinAt_sturmCos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    HasDerivWithinAt (fun t ↦ sturmCos q t lam) (sturmCosDeriv q x lam) (Icc 0 1) x :=
  (hasDerivAt_sturmCos hq x lam).hasDerivWithinAt

/-- Within-`[0, 1]` spatial derivative of `ODE.sturmCosDeriv` using `q x` directly. -/
theorem hasDerivWithinAt_sturmCosDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    HasDerivWithinAt (fun t ↦ sturmCosDeriv q t lam)
      (((q x : ℂ) - lam) * sturmCos q x lam) (Icc 0 1) x :=
  (hasDerivAt_sturmCosDeriv_of_mem hq hx lam).hasDerivWithinAt

/-- Within-`[0, 1]` spatial derivative of `ODE.sturmSin`. -/
theorem hasDerivWithinAt_sturmSin {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    HasDerivWithinAt (fun t ↦ sturmSin q t lam) (sturmSinDeriv q x lam) (Icc 0 1) x :=
  (hasDerivAt_sturmSin hq x lam).hasDerivWithinAt

/-- Within-`[0, 1]` spatial derivative of `ODE.sturmSinDeriv` using `q x` directly. -/
theorem hasDerivWithinAt_sturmSinDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    HasDerivWithinAt (fun t ↦ sturmSinDeriv q t lam)
      (((q x : ℂ) - lam) * sturmSin q x lam) (Icc 0 1) x :=
  (hasDerivAt_sturmSinDeriv_of_mem hq hx lam).hasDerivWithinAt

/-- Spatial `deriv` of `ODE.sturmCos` equals `ODE.sturmCosDeriv`. -/
theorem deriv_sturmCos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    deriv (fun t ↦ sturmCos q t lam) x = sturmCosDeriv q x lam :=
  (hasDerivAt_sturmCos hq x lam).deriv

/-- Spatial `deriv` of `ODE.sturmSin` equals `ODE.sturmSinDeriv`. -/
theorem deriv_sturmSin {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    deriv (fun t ↦ sturmSin q t lam) x = sturmSinDeriv q x lam :=
  (hasDerivAt_sturmSin hq x lam).deriv

/-- Second spatial derivative of `ODE.sturmCos` on `[0, 1]`. -/
theorem hasDerivAt_deriv_sturmCos_of_mem {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    HasDerivAt (deriv (fun t ↦ sturmCos q t lam)) (((q x : ℂ) - lam) * sturmCos q x lam) x := by
  have hfun : deriv (fun t ↦ sturmCos q t lam) = fun t ↦ sturmCosDeriv q t lam :=
    funext fun t ↦ deriv_sturmCos hq t lam
  rw [hfun]
  exact hasDerivAt_sturmCosDeriv_of_mem hq hx lam

/-- Second spatial derivative of `ODE.sturmSin` on `[0, 1]`. -/
theorem hasDerivAt_deriv_sturmSin_of_mem {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    HasDerivAt (deriv (fun t ↦ sturmSin q t lam)) (((q x : ℂ) - lam) * sturmSin q x lam) x := by
  have hfun : deriv (fun t ↦ sturmSin q t lam) = fun t ↦ sturmSinDeriv q t lam :=
    funext fun t ↦ deriv_sturmSin hq t lam
  rw [hfun]
  exact hasDerivAt_sturmSinDeriv_of_mem hq hx lam

/-- Spatial continuity of `x ↦ ODE.sturmCos q x lam` on `ℝ`. -/
theorem continuous_sturmCos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    Continuous (fun x ↦ sturmCos q x lam) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_sturmCos hq x lam).continuousAt

/-- Spatial continuity of `x ↦ ODE.sturmCosDeriv q x lam` on `ℝ`. -/
theorem continuous_sturmCosDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    Continuous (fun x ↦ sturmCosDeriv q x lam) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_sturmCosDeriv hq x lam).continuousAt

/-- Spatial continuity of `x ↦ ODE.sturmSin q x lam` on `ℝ`. -/
theorem continuous_sturmSin {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    Continuous (fun x ↦ sturmSin q x lam) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_sturmSin hq x lam).continuousAt

/-- Spatial continuity of `x ↦ ODE.sturmSinDeriv q x lam` on `ℝ`. -/
theorem continuous_sturmSinDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (lam : ℂ) :
    Continuous (fun x ↦ sturmSinDeriv q x lam) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_sturmSinDeriv hq x lam).continuousAt

/-- **Liouville–Abel–Jacobi determinant identity.** Since `ODE.sturmGenMat q lam` is trace-free,
`det (ODE.sturmPropMat q x lam) = 1` for every `x : ℝ` and `lam : ℂ`. -/
theorem det_sturmPropMat {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    (sturmPropMat q x lam).det = 1 := by
  have hdet (t : ℝ) : HasDerivAt (fun s ↦ (sturmPropMat q s lam).det) 0 t := by
    simpa only [trace_sturmGenMat, zero_mul] using
      Matrix.hasDerivAt_det_of_mul_left (hasDerivAt_sturmPropMat hq t lam)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdet t).differentiableAt)
    (fun t ↦ (hdet t).deriv) x 0
  simpa using hconst

/-- **Constant unit Wronskian.** For every `x : ℝ` and `lam : ℂ`,
`C(x, lam) S'(x, lam) - C'(x, lam) S(x, lam) = 1`. -/
theorem sturm_wronskian_eq_one {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    sturmCos q x lam * sturmSinDeriv q x lam - sturmCosDeriv q x lam * sturmSin q x lam = 1 := by
  have hdet := det_sturmPropMat hq x lam
  rw [Matrix.det_fin_two, mul_comm (sturmPropMat q x lam 0 1)] at hdet
  simpa only [sturmCos_def, sturmSinDeriv_def, sturmCosDeriv_def, sturmSin_def] using hdet

private lemma sturm_rep_Icc {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) {lam : ℂ}
    {y y' : ℝ → ℂ}
    (hy : ∀ t ∈ Icc 0 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hy' : ∀ t ∈ Icc 0 1, HasDerivWithinAt y' (((q t : ℂ) - lam) * y t) (Icc 0 1) t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    y x = y 0 * sturmCos q x lam + y' 0 * sturmSin q x lam ∧
      y' x = y 0 * sturmCosDeriv q x lam + y' 0 * sturmSinDeriv q x lam := by
  let u₁ : ℝ → ℂ := fun t ↦ sturmSinDeriv q t lam * y t - sturmSin q t lam * y' t
  let u₂ : ℝ → ℂ := fun t ↦ -(sturmCosDeriv q t lam * y t) + sturmCos q t lam * y' t
  have hu₁ : ∀ t ∈ Icc 0 1, HasDerivWithinAt u₁ 0 (Icc 0 1) t := fun t ht ↦ by
    have hd := ((hasDerivWithinAt_sturmSinDeriv hq ht lam).mul (hy t ht)).sub
      ((hasDerivWithinAt_sturmSin hq t lam).mul (hy' t ht))
    exact hd.congr_deriv (by ring)
  have hu₂ : ∀ t ∈ Icc 0 1, HasDerivWithinAt u₂ 0 (Icc 0 1) t := fun t ht ↦ by
    have hd := (((hasDerivWithinAt_sturmCosDeriv hq ht lam).mul (hy t ht)).neg).add
      ((hasDerivWithinAt_sturmCos hq t lam).mul (hy' t ht))
    exact hd.congr_deriv (by ring)
  have h0mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hu₁ (fun _ _ ↦ norm_zero.le) hx h0mem
  have h2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hu₂ (fun _ _ ↦ norm_zero.le) hx h0mem
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1 h2
  have hu₁x : u₁ x = y 0 := h1.symm.trans (by simp [u₁])
  have hu₂x : u₂ x = y' 0 := h2.symm.trans (by simp [u₂])
  have hw := sturm_wronskian_eq_one hq x lam
  constructor
  · calc y x = (sturmCos q x lam * sturmSinDeriv q x lam -
            sturmCosDeriv q x lam * sturmSin q x lam) * y x := by rw [hw, one_mul]
      _ = u₁ x * sturmCos q x lam + u₂ x * sturmSin q x lam := by simp only [u₁, u₂]; ring
      _ = y 0 * sturmCos q x lam + y' 0 * sturmSin q x lam := by rw [hu₁x, hu₂x]
  · calc y' x = (sturmCos q x lam * sturmSinDeriv q x lam -
            sturmCosDeriv q x lam * sturmSin q x lam) * y' x := by rw [hw, one_mul]
      _ = u₁ x * sturmCosDeriv q x lam + u₂ x * sturmSinDeriv q x lam := by
            simp only [u₁, u₂]; ring
      _ = y 0 * sturmCosDeriv q x lam + y' 0 * sturmSinDeriv q x lam := by rw [hu₁x, hu₂x]

/-- **General solution representation on `[0, 1]`.** Every differentiable pair `(y, y')` solving
`∂ₓ y = y'` and `∂ₓ y' = (q - lam) y` within `[0, 1]` satisfies
`y x = y 0 * C(x, lam) + y' 0 * S(x, lam)` for all `x ∈ [0, 1]`. -/
theorem eq_sturmCos_add_sturmSin_of_hasDerivWithinAt {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) {lam : ℂ} {y y' : ℝ → ℂ}
    (hy : ∀ t ∈ Icc 0 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hy' : ∀ t ∈ Icc 0 1, HasDerivWithinAt y' (((q t : ℂ) - lam) * y t) (Icc 0 1) t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    y x = y 0 * sturmCos q x lam + y' 0 * sturmSin q x lam :=
  (sturm_rep_Icc hq hy hy' hx).1

/-- **General derivative representation on `[0, 1]`.** Every differentiable pair `(y, y')` solving
`∂ₓ y = y'` and `∂ₓ y' = (q - lam) y` within `[0, 1]` satisfies
`y' x = y 0 * C'(x, lam) + y' 0 * S'(x, lam)` for all `x ∈ [0, 1]`. -/
theorem eq_sturmCosDeriv_add_sturmSinDeriv_of_hasDerivWithinAt {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) {lam : ℂ} {y y' : ℝ → ℂ}
    (hy : ∀ t ∈ Icc 0 1, HasDerivWithinAt y (y' t) (Icc 0 1) t)
    (hy' : ∀ t ∈ Icc 0 1, HasDerivWithinAt y' (((q t : ℂ) - lam) * y t) (Icc 0 1) t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    y' x = y 0 * sturmCosDeriv q x lam + y' 0 * sturmSinDeriv q x lam :=
  (sturm_rep_Icc hq hy hy' hx).2

/-- **Conjugation symmetry of `ODE.sturmPropMat`.** Entrywise complex conjugation maps
`ODE.sturmPropMat q x lam` to `ODE.sturmPropMat q x (starRingEnd ℂ lam)`. -/
theorem sturmPropMat_conj {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    (sturmPropMat q x lam).map (starRingEnd ℂ) = sturmPropMat q x (starRingEnd ℂ lam) := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun s ↦ (sturmPropMat q s lam).map (starRingEnd ℂ))
        (sturmGenMat q (starRingEnd ℂ lam) t * (sturmPropMat q t lam).map (starRingEnd ℂ)) t := by
    have hd := matrixConjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sturmPropMat hq t lam)
    refine hd.congr_deriv ?_
    change (sturmGenMat q lam t * sturmPropMat q t lam).map (starRingEnd ℂ) = _
    rw [Matrix.map_mul, sturmGenMat_conj]
  have huniq := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_sturmGenMat hq (starRingEnd ℂ lam)) hderiv x
  simpa [sturmPropMat_def] using huniq

/-- Conjugation symmetry of `ODE.sturmCos`: `conj (C(x, lam)) = C(x, conj lam)`. -/
theorem sturmCos_conj {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    starRingEnd ℂ (sturmCos q x lam) = sturmCos q x (starRingEnd ℂ lam) := by
  simpa [sturmCos_def] using congrFun (congrFun (sturmPropMat_conj hq x lam) 0) 0

/-- Conjugation symmetry of `ODE.sturmCosDeriv`: `conj (C'(x, lam)) = C'(x, conj lam)`. -/
theorem sturmCosDeriv_conj {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    starRingEnd ℂ (sturmCosDeriv q x lam) = sturmCosDeriv q x (starRingEnd ℂ lam) := by
  simpa [sturmCosDeriv_def] using congrFun (congrFun (sturmPropMat_conj hq x lam) 1) 0

/-- Conjugation symmetry of `ODE.sturmSin`: `conj (S(x, lam)) = S(x, conj lam)`. -/
theorem sturmSin_conj {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    starRingEnd ℂ (sturmSin q x lam) = sturmSin q x (starRingEnd ℂ lam) := by
  simpa [sturmSin_def] using congrFun (congrFun (sturmPropMat_conj hq x lam) 0) 1

/-- Conjugation symmetry of `ODE.sturmSinDeriv`: `conj (S'(x, lam)) = S'(x, conj lam)`. -/
theorem sturmSinDeriv_conj {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) (lam : ℂ) :
    starRingEnd ℂ (sturmSinDeriv q x lam) = sturmSinDeriv q x (starRingEnd ℂ lam) := by
  simpa [sturmSinDeriv_def] using congrFun (congrFun (sturmPropMat_conj hq x lam) 1) 1

/-- Real-valuedness of `ODE.sturmCos` for real spectral parameters `lam : ℝ`. -/
theorem sturmCos_ofReal_im {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x lam : ℝ) :
    (sturmCos q x (lam : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, sturmCos_conj hq, Complex.conj_ofReal]

/-- Real-valuedness of `ODE.sturmCosDeriv` for real spectral parameters `lam : ℝ`. -/
theorem sturmCosDeriv_ofReal_im {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x lam : ℝ) :
    (sturmCosDeriv q x (lam : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, sturmCosDeriv_conj hq, Complex.conj_ofReal]

/-- Real-valuedness of `ODE.sturmSin` for real spectral parameters `lam : ℝ`. -/
theorem sturmSin_ofReal_im {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x lam : ℝ) :
    (sturmSin q x (lam : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, sturmSin_conj hq, Complex.conj_ofReal]

/-- Real-valuedness of `ODE.sturmSinDeriv` for real spectral parameters `lam : ℝ`. -/
theorem sturmSinDeriv_ofReal_im {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x lam : ℝ) :
    (sturmSinDeriv q x (lam : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, sturmSinDeriv_conj hq, Complex.conj_ofReal]

private lemma hasFDerivAt_dysonSeriesLeft_extendIcc_complexAffine {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B]
    {A₀ : ℝ → B} (hA₀ : ContinuousOn A₀ (Icc 0 1)) (B₀ J : B)
    (hJ : ∀ X : B, J * X = X * J) (x : ℝ) (lam : ℂ) :
    ∃ F : ℂ →L[ℝ] B,
      HasFDerivAt
        (fun z : ℂ ↦ TauCeti.dysonSeriesLeft
          (TauCeti.extendIcc 0 1 zero_le_one
            (fun t ↦ A₀ t + z.re • B₀ + z.im • (J * B₀))) x)
        F lam ∧
      ∀ v : ℂ, F v =
        v.re • (∫ s in (0 : ℝ)..x,
          TauCeti.linearPropagator (TauCeti.extendIcc 0 1 zero_le_one
            (fun t ↦ A₀ t + lam.re • B₀ + lam.im • (J * B₀))) x s * B₀ *
          TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one
            (fun t ↦ A₀ t + lam.re • B₀ + lam.im • (J * B₀))) s) +
        v.im • (J * ∫ s in (0 : ℝ)..x,
          TauCeti.linearPropagator (TauCeti.extendIcc 0 1 zero_le_one
            (fun t ↦ A₀ t + lam.re • B₀ + lam.im • (J * B₀))) x s * B₀ *
          TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one
            (fun t ↦ A₀ t + lam.re • B₀ + lam.im • (J * B₀))) s) := by
  let dCLM : ℂ →L[ℝ] B :=
    (Complex.reCLM.smulRight B₀) + (Complex.imCLM.smulRight (J * B₀))
  let M : ℂ → ℝ → B := fun z t ↦ A₀ t + z.re • B₀ + z.im • (J * B₀)
  let DM : ℂ → ℝ → ℂ →L[ℝ] B := fun _ _ ↦ dCLM
  have hM_eq : ∀ t : ℝ, (fun z : ℂ ↦ M z t) = fun z ↦ A₀ t + dCLM z := fun t ↦ by
    funext z; simp [M, dCLM, add_assoc]
  have hM : ContinuousOn (fun p : ℂ × ℝ ↦ M p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
    have heq : (fun p : ℂ × ℝ ↦ M p.1 p.2) = fun p ↦ A₀ p.2 + dCLM p.1 :=
      funext fun p ↦ congrFun (hM_eq p.2) p.1
    rw [heq]
    exact (hA₀.comp (continuousOn_snd : ContinuousOn (fun p : ℂ × ℝ ↦ p.2)
      (univ ×ˢ Icc (0 : ℝ) 1)) fun _ hp ↦ hp.2).add
      (dCLM.continuous.comp continuous_fst).continuousOn
  have hDM : ContinuousOn (fun p : ℂ × ℝ ↦ DM p.1 p.2) (univ ×ˢ Icc 0 1) := continuousOn_const
  have hderiv : ∀ p ∈ (univ : Set ℂ), ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun z ↦ M z t) (DM p t) p := fun p _ t _ ↦ by
    rw [hM_eq t]; exact dCLM.hasFDerivAt.const_add (A₀ t)
  have hf := TauCeti.hasFDerivAt_dysonSeriesLeft_extendIcc (M := M) (DM := DM)
    isOpen_univ zero_le_one hM hDM hderiv (mem_univ lam) x
  have hDM_ext : (fun q ↦ TauCeti.extendIcc 0 1 zero_le_one (DM q)) = DM := by
    ext q t v; simp [DM, TauCeti.extendIcc_apply]
  rw [hDM_ext] at hf
  refine ⟨_, hf, fun v ↦ ?_⟩
  let Mlam := TauCeti.extendIcc 0 1 zero_le_one (M lam)
  let P : ℝ → B := fun s ↦ TauCeti.linearPropagator Mlam x s
  let Q : ℝ → B := TauCeti.dysonSeriesLeft Mlam
  have hcontM : Continuous Mlam :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one
      ((hA₀.add continuousOn_const).add continuousOn_const)
  have hP : Continuous P :=
    (TauCeti.continuous_linearPropagator hcontM).comp (continuous_const.prodMk continuous_id)
  have hQ : Continuous Q := TauCeti.continuous_dysonSeriesLeft hcontM
  have hint1 : IntervalIntegrable (fun s ↦ P s * B₀ * Q s) MeasureTheory.volume 0 x :=
    ((hP.mul continuous_const).mul hQ).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun s ↦ P s * (J * B₀) * Q s) MeasureTheory.volume 0 x :=
    ((hP.mul continuous_const).mul hQ).intervalIntegrable 0 x
  have hsplit : (fun s ↦ P s * DM lam s v * Q s) =
      fun s ↦ v.re • (P s * B₀ * Q s) + v.im • (P s * (J * B₀) * Q s) := by
    ext s; simp [DM, dCLM, mul_add, add_mul]
  have hJe : (fun s ↦ P s * (J * B₀) * Q s) =
      fun s ↦ ContinuousLinearMap.mul ℝ B J (P s * B₀ * Q s) := by
    ext s
    simp only [ContinuousLinearMap.mul_apply']
    calc P s * (J * B₀) * Q s = (P s * J) * B₀ * Q s := by simp only [mul_assoc]
      _ = (J * P s) * B₀ * Q s := by rw [hJ]
      _ = J * (P s * B₀ * Q s) := by simp only [mul_assoc]
  have hJ_pull : (∫ s in (0 : ℝ)..x, P s * (J * B₀) * Q s) =
      J * ∫ s in (0 : ℝ)..x, P s * B₀ * Q s := by
    rw [hJe, (ContinuousLinearMap.mul ℝ B J).intervalIntegral_comp_comm hint1]
    rfl
  rw [TauCeti.dysonLeftFDeriv_apply (M := fun q ↦ TauCeti.extendIcc 0 1 zero_le_one (M q))
    (DM := DM) hcontM continuous_const]
  change ∫ s in (0 : ℝ)..x, P s * DM lam s v * Q s =
    v.re • (∫ s in (0 : ℝ)..x, P s * B₀ * Q s) + v.im • (J * ∫ s in (0 : ℝ)..x, P s * B₀ * Q s)
  have hadd := intervalIntegral.integral_add (hint1.smul v.re) (hint2.smul v.im)
  dsimp only [Pi.smul_apply] at hadd
  rw [hsplit, hadd, intervalIntegral.integral_smul, intervalIntegral.integral_smul, hJ_pull]

/-- **Complex differentiability of `ODE.sturmPropMat` in `lam` (Duhamel derivative).**
For `q` continuous on `[0, 1]` and fixed `x : ℝ`, `lam ↦ sturmPropMat q x lam` is complex
differentiable everywhere on `ℂ`, with derivative given by the Duhamel integral. -/
theorem hasDerivAt_sturmPropMat_lam {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    HasDerivAt (sturmPropMat q x)
      (∫ s in (0 : ℝ)..x,
        TauCeti.linearPropagator (sturmGenMat q lam) x s *
          (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (-1 : ℂ) else 0) *
          sturmPropMat q s lam) lam := by
  let A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then (q t : ℂ) else 0
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (-1 : ℂ) else 0
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun _ ↦ Complex.I
  have hJ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, J * X = X * J := fun X ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, mul_comm]
  have hA₀ : ContinuousOn A₀ (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Set.domRestrict_def, A₀, Matrix.of_apply]
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.1 hq)
    · exact continuous_const
  have hclamp : ∀ z : ℂ,
      TauCeti.extendIcc 0 1 zero_le_one (fun t ↦ A₀ t + z.re • B₀ + z.im • (J * B₀)) =
        sturmGenMat q z := by
    intro z
    ext s i j
    fin_cases i <;> fin_cases j
    · simp [A₀, B₀, J, sturmGenMat_apply]
    · simp [A₀, B₀, J, sturmGenMat_apply]
    · apply Complex.ext <;>
        simp [A₀, B₀, J, TauCeti.extendIcc_apply, sturmGenMat_apply, sturmClampPot_apply,
          Matrix.mul_apply, Complex.real_smul, sub_eq_add_neg]
    · simp [A₀, B₀, J, sturmGenMat_apply]
  obtain ⟨F, hF, hFeval⟩ := hasFDerivAt_dysonSeriesLeft_extendIcc_complexAffine hA₀ B₀ J hJ x lam
  simp only [hclamp, ← sturmPropMat_def] at hF hFeval
  have hC : ∀ v : ℂ,
      F v = v • (∫ s in (0 : ℝ)..x,
        TauCeti.linearPropagator (sturmGenMat q lam) x s * B₀ * sturmPropMat q s lam) := by
    intro v
    rw [hFeval v]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, J,
      Matrix.diagonal_mul]
    conv_rhs => rw [← Complex.re_add_im v]
    ring
  have hlo :
      (fun z ↦ sturmPropMat q x z - sturmPropMat q x lam - F (z - lam)) =
      (fun z ↦ sturmPropMat q x z - sturmPropMat q x lam - (z - lam) •
        (∫ s in (0 : ℝ)..x,
          TauCeti.linearPropagator (sturmGenMat q lam) x s * B₀ * sturmPropMat q s lam)) :=
    funext fun z ↦ by rw [hC (z - lam)]
  exact hasDerivAt_iff_isLittleO.2 (hlo ▸ hF.isLittleO)

/-- Complex differentiability of `lam ↦ ODE.sturmPropMat q x lam` on `ℂ`. -/
theorem differentiable_sturmPropMat_lam {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) :
    Differentiable ℂ (sturmPropMat q x) :=
  fun lam ↦ (hasDerivAt_sturmPropMat_lam hq x lam).differentiableAt

/-- Entire complex differentiability of `lam ↦ ODE.sturmCos q x lam` on `ℂ`. -/
theorem differentiable_sturmCos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) :
    Differentiable ℂ (sturmCos q x) := fun lam ↦
  ((entryCLM 0 0).hasFDerivAt.comp_hasDerivAt lam
    (hasDerivAt_sturmPropMat_lam hq x lam)).differentiableAt

/-- Entire complex differentiability of `lam ↦ ODE.sturmCosDeriv q x lam` on `ℂ`. -/
theorem differentiable_sturmCosDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) :
    Differentiable ℂ (sturmCosDeriv q x) := fun lam ↦
  ((entryCLM 1 0).hasFDerivAt.comp_hasDerivAt lam
    (hasDerivAt_sturmPropMat_lam hq x lam)).differentiableAt

/-- Entire complex differentiability of `lam ↦ ODE.sturmSin q x lam` on `ℂ`. -/
theorem differentiable_sturmSin {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) :
    Differentiable ℂ (sturmSin q x) := fun lam ↦
  ((entryCLM 0 1).hasFDerivAt.comp_hasDerivAt lam
    (hasDerivAt_sturmPropMat_lam hq x lam)).differentiableAt

/-- Entire complex differentiability of `lam ↦ ODE.sturmSinDeriv q x lam` on `ℂ`. -/
theorem differentiable_sturmSinDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ) :
    Differentiable ℂ (sturmSinDeriv q x) := fun lam ↦
  ((entryCLM 1 1).hasFDerivAt.comp_hasDerivAt lam
    (hasDerivAt_sturmPropMat_lam hq x lam)).differentiableAt

/-- Holomorphicity of `lam ↦ ODE.sturmCos q x lam` on any set `s : Set ℂ`. -/
theorem analyticOnNhd_sturmCos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ)
    {s : Set ℂ} : AnalyticOnNhd ℂ (sturmCos q x) s :=
  fun _ _ ↦ (differentiable_sturmCos hq x).analyticAt _

/-- Holomorphicity of `lam ↦ ODE.sturmCosDeriv q x lam` on any set `s : Set ℂ`. -/
theorem analyticOnNhd_sturmCosDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ)
    {s : Set ℂ} : AnalyticOnNhd ℂ (sturmCosDeriv q x) s :=
  fun _ _ ↦ (differentiable_sturmCosDeriv hq x).analyticAt _

/-- Holomorphicity of `lam ↦ ODE.sturmSin q x lam` on any set `s : Set ℂ`. -/
theorem analyticOnNhd_sturmSin {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ)
    {s : Set ℂ} : AnalyticOnNhd ℂ (sturmSin q x) s :=
  fun _ _ ↦ (differentiable_sturmSin hq x).analyticAt _

/-- Holomorphicity of `lam ↦ ODE.sturmSinDeriv q x lam` on any set `s : Set ℂ`. -/
theorem analyticOnNhd_sturmSinDeriv {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (x : ℝ)
    {s : Set ℂ} : AnalyticOnNhd ℂ (sturmSinDeriv q x) s :=
  fun _ _ ↦ (differentiable_sturmSinDeriv hq x).analyticAt _

end BasicProperties

/-! ### Volterra Integral Representation and Exponential Grönwall Bounds -/

section Volterra

private lemma hasDerivAt_cos_k_sub (k : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (k * ((x : ℂ) - s)))
      (k * Complex.sin (k * ((x : ℂ) - t))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * ((x : ℂ) - z)) (-k) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_sub (x : ℂ)).const_mul k
  simpa [mul_comm] using hlin.ccos.comp_ofReal

private lemma hasDerivAt_sin_k_sub (k : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (k * ((x : ℂ) - s)))
      (-k * Complex.cos (k * ((x : ℂ) - t))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * ((x : ℂ) - z)) (-k) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_sub (x : ℂ)).const_mul k
  simpa [mul_comm] using hlin.csin.comp_ofReal

private lemma volterra_sol_eq {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} (hk : k ≠ 0) {y y' : ℝ → ℂ}
    (hyc : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Icc 0 1, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc 0 1, HasDerivAt y' (((q t : ℂ) - k ^ 2) * y t) t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    y x = Complex.cos (k * x) * y 0 + Complex.sin (k * x) / k * y' 0 +
      ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * y t := by
  have hsub : uIcc 0 x ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hderiv : ∀ t ∈ uIcc 0 x,
      HasDerivAt (fun s : ℝ ↦ Complex.cos (k * ((x : ℂ) - s)) * y s +
          Complex.sin (k * ((x : ℂ) - s)) / k * y' s)
        (Complex.sin (k * (x - t)) / k * (q t : ℂ) * y t) t := by
    intro t ht
    have ht1 : t ∈ Icc 0 1 := hsub ht
    have h1 := (hasDerivAt_cos_k_sub k x t).mul (hy t ht1)
    have h2 := ((hasDerivAt_sin_k_sub k x t).div_const k).mul (hy' t ht1)
    refine (h1.add h2).congr_deriv ?_
    field_simp [hk]
    ring
  have hsin_cont : Continuous fun t : ℝ ↦ Complex.sin (k * ((x : ℂ) - t)) / k :=
    (Complex.continuous_sin.comp (continuous_const.mul
      ((continuous_const : Continuous fun _ : ℝ ↦ (x : ℂ)).sub
        Complex.continuous_ofReal))).div_const k
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.sin (k * (x - t)) / k * (q t : ℂ) * y t) (uIcc 0 x) :=
    (hsin_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (hq.mono hsub))).mul
      (hyc.mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero,
    zero_div, zero_mul, add_zero, one_mul, sub_zero] at hftc
  linear_combination -hftc

private lemma volterra_deriv_eq {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (k : ℂ) {y y' : ℝ → ℂ}
    (hyc : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Icc 0 1, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc 0 1, HasDerivAt y' (((q t : ℂ) - k ^ 2) * y t) t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    y' x = -k * Complex.sin (k * x) * y 0 + Complex.cos (k * x) * y' 0 +
      ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * y t := by
  have hsub : uIcc 0 x ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hderiv : ∀ t ∈ uIcc 0 x,
      HasDerivAt (fun s : ℝ ↦ -k * Complex.sin (k * ((x : ℂ) - s)) * y s +
          Complex.cos (k * ((x : ℂ) - s)) * y' s)
        (Complex.cos (k * (x - t)) * (q t : ℂ) * y t) t := by
    intro t ht
    have ht1 : t ∈ Icc 0 1 := hsub ht
    have h1 := ((hasDerivAt_sin_k_sub k x t).const_mul (-k)).mul (hy t ht1)
    have h2 := (hasDerivAt_cos_k_sub k x t).mul (hy' t ht1)
    refine (h1.add h2).congr_deriv ?_
    ring
  have hcos_cont : Continuous fun t : ℝ ↦ Complex.cos (k * ((x : ℂ) - t)) :=
    Complex.continuous_cos.comp (continuous_const.mul
      ((continuous_const : Continuous fun _ : ℝ ↦ (x : ℂ)).sub Complex.continuous_ofReal))
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.cos (k * (x - t)) * (q t : ℂ) * y t) (uIcc 0 x) :=
    (hcos_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (hq.mono hsub))).mul
      (hyc.mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.sin_zero, Complex.cos_zero,
    zero_mul, one_mul, zero_add, sub_zero] at hftc
  linear_combination -hftc

/-- **Volterra integral equation for `ODE.sturmCos`.** For `q` continuous on `[0, 1]`, `k ≠ 0`,
and `x ∈ [0, 1]`, `C(x, k ^ 2)` satisfies
`C(x, k ^ 2) = cos (k * x) + ∫ t in 0..x, sin (k * (x - t)) / k * q t * C(t, k ^ 2)`. -/
theorem sturmCos_eq_volterra {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    sturmCos q x (k ^ 2) = Complex.cos (k * x) +
      ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * sturmCos q t (k ^ 2) := by
  have h := volterra_sol_eq hq hk (continuous_sturmCos hq (k ^ 2)).continuousOn
    (fun t _ ↦ hasDerivAt_sturmCos hq t (k ^ 2))
    (fun t ht ↦ hasDerivAt_sturmCosDeriv_of_mem hq ht (k ^ 2)) hx
  simpa only [sturmCos_zero, sturmCosDeriv_zero, mul_one, mul_zero, add_zero] using h

/-- **Volterra integral equation for `ODE.sturmSin`.** For `q` continuous on `[0, 1]`, `k ≠ 0`,
and `x ∈ [0, 1]`, `S(x, k ^ 2)` satisfies
`S(x, k ^ 2) = sin (k * x) / k + ∫ t in 0..x, sin (k * (x - t)) / k * q t * S(t, k ^ 2)`. -/
theorem sturmSin_eq_volterra {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {k : ℂ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    sturmSin q x (k ^ 2) = Complex.sin (k * x) / k +
      ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * sturmSin q t (k ^ 2) := by
  have h := volterra_sol_eq hq hk (continuous_sturmSin hq (k ^ 2)).continuousOn
    (fun t _ ↦ hasDerivAt_sturmSin hq t (k ^ 2))
    (fun t ht ↦ hasDerivAt_sturmSinDeriv_of_mem hq ht (k ^ 2)) hx
  simpa only [sturmSin_zero, sturmSinDeriv_zero, mul_zero, mul_one, zero_add] using h

/-- **Volterra integral equation for `ODE.sturmCosDeriv`.** For `q` continuous on `[0, 1]`, `k : ℂ`,
and `x ∈ [0, 1]`, `C'(x, k ^ 2)` satisfies
`C'(x, k ^ 2) = -k * sin (k * x) + ∫ t in 0..x, cos (k * (x - t)) * q t * C(t, k ^ 2)`. -/
theorem sturmCosDeriv_eq_volterra {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (k : ℂ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    sturmCosDeriv q x (k ^ 2) = -k * Complex.sin (k * x) +
      ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * sturmCos q t (k ^ 2) := by
  have h := volterra_deriv_eq hq k (continuous_sturmCos hq (k ^ 2)).continuousOn
    (fun t _ ↦ hasDerivAt_sturmCos hq t (k ^ 2))
    (fun t ht ↦ hasDerivAt_sturmCosDeriv_of_mem hq ht (k ^ 2)) hx
  simpa only [sturmCos_zero, sturmCosDeriv_zero, mul_one, mul_zero, add_zero] using h

/-- **Volterra integral equation for `ODE.sturmSinDeriv`.** For `q` continuous on `[0, 1]`, `k : ℂ`,
and `x ∈ [0, 1]`, `S'(x, k ^ 2)` satisfies
`S'(x, k ^ 2) = cos (k * x) + ∫ t in 0..x, cos (k * (x - t)) * q t * S(t, k ^ 2)`. -/
theorem sturmSinDeriv_eq_volterra {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (k : ℂ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    sturmSinDeriv q x (k ^ 2) = Complex.cos (k * x) +
      ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * sturmSin q t (k ^ 2) := by
  have h := volterra_deriv_eq hq k (continuous_sturmSin hq (k ^ 2)).continuousOn
    (fun t _ ↦ hasDerivAt_sturmSin hq t (k ^ 2))
    (fun t ht ↦ hasDerivAt_sturmSinDeriv_of_mem hq ht (k ^ 2)) hx
  simpa only [sturmSin_zero, sturmSinDeriv_zero, mul_zero, mul_one, zero_add] using h

private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]
    exact Real.exp_le_exp.2 (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.2 (le_abs_self z.im)
  have hadd := (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.2 (le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]
    exact Real.exp_le_exp.2 (neg_le_abs z.im)
  have hsub := (norm_sub_le _ _).trans (add_le_add h1 h2)
  linarith

private lemma norm_cos_mul_real_le (k : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.cos (k * r)‖ ≤ Real.exp (|k.im| * r) := by
  refine (norm_cos_le_exp_abs_im (k * r)).trans_eq ?_
  simp [abs_mul, abs_of_nonneg hr]

private lemma norm_sin_mul_real_le (k : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.sin (k * r)‖ ≤ Real.exp (|k.im| * r) := by
  refine (norm_sin_le_exp_abs_im (k * r)).trans_eq ?_
  simp [abs_mul, abs_of_nonneg hr]

private lemma norm_cos_mul_sub_le (k : ℂ) {x t : ℝ} (ht : t ≤ x) :
    ‖Complex.cos (k * ((x : ℂ) - t))‖ ≤ Real.exp (|k.im| * (x - t)) := by
  rw [← Complex.ofReal_sub]
  exact norm_cos_mul_real_le k (sub_nonneg.2 ht)

private lemma norm_sin_mul_sub_le (k : ℂ) {x t : ℝ} (ht : t ≤ x) :
    ‖Complex.sin (k * ((x : ℂ) - t))‖ ≤ Real.exp (|k.im| * (x - t)) := by
  rw [← Complex.ofReal_sub]
  exact norm_sin_mul_real_le k (sub_nonneg.2 ht)

private lemma volterra_gronwall_bound {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {M₀ A : ℝ} (hA : 0 ≤ A) (hM : ∀ t ∈ Icc 0 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {y f₀ : ℝ → ℂ} (hy : Continuous y)
    (hf₀ : ∀ x ∈ Icc 0 1, ‖f₀ x‖ ≤ A * Real.exp (|k.im| * x))
    (hvol : ∀ x ∈ Icc 0 1,
      y x = f₀ x + ∫ t in (0 : ℝ)..x, Complex.sin (k * (x - t)) / k * (q t : ℂ) * y t)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖y x‖ ≤ A * Real.exp (M₀ + |k.im| * x) := by
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set φ : ℝ → ℝ := fun t ↦ Real.exp (-(|k.im| * t)) * ‖y t‖
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      hy.norm).continuousOn
  have hgron : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ A + (M₀ / ‖k‖) * ∫ t in (0 : ℝ)..s, φ t := by
    intro s hs
    have hint_le :
        ‖∫ t in (0 : ℝ)..s, Complex.sin (k * (s - t)) / k * (q t : ℂ) * y t‖ ≤
          Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ t in (0 : ℝ)..s, φ t := by
      have hbd : ∀ t ∈ Icc (0 : ℝ) s,
          ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * y t‖ ≤
            Real.exp (|k.im| * s) * (M₀ / ‖k‖) * φ t := by
        intro t ht
        have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs.2⟩
        have hsin : ‖Complex.sin (k * ((s : ℂ) - t))‖ ≤ Real.exp (|k.im| * (s - t)) :=
          norm_sin_mul_sub_le k ht.2
        have hqbd : ‖(q t : ℂ)‖ ≤ M₀ := by
          simpa only [Complex.norm_real, Real.norm_eq_abs] using hM t ht1
        calc ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * y t‖
            = ‖Complex.sin (k * ((s : ℂ) - t))‖ / ‖k‖ * ‖(q t : ℂ)‖ * ‖y t‖ := by
                simp only [norm_mul, norm_div]
          _ ≤ Real.exp (|k.im| * (s - t)) / ‖k‖ * M₀ * ‖y t‖ := by gcongr
          _ = Real.exp (|k.im| * s) * (M₀ / ‖k‖) * φ t := by
                simp only [φ, mul_sub, Real.exp_sub, Real.exp_neg]
                ring
      have hint1 : IntervalIntegrable
          (fun t ↦ ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * y t‖)
          MeasureTheory.volume 0 s := by
        have hsub : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2
        have hc1 : Continuous (fun t : ℝ ↦ Complex.sin (k * ((s : ℂ) - t)) / k) :=
          (Complex.continuous_sin.comp (continuous_const.mul
            ((continuous_const : Continuous fun _ : ℝ ↦ (s : ℂ)).sub
              Complex.continuous_ofReal))).div_const k
        have hcont : ContinuousOn
            (fun t : ℝ ↦ ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * y t‖) (uIcc 0 s) := by
          rw [uIcc_of_le hs.1]
          exact ((hc1.continuousOn.mul
            (Complex.continuous_ofReal.comp_continuousOn (hq.mono hsub))).mul
            hy.continuousOn).norm
        exact hcont.intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun t ↦ Real.exp (|k.im| * s) * (M₀ / ‖k‖) * φ t) MeasureTheory.volume 0 s :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          hy.norm).const_mul _ |>.intervalIntegrable 0 s
      calc ‖∫ t in (0 : ℝ)..s, Complex.sin (k * (s - t)) / k * (q t : ℂ) * y t‖
          ≤ ∫ t in (0 : ℝ)..s, ‖Complex.sin (k * (s - t)) / k * (q t : ℂ) * y t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ t in (0 : ℝ)..s, Real.exp (|k.im| * s) * (M₀ / ‖k‖) * φ t :=
              intervalIntegral.integral_mono_on hs.1 hint1 hint2 hbd
        _ = Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ t in (0 : ℝ)..s, φ t :=
              intervalIntegral.integral_const_mul _ _
    have hnorm : ‖y s‖ ≤ A * Real.exp (|k.im| * s) +
        Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ t in (0 : ℝ)..s, φ t := by
      rw [hvol s hs]
      exact (norm_add_le _ _).trans (add_le_add (hf₀ s hs) hint_le)
    calc φ s = Real.exp (-(|k.im| * s)) * ‖y s‖ := rfl
      _ ≤ Real.exp (-(|k.im| * s)) * (A * Real.exp (|k.im| * s) +
            Real.exp (|k.im| * s) * (M₀ / ‖k‖) * ∫ t in (0 : ℝ)..s, φ t) := by
          gcongr
      _ = A + (M₀ / ‖k‖) * ∫ t in (0 : ℝ)..s, φ t := by
          rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-(|k.im| * s))) A, mul_assoc A,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← mul_assoc, ← mul_assoc,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc
    (div_nonneg hM₀ hk_pos.le) (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hgron)
    hx (hgron x hx)
  have hexp_le : Real.exp ((M₀ / ‖k‖) * (x - 0)) ≤ Real.exp M₀ := by
    refine Real.exp_le_exp.2 ?_
    rw [sub_zero]
    have h1 : M₀ / ‖k‖ ≤ M₀ := div_le_self hM₀ hk
    calc (M₀ / ‖k‖) * x ≤ M₀ * x := mul_le_mul_of_nonneg_right h1 hx.1
      _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left hx.2 hM₀
      _ = M₀ := mul_one M₀
  have hφ_le : φ x ≤ A * Real.exp M₀ := hres.trans (mul_le_mul_of_nonneg_left hexp_le hA)
  calc ‖y x‖ = Real.exp (|k.im| * x) * φ x := by
        simp only [φ, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (|k.im| * x) * (A * Real.exp M₀) := by gcongr
    _ = A * Real.exp (M₀ + |k.im| * x) := by
        rw [Real.exp_add]
        ring

/-- **Exponential Grönwall bound for `ODE.sturmCos`.** For `q` continuous on `[0, 1]` bounded by
`M₀`, `1 ≤ ‖k‖`, and `x ∈ [0, 1]`, `‖C(x, k ^ 2)‖ ≤ exp (M₀ + |k.im| * x)`. -/
theorem norm_sturmCos_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) {M₀ : ℝ}
    (hM : ∀ t ∈ Icc 0 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖sturmCos q x (k ^ 2)‖ ≤ Real.exp (M₀ + |k.im| * x) := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hk)
  have h := volterra_gronwall_bound hq zero_le_one hM hk (continuous_sturmCos hq (k ^ 2))
    (fun s hs ↦ by simpa only [one_mul] using norm_cos_mul_real_le k hs.1)
    (fun s hs ↦ sturmCos_eq_volterra hq hk0 hs) hx
  simpa only [one_mul] using h

/-- **Exponential Grönwall bound for `ODE.sturmSin`.** For `q` continuous on `[0, 1]` bounded by
`M₀`, `1 ≤ ‖k‖`, and `x ∈ [0, 1]`, `‖S(x, k ^ 2)‖ ≤ exp (M₀ + |k.im| * x) / ‖k‖`. -/
theorem norm_sturmSin_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) {M₀ : ℝ}
    (hM : ∀ t ∈ Icc 0 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖sturmSin q x (k ^ 2)‖ ≤ Real.exp (M₀ + |k.im| * x) / ‖k‖ := by
  have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hk0 : k ≠ 0 := norm_pos_iff.1 hk_pos
  have h := volterra_gronwall_bound hq (inv_nonneg.2 hk_pos.le) hM hk
    (continuous_sturmSin hq (k ^ 2))
    (fun s hs ↦ by
      rw [norm_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_sin_mul_real_le k hs.1) hk_pos.le)
    (fun s hs ↦ sturmSin_eq_volterra hq hk0 hs) hx
  simpa only [inv_mul_eq_div] using h

private lemma volterra_deriv_norm_le {q : ℝ → ℝ} {M₀ C B x : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hM : ∀ t ∈ Icc 0 1, |q t| ≤ M₀) (k : ℂ) {y : ℝ → ℂ} {f₁ val : ℂ}
    (hval : val = f₁ + ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * y t)
    (hf₁ : ‖f₁‖ ≤ C * Real.exp (|k.im| * x))
    (hy : ∀ t ∈ Icc 0 1, ‖y t‖ ≤ B * Real.exp (M₀ + |k.im| * t))
    (hx : x ∈ Icc 0 1) :
    ‖val‖ ≤ (C + B * M₀) * Real.exp M₀ * Real.exp (|k.im| * x) := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hbd : ∀ t ∈ Icc (0 : ℝ) x,
      ‖Complex.cos (k * (x - t)) * (q t : ℂ) * y t‖ ≤
        B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) := by
    intro t ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    have hcos : ‖Complex.cos (k * ((x : ℂ) - t))‖ ≤ Real.exp (|k.im| * (x - t)) :=
      norm_cos_mul_sub_le k ht.2
    have hybd := hy t ht1
    have hqbd : ‖(q t : ℂ)‖ ≤ M₀ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hM t ht1
    calc ‖Complex.cos (k * (x - t)) * (q t : ℂ) * y t‖
        = ‖Complex.cos (k * ((x : ℂ) - t))‖ * ‖(q t : ℂ)‖ * ‖y t‖ := by
            simp only [norm_mul]
      _ ≤ Real.exp (|k.im| * (x - t)) * M₀ * (B * Real.exp (M₀ + |k.im| * t)) := by gcongr
      _ = B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) := by
            rw [mul_sub, Real.exp_sub, Real.exp_add]
            have hne : Real.exp (|k.im| * t) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hne]
  have hint_le : ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * y t‖ ≤
      B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x)) fun t ht ↦ by
        rw [uIoc_of_le hx.1] at ht
        exact hbd t (Ioc_subset_Icc_self ht)
    have habs : |x - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg hx.1]
      exact hx.2
    calc ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * y t‖
        ≤ B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) * |x - 0| := h1
      _ ≤ B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) * 1 := by gcongr
      _ = B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) := mul_one _
  have hexp1 : 1 ≤ Real.exp M₀ := Real.one_le_exp hM₀
  rw [hval]
  calc ‖f₁ + ∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * y t‖
      ≤ ‖f₁‖ + ‖∫ t in (0 : ℝ)..x, Complex.cos (k * (x - t)) * (q t : ℂ) * y t‖ :=
          norm_add_le _ _
    _ ≤ C * Real.exp (|k.im| * x) + B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) :=
          add_le_add hf₁ hint_le
    _ ≤ C * Real.exp M₀ * Real.exp (|k.im| * x) +
          B * M₀ * Real.exp M₀ * Real.exp (|k.im| * x) := by
          gcongr
          exact le_mul_of_one_le_right hC hexp1
    _ = (C + B * M₀) * Real.exp M₀ * Real.exp (|k.im| * x) := by ring

/-- **Exponential Grönwall bound for `ODE.sturmCosDeriv`.** For `q` continuous on `[0, 1]`
bounded by `M₀`, `1 ≤ ‖k‖`, and `x ∈ [0, 1]`,
`‖C'(x, k ^ 2)‖ ≤ (1 + M₀) * exp M₀ * ‖k‖ * exp (|k.im| * x)`. -/
theorem norm_sturmCosDeriv_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) {M₀ : ℝ}
    (hM : ∀ t ∈ Icc 0 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖sturmCosDeriv q x (k ^ 2)‖ ≤ (1 + M₀) * Real.exp M₀ * ‖k‖ * Real.exp (|k.im| * x) := by
  have h := volterra_deriv_norm_le (norm_nonneg k) (norm_nonneg k) hM k
    (sturmCosDeriv_eq_volterra hq k hx)
    (by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (norm_sin_mul_real_le k hx.1) (norm_nonneg k))
    (fun t ht ↦ (norm_sturmCos_le hq hM hk ht).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hk))
    hx
  exact h.trans_eq (by ring)

/-- **Exponential Grönwall bound for `ODE.sturmSinDeriv`.** For `q` continuous on `[0, 1]`
bounded by `M₀`, `1 ≤ ‖k‖`, and `x ∈ [0, 1]`,
`‖S'(x, k ^ 2)‖ ≤ (1 + M₀) * exp M₀ * exp (|k.im| * x)`. -/
theorem norm_sturmSinDeriv_le {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) {M₀ : ℝ}
    (hM : ∀ t ∈ Icc 0 1, |q t| ≤ M₀) {k : ℂ} (hk : 1 ≤ ‖k‖)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖sturmSinDeriv q x (k ^ 2)‖ ≤ (1 + M₀) * Real.exp M₀ * Real.exp (|k.im| * x) := by
  have h := volterra_deriv_norm_le zero_le_one zero_le_one hM k
    (sturmSinDeriv_eq_volterra hq k hx)
    (by simpa only [one_mul] using norm_cos_mul_real_le k hx.1)
    (fun t ht ↦ by
      simpa only [one_mul] using
        (norm_sturmSin_le hq hM hk ht).trans (div_le_self (Real.exp_pos _).le hk))
    hx
  exact h.trans_eq (by ring)

end Volterra

/-! ### Closed-Form Free-Potential (`q = 0`) Evaluations -/

section FreePotential

private noncomputable def singleCLM (i j : Fin 2) : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.of fun a b ↦ if a = i ∧ b = j then c else 0
      map_add' := fun _ _ ↦ by ext a b; by_cases h : a = i ∧ b = j <;> simp [h]
      map_smul' := fun r c ↦ by ext a b; by_cases h : a = i ∧ b = j <;> simp [h] }
    1 fun c ↦ by
      rw [one_mul, Matrix.linfty_opNorm_def, ← coe_nnNorm c, NNReal.coe_le_coe]
      refine Finset.sup_le fun a _ ↦ ?_
      have hle : ∑ b : Fin 2, ‖(Matrix.of fun x y ↦ if x = i ∧ y = j then c else 0) a b‖₊ ≤
          ‖c‖₊ := by
        fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
      exact hle

private lemma singleCLM_apply (i j : Fin 2) (c : ℂ) (a b : Fin 2) :
    singleCLM i j c a b = if a = i ∧ b = j then c else 0 := rfl

private lemma hasDerivAt_matrix_of_entries {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (Y' : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (h : ∀ i j : Fin 2, HasDerivAt (fun s ↦ Y s i j) (Y' i j) t) :
    HasDerivAt Y Y' t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, singleCLM i j (Y s i j))
      (∑ i : Fin 2, ∑ j : Fin 2, singleCLM i j (Y' i j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (singleCLM i j).hasFDerivAt.comp_hasDerivAt t (h i j)
  have hY : (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, singleCLM i j (Y s i j)) = Y := by
    ext s a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, singleCLM_apply]
  have hY' : (∑ i : Fin 2, ∑ j : Fin 2, singleCLM i j (Y' i j)) = Y' := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, singleCLM_apply]
  rwa [hY, hY'] at hsum

private lemma hasDerivAt_cos_k_mul (k : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (k * s)) (-k * Complex.sin (k * t)) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * z) k (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul k
  simpa [mul_comm] using hlin.ccos.comp_ofReal

private lemma hasDerivAt_sin_k_mul (k : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (k * s)) (k * Complex.cos (k * t)) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ k * z) k (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul k
  simpa [mul_comm] using hlin.csin.comp_ofReal

private lemma sturmPropMat_zero_pot_of_ne_zero (x : ℝ) {k : ℂ} (hk : k ≠ 0) :
    sturmPropMat 0 x (k ^ 2) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Complex.cos (k * x)
        else if i = 0 ∧ j = 1 then Complex.sin (k * x) / k
        else if i = 1 ∧ j = 0 then -k * Complex.sin (k * x)
        else Complex.cos (k * x) := by
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then Complex.cos (k * t)
      else if i = 0 ∧ j = 1 then Complex.sin (k * t) / k
      else if i = 1 ∧ j = 0 then -k * Complex.sin (k * t)
      else Complex.cos (k * t)
  have hY0 : Y 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  have hderiv : ∀ t : ℝ, HasDerivAt Y (sturmGenMat 0 (k ^ 2) t * Y t) t := by
    intro t
    refine hasDerivAt_matrix_of_entries (sturmGenMat 0 (k ^ 2) t * Y t) t fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · refine ((hasDerivAt_cos_k_mul k t).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [Y])
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
    · refine (((hasDerivAt_sin_k_mul k t).div_const k).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [Y])
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hk]
    · refine ((((hasDerivAt_sin_k_mul k t).const_mul k).neg).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [Y])
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · refine ((hasDerivAt_cos_k_mul k t).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [Y])
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hk]
  have h0 : ContinuousOn (0 : ℝ → ℝ) (Icc 0 1) := continuousOn_const
  have huniq := TauCeti.eq_dysonSeriesLeft_mul (continuous_sturmGenMat h0 (k ^ 2)) hderiv x
  rw [hY0, Matrix.mul_one] at huniq
  simpa only [sturmPropMat_def] using huniq.symm

private lemma exp_of_mul_self_eq_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {a : B} (ha : a * a = 0) :
    NormedSpace.exp a = 1 + a := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hzero : ∀ n : ℕ, 2 ≤ n → ((Nat.factorial n : ℝ)⁻¹ • a ^ n) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_two, ha, mul_zero, smul_zero]
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦
    hzero n (by simp only [Finset.mem_range, not_lt] at hn; exact hn)]
  simp [Finset.sum_range_succ]

private lemma sturmPropMat_zero_pot_zero (x : ℝ) :
    sturmPropMat 0 x 0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (x : ℂ) else if i = j then 1 else 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hgen : sturmGenMat 0 0 = fun _ ↦ A := by
    ext t i j
    fin_cases i <;> fin_cases j <;>
      simp [A, sturmGenMat_apply, sturmClampPot_apply, TauCeti.extendIcc_apply]
  have hsq : A * A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hsqx : (x • A) * (x • A) = 0 := by
    rw [smul_mul_smul_comm, hsq, smul_zero]
  rw [sturmPropMat_def, hgen, TauCeti.dysonSeriesLeft_const, exp_of_mul_self_eq_zero hsqx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Complex.real_smul]

/-- Closed-form evaluation of `ODE.sturmCos` for the zero potential `q = 0`:
`C(x, k ^ 2) = cos (k * x)` for all `x : ℝ` and `k : ℂ`. -/
theorem sturmCos_zero_pot (x : ℝ) (k : ℂ) : sturmCos 0 x (k ^ 2) = Complex.cos (k * x) := by
  by_cases hk : k = 0
  · subst hk
    simpa [sturmCos_def] using congrFun (congrFun (sturmPropMat_zero_pot_zero x) 0) 0
  · simpa [sturmCos_def] using congrFun (congrFun (sturmPropMat_zero_pot_of_ne_zero x hk) 0) 0

/-- Closed-form evaluation of `ODE.sturmSin` for the zero potential `q = 0`:
`S(x, k ^ 2) = sin (k * x) / k` for all `x : ℝ` and `k ≠ 0`. -/
theorem sturmSin_zero_pot (x : ℝ) {k : ℂ} (hk : k ≠ 0) :
    sturmSin 0 x (k ^ 2) = Complex.sin (k * x) / k := by
  simpa [sturmSin_def] using congrFun (congrFun (sturmPropMat_zero_pot_of_ne_zero x hk) 0) 1

/-- Closed-form evaluation of `ODE.sturmCosDeriv` for the zero potential `q = 0`:
`C'(x, k ^ 2) = -k * sin (k * x)` for all `x : ℝ` and `k : ℂ`. -/
theorem sturmCosDeriv_zero_pot (x : ℝ) (k : ℂ) :
    sturmCosDeriv 0 x (k ^ 2) = -k * Complex.sin (k * x) := by
  by_cases hk : k = 0
  · subst hk
    simpa [sturmCosDeriv_def] using congrFun (congrFun (sturmPropMat_zero_pot_zero x) 1) 0
  · simpa [sturmCosDeriv_def] using congrFun (congrFun (sturmPropMat_zero_pot_of_ne_zero x hk) 1) 0

/-- Closed-form evaluation of `ODE.sturmSinDeriv` for the zero potential `q = 0`:
`S'(x, k ^ 2) = cos (k * x)` for all `x : ℝ` and `k : ℂ`. -/
theorem sturmSinDeriv_zero_pot (x : ℝ) (k : ℂ) :
    sturmSinDeriv 0 x (k ^ 2) = Complex.cos (k * x) := by
  by_cases hk : k = 0
  · subst hk
    simpa [sturmSinDeriv_def] using congrFun (congrFun (sturmPropMat_zero_pot_zero x) 1) 1
  · simpa [sturmSinDeriv_def] using congrFun (congrFun (sturmPropMat_zero_pot_of_ne_zero x hk) 1) 1

end FreePotential

end ODE
