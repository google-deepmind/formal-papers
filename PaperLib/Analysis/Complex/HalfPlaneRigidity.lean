/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Conformal.Reflection.Line

/-!
# Shifted Half-Plane Schwarz Reflection and Liouville Rigidity

This module develops shifted horizontal Schwarz reflection and Liouville-type rigidity theorems on
closed upper and lower half-planes `{z : ℂ | y₀ ≤ z.im}` and `{z : ℂ | z.im ≤ y₀}`:

1. **Linear-growth Liouville theorem on `ℂ`**:
   `Complex.eq_deriv_zero_mul_add_of_norm_le`, `Complex.deriv_eq_deriv_zero_of_norm_le`,
   `Complex.fderiv_eq_fderiv_zero_of_norm_le`, `Complex.exists_affine_eq_of_norm_le`, and its
   horizontal-line boundary specialization `Complex.exists_real_affine_eq_of_norm_le_of_im_eq`.
2. **Shifted conjugation and horizontal Schwarz reflection**:
   `Complex.conjShift`, the horizontal-line reflection extensions
   `Complex.schwarzReflectionShift` and `Complex.schwarzReflectionShiftLower` (built on
   `TauCeti.differentiableOn_lineSchwarzReflection_of_symmetric`), and the unit-circle reflection
   extensions `Complex.circleReflectionShift` and `Complex.circleReflectionShiftLower` (built on
   `TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_im_eq`).
3. **Half-plane rigidity theorems**:
   - Single-function bounded-away-from-zero constant rigidity on upper and lower half-planes
     (`Complex.exists_const_eq_of_bounded_of_norm_eq_one_on_im_ge`,
     `Complex.exists_const_eq_of_bounded_of_norm_eq_one_on_im_le`).
   - Unit-product bounded half-plane rigidity for `Fintype`-indexed families on upper and lower
     half-planes (`Complex.exists_prod_eq_one_const_of_bounded_on_im_ge`,
     `Complex.exists_prod_eq_one_const_of_bounded_on_im_le`).
   - Affine half-plane rigidity under linear growth and constant-imaginary-part boundary values on
     upper and lower half-planes (`Complex.exists_real_affine_eq_of_im_eq_on_im_ge`,
     `Complex.exists_real_affine_eq_of_im_eq_on_im_le`).
4. **Positive witnesses and sharpness counterexamples**:
   Positive witnesses for both rigidity theorems, the Blaschke factor
   `z ↦ (z - I) / (z + I)` and exponential `z ↦ exp (I * z)` showing sharpness of the uniform
   positive lower bound, and `z ↦ z ^ 2` showing sharpness of the linear-growth hypothesis.

## Main declarations

* `Complex.eq_deriv_zero_mul_add_of_norm_le`, `Complex.deriv_eq_deriv_zero_of_norm_le`,
  `Complex.fderiv_eq_fderiv_zero_of_norm_le`, `Complex.exists_affine_eq_of_norm_le`,
  `Complex.exists_real_affine_eq_of_norm_le_of_im_eq`
* `Complex.conjShift`, `Complex.schwarzReflectionShift`, `Complex.schwarzReflectionShiftLower`,
  `Complex.circleReflectionShift`, `Complex.circleReflectionShiftLower`
* `Complex.differentiableOn_schwarzReflectionShift_of_symmetric`,
  `Complex.differentiable_schwarzReflectionShift_of_im_eq`,
  `Complex.differentiableOn_schwarzReflectionShiftLower_of_symmetric`,
  `Complex.differentiable_schwarzReflectionShiftLower_of_im_eq`,
  `Complex.differentiableOn_circleReflectionShift_of_symmetric`,
  `Complex.differentiable_circleReflectionShift_of_norm_eq_one`,
  `Complex.differentiableOn_circleReflectionShiftLower_of_symmetric`,
  `Complex.differentiable_circleReflectionShiftLower_of_norm_eq_one`
* `Complex.exists_const_eq_of_bounded_of_norm_eq_one_on_im_ge`,
  `Complex.exists_const_eq_of_bounded_of_norm_eq_one_on_im_le`,
  `Complex.exists_prod_eq_one_const_of_bounded_on_im_ge`,
  `Complex.exists_prod_eq_one_const_of_bounded_on_im_le`,
  `Complex.exists_real_affine_eq_of_im_eq_on_im_ge`,
  `Complex.exists_real_affine_eq_of_im_eq_on_im_le`
* `Complex.unitProduct_halfPlaneRigidity_witness`, `Complex.affine_halfPlaneRigidity_witness`,
  `Complex.blaschkeFactor_not_const_witness`, `Complex.exp_I_mul_not_const_witness`,
  `Complex.sq_not_real_affine_witness`

## References

* Soham Chanda, *Floer Cohomology and Higher Mutations*, arXiv:2301.08311 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ComplexConjugate

namespace Complex

section LinearGrowthLiouville

open Bornology Asymptotics

/-- **Linear-growth Liouville theorem (explicit form)**: an entire function `f : ℂ → ℂ`
satisfying a linear growth bound `‖f z‖ ≤ C * (1 + ‖z‖)` for all `z : ℂ` is affine, given
explicitly by `f z = deriv f 0 * z + f 0`. -/
theorem eq_deriv_zero_mul_add_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)) (z : ℂ) :
    f z = deriv f 0 * z + f 0 := by
  obtain ⟨C, hC⟩ := hbound
  have hbigO : f =O[cobounded ℂ] (· ^ 1) := by
    refine isBigO_iff.mpr ⟨2 * max C 0, ?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with w hw
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    calc
      ‖f w‖ ≤ C * (1 + ‖w‖) := hC w
      _ ≤ max C 0 * (1 + ‖w‖) := by gcongr; exact le_max_left C 0
      _ ≤ max C 0 * (‖w‖ + ‖w‖) := by gcongr
      _ = 2 * max C 0 * ‖w ^ 1‖ := by simp [pow_one]; ring
  obtain ⟨p, hp, hpeq⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow (n := 1) hbigO
  have hlin : ∀ w : ℂ, f w = p.coeff 1 * w + p.coeff 0 := by
    intro w
    have := congrFun hpeq w
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp] at this
    simpa [add_comm] using this
  have hd : deriv f 0 = p.coeff 1 := by
    have hfun : f = fun w : ℂ ↦ p.coeff 1 * w + p.coeff 0 := funext hlin
    rw [hfun]
    simp
  have hf0 : f 0 = p.coeff 0 := by simpa using hlin 0
  rw [hd, hf0, hlin z]

/-- An entire function `f : ℂ → ℂ` with linear growth `‖f z‖ ≤ C * (1 + ‖z‖)` has constant
complex derivative `deriv f z = deriv f 0`. -/
theorem deriv_eq_deriv_zero_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)) (z : ℂ) :
    deriv f z = deriv f 0 := by
  have hfun : f = fun w : ℂ ↦ deriv f 0 * w + f 0 :=
    funext (eq_deriv_zero_mul_add_of_norm_le hf hbound)
  conv_lhs => rw [hfun]
  simp

/-- An entire function `f : ℂ → ℂ` with linear growth `‖f z‖ ≤ C * (1 + ‖z‖)` has constant
Fréchet derivative `fderiv ℂ f z = fderiv ℂ f 0`. -/
theorem fderiv_eq_fderiv_zero_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)) (z : ℂ) :
    fderiv ℂ f z = fderiv ℂ f 0 := by
  have hfun : f = fun w : ℂ ↦ deriv f 0 * w + f 0 :=
    funext (eq_deriv_zero_mul_add_of_norm_le hf hbound)
  have hAt (w : ℂ) : HasDerivAt f (deriv f 0) w := by
    rw [hfun]
    simpa using ((hasDerivAt_id w).const_mul (deriv f 0)).add_const (f 0)
  rw [(hAt z).hasFDerivAt.fderiv, (hAt 0).hasFDerivAt.fderiv]

/-- **Linear-growth Liouville theorem (existential form)**: an entire function `f : ℂ → ℂ`
satisfying `∃ C : ℝ, ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖)` is affine: `∃ a b : ℂ, ∀ z, f z = a * z + b`. -/
theorem exists_affine_eq_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)) :
    ∃ a b : ℂ, ∀ z : ℂ, f z = a * z + b :=
  ⟨deriv f 0, f 0, eq_deriv_zero_mul_add_of_norm_le hf hbound⟩

/-- **Linear-growth Liouville theorem with horizontal-line boundary values**: if an entire function
`f : ℂ → ℂ` has linear growth `‖f z‖ ≤ C * (1 + ‖z‖)` and maps the horizontal line
`{x + y₀ * I | x : ℝ}` into `{w | w.im = y₁}`, then `f z = a * (z - y₀ * I) + (b + y₁ * I)` for
some real constants `a, b : ℝ`. -/
theorem exists_real_affine_eq_of_norm_le_of_im_eq {f : ℂ → ℂ} {y₀ y₁ : ℝ}
    (hf : Differentiable ℂ f)
    (hbound : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖))
    (hbdy : ∀ x : ℝ, (f ((x : ℂ) + (y₀ : ℂ) * I)).im = y₁) :
    ∃ a b : ℝ, ∀ z : ℂ,
      f z = (a : ℂ) * (z - (y₀ : ℂ) * I) + ((b : ℂ) + (y₁ : ℂ) * I) := by
  obtain ⟨A, B, hAB⟩ := exists_affine_eq_of_norm_le hf hbound
  have h0 : (A * ((0 : ℝ) + (y₀ : ℂ) * I) + B).im = y₁ := by simpa [hAB] using hbdy 0
  have h1 : (A * ((1 : ℝ) + (y₀ : ℂ) * I) + B).im = y₁ := by simpa [hAB] using hbdy 1
  have hAim : A.im = 0 := by
    simp only [ofReal_zero, zero_add, ofReal_one, mul_add, mul_one, add_im, mul_im,
      ofReal_re, ofReal_im, I_re, I_im, mul_zero, add_zero] at h0 h1
    linarith
  have hBim : B.im = y₁ - A.re * y₀ := by
    simp only [ofReal_zero, zero_add, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, add_zero, hAim] at h0
    linarith
  refine ⟨A.re, B.re, fun z ↦ ?_⟩
  rw [hAB z]
  apply Complex.ext
  · simp [hAim]
  · simp [hAim, hBim]
    ring

end LinearGrowthLiouville

section ShiftedSchwarzReflection

/-- Reflection of a complex number across the horizontal line `{z : ℂ | z.im = y₀}`, given by
`conj (z - y₀ * I) + y₀ * I`. -/
def conjShift (y₀ : ℝ) (z : ℂ) : ℂ :=
  starRingEnd ℂ (z - (y₀ : ℂ) * I) + (y₀ : ℂ) * I

/-- Definitional formula for `Complex.conjShift`. -/
theorem conjShift_def (y₀ : ℝ) (z : ℂ) :
    conjShift y₀ z = starRingEnd ℂ (z - (y₀ : ℂ) * I) + (y₀ : ℂ) * I := by
  rw [conjShift]

/-- `conjShift y₀` preserves the real part. -/
@[simp, grind =]
lemma re_conjShift (y₀ : ℝ) (z : ℂ) : (conjShift y₀ z).re = z.re := by
  simp [conjShift]

/-- `conjShift y₀` sends the imaginary part `z.im` to `2 * y₀ - z.im`. -/
@[simp, grind =]
lemma im_conjShift (y₀ : ℝ) (z : ℂ) : (conjShift y₀ z).im = 2 * y₀ - z.im := by
  simp only [conjShift, add_im, conj_im, sub_im, mul_im, ofReal_re, I_im, mul_one,
    ofReal_im, I_re, mul_zero, add_zero]
  ring

/-- Applying `conjShift y₀` twice recovers the original point. -/
@[simp]
lemma conjShift_conjShift (y₀ : ℝ) (z : ℂ) : conjShift y₀ (conjShift y₀ z) = z := by
  apply Complex.ext <;> simp

/-- `conjShift y₀` fixes exactly the points on the horizontal line `{z : ℂ | z.im = y₀}`. -/
@[simp]
lemma conjShift_eq_self_iff {y₀ : ℝ} {z : ℂ} : conjShift y₀ z = z ↔ z.im = y₀ := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp only [im_conjShift] at him
    linarith
  · intro h
    apply Complex.ext
    · simp
    · simp [h]; linarith

/-- Shifting by `y₀ = 0` reduces `conjShift 0` to standard complex conjugation. -/
@[simp]
lemma conjShift_zero (z : ℂ) : conjShift 0 z = starRingEnd ℂ z := by
  simp [conjShift]

/-- `conjShift y₀` is an involution on `ℂ`. -/
lemma conjShift_involutive (y₀ : ℝ) : Function.Involutive (conjShift y₀) :=
  conjShift_conjShift y₀

/-- `conjShift y₀` is continuous on `ℂ`. -/
lemma continuous_conjShift (y₀ : ℝ) : Continuous (conjShift y₀) := by
  unfold conjShift
  fun_prop

/-- Triangle-inequality bound on `‖conjShift y₀ z‖`. -/
lemma norm_conjShift_le (y₀ : ℝ) (z : ℂ) : ‖conjShift y₀ z‖ ≤ ‖z‖ + 2 * |y₀| := by
  rw [conjShift_def]
  calc
    ‖starRingEnd ℂ (z - (y₀ : ℂ) * I) + (y₀ : ℂ) * I‖
        ≤ ‖starRingEnd ℂ (z - (y₀ : ℂ) * I)‖ + ‖(y₀ : ℂ) * I‖ := norm_add_le _ _
    _ = ‖z - (y₀ : ℂ) * I‖ + |y₀| := by
      rw [Complex.norm_conj]
      simp
    _ ≤ (‖z‖ + ‖(y₀ : ℂ) * I‖) + |y₀| := by gcongr; exact norm_sub_le _ _
    _ = ‖z‖ + 2 * |y₀| := by simp; ring

/-- Negation intertwines `conjShift (-y₀) (-z)` with `conjShift y₀ z`. -/
lemma neg_conjShift_neg (y₀ : ℝ) (z : ℂ) : -conjShift (-y₀) (-z) = conjShift y₀ z := by
  apply Complex.ext <;> simp [sub_eq_add_neg]; ring

/-- Explicit Schwarz reflection extension from the closed upper half-plane `{z : ℂ | y₀ ≤ z.im}`
across `{z : ℂ | z.im = y₀}` with target reflection across `{w : ℂ | w.im = y₁}`. -/
noncomputable def schwarzReflectionShift (y₀ y₁ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if y₀ ≤ z.im then f z else conjShift y₁ (f (conjShift y₀ z))

/-- Definitional formula for `Complex.schwarzReflectionShift`. -/
theorem schwarzReflectionShift_def (y₀ y₁ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    schwarzReflectionShift y₀ y₁ f z =
      if y₀ ≤ z.im then f z else conjShift y₁ (f (conjShift y₀ z)) := by
  rw [schwarzReflectionShift]

/-- On `{z : ℂ | y₀ ≤ z.im}`, `schwarzReflectionShift y₀ y₁ f` agrees with `f`. -/
@[simp, grind =]
lemma schwarzReflectionShift_of_le_im {y₀ y₁ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : y₀ ≤ z.im) :
    schwarzReflectionShift y₀ y₁ f z = f z := by
  simp [schwarzReflectionShift, hz]

/-- On `{z : ℂ | z.im < y₀}`, `schwarzReflectionShift y₀ y₁ f` equals the reflected branch
`conjShift y₁ (f (conjShift y₀ z))`. -/
@[simp, grind =]
lemma schwarzReflectionShift_of_im_lt {y₀ y₁ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : z.im < y₀) :
    schwarzReflectionShift y₀ y₁ f z = conjShift y₁ (f (conjShift y₀ z)) := by
  simp [schwarzReflectionShift, not_le.mpr hz]

/-- On `{z : ℂ | z.im = y₀}`, `schwarzReflectionShift y₀ y₁ f` agrees with `f`. -/
lemma schwarzReflectionShift_of_im_eq {y₀ y₁ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : z.im = y₀) :
    schwarzReflectionShift y₀ y₁ f z = f z :=
  schwarzReflectionShift_of_le_im hz.ge

/-- When `f` maps `{z | z.im = y₀}` into `{w | w.im = y₁}`, `schwarzReflectionShift y₀ y₁ f`
intertwines `conjShift y₀` with `conjShift y₁`. -/
lemma schwarzReflectionShift_conjShift {y₀ y₁ : ℝ} {f : ℂ → ℂ}
    (hbdy : ∀ z : ℂ, z.im = y₀ → (f z).im = y₁) (z : ℂ) :
    schwarzReflectionShift y₀ y₁ f (conjShift y₀ z) =
      conjShift y₁ (schwarzReflectionShift y₀ y₁ f z) := by
  rcases lt_trichotomy z.im y₀ with hz | hz | hz
  · have hge : y₀ ≤ (conjShift y₀ z).im := by simp only [im_conjShift]; linarith
    rw [schwarzReflectionShift_of_le_im hge, schwarzReflectionShift_of_im_lt hz,
      conjShift_conjShift]
  · have heq : (conjShift y₀ z).im = y₀ := by simp only [im_conjShift]; linarith
    rw [schwarzReflectionShift_of_im_eq heq, schwarzReflectionShift_of_im_eq hz,
      conjShift_eq_self_iff.mpr hz, conjShift_eq_self_iff.mpr (hbdy z hz)]
  · have hlt : (conjShift y₀ z).im < y₀ := by simp only [im_conjShift]; linarith
    rw [schwarzReflectionShift_of_im_lt hlt, schwarzReflectionShift_of_le_im hz.le,
      conjShift_conjShift]

private lemma schwarzReflectionShift_eq_lineSchwarzReflection (y₀ y₁ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    schwarzReflectionShift y₀ y₁ f z =
      TauCeti.lineSchwarzReflection ((y₀ : ℂ) * I) 1 ((y₁ : ℂ) * I) 1 f z := by
  have him : (z - (y₀ : ℂ) * I).im = z.im - y₀ := by simp
  by_cases hz : y₀ ≤ z.im
  · have hz' : 0 ≤ ((z - (y₀ : ℂ) * I) / 1).im := by simpa [him] using sub_nonneg.mpr hz
    rw [schwarzReflectionShift_of_le_im hz,
      TauCeti.lineSchwarzReflection_of_coord_im_nonneg f one_ne_zero one_ne_zero hz']
  · have hzlt : z.im < y₀ := not_le.mp hz
    have hz' : ((z - (y₀ : ℂ) * I) / 1).im < 0 := by simpa [him] using sub_neg.mpr hzlt
    rw [schwarzReflectionShift_of_im_lt hzlt,
      TauCeti.lineSchwarzReflection_of_coord_im_neg f hz']
    have h1 : (y₀ : ℂ) * I + 1 * starRingEnd ℂ ((z - (y₀ : ℂ) * I) / 1) = conjShift y₀ z := by
      rw [div_one, one_mul, conjShift_def, add_comm]
    rw [h1, div_one, one_mul, conjShift_def, add_comm ((y₁ : ℂ) * I), map_sub, map_mul,
      conj_ofReal, conj_I, mul_neg, sub_neg_eq_add]

/-- **Shifted horizontal Schwarz reflection principle (domain form, upper half-plane)**: on an open
set `Ω` invariant under `conjShift y₀`, if `f` is continuous on `Ω ∩ {z | y₀ ≤ z.im}`, holomorphic
on `Ω ∩ {z | y₀ < z.im}`, and maps `Ω ∩ {z | z.im = y₀}` into `{w | w.im = y₁}`, then
`schwarzReflectionShift y₀ y₁ f` is holomorphic on `Ω`. -/
theorem differentiableOn_schwarzReflectionShift_of_symmetric {Ω : Set ℂ} {y₀ y₁ : ℝ}
    {f : ℂ → ℂ} (hΩopen : IsOpen Ω) (hΩ : MapsTo (conjShift y₀) Ω Ω)
    (hcont : ContinuousOn f (Ω ∩ {z : ℂ | y₀ ≤ z.im}))
    (hholo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | y₀ < z.im}))
    (hbdy : ∀ z ∈ Ω, z.im = y₀ → (f z).im = y₁) :
    DifferentiableOn ℂ (schwarzReflectionShift y₀ y₁ f) Ω := by
  have hΩ' : MapsTo (fun z : ℂ ↦ (y₀ : ℂ) * I + 1 * starRingEnd ℂ ((z - (y₀ : ℂ) * I) / 1))
      Ω Ω := by
    intro z hz
    simpa [conjShift_def, add_comm] using hΩ hz
  have hcont' : ContinuousOn f (Ω ∩ {z : ℂ | 0 ≤ ((z - (y₀ : ℂ) * I) / 1).im}) := by
    convert hcont using 2
    ext z
    simp [sub_nonneg]
  have hholo' : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | 0 < ((z - (y₀ : ℂ) * I) / 1).im}) := by
    convert hholo using 2
    ext z
    simp [sub_pos]
  have hline : ∀ z ∈ Ω, ((z - (y₀ : ℂ) * I) / 1).im = 0 →
      ((f z - (y₁ : ℂ) * I) / 1).im = 0 := by
    intro z hz him
    have hzim : z.im = y₀ := by
      simp only [div_one, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero] at him
      linarith
    simp only [div_one, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, hbdy z hz hzim, sub_self]
  exact (TauCeti.differentiableOn_lineSchwarzReflection_of_symmetric hΩopen hΩ'
    hcont' hholo' hline).congr (fun z _ ↦ schwarzReflectionShift_eq_lineSchwarzReflection y₀ y₁ f z)

/-- **Shifted horizontal Schwarz reflection principle (global form, upper half-plane)**: if `f` is
continuous on `{z : ℂ | y₀ ≤ z.im}`, holomorphic on `{z : ℂ | y₀ < z.im}`, and maps
`{z : ℂ | z.im = y₀}` into `{w : ℂ | w.im = y₁}`, then `schwarzReflectionShift y₀ y₁ f` is
entire. -/
theorem differentiable_schwarzReflectionShift_of_im_eq {y₀ y₁ : ℝ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | y₀ ≤ z.im})
    (hholo : DifferentiableOn ℂ f {z : ℂ | y₀ < z.im})
    (hbdy : ∀ z : ℂ, z.im = y₀ → (f z).im = y₁) :
    Differentiable ℂ (schwarzReflectionShift y₀ y₁ f) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_schwarzReflectionShift_of_symmetric isOpen_univ (mapsTo_univ _ _)
    (by simpa using hcont) (by simpa using hholo) (fun z _ ↦ hbdy z)

/-- Explicit Schwarz reflection extension from the closed lower half-plane `{z : ℂ | z.im ≤ y₀}`
across `{z : ℂ | z.im = y₀}` with target reflection across `{w : ℂ | w.im = y₁}`. -/
noncomputable def schwarzReflectionShiftLower (y₀ y₁ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.im ≤ y₀ then f z else conjShift y₁ (f (conjShift y₀ z))

/-- Definitional formula for `Complex.schwarzReflectionShiftLower`. -/
theorem schwarzReflectionShiftLower_def (y₀ y₁ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    schwarzReflectionShiftLower y₀ y₁ f z =
      if z.im ≤ y₀ then f z else conjShift y₁ (f (conjShift y₀ z)) := by
  rw [schwarzReflectionShiftLower]

/-- On `{z : ℂ | z.im ≤ y₀}`, `schwarzReflectionShiftLower y₀ y₁ f` agrees with `f`. -/
@[simp, grind =]
lemma schwarzReflectionShiftLower_of_im_le {y₀ y₁ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : z.im ≤ y₀) :
    schwarzReflectionShiftLower y₀ y₁ f z = f z := by
  simp [schwarzReflectionShiftLower, hz]

/-- On `{z : ℂ | y₀ < z.im}`, `schwarzReflectionShiftLower y₀ y₁ f` equals the reflected branch
`conjShift y₁ (f (conjShift y₀ z))`. -/
@[simp, grind =]
lemma schwarzReflectionShiftLower_of_lt_im {y₀ y₁ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : y₀ < z.im) :
    schwarzReflectionShiftLower y₀ y₁ f z = conjShift y₁ (f (conjShift y₀ z)) := by
  simp [schwarzReflectionShiftLower, not_le.mpr hz]

/-- Lower-half-plane Schwarz reflection reduces via `z ↦ -z` to upper-half-plane reflection. -/
lemma schwarzReflectionShiftLower_eq_schwarzReflectionShift_neg (y₀ y₁ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    schwarzReflectionShiftLower y₀ y₁ f z =
      schwarzReflectionShift (-y₀) y₁ (fun w ↦ f (-w)) (-z) := by
  by_cases hz : z.im ≤ y₀
  · have hz' : -y₀ ≤ (-z).im := by simpa using neg_le_neg hz
    rw [schwarzReflectionShiftLower_of_im_le hz, schwarzReflectionShift_of_le_im hz', neg_neg]
  · have hzlt : y₀ < z.im := not_le.mp hz
    have hz' : (-z).im < -y₀ := by simpa using neg_lt_neg hzlt
    rw [schwarzReflectionShiftLower_of_lt_im hzlt, schwarzReflectionShift_of_im_lt hz',
      neg_conjShift_neg]

/-- **Shifted horizontal Schwarz reflection principle (domain form, lower half-plane)**: on an open
set `Ω` invariant under `conjShift y₀`, if `f` is continuous on `Ω ∩ {z | z.im ≤ y₀}`, holomorphic
on `Ω ∩ {z | z.im < y₀}`, and maps `Ω ∩ {z | z.im = y₀}` into `{w | w.im = y₁}`, then
`schwarzReflectionShiftLower y₀ y₁ f` is holomorphic on `Ω`. -/
theorem differentiableOn_schwarzReflectionShiftLower_of_symmetric {Ω : Set ℂ} {y₀ y₁ : ℝ}
    {f : ℂ → ℂ} (hΩopen : IsOpen Ω) (hΩ : MapsTo (conjShift y₀) Ω Ω)
    (hcont : ContinuousOn f (Ω ∩ {z : ℂ | z.im ≤ y₀}))
    (hholo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | z.im < y₀}))
    (hbdy : ∀ z ∈ Ω, z.im = y₀ → (f z).im = y₁) :
    DifferentiableOn ℂ (schwarzReflectionShiftLower y₀ y₁ f) Ω := by
  let Ωneg : Set ℂ := Neg.neg ⁻¹' Ω
  have hΩnegOpen : IsOpen Ωneg := hΩopen.preimage continuous_neg
  have hΩnegSymm : MapsTo (conjShift (-y₀)) Ωneg Ωneg := by
    intro w hw
    have hw' : conjShift y₀ (-w) ∈ Ω := hΩ hw
    have hconj : -conjShift (-y₀) w = conjShift y₀ (-w) := by
      simpa using neg_conjShift_neg y₀ (-w)
    simpa [Ωneg, mem_preimage, hconj] using hw'
  have hcontNeg : ContinuousOn (fun w : ℂ ↦ f (-w)) (Ωneg ∩ {w : ℂ | -y₀ ≤ w.im}) :=
    hcont.comp continuous_neg.continuousOn fun w hw ↦
      ⟨hw.1, by simpa only [mem_ofPred_eq, neg_im] using neg_le.mp hw.2⟩
  have hholoNeg : DifferentiableOn ℂ (fun w : ℂ ↦ f (-w)) (Ωneg ∩ {w : ℂ | -y₀ < w.im}) :=
    hholo.comp differentiable_neg.differentiableOn fun w hw ↦
      ⟨hw.1, by simpa only [mem_ofPred_eq, neg_im] using neg_lt.mp hw.2⟩
  have hbdyNeg : ∀ w ∈ Ωneg, w.im = -y₀ → (f (-w)).im = y₁ := by
    intro w hw hwm
    exact hbdy (-w) hw (by simpa using congrArg Neg.neg hwm)
  have hrefl : DifferentiableOn ℂ (schwarzReflectionShift (-y₀) y₁ (fun w ↦ f (-w))) Ωneg :=
    differentiableOn_schwarzReflectionShift_of_symmetric hΩnegOpen hΩnegSymm
      hcontNeg hholoNeg hbdyNeg
  have hcomp : DifferentiableOn ℂ
      (fun z ↦ schwarzReflectionShift (-y₀) y₁ (fun w ↦ f (-w)) (-z)) Ω :=
    hrefl.comp differentiable_neg.differentiableOn fun z hz ↦ by
      simpa [Ωneg, mem_preimage] using hz
  exact hcomp.congr fun z _ ↦ schwarzReflectionShiftLower_eq_schwarzReflectionShift_neg y₀ y₁ f z

/-- **Shifted horizontal Schwarz reflection principle (global form, lower half-plane)**: if `f` is
continuous on `{z : ℂ | z.im ≤ y₀}`, holomorphic on `{z : ℂ | z.im < y₀}`, and maps
`{z : ℂ | z.im = y₀}` into `{w : ℂ | w.im = y₁}`, then `schwarzReflectionShiftLower y₀ y₁ f` is
entire. -/
theorem differentiable_schwarzReflectionShiftLower_of_im_eq {y₀ y₁ : ℝ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | z.im ≤ y₀})
    (hholo : DifferentiableOn ℂ f {z : ℂ | z.im < y₀})
    (hbdy : ∀ z : ℂ, z.im = y₀ → (f z).im = y₁) :
    Differentiable ℂ (schwarzReflectionShiftLower y₀ y₁ f) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_schwarzReflectionShiftLower_of_symmetric isOpen_univ (mapsTo_univ _ _)
    (by simpa using hcont) (by simpa using hholo) (fun z _ ↦ hbdy z)

/-- Explicit Schwarz reflection extension from `{z : ℂ | y₀ ≤ z.im}` across `{z : ℂ | z.im = y₀}`
to the unit circle `{w : ℂ | ‖w‖ = 1}`, given on `{z | z.im < y₀}` by
`1 / starRingEnd ℂ (f (conjShift y₀ z))`. -/
noncomputable def circleReflectionShift (y₀ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if y₀ ≤ z.im then f z else 1 / starRingEnd ℂ (f (conjShift y₀ z))

/-- Definitional formula for `Complex.circleReflectionShift`. -/
theorem circleReflectionShift_def (y₀ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    circleReflectionShift y₀ f z =
      if y₀ ≤ z.im then f z else 1 / starRingEnd ℂ (f (conjShift y₀ z)) := by
  rw [circleReflectionShift]

/-- On `{z : ℂ | y₀ ≤ z.im}`, `circleReflectionShift y₀ f` agrees with `f`. -/
@[simp, grind =]
lemma circleReflectionShift_of_le_im {y₀ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : y₀ ≤ z.im) :
    circleReflectionShift y₀ f z = f z := by
  simp [circleReflectionShift, hz]

/-- On `{z : ℂ | z.im < y₀}`, `circleReflectionShift y₀ f` equals
`1 / starRingEnd ℂ (f (conjShift y₀ z))`. -/
@[simp, grind =]
lemma circleReflectionShift_of_im_lt {y₀ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : z.im < y₀) :
    circleReflectionShift y₀ f z = 1 / starRingEnd ℂ (f (conjShift y₀ z)) := by
  simp [circleReflectionShift, not_le.mpr hz]

/-- On `{z : ℂ | z.im = y₀}`, `circleReflectionShift y₀ f` agrees with `f`. -/
lemma circleReflectionShift_of_im_eq {y₀ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : z.im = y₀) :
    circleReflectionShift y₀ f z = f z :=
  circleReflectionShift_of_le_im hz.ge

private lemma eq_one_div_conj_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    w = 1 / starRingEnd ℂ w := by
  have hmul : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have hconj_ne : starRingEnd ℂ w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  exact (eq_div_iff hconj_ne).mpr hmul

private lemma frontier_setOfPred_le_im_shift (y₀ : ℝ) :
    frontier {z : ℂ | y₀ ≤ z.im} ⊆ {z : ℂ | z.im = y₀} := by
  intro z hz
  have hcl : z ∈ {z : ℂ | y₀ ≤ z.im} := by
    rw [← (isClosed_le continuous_const continuous_im).closure_eq]
    exact hz.1
  have hopen : {z : ℂ | y₀ < z.im} ⊆ interior {z : ℂ | y₀ ≤ z.im} :=
    interior_maximal (fun _ (hw : y₀ < _) ↦ hw.le) (isOpen_lt continuous_const continuous_im)
  have hnotlt : ¬ y₀ < z.im := fun hlt ↦ hz.2 (hopen hlt)
  exact le_antisymm (not_lt.mp hnotlt) hcl

/-- **Unit-circle Schwarz reflection principle across a shifted horizontal line (domain form, upper
half-plane)**: on an open set `Ω` invariant under `conjShift y₀`, if `f` is continuous on
`Ω ∩ {z | y₀ ≤ z.im}`, holomorphic and nowhere zero on `Ω ∩ {z | y₀ < z.im}`, and satisfies
`‖f z‖ = 1` on `Ω ∩ {z | z.im = y₀}`, then `circleReflectionShift y₀ f` is holomorphic on `Ω`. -/
theorem differentiableOn_circleReflectionShift_of_symmetric {Ω : Set ℂ} {y₀ : ℝ} {f : ℂ → ℂ}
    (hΩopen : IsOpen Ω) (hΩ : MapsTo (conjShift y₀) Ω Ω)
    (hcont : ContinuousOn f (Ω ∩ {z : ℂ | y₀ ≤ z.im}))
    (hholo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | y₀ < z.im}))
    (hbdy : ∀ z ∈ Ω, z.im = y₀ → ‖f z‖ = 1)
    (hne : ∀ z ∈ Ω, y₀ < z.im → f z ≠ 0) :
    DifferentiableOn ℂ (circleReflectionShift y₀ f) Ω := by
  have hne_closed : ∀ z ∈ Ω, y₀ ≤ z.im → f z ≠ 0 := by
    intro z hz hy
    rcases hy.eq_or_lt with heq | hlt
    · exact norm_ne_zero_iff.mp (by rw [hbdy z hz heq.symm]; exact one_ne_zero)
    · exact hne z hz hlt
  have hcontF : ContinuousOn (circleReflectionShift y₀ f) Ω := by
    have hupperClosed : IsClosed {z : ℂ | y₀ ≤ z.im} := isClosed_le continuous_const continuous_im
    have hlowerClosure : closure {z : ℂ | y₀ ≤ z.im}ᶜ ⊆ {z : ℂ | z.im ≤ y₀} := by
      refine closure_minimal (fun z (hz : ¬ y₀ ≤ z.im) ↦ ?_)
        (isClosed_le continuous_im continuous_const)
      exact (not_le.mp hz).le
    have hmaps : MapsTo (conjShift y₀) (Ω ∩ {z : ℂ | z.im ≤ y₀}) (Ω ∩ {z : ℂ | y₀ ≤ z.im}) := by
      intro z hz
      have hzim : z.im ≤ y₀ := hz.2
      refine ⟨hΩ hz.1, ?_⟩
      change y₀ ≤ (conjShift y₀ z).im
      rw [im_conjShift]
      linarith
    have hlowerCont : ContinuousOn (fun z ↦ 1 / starRingEnd ℂ (f (conjShift y₀ z)))
        (Ω ∩ {z : ℂ | z.im ≤ y₀}) := by
      refine continuousOn_const.div ?_ fun z hz ↦ ?_
      · exact ContinuousOn.star (hcont.comp (continuous_conjShift y₀).continuousOn hmaps)
      · exact map_ne_zero (starRingEnd ℂ) |>.mpr (hne_closed _ (hmaps hz).1 (hmaps hz).2)
    have hpiece : ContinuousOn
        (fun z : ℂ ↦ if y₀ ≤ z.im then f z else 1 / starRingEnd ℂ (f (conjShift y₀ z))) Ω := by
      refine ContinuousOn.if ?_ ?_ ?_
      · intro z hz
        have hzim : z.im = y₀ := frontier_setOfPred_le_im_shift y₀ hz.2
        rw [conjShift_eq_self_iff.mpr hzim]
        exact eq_one_div_conj_of_norm_eq_one (hbdy z hz.1 hzim)
      · rwa [hupperClosed.closure_eq]
      · exact hlowerCont.mono fun z hz ↦ ⟨hz.1, hlowerClosure hz.2⟩
    exact hpiece.congr fun z _ ↦ circleReflectionShift_def y₀ f z
  refine TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_im_eq
    (c := y₀) hΩopen hcontF ?_
  intro z hz
  have hzΩ : z ∈ Ω := hz.1
  have hzne : z.im ≠ y₀ := hz.2
  rcases lt_or_gt_of_ne hzne with hlt | hgt
  · have hconjMem : conjShift y₀ z ∈ Ω ∩ {w : ℂ | y₀ < w.im} := by
      refine ⟨hΩ hzΩ, ?_⟩
      change y₀ < (conjShift y₀ z).im
      rw [im_conjShift]
      linarith
    have hopenUpper : IsOpen (Ω ∩ {w : ℂ | y₀ < w.im}) :=
      hΩopen.inter (isOpen_lt continuous_const continuous_im)
    have hfAt : DifferentiableAt ℂ f (conjShift y₀ z) :=
      (hholo _ hconjMem).differentiableAt (hopenUpper.mem_nhds hconjMem)
    have hconjShiftEq : (fun w : ℂ ↦ starRingEnd ℂ (f (conjShift y₀ w))) =
        fun w : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ (w - (2 * y₀ : ℂ) * I))) := by
      ext w
      congr 2
      apply Complex.ext <;> simp
      ring
    have hreflAt : DifferentiableAt ℂ (fun w : ℂ ↦ starRingEnd ℂ (f (conjShift y₀ w))) z := by
      rw [hconjShiftEq]
      have hfAt' : DifferentiableAt ℂ f (starRingEnd ℂ (z - (2 * y₀ : ℂ) * I)) := by
        convert hfAt using 1
        apply Complex.ext <;> simp
        ring
      have hconjAt : DifferentiableAt ℂ (⇑(starRingEnd ℂ) ∘ f ∘ ⇑(starRingEnd ℂ))
          (id z - (2 * y₀ : ℂ) * I) := by
        simpa using hfAt'.conj_conj
      simpa [Function.comp_def] using
        hconjAt.comp z ((differentiableAt_id (𝕜 := ℂ)).sub_const ((2 * y₀ : ℂ) * I))
    have hdivAt : DifferentiableAt ℂ
        (fun w : ℂ ↦ 1 / starRingEnd ℂ (f (conjShift y₀ w))) z :=
      (differentiableAt_const (1 : ℂ)).div hreflAt
        (map_ne_zero (starRingEnd ℂ) |>.mpr (hne _ hconjMem.1 hconjMem.2))
    have hev : (fun w : ℂ ↦ 1 / starRingEnd ℂ (f (conjShift y₀ w))) =ᶠ[𝓝 z]
        circleReflectionShift y₀ f := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hlt] with w hw
      exact (circleReflectionShift_of_im_lt hw).symm
    exact (hdivAt.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  · have hopenUpper : IsOpen (Ω ∩ {w : ℂ | y₀ < w.im}) :=
      hΩopen.inter (isOpen_lt continuous_const continuous_im)
    have hfAt : DifferentiableAt ℂ f z :=
      (hholo z ⟨hzΩ, hgt⟩).differentiableAt (hopenUpper.mem_nhds ⟨hzΩ, hgt⟩)
    have hev : f =ᶠ[𝓝 z] circleReflectionShift y₀ f := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hgt] with w hw
      exact (circleReflectionShift_of_le_im hw.le).symm
    exact (hfAt.congr_of_eventuallyEq hev.symm).differentiableWithinAt

/-- **Unit-circle Schwarz reflection principle across a shifted horizontal line (global form, upper
half-plane)**: if `f` is continuous on `{z : ℂ | y₀ ≤ z.im}`, holomorphic and nowhere zero on
`{z : ℂ | y₀ < z.im}`, and satisfies `‖f z‖ = 1` on `{z : ℂ | z.im = y₀}`, then
`circleReflectionShift y₀ f` is entire. -/
theorem differentiable_circleReflectionShift_of_norm_eq_one {y₀ : ℝ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | y₀ ≤ z.im})
    (hholo : DifferentiableOn ℂ f {z : ℂ | y₀ < z.im})
    (hbdy : ∀ z : ℂ, z.im = y₀ → ‖f z‖ = 1)
    (hne : ∀ z : ℂ, y₀ < z.im → f z ≠ 0) :
    Differentiable ℂ (circleReflectionShift y₀ f) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_circleReflectionShift_of_symmetric isOpen_univ (mapsTo_univ _ _)
    (by simpa using hcont) (by simpa using hholo) (fun z _ ↦ hbdy z) (fun z _ ↦ hne z)

/-- Explicit Schwarz reflection extension from `{z : ℂ | z.im ≤ y₀}` across `{z : ℂ | z.im = y₀}`
to the unit circle `{w : ℂ | ‖w‖ = 1}`, given on `{z | y₀ < z.im}` by
`1 / starRingEnd ℂ (f (conjShift y₀ z))`. -/
noncomputable def circleReflectionShiftLower (y₀ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.im ≤ y₀ then f z else 1 / starRingEnd ℂ (f (conjShift y₀ z))

/-- Definitional formula for `Complex.circleReflectionShiftLower`. -/
theorem circleReflectionShiftLower_def (y₀ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    circleReflectionShiftLower y₀ f z =
      if z.im ≤ y₀ then f z else 1 / starRingEnd ℂ (f (conjShift y₀ z)) := by
  rw [circleReflectionShiftLower]

/-- On `{z : ℂ | z.im ≤ y₀}`, `circleReflectionShiftLower y₀ f` agrees with `f`. -/
@[simp, grind =]
lemma circleReflectionShiftLower_of_im_le {y₀ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : z.im ≤ y₀) :
    circleReflectionShiftLower y₀ f z = f z := by
  simp [circleReflectionShiftLower, hz]

/-- On `{z : ℂ | y₀ < z.im}`, `circleReflectionShiftLower y₀ f` equals
`1 / starRingEnd ℂ (f (conjShift y₀ z))`. -/
@[simp, grind =]
lemma circleReflectionShiftLower_of_lt_im {y₀ : ℝ} {f : ℂ → ℂ} {z : ℂ} (hz : y₀ < z.im) :
    circleReflectionShiftLower y₀ f z = 1 / starRingEnd ℂ (f (conjShift y₀ z)) := by
  simp [circleReflectionShiftLower, not_le.mpr hz]

/-- Lower-half-plane unit-circle reflection reduces via `z ↦ -z` to upper-half-plane reflection.
-/
lemma circleReflectionShiftLower_eq_circleReflectionShift_neg (y₀ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    circleReflectionShiftLower y₀ f z =
      circleReflectionShift (-y₀) (fun w ↦ f (-w)) (-z) := by
  by_cases hz : z.im ≤ y₀
  · have hz' : -y₀ ≤ (-z).im := by simpa using neg_le_neg hz
    rw [circleReflectionShiftLower_of_im_le hz, circleReflectionShift_of_le_im hz', neg_neg]
  · have hzlt : y₀ < z.im := not_le.mp hz
    have hz' : (-z).im < -y₀ := by simpa using neg_lt_neg hzlt
    rw [circleReflectionShiftLower_of_lt_im hzlt, circleReflectionShift_of_im_lt hz',
      neg_conjShift_neg]

/-- **Unit-circle Schwarz reflection principle across a shifted horizontal line (domain form, lower
half-plane)**: on an open set `Ω` invariant under `conjShift y₀`, if `f` is continuous on
`Ω ∩ {z | z.im ≤ y₀}`, holomorphic and nowhere zero on `Ω ∩ {z | z.im < y₀}`, and satisfies
`‖f z‖ = 1` on `Ω ∩ {z | z.im = y₀}`, then `circleReflectionShiftLower y₀ f` is holomorphic on `Ω`.
-/
theorem differentiableOn_circleReflectionShiftLower_of_symmetric {Ω : Set ℂ} {y₀ : ℝ} {f : ℂ → ℂ}
    (hΩopen : IsOpen Ω) (hΩ : MapsTo (conjShift y₀) Ω Ω)
    (hcont : ContinuousOn f (Ω ∩ {z : ℂ | z.im ≤ y₀}))
    (hholo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | z.im < y₀}))
    (hbdy : ∀ z ∈ Ω, z.im = y₀ → ‖f z‖ = 1)
    (hne : ∀ z ∈ Ω, z.im < y₀ → f z ≠ 0) :
    DifferentiableOn ℂ (circleReflectionShiftLower y₀ f) Ω := by
  let Ωneg : Set ℂ := Neg.neg ⁻¹' Ω
  have hΩnegOpen : IsOpen Ωneg := hΩopen.preimage continuous_neg
  have hΩnegSymm : MapsTo (conjShift (-y₀)) Ωneg Ωneg := by
    intro w hw
    have hw' : conjShift y₀ (-w) ∈ Ω := hΩ hw
    have hconj : -conjShift (-y₀) w = conjShift y₀ (-w) := by
      simpa using neg_conjShift_neg y₀ (-w)
    simpa [Ωneg, mem_preimage, hconj] using hw'
  have hcontNeg : ContinuousOn (fun w : ℂ ↦ f (-w)) (Ωneg ∩ {w : ℂ | -y₀ ≤ w.im}) :=
    hcont.comp continuous_neg.continuousOn fun w hw ↦
      ⟨hw.1, by simpa only [mem_ofPred_eq, neg_im] using neg_le.mp hw.2⟩
  have hholoNeg : DifferentiableOn ℂ (fun w : ℂ ↦ f (-w)) (Ωneg ∩ {w : ℂ | -y₀ < w.im}) :=
    hholo.comp differentiable_neg.differentiableOn fun w hw ↦
      ⟨hw.1, by simpa only [mem_ofPred_eq, neg_im] using neg_lt.mp hw.2⟩
  have hbdyNeg : ∀ w ∈ Ωneg, w.im = -y₀ → ‖f (-w)‖ = 1 := by
    intro w hw hwm
    exact hbdy (-w) hw (by simpa using congrArg Neg.neg hwm)
  have hneNeg : ∀ w ∈ Ωneg, -y₀ < w.im → f (-w) ≠ 0 := by
    intro w hw hwm
    exact hne (-w) hw (by simpa only [neg_im] using neg_lt.mp hwm)
  have hrefl : DifferentiableOn ℂ (circleReflectionShift (-y₀) (fun w ↦ f (-w))) Ωneg :=
    differentiableOn_circleReflectionShift_of_symmetric hΩnegOpen hΩnegSymm
      hcontNeg hholoNeg hbdyNeg hneNeg
  have hcomp : DifferentiableOn ℂ
      (fun z ↦ circleReflectionShift (-y₀) (fun w ↦ f (-w)) (-z)) Ω :=
    hrefl.comp differentiable_neg.differentiableOn fun z hz ↦ by
      simpa [Ωneg, mem_preimage] using hz
  exact hcomp.congr fun z _ ↦ circleReflectionShiftLower_eq_circleReflectionShift_neg y₀ f z

/-- **Unit-circle Schwarz reflection principle across a shifted horizontal line (global form, lower
half-plane)**: if `f` is continuous on `{z : ℂ | z.im ≤ y₀}`, holomorphic and nowhere zero on
`{z : ℂ | z.im < y₀}`, and satisfies `‖f z‖ = 1` on `{z : ℂ | z.im = y₀}`, then
`circleReflectionShiftLower y₀ f` is entire. -/
theorem differentiable_circleReflectionShiftLower_of_norm_eq_one {y₀ : ℝ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | z.im ≤ y₀})
    (hholo : DifferentiableOn ℂ f {z : ℂ | z.im < y₀})
    (hbdy : ∀ z : ℂ, z.im = y₀ → ‖f z‖ = 1)
    (hne : ∀ z : ℂ, z.im < y₀ → f z ≠ 0) :
    Differentiable ℂ (circleReflectionShiftLower y₀ f) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_circleReflectionShiftLower_of_symmetric isOpen_univ (mapsTo_univ _ _)
    (by simpa using hcont) (by simpa using hholo) (fun z _ ↦ hbdy z) (fun z _ ↦ hne z)

end ShiftedSchwarzReflection

section HalfPlaneRigidity

/-- **Single-function bounded half-plane rigidity (upper half-plane)**: if `f : ℂ → ℂ` is
continuous on `{z | y₀ ≤ z.im}`, holomorphic on `{z | y₀ < z.im}`, bounded both above and away
from zero on `{z | y₀ ≤ z.im}`, and unimodular on `{z | z.im = y₀}`, then `f` is a unimodular
constant on `{z | y₀ ≤ z.im}`. -/
theorem exists_const_eq_of_bounded_of_norm_eq_one_on_im_ge {y₀ : ℝ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | y₀ ≤ z.im})
    (hholo : DifferentiableOn ℂ f {z : ℂ | y₀ < z.im})
    (hbdd : ∃ c M : ℝ, 0 < c ∧ ∀ z : ℂ, y₀ ≤ z.im → c ≤ ‖f z‖ ∧ ‖f z‖ ≤ M)
    (hbdy : ∀ z : ℂ, z.im = y₀ → ‖f z‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, y₀ ≤ z.im → f z = c := by
  obtain ⟨c, M, hcpos, hbounds⟩ := hbdd
  have hne : ∀ z : ℂ, y₀ < z.im → f z ≠ 0 := by
    intro z hz
    exact norm_ne_zero_iff.mp (lt_of_lt_of_le hcpos (hbounds z hz.le).1).ne'
  have hFdiff : Differentiable ℂ (circleReflectionShift y₀ f) :=
    differentiable_circleReflectionShift_of_norm_eq_one hcont hholo hbdy hne
  have hFbdd : Bornology.IsBounded (Set.range (circleReflectionShift y₀ f)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max M c⁻¹, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : y₀ ≤ z.im
    · rw [circleReflectionShift_of_le_im hz]
      exact (hbounds z hz).2.trans (le_max_left _ _)
    · have hzlt : z.im < y₀ := not_le.mp hz
      have hconj_ge : y₀ ≤ (conjShift y₀ z).im := by simp only [im_conjShift]; linarith
      rw [circleReflectionShift_of_im_lt hzlt]
      have hlow : c ≤ ‖f (conjShift y₀ z)‖ := (hbounds _ hconj_ge).1
      calc
        ‖1 / starRingEnd ℂ (f (conjShift y₀ z))‖ = 1 / ‖f (conjShift y₀ z)‖ := by simp
        _ ≤ 1 / c := one_div_le_one_div_of_le hcpos hlow
        _ = c⁻¹ := one_div c
        _ ≤ max M c⁻¹ := le_max_right _ _
  obtain ⟨a, ha⟩ := hFdiff.exists_const_forall_eq_of_bounded hFbdd
  have ha_norm : ‖a‖ = 1 := by
    have him : ((y₀ : ℂ) * I).im = y₀ := by simp
    have hval := ha ((y₀ : ℂ) * I)
    rw [circleReflectionShift_of_im_eq him] at hval
    rw [← hval, hbdy ((y₀ : ℂ) * I) him]
  refine ⟨a, ha_norm, fun z hz ↦ ?_⟩
  rw [← circleReflectionShift_of_le_im (f := f) hz, ha z]

/-- **Single-function bounded half-plane rigidity (lower half-plane)**: if `f : ℂ → ℂ` is
continuous on `{z | z.im ≤ y₀}`, holomorphic on `{z | z.im < y₀}`, bounded both above and away
from zero on `{z | z.im ≤ y₀}`, and unimodular on `{z | z.im = y₀}`, then `f` is a unimodular
constant on `{z | z.im ≤ y₀}`. -/
theorem exists_const_eq_of_bounded_of_norm_eq_one_on_im_le {y₀ : ℝ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | z.im ≤ y₀})
    (hholo : DifferentiableOn ℂ f {z : ℂ | z.im < y₀})
    (hbdd : ∃ c M : ℝ, 0 < c ∧ ∀ z : ℂ, z.im ≤ y₀ → c ≤ ‖f z‖ ∧ ‖f z‖ ≤ M)
    (hbdy : ∀ z : ℂ, z.im = y₀ → ‖f z‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, z.im ≤ y₀ → f z = c := by
  have hcontNeg : ContinuousOn (fun w : ℂ ↦ f (-w)) {w : ℂ | -y₀ ≤ w.im} :=
    hcont.comp continuous_neg.continuousOn fun w hw ↦ by
      simpa only [mem_ofPred_eq, neg_im] using neg_le.mp hw
  have hholoNeg : DifferentiableOn ℂ (fun w : ℂ ↦ f (-w)) {w : ℂ | -y₀ < w.im} :=
    hholo.comp differentiable_neg.differentiableOn fun w hw ↦ by
      simpa only [mem_ofPred_eq, neg_im] using neg_lt.mp hw
  have hbddNeg : ∃ c M : ℝ, 0 < c ∧ ∀ w : ℂ, -y₀ ≤ w.im → c ≤ ‖f (-w)‖ ∧ ‖f (-w)‖ ≤ M := by
    obtain ⟨c, M, hcpos, hbounds⟩ := hbdd
    exact ⟨c, M, hcpos, fun w hw ↦ hbounds (-w) (by simpa using neg_le.mp hw)⟩
  have hbdyNeg : ∀ w : ℂ, w.im = -y₀ → ‖f (-w)‖ = 1 :=
    fun w hw ↦ hbdy (-w) (by simpa using congrArg Neg.neg hw)
  obtain ⟨c, hc, hconst⟩ := exists_const_eq_of_bounded_of_norm_eq_one_on_im_ge
    hcontNeg hholoNeg hbddNeg hbdyNeg
  exact ⟨c, hc, fun z hz ↦ by simpa using hconst (-z) (by simpa using neg_le_neg hz)⟩

/-- **Unit-product bounded half-plane rigidity (upper half-plane)**: if a finite family
`f : ι → ℂ → ℂ` of functions continuous on `{z | y₀ ≤ z.im}`, holomorphic on `{z | y₀ < z.im}`,
and bounded on `{z | y₀ ≤ z.im}` satisfies `‖f i z‖ = 1` on `{z | z.im = y₀}` and
`∏ i, f i z = 1` on `{z | y₀ ≤ z.im}`, then every `f i` is a unimodular constant on
`{z | y₀ ≤ z.im}` and the product of those constants is `1`. -/
theorem exists_prod_eq_one_const_of_bounded_on_im_ge {ι : Type*} [Fintype ι]
    {y₀ : ℝ} {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) {z : ℂ | y₀ ≤ z.im})
    (hholo : ∀ i, DifferentiableOn ℂ (f i) {z : ℂ | y₀ < z.im})
    (hbdd : ∀ i, ∃ M : ℝ, ∀ z : ℂ, y₀ ≤ z.im → ‖f i z‖ ≤ M)
    (hbdy : ∀ z : ℂ, z.im = y₀ → ∀ i, ‖f i z‖ = 1)
    (hprod : ∀ z : ℂ, y₀ ≤ z.im → ∏ i, f i z = 1) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ = 1) ∧ ∏ i, c i = 1 ∧
      ∀ i : ι, ∀ z : ℂ, y₀ ≤ z.im → f i z = c i := by
  classical
  choose M₀ hM₀ using hbdd
  let M : ι → ℝ := fun i ↦ max (M₀ i) 1
  have hMge : ∀ i, 1 ≤ M i := fun i ↦ le_max_right _ _
  have hMpos : ∀ i, 0 < M i := fun i ↦ lt_of_lt_of_le one_pos (hMge i)
  have hMbound : ∀ i (z : ℂ), y₀ ≤ z.im → ‖f i z‖ ≤ M i :=
    fun i z hz ↦ (hM₀ i z hz).trans (le_max_left _ _)
  have hsingle : ∀ i : ι, ∃ ci : ℂ, ‖ci‖ = 1 ∧ ∀ z : ℂ, y₀ ≤ z.im → f i z = ci := by
    intro i
    let P : ℝ := ∏ j ∈ Finset.univ.erase i, M j
    have hPpos : 0 < P := Finset.prod_pos fun j _ ↦ hMpos j
    refine exists_const_eq_of_bounded_of_norm_eq_one_on_im_ge (hcont i) (hholo i)
      ⟨P⁻¹, M i, inv_pos.mpr hPpos, fun z hz ↦ ⟨?_, hMbound i z hz⟩⟩
      (fun z hzim ↦ hbdy z hzim i)
    have hprodNorm : ‖f i z‖ * ∏ j ∈ Finset.univ.erase i, ‖f j z‖ = 1 := by
      have hmul := Finset.mul_prod_erase Finset.univ (fun j ↦ f j z) (Finset.mem_univ i)
      have h1 : ‖f i z * ∏ j ∈ Finset.univ.erase i, f j z‖ = 1 := by
        rw [hmul, hprod z hz, norm_one]
      simpa only [norm_mul, norm_prod] using h1
    have hprodLe : ∏ j ∈ Finset.univ.erase i, ‖f j z‖ ≤ P := by
      dsimp only [P]
      induction (Finset.univ.erase i) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hMbound a z hz) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (hMpos a).le
    have hle : 1 ≤ ‖f i z‖ * P := by
      calc
        1 = ‖f i z‖ * ∏ j ∈ Finset.univ.erase i, ‖f j z‖ := hprodNorm.symm
        _ ≤ ‖f i z‖ * P := by gcongr
    exact (inv_le_iff_one_le_mul₀ hPpos).mpr hle
  choose c hcNorm hcEq using hsingle
  refine ⟨c, hcNorm, ?_, hcEq⟩
  have h0 : ((y₀ : ℂ) * I).im = y₀ := by simp
  calc
    ∏ i, c i = ∏ i, f i ((y₀ : ℂ) * I) := by
      refine Finset.prod_congr rfl fun i _ ↦ (hcEq i ((y₀ : ℂ) * I) h0.ge).symm
    _ = 1 := hprod ((y₀ : ℂ) * I) h0.ge

/-- **Unit-product bounded half-plane rigidity (lower half-plane)**: if a finite family
`f : ι → ℂ → ℂ` of functions continuous on `{z | z.im ≤ y₀}`, holomorphic on `{z | z.im < y₀}`,
and bounded on `{z | z.im ≤ y₀}` satisfies `‖f i z‖ = 1` on `{z | z.im = y₀}` and
`∏ i, f i z = 1` on `{z | z.im ≤ y₀}`, then every `f i` is a unimodular constant on
`{z | z.im ≤ y₀}` and the product of those constants is `1`. -/
theorem exists_prod_eq_one_const_of_bounded_on_im_le {ι : Type*} [Fintype ι]
    {y₀ : ℝ} {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) {z : ℂ | z.im ≤ y₀})
    (hholo : ∀ i, DifferentiableOn ℂ (f i) {z : ℂ | z.im < y₀})
    (hbdd : ∀ i, ∃ M : ℝ, ∀ z : ℂ, z.im ≤ y₀ → ‖f i z‖ ≤ M)
    (hbdy : ∀ z : ℂ, z.im = y₀ → ∀ i, ‖f i z‖ = 1)
    (hprod : ∀ z : ℂ, z.im ≤ y₀ → ∏ i, f i z = 1) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ = 1) ∧ ∏ i, c i = 1 ∧
      ∀ i : ι, ∀ z : ℂ, z.im ≤ y₀ → f i z = c i := by
  have hcontNeg : ∀ i, ContinuousOn (fun w : ℂ ↦ f i (-w)) {w : ℂ | -y₀ ≤ w.im} :=
    fun i ↦ (hcont i).comp continuous_neg.continuousOn fun w hw ↦ by
      simpa only [mem_ofPred_eq, neg_im] using neg_le.mp hw
  have hholoNeg : ∀ i, DifferentiableOn ℂ (fun w : ℂ ↦ f i (-w)) {w : ℂ | -y₀ < w.im} :=
    fun i ↦ (hholo i).comp differentiable_neg.differentiableOn fun w hw ↦ by
      simpa only [mem_ofPred_eq, neg_im] using neg_lt.mp hw
  have hbddNeg : ∀ i, ∃ M : ℝ, ∀ w : ℂ, -y₀ ≤ w.im → ‖f i (-w)‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := hbdd i
    exact ⟨M, fun w hw ↦ hM (-w) (by simpa using neg_le.mp hw)⟩
  have hbdyNeg : ∀ w : ℂ, w.im = -y₀ → ∀ i, ‖f i (-w)‖ = 1 :=
    fun w hw i ↦ hbdy (-w) (by simpa using congrArg Neg.neg hw) i
  have hprodNeg : ∀ w : ℂ, -y₀ ≤ w.im → ∏ i, f i (-w) = 1 :=
    fun w hw ↦ hprod (-w) (by simpa using neg_le.mp hw)
  obtain ⟨c, hcNorm, hcProd, hcEq⟩ := exists_prod_eq_one_const_of_bounded_on_im_ge
    hcontNeg hholoNeg hbddNeg hbdyNeg hprodNeg
  refine ⟨c, hcNorm, hcProd, fun i z hz ↦ ?_⟩
  simpa using hcEq i (-z) (by simpa using neg_le_neg hz)

/-- **Affine half-plane rigidity (upper half-plane)**: if `g : ℂ → ℂ` is continuous on
`{z | y₀ ≤ z.im}`, holomorphic on `{z | y₀ < z.im}`, maps `{z | z.im = y₀}` into `{w | w.im = y₁}`,
and satisfies a linear growth bound `‖g z‖ ≤ C * (1 + ‖z‖)` on `{z | y₀ ≤ z.im}`, then there
exist `a b : ℝ` such that `g z = a * (z - y₀ * I) + (b + y₁ * I)` on `{z | y₀ ≤ z.im}`. -/
theorem exists_real_affine_eq_of_im_eq_on_im_ge {y₀ y₁ : ℝ} {g : ℂ → ℂ}
    (hcont : ContinuousOn g {z : ℂ | y₀ ≤ z.im})
    (hholo : DifferentiableOn ℂ g {z : ℂ | y₀ < z.im})
    (hbdy : ∀ z : ℂ, z.im = y₀ → (g z).im = y₁)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, y₀ ≤ z.im → ‖g z‖ ≤ C * (1 + ‖z‖)) :
    ∃ a b : ℝ, ∀ z : ℂ, y₀ ≤ z.im →
      g z = (a : ℂ) * (z - (y₀ : ℂ) * I) + ((b : ℂ) + (y₁ : ℂ) * I) := by
  let G : ℂ → ℂ := schwarzReflectionShift y₀ y₁ g
  have hGdiff : Differentiable ℂ G :=
    differentiable_schwarzReflectionShift_of_im_eq hcont hholo hbdy
  obtain ⟨C, hC⟩ := hgrowth
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ z : ℂ, y₀ ≤ z.im → ‖g z‖ ≤ C' * (1 + ‖z‖) :=
    fun z hz ↦ (hC z hz).trans (by gcongr; exact le_max_left C 0)
  have hGbound : ∃ C₁ : ℝ, ∀ z : ℂ, ‖G z‖ ≤ C₁ * (1 + ‖z‖) := by
    refine ⟨C' * (1 + 2 * |y₀|) + 2 * |y₁|, fun z ↦ ?_⟩
    have hnorm1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    by_cases hz : y₀ ≤ z.im
    · have hGz : G z = g z := schwarzReflectionShift_of_le_im hz
      rw [hGz]
      have hC1 : C' ≤ C' * (1 + 2 * |y₀|) + 2 * |y₁| := by
        have h1 : 1 ≤ 1 + 2 * |y₀| := by linarith [abs_nonneg y₀]
        nlinarith [abs_nonneg y₁]
      calc
        ‖g z‖ ≤ C' * (1 + ‖z‖) := hC' z hz
        _ ≤ (C' * (1 + 2 * |y₀|) + 2 * |y₁|) * (1 + ‖z‖) := by gcongr
    · have hzlt : z.im < y₀ := not_le.mp hz
      have hconj_ge : y₀ ≤ (conjShift y₀ z).im := by simp only [im_conjShift]; linarith
      have hGz : G z = conjShift y₁ (g (conjShift y₀ z)) := schwarzReflectionShift_of_im_lt hzlt
      rw [hGz]
      calc
        ‖conjShift y₁ (g (conjShift y₀ z))‖
            ≤ ‖g (conjShift y₀ z)‖ + 2 * |y₁| := norm_conjShift_le y₁ _
        _ ≤ C' * (1 + ‖conjShift y₀ z‖) + 2 * |y₁| := by gcongr; exact hC' _ hconj_ge
        _ ≤ C' * (1 + (‖z‖ + 2 * |y₀|)) + 2 * |y₁| := by
          gcongr; exact norm_conjShift_le y₀ z
        _ = C' * (1 + 2 * |y₀|) + C' * ‖z‖ + 2 * |y₁| := by ring
        _ ≤ C' * (1 + 2 * |y₀|) * (1 + ‖z‖) + 2 * |y₁| * (1 + ‖z‖) := by
          have hmul1 : C' * (1 + 2 * |y₀|) + C' * ‖z‖ ≤ C' * (1 + 2 * |y₀|) * (1 + ‖z‖) := by
            have hle : C' ≤ C' * (1 + 2 * |y₀|) :=
              le_mul_of_one_le_right hC'0 (by linarith [abs_nonneg y₀])
            nlinarith [norm_nonneg z]
          have hmul2 : 2 * |y₁| ≤ 2 * |y₁| * (1 + ‖z‖) :=
            le_mul_of_one_le_right (by linarith [abs_nonneg y₁]) hnorm1
          linarith
        _ = (C' * (1 + 2 * |y₀|) + 2 * |y₁|) * (1 + ‖z‖) := by ring
  have hGbdy : ∀ x : ℝ, (G ((x : ℂ) + (y₀ : ℂ) * I)).im = y₁ := by
    intro x
    have him : ((x : ℂ) + (y₀ : ℂ) * I).im = y₀ := by simp
    rw [show G ((x : ℂ) + (y₀ : ℂ) * I) = g ((x : ℂ) + (y₀ : ℂ) * I) from
      schwarzReflectionShift_of_im_eq him]
    exact hbdy _ him
  obtain ⟨a, b, ha⟩ := exists_real_affine_eq_of_norm_le_of_im_eq hGdiff hGbound hGbdy
  refine ⟨a, b, fun z hz ↦ ?_⟩
  rw [← schwarzReflectionShift_of_le_im (y₀ := y₀) (y₁ := y₁) (f := g) hz]
  exact ha z

/-- **Affine half-plane rigidity (lower half-plane)**: if `g : ℂ → ℂ` is continuous on
`{z | z.im ≤ y₀}`, holomorphic on `{z | z.im < y₀}`, maps `{z | z.im = y₀}` into `{w | w.im = y₁}`,
and satisfies a linear growth bound `‖g z‖ ≤ C * (1 + ‖z‖)` on `{z | z.im ≤ y₀}`, then there
exist `a b : ℝ` such that `g z = a * (z - y₀ * I) + (b + y₁ * I)` on `{z | z.im ≤ y₀}`. -/
theorem exists_real_affine_eq_of_im_eq_on_im_le {y₀ y₁ : ℝ} {g : ℂ → ℂ}
    (hcont : ContinuousOn g {z : ℂ | z.im ≤ y₀})
    (hholo : DifferentiableOn ℂ g {z : ℂ | z.im < y₀})
    (hbdy : ∀ z : ℂ, z.im = y₀ → (g z).im = y₁)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, z.im ≤ y₀ → ‖g z‖ ≤ C * (1 + ‖z‖)) :
    ∃ a b : ℝ, ∀ z : ℂ, z.im ≤ y₀ →
      g z = (a : ℂ) * (z - (y₀ : ℂ) * I) + ((b : ℂ) + (y₁ : ℂ) * I) := by
  have hcontNeg : ContinuousOn (fun w : ℂ ↦ g (-w)) {w : ℂ | -y₀ ≤ w.im} :=
    hcont.comp continuous_neg.continuousOn fun w hw ↦ by
      simpa only [mem_ofPred_eq, neg_im] using neg_le.mp hw
  have hholoNeg : DifferentiableOn ℂ (fun w : ℂ ↦ g (-w)) {w : ℂ | -y₀ < w.im} :=
    hholo.comp differentiable_neg.differentiableOn fun w hw ↦ by
      simpa only [mem_ofPred_eq, neg_im] using neg_lt.mp hw
  have hbdyNeg : ∀ w : ℂ, w.im = -y₀ → (g (-w)).im = y₁ :=
    fun w hw ↦ hbdy (-w) (by simpa using congrArg Neg.neg hw)
  have hgrowthNeg : ∃ C : ℝ, ∀ w : ℂ, -y₀ ≤ w.im → ‖g (-w)‖ ≤ C * (1 + ‖w‖) := by
    obtain ⟨C, hC⟩ := hgrowth
    exact ⟨C, fun w hw ↦ by simpa using hC (-w) (by simpa using neg_le.mp hw)⟩
  obtain ⟨a₀, b₀, ha⟩ := exists_real_affine_eq_of_im_eq_on_im_ge
    hcontNeg hholoNeg hbdyNeg hgrowthNeg
  refine ⟨-a₀, b₀, fun z hz ↦ ?_⟩
  have hz' : -y₀ ≤ (-z).im := by simpa using neg_le_neg hz
  have hval := ha (-z) hz'
  simp only [neg_neg, ofReal_neg] at hval ⊢
  rw [hval]
  ring

end HalfPlaneRigidity

section Witnesses

/-- Positive `[Nontrivial]` witness for unit-product bounded half-plane rigidity on `Fin 2`:
the constant family `(I, -I)` satisfies all hypotheses on `{z : ℂ | y₀ ≤ z.im}` with
non-trivial unimodular values `I` and `-I` whose product is `1`. -/
theorem unitProduct_halfPlaneRigidity_witness (y₀ : ℝ) :
    let f : Fin 2 → ℂ → ℂ := ![fun _ ↦ I, fun _ ↦ -I]
    (∀ i, ContinuousOn (f i) {z : ℂ | y₀ ≤ z.im}) ∧
      (∀ i, DifferentiableOn ℂ (f i) {z : ℂ | y₀ < z.im}) ∧
      (∀ i, ∃ M : ℝ, ∀ z : ℂ, y₀ ≤ z.im → ‖f i z‖ ≤ M) ∧
      (∀ z : ℂ, z.im = y₀ → ∀ i, ‖f i z‖ = 1) ∧
      (∀ z : ℂ, y₀ ≤ z.im → ∏ i, f i z = 1) ∧
      f 0 ((y₀ : ℂ) * I) ≠ f 1 ((y₀ : ℂ) * I) := by
  intro f
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ⟨1, fun z _ ↦ ?_⟩, fun z _ i ↦ ?_, fun z _ ↦ ?_, ?_⟩
  · fin_cases i <;> exact continuousOn_const
  · fin_cases i <;> exact differentiableOn_const _
  · fin_cases i <;> simp [f]
  · fin_cases i <;> simp [f]
  · simp [f, Fin.prod_univ_two]
  · simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]
    intro h
    have him := congrArg Complex.im h
    norm_num at him

/-- Positive `[Nontrivial]` witness for affine half-plane rigidity: the non-constant affine map
`z ↦ 2 * (z - y₀ * I) + (3 + y₁ * I)` satisfies all hypotheses on `{z : ℂ | y₀ ≤ z.im}` and is
non-constant. -/
theorem affine_halfPlaneRigidity_witness (y₀ y₁ : ℝ) :
    let g : ℂ → ℂ := fun z ↦ (2 : ℂ) * (z - (y₀ : ℂ) * I) + ((3 : ℂ) + (y₁ : ℂ) * I)
    ContinuousOn g {z : ℂ | y₀ ≤ z.im} ∧
      DifferentiableOn ℂ g {z : ℂ | y₀ < z.im} ∧
      (∀ z : ℂ, z.im = y₀ → (g z).im = y₁) ∧
      (∃ C : ℝ, ∀ z : ℂ, y₀ ≤ z.im → ‖g z‖ ≤ C * (1 + ‖z‖)) ∧
      g ((y₀ : ℂ) * I) ≠ g (1 + (y₀ : ℂ) * I) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (by fun_prop : Continuous g).continuousOn
  · exact (by fun_prop : Differentiable ℂ g).differentiableOn
  · intro z hz
    simp [g, hz]
  · refine ⟨2 * (1 + |y₀|) + (3 + |y₁|), fun z _ ↦ ?_⟩
    have hnorm1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    calc
      ‖g z‖ ≤ ‖(2 : ℂ) * (z - (y₀ : ℂ) * I)‖ + ‖(3 : ℂ) + (y₁ : ℂ) * I‖ := norm_add_le _ _
      _ ≤ 2 * (‖z‖ + |y₀|) + (3 + |y₁|) := by
        have hsub : ‖z - (y₀ : ℂ) * I‖ ≤ ‖z‖ + |y₀| := by
          simpa using norm_sub_le z ((y₀ : ℂ) * I)
        have hadd : ‖(3 : ℂ) + (y₁ : ℂ) * I‖ ≤ 3 + |y₁| := by
          simpa using norm_add_le (3 : ℂ) ((y₁ : ℂ) * I)
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith
      _ ≤ (2 * (1 + |y₀|) + (3 + |y₁|)) * (1 + ‖z‖) := by
        nlinarith [abs_nonneg y₀, abs_nonneg y₁, norm_nonneg z]
  · simp [g]

/-- **Sharpness counterexample (Blaschke factor)**: on `{z : ℂ | 0 ≤ z.im}`, the Blaschke factor
`f z = (z - I) / (z + I)` is continuous, holomorphic on `{0 < z.im}`, satisfies `‖f z‖ ≤ 1` on
`{0 ≤ z.im}` and `‖f z‖ = 1` on `{z.im = 0}`, yet is non-constant (`f 0 = -1 ≠ 0 = f I`). This
shows that the positive lower bound `0 < c ≤ ‖f z‖` in
`exists_const_eq_of_bounded_of_norm_eq_one_on_im_ge` cannot be dropped. -/
theorem blaschkeFactor_not_const_witness :
    let f : ℂ → ℂ := fun z ↦ (z - I) / (z + I)
    ContinuousOn f {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ 1) ∧
      (∀ z : ℂ, z.im = 0 → ‖f z‖ = 1) ∧
      f 0 = -1 ∧ f I = 0 ∧ ¬ ∃ c : ℂ, ∀ z : ℂ, 0 ≤ z.im → f z = c := by
  intro f
  have hne : ∀ z : ℂ, 0 ≤ z.im → z + I ≠ 0 := by
    intro z hz h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hnorm_sq : ∀ z : ℂ, 0 ≤ z.im → ‖z - I‖ ^ 2 ≤ ‖z + I‖ ^ 2 := by
    intro z hz
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, add_re, add_im,
      I_re, I_im, sub_zero, add_zero]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.add continuousOn_const) hne
  · exact (differentiableOn_id.sub_const I).div (differentiableOn_id.add_const I)
      fun z hz ↦ hne z (le_of_lt hz)
  · intro z hz
    have hpos : 0 < ‖z + I‖ := norm_pos_iff.mpr (hne z hz)
    rw [norm_div, div_le_one hpos]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_sq z hz)
  · intro z hz
    have hpos : 0 < ‖z + I‖ := norm_pos_iff.mpr (hne z hz.ge)
    have heq : ‖z - I‖ ^ 2 = ‖z + I‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, add_re, add_im,
        I_re, I_im, sub_zero, add_zero, hz]
      ring
    rw [norm_div, div_eq_one_iff_eq hpos.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
  · simp [f]
  · simp [f]
  · rintro ⟨c, hc⟩
    have h0 := hc 0 (by simp)
    have hI := hc I (by simp)
    simp only [f, zero_sub, zero_add, sub_self, zero_div] at h0 hI
    rw [← h0] at hI
    norm_num at hI

/-- **Sharpness counterexample (non-vanishing bounded exponential)**: on `{z : ℂ | 0 ≤ z.im}`,
`f z = exp (I * z)` is continuous, holomorphic on `{0 < z.im}`, nowhere zero (`∀ z, f z ≠ 0`),
bounded by `1` (`‖f z‖ ≤ 1`), and unimodular on `{z.im = 0}`, yet non-constant (`f 0 ≠ f I`).
Thus mere non-vanishing without a uniform positive lower bound `0 < c ≤ ‖f z‖` is still
insufficient for constancy. -/
theorem exp_I_mul_not_const_witness :
    let f : ℂ → ℂ := fun z ↦ exp (I * z)
    ContinuousOn f {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, f z ≠ 0) ∧
      (∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ 1) ∧
      (∀ z : ℂ, z.im = 0 → ‖f z‖ = 1) ∧
      f 0 ≠ f I := by
  intro f
  refine ⟨?_, ?_, fun z ↦ exp_ne_zero _, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · exact (by fun_prop : Continuous f).continuousOn
  · exact (by fun_prop : Differentiable ℂ f).differentiableOn
  · change ‖exp (I * z)‖ ≤ 1
    rw [norm_exp]
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · change ‖exp (I * z)‖ = 1
    rw [norm_exp]
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, hz, neg_zero, Real.exp_zero]
  · change exp (I * 0) ≠ exp (I * I)
    rw [mul_zero, exp_zero]
    intro h
    have hnorm := congrArg norm h
    rw [norm_one, norm_exp] at hnorm
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at hnorm
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

/-- **Sharpness counterexample (quadratic growth)**: on `{z : ℂ | 0 ≤ z.im}`, `g z = z ^ 2` is
continuous, holomorphic on `{0 < z.im}`, and maps `{z.im = 0}` into `{w.im = 0}`, yet is not
real-affine on `{0 ≤ z.im}`. This shows that the linear-growth bound in
`exists_real_affine_eq_of_im_eq_on_im_ge` cannot be dropped. -/
theorem sq_not_real_affine_witness :
    let g : ℂ → ℂ := fun z ↦ z ^ 2
    ContinuousOn g {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, z.im = 0 → (g z).im = 0) ∧
      ¬ ∃ a b : ℝ, ∀ z : ℂ, 0 ≤ z.im →
        g z = (a : ℂ) * (z - (0 : ℂ) * I) + ((b : ℂ) + (0 : ℂ) * I) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (by fun_prop : Continuous g).continuousOn
  · exact (by fun_prop : Differentiable ℂ g).differentiableOn
  · intro z hz
    simp [g, sq, mul_im, hz]
  · rintro ⟨a, b, hab⟩
    have h0 := congrArg Complex.re (hab 0 (by simp))
    have h1 := congrArg Complex.re (hab 1 (by simp))
    have h2 := congrArg Complex.re (hab 2 (by simp))
    simp only [g, zero_pow two_ne_zero, zero_mul, sub_zero, mul_zero, add_zero,
      zero_re] at h0
    simp only [g, one_pow, zero_mul, sub_zero, add_zero, mul_one, add_re,
      ofReal_re, one_re] at h1
    simp only [g, zero_mul, sub_zero, add_zero] at h2
    have h0' : (0 : ℝ) = b := by simpa using h0
    have h2' : (4 : ℝ) = a * 2 + b := by
      simp only [add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero,
        sub_zero] at h2
      norm_num at h2
      exact h2
    linarith

end Witnesses

end Complex
