/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tube Domains, Octant Cones, and the Tube Hardy Predicate $H^p(T_B)$ ($0 < p < \infty$)

This module establishes the geometric and measure-theoretic foundations for multidimensional tube
Hardy spaces $H^p(T_B)$ ($0 < p < \infty$) over open bases $B \subseteq \mathbb{R}^n$:

1. **Tube domains and coordinates**: `Complex.imagTubeDomain B`
   ($T_B = \{z = x + i y \in \mathbb{C}^n : y \in B\}$), `Complex.tubePoint x y` ($x + i y$), and
   horizontal slices `Complex.tubeSlice F y x = F (x + i y)`.
2. **Octant cones and reflections**: `Complex.octantSign` ($\pm 1$), `Complex.octantCone σ`
   ($\Gamma_\sigma = \{y \in \mathbb{R}^n : \sigma_i y_i > 0\}$), `Complex.firstOctant n`, and the
   involutive coordinate reflection `Complex.octantReflect σ` together with Lebesgue measure
   preservation `Complex.measurePreserving_octantRealReflect`.
3. **Tube Hardy functionals and predicate**: `Complex.tubeHardyLIntegral`,
   `Complex.tubeHardyNormPow`, `Complex.tubeHardyNorm`, `Complex.tubeSliceIntegral`, and
   `Complex.IsTubeHardy p B F` with uniform-bound characterization, algebraic/shift closure, and
   exact octant-reflection invariance.

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Tube Domains, Tube Points, and Horizontal Slices -/

section TubeDomain

variable {n : ℕ}

/-- The tube domain $T_B = \{z \in \mathbb{C}^n : \mathrm{Im}\, z \in B\}$ with base
`B : Set (Fin n → ℝ)`. -/
def imagTubeDomain (B : Set (Fin n → ℝ)) : Set (Fin n → ℂ) :=
  {z | (fun i ↦ (z i).im) ∈ B}

/-- Definitional unfolding of `Complex.imagTubeDomain`. -/
theorem imagTubeDomain_def (B : Set (Fin n → ℝ)) :
    imagTubeDomain B = {z : Fin n → ℂ | (fun i ↦ (z i).im) ∈ B} :=
  rfl

@[simp, grind =]
theorem mem_imagTubeDomain_iff {B : Set (Fin n → ℝ)} {z : Fin n → ℂ} :
    z ∈ imagTubeDomain B ↔ (fun i ↦ (z i).im) ∈ B :=
  Iff.rfl

/-- `imagTubeDomain B` is open whenever `B` is open. -/
theorem isOpen_imagTubeDomain {B : Set (Fin n → ℝ)} (hB : IsOpen B) : IsOpen (imagTubeDomain B) :=
  hB.preimage (continuous_pi fun i ↦ Complex.continuous_im.comp (continuous_apply i))

/-- Monotonicity of `imagTubeDomain` in the base set. -/
theorem imagTubeDomain_mono {B₁ B₂ : Set (Fin n → ℝ)} (h : B₁ ⊆ B₂) :
    imagTubeDomain B₁ ⊆ imagTubeDomain B₂ :=
  fun _ hz ↦ h hz

/-- The tube over the empty base is empty. -/
@[simp]
theorem imagTubeDomain_empty : imagTubeDomain (∅ : Set (Fin n → ℝ)) = ∅ :=
  rfl

/-- The tube over the full space equals `Set.univ`. -/
@[simp]
theorem imagTubeDomain_univ : imagTubeDomain (Set.univ : Set (Fin n → ℝ)) = Set.univ :=
  rfl

/-- Closure of a tube domain equals the tube over the closure of its base. -/
theorem closure_imagTubeDomain (B : Set (Fin n → ℝ)) :
    closure (imagTubeDomain B) = imagTubeDomain (closure B) := by
  let e : (Fin n → ℂ) ≃ₜ (Fin n → ℝ) × (Fin n → ℝ) :=
    { toFun := fun z ↦ (fun i ↦ (z i).re, fun i ↦ (z i).im)
      invFun := fun p i ↦ (p.1 i : ℂ) + (p.2 i : ℂ) * Complex.I
      left_inv := fun z ↦ funext fun i ↦ Complex.re_add_im (z i)
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)
      continuous_toFun :=
        (continuous_pi fun i ↦ Complex.continuous_re.comp (continuous_apply i)).prodMk
          (continuous_pi fun i ↦ Complex.continuous_im.comp (continuous_apply i))
      continuous_invFun := continuous_pi fun i ↦
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
          ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul
            continuous_const) }
  have himg : e '' imagTubeDomain B = Set.univ ×ˢ B := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_imagTubeDomain_iff, mem_prod, mem_univ, true_and]
    refine ⟨?_, fun hy ↦ ⟨e.symm (x, y), ?_, e.apply_symm_apply _⟩⟩
    · rintro ⟨z, hz, hzx⟩
      have him : (e z).2 = y := congrArg Prod.snd hzx
      simpa [e, ← him] using hz
    · simpa [e] using hy
  have hcl : e '' closure (imagTubeDomain B) = Set.univ ×ˢ closure B := by
    rw [e.image_closure, himg, closure_prod_eq, closure_univ]
  ext z
  rw [← e.injective.mem_set_image, hcl]
  simp [e]

/-- The complex vector `x + i y` in `Fin n → ℂ` formed from real and imaginary parts
`x y : Fin n → ℝ`. -/
def tubePoint (x y : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ (x i : ℂ) + (y i : ℂ) * Complex.I

/-- Definitional unfolding of `Complex.tubePoint`. -/
theorem tubePoint_def (x y : Fin n → ℝ) :
    tubePoint x y = fun i ↦ (x i : ℂ) + (y i : ℂ) * Complex.I :=
  rfl

theorem tubePoint_apply (x y : Fin n → ℝ) (i : Fin n) :
    tubePoint x y i = (x i : ℂ) + (y i : ℂ) * Complex.I :=
  rfl

@[simp]
theorem tubePoint_re (x y : Fin n → ℝ) (i : Fin n) : (tubePoint x y i).re = x i := by
  simp [tubePoint]

@[simp]
theorem tubePoint_im (x y : Fin n → ℝ) (i : Fin n) : (tubePoint x y i).im = y i := by
  simp [tubePoint]

/-- Every point `z : Fin n → ℂ` splits as `tubePoint (fun i ↦ (z i).re) (fun i ↦ (z i).im)`. -/
theorem tubePoint_re_im (z : Fin n → ℂ) :
    tubePoint (fun i ↦ (z i).re) (fun i ↦ (z i).im) = z :=
  funext fun i ↦ Complex.re_add_im (z i)

@[grind =]
theorem mem_imagTubeDomain_tubePoint_iff {B : Set (Fin n → ℝ)} {x y : Fin n → ℝ} :
    tubePoint x y ∈ imagTubeDomain B ↔ y ∈ B := by
  simp [imagTubeDomain]

/-- `tubePoint x y` with `y = 0` is the real embedding `fun i ↦ (x i : ℂ)`. -/
@[simp]
theorem tubePoint_zero_right (x : Fin n → ℝ) :
    tubePoint x 0 = fun i ↦ (x i : ℂ) := by
  ext i; simp [tubePoint]

/-- Adding imaginary vectors shifts the second argument of `tubePoint`. -/
theorem tubePoint_add_imag (x y δ : Fin n → ℝ) :
    tubePoint x (y + δ) = tubePoint x y + fun i ↦ (δ i : ℂ) * Complex.I := by
  ext i; simp [tubePoint]; ring

/-- Joint continuity of `tubePoint` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem continuous_tubePoint :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ tubePoint p.1 p.2) :=
  continuous_pi fun i ↦
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul
        continuous_const)

/-- Continuity of `x ↦ tubePoint x y` for fixed `y`. -/
theorem continuous_tubePoint_left (y : Fin n → ℝ) : Continuous (fun x ↦ tubePoint x y) :=
  continuous_tubePoint.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `y ↦ tubePoint x y` for fixed `x`. -/
theorem continuous_tubePoint_right (x : Fin n → ℝ) : Continuous (fun y ↦ tubePoint x y) :=
  continuous_tubePoint.comp (continuous_const.prodMk continuous_id)

/-- The horizontal slice `x ↦ F (x + i y)` of a function `F : (Fin n → ℂ) → ℂ`. -/
def tubeSlice (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) : (Fin n → ℝ) → ℂ :=
  fun x ↦ F (tubePoint x y)

/-- Definitional unfolding of `Complex.tubeSlice`. -/
theorem tubeSlice_def (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) :
    tubeSlice F y = fun x ↦ F (tubePoint x y) :=
  rfl

@[simp, grind =]
theorem tubeSlice_apply (F : (Fin n → ℂ) → ℂ) (y x : Fin n → ℝ) :
    tubeSlice F y x = F (tubePoint x y) :=
  rfl

end TubeDomain

/-! ### 2. Octant Cones and Coordinate Reflections -/

section Octants

variable {n : ℕ}

/-- Real sign `1` or `-1` associated with a boolean octant coordinate `b : Bool`. -/
def octantSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `Complex.octantSign`. -/
theorem octantSign_def (b : Bool) : octantSign b = if b then 1 else -1 :=
  rfl

@[simp]
theorem octantSign_true : octantSign true = 1 :=
  rfl

@[simp]
theorem octantSign_false : octantSign false = -1 :=
  rfl

theorem octantSign_ne_zero (b : Bool) : octantSign b ≠ 0 := by
  cases b <;> norm_num

@[simp]
theorem octantSign_sq (b : Bool) : octantSign b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp]
theorem abs_octantSign (b : Bool) : |octantSign b| = 1 := by
  cases b <;> norm_num

/-- The open octant cone $\Gamma_\sigma = \{y \in \mathbb{R}^n : \sigma_i y_i > 0\}$ associated
with `σ : Fin n → Bool`. -/
def octantCone (σ : Fin n → Bool) : Set (Fin n → ℝ) :=
  {y | ∀ i, 0 < octantSign (σ i) * y i}

/-- Definitional unfolding of `Complex.octantCone`. -/
theorem octantCone_def (σ : Fin n → Bool) :
    octantCone σ = {y | ∀ i, 0 < octantSign (σ i) * y i} :=
  rfl

@[simp, grind =]
theorem mem_octantCone_iff {σ : Fin n → Bool} {y : Fin n → ℝ} :
    y ∈ octantCone σ ↔ ∀ i, 0 < octantSign (σ i) * y i :=
  Iff.rfl

/-- Every octant cone `octantCone σ` is open in `Fin n → ℝ`. -/
theorem isOpen_octantCone (σ : Fin n → Bool) : IsOpen (octantCone σ) := by
  have heq : octantCone σ = ⋂ i : Fin n, {y : Fin n → ℝ | 0 < octantSign (σ i) * y i} := by
    ext y; simp [octantCone]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_const.mul (continuous_apply i))

/-- Every octant cone `octantCone σ` is convex. -/
theorem convex_octantCone (σ : Fin n → Bool) : Convex ℝ (octantCone σ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab i
  have hmul : octantSign (σ i) * (a • y₁ + b • y₂) i =
      a * (octantSign (σ i) * y₁ i) + b * (octantSign (σ i) * y₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hmul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy₂ i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hy₁ i)) (mul_nonneg hb (hy₂ i).le)

/-- Every octant cone `octantCone σ` is nonempty, witnessed by `fun i ↦ octantSign (σ i)`. -/
theorem nonempty_octantCone (σ : Fin n → Bool) : (octantCone σ).Nonempty :=
  ⟨fun i ↦ octantSign (σ i), fun i ↦ by rw [← sq, octantSign_sq]; exact one_pos⟩

/-- The first octant $\Gamma_{(+1, \dots, +1)} = \{y \in \mathbb{R}^n : \forall i, y_i > 0\}$. -/
def firstOctant (n : ℕ) : Set (Fin n → ℝ) :=
  octantCone (fun _ ↦ true)

/-- Definitional unfolding of `Complex.firstOctant`. -/
theorem firstOctant_def (n : ℕ) : firstOctant n = octantCone (fun _ ↦ true) :=
  rfl

@[simp, grind =]
theorem mem_firstOctant_iff {y : Fin n → ℝ} : y ∈ firstOctant n ↔ ∀ i, 0 < y i := by
  simp [firstOctant, octantCone]

theorem isOpen_firstOctant (n : ℕ) : IsOpen (firstOctant n) :=
  isOpen_octantCone _

theorem convex_firstOctant (n : ℕ) : Convex ℝ (firstOctant n) :=
  convex_octantCone _

theorem nonempty_firstOctant (n : ℕ) : (firstOctant n).Nonempty :=
  nonempty_octantCone _

/-- Closure characterization of `octantCone σ`: `y ∈ closure (octantCone σ)` iff
`0 ≤ octantSign (σ i) * y i` for every coordinate `i`. -/
theorem mem_closure_octantCone_iff {σ : Fin n → Bool} {y : Fin n → ℝ} :
    y ∈ closure (octantCone σ) ↔ ∀ i, 0 ≤ octantSign (σ i) * y i := by
  constructor
  · intro hy i
    have hcl : IsClosed {w : Fin n → ℝ | 0 ≤ octantSign (σ i) * w i} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_apply i))
    have hsub : octantCone σ ⊆ {w : Fin n → ℝ | 0 ≤ octantSign (σ i) * w i} :=
      fun w hw ↦ (hw i).le
    exact (hcl.closure_subset_iff.mpr hsub) hy
  · intro hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := ε / (2 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    refine ⟨fun i ↦ y i + δ * octantSign (σ i), fun i ↦ ?_, ?_⟩
    · have hsq : octantSign (σ i) * (y i + δ * octantSign (σ i)) =
          octantSign (σ i) * y i + δ := by
        calc
          octantSign (σ i) * (y i + δ * octantSign (σ i))
              = octantSign (σ i) * y i + δ * (octantSign (σ i) ^ 2) := by ring
          _ = octantSign (σ i) * y i + δ := by rw [octantSign_sq, mul_one]
      rw [hsq]
      linarith [hy i]
    · rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul, abs_octantSign, mul_one,
        abs_of_pos hδ]
      have hden : 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        δ = ε / (2 * ((n : ℝ) + 1)) := rfl
        _ ≤ ε / 2 := div_le_div_of_nonneg_left hε.le zero_lt_two hden
        _ < ε := half_lt_self hε

/-- Closure characterization of `firstOctant n`. -/
theorem mem_closure_firstOctant_iff {y : Fin n → ℝ} :
    y ∈ closure (firstOctant n) ↔ ∀ i, 0 ≤ y i := by
  simp [firstOctant, mem_closure_octantCone_iff]

/-- Involutive coordinate sign reflection mapping `imagTubeDomain (octantCone σ)` onto
`imagTubeDomain (firstOctant n)`. -/
def octantReflect (σ : Fin n → Bool) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (octantSign (σ i) : ℂ) * z i

theorem octantReflect_def (σ : Fin n → Bool) (z : Fin n → ℂ) :
    octantReflect σ z = fun i ↦ (octantSign (σ i) : ℂ) * z i :=
  rfl

@[simp]
theorem octantReflect_apply (σ : Fin n → Bool) (z : Fin n → ℂ) (i : Fin n) :
    octantReflect σ z i = (octantSign (σ i) : ℂ) * z i :=
  rfl

@[simp]
theorem octantReflect_involutive (σ : Fin n → Bool) (z : Fin n → ℂ) :
    octantReflect σ (octantReflect σ z) = z := by
  ext i
  rw [octantReflect_apply, octantReflect_apply, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
    octantSign_sq, Complex.ofReal_one, one_mul]

/-- `octantReflect σ` is complex-differentiable everywhere on `Fin n → ℂ`. -/
theorem differentiable_octantReflect (σ : Fin n → Bool) :
    Differentiable ℂ (octantReflect σ) :=
  differentiable_pi.mpr fun i ↦ (differentiable_const _).mul (differentiable_apply i)

/-- `octantReflect σ` maps `z` into `imagTubeDomain (firstOctant n)` iff
`z ∈ imagTubeDomain (octantCone σ)`. -/
theorem octantReflect_mem_imagTubeDomain_firstOctant_iff (σ : Fin n → Bool) (z : Fin n → ℂ) :
    octantReflect σ z ∈ imagTubeDomain (firstOctant n) ↔ z ∈ imagTubeDomain (octantCone σ) := by
  simp [imagTubeDomain, firstOctant, octantCone, octantReflect]

/-- Action of `octantReflect σ` on `tubePoint x y`. -/
@[simp]
theorem octantReflect_tubePoint (σ : Fin n → Bool) (x y : Fin n → ℝ) :
    octantReflect σ (tubePoint x y) =
      tubePoint (fun i ↦ octantSign (σ i) * x i) (fun i ↦ octantSign (σ i) * y i) := by
  ext i
  simp only [octantReflect_apply, tubePoint_apply, Complex.ofReal_mul]
  ring

/-- The measurable equivalence `(Fin n → ℝ) ≃ᵐ (Fin n → ℝ)` given by real octant sign
reflection `x ↦ fun i ↦ octantSign (σ i) * x i`. -/
def octantRealReflectEquiv (σ : Fin n → Bool) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun x i := octantSign (σ i) * x i
  invFun x i := octantSign (σ i) * x i
  left_inv x := funext fun i ↦ by dsimp only; rw [← mul_assoc, ← sq, octantSign_sq, one_mul]
  right_inv x := funext fun i ↦ by dsimp only; rw [← mul_assoc, ← sq, octantSign_sq, one_mul]
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)

@[simp]
theorem octantRealReflectEquiv_apply (σ : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) :
    octantRealReflectEquiv σ x i = octantSign (σ i) * x i :=
  rfl

/-- The real reflection `x ↦ fun i ↦ octantSign (σ i) * x i` preserves Lebesgue measure `volume`
on `Fin n → ℝ`. -/
theorem measurePreserving_octantRealReflect (σ : Fin n → Bool) :
    MeasurePreserving (octantRealReflectEquiv σ) volume volume := by
  have hcoord : ∀ i : Fin n,
      MeasurePreserving (fun x : ℝ ↦ octantSign (σ i) * x) volume volume := fun i ↦ by
    cases h : σ i
    · have hfn : (fun x : ℝ ↦ octantSign false * x) = Neg.neg := funext fun x ↦ by simp
      rw [hfn]
      exact Measure.measurePreserving_neg (volume : Measure ℝ)
    · have hfn : (fun x : ℝ ↦ octantSign true * x) = id := funext fun x ↦ by simp
      rw [hfn]
      exact MeasurePreserving.id (volume : Measure ℝ)
  exact MeasureTheory.volume_preserving_pi hcoord

end Octants

/-! ### 3. Tube Hardy Functionals and `IsTubeHardy` Predicate -/

section IsTubeHardy

variable {n : ℕ}

/-- Extended nonnegative $p$-th power slice integral $\int_{\mathbb{R}^n} |F(x + i y)|^p \, dx$
in `ℝ≥0∞`. -/
noncomputable def tubeHardyLIntegral (p : ℝ) (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ℝ, ‖tubeSlice F y x‖ₑ ^ p

theorem tubeHardyLIntegral_def (p : ℝ) (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) :
    tubeHardyLIntegral p F y = ∫⁻ x : Fin n → ℝ, ‖tubeSlice F y x‖ₑ ^ p :=
  rfl

/-- Extended nonnegative $H^p(T_B)^p$ supremum
$\sup_{y \in B} \int_{\mathbb{R}^n} |F(x+iy)|^p \, dx$. -/
noncomputable def tubeHardyNormPow (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨆ y ∈ B, tubeHardyLIntegral p F y

theorem tubeHardyNormPow_def (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p B F = ⨆ y ∈ B, tubeHardyLIntegral p F y :=
  rfl

/-- Real $H^p(T_B)$ quasi-norm $\|F\|_{H^p(T_B)} = \left(\sup_{y \in B} \int_{\mathbb{R}^n}
|F(x + i y)|^p \, dx\right)^{1/p}$. -/
noncomputable def tubeHardyNorm (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) : ℝ :=
  ((tubeHardyNormPow p B F).toReal) ^ (1 / p)

theorem tubeHardyNorm_def (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNorm p B F = ((tubeHardyNormPow p B F).toReal) ^ (1 / p) :=
  rfl

/-- Real Bochner slice integral $\int_{\mathbb{R}^n} |F(x + i y)|^p \, dx$. -/
noncomputable def tubeSliceIntegral (p : ℝ) (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) : ℝ :=
  ∫ x : Fin n → ℝ, ‖tubeSlice F y x‖ ^ p

theorem tubeSliceIntegral_def (p : ℝ) (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) :
    tubeSliceIntegral p F y = ∫ x : Fin n → ℝ, ‖tubeSlice F y x‖ ^ p :=
  rfl

theorem tubeSliceIntegral_nonneg (p : ℝ) (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) :
    0 ≤ tubeSliceIntegral p F y :=
  MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- Predicate asserting that `F : (Fin n → ℂ) → ℂ` belongs to the Hardy space $H^p(T_B)$:
`F` is holomorphic on `imagTubeDomain B` and has finite $H^p(T_B)$ supremum. -/
def IsTubeHardy (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ F (imagTubeDomain B) ∧ tubeHardyNormPow p B F < ⊤

/-- Definitional unfolding of `Complex.IsTubeHardy`. -/
theorem isTubeHardy_def (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) :
    IsTubeHardy p B F = (DifferentiableOn ℂ F (imagTubeDomain B) ∧ tubeHardyNormPow p B F < ⊤) :=
  rfl

@[simp, grind =]
theorem isTubeHardy_iff {p : ℝ} {B : Set (Fin n → ℝ)} {F : (Fin n → ℂ) → ℂ} :
    IsTubeHardy p B F ↔ DifferentiableOn ℂ F (imagTubeDomain B) ∧ tubeHardyNormPow p B F < ⊤ :=
  Iff.rfl

theorem tubeHardyLIntegral_congr_imagTubeDomain {p : ℝ} {B : Set (Fin n → ℝ)}
    {F G : (Fin n → ℂ) → ℂ}
    (hFG : Set.EqOn F G (imagTubeDomain B)) {y : Fin n → ℝ} (hy : y ∈ B) :
    tubeHardyLIntegral p F y = tubeHardyLIntegral p G y := by
  refine lintegral_congr fun x ↦ ?_
  simp only [tubeSlice_apply]
  rw [hFG (mem_imagTubeDomain_tubePoint_iff.mpr hy)]

theorem tubeHardyNormPow_congr_imagTubeDomain {p : ℝ} {B : Set (Fin n → ℝ)} {F G : (Fin n → ℂ) → ℂ}
    (hFG : Set.EqOn F G (imagTubeDomain B)) :
    tubeHardyNormPow p B F = tubeHardyNormPow p B G :=
  iSup_congr fun _ ↦ iSup_congr fun hy ↦ tubeHardyLIntegral_congr_imagTubeDomain hFG hy

theorem tubeHardyNorm_congr_imagTubeDomain {p : ℝ} {B : Set (Fin n → ℝ)} {F G : (Fin n → ℂ) → ℂ}
    (hFG : Set.EqOn F G (imagTubeDomain B)) :
    tubeHardyNorm p B F = tubeHardyNorm p B G := by
  simp only [tubeHardyNorm_def, tubeHardyNormPow_congr_imagTubeDomain hFG]

theorem IsTubeHardy.congr_imagTubeDomain {p : ℝ} {B : Set (Fin n → ℝ)} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsTubeHardy p B F) (hFG : Set.EqOn F G (imagTubeDomain B)) :
    IsTubeHardy p B G := by
  have hfin := hF.2
  exact ⟨hF.1.congr fun z hz ↦ (hFG hz).symm, by rwa [← tubeHardyNormPow_congr_imagTubeDomain hFG]⟩

theorem tubeHardyNormPow_mono {p : ℝ} {B₁ B₂ : Set (Fin n → ℝ)} (hB : B₁ ⊆ B₂)
    (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p B₁ F ≤ tubeHardyNormPow p B₂ F :=
  iSup₂_le fun y hy ↦ le_iSup₂_of_le y (hB hy) le_rfl

theorem IsTubeHardy.mono {p : ℝ} {B₁ B₂ : Set (Fin n → ℝ)} (hB : B₁ ⊆ B₂)
    {F : (Fin n → ℂ) → ℂ} (hF : IsTubeHardy p B₂ F) :
    IsTubeHardy p B₁ F :=
  ⟨hF.1.mono (imagTubeDomain_mono hB), (tubeHardyNormPow_mono hB F).trans_lt hF.2⟩

theorem tubeHardyLIntegral_le_tubeHardyNormPow {p : ℝ} {B : Set (Fin n → ℝ)}
    (F : (Fin n → ℂ) → ℂ) {y : Fin n → ℝ} (hy : y ∈ B) :
    tubeHardyLIntegral p F y ≤ tubeHardyNormPow p B F :=
  le_iSup₂_of_le y hy le_rfl

theorem tubeHardyNorm_nonneg (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) :
    0 ≤ tubeHardyNorm p B F :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

theorem tubeHardyNormPow_eq_ofReal_tubeHardyNorm {p : ℝ} (hp : 0 < p) {B : Set (Fin n → ℝ)}
    {F : (Fin n → ℂ) → ℂ} (hfin : tubeHardyNormPow p B F < ⊤) :
    tubeHardyNormPow p B F = ENNReal.ofReal (tubeHardyNorm p B F ^ p) := by
  rw [tubeHardyNorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one, ENNReal.ofReal_toReal hfin.ne]

theorem tubeHardyNorm_rpow_eq_toReal {p : ℝ} (hp : 0 < p) (B : Set (Fin n → ℝ))
    (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNorm p B F ^ p = (tubeHardyNormPow p B F).toReal := by
  rw [tubeHardyNorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- When `F` is continuous on `imagTubeDomain B` and `tubeHardyLIntegral p F y < ⊤`
(`0 < p`, `y ∈ B`), `x ↦ ‖tubeSlice F y x‖ ^ p` is Lebesgue integrable and its Bochner integral
matches `tubeHardyLIntegral p F y`. -/
theorem integrable_tubeSlice_norm_rpow {p : ℝ} (hp : 0 < p) {B : Set (Fin n → ℝ)}
    {F : (Fin n → ℂ) → ℂ} (hF : ContinuousOn F (imagTubeDomain B)) {y : Fin n → ℝ} (hy : y ∈ B)
    (hfin : tubeHardyLIntegral p F y < ⊤) :
    Integrable (fun x : Fin n → ℝ ↦ ‖tubeSlice F y x‖ ^ p) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ ‖tubeSlice F y x‖ ^ p) :=
    ((hF.comp_continuous (continuous_tubePoint_left y) fun x ↦
      mem_imagTubeDomain_tubePoint_iff.mpr hy).norm).rpow_const fun _ ↦ Or.inr hp.le
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin
  rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p),
    ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, ofReal_norm]

/-- Agreement between `tubeHardyLIntegral` and `ENNReal.ofReal (tubeSliceIntegral ...)`. -/
theorem tubeHardyLIntegral_eq_ofReal_tubeSliceIntegral {p : ℝ} (hp : 0 < p)
    {B : Set (Fin n → ℝ)} {F : (Fin n → ℂ) → ℂ} (hF : ContinuousOn F (imagTubeDomain B))
    {y : Fin n → ℝ} (hy : y ∈ B) (hfin : tubeHardyLIntegral p F y < ⊤) :
    tubeHardyLIntegral p F y = ENNReal.ofReal (tubeSliceIntegral p F y) := by
  have hint := integrable_tubeSlice_norm_rpow hp hF hy hfin
  rw [tubeSliceIntegral_def, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p),
    tubeHardyLIntegral_def]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]

/-- Real integral bound `tubeSliceIntegral p F y ≤ tubeHardyNorm p B F ^ p` under `IsTubeHardy`. -/
theorem tubeSliceIntegral_le_tubeHardyNorm_rpow {p : ℝ} (hp : 0 < p) {B : Set (Fin n → ℝ)}
    {F : (Fin n → ℂ) → ℂ} (hF : IsTubeHardy p B F) {y : Fin n → ℝ} (hy : y ∈ B) :
    tubeSliceIntegral p F y ≤ tubeHardyNorm p B F ^ p := by
  have hfin_y : tubeHardyLIntegral p F y < ⊤ :=
    (tubeHardyLIntegral_le_tubeHardyNormPow F hy).trans_lt hF.2
  rw [tubeHardyNorm_rpow_eq_toReal hp, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hF.2.ne,
    ← tubeHardyLIntegral_eq_ofReal_tubeSliceIntegral hp hF.1.continuousOn hy hfin_y]
  exact tubeHardyLIntegral_le_tubeHardyNormPow F hy

/-- Uniform-bound characterization of `IsTubeHardy p B F` for `0 < p`. -/
theorem isTubeHardy_iff_exists_bound {p : ℝ} (hp : 0 < p) {B : Set (Fin n → ℝ)}
    {F : (Fin n → ℂ) → ℂ} :
    IsTubeHardy p B F ↔
      DifferentiableOn ℂ F (imagTubeDomain B) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ B,
          Integrable (fun x : Fin n → ℝ ↦ ‖tubeSlice F y x‖ ^ p) ∧
            tubeSliceIntegral p F y ≤ M := by
  constructor
  · intro hF
    refine ⟨hF.1, tubeHardyNorm p B F ^ p, Real.rpow_nonneg (tubeHardyNorm_nonneg _ _ _) _,
      fun y hy ↦ ⟨integrable_tubeSlice_norm_rpow hp hF.1.continuousOn hy
        ((tubeHardyLIntegral_le_tubeHardyNormPow F hy).trans_lt hF.2),
        tubeSliceIntegral_le_tubeHardyNorm_rpow hp hF hy⟩⟩
  · rintro ⟨hdiff, M, hM, hbound⟩
    refine ⟨hdiff, lt_of_le_of_lt (iSup₂_le fun y hy ↦ ?_) (ENNReal.ofReal_lt_top (r := M))⟩
    obtain ⟨hint, hle⟩ := hbound y hy
    calc
      tubeHardyLIntegral p F y
          = ∫⁻ x, ENNReal.ofReal (‖tubeSlice F y x‖ ^ p) :=
            lintegral_congr fun x ↦ by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
      _ = ENNReal.ofReal (tubeSliceIntegral p F y) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hle

/-! #### Basic Scaling, Addition, Shift, and Reflection Closure -/

theorem tubeHardyLIntegral_zero {p : ℝ} (hp : 0 < p) (y : Fin n → ℝ) :
    tubeHardyLIntegral p (0 : (Fin n → ℂ) → ℂ) y = 0 := by
  simp [tubeHardyLIntegral, ENNReal.zero_rpow_of_pos hp]

theorem tubeHardyNormPow_zero {p : ℝ} (hp : 0 < p) (B : Set (Fin n → ℝ)) :
    tubeHardyNormPow p B (0 : (Fin n → ℂ) → ℂ) = 0 := by
  simp [tubeHardyNormPow, tubeHardyLIntegral_zero hp]

theorem tubeHardyNorm_zero {p : ℝ} (hp : 0 < p) (B : Set (Fin n → ℝ)) :
    tubeHardyNorm p B (0 : (Fin n → ℂ) → ℂ) = 0 := by
  simp [tubeHardyNorm, tubeHardyNormPow_zero hp, Real.zero_rpow (inv_pos.mpr hp).ne']

theorem isTubeHardy_zero {p : ℝ} (hp : 0 < p) (B : Set (Fin n → ℝ)) :
    IsTubeHardy p B (0 : (Fin n → ℂ) → ℂ) :=
  ⟨differentiableOn_const 0, by rw [tubeHardyNormPow_zero hp]; exact ENNReal.coe_lt_top⟩

theorem tubeHardyLIntegral_neg (p : ℝ) (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) :
    tubeHardyLIntegral p (fun z ↦ -F z) y = tubeHardyLIntegral p F y := by
  simp [tubeHardyLIntegral]

theorem tubeHardyNormPow_neg (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p B (fun z ↦ -F z) = tubeHardyNormPow p B F := by
  simp [tubeHardyNormPow, tubeHardyLIntegral_neg]

theorem tubeHardyNorm_neg (p : ℝ) (B : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNorm p B (fun z ↦ -F z) = tubeHardyNorm p B F := by
  simp [tubeHardyNorm, tubeHardyNormPow_neg]

theorem IsTubeHardy.neg {p : ℝ} {B : Set (Fin n → ℝ)} {F : (Fin n → ℂ) → ℂ}
    (hF : IsTubeHardy p B F) : IsTubeHardy p B (fun z ↦ -F z) := by
  have hfin := hF.2
  exact ⟨hF.1.neg, by rwa [tubeHardyNormPow_neg]⟩

theorem tubeHardyLIntegral_const_smul {p : ℝ} (hp : 0 ≤ p) (c : ℂ) (F : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℝ) :
    tubeHardyLIntegral p (fun z ↦ c * F z) y = ‖c‖ₑ ^ p * tubeHardyLIntegral p F y := by
  simp only [tubeHardyLIntegral, tubeSlice_apply, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp]
  exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp eNorm_ne_top).ne

theorem tubeHardyNormPow_const_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (B : Set (Fin n → ℝ))
    (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p B (fun z ↦ c * F z) = ‖c‖ₑ ^ p * tubeHardyNormPow p B F := by
  rcases B.eq_empty_or_nonempty with rfl | _
  · simp [tubeHardyNormPow]
  · simp only [tubeHardyNormPow, tubeHardyLIntegral_const_smul hp.le]
    rw [ENNReal.mul_iSup]
    congr 1; funext y
    by_cases hy : y ∈ B
    · simp [hy]
    · simp [hy]

theorem tubeHardyNorm_const_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (B : Set (Fin n → ℝ))
    (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNorm p B (fun z ↦ c * F z) = ‖c‖ * tubeHardyNorm p B F := by
  by_cases htop : tubeHardyNormPow p B F = ⊤
  · by_cases hc : c = 0
    · subst hc
      have h0 : (fun z : Fin n → ℂ ↦ (0 : ℂ) * F z) = 0 := funext fun z ↦ zero_mul (F z)
      rw [h0, tubeHardyNorm_zero hp, norm_zero, zero_mul]
    · have hcpos : 0 < ‖c‖ₑ ^ p := ENNReal.rpow_pos (eNorm_pos.mpr hc) eNorm_ne_top
      have htop' : tubeHardyNormPow p B (fun z ↦ c * F z) = ⊤ := by
        rw [tubeHardyNormPow_const_smul hp, htop, ENNReal.mul_top hcpos.ne']
      simp [tubeHardyNorm, htop, htop', Real.zero_rpow (inv_pos.mpr hp).ne']
  · rw [tubeHardyNorm, tubeHardyNormPow_const_smul hp, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ← ofReal_norm, ENNReal.toReal_ofReal (_root_.norm_nonneg c),
      Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg c) p) ENNReal.toReal_nonneg,
      ← Real.rpow_mul (_root_.norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
    rfl

theorem IsTubeHardy.smul {p : ℝ} (hp : 0 < p) (c : ℂ) {B : Set (Fin n → ℝ)}
    {F : (Fin n → ℂ) → ℂ} (hF : IsTubeHardy p B F) :
    IsTubeHardy p B (fun z ↦ c * F z) := by
  refine ⟨(differentiableOn_const c).mul hF.1, ?_⟩
  rw [tubeHardyNormPow_const_smul hp]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le eNorm_ne_top) hF.2

private theorem ennreal_rpow_add_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (a b : ℝ≥0∞) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [ENNReal.top_rpow_of_pos hp0]
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp [ENNReal.top_rpow_of_pos hp0]
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  rw [← ENNReal.coe_add, ← ENNReal.coe_rpow_of_nonneg _ hp0.le,
    ← ENNReal.coe_rpow_of_nonneg _ hp0.le, ← ENNReal.coe_rpow_of_nonneg _ hp0.le,
    ← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact NNReal.rpow_add_le_add_rpow a b hp0.le hp1

private theorem ennreal_rpow_add_le_of_one_le {p : ℝ} (hp1 : 1 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [ENNReal.top_rpow_of_pos hp0,
      ENNReal.mul_top (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne']
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp [ENNReal.top_rpow_of_pos hp0,
      ENNReal.mul_top (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne']
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  rw [← ENNReal.coe_add, ← ENNReal.coe_rpow_of_nonneg _ hp0.le,
    ← ENNReal.coe_rpow_of_nonneg _ hp0.le, ← ENNReal.coe_rpow_of_nonneg _ hp0.le,
    ← ENNReal.coe_add, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr hp1),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact NNReal.rpow_add_le_mul_rpow_add_rpow a b hp1

theorem tubeHardyLIntegral_add_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {F : (Fin n → ℂ) → ℂ} {y : Fin n → ℝ} (hF : AEStronglyMeasurable (tubeSlice F y) volume)
    (G : (Fin n → ℂ) → ℂ) :
    tubeHardyLIntegral p (fun z ↦ F z + G z) y ≤
      tubeHardyLIntegral p F y + tubeHardyLIntegral p G y := by
  have hm : AEMeasurable (fun x : Fin n → ℝ ↦ ‖F (tubePoint x y)‖ₑ ^ p) volume :=
    hF.eNorm.pow_const p
  simp only [tubeHardyLIntegral_def, tubeSlice_apply]
  calc
    ∫⁻ x, ‖F (tubePoint x y) + G (tubePoint x y)‖ₑ ^ p
        ≤ ∫⁻ x, (‖F (tubePoint x y)‖ₑ + ‖G (tubePoint x y)‖ₑ) ^ p :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le
    _ ≤ ∫⁻ x, (‖F (tubePoint x y)‖ₑ ^ p + ‖G (tubePoint x y)‖ₑ ^ p) :=
          lintegral_mono fun x ↦ ennreal_rpow_add_le_of_le_one hp0 hp1 _ _
    _ = tubeHardyLIntegral p F y + tubeHardyLIntegral p G y := lintegral_add_left' hm _

theorem tubeHardyLIntegral_add_le_of_one_le {p : ℝ} (hp1 : 1 ≤ p)
    {F : (Fin n → ℂ) → ℂ} {y : Fin n → ℝ} (hF : AEStronglyMeasurable (tubeSlice F y) volume)
    (G : (Fin n → ℂ) → ℂ) :
    tubeHardyLIntegral p (fun z ↦ F z + G z) y ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (tubeHardyLIntegral p F y + tubeHardyLIntegral p G y) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hm : AEMeasurable (fun x : Fin n → ℝ ↦ ‖F (tubePoint x y)‖ₑ ^ p) volume :=
    hF.eNorm.pow_const p
  simp only [tubeHardyLIntegral_def, tubeSlice_apply]
  calc
    ∫⁻ x, ‖F (tubePoint x y) + G (tubePoint x y)‖ₑ ^ p
        ≤ ∫⁻ x, (‖F (tubePoint x y)‖ₑ + ‖G (tubePoint x y)‖ₑ) ^ p :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ (p - 1) * (‖F (tubePoint x y)‖ₑ ^ p + ‖G (tubePoint x y)‖ₑ ^ p) :=
          lintegral_mono fun x ↦ ennreal_rpow_add_le_of_one_le hp1 _ _
    _ = (2 : ℝ≥0∞) ^ (p - 1) * (tubeHardyLIntegral p F y + tubeHardyLIntegral p G y) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp1)
            ENNReal.ofNat_ne_top).ne, lintegral_add_left' hm _]
          rfl

theorem tubeHardyNormPow_add_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (B : Set (Fin n → ℝ)) {F : (Fin n → ℂ) → ℂ}
    (hF : ∀ y ∈ B, AEStronglyMeasurable (tubeSlice F y) volume) (G : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p B (fun z ↦ F z + G z) ≤
      tubeHardyNormPow p B F + tubeHardyNormPow p B G :=
  iSup₂_le fun y hy ↦ (tubeHardyLIntegral_add_le_of_le_one hp0 hp1 (hF y hy) G).trans
    (add_le_add (tubeHardyLIntegral_le_tubeHardyNormPow F hy)
      (tubeHardyLIntegral_le_tubeHardyNormPow G hy))

theorem tubeHardyNormPow_add_le_of_one_le {p : ℝ} (hp1 : 1 ≤ p)
    (B : Set (Fin n → ℝ)) {F : (Fin n → ℂ) → ℂ}
    (hF : ∀ y ∈ B, AEStronglyMeasurable (tubeSlice F y) volume) (G : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p B (fun z ↦ F z + G z) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (tubeHardyNormPow p B F + tubeHardyNormPow p B G) :=
  iSup₂_le fun y hy ↦ (tubeHardyLIntegral_add_le_of_one_le hp1 (hF y hy) G).trans <|
    mul_le_mul_right (add_le_add (tubeHardyLIntegral_le_tubeHardyNormPow F hy)
      (tubeHardyLIntegral_le_tubeHardyNormPow G hy)) _

theorem IsTubeHardy.aestronglyMeasurable_tubeSlice {p : ℝ} {B : Set (Fin n → ℝ)}
    {F : (Fin n → ℂ) → ℂ} (hF : IsTubeHardy p B F) {y : Fin n → ℝ} (hy : y ∈ B) :
    AEStronglyMeasurable (tubeSlice F y) volume :=
  (hF.1.continuousOn.comp_continuous (continuous_tubePoint_left y) fun _ ↦
    mem_imagTubeDomain_tubePoint_iff.mpr hy).aestronglyMeasurable

theorem IsTubeHardy.add {p : ℝ} (hp : 0 < p) {B : Set (Fin n → ℝ)} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsTubeHardy p B F) (hG : IsTubeHardy p B G) :
    IsTubeHardy p B (fun z ↦ F z + G z) := by
  refine ⟨hF.1.add hG.1, ?_⟩
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (tubeHardyNormPow_add_le_of_le_one hp hp1 B
      (fun _ hy ↦ hF.aestronglyMeasurable_tubeSlice hy) G).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hF.2, hG.2⟩)
  · exact (tubeHardyNormPow_add_le_of_one_le hp1.le B
      (fun _ hy ↦ hF.aestronglyMeasurable_tubeSlice hy) G).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp1.le)
        ENNReal.ofNat_ne_top) (ENNReal.add_lt_top.mpr ⟨hF.2, hG.2⟩))

theorem IsTubeHardy.sub {p : ℝ} (hp : 0 < p) {B : Set (Fin n → ℝ)} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsTubeHardy p B F) (hG : IsTubeHardy p B G) :
    IsTubeHardy p B (fun z ↦ F z - G z) := by
  simpa only [sub_eq_add_neg] using hF.add hp hG.neg

/-- Vertical shift closure for `tubeHardyLIntegral`. -/
@[simp]
theorem tubeHardyLIntegral_shift (p : ℝ) (F : (Fin n → ℂ) → ℂ) (y δ : Fin n → ℝ) :
    tubeHardyLIntegral p (fun z ↦ F (z + fun i ↦ (δ i : ℂ) * Complex.I)) y =
      tubeHardyLIntegral p F (y + δ) := by
  simp only [tubeHardyLIntegral_def, tubeSlice_apply, tubePoint_add_imag]

/-- Vertical shift monotonicity for `tubeHardyNormPow` when `∀ y ∈ B, y + δ ∈ B`. -/
theorem tubeHardyNormPow_shift_le {p : ℝ} {B : Set (Fin n → ℝ)} {δ : Fin n → ℝ}
    (hδ : ∀ y ∈ B, y + δ ∈ B) (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p B (fun z ↦ F (z + fun i ↦ (δ i : ℂ) * Complex.I)) ≤
      tubeHardyNormPow p B F :=
  iSup₂_le fun y hy ↦ by
    rw [tubeHardyLIntegral_shift]
    exact tubeHardyLIntegral_le_tubeHardyNormPow F (hδ y hy)

/-- Vertical shift closure for `IsTubeHardy` when `∀ y ∈ B, y + δ ∈ B`. -/
theorem IsTubeHardy.shift {p : ℝ} {B : Set (Fin n → ℝ)} {δ : Fin n → ℝ}
    (hδ : ∀ y ∈ B, y + δ ∈ B) {F : (Fin n → ℂ) → ℂ} (hF : IsTubeHardy p B F) :
    IsTubeHardy p B (fun z ↦ F (z + fun i ↦ (δ i : ℂ) * Complex.I)) := by
  refine ⟨hF.1.comp (differentiable_id.add (differentiable_const _)).differentiableOn
    fun z hz ↦ ?_, (tubeHardyNormPow_shift_le hδ F).trans_lt hF.2⟩
  rw [mem_imagTubeDomain_iff] at hz ⊢
  have him : (fun i ↦ ((z + fun j ↦ (δ j : ℂ) * Complex.I) i).im) =
      (fun i ↦ (z i).im) + δ := by
    ext i; simp
  rw [him]
  exact hδ _ hz

/-- Octant reflection invariance of `tubeHardyLIntegral`. -/
theorem tubeHardyLIntegral_comp_octantReflect (p : ℝ) (σ : Fin n → Bool)
    (F : (Fin n → ℂ) → ℂ) (y : Fin n → ℝ) :
    tubeHardyLIntegral p (fun z ↦ F (octantReflect σ z)) y =
      tubeHardyLIntegral p F (fun i ↦ octantSign (σ i) * y i) := by
  simp only [tubeHardyLIntegral_def, tubeSlice_apply, octantReflect_tubePoint]
  have h := (measurePreserving_octantRealReflect σ).lintegral_comp_emb
    (octantRealReflectEquiv σ).measurableEmbedding
    (fun x ↦ ‖F (tubePoint x (fun i ↦ octantSign (σ i) * y i))‖ₑ ^ p)
  simpa [octantRealReflectEquiv] using h

/-- Octant reflection invariance of `tubeHardyNormPow`. -/
theorem tubeHardyNormPow_comp_octantReflect (p : ℝ) (σ : Fin n → Bool)
    (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNormPow p (octantCone σ) (fun z ↦ F (octantReflect σ z)) =
      tubeHardyNormPow p (firstOctant n) F := by
  apply le_antisymm
  · refine iSup₂_le fun y hy ↦ ?_
    rw [tubeHardyLIntegral_comp_octantReflect]
    exact tubeHardyLIntegral_le_tubeHardyNormPow F (by simpa [firstOctant, octantCone] using hy)
  · refine iSup₂_le fun y hy ↦ ?_
    have hy' : (fun i ↦ octantSign (σ i) * y i) ∈ octantCone σ := by
      intro i
      rw [← mul_assoc, ← sq, octantSign_sq, one_mul]
      exact (mem_firstOctant_iff.mp hy) i
    have heq : (fun i ↦ octantSign (σ i) * (octantSign (σ i) * y i)) = y := funext fun i ↦ by
      rw [← mul_assoc, ← sq, octantSign_sq, one_mul]
    calc
      tubeHardyLIntegral p F y = tubeHardyLIntegral p F
          (fun i ↦ octantSign (σ i) * (octantSign (σ i) * y i)) := by rw [heq]
      _ = tubeHardyLIntegral p (fun z ↦ F (octantReflect σ z))
          (fun i ↦ octantSign (σ i) * y i) :=
          (tubeHardyLIntegral_comp_octantReflect p σ F _).symm
      _ ≤ tubeHardyNormPow p (octantCone σ) (fun z ↦ F (octantReflect σ z)) :=
          tubeHardyLIntegral_le_tubeHardyNormPow _ hy'

/-- Octant reflection invariance of `tubeHardyNorm`. -/
theorem tubeHardyNorm_comp_octantReflect (p : ℝ) (σ : Fin n → Bool)
    (F : (Fin n → ℂ) → ℂ) :
    tubeHardyNorm p (octantCone σ) (fun z ↦ F (octantReflect σ z)) =
      tubeHardyNorm p (firstOctant n) F := by
  simp only [tubeHardyNorm_def, tubeHardyNormPow_comp_octantReflect]

/-- Octant reflection equivalence for `IsTubeHardy`. -/
theorem isTubeHardy_comp_octantReflect_iff {p : ℝ} (σ : Fin n → Bool)
    (F : (Fin n → ℂ) → ℂ) :
    IsTubeHardy p (octantCone σ) (fun z ↦ F (octantReflect σ z)) ↔
      IsTubeHardy p (firstOctant n) F := by
  simp only [isTubeHardy_iff, tubeHardyNormPow_comp_octantReflect]
  constructor
  · rintro ⟨hdiff, hfin⟩
    refine ⟨?_, hfin⟩
    refine (hdiff.comp (differentiable_octantReflect σ).differentiableOn fun w hw ↦ ?_).congr
      fun w _ ↦ by simp
    rw [mem_imagTubeDomain_iff] at hw ⊢
    intro i
    have hwi := (mem_firstOctant_iff.mp hw) i
    simpa [octantReflect, ← mul_assoc, ← sq, octantSign_sq] using hwi
  · rintro ⟨hdiff, hfin⟩
    exact ⟨hdiff.comp (differentiable_octantReflect σ).differentiableOn fun z hz ↦
      (octantReflect_mem_imagTubeDomain_firstOctant_iff σ z).mpr hz, hfin⟩

end IsTubeHardy

end Complex
