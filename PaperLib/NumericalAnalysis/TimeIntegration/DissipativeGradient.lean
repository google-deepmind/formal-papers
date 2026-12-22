/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Discrete Gradients for Dissipative and Conservative Flows

Structure-preserving discrete gradient calculus on real inner product spaces `H` and
`EuclideanSpace ℝ (Fin d)` for dissipative ($\dot{x} = B(x) \nabla E(x)$ with $B \le 0$) and
conservative ($\langle \nabla I(x), B(x) \nabla E(x) \rangle = 0$) systems:

1. `NumericalAnalysis.IsDiscreteGrad` and `NumericalAnalysis.IsConsistentDiscreteGrad` factored
   onto `PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad` and
   `PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad`.
2. Average Vector Field (`NumericalAnalysis.avgVectorField`), Gonzalez midpoint
   (`NumericalAnalysis.gonzalezDiscreteGradient`), and Itoh–Abe coordinate
   (`NumericalAnalysis.itohAbeDiscreteGradient`) discrete gradients factored onto
   `PaperLib.NumericalAnalysis.avfChord`,
   `PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad`, and
   `PaperLib.NumericalAnalysis.euclidItohAbeDiscreteGrad`.
3. Continuous dissipative flow monotonicity and invariant conservation, discrete step predicate
   `NumericalAnalysis.IsDiscreteGradStep`, divided-difference equivalences, single-step and
   multi-step energy dissipation and invariant conservation, plus positive and sharpness witnesses.

## References

* Jingwei Hu, Samuel Q. Van Fleet, Andy T. S. Wan, *Fully discrete energy-dissipative and
  conservative discrete gradient particle methods for a class of continuity equations*,
  arXiv:2407.00533 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Gradient Topology

namespace NumericalAnalysis

/-! ### Discrete Gradient Definitions, Algebraic Closure, and 1D Uniqueness -/

section DiscreteGradDefs

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map `g : H → H → H` is a *discrete gradient* of `E : H → ℝ` if it satisfies the discrete
chain rule `⟪g y x, y - x⟫_ℝ = E y - E x` for every pair of states `y, x : H`. -/
def IsDiscreteGrad (E : H → ℝ) (g : H → H → H) : Prop :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad E (fun x y ↦ g y x)

lemma isDiscreteGrad_def (E : H → ℝ) (g : H → H → H) :
    IsDiscreteGrad E g = ∀ y x : H, ⟪g y x, y - x⟫_ℝ = E y - E x := by
  dsimp only [IsDiscreteGrad, PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad]
  rw [forall_comm]

@[grind =] lemma isDiscreteGrad_iff {E : H → ℝ} {g : H → H → H} :
    IsDiscreteGrad E g ↔ ∀ y x : H, ⟪g y x, y - x⟫_ℝ = E y - E x := by
  rw [isDiscreteGrad_def]

/-- Applying a discrete gradient to the increment `y - x` recovers `E y - E x`. -/
lemma IsDiscreteGrad.inner_sub {E : H → ℝ} {g : H → H → H}
    (hg : IsDiscreteGrad E g) (y x : H) : ⟪g y x, y - x⟫_ℝ = E y - E x := hg x y

/-- The zero map is a discrete gradient of every constant functional. -/
theorem isDiscreteGrad_const (c : ℝ) :
    IsDiscreteGrad (fun _ : H ↦ c) (fun _ _ ↦ 0) :=
  PaperLib.NumericalAnalysis.isHilbertDiscreteGrad_const c

/-- Sum of discrete gradients is a discrete gradient of the sum of functionals. -/
theorem IsDiscreteGrad.add {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsDiscreteGrad E₁ g₁) (h₂ : IsDiscreteGrad E₂ g₂) :
    IsDiscreteGrad (fun z ↦ E₁ z + E₂ z) (fun y x ↦ g₁ y x + g₂ y x) :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad.add h₁ h₂

/-- Difference of discrete gradients is a discrete gradient of the difference of functionals. -/
theorem IsDiscreteGrad.sub {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsDiscreteGrad E₁ g₁) (h₂ : IsDiscreteGrad E₂ g₂) :
    IsDiscreteGrad (fun z ↦ E₁ z - E₂ z) (fun y x ↦ g₁ y x - g₂ y x) :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad.sub h₁ h₂

/-- Scalar multiple of a discrete gradient is a discrete gradient of the scaled functional. -/
theorem IsDiscreteGrad.smul (c : ℝ) {E : H → ℝ} {g : H → H → H} (h : IsDiscreteGrad E g) :
    IsDiscreteGrad (fun z ↦ c * E z) (fun y x ↦ c • g y x) :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad.smul c h

/-- Negation of a discrete gradient is a discrete gradient of the negated functional. -/
theorem IsDiscreteGrad.neg {E : H → ℝ} {g : H → H → H} (h : IsDiscreteGrad E g) :
    IsDiscreteGrad (fun z ↦ -E z) (fun y x ↦ -g y x) :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad.neg h

/-- Adding a constant on the left preserves any discrete gradient. -/
theorem IsDiscreteGrad.const_add (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsDiscreteGrad E g) : IsDiscreteGrad (fun z ↦ c + E z) g :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad.const_add c h

/-- Adding a constant on the right preserves any discrete gradient. -/
theorem IsDiscreteGrad.add_const (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsDiscreteGrad E g) : IsDiscreteGrad (fun z ↦ E z + c) g :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad.add_const c h

end DiscreteGradDefs

section Consistency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A discrete gradient `g` of `E` is *consistent* if `g x x = gradient E x` at every `x : H`. -/
@[expose] def IsConsistentDiscreteGrad (E : H → ℝ) (g : H → H → H) : Prop :=
  PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad E (fun x y ↦ g y x)

lemma isConsistentDiscreteGrad_def (E : H → ℝ) (g : H → H → H) :
    IsConsistentDiscreteGrad E g = ∀ x : H, g x x = gradient E x := rfl

@[grind =] lemma isConsistentDiscreteGrad_iff {E : H → ℝ} {g : H → H → H} :
    IsConsistentDiscreteGrad E g ↔ ∀ x : H, g x x = gradient E x := Iff.rfl

/-- Specialization of consistency at a point `x : H`. -/
lemma IsConsistentDiscreteGrad.apply {E : H → ℝ} {g : H → H → H}
    (hg : IsConsistentDiscreteGrad E g) (x : H) : g x x = gradient E x := hg x

/-- Any discrete gradient `g` of `E` continuous in its first argument at `x` yields
`HasGradientAt E (g x x) x`. -/
theorem hasGradientAt_of_isDiscreteGrad_continuousAt {E : H → ℝ} {g : H → H → H}
    (hg : IsDiscreteGrad E g) {x : H} (hcont : ContinuousAt (fun y ↦ g y x) x) :
    HasGradientAt E (g x x) x :=
  PaperLib.NumericalAnalysis.hasGradientAt_of_isHilbertDiscreteGrad_continuousAt hg hcont

/-- Continuity along the diagonal implies consistency of a discrete gradient. -/
theorem isConsistentDiscreteGrad_of_continuousAt {E : H → ℝ} {g : H → H → H}
    (hg : IsDiscreteGrad E g) (hcont : ∀ x : H, ContinuousAt (fun y ↦ g y x) x) :
    IsConsistentDiscreteGrad E g :=
  PaperLib.NumericalAnalysis.isHilbertConsistentDiscreteGrad_of_continuousAt hg hcont

/-- Constant functionals have the zero map as a consistent discrete gradient. -/
theorem isConsistentDiscreteGrad_const (c : ℝ) :
    IsConsistentDiscreteGrad (fun _ : H ↦ c) (fun _ _ ↦ 0) :=
  PaperLib.NumericalAnalysis.isHilbertConsistentDiscreteGrad_const c

/-- Consistency is preserved by pointwise addition at differentiable functionals. -/
theorem IsConsistentDiscreteGrad.add {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsConsistentDiscreteGrad E₁ g₁) (h₂ : IsConsistentDiscreteGrad E₂ g₂)
    (d₁ : Differentiable ℝ E₁) (d₂ : Differentiable ℝ E₂) :
    IsConsistentDiscreteGrad (fun z ↦ E₁ z + E₂ z) (fun y x ↦ g₁ y x + g₂ y x) :=
  PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad.add h₁ h₂ d₁ d₂

/-- Consistency is preserved by pointwise subtraction at differentiable functionals. -/
theorem IsConsistentDiscreteGrad.sub {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsConsistentDiscreteGrad E₁ g₁) (h₂ : IsConsistentDiscreteGrad E₂ g₂)
    (d₁ : Differentiable ℝ E₁) (d₂ : Differentiable ℝ E₂) :
    IsConsistentDiscreteGrad (fun z ↦ E₁ z - E₂ z) (fun y x ↦ g₁ y x - g₂ y x) :=
  PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad.sub h₁ h₂ d₁ d₂

/-- Consistency is preserved by scalar multiplication. -/
theorem IsConsistentDiscreteGrad.smul (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsConsistentDiscreteGrad E g) :
    IsConsistentDiscreteGrad (fun z ↦ c * E z) (fun y x ↦ c • g y x) :=
  PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad.smul c h

/-- Consistency is preserved by negation. -/
theorem IsConsistentDiscreteGrad.neg {E : H → ℝ} {g : H → H → H}
    (h : IsConsistentDiscreteGrad E g) :
    IsConsistentDiscreteGrad (fun z ↦ -E z) (fun y x ↦ -g y x) :=
  PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad.neg h

/-- Adding a constant on the left preserves consistency. -/
theorem IsConsistentDiscreteGrad.const_add (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsConsistentDiscreteGrad E g) : IsConsistentDiscreteGrad (fun z ↦ c + E z) g :=
  PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad.const_add c h

/-- Adding a constant on the right preserves consistency. -/
theorem IsConsistentDiscreteGrad.add_const (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsConsistentDiscreteGrad E g) : IsConsistentDiscreteGrad (fun z ↦ E z + c) g :=
  PaperLib.NumericalAnalysis.IsHilbertConsistentDiscreteGrad.add_const c h

end Consistency

section ScalarUniqueness

/-- **1D scalar uniqueness**: any discrete gradient `g` of `E : ℝ → ℝ` equals
`(E y - E x) / (y - x)` whenever `y ≠ x`. -/
theorem IsDiscreteGrad.real_eq_div {E : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsDiscreteGrad E g) {y x : ℝ} (hyx : y ≠ x) : g y x = (E y - E x) / (y - x) :=
  PaperLib.NumericalAnalysis.IsHilbertDiscreteGrad.real_eq_div hg hyx

/-- Characterization of discrete gradients on `ℝ`. -/
theorem isDiscreteGrad_real_iff {E : ℝ → ℝ} {g : ℝ → ℝ → ℝ} :
    IsDiscreteGrad E g ↔ ∀ y x : ℝ, y ≠ x → g y x = (E y - E x) / (y - x) := by
  rw [isDiscreteGrad_iff,
    show (∀ y x : ℝ, ⟪g y x, y - x⟫_ℝ = E y - E x) ↔ ∀ x y : ℝ, ⟪g y x, y - x⟫_ℝ = E y - E x from
      forall_comm]
  exact (PaperLib.NumericalAnalysis.isHilbertDiscreteGrad_real_iff
    (E := E) (dg := fun x y ↦ g y x)).trans forall_comm

/-- Off the diagonal `y ≠ x`, any two discrete gradients of `E : ℝ → ℝ` coincide. -/
theorem isDiscreteGrad_real_unique {E : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : IsDiscreteGrad E g₁) (h₂ : IsDiscreteGrad E g₂) {y x : ℝ} (hyx : y ≠ x) :
    g₁ y x = g₂ y x :=
  PaperLib.NumericalAnalysis.isHilbertDiscreteGrad_real_unique h₁ h₂ hyx

end ScalarUniqueness

/-! ### Average Vector Field (AVF) Discrete Gradient -/

section AverageVectorField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **Average Vector Field (AVF)** discrete gradient of `E : H → ℝ`, factored onto
`PaperLib.NumericalAnalysis.avfChord`. -/
@[expose] noncomputable def avgVectorField (E : H → ℝ) (y x : H) : H :=
  PaperLib.NumericalAnalysis.avfChord (gradient E) x y

lemma avgVectorField_def (E : H → ℝ) (y x : H) :
    avgVectorField E y x = ∫ t in (0 : ℝ)..1, gradient E (x + t • (y - x)) :=
  PaperLib.NumericalAnalysis.avfChord_eq_add_smul_sub (gradient E) x y

@[simp, grind =] lemma avgVectorField_self (E : H → ℝ) (x : H) :
    avgVectorField E x x = gradient E x :=
  PaperLib.NumericalAnalysis.avfChord_self (gradient E) x

/-- Symmetry of `avgVectorField` in its endpoints `y` and `x`. -/
theorem avgVectorField_symm (E : H → ℝ) (y x : H) :
    avgVectorField E y x = avgVectorField E x y :=
  PaperLib.NumericalAnalysis.avfChord_comm (gradient E) y x

/-- Pointwise discrete chain rule for `avgVectorField` along a differentiable segment `[x, y]`. -/
theorem inner_avgVectorField_sub {E : H → ℝ} {y x : H}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ E (x + t • (y - x)))
    (hcont : ContinuousOn (fun t : ℝ ↦ gradient E (x + t • (y - x))) (Set.Icc (0 : ℝ) 1)) :
    ⟪avgVectorField E y x, y - x⟫_ℝ = E y - E x :=
  PaperLib.NumericalAnalysis.inner_avfChord_gradient_sub hdiff hcont

/-- Local segment-differentiability version: `avgVectorField E` is a discrete gradient of `E`. -/
theorem isDiscreteGrad_avgVectorField_of_differentiableOn {E : H → ℝ}
    (hdiff : ∀ y x : H, ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ E (x + t • (y - x)))
    (hcont : ∀ y x : H,
      ContinuousOn (fun t : ℝ ↦ gradient E (x + t • (y - x))) (Set.Icc (0 : ℝ) 1)) :
    IsDiscreteGrad E (avgVectorField E) :=
  fun x y ↦ inner_avgVectorField_sub (hdiff y x) (hcont y x)

/-- Every `C¹` functional `E : H → ℝ` has `avgVectorField E` as a discrete gradient. -/
theorem isDiscreteGrad_avgVectorField {E : H → ℝ} (hE : ContDiff ℝ 1 E) :
    IsDiscreteGrad E (avgVectorField E) :=
  fun x y ↦ PaperLib.NumericalAnalysis.isHilbertDiscreteGrad_avfChord_gradient hE x y

/-- `avgVectorField E` is unconditionally consistent for every `E : H → ℝ`. -/
theorem isConsistentDiscreteGrad_avgVectorField (E : H → ℝ) :
    IsConsistentDiscreteGrad E (avgVectorField E) := fun x ↦ avgVectorField_self E x

/-- Gradient of an affine functional `z ↦ ⟪a, z⟫_ℝ + c`. -/
theorem gradient_inner_add_const (a : H) (c : ℝ) (z : H) :
    gradient (fun u : H ↦ ⟪a, u⟫_ℝ + c) z = a :=
  PaperLib.NumericalAnalysis.gradient_inner_add_const a c z

/-- `avgVectorField` evaluates to `a` on the affine functional `z ↦ ⟪a, z⟫_ℝ + c`. -/
theorem avgVectorField_affine (a : H) (c : ℝ) (y x : H) :
    avgVectorField (fun u : H ↦ ⟪a, u⟫_ℝ + c) y x = a :=
  PaperLib.NumericalAnalysis.avfChord_gradient_inner_add_const a c x y

/-- Gradient of a symmetric quadratic-affine functional
`z ↦ (1 / 2) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c`. -/
theorem gradient_quadratic_affine {M : H →L[ℝ] H} (hM : (M : H →ₗ[ℝ] H).IsSymmetric)
    (b : H) (c : ℝ) (z : H) :
    gradient (fun u : H ↦ (1 / 2 : ℝ) * ⟪u, M u⟫_ℝ + ⟪b, u⟫_ℝ + c) z = M z + b :=
  PaperLib.NumericalAnalysis.gradient_quadratic_affine hM b c z

/-- `avgVectorField` on `z ↦ (1 / 2) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c` equals the midpoint gradient. -/
theorem avgVectorField_quadratic_affine {M : H →L[ℝ] H} (hM : (M : H →ₗ[ℝ] H).IsSymmetric)
    (b : H) (c : ℝ) (y x : H) :
    avgVectorField (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c) y x =
      gradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c)
        ((1 / 2 : ℝ) • (x + y)) :=
  PaperLib.NumericalAnalysis.avfChord_gradient_quadratic_affine hM b c x y

/-- `avgVectorField` on `z ↦ (1 / 2) * ⟪z, M z⟫_ℝ` equals `M ((1 / 2) • (x + y))`. -/
theorem avgVectorField_quadratic {M : H →L[ℝ] H} (hM : (M : H →ₗ[ℝ] H).IsSymmetric) (y x : H) :
    avgVectorField (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ) y x = M ((1 / 2 : ℝ) • (x + y)) :=
  PaperLib.NumericalAnalysis.avfChord_gradient_quadratic hM x y

end AverageVectorField

/-! ### Gonzalez Midpoint Discrete Gradient -/

section Gonzalez

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **Gonzalez midpoint discrete gradient** of `E : H → ℝ`, factored onto
`PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad`. -/
@[expose] noncomputable def gonzalezDiscreteGradient (E : H → ℝ) (y x : H) : H :=
  PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad E x y

lemma gonzalezDiscreteGradient_def (E : H → ℝ) (y x : H) :
    gonzalezDiscreteGradient E y x =
      have := Classical.propDecidable (y = x)
      if y = x then gradient E x
      else
        let gm := gradient E ((1 / 2 : ℝ) • (x + y))
        gm + ((E y - E x - ⟪gm, y - x⟫_ℝ) / ‖y - x‖ ^ 2) • (y - x) := by
  classical
  by_cases hyx : y = x
  · subst hyx
    simp [gonzalezDiscreteGradient, PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad_self]
  · simp [hyx, gonzalezDiscreteGradient, PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad_def]

@[simp, grind =] lemma gonzalezDiscreteGradient_self (E : H → ℝ) (x : H) :
    gonzalezDiscreteGradient E x x = gradient E x :=
  PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad_self E x

lemma gonzalezDiscreteGradient_of_ne (E : H → ℝ) {y x : H} (_hyx : y ≠ x) :
    gonzalezDiscreteGradient E y x =
      let gm := gradient E ((1 / 2 : ℝ) • (x + y))
      gm + ((E y - E x - ⟪gm, y - x⟫_ℝ) / ‖y - x‖ ^ 2) • (y - x) :=
  PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad_def E x y

/-- `gonzalezDiscreteGradient E` is unconditionally a discrete gradient for every `E : H → ℝ`. -/
theorem isDiscreteGrad_gonzalezDiscreteGradient (E : H → ℝ) :
    IsDiscreteGrad E (gonzalezDiscreteGradient E) :=
  fun x y ↦ PaperLib.NumericalAnalysis.inner_hilbertGonzalezDiscreteGrad_sub E x y

/-- `gonzalezDiscreteGradient E` is unconditionally consistent for every `E : H → ℝ`. -/
theorem isConsistentDiscreteGrad_gonzalezDiscreteGradient (E : H → ℝ) :
    IsConsistentDiscreteGrad E (gonzalezDiscreteGradient E) :=
  fun x ↦ gonzalezDiscreteGradient_self E x

/-- On a symmetric quadratic-affine functional, `gonzalezDiscreteGradient` equals the midpoint
gradient. -/
theorem gonzalezDiscreteGradient_quadratic_affine {M : H →L[ℝ] H}
    (hM : (M : H →ₗ[ℝ] H).IsSymmetric) (b : H) (c : ℝ) (y x : H) :
    gonzalezDiscreteGradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c) y x =
      gradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c)
        ((1 / 2 : ℝ) • (x + y)) :=
  PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad_quadratic_affine hM b c x y

end Gonzalez

/-! ### Itoh–Abe Coordinate Discrete Gradient -/

section ItohAbe

/-- Progressive state vector just before updating coordinate `i : Fin d`, backed by
`coordHybrid`. -/
@[expose] def itohAbeBefore {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (coordHybrid x.ofLp y.ofLp i.val)

lemma itohAbeBefore_def {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    itohAbeBefore y x i = WithLp.toLp 2 fun j ↦ if j < i then y j else x j := rfl

@[simp, grind =] lemma itohAbeBefore_apply {d : ℕ} (y x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : itohAbeBefore y x i j = if j < i then y j else x j := rfl

@[simp, grind =] lemma itohAbeBefore_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    itohAbeBefore x x i = x := by ext j; simp [itohAbeBefore_apply]

/-- Progressive state vector just after updating coordinate `i : Fin d`, backed by
`coordHybrid`. -/
@[expose] def itohAbeAfter {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (coordHybrid x.ofLp y.ofLp (i.val + 1))

lemma itohAbeAfter_def {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    itohAbeAfter y x i = WithLp.toLp 2 fun j ↦ if j ≤ i then y j else x j := by
  ext j; simp only [itohAbeAfter, coordHybrid, Nat.lt_succ_iff, Fin.le_def]

@[simp, grind =] lemma itohAbeAfter_apply {d : ℕ} (y x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : itohAbeAfter y x i j = if j ≤ i then y j else x j := by
  rw [itohAbeAfter_def]

@[simp, grind =] lemma itohAbeAfter_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    itohAbeAfter x x i = x := by ext j; simp [itohAbeAfter_apply]

lemma itohAbeAfter_eq_before_of_eq {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) {i : Fin d}
    (hi : y i = x i) : itohAbeAfter y x i = itohAbeBefore y x i := by
  ext j; simp only [itohAbeAfter_apply, itohAbeBefore_apply]
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [hlt, hlt.le]
  · simp [hi]
  · simp [not_le_of_gt hgt, not_lt_of_gt hgt]

/-- The **Itoh–Abe coordinate discrete gradient** on `EuclideanSpace ℝ (Fin d)`, factored onto
`PaperLib.NumericalAnalysis.euclidItohAbeDiscreteGrad`. -/
@[expose] noncomputable def itohAbeDiscreteGradient {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (y x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  PaperLib.NumericalAnalysis.euclidItohAbeDiscreteGrad E x y

lemma itohAbeDiscreteGradient_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (y x : EuclideanSpace ℝ (Fin d)) :
    itohAbeDiscreteGradient E y x =
      WithLp.toLp 2 fun i ↦
        have := Classical.propDecidable (y i = x i)
        if y i = x i then gradient E (itohAbeBefore y x i) i
        else (E (itohAbeAfter y x i) - E (itohAbeBefore y x i)) / (y i - x i) := by
  classical
  ext i
  change _ = if y i = x i then gradient E (itohAbeBefore y x i) i else _
  split_ifs with hi
  · simp only [itohAbeDiscreteGradient, PaperLib.NumericalAnalysis.euclidItohAbeDiscreteGrad]
    change coordDiscreteGradient (E ∘ WithLp.toLp 2) x.ofLp y.ofLp i = _
    rw [coordDiscreteGradient_apply_of_eq _ (by simpa using hi)]
    have hgrad := PaperLib.NumericalAnalysis.euclid_gradient_comp_ofLp
      (E ∘ WithLp.toLp 2) (coordHybrid x.ofLp y.ofLp i.val)
    have hE : (fun u : EuclideanSpace ℝ (Fin d) ↦ (E ∘ WithLp.toLp 2) u.ofLp) = E := by
      ext u; rfl
    rw [hE] at hgrad
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hgrad.symm
  · simp only [itohAbeDiscreteGradient, PaperLib.NumericalAnalysis.euclidItohAbeDiscreteGrad]
    change coordDiscreteGradient (E ∘ WithLp.toLp 2) x.ofLp y.ofLp i = _
    rw [coordDiscreteGradient_apply_of_ne _ (by simpa using hi)]
    rfl

@[simp, grind =] lemma itohAbeDiscreteGradient_apply {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (y x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    itohAbeDiscreteGradient E y x i =
      have := Classical.propDecidable (y i = x i)
      if y i = x i then gradient E (itohAbeBefore y x i) i
      else (E (itohAbeAfter y x i) - E (itohAbeBefore y x i)) / (y i - x i) := by
  rw [itohAbeDiscreteGradient_def]

lemma itohAbeDiscreteGradient_apply_of_eq {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    {y x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hi : y i = x i) :
    itohAbeDiscreteGradient E y x i = gradient E (itohAbeBefore y x i) i := by
  classical
  rw [itohAbeDiscreteGradient_apply]; simp [hi]

lemma itohAbeDiscreteGradient_apply_of_ne {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    {y x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hi : y i ≠ x i) :
    itohAbeDiscreteGradient E y x i =
      (E (itohAbeAfter y x i) - E (itohAbeBefore y x i)) / (y i - x i) := by
  classical
  rw [itohAbeDiscreteGradient_apply]; simp [hi]

@[simp, grind =] lemma itohAbeDiscreteGradient_self {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    itohAbeDiscreteGradient E x x = gradient E x := by
  ext i; rw [itohAbeDiscreteGradient_apply_of_eq E rfl, itohAbeBefore_self]

/-- `itohAbeDiscreteGradient E` is unconditionally a discrete gradient on
`EuclideanSpace ℝ (Fin d)` by telescoping along coordinates. -/
theorem isDiscreteGrad_itohAbeDiscreteGradient {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDiscreteGrad E (itohAbeDiscreteGradient E) :=
  fun x y ↦ PaperLib.NumericalAnalysis.isHilbertDiscreteGrad_euclidItohAbeDiscreteGrad E x y

/-- `itohAbeDiscreteGradient E` is unconditionally consistent on `EuclideanSpace ℝ (Fin d)`. -/
theorem isConsistentDiscreteGrad_itohAbeDiscreteGradient {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConsistentDiscreteGrad E (itohAbeDiscreteGradient E) :=
  fun x ↦ itohAbeDiscreteGradient_self E x

/-- Gradient of a diagonal quadratic-affine functional on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_diag_quadratic_affine {d : ℕ} (a b : Fin d → ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u : EuclideanSpace ℝ (Fin d) ↦
        (∑ j : Fin d, ((1 / 2 : ℝ) * a j * u j ^ 2 + b j * u j)) + c) z =
      WithLp.toLp 2 fun i ↦ a i * z i + b i :=
  PaperLib.NumericalAnalysis.gradient_diag_quadratic_affine a b c z

/-- On a diagonal quadratic-affine functional
`E(z) = ∑ j, ((1 / 2) * a j * z j ^ 2 + b j * z j) + c`, `itohAbeDiscreteGradient` coincides with
the midpoint gradient `gradient E ((1 / 2) • (x + y))`. -/
theorem itohAbeDiscreteGradient_diag_quadratic_affine {d : ℕ} (a b : Fin d → ℝ) (c : ℝ)
    (y x : EuclideanSpace ℝ (Fin d)) :
    itohAbeDiscreteGradient (fun z : EuclideanSpace ℝ (Fin d) ↦
        (∑ j : Fin d, ((1 / 2 : ℝ) * a j * z j ^ 2 + b j * z j)) + c) y x =
      gradient (fun z : EuclideanSpace ℝ (Fin d) ↦
        (∑ j : Fin d, ((1 / 2 : ℝ) * a j * z j ^ 2 + b j * z j)) + c)
        ((1 / 2 : ℝ) • (x + y)) :=
  PaperLib.NumericalAnalysis.euclidItohAbeDiscreteGrad_diag_quadratic_affine a b c x y

end ItohAbe

/-! ### Continuous Flows and Discrete Gradient Integration Schemes -/

section ContinuousFlows

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivWithinAt_comp_gradient {X : ℝ → H} {E : H → ℝ} {v : H}
    {s : Set ℝ} {t : ℝ} (hE : DifferentiableAt ℝ E (X t)) (hX : HasDerivAt X v t) :
    HasDerivWithinAt (E ∘ X) ⟪gradient E (X t), v⟫_ℝ s t := by
  have hcomp := ((hasGradientAt_iff_hasFDerivAt.mp hE.hasGradientAt).comp_hasDerivAt
    t hX).hasDerivWithinAt (s := s)
  simpa [InnerProductSpace.toDual_apply_apply] using hcomp

/-- **Dissipative continuous flow monotonicity**: if $X'(t) = B(X(t)) \nabla E(X(t))$ on $(a, b)$
with $B(X(t))$ negative semidefinite and $E \circ X$ continuous on $[a, b]$, then $E \circ X$ is
antitone on $[a, b]$. -/
theorem antitoneOn_of_dissipativeFlow {X : ℝ → H} {E : H → ℝ} {B : H → H →L[ℝ] H}
    {a b : ℝ} (hcont : ContinuousOn (E ∘ X) (Set.Icc a b))
    (hX : ∀ t ∈ Set.Ioo a b, HasDerivAt X (B (X t) (gradient E (X t))) t)
    (hE : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ E (X t))
    (hB : ∀ t ∈ Set.Ioo a b, ∀ u : H, ⟪u, B (X t) u⟫_ℝ ≤ 0) :
    AntitoneOn (E ∘ X) (Set.Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
    (fun t ht ↦ by
      rw [interior_Icc] at ht; exact hasDerivWithinAt_comp_gradient (hE t ht) (hX t ht))
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hB t ht (gradient E (X t)))

/-- **Dissipative flow endpoint energy inequality**: under `antitoneOn_of_dissipativeFlow` and
`a ≤ b`, $E(X(b)) \le E(X(a))$. -/
theorem energy_le_of_dissipativeFlow {X : ℝ → H} {E : H → ℝ} {B : H → H →L[ℝ] H}
    {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn (E ∘ X) (Set.Icc a b))
    (hX : ∀ t ∈ Set.Ioo a b, HasDerivAt X (B (X t) (gradient E (X t))) t)
    (hE : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ E (X t))
    (hB : ∀ t ∈ Set.Ioo a b, ∀ u : H, ⟪u, B (X t) u⟫_ℝ ≤ 0) : E (X b) ≤ E (X a) :=
  antitoneOn_of_dissipativeFlow hcont hX hE hB
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- **Conservative continuous flow invariant preservation**. -/
theorem invariant_eq_of_conservativeFlow {X : ℝ → H} {E I : H → ℝ} {B : H → H →L[ℝ] H}
    {a b : ℝ} (hcont : ContinuousOn (I ∘ X) (Set.Icc a b))
    (hX : ∀ t ∈ Set.Ioo a b, HasDerivAt X (B (X t) (gradient E (X t))) t)
    (hI : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ I (X t))
    (horth : ∀ t ∈ Set.Ioo a b, ⟪gradient I (X t), B (X t) (gradient E (X t))⟫_ℝ = 0) :
    ∀ t ∈ Set.Icc a b, I (X t) = I (X a) := by
  have hderiv : ∀ t ∈ interior (Set.Icc a b),
      HasDerivWithinAt (I ∘ X) ⟪gradient I (X t), B (X t) (gradient E (X t))⟫_ℝ
        (interior (Set.Icc a b)) t :=
    fun t ht ↦ by rw [interior_Icc] at ht; exact hasDerivWithinAt_comp_gradient (hI t ht) (hX t ht)
  have hanti : AntitoneOn (I ∘ X) (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hderiv fun t ht ↦ by
      rw [interior_Icc] at ht; rw [horth t ht]
  have hmono : MonotoneOn (I ∘ X) (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont hderiv fun t ht ↦ by
      rw [interior_Icc] at ht; rw [horth t ht]
  intro t ht; exact le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- **Skew-symmetric flow energy conservation**. -/
theorem energy_eq_of_conservativeFlow {X : ℝ → H} {E : H → ℝ} {B : H → H →L[ℝ] H}
    {a b : ℝ} (hcont : ContinuousOn (E ∘ X) (Set.Icc a b))
    (hX : ∀ t ∈ Set.Ioo a b, HasDerivAt X (B (X t) (gradient E (X t))) t)
    (hE : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ E (X t))
    (hskew : ∀ t ∈ Set.Ioo a b, ∀ u : H, ⟪u, B (X t) u⟫_ℝ = 0) :
    ∀ t ∈ Set.Icc a b, E (X t) = E (X a) :=
  invariant_eq_of_conservativeFlow hcont hX hE fun t ht ↦ hskew t ht (gradient E (X t))

end ContinuousFlows

section DiscreteSteps

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of a discrete gradient integrator: `x₁ - x₀ = Δt • B x₁ x₀ (g x₁ x₀)`. -/
@[expose] def IsDiscreteGradStep (B : H → H → H →L[ℝ] H) (g : H → H → H)
    (Δt : ℝ) (x₀ x₁ : H) : Prop :=
  x₁ - x₀ = Δt • B x₁ x₀ (g x₁ x₀)

lemma isDiscreteGradStep_def (B : H → H → H →L[ℝ] H) (g : H → H → H)
    (Δt : ℝ) (x₀ x₁ : H) :
    IsDiscreteGradStep B g Δt x₀ x₁ = (x₁ - x₀ = Δt • B x₁ x₀ (g x₁ x₀)) := rfl

@[simp, grind =] lemma isDiscreteGradStep_iff {B : H → H → H →L[ℝ] H}
    {g : H → H → H} {Δt : ℝ} {x₀ x₁ : H} :
    IsDiscreteGradStep B g Δt x₀ x₁ ↔ x₁ - x₀ = Δt • B x₁ x₀ (g x₁ x₀) := Iff.rfl

/-- Divided-difference equivalence for `IsDiscreteGradStep` when `Δt ≠ 0`. -/
theorem isDiscreteGradStep_iff_div {B : H → H → H →L[ℝ] H}
    {g : H → H → H} {Δt : ℝ} (hΔt : Δt ≠ 0) {x₀ x₁ : H} :
    IsDiscreteGradStep B g Δt x₀ x₁ ↔ Δt⁻¹ • (x₁ - x₀) = B x₁ x₀ (g x₁ x₀) := by
  rw [isDiscreteGradStep_iff]; constructor
  · intro h; rw [h, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
  · intro h; rw [← h, smul_smul, mul_inv_cancel₀ hΔt, one_smul]

/-- Exact single-step energy difference identity for `IsDiscreteGradStep`. -/
theorem energy_sub_of_isDiscreteGradStep {E : H → ℝ} {B : H → H → H →L[ℝ] H}
    {g : H → H → H} {Δt : ℝ} {x₀ x₁ : H} (hg : IsDiscreteGrad E g)
    (hstep : IsDiscreteGradStep B g Δt x₀ x₁) :
    E x₁ - E x₀ = Δt * ⟪g x₁ x₀, B x₁ x₀ (g x₁ x₀)⟫_ℝ := by
  rw [← hg.inner_sub x₁ x₀, hstep, real_inner_smul_right]

/-- **Discrete energy dissipation**: `E x₁ ≤ E x₀` when `0 ≤ Δt` and `B x₁ x₀ ≤ 0`. -/
theorem discrete_energy_le_of_isDiscreteGradStep {E : H → ℝ} {B : H → H → H →L[ℝ] H}
    {g : H → H → H} {Δt : ℝ} {x₀ x₁ : H} (hΔt : 0 ≤ Δt) (hg : IsDiscreteGrad E g)
    (hstep : IsDiscreteGradStep B g Δt x₀ x₁) (hB : ∀ u : H, ⟪u, B x₁ x₀ u⟫_ℝ ≤ 0) :
    E x₁ ≤ E x₀ := by
  have hdiff := energy_sub_of_isDiscreteGradStep hg hstep
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hΔt (hB (g x₁ x₀))
  linarith

/-- **Divided-difference discrete energy dissipation**. -/
theorem discrete_energy_le_of_div {E : H → ℝ} {B : H → H → H →L[ℝ] H}
    {g : H → H → H} {Δt : ℝ} {x₀ x₁ : H} (hΔt : 0 < Δt) (hg : IsDiscreteGrad E g)
    (hdiv : Δt⁻¹ • (x₁ - x₀) = B x₁ x₀ (g x₁ x₀)) (hB : ∀ u : H, ⟪u, B x₁ x₀ u⟫_ℝ ≤ 0) :
    E x₁ ≤ E x₀ :=
  discrete_energy_le_of_isDiscreteGradStep hΔt.le hg
    ((isDiscreteGradStep_iff_div hΔt.ne').mpr hdiv) hB

/-- **Discrete invariant conservation**: `I x₁ = I x₀` when `gI` is orthogonal to the flow. -/
theorem discrete_conserved_eq_of_isDiscreteGradStep {I : H → ℝ}
    {B : H → H → H →L[ℝ] H} {g gI : H → H → H} {Δt : ℝ} {x₀ x₁ : H}
    (hgI : IsDiscreteGrad I gI) (hstep : IsDiscreteGradStep B g Δt x₀ x₁)
    (horth : ⟪gI x₁ x₀, B x₁ x₀ (g x₁ x₀)⟫_ℝ = 0) : I x₁ = I x₀ := by
  have hdiff : I x₁ - I x₀ = 0 := by
    rw [← hgI.inner_sub x₁ x₀, hstep, real_inner_smul_right, horth, mul_zero]
  linarith

/-- **Divided-difference discrete invariant conservation**. -/
theorem discrete_conserved_eq_of_div {I : H → ℝ} {B : H → H → H →L[ℝ] H}
    {g gI : H → H → H} {Δt : ℝ} {x₀ x₁ : H} (hΔt : Δt ≠ 0) (hgI : IsDiscreteGrad I gI)
    (hdiv : Δt⁻¹ • (x₁ - x₀) = B x₁ x₀ (g x₁ x₀))
    (horth : ⟪gI x₁ x₀, B x₁ x₀ (g x₁ x₀)⟫_ℝ = 0) : I x₁ = I x₀ :=
  discrete_conserved_eq_of_isDiscreteGradStep hgI ((isDiscreteGradStep_iff_div hΔt).mpr hdiv) horth

/-- **Multi-step discrete energy dissipation**. -/
theorem discrete_energy_iterate_le {E : H → ℝ} {B : H → H → H →L[ℝ] H}
    {g : H → H → H} {Δt : ℝ} (hΔt : 0 ≤ Δt) (hg : IsDiscreteGrad E g) (x : ℕ → H) (N : ℕ)
    (hstep : ∀ n < N, IsDiscreteGradStep B g Δt (x n) (x (n + 1)))
    (hB : ∀ n < N, ∀ u : H, ⟪u, B (x (n + 1)) (x n) u⟫_ℝ ≤ 0) : E (x N) ≤ E (x 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
      exact (discrete_energy_le_of_isDiscreteGradStep hΔt hg (hstep k (Nat.lt_succ_self k))
        (hB k (Nat.lt_succ_self k))).trans (ih (fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn))
          (fun n hn ↦ hB n (Nat.lt_succ_of_lt hn)))

/-- **Multi-step discrete invariant conservation**. -/
theorem discrete_conserved_iterate_eq {I : H → ℝ} {B : H → H → H →L[ℝ] H}
    {g gI : H → H → H} {Δt : ℝ} (hgI : IsDiscreteGrad I gI) (x : ℕ → H) (N : ℕ)
    (hstep : ∀ n < N, IsDiscreteGradStep B g Δt (x n) (x (n + 1)))
    (horth : ∀ n < N, ⟪gI (x (n + 1)) (x n), B (x (n + 1)) (x n) (g (x (n + 1)) (x n))⟫_ℝ = 0) :
    I (x N) = I (x 0) := by
  induction N with
  | zero => rfl
  | succ k ih =>
      exact (discrete_conserved_eq_of_isDiscreteGradStep hgI (hstep k (Nat.lt_succ_self k))
        (horth k (Nat.lt_succ_self k))).trans (ih (fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn))
          (fun n hn ↦ horth n (Nat.lt_succ_of_lt hn)))

end DiscreteSteps

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive quadratic witness on `ℝ` and coincidence of AVF and Gonzalez on `‖z‖ ^ 2 / 2`. -/
theorem avgVectorField_and_gonzalez_halfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (y x : H) :
    IsDiscreteGrad (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (fun b a : ℝ ↦ (1 / 2 : ℝ) * (b + a)) ∧
      avgVectorField (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y x = (1 / 2 : ℝ) • (y + x) ∧
      gonzalezDiscreteGradient (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y x = (1 / 2 : ℝ) • (y + x) := by
  refine ⟨fun b a ↦ by rw [RCLike.inner_apply, RCLike.conj_to_real]; ring, ?_, ?_⟩
  all_goals
    have hE : (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * ⟪z, ContinuousLinearMap.id ℝ H z⟫_ℝ + ⟪(0 : H), z⟫_ℝ + 0 := by
      ext z; simp [ContinuousLinearMap.id_apply]
    have hid : ((ContinuousLinearMap.id ℝ H : H →ₗ[ℝ] H)).IsSymmetric := LinearMap.IsSymmetric.id
    rw [hE]
    first
    | rw [avgVectorField_quadratic_affine hid (0 : H) 0, gradient_quadratic_affine hid (0 : H) 0]
    | rw [gonzalezDiscreteGradient_quadratic_affine hid (0 : H) 0,
        gradient_quadratic_affine hid (0 : H) 0]
    rw [ContinuousLinearMap.id_apply, add_zero, add_comm x y]

/-- Multi-dimensional non-uniqueness witness: AVF vs. Itoh–Abe disagree on `z₀ * z₁`. -/
theorem exists_avgVectorField_ne_itohAbeDiscreteGradient_fin2 :
    let E : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 * z 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 5]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
    avgVectorField E y x ≠ itohAbeDiscreteGradient E y x := by
  dsimp only
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u 1, u 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp
      cont := by fun_prop }
  have hM : (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    fun u v ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]; simp [M]; ring
  have hE : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) = fun z ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ := by
    ext z; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [M]; ring
  rw [hE, avgVectorField_quadratic hM, ← hE]; intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hia : itohAbeDiscreteGradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1)
      (WithLp.toLp 2 ![2, 5]) (WithLp.toLp 2 ![1, 3]) 0 = 3 := by
    rw [itohAbeDiscreteGradient_apply_of_ne _ (by norm_num)]
    have hb : itohAbeBefore (WithLp.toLp 2 ![2, 5]) (WithLp.toLp 2 ![1, 3]) 0 =
        WithLp.toLp 2 ![1, 3] := by ext j; fin_cases j <;> simp [itohAbeBefore_apply]
    have ha : itohAbeAfter (WithLp.toLp 2 ![2, 5]) (WithLp.toLp 2 ![1, 3]) 0 =
        WithLp.toLp 2 ![2, 3] := by ext j; fin_cases j <;> simp [itohAbeAfter_apply]
    rw [hb, ha]; norm_num
  rw [hia] at h0; simp [M] at h0; norm_num at h0

/-- Concrete dissipative step on `ℝ` and conservative rotational step on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem exists_concrete_dissipative_conservative_step :
    let E₁ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let B₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ -ContinuousLinearMap.id ℝ ℝ
    let g₁ : ℝ → ℝ → ℝ := fun y x ↦ (1 / 2 : ℝ) * (y + x)
    let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u ↦ WithLp.toLp 2 ![-u 1, u 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp
        cont := by fun_prop }
    let g₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y x ↦ (1 / 2 : ℝ) • (y + x)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsDiscreteGradStep B₁ g₁ 1 1 (1 / 3) ∧ E₁ (1 / 3) < E₁ 1 ∧
      IsDiscreteGradStep (fun _ _ ↦ J) g₂ 2 x₀ x₁ ∧ (∀ u, ⟪u, J u⟫_ℝ = 0) ∧
      ‖x₁‖ ^ 2 = ‖x₀‖ ^ 2 := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · simp [isDiscreteGradStep_iff]; norm_num
  · rw [isDiscreteGradStep_iff]; ext i; fin_cases i <;> simp
  · intro u; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring
  · simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

-- Sharpness witnesses for discrete gradient factor, zero map, `0 ≤ Δt`, and `B ≤ 0`.
example :
    ¬ IsDiscreteGrad (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (fun y x : ℝ ↦ y + x) ∧
      ¬ IsDiscreteGrad (fun z : ℝ ↦ z) (fun _ _ : ℝ ↦ 0) ∧
      IsDiscreteGradStep (fun _ _ ↦ -ContinuousLinearMap.id ℝ ℝ)
        (fun y x : ℝ ↦ (1 / 2 : ℝ) * (y + x)) (-1) 1 3 ∧
      IsDiscreteGradStep (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ)
        (fun y x : ℝ ↦ (1 / 2 : ℝ) * (y + x)) 1 1 3 ∧
      ((1 / 2 : ℝ) * (1 : ℝ) ^ 2 < (1 / 2 : ℝ) * (3 : ℝ) ^ 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_, by norm_num⟩
  · have h01 := h 1 0; rw [RCLike.inner_apply, RCLike.conj_to_real] at h01; norm_num at h01
  · have h01 := h 1 0; simp at h01
  · simp [isDiscreteGradStep_iff]; norm_num
  · simp [isDiscreteGradStep_iff]; norm_num

end Witnesses

end NumericalAnalysis
