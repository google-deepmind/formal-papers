/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Filippov
public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Filippov Lie Calculus, Quadratic Tangencies, and Boundary Equilibrium Bifurcations

Domain-agnostic directional Lie-derivative calculus, smooth switching-manifold Filippov region
bridges, quadratic fold visibility/invisibility predicates, and non-degenerate boundary
equilibrium bifurcation definitions (di Bernardo, Budd, Champneys, and Kowalczyk, 2008) on real
normed, inner-product, and finite-dimensional Euclidean spaces:

1. **Directional / Lie derivatives along vector fields**: bridges `ODE.lieDeriv`
   (`PaperLib.Analysis.ODE.OptimalDecayBarrier`) with `Dynamics.lieDeriv` and
   `Dynamics.iteratedLieDeriv` (`PaperLib.Optimization.FeedbackLinearization.Basic`) via
   `ODE.lieDeriv_eq_dynamics`, guarded `HasFDerivAt` evaluation (`ODE.lieDeriv_eq_of_hasFDerivAt`,
   `ODE.iteratedLieDeriv_two_eq_of_hasFDerivAt`), linearity properties, and the inner-product
   identity `ODE.lieDeriv_eq_inner_of_hasGradientAt`.
2. **Smooth switching-manifold Filippov region bridges and quadratic tangencies**: normal covector
   field `ODE.switchingNormal` (`x ↦ (fderiv ℝ H x).toLinearMap`) on `{x | H x = 0}`, exact
   equivalences with `ODE.IsFilippovCrossing`, `ODE.IsFilippovSliding`,
   `ODE.IsFilippovAttracting`, `ODE.IsFilippovEscaping`, `ODE.IsFilippovTangent`,
   `ODE.filippovCrossingRegion`, `ODE.filippovSlidingRegion`, `ODE.filippovAttractingRegion`,
   `ODE.filippovEscapingRegion`, `ODE.filippovTangentSet`, and `ODE.IsFilippovPseudoEquilibrium`,
   together with regularity- and nondegeneracy-guarded quadratic tangency visibility
   (`ODE.IsVisibleTangency`) and invisibility (`ODE.IsInvisibleTangency`) predicates on the
   positive (`H > 0`) and negative (`H < 0`) sides and concrete planar witnesses
   `ODE.quadraticTangency_witnesses`.
3. **Boundary equilibrium bifurcations**: `ODE.IsBoundaryEquilibriumBifurcation`, capturing active
   equilibrium vanishing vs. opposite-side nonvanishing, switching-surface incidence, explicit
   differentiability and non-vanishing gradient (`D_x H ≠ 0`), spatial Jacobian invertibility via
   `E ≃L[ℝ] E`, and parameter transversality, plus topological linear equivalence conjugation
   (`ODE.isBoundaryEquilibriumBifurcation_conj_iff`) and matrix constructors
   `ODE.IsBoundaryEquilibriumBifurcation.of_matrix` and
   `ODE.IsBoundaryEquilibriumBifurcation.of_matrix_hasFDerivAt`.

## Main declarations

* `ODE.lieDeriv_eq_dynamics`, `ODE.lieDeriv_eq_of_hasFDerivAt`,
  `ODE.iteratedLieDeriv_two_eq_of_hasFDerivAt`, `ODE.lieDeriv_eq_inner_of_hasGradientAt`.
* `ODE.switchingNormal`, `ODE.mem_filippovCrossingRegion_switching_iff`,
  `ODE.mem_filippovSlidingRegion_switching_iff`, `ODE.mem_filippovAttractingRegion_switching_iff`,
  `ODE.mem_filippovEscapingRegion_switching_iff`, `ODE.mem_filippovTangentSet_switching_iff`,
  `ODE.isFilippovPseudoEquilibrium_switching_iff`, `ODE.lieDeriv_filippovSlidingVec_eq_zero`.
* `ODE.IsVisibleTangency`, `ODE.IsInvisibleTangency`, `ODE.IsVisibleTangency.not_invisible`,
  `ODE.isVisibleTangency_neg_switching_iff`,
  `ODE.isVisibleTangency_or_isInvisibleTangency_of_second_lieDeriv_ne_zero`,
  `ODE.quadraticTangency_witnesses`.
* `ODE.IsBoundaryEquilibriumBifurcation`, `ODE.isBoundaryEquilibriumBifurcation_conj_iff`,
  `ODE.IsBoundaryEquilibriumBifurcation.of_matrix`,
  `ODE.IsBoundaryEquilibriumBifurcation.of_matrix_hasFDerivAt`,
  `ODE.IsBoundaryEquilibriumBifurcation.isBoundaryEquilibrium`.

## References

* Bogna Jaszczak-Dyka, Łukasz Płociniczak, *A Unified Model for Blood and Lymph Flow with
  Coupled Nonsmooth Biochemical Dynamics*, arXiv:2603.00779 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace ODE

/-! ### 1. Directional and Iterated Lie Derivatives Along Vector Fields -/

section LieDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ODE.lieDeriv` coincides definitionally with `Dynamics.lieDeriv` on scalar observables. -/
theorem lieDeriv_eq_dynamics (F : E → E) (H : E → ℝ) (x : E) :
    lieDeriv F H x = Dynamics.lieDeriv F H x :=
  rfl

/-- Linearity of `ODE.lieDeriv` with respect to scaling the vector field. -/
theorem lieDeriv_smul_field (c : ℝ) (F : E → E) (H : E → ℝ) (x : E) :
    lieDeriv (fun y ↦ c • F y) H x = c * lieDeriv F H x := by
  simp only [lieDeriv_apply, map_smul, smul_eq_mul]

/-- Linearity of `ODE.lieDeriv` with respect to adding vector fields. -/
theorem lieDeriv_add_field (F₁ F₂ : E → E) (H : E → ℝ) (x : E) :
    lieDeriv (fun y ↦ F₁ y + F₂ y) H x = lieDeriv F₁ H x + lieDeriv F₂ H x := by
  simp only [lieDeriv_apply, map_add]

/-- Guarded evaluation of `ODE.lieDeriv` from an explicit Fréchet derivative witness
`HasFDerivAt H H' x`. -/
theorem lieDeriv_eq_of_hasFDerivAt {F : E → E} {H : E → ℝ} {H' : E →L[ℝ] ℝ} {x : E}
    (hH : HasFDerivAt H H' x) :
    lieDeriv F H x = H' (F x) := by
  rw [lieDeriv_apply, hH.fderiv]

/-- Guarded evaluation of `Dynamics.iteratedLieDeriv F 2 H x` from local first-order Fréchet
derivatives `∀ᶠ y in 𝓝 x, HasFDerivAt H (H' y) y` and second-order derivative
`HasFDerivAt (fun y ↦ H' y (F y)) H'' x`. -/
theorem iteratedLieDeriv_two_eq_of_hasFDerivAt {F : E → E} {H : E → ℝ}
    {H' : E → E →L[ℝ] ℝ} {H'' : E →L[ℝ] ℝ} {x : E}
    (hH : ∀ᶠ y in 𝓝 x, HasFDerivAt H (H' y) y)
    (hH' : HasFDerivAt (fun y ↦ H' y (F y)) H'' x) :
    Dynamics.iteratedLieDeriv F 2 H x = H'' (F x) := by
  have heq : lieDeriv F H =ᶠ[𝓝 x] fun y ↦ H' y (F y) :=
    hH.mono fun _ hy ↦ lieDeriv_eq_of_hasFDerivAt hy
  rw [Dynamics.iteratedLieDeriv_two]
  change lieDeriv F (lieDeriv F H) x = H'' (F x)
  rw [lieDeriv_apply, (hH'.congr_of_eventuallyEq heq).fderiv]

/-- The Lie derivative of a constant scalar function vanishes. -/
theorem lieDeriv_const (F : E → E) (c : ℝ) (x : E) :
    lieDeriv F (fun _ ↦ c) x = 0 := by
  rw [lieDeriv_apply, (hasFDerivAt_const c x).fderiv]
  rfl

/-- Additivity of `ODE.lieDeriv` on functions differentiable at `x`. -/
theorem lieDeriv_add {F : E → E} {H₁ H₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ H₁ x) (h₂ : DifferentiableAt ℝ H₂ x) :
    lieDeriv F (fun y ↦ H₁ y + H₂ y) x = lieDeriv F H₁ x + lieDeriv F H₂ x := by
  have hf : fderiv ℝ (fun y ↦ H₁ y + H₂ y) x = fderiv ℝ H₁ x + fderiv ℝ H₂ x :=
    (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  rw [lieDeriv_apply, hf]
  rfl

/-- Negation rule for `ODE.lieDeriv` on a function differentiable at `x`. -/
theorem lieDeriv_neg {F : E → E} {H : E → ℝ} {x : E} (h : DifferentiableAt ℝ H x) :
    lieDeriv F (fun y ↦ -H y) x = -lieDeriv F H x := by
  have hf : fderiv ℝ (fun y ↦ -H y) x = -fderiv ℝ H x := h.hasFDerivAt.neg.fderiv
  rw [lieDeriv_apply, hf]
  rfl

/-- Scalar-multiplication rule for `ODE.lieDeriv` on a function differentiable at `x`. -/
theorem lieDeriv_smul_fun {F : E → E} {H : E → ℝ} {x : E} (c : ℝ)
    (h : DifferentiableAt ℝ H x) :
    lieDeriv F (fun y ↦ c * H y) x = c * lieDeriv F H x := by
  have hf : fderiv ℝ (fun y ↦ c * H y) x = c • fderiv ℝ H x :=
    (h.hasFDerivAt.const_mul c).fderiv
  rw [lieDeriv_apply, hf]
  rfl

end LieDerivatives

section InnerProductLie

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space, `ODE.lieDeriv F H x` coincides with the inner product
`inner ℝ gradH (F x)` whenever `H` has gradient `gradH` at `x`. -/
theorem lieDeriv_eq_inner_of_hasGradientAt {F : E → E} {H : E → ℝ} {gradH x : E}
    (hH : HasGradientAt H gradH x) :
    lieDeriv F H x = inner ℝ gradH (F x) := by
  rw [lieDeriv_apply, hH.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]

end InnerProductLie

/-! ### 2. Smooth Switching-Manifold Filippov Bridges and Quadratic Tangencies -/

section SwitchingNormal

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Pointwise linear normal covector `ν x := (fderiv ℝ H x).toLinearMap` induced by a scalar
switching function `H : E → ℝ`. -/
noncomputable def switchingNormal (H : E → ℝ) (x : E) : E →ₗ[ℝ] ℝ :=
  (fderiv ℝ H x).toLinearMap

theorem switchingNormal_def (H : E → ℝ) (x : E) :
    switchingNormal H x = (fderiv ℝ H x).toLinearMap :=
  rfl

@[simp, grind =]
theorem switchingNormal_apply (H : E → ℝ) (x v : E) :
    switchingNormal H x v = fderiv ℝ H x v :=
  rfl

end SwitchingNormal

section SwitchingBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluating `ODE.switchingNormal H x` on `F x` recovers `ODE.lieDeriv F H x`. -/
@[simp]
theorem switchingNormal_self (H : E → ℝ) (F : E → E) (x : E) :
    switchingNormal H x (F x) = lieDeriv F H x :=
  rfl

/-- Pointwise Filippov crossing condition relative to `ODE.switchingNormal H x` in terms of Lie
derivatives. -/
theorem isFilippovCrossing_switchingNormal_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    IsFilippovCrossing (switchingNormal H x) (F₁ x) (F₂ x) ↔
      0 < lieDeriv F₁ H x * lieDeriv F₂ H x :=
  Iff.rfl

/-- Pointwise Filippov sliding condition relative to `ODE.switchingNormal H x` in terms of Lie
derivatives. -/
theorem isFilippovSliding_switchingNormal_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    IsFilippovSliding (switchingNormal H x) (F₁ x) (F₂ x) ↔
      lieDeriv F₁ H x * lieDeriv F₂ H x < 0 :=
  Iff.rfl

/-- Pointwise Filippov attracting sliding condition relative to `ODE.switchingNormal H x`:
`L_{F₁} H(x) < 0` on the positive side and `0 < L_{F₂} H(x)` on the negative side. -/
theorem isFilippovAttracting_switchingNormal_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    IsFilippovAttracting (switchingNormal H x) (F₁ x) (F₂ x) ↔
      lieDeriv F₁ H x < 0 ∧ 0 < lieDeriv F₂ H x :=
  Iff.rfl

/-- Pointwise Filippov escaping sliding condition relative to `ODE.switchingNormal H x`:
`0 < L_{F₁} H(x)` on the positive side and `L_{F₂} H(x) < 0` on the negative side. -/
theorem isFilippovEscaping_switchingNormal_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    IsFilippovEscaping (switchingNormal H x) (F₁ x) (F₂ x) ↔
      0 < lieDeriv F₁ H x ∧ lieDeriv F₂ H x < 0 :=
  Iff.rfl

/-- Pointwise Filippov tangency condition relative to `ODE.switchingNormal H x`: at least one of
`L_{F₁} H(x)` or `L_{F₂} H(x)` vanishes. -/
theorem isFilippovTangent_switchingNormal_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    IsFilippovTangent (switchingNormal H x) (F₁ x) (F₂ x) ↔
      lieDeriv F₁ H x = 0 ∨ lieDeriv F₂ H x = 0 :=
  isFilippovTangent_iff_eq_zero

/-- Filippov convex-combination weight relative to `ODE.switchingNormal H x` expressed via Lie
derivatives. -/
theorem filippovWeight_switchingNormal (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    filippovWeight (switchingNormal H x) (F₁ x) (F₂ x) =
      lieDeriv F₂ H x / (lieDeriv F₂ H x - lieDeriv F₁ H x) :=
  rfl

/-- Along any locus where `L_{F₁} H(x) ≠ L_{F₂} H(x)`, the Lie derivative of `H` along the
Filippov sliding vector field vanishes. -/
theorem lieDeriv_filippovSlidingVec_eq_zero {H : E → ℝ} {F₁ F₂ : E → E} {x : E}
    (hne : lieDeriv F₁ H x ≠ lieDeriv F₂ H x) :
    lieDeriv (fun y ↦ filippovSlidingVec (switchingNormal H y) (F₁ y) (F₂ y)) H x = 0 :=
  map_filippovSlidingVec_eq_zero hne

/-- Membership in `ODE.filippovCrossingRegion` on `{y | H y = 0}` via Lie derivatives. -/
theorem mem_filippovCrossingRegion_switching_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    x ∈ filippovCrossingRegion {y | H y = 0} (switchingNormal H) F₁ F₂ ↔
      H x = 0 ∧ 0 < lieDeriv F₁ H x * lieDeriv F₂ H x :=
  Iff.rfl

/-- Membership in `ODE.filippovSlidingRegion` on `{y | H y = 0}` via Lie derivatives. -/
theorem mem_filippovSlidingRegion_switching_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    x ∈ filippovSlidingRegion {y | H y = 0} (switchingNormal H) F₁ F₂ ↔
      H x = 0 ∧ lieDeriv F₁ H x * lieDeriv F₂ H x < 0 :=
  Iff.rfl

/-- Membership in `ODE.filippovAttractingRegion` on `{y | H y = 0}` via Lie derivatives. -/
theorem mem_filippovAttractingRegion_switching_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    x ∈ filippovAttractingRegion {y | H y = 0} (switchingNormal H) F₁ F₂ ↔
      H x = 0 ∧ lieDeriv F₁ H x < 0 ∧ 0 < lieDeriv F₂ H x :=
  Iff.rfl

/-- Membership in `ODE.filippovEscapingRegion` on `{y | H y = 0}` via Lie derivatives. -/
theorem mem_filippovEscapingRegion_switching_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    x ∈ filippovEscapingRegion {y | H y = 0} (switchingNormal H) F₁ F₂ ↔
      H x = 0 ∧ 0 < lieDeriv F₁ H x ∧ lieDeriv F₂ H x < 0 :=
  Iff.rfl

/-- Membership in `ODE.filippovTangentSet` on `{y | H y = 0}` via Lie derivatives. -/
theorem mem_filippovTangentSet_switching_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    x ∈ filippovTangentSet {y | H y = 0} (switchingNormal H) F₁ F₂ ↔
      H x = 0 ∧ (lieDeriv F₁ H x = 0 ∨ lieDeriv F₂ H x = 0) := by
  simp only [mem_filippovTangentSet_iff, Set.mem_ofPred_eq, isFilippovTangent_switchingNormal_iff]

/-- Characterization of `ODE.IsFilippovPseudoEquilibrium` on `{y | H y = 0}` via Lie
derivatives. -/
theorem isFilippovPseudoEquilibrium_switching_iff (H : E → ℝ) (F₁ F₂ : E → E) (x : E) :
    IsFilippovPseudoEquilibrium {y | H y = 0} (switchingNormal H) F₁ F₂ x ↔
      H x = 0 ∧ lieDeriv F₁ H x * lieDeriv F₂ H x < 0 ∧
        filippovSlidingVec (switchingNormal H x) (F₁ x) (F₂ x) = 0 := by
  simp only [isFilippovPseudoEquilibrium_iff, mem_filippovSlidingRegion_switching_iff, and_assoc]

/-- A vector field `F : E → E` exhibits a *visible quadratic tangency* to `{y | H y = 0}` at `x`
when `H` is differentiable at `x` with non-vanishing gradient (`fderiv ℝ H x ≠ 0`), `H x = 0`,
`lieDeriv F H` is differentiable at `x` with `lieDeriv F H x = 0`, and
`0 < Dynamics.iteratedLieDeriv F 2 H x` from the positive side (`positiveSide = true`, region
`H > 0`), or `Dynamics.iteratedLieDeriv F 2 H x < 0` from the negative side (`positiveSide = false`,
region `H < 0`). -/
def IsVisibleTangency (F : E → E) (H : E → ℝ) (positiveSide : Bool) (x : E) : Prop :=
  H x = 0 ∧ DifferentiableAt ℝ H x ∧ fderiv ℝ H x ≠ 0 ∧
    DifferentiableAt ℝ (lieDeriv F H) x ∧ lieDeriv F H x = 0 ∧
    if positiveSide then 0 < Dynamics.iteratedLieDeriv F 2 H x
    else Dynamics.iteratedLieDeriv F 2 H x < 0

theorem isVisibleTangency_def (F : E → E) (H : E → ℝ) (positiveSide : Bool) (x : E) :
    IsVisibleTangency F H positiveSide x =
      (H x = 0 ∧ DifferentiableAt ℝ H x ∧ fderiv ℝ H x ≠ 0 ∧
        DifferentiableAt ℝ (lieDeriv F H) x ∧ lieDeriv F H x = 0 ∧
        if positiveSide then 0 < Dynamics.iteratedLieDeriv F 2 H x
        else Dynamics.iteratedLieDeriv F 2 H x < 0) :=
  rfl

@[simp, grind =]
theorem isVisibleTangency_iff {F : E → E} {H : E → ℝ} {positiveSide : Bool} {x : E} :
    IsVisibleTangency F H positiveSide x ↔
      H x = 0 ∧ DifferentiableAt ℝ H x ∧ fderiv ℝ H x ≠ 0 ∧
        DifferentiableAt ℝ (lieDeriv F H) x ∧ lieDeriv F H x = 0 ∧
        if positiveSide then 0 < Dynamics.iteratedLieDeriv F 2 H x
        else Dynamics.iteratedLieDeriv F 2 H x < 0 :=
  Iff.rfl

/-- A vector field `F : E → E` exhibits an *invisible quadratic tangency* to `{y | H y = 0}` at `x`
when `H` is differentiable at `x` with non-vanishing gradient (`fderiv ℝ H x ≠ 0`), `H x = 0`,
`lieDeriv F H` is differentiable at `x` with `lieDeriv F H x = 0`, and
`Dynamics.iteratedLieDeriv F 2 H x < 0` from the positive side (`positiveSide = true`, region
`H > 0`), or `0 < Dynamics.iteratedLieDeriv F 2 H x` from the negative side (`positiveSide = false`,
region `H < 0`). -/
def IsInvisibleTangency (F : E → E) (H : E → ℝ) (positiveSide : Bool) (x : E) : Prop :=
  H x = 0 ∧ DifferentiableAt ℝ H x ∧ fderiv ℝ H x ≠ 0 ∧
    DifferentiableAt ℝ (lieDeriv F H) x ∧ lieDeriv F H x = 0 ∧
    if positiveSide then Dynamics.iteratedLieDeriv F 2 H x < 0
    else 0 < Dynamics.iteratedLieDeriv F 2 H x

theorem isInvisibleTangency_def (F : E → E) (H : E → ℝ) (positiveSide : Bool) (x : E) :
    IsInvisibleTangency F H positiveSide x =
      (H x = 0 ∧ DifferentiableAt ℝ H x ∧ fderiv ℝ H x ≠ 0 ∧
        DifferentiableAt ℝ (lieDeriv F H) x ∧ lieDeriv F H x = 0 ∧
        if positiveSide then Dynamics.iteratedLieDeriv F 2 H x < 0
        else 0 < Dynamics.iteratedLieDeriv F 2 H x) :=
  rfl

@[simp, grind =]
theorem isInvisibleTangency_iff {F : E → E} {H : E → ℝ} {positiveSide : Bool} {x : E} :
    IsInvisibleTangency F H positiveSide x ↔
      H x = 0 ∧ DifferentiableAt ℝ H x ∧ fderiv ℝ H x ≠ 0 ∧
        DifferentiableAt ℝ (lieDeriv F H) x ∧ lieDeriv F H x = 0 ∧
        if positiveSide then Dynamics.iteratedLieDeriv F 2 H x < 0
        else 0 < Dynamics.iteratedLieDeriv F 2 H x :=
  Iff.rfl

theorem IsVisibleTangency.switching_eq_zero {F : E → E} {H : E → ℝ} {positiveSide : Bool}
    {x : E} (h : IsVisibleTangency F H positiveSide x) : H x = 0 :=
  h.1

theorem IsVisibleTangency.lieDeriv_eq_zero {F : E → E} {H : E → ℝ} {positiveSide : Bool}
    {x : E} (h : IsVisibleTangency F H positiveSide x) : lieDeriv F H x = 0 :=
  h.2.2.2.2.1

theorem IsInvisibleTangency.switching_eq_zero {F : E → E} {H : E → ℝ} {positiveSide : Bool}
    {x : E} (h : IsInvisibleTangency F H positiveSide x) : H x = 0 :=
  h.1

theorem IsInvisibleTangency.lieDeriv_eq_zero {F : E → E} {H : E → ℝ} {positiveSide : Bool}
    {x : E} (h : IsInvisibleTangency F H positiveSide x) : lieDeriv F H x = 0 :=
  h.2.2.2.2.1

/-- Visible and invisible quadratic tangencies are mutually exclusive. -/
theorem IsVisibleTangency.not_invisible {F : E → E} {H : E → ℝ} {positiveSide : Bool} {x : E}
    (h : IsVisibleTangency F H positiveSide x) : ¬ IsInvisibleTangency F H positiveSide x := by
  rcases h with ⟨_, _, _, _, _, h2⟩
  rintro ⟨_, _, _, _, _, h2'⟩
  cases positiveSide <;>
    simp only [↓reduceIte, Bool.false_eq_true] at h2 h2' <;>
    exact lt_asymm h2 h2'

/-- Invisible and visible quadratic tangencies are mutually exclusive. -/
theorem IsInvisibleTangency.not_visible {F : E → E} {H : E → ℝ} {positiveSide : Bool} {x : E}
    (h : IsInvisibleTangency F H positiveSide x) : ¬ IsVisibleTangency F H positiveSide x :=
  fun hv ↦ hv.not_invisible h

/-- Flipping the active side exchanges visible and invisible quadratic tangency. -/
theorem isVisibleTangency_not_side_iff {F : E → E} {H : E → ℝ} {positiveSide : Bool} {x : E} :
    IsVisibleTangency F H (!positiveSide) x ↔ IsInvisibleTangency F H positiveSide x := by
  cases positiveSide <;> simp only [Bool.not_true, Bool.not_false, isVisibleTangency_iff,
    isInvisibleTangency_iff, ↓reduceIte, Bool.false_eq_true]

/-- Non-degenerate quadratic tangency dichotomy: whenever `H` is differentiable with `D H(x) ≠ 0`,
`H x = 0`, `L_F H` is differentiable with `L_F H(x) = 0`, and `L_F^2 H(x) ≠ 0`, the tangency is
either visible or invisible. -/
theorem isVisibleTangency_or_isInvisibleTangency_of_second_lieDeriv_ne_zero
    {F : E → E} {H : E → ℝ} {positiveSide : Bool} {x : E}
    (hH : H x = 0) (hH_diff : DifferentiableAt ℝ H x) (hH_grad : fderiv ℝ H x ≠ 0)
    (h1_diff : DifferentiableAt ℝ (lieDeriv F H) x) (h1 : lieDeriv F H x = 0)
    (h2 : Dynamics.iteratedLieDeriv F 2 H x ≠ 0) :
    IsVisibleTangency F H positiveSide x ∨ IsInvisibleTangency F H positiveSide x := by
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · cases positiveSide
    · exact Or.inl ⟨hH, hH_diff, hH_grad, h1_diff, h1, hlt⟩
    · exact Or.inr ⟨hH, hH_diff, hH_grad, h1_diff, h1, hlt⟩
  · cases positiveSide
    · exact Or.inr ⟨hH, hH_diff, hH_grad, h1_diff, h1, hgt⟩
    · exact Or.inl ⟨hH, hH_diff, hH_grad, h1_diff, h1, hgt⟩

/-- Any visible quadratic tangency of `F₁` places `x` in `ODE.filippovTangentSet`. -/
theorem IsVisibleTangency.mem_filippovTangentSet_left {F₁ F₂ : E → E} {H : E → ℝ}
    {positiveSide : Bool} {x : E} (h : IsVisibleTangency F₁ H positiveSide x) :
    x ∈ filippovTangentSet {y | H y = 0} (switchingNormal H) F₁ F₂ :=
  (mem_filippovTangentSet_switching_iff H F₁ F₂ x).mpr
    ⟨h.switching_eq_zero, Or.inl h.lieDeriv_eq_zero⟩

/-- Any invisible quadratic tangency of `F₁` places `x` in `ODE.filippovTangentSet`. -/
theorem IsInvisibleTangency.mem_filippovTangentSet_left {F₁ F₂ : E → E} {H : E → ℝ}
    {positiveSide : Bool} {x : E} (h : IsInvisibleTangency F₁ H positiveSide x) :
    x ∈ filippovTangentSet {y | H y = 0} (switchingNormal H) F₁ F₂ :=
  (mem_filippovTangentSet_switching_iff H F₁ F₂ x).mpr
    ⟨h.switching_eq_zero, Or.inl h.lieDeriv_eq_zero⟩

/-- Any visible quadratic tangency of `F₂` places `x` in `ODE.filippovTangentSet`. -/
theorem IsVisibleTangency.mem_filippovTangentSet_right {F₁ F₂ : E → E} {H : E → ℝ}
    {positiveSide : Bool} {x : E} (h : IsVisibleTangency F₂ H positiveSide x) :
    x ∈ filippovTangentSet {y | H y = 0} (switchingNormal H) F₁ F₂ :=
  (mem_filippovTangentSet_switching_iff H F₁ F₂ x).mpr
    ⟨h.switching_eq_zero, Or.inr h.lieDeriv_eq_zero⟩

/-- Any invisible quadratic tangency of `F₂` places `x` in `ODE.filippovTangentSet`. -/
theorem IsInvisibleTangency.mem_filippovTangentSet_right {F₁ F₂ : E → E} {H : E → ℝ}
    {positiveSide : Bool} {x : E} (h : IsInvisibleTangency F₂ H positiveSide x) :
    x ∈ filippovTangentSet {y | H y = 0} (switchingNormal H) F₁ F₂ :=
  (mem_filippovTangentSet_switching_iff H F₁ F₂ x).mpr
    ⟨h.switching_eq_zero, Or.inr h.lieDeriv_eq_zero⟩

end SwitchingBridges

section NormedSwitching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Negating the switching function `H ↦ -H` swaps visible and invisible quadratic tangencies when
`H` is locally differentiable near `x`. -/
theorem isVisibleTangency_neg_switching_iff
    {F : E → E} {H : E → ℝ} {positiveSide : Bool} {x : E}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H y) :
    IsVisibleTangency F (fun y ↦ -H y) positiveSide x ↔ IsInvisibleTangency F H positiveSide x := by
  have hx : DifferentiableAt ℝ H x := hdiff.self_of_nhds
  have hx_neg_diff : DifferentiableAt ℝ (fun y ↦ -H y) x ↔ DifferentiableAt ℝ H x :=
    ⟨fun _ ↦ hx, fun h ↦ h.neg⟩
  have hf_neg : fderiv ℝ (fun y ↦ -H y) x = -fderiv ℝ H x :=
    (hx.hasFDerivAt.neg).fderiv
  have hgrad_neg : fderiv ℝ (fun y ↦ -H y) x ≠ 0 ↔ fderiv ℝ H x ≠ 0 := by
    rw [hf_neg, neg_ne_zero]
  have h1 : lieDeriv F (fun y ↦ -H y) x = -lieDeriv F H x := lieDeriv_neg hx
  have h2eq : lieDeriv F (fun y ↦ -H y) =ᶠ[𝓝 x] fun y ↦ -lieDeriv F H y :=
    hdiff.mono fun y hy ↦ lieDeriv_neg hy
  have h1diff_neg : DifferentiableAt ℝ (lieDeriv F (fun y ↦ -H y)) x ↔
      DifferentiableAt ℝ (lieDeriv F H) x := by
    rw [h2eq.differentiableAt_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
    have hneg : DifferentiableAt ℝ (fun y ↦ -(-lieDeriv F H y)) x := h.neg
    rwa [show (fun y ↦ -(-lieDeriv F H y)) = lieDeriv F H from funext fun _ ↦ neg_neg _] at hneg
  have h2 : Dynamics.iteratedLieDeriv F 2 (fun y ↦ -H y) x =
      -Dynamics.iteratedLieDeriv F 2 H x := by
    rw [Dynamics.iteratedLieDeriv_two, Dynamics.iteratedLieDeriv_two]
    change lieDeriv F (lieDeriv F (fun y ↦ -H y)) x = -lieDeriv F (lieDeriv F H) x
    rw [lieDeriv_apply, lieDeriv_apply, h2eq.fderiv_eq]
    by_cases hd : DifferentiableAt ℝ (lieDeriv F H) x
    · have hf : fderiv ℝ (fun y ↦ -lieDeriv F H y) x = -fderiv ℝ (lieDeriv F H) x :=
        hd.hasFDerivAt.neg.fderiv
      rw [hf]
      rfl
    · have hnd : ¬DifferentiableAt ℝ (fun y ↦ -lieDeriv F H y) x := by
        intro hneg
        have hpos : DifferentiableAt ℝ (fun y ↦ -(-lieDeriv F H y)) x := hneg.neg
        simp only [neg_neg] at hpos
        exact hd hpos
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      change (0 : ℝ) = -0
      ring
  simp only [isVisibleTangency_iff, isInvisibleTangency_iff, neg_eq_zero, hx_neg_diff, hgrad_neg,
    h1diff_neg, h1, h2]
  cases positiveSide <;> simp only [↓reduceIte, Bool.false_eq_true, neg_pos, neg_lt_zero]

end NormedSwitching

/-- Concrete visible and invisible quadratic tangency witnesses on `ℝ × ℝ` for the horizontal
switching surface `H(x, y) = y`, verifying both positive-side (`H > 0`) and negative-side
(`H < 0`) fold classifications as well as membership in `ODE.filippovTangentSet`. -/
theorem quadraticTangency_witnesses :
    let H : ℝ × ℝ → ℝ := fun p ↦ p.2
    let F_vis : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, p.1)
    let F_inv : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, -p.1)
    IsVisibleTangency F_vis H true (0, 0) ∧
    ¬ IsInvisibleTangency F_vis H true (0, 0) ∧
    IsInvisibleTangency F_vis H false (0, 0) ∧
    IsInvisibleTangency F_inv H true (0, 0) ∧
    ¬ IsVisibleTangency F_inv H true (0, 0) ∧
    IsVisibleTangency F_inv H false (0, 0) ∧
    (0, 0) ∈ filippovTangentSet {p | H p = 0} (switchingNormal H) F_vis F_inv := by
  intro H F_vis F_inv
  have hH_fderiv : ∀ p : ℝ × ℝ, HasFDerivAt H (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hH_diff : DifferentiableAt ℝ H (0, 0) := (hH_fderiv (0, 0)).differentiableAt
  have hH_grad : fderiv ℝ H (0, 0) ≠ 0 := by
    rw [(hH_fderiv (0, 0)).fderiv]
    intro hzero
    have h1 := congrFun (congrArg DFunLike.coe hzero) ((0 : ℝ), (1 : ℝ))
    simp at h1
  have h1_vis_eq : lieDeriv F_vis H = fun p : ℝ × ℝ ↦ p.1 := funext fun p ↦ by
    rw [lieDeriv_eq_of_hasFDerivAt (hH_fderiv p)]; rfl
  have h1_inv_eq : lieDeriv F_inv H = fun p : ℝ × ℝ ↦ -p.1 := funext fun p ↦ by
    rw [lieDeriv_eq_of_hasFDerivAt (hH_fderiv p)]; simp [F_inv]
  have h1_vis_diff : DifferentiableAt ℝ (lieDeriv F_vis H) (0, 0) := by
    rw [h1_vis_eq]; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt
  have h1_inv_diff : DifferentiableAt ℝ (lieDeriv F_inv H) (0, 0) := by
    rw [h1_inv_eq]; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.neg
  have h1_vis : lieDeriv F_vis H (0, 0) = 0 := by rw [h1_vis_eq]
  have h1_inv : lieDeriv F_inv H (0, 0) = 0 := by rw [h1_inv_eq]; simp
  have h2_vis : Dynamics.iteratedLieDeriv F_vis 2 H (0, 0) = 1 := by
    have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ (F_vis p))
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    rw [iteratedLieDeriv_two_eq_of_hasFDerivAt (Eventually.of_forall hH_fderiv) hfst]
    rfl
  have h2_inv : Dynamics.iteratedLieDeriv F_inv 2 H (0, 0) = -1 := by
    have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ (F_inv p))
        (-ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
    rw [iteratedLieDeriv_two_eq_of_hasFDerivAt (Eventually.of_forall hH_fderiv) hfst]
    norm_num [F_inv]
  have hvis_true : IsVisibleTangency F_vis H true (0, 0) := by
    refine ⟨rfl, hH_diff, hH_grad, h1_vis_diff, h1_vis, ?_⟩
    rw [h2_vis]; norm_num
  have hinv_true : IsInvisibleTangency F_inv H true (0, 0) := by
    refine ⟨rfl, hH_diff, hH_grad, h1_inv_diff, h1_inv, ?_⟩
    rw [h2_inv]; norm_num
  refine ⟨hvis_true, hvis_true.not_invisible,
    isVisibleTangency_not_side_iff.mp hvis_true,
    hinv_true, hinv_true.not_visible,
    isVisibleTangency_not_side_iff.mpr hinv_true,
    hvis_true.mem_filippovTangentSet_left⟩

/-! ### 3. Boundary Equilibrium Bifurcations -/

section BoundaryEquilibriumBifurcation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A piecewise-smooth vector field pair `(F₁, F₂)` with switching function `H` undergoes a
non-degenerate *boundary equilibrium bifurcation* at `(xStar, μStar)` on the positive side
(`activePos = true`, active field `F₁`) or negative side (`activePos = false`, active field `F₂`)
when:
1. the active field vanishes at `(xStar, μStar)` while the opposite field does not;
2. `(xStar, μStar)` lies on the switching surface (`H xStar μStar = 0`);
3. `F_act` and `H` are differentiable in `x` and `μ` at `(xStar, μStar)` with non-vanishing
   switching normal (`fderiv ℝ (fun x ↦ H x μStar) xStar ≠ 0`);
4. the spatial Jacobian `D_x F_act(xStar, μStar)` is invertible as a continuous linear equivalence
   `L : E ≃L[ℝ] E`; and
5. parameter transversality holds:
   `∂_μ H(xStar, μStar) - D_x H(xStar, μStar) (L⁻¹ (∂_μ F_act(xStar, μStar))) ≠ 0`. -/
def IsBoundaryEquilibriumBifurcation (F₁ F₂ : E → ℝ → E) (H : E → ℝ → ℝ)
    (activePos : Bool) (xStar : E) (μStar : ℝ) : Prop :=
  let F_act := if activePos then F₁ else F₂
  let F_opp := if activePos then F₂ else F₁
  F_act xStar μStar = 0 ∧
  F_opp xStar μStar ≠ 0 ∧
  H xStar μStar = 0 ∧
  DifferentiableAt ℝ (fun x ↦ F_act x μStar) xStar ∧
  DifferentiableAt ℝ (fun μ ↦ F_act xStar μ) μStar ∧
  DifferentiableAt ℝ (fun x ↦ H x μStar) xStar ∧
  DifferentiableAt ℝ (fun μ ↦ H xStar μ) μStar ∧
  fderiv ℝ (fun x ↦ H x μStar) xStar ≠ 0 ∧
  ∃ L : E ≃L[ℝ] E,
    L.toContinuousLinearMap = fderiv ℝ (fun x ↦ F_act x μStar) xStar ∧
    deriv (fun μ ↦ H xStar μ) μStar -
      (fderiv ℝ (fun x ↦ H x μStar) xStar) (L.symm (deriv (fun μ ↦ F_act xStar μ) μStar)) ≠ 0

theorem isBoundaryEquilibriumBifurcation_def (F₁ F₂ : E → ℝ → E) (H : E → ℝ → ℝ)
    (activePos : Bool) (xStar : E) (μStar : ℝ) :
    IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar =
      (let F_act := if activePos then F₁ else F₂
      let F_opp := if activePos then F₂ else F₁
      F_act xStar μStar = 0 ∧
      F_opp xStar μStar ≠ 0 ∧
      H xStar μStar = 0 ∧
      DifferentiableAt ℝ (fun x ↦ F_act x μStar) xStar ∧
      DifferentiableAt ℝ (fun μ ↦ F_act xStar μ) μStar ∧
      DifferentiableAt ℝ (fun x ↦ H x μStar) xStar ∧
      DifferentiableAt ℝ (fun μ ↦ H xStar μ) μStar ∧
      fderiv ℝ (fun x ↦ H x μStar) xStar ≠ 0 ∧
      ∃ L : E ≃L[ℝ] E,
        L.toContinuousLinearMap = fderiv ℝ (fun x ↦ F_act x μStar) xStar ∧
        deriv (fun μ ↦ H xStar μ) μStar -
          (fderiv ℝ (fun x ↦ H x μStar) xStar)
            (L.symm (deriv (fun μ ↦ F_act xStar μ) μStar)) ≠ 0) :=
  rfl

@[simp, grind =]
theorem isBoundaryEquilibriumBifurcation_iff {F₁ F₂ : E → ℝ → E} {H : E → ℝ → ℝ}
    {activePos : Bool} {xStar : E} {μStar : ℝ} :
    IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar ↔
      (let F_act := if activePos then F₁ else F₂
      let F_opp := if activePos then F₂ else F₁
      F_act xStar μStar = 0 ∧
      F_opp xStar μStar ≠ 0 ∧
      H xStar μStar = 0 ∧
      DifferentiableAt ℝ (fun x ↦ F_act x μStar) xStar ∧
      DifferentiableAt ℝ (fun μ ↦ F_act xStar μ) μStar ∧
      DifferentiableAt ℝ (fun x ↦ H x μStar) xStar ∧
      DifferentiableAt ℝ (fun μ ↦ H xStar μ) μStar ∧
      fderiv ℝ (fun x ↦ H x μStar) xStar ≠ 0 ∧
      ∃ L : E ≃L[ℝ] E,
        L.toContinuousLinearMap = fderiv ℝ (fun x ↦ F_act x μStar) xStar ∧
        deriv (fun μ ↦ H xStar μ) μStar -
          (fderiv ℝ (fun x ↦ H x μStar) xStar)
            (L.symm (deriv (fun μ ↦ F_act xStar μ) μStar)) ≠ 0) :=
  Iff.rfl

/-- Swapping `(F₁, F₂)` and flipping `activePos` preserves
`ODE.IsBoundaryEquilibriumBifurcation`. -/
theorem isBoundaryEquilibriumBifurcation_swap_iff (F₁ F₂ : E → ℝ → E) (H : E → ℝ → ℝ)
    (activePos : Bool) (xStar : E) (μStar : ℝ) :
    IsBoundaryEquilibriumBifurcation F₂ F₁ H (!activePos) xStar μStar ↔
      IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar := by
  cases activePos <;> rfl

/-- Any boundary equilibrium bifurcation point is a boundary equilibrium in the sense of
`ODE.IsBoundaryEquilibrium`. -/
theorem IsBoundaryEquilibriumBifurcation.isBoundaryEquilibrium
    {F₁ F₂ : E → ℝ → E} {H : E → ℝ → ℝ} {activePos : Bool} {xStar : E} {μStar : ℝ}
    (h : IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar) :
    IsBoundaryEquilibrium {x | H x μStar = 0}
      (fun b x ↦ cond b (F₁ x μStar) (F₂ x μStar)) xStar := by
  rcases h with ⟨hact, _, hH, _⟩
  refine ⟨hH, activePos, ?_⟩
  cases activePos <;> exact hact

private theorem isBoundaryEquilibriumBifurcation_conj_of {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    {F₁ F₂ : E → ℝ → E} {H : E → ℝ → ℝ} {activePos : Bool} {xStar : E} {μStar : ℝ}
    (h : IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar) :
    IsBoundaryEquilibriumBifurcation
      (fun y μ ↦ e (F₁ (e.symm y) μ)) (fun y μ ↦ e (F₂ (e.symm y) μ))
      (fun y μ ↦ H (e.symm y) μ) activePos (e xStar) μStar := by
  rcases h with ⟨hact, hopp, hH, hFx, hFμ, hHx, hHμ, hHx_ne, L, hL, hTrans⟩
  set F_act := if activePos then F₁ else F₂
  set F_opp := if activePos then F₂ else F₁
  set F_act' : F → ℝ → F := if activePos then (fun y μ ↦ e (F₁ (e.symm y) μ))
    else (fun y μ ↦ e (F₂ (e.symm y) μ))
  set F_opp' : F → ℝ → F := if activePos then (fun y μ ↦ e (F₂ (e.symm y) μ))
    else (fun y μ ↦ e (F₁ (e.symm y) μ))
  have hF_act' : ∀ y μ, F_act' y μ = e (F_act (e.symm y) μ) := fun y μ ↦ by
    cases activePos <;> rfl
  have hF_opp' : ∀ y μ, F_opp' y μ = e (F_opp (e.symm y) μ) := fun y μ ↦ by
    cases activePos <;> rfl
  change F_act' (e xStar) μStar = 0 ∧ F_opp' (e xStar) μStar ≠ 0 ∧ H (e.symm (e xStar)) μStar = 0 ∧
    DifferentiableAt ℝ (fun y ↦ F_act' y μStar) (e xStar) ∧
    DifferentiableAt ℝ (fun μ ↦ F_act' (e xStar) μ) μStar ∧
    DifferentiableAt ℝ (fun y ↦ H (e.symm y) μStar) (e xStar) ∧
    DifferentiableAt ℝ (fun μ ↦ H (e.symm (e xStar)) μ) μStar ∧
    fderiv ℝ (fun y ↦ H (e.symm y) μStar) (e xStar) ≠ 0 ∧
    ∃ L' : F ≃L[ℝ] F,
      L'.toContinuousLinearMap = fderiv ℝ (fun y ↦ F_act' y μStar) (e xStar) ∧
      deriv (fun μ ↦ H (e.symm (e xStar)) μ) μStar -
        (fderiv ℝ (fun y ↦ H (e.symm y) μStar) (e xStar))
          (L'.symm (deriv (fun μ ↦ F_act' (e xStar) μ) μStar)) ≠ 0
  have he_inv : e.symm (e xStar) = xStar := e.symm_apply_apply xStar
  have hact' : F_act' (e xStar) μStar = 0 := by
    rw [hF_act', he_inv, hact, map_zero]
  have hopp' : F_opp' (e xStar) μStar ≠ 0 := by
    rw [hF_opp', he_inv]
    intro hz
    exact hopp (e.injective (hz.trans (map_zero e).symm))
  have hH' : H (e.symm (e xStar)) μStar = 0 := by rw [he_inv]; exact hH
  have hF_act_fun : (fun y ↦ F_act' y μStar) =
      (e : E →L[ℝ] F) ∘ (fun x ↦ F_act x μStar) ∘ (e.symm : F →L[ℝ] E) :=
    funext fun y ↦ hF_act' y μStar
  have hFx_at : HasFDerivAt (fun x ↦ F_act x μStar)
      (fderiv ℝ (fun x ↦ F_act x μStar) xStar) (e.symm (e xStar)) := by
    rw [he_inv]; exact hFx.hasFDerivAt
  have hFx_comp : HasFDerivAt (fun y ↦ F_act' y μStar)
      ((e : E →L[ℝ] F).comp (L.toContinuousLinearMap.comp (e.symm : F →L[ℝ] E))) (e xStar) := by
    rw [hF_act_fun, hL]
    exact e.hasFDerivAt.comp (e xStar) (hFx_at.comp (e xStar) e.symm.hasFDerivAt)
  have hFμ_fun : (fun μ ↦ F_act' (e xStar) μ) = (e : E →L[ℝ] F) ∘ (fun μ ↦ F_act xStar μ) :=
    funext fun μ ↦ by rw [hF_act', he_inv]; rfl
  have hFμ_comp : HasDerivAt (fun μ ↦ F_act' (e xStar) μ)
      (e (deriv (fun μ ↦ F_act xStar μ) μStar)) μStar := by
    rw [hFμ_fun]
    exact e.hasFDerivAt.comp_hasDerivAt μStar hFμ.hasDerivAt
  have hHx_at : HasFDerivAt (fun x ↦ H x μStar)
      (fderiv ℝ (fun x ↦ H x μStar) xStar) (e.symm (e xStar)) := by
    rw [he_inv]; exact hHx.hasFDerivAt
  have hHx_comp : HasFDerivAt (fun y ↦ H (e.symm y) μStar)
      ((fderiv ℝ (fun x ↦ H x μStar) xStar).comp (e.symm : F →L[ℝ] E)) (e xStar) :=
    hHx_at.comp (e xStar) e.symm.hasFDerivAt
  have hHμ_fun : (fun μ ↦ H (e.symm (e xStar)) μ) = fun μ ↦ H xStar μ :=
    funext fun μ ↦ by rw [he_inv]
  have hHx_ne' : fderiv ℝ (fun y ↦ H (e.symm y) μStar) (e xStar) ≠ 0 := by
    rw [hHx_comp.fderiv]
    intro hz
    apply hHx_ne
    ext v
    have h0 := congrArg (fun g : F →L[ℝ] ℝ ↦ g (e v)) hz
    simpa [ContinuousLinearMap.comp_apply, e.symm_apply_apply] using h0
  let L' : F ≃L[ℝ] F := (e.symm.trans L).trans e
  have hL'_to : L'.toContinuousLinearMap =
      (e : E →L[ℝ] F).comp (L.toContinuousLinearMap.comp (e.symm : F →L[ℝ] E)) := by
    ext v; rfl
  refine ⟨hact', hopp', hH', hFx_comp.differentiableAt, hFμ_comp.differentiableAt,
    hHx_comp.differentiableAt, ?_, hHx_ne', L', ?_, ?_⟩
  · rw [hHμ_fun]; exact hHμ
  · rw [hL'_to, hFx_comp.fderiv]
  · rw [hHμ_fun, hHx_comp.fderiv, hFμ_comp.deriv]
    have hsymm : L'.symm (e (deriv (fun μ ↦ F_act xStar μ) μStar)) =
        e (L.symm (deriv (fun μ ↦ F_act xStar μ) μStar)) := by
      change e (L.symm (e.symm (e (deriv (fun μ ↦ F_act xStar μ) μStar)))) = _
      rw [e.symm_apply_apply]
    rw [hsymm, ContinuousLinearMap.comp_apply]
    simpa [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using hTrans

/-- Conjugation invariance of `ODE.IsBoundaryEquilibriumBifurcation` under any continuous linear
equivalence `e : E ≃L[ℝ] F`. -/
theorem isBoundaryEquilibriumBifurcation_conj_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (F₁ F₂ : E → ℝ → E) (H : E → ℝ → ℝ) (activePos : Bool) (xStar : E) (μStar : ℝ) :
    IsBoundaryEquilibriumBifurcation
        (fun y μ ↦ e (F₁ (e.symm y) μ)) (fun y μ ↦ e (F₂ (e.symm y) μ))
        (fun y μ ↦ H (e.symm y) μ) activePos (e xStar) μStar ↔
      IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar := by
  refine ⟨fun h ↦ ?_, isBoundaryEquilibriumBifurcation_conj_of e⟩
  have hback := isBoundaryEquilibriumBifurcation_conj_of e.symm h
  simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply] using hback

private noncomputable def matrixLinearEquiv {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := N.mulVecLin
  map_add' := N.mulVecLin.map_add
  map_smul' := N.mulVecLin.map_smul
  invFun := N⁻¹.mulVec
  left_inv v := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN,
      Matrix.one_mulVec]
  right_inv v := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN,
      Matrix.one_mulVec]

private noncomputable def matrixContinuousLinearEquiv {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : IsUnit N.det) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (matrixLinearEquiv N hN).toContinuousLinearEquiv

private theorem matrixContinuousLinearEquiv_toContinuousLinearMap {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsUnit N.det) :
    (matrixContinuousLinearEquiv N hN).toContinuousLinearMap =
      N.mulVecLin.toContinuousLinearMap := by
  ext v
  rfl

private theorem matrixContinuousLinearEquiv_symm_apply {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsUnit N.det) (v : Fin n → ℝ) :
    (matrixContinuousLinearEquiv N hN).symm v = N⁻¹ *ᵥ v :=
  rfl

/-- Finite-dimensional matrix constructor for `ODE.IsBoundaryEquilibriumBifurcation` on
`Fin n → ℝ` from an invertible Jacobian matrix `N : Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsBoundaryEquilibriumBifurcation.of_matrix {n : ℕ}
    {F₁ F₂ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {H : (Fin n → ℝ) → ℝ → ℝ}
    {activePos : Bool} {xStar : Fin n → ℝ} {μStar : ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsUnit N.det)
    (hact : (if activePos then F₁ else F₂) xStar μStar = 0)
    (hopp : (if activePos then F₂ else F₁) xStar μStar ≠ 0)
    (hH : H xStar μStar = 0)
    (hFx_diff : DifferentiableAt ℝ (fun x ↦ (if activePos then F₁ else F₂) x μStar) xStar)
    (hFμ_diff : DifferentiableAt ℝ (fun μ ↦ (if activePos then F₁ else F₂) xStar μ) μStar)
    (hHx_diff : DifferentiableAt ℝ (fun x ↦ H x μStar) xStar)
    (hHμ_diff : DifferentiableAt ℝ (fun μ ↦ H xStar μ) μStar)
    (hHx_ne : fderiv ℝ (fun x ↦ H x μStar) xStar ≠ 0)
    (hJac : fderiv ℝ (fun x ↦ (if activePos then F₁ else F₂) x μStar) xStar =
      N.mulVecLin.toContinuousLinearMap)
    (hTrans : deriv (fun μ ↦ H xStar μ) μStar -
      (fderiv ℝ (fun x ↦ H x μStar) xStar)
        (N⁻¹ *ᵥ deriv (fun μ ↦ (if activePos then F₁ else F₂) xStar μ) μStar) ≠ 0) :
    IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar := by
  refine ⟨hact, hopp, hH, hFx_diff, hFμ_diff, hHx_diff, hHμ_diff, hHx_ne,
    matrixContinuousLinearEquiv N hN, ?_, ?_⟩
  · rw [matrixContinuousLinearEquiv_toContinuousLinearMap, hJac]
  · rw [matrixContinuousLinearEquiv_symm_apply]
    exact hTrans

/-- Finite-dimensional `HasFDerivAt` / `HasDerivAt` matrix constructor for
`ODE.IsBoundaryEquilibriumBifurcation` on `Fin n → ℝ`. -/
theorem IsBoundaryEquilibriumBifurcation.of_matrix_hasFDerivAt {n : ℕ}
    {F₁ F₂ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {H : (Fin n → ℝ) → ℝ → ℝ}
    {activePos : Bool} {xStar : Fin n → ℝ} {μStar : ℝ}
    (N : Matrix (Fin n) (Fin n) ℝ) (M C : Fin n → ℝ) (D : ℝ) (hN : IsUnit N.det)
    (hC_ne : C ≠ 0)
    (hact : (if activePos then F₁ else F₂) xStar μStar = 0)
    (hopp : (if activePos then F₂ else F₁) xStar μStar ≠ 0)
    (hH : H xStar μStar = 0)
    (hFx : HasFDerivAt (fun x ↦ (if activePos then F₁ else F₂) x μStar)
      N.mulVecLin.toContinuousLinearMap xStar)
    (hFμ : HasDerivAt (fun μ ↦ (if activePos then F₁ else F₂) xStar μ) M μStar)
    (Hx' : (Fin n → ℝ) →L[ℝ] ℝ)
    (hHx : HasFDerivAt (fun x ↦ H x μStar) Hx' xStar)
    (hC : ∀ v, Hx' v = C ⬝ᵥ v)
    (hHμ : HasDerivAt (fun μ ↦ H xStar μ) D μStar)
    (hTrans : D - C ⬝ᵥ (N⁻¹ *ᵥ M) ≠ 0) :
    IsBoundaryEquilibriumBifurcation F₁ F₂ H activePos xStar μStar := by
  have hHx_ne : fderiv ℝ (fun x ↦ H x μStar) xStar ≠ 0 := by
    rw [hHx.fderiv]
    intro hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hC_ne
    have hsingle : Hx' (Pi.single i 1) = C i := by
      rw [hC, dotProduct_single, mul_one]
    have h0 : Hx' (Pi.single i 1) = 0 := by rw [hz]; rfl
    exact hi (hsingle.symm.trans h0)
  refine IsBoundaryEquilibriumBifurcation.of_matrix N hN hact hopp hH
    hFx.differentiableAt hFμ.differentiableAt hHx.differentiableAt hHμ.differentiableAt hHx_ne
    hFx.fderiv ?_
  rw [hHμ.deriv, hHx.fderiv, hFμ.deriv, hC]
  exact hTrans

end BoundaryEquilibriumBifurcation

end ODE
