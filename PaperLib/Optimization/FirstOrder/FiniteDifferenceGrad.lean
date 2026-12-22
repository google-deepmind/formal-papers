/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinate Finite-Difference Gradient Estimators

Coordinate forward and central finite-difference directional quotients and gradient estimators on
`EuclideanSpace ℝ ι`, their algebraic calculus, affine exactness, and quadratic bias formulas,
the Berahas–Cao–Choromanski–Scheinberg coordinatewise and Euclidean `ℓ₂` smoothness error bounds
(both locally on closed balls `Metric.closedBall x ν` and globally under `TauCeti.HasLipschitzGrad`
or Lipschitz `gradient`), first-order consistency as `ν → 0⁺` and along moving sequences, and
two-dimensional tightness and step-size sharpness witnesses.

## Main declarations

* `Optimization.forwardFDQuot`, `Optimization.forwardFDGrad`,
  `Optimization.forwardFDGrad_eq_sum_single`: coordinate forward finite-difference directional
  quotient `(f (x + ν e_j) - f x) / ν` and gradient estimator `∇^ν f(x)`.
* `Optimization.centralFDQuot`, `Optimization.centralFDGrad`,
  `Optimization.centralFDGrad_eq_sum_single`: coordinate central finite-difference directional
  quotient `(f (x + ν e_j) - f (x - ν e_j)) / (2 ν)` and gradient estimator `∇_c^ν f(x)`.
* `Optimization.forwardFDGrad_inner_add_const`, `Optimization.centralFDGrad_inner_add_const`,
  `Optimization.forwardFDGrad_half_mul_norm_sq`,
  `Optimization.forwardFDGrad_half_mul_norm_sq_sum_single`,
  `Optimization.centralFDGrad_half_mul_norm_sq`: linearity, affine exactness, exact forward
  quadratic bias `M x + (M ν / 2) ∑ j, e_j`, and central quadratic exactness `M x`.
* `Optimization.abs_forwardFDQuot_sub_le_of_isLipschitzGradOn_closedBall`,
  `Optimization.norm_forwardFDGrad_sub_le_of_isLipschitzGradOn_closedBall`,
  `Optimization.abs_forwardFDQuot_sub_le`, `Optimization.norm_forwardFDGrad_sub_le`,
  `Optimization.norm_centralFDGrad_sub_le`, `Optimization.norm_forwardFDGrad_sub_gradient_le`,
  `Optimization.norm_centralFDGrad_sub_gradient_le`: coordinatewise `M ν / 2` and Euclidean `ℓ₂`
  `√|ι| M ν / 2` smoothness error bounds.
* `Optimization.tendsto_forwardFDGrad_nhdsGT_zero_of_hasFDerivAt`,
  `Optimization.tendsto_forwardFDGrad_nhdsGT_zero_of_hasGradientAt`,
  `Optimization.tendsto_centralFDGrad_nhdsGT_zero_of_hasFDerivAt`,
  `Optimization.tendsto_forwardFDGrad_of_hasLipschitzGrad`,
  `Optimization.tendsto_centralFDGrad_of_hasLipschitzGrad`,
  `Optimization.tendsto_forwardFDGrad_gradient`: right-hand consistency as `ν → 0⁺` and joint
  moving-point consistency as `(x_k, ν_k) → (x, 0⁺)`.
* `Optimization.hasLipschitzGrad_half_mul_norm_sq`,
  `Optimization.norm_forwardFDGrad_half_mul_norm_sq_sub_eq_fin_two`,
  `Optimization.exists_fin_two_forwardFDGrad_zero_step_gt`: `ℝ²` tightness and `ν = 0` failure
  witnesses.

## References

* Baiwei Guo, Yuning Jiang, Maryam Kamgarpour, Giancarlo Ferrari-Trecate, *Safe Zeroth-Order
  Convex Optimization Using Quadratic Local Approximations*, arXiv:2211.02645 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Coordinate forward and central finite-difference estimators -/

section Defs

variable {ι : Type*}

private def clSingle (j : ι) : EuclideanSpace ℝ ι :=
  @EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1

private lemma clSingle_eq [DecidableEq ι] (j : ι) :
    clSingle j = EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [clSingle]

/-- Coordinate forward finite-difference directional quotient
`(f (x + ν • e_j) - f x) / ν` along the `j`-th canonical basis vector of `EuclideanSpace ℝ ι`. -/
def forwardFDQuot (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) : ℝ :=
  (f (x + ν • @EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1) - f x) / ν

/-- Defining formula for `Optimization.forwardFDQuot`. -/
theorem forwardFDQuot_def (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot ν f x j =
      (f (x + ν • @EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1) - f x) / ν := rfl

/-- Coordinate forward finite-difference gradient estimator `∇^ν f(x)` on `EuclideanSpace ℝ ι`,
assembled coordinatewise from `Optimization.forwardFDQuot`. -/
def forwardFDGrad (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (forwardFDQuot ν f x)

/-- Defining formula for `Optimization.forwardFDGrad`. -/
theorem forwardFDGrad_def (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν f x = WithLp.toLp 2 (forwardFDQuot ν f x) := rfl

/-- Coordinate `j` of `Optimization.forwardFDGrad` is `Optimization.forwardFDQuot`. -/
@[simp, grind =]
theorem forwardFDGrad_apply (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDGrad ν f x j = forwardFDQuot ν f x j := rfl

/-- Under `[DecidableEq ι]`, `Optimization.forwardFDQuot` is `(f (x + ν • single j 1) - f x) / ν`
for the canonical basis vector `EuclideanSpace.single j 1`. -/
theorem forwardFDQuot_eq_div [DecidableEq ι] (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot ν f x j = (f (x + ν • EuclideanSpace.single j 1) - f x) / ν := by
  change (f (x + ν • clSingle j) - f x) / ν = _
  rw [clSingle_eq]

/-- Coordinate evaluation of `Optimization.forwardFDGrad` via `EuclideanSpace.single` when
`[DecidableEq ι]` is available. -/
theorem forwardFDGrad_apply_single [DecidableEq ι] (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDGrad ν f x j = (f (x + ν • EuclideanSpace.single j 1) - f x) / ν :=
  forwardFDQuot_eq_div ν f x j

/-- Coordinate central finite-difference directional quotient
`(f (x + ν • e_j) - f (x - ν • e_j)) / (2 * ν)` along the `j`-th canonical basis vector of
`EuclideanSpace ℝ ι`. -/
def centralFDQuot (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) : ℝ :=
  (f (x + ν • @EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1) -
    f (x - ν • @EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1)) / (2 * ν)

/-- Defining formula for `Optimization.centralFDQuot`. -/
theorem centralFDQuot_def (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot ν f x j =
      (f (x + ν • @EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1) -
        f (x - ν • @EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1)) / (2 * ν) := rfl

/-- Coordinate central finite-difference gradient estimator `∇_c^ν f(x)` on `EuclideanSpace ℝ ι`,
assembled coordinatewise from `Optimization.centralFDQuot`. -/
def centralFDGrad (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (centralFDQuot ν f x)

/-- Defining formula for `Optimization.centralFDGrad`. -/
theorem centralFDGrad_def (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν f x = WithLp.toLp 2 (centralFDQuot ν f x) := rfl

/-- Coordinate `j` of `Optimization.centralFDGrad` is `Optimization.centralFDQuot`. -/
@[simp, grind =]
theorem centralFDGrad_apply (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDGrad ν f x j = centralFDQuot ν f x j := rfl

/-- Under `[DecidableEq ι]`, `Optimization.centralFDQuot` evaluates via
`EuclideanSpace.single j 1`. -/
theorem centralFDQuot_eq_div [DecidableEq ι] (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot ν f x j =
      (f (x + ν • EuclideanSpace.single j 1) - f (x - ν • EuclideanSpace.single j 1)) /
        (2 * ν) := by
  change (f (x + ν • clSingle j) - f (x - ν • clSingle j)) / (2 * ν) = _
  rw [clSingle_eq]

/-- Coordinate evaluation of `Optimization.centralFDGrad` via `EuclideanSpace.single` when
`[DecidableEq ι]` is available. -/
theorem centralFDGrad_apply_single [DecidableEq ι] (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDGrad ν f x j =
      (f (x + ν • EuclideanSpace.single j 1) - f (x - ν • EuclideanSpace.single j 1)) /
        (2 * ν) :=
  centralFDQuot_eq_div ν f x j

/-- Basis expansion `∇^ν f(x) = ∑ j, ((f (x + ν e_j) - f x) / ν) • e_j` over a finite index type
with decidable equality. -/
theorem forwardFDGrad_eq_sum_single [Fintype ι] [DecidableEq ι] (ν : ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν f x =
      ∑ j : ι, ((f (x + ν • EuclideanSpace.single j 1) - f x) / ν) •
        EuclideanSpace.single j 1 := by
  ext k
  rw [forwardFDGrad_apply_single, WithLp.ofLp_sum, Finset.sum_apply]
  simp

/-- Basis expansion `∇_c^ν f(x) = ∑ j, ((f (x + ν e_j) - f (x - ν e_j)) / (2 ν)) • e_j` over a
finite index type with decidable equality. -/
theorem centralFDGrad_eq_sum_single [Fintype ι] [DecidableEq ι] (ν : ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν f x =
      ∑ j : ι, ((f (x + ν • EuclideanSpace.single j 1) -
        f (x - ν • EuclideanSpace.single j 1)) / (2 * ν)) • EuclideanSpace.single j 1 := by
  ext k
  rw [centralFDGrad_apply_single, WithLp.ofLp_sum, Finset.sum_apply]
  simp

/-! ### Algebraic calculus of coordinate finite differences -/

/-- At zero step size `ν = 0`, `Optimization.forwardFDQuot` vanishes. -/
@[simp, grind =]
theorem forwardFDQuot_zero_step (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot 0 f x j = 0 := by
  simp [forwardFDQuot_def]

/-- At zero step size `ν = 0`, the forward finite-difference gradient estimator vanishes. -/
@[simp, grind =]
theorem forwardFDGrad_zero_step (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad 0 f x = 0 := by
  ext j
  simp

/-- At zero step size `ν = 0`, `Optimization.centralFDQuot` vanishes. -/
@[simp, grind =]
theorem centralFDQuot_zero_step (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot 0 f x j = 0 := by
  simp [centralFDQuot_def]

/-- At zero step size `ν = 0`, the central finite-difference gradient estimator vanishes. -/
@[simp, grind =]
theorem centralFDGrad_zero_step (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad 0 f x = 0 := by
  ext j
  simp

/-- Forward finite-difference directional quotient of any constant function is `0`. -/
@[simp]
theorem forwardFDQuot_const (ν c : ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot ν (fun _ ↦ c) x j = 0 := by
  simp [forwardFDQuot_def]

/-- Forward finite-difference gradient of any constant function is `0`. -/
@[simp]
theorem forwardFDGrad_const (ν c : ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (fun _ ↦ c) x = 0 := by
  ext j
  simp

/-- Central finite-difference directional quotient of any constant function is `0`. -/
@[simp]
theorem centralFDQuot_const (ν c : ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot ν (fun _ ↦ c) x j = 0 := by
  simp [centralFDQuot_def]

/-- Central finite-difference gradient of any constant function is `0`. -/
@[simp]
theorem centralFDGrad_const (ν c : ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (fun _ ↦ c) x = 0 := by
  ext j
  simp

/-- Additivity of `Optimization.forwardFDQuot` in the objective function. -/
theorem forwardFDQuot_add (ν : ℝ) (f h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot ν (f + h) x j = forwardFDQuot ν f x j + forwardFDQuot ν h x j := by
  simp only [forwardFDQuot_def, Pi.add_apply]
  ring

/-- Additivity of `Optimization.forwardFDGrad` in the objective function. -/
theorem forwardFDGrad_add (ν : ℝ) (f h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (f + h) x = forwardFDGrad ν f x + forwardFDGrad ν h x := by
  ext j
  exact forwardFDQuot_add ν f h x j

/-- Homogeneity of `Optimization.forwardFDQuot` under scalar multiplication. -/
theorem forwardFDQuot_smul (ν α : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot ν (α • f) x j = α * forwardFDQuot ν f x j := by
  simp only [forwardFDQuot_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- Homogeneity of `Optimization.forwardFDGrad` under scalar multiplication. -/
theorem forwardFDGrad_smul (ν α : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (α • f) x = α • forwardFDGrad ν f x := by
  ext j
  exact forwardFDQuot_smul ν α f x j

/-- Negation linearity of `Optimization.forwardFDQuot`. -/
@[simp, grind =]
theorem forwardFDQuot_neg (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot ν (-f) x j = -forwardFDQuot ν f x j := by
  simpa using forwardFDQuot_smul ν (-1) f x j

/-- Negation linearity of `Optimization.forwardFDGrad`. -/
@[simp, grind =]
theorem forwardFDGrad_neg (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (-f) x = -forwardFDGrad ν f x := by
  ext j
  simp

/-- Subtraction linearity of `Optimization.forwardFDGrad`. -/
theorem forwardFDGrad_sub (ν : ℝ) (f h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (f - h) x = forwardFDGrad ν f x - forwardFDGrad ν h x := by
  rw [sub_eq_add_neg, forwardFDGrad_add, forwardFDGrad_neg, sub_eq_add_neg]

/-- Additivity of `Optimization.centralFDQuot` in the objective function. -/
theorem centralFDQuot_add (ν : ℝ) (f h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot ν (f + h) x j = centralFDQuot ν f x j + centralFDQuot ν h x j := by
  simp only [centralFDQuot_def, Pi.add_apply]
  ring

/-- Additivity of `Optimization.centralFDGrad` in the objective function. -/
theorem centralFDGrad_add (ν : ℝ) (f h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (f + h) x = centralFDGrad ν f x + centralFDGrad ν h x := by
  ext j
  exact centralFDQuot_add ν f h x j

/-- Homogeneity of `Optimization.centralFDQuot` under scalar multiplication. -/
theorem centralFDQuot_smul (ν α : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot ν (α • f) x j = α * centralFDQuot ν f x j := by
  simp only [centralFDQuot_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- Homogeneity of `Optimization.centralFDGrad` under scalar multiplication. -/
theorem centralFDGrad_smul (ν α : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (α • f) x = α • centralFDGrad ν f x := by
  ext j
  exact centralFDQuot_smul ν α f x j

/-- Negation linearity of `Optimization.centralFDQuot`. -/
@[simp, grind =]
theorem centralFDQuot_neg (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot ν (-f) x j = -centralFDQuot ν f x j := by
  simpa using centralFDQuot_smul ν (-1) f x j

/-- Negation linearity of `Optimization.centralFDGrad`. -/
@[simp, grind =]
theorem centralFDGrad_neg (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (-f) x = -centralFDGrad ν f x := by
  ext j
  simp

/-- Subtraction linearity of `Optimization.centralFDGrad`. -/
theorem centralFDGrad_sub (ν : ℝ) (f h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (f - h) x = centralFDGrad ν f x - centralFDGrad ν h x := by
  rw [sub_eq_add_neg, centralFDGrad_add, centralFDGrad_neg, sub_eq_add_neg]

/-- Evenness of `Optimization.centralFDQuot` under step-size reflection `ν ↦ -ν`. -/
@[simp, grind =]
theorem centralFDQuot_neg_step (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot (-ν) f x j = centralFDQuot ν f x j := by
  rw [centralFDQuot_def, centralFDQuot_def]
  have hp : x + -ν • clSingle j = x - ν • clSingle j := by rw [neg_smul, ← sub_eq_add_neg]
  have hm : x - -ν • clSingle j = x + ν • clSingle j := by rw [neg_smul, sub_neg_eq_add]
  change (f (x + -ν • clSingle j) - f (x - -ν • clSingle j)) / (2 * -ν) =
    (f (x + ν • clSingle j) - f (x - ν • clSingle j)) / (2 * ν)
  rw [hp, hm, mul_neg, div_neg, ← neg_div, neg_sub]

/-- Evenness of `Optimization.centralFDGrad` under step-size reflection `ν ↦ -ν`. -/
@[simp, grind =]
theorem centralFDGrad_neg_step (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad (-ν) f x = centralFDGrad ν f x := by
  ext j
  exact centralFDQuot_neg_step ν f x j

/-- Exact averaging identity expressing `Optimization.centralFDQuot` as the mean of forward and
backward (`-ν`) difference quotients for every `ν : ℝ`. -/
theorem centralFDQuot_eq_half_add (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    centralFDQuot ν f x j = (forwardFDQuot ν f x j + forwardFDQuot (-ν) f x j) / 2 := by
  by_cases hν : ν = 0
  · subst hν; simp
  · rw [centralFDQuot_def, forwardFDQuot_def, forwardFDQuot_def]
    have hm : x + -ν • clSingle j = x - ν • clSingle j := by rw [neg_smul, ← sub_eq_add_neg]
    change (f (x + ν • clSingle j) - f (x - ν • clSingle j)) / (2 * ν) =
      ((f (x + ν • clSingle j) - f x) / ν + (f (x + -ν • clSingle j) - f x) / -ν) / 2
    rw [hm]
    field_simp
    ring

/-- Exact averaging identity `∇_c^ν f(x) = (1 / 2) • (∇^ν f(x) + ∇^{-ν} f(x))` valid for all
`ν : ℝ`. -/
theorem centralFDGrad_eq_half_smul_add (ν : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν f x = (2 : ℝ)⁻¹ • (forwardFDGrad ν f x + forwardFDGrad (-ν) f x) := by
  ext j
  simp only [centralFDGrad_apply, PiLp.smul_apply, PiLp.add_apply, forwardFDGrad_apply,
    centralFDQuot_eq_half_add, smul_eq_mul]
  ring

end Defs

/-! ### Affine exactness and quadratic bias on `EuclideanSpace ℝ ι` -/

section ExactnessAndSmoothness

variable {ι : Type*} [Fintype ι]

private lemma norm_clSingle (j : ι) : ‖clSingle j‖ = 1 := by
  classical
  rw [clSingle_eq]
  exact EuclideanSpace.orthonormal_single.1 j

private lemma inner_clSingle_right (v : EuclideanSpace ℝ ι) (j : ι) :
    ⟪v, clSingle j⟫ = v j := by
  classical
  rw [clSingle_eq, EuclideanSpace.inner_single_right]
  simp

/-- For any nonzero step size `ν ≠ 0`, `Optimization.forwardFDGrad` recovers the exact slope `a` of
every affine functional `y ↦ ⟪a, y⟫ + c`. -/
theorem forwardFDGrad_inner_add_const {ν : ℝ} (hν : ν ≠ 0) (a : EuclideanSpace ℝ ι) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (fun y ↦ ⟪a, y⟫ + c) x = a := by
  ext j
  rw [forwardFDGrad_apply, forwardFDQuot_def]
  change (⟪a, x + ν • clSingle j⟫ + c - (⟪a, x⟫ + c)) / ν = a j
  rw [inner_add_right, inner_smul_right, inner_clSingle_right]
  field_simp
  ring

/-- For any nonzero step size `ν ≠ 0`, `Optimization.forwardFDGrad` is exact on linear functionals
`y ↦ ⟪a, y⟫`. -/
theorem forwardFDGrad_inner {ν : ℝ} (hν : ν ≠ 0) (a x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (fun y ↦ ⟪a, y⟫) x = a := by
  simpa using forwardFDGrad_inner_add_const hν a 0 x

/-- For any nonzero step size `ν ≠ 0`, `Optimization.centralFDGrad` recovers the exact slope `a` of
every affine functional `y ↦ ⟪a, y⟫ + c`. -/
theorem centralFDGrad_inner_add_const {ν : ℝ} (hν : ν ≠ 0) (a : EuclideanSpace ℝ ι) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (fun y ↦ ⟪a, y⟫ + c) x = a := by
  rw [centralFDGrad_eq_half_smul_add, forwardFDGrad_inner_add_const hν,
    forwardFDGrad_inner_add_const (neg_ne_zero.2 hν)]
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- For any nonzero step size `ν ≠ 0`, `Optimization.centralFDGrad` is exact on linear functionals
`y ↦ ⟪a, y⟫`. -/
theorem centralFDGrad_inner {ν : ℝ} (hν : ν ≠ 0) (a x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (fun y ↦ ⟪a, y⟫) x = a := by
  simpa using centralFDGrad_inner_add_const hν a 0 x

/-- Exact coordinatewise forward finite-difference bias formula on `y ↦ (M / 2) * ‖y‖ ^ 2` for
`ν ≠ 0`: `D_j^ν ((M / 2) ‖·‖²) (x) = M * x j + M * ν / 2`. -/
theorem forwardFDQuot_half_mul_norm_sq {ν : ℝ} (hν : ν ≠ 0) (M : ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    forwardFDQuot ν (fun y : EuclideanSpace ℝ ι ↦ M / 2 * ‖y‖ ^ 2) x j =
      M * x j + M * ν / 2 := by
  rw [forwardFDQuot_def]
  change (M / 2 * ‖x + ν • clSingle j‖ ^ 2 - M / 2 * ‖x‖ ^ 2) / ν = M * x j + M * ν / 2
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_clSingle, mul_one, sq_abs,
    inner_smul_right, inner_clSingle_right]
  field_simp
  ring

/-- Exact forward finite-difference quadratic bias formula: for `ν ≠ 0`,
`∇^ν ((M / 2) ‖·‖²) (x) = M • x + (M * ν / 2) • 1`. -/
theorem forwardFDGrad_half_mul_norm_sq {ν : ℝ} (hν : ν ≠ 0) (M : ℝ) (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (fun y : EuclideanSpace ℝ ι ↦ M / 2 * ‖y‖ ^ 2) x =
      M • x + (M * ν / 2) • WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) := by
  ext j
  rw [forwardFDGrad_apply, forwardFDQuot_half_mul_norm_sq hν]
  simp

/-- Exact forward finite-difference quadratic bias formula written in the canonical basis
`∑ j, EuclideanSpace.single j 1` when `[DecidableEq ι]` is available. -/
theorem forwardFDGrad_half_mul_norm_sq_sum_single [DecidableEq ι] {ν : ℝ} (hν : ν ≠ 0) (M : ℝ)
    (x : EuclideanSpace ℝ ι) :
    forwardFDGrad ν (fun y : EuclideanSpace ℝ ι ↦ M / 2 * ‖y‖ ^ 2) x =
      M • x + (M * ν / 2) • ∑ j : ι, EuclideanSpace.single j (1 : ℝ) := by
  rw [forwardFDGrad_half_mul_norm_sq hν]
  congr 2
  ext k
  rw [PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp

/-- Central finite-difference quadratic exactness: for `ν ≠ 0`,
`∇_c^ν ((M / 2) ‖·‖²) (x) = M • x` with zero step-size bias. -/
theorem centralFDGrad_half_mul_norm_sq {ν : ℝ} (hν : ν ≠ 0) (M : ℝ) (x : EuclideanSpace ℝ ι) :
    centralFDGrad ν (fun y : EuclideanSpace ℝ ι ↦ M / 2 * ‖y‖ ^ 2) x = M • x := by
  rw [centralFDGrad_eq_half_smul_add, forwardFDGrad_half_mul_norm_sq hν,
    forwardFDGrad_half_mul_norm_sq (neg_ne_zero.2 hν)]
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  change 2⁻¹ * (M * x j + M * ν / 2 * 1 + (M * x j + M * -ν / 2 * 1)) = M * x j
  ring

/-! ### Berahas–Cao–Choromanski–Scheinberg smoothness error bounds and consistency -/

private lemma norm_toLp_le_sqrt_card_mul {v : EuclideanSpace ℝ ι} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ j : ι, |v j| ≤ B) :
    ‖v‖ ≤ √(Fintype.card ι) * B := by
  have hsq : ‖v‖ ^ 2 ≤ (√(Fintype.card ι) * B) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ j : ι, v j ^ 2 ≤ ∑ _j : ι, B ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (v j)]) (hv j)
      _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hB)

/-- Local closed-ball coordinatewise forward finite-difference error bound: if `f` has `M`-Lipschitz
gradient `g` on `Metric.closedBall x ν` with `ν > 0`, then `|D_j^ν f(x) - g x j| ≤ (M / 2) * ν`. -/
theorem abs_forwardFDQuot_sub_le_of_isLipschitzGradOn_closedBall {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hf : PaperLib.Optimization.IsLipschitzGradOn M f g (closedBall x ν))
    (hν : 0 < ν) (j : ι) :
    |forwardFDQuot ν f x j - g x j| ≤ M / 2 * ν := by
  have hx : x ∈ closedBall x ν := mem_closedBall_self hν.le
  have hy : x + ν • clSingle j ∈ closedBall x ν := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν.le,
      norm_clSingle, mul_one]
  have hsand := hf.abs_sub_sub_inner_le (convex_closedBall x ν) hx hy
  rw [add_sub_cancel_left, inner_smul_right, inner_clSingle_right, norm_smul,
    Real.norm_of_nonneg hν.le, norm_clSingle, mul_one] at hsand
  have hquot : forwardFDQuot ν f x j - g x j =
      (f (x + ν • clSingle j) - f x - ν * g x j) / ν := by
    rw [forwardFDQuot_def]
    change (f (x + ν • clSingle j) - f x) / ν - g x j = _
    field_simp [hν.ne']
  rw [hquot, abs_div, abs_of_pos hν, div_le_iff₀ hν]
  linarith

/-- Local closed-ball coordinatewise central finite-difference error bound: if `f` has `M`-Lipschitz
gradient `g` on `Metric.closedBall x ν` with `ν > 0`, then
`|D_{c, j}^ν f(x) - g x j| ≤ (M / 2) * ν`. -/
theorem abs_centralFDQuot_sub_le_of_isLipschitzGradOn_closedBall {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hf : PaperLib.Optimization.IsLipschitzGradOn M f g (closedBall x ν))
    (hν : 0 < ν) (j : ι) :
    |centralFDQuot ν f x j - g x j| ≤ M / 2 * ν := by
  have hx : x ∈ closedBall x ν := mem_closedBall_self hν.le
  have hy_pos : x + ν • clSingle j ∈ closedBall x ν := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν.le,
      norm_clSingle, mul_one]
  have hy_neg : x - ν • clSingle j ∈ closedBall x ν := by
    rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hν.le, norm_clSingle, mul_one]
  have hs_pos := hf.abs_sub_sub_inner_le (convex_closedBall x ν) hx hy_pos
  have hs_neg := hf.abs_sub_sub_inner_le (convex_closedBall x ν) hx hy_neg
  rw [add_sub_cancel_left, inner_smul_right, inner_clSingle_right, norm_smul,
    Real.norm_of_nonneg hν.le, norm_clSingle, mul_one] at hs_pos
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, inner_clSingle_right, norm_neg,
    norm_smul, Real.norm_of_nonneg hν.le, norm_clSingle, mul_one] at hs_neg
  have htwo : 0 < 2 * ν := by linarith
  have hquot : centralFDQuot ν f x j - g x j =
      ((f (x + ν • clSingle j) - f x - ν * g x j) -
        (f (x - ν • clSingle j) - f x - -(ν * g x j))) / (2 * ν) := by
    rw [centralFDQuot_def]
    change (f (x + ν • clSingle j) - f (x - ν • clSingle j)) / (2 * ν) - g x j = _
    field_simp [hν.ne']
    ring
  rw [hquot, abs_div, abs_of_pos htwo, div_le_iff₀ htwo]
  have htri := abs_sub (f (x + ν • clSingle j) - f x - ν * g x j)
    (f (x - ν • clSingle j) - f x - -(ν * g x j))
  linarith

/-- Local closed-ball Euclidean `ℓ₂` error bound for `Optimization.forwardFDGrad`: if `f` has
`M`-Lipschitz gradient `g` on `Metric.closedBall x ν` with `ν > 0`, then
`‖∇^ν f(x) - g x‖ ≤ (√|ι| * M / 2) * ν`. -/
theorem norm_forwardFDGrad_sub_le_of_isLipschitzGradOn_closedBall {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hf : PaperLib.Optimization.IsLipschitzGradOn M f g (closedBall x ν))
    (hν : 0 < ν) :
    ‖forwardFDGrad ν f x - g x‖ ≤ √(Fintype.card ι) * M / 2 * ν := by
  have hB : 0 ≤ M / 2 * ν := mul_nonneg (div_nonneg hf.nonneg zero_le_two) hν.le
  have hle := norm_toLp_le_sqrt_card_mul (v := forwardFDGrad ν f x - g x) hB fun j ↦ by
    simpa only [PiLp.sub_apply, forwardFDGrad_apply] using
      abs_forwardFDQuot_sub_le_of_isLipschitzGradOn_closedBall hf hν j
  linarith

/-- Local closed-ball Euclidean `ℓ₂` error bound for `Optimization.centralFDGrad`: if `f` has
`M`-Lipschitz gradient `g` on `Metric.closedBall x ν` with `ν > 0`, then
`‖∇_c^ν f(x) - g x‖ ≤ (√|ι| * M / 2) * ν`. -/
theorem norm_centralFDGrad_sub_le_of_isLipschitzGradOn_closedBall {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hf : PaperLib.Optimization.IsLipschitzGradOn M f g (closedBall x ν))
    (hν : 0 < ν) :
    ‖centralFDGrad ν f x - g x‖ ≤ √(Fintype.card ι) * M / 2 * ν := by
  have hB : 0 ≤ M / 2 * ν := mul_nonneg (div_nonneg hf.nonneg zero_le_two) hν.le
  have hle := norm_toLp_le_sqrt_card_mul (v := centralFDGrad ν f x - g x) hB fun j ↦ by
    simpa only [PiLp.sub_apply, centralFDGrad_apply] using
      abs_centralFDQuot_sub_le_of_isLipschitzGradOn_closedBall hf hν j
  linarith

/-- Local closed-ball `HasGradientAt` specialization of the `ℓ₂` forward finite-difference error
bound on `Metric.closedBall x ν`. -/
theorem norm_forwardFDGrad_sub_le_of_hasGradientAt_closedBall {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hf : ∀ y ∈ closedBall x ν, HasGradientAt f (g y) y)
    (hg : ∀ y ∈ closedBall x ν, ∀ z ∈ closedBall x ν, ‖g y - g z‖ ≤ M * ‖y - z‖)
    (hν : 0 < ν) :
    ‖forwardFDGrad ν f x - g x‖ ≤ √(Fintype.card ι) * M / 2 * ν := by
  by_cases hι : Nonempty ι
  · obtain ⟨j₀⟩ := hι
    have hx : x ∈ closedBall x ν := mem_closedBall_self hν.le
    have hy : x + ν • clSingle j₀ ∈ closedBall x ν := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν.le,
        norm_clSingle, mul_one]
    have hlip := hg (x + ν • clSingle j₀) hy x hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν.le, norm_clSingle, mul_one] at hlip
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hlip) hν
    have hOn : PaperLib.Optimization.IsLipschitzGradOn M f g (closedBall x ν) :=
      PaperLib.Optimization.isLipschitzGradOn_iff.2 ⟨hM, fun y hy' ↦ (hf y hy').hasFDerivAt, hg⟩
    exact norm_forwardFDGrad_sub_le_of_isLipschitzGradOn_closedBall hOn hν
  · rw [not_nonempty_iff] at hι
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [Subsingleton.elim (forwardFDGrad ν f x - g x) 0, norm_zero, hcard]
    simp

/-- Coordinatewise forward finite-difference error bound under global `M`-smoothness
(`TauCeti.HasLipschitzGrad M f g`) and `ν > 0`: `|D_j^ν f(x) - g x j| ≤ (M / 2) * ν`. -/
theorem abs_forwardFDQuot_sub_le {M ν : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : TauCeti.HasLipschitzGrad M f g)
    (x : EuclideanSpace ℝ ι) (hν : 0 < ν) (j : ι) :
    |forwardFDQuot ν f x j - g x j| ≤ M / 2 * ν :=
  abs_forwardFDQuot_sub_le_of_isLipschitzGradOn_closedBall
    ((PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hf).subset
      (subset_univ _)) hν j

/-- Coordinatewise forward finite-difference error bound written explicitly with
`EuclideanSpace.single j 1` and `⟪g x, EuclideanSpace.single j 1⟫`. -/
theorem abs_forwardFDQuot_sub_inner_single_le [DecidableEq ι] {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : TauCeti.HasLipschitzGrad M f g) (x : EuclideanSpace ℝ ι) (hν : 0 < ν) (j : ι) :
    |(f (x + ν • EuclideanSpace.single j 1) - f x) / ν -
      ⟪g x, EuclideanSpace.single j 1⟫| ≤ M / 2 * ν := by
  have hinner : ⟪g x, EuclideanSpace.single j (1 : ℝ)⟫ = g x j := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← forwardFDQuot_eq_div, hinner]
  exact abs_forwardFDQuot_sub_le hf x hν j

/-- Coordinatewise central finite-difference error bound under global `M`-smoothness
(`TauCeti.HasLipschitzGrad M f g`) and `ν > 0`: `|D_{c, j}^ν f(x) - g x j| ≤ (M / 2) * ν`. -/
theorem abs_centralFDQuot_sub_le {M ν : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : TauCeti.HasLipschitzGrad M f g)
    (x : EuclideanSpace ℝ ι) (hν : 0 < ν) (j : ι) :
    |centralFDQuot ν f x j - g x j| ≤ M / 2 * ν :=
  abs_centralFDQuot_sub_le_of_isLipschitzGradOn_closedBall
    ((PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hf).subset
      (subset_univ _)) hν j

/-- Coordinatewise central finite-difference error bound written explicitly with
`EuclideanSpace.single j 1` and `⟪g x, EuclideanSpace.single j 1⟫`. -/
theorem abs_centralFDQuot_sub_inner_single_le [DecidableEq ι] {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : TauCeti.HasLipschitzGrad M f g) (x : EuclideanSpace ℝ ι) (hν : 0 < ν) (j : ι) :
    |(f (x + ν • EuclideanSpace.single j 1) - f (x - ν • EuclideanSpace.single j 1)) / (2 * ν) -
      ⟪g x, EuclideanSpace.single j 1⟫| ≤ M / 2 * ν := by
  have hinner : ⟪g x, EuclideanSpace.single j (1 : ℝ)⟫ = g x j := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← centralFDQuot_eq_div, hinner]
  exact abs_centralFDQuot_sub_le hf x hν j

/-- **Berahas–Cao–Choromanski–Scheinberg forward finite-difference error bound:** under
`TauCeti.HasLipschitzGrad M f g` and `ν > 0`,
`‖∇^ν f(x) - g x‖ ≤ (√|ι| * M / 2) * ν`. -/
theorem norm_forwardFDGrad_sub_le {M ν : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : TauCeti.HasLipschitzGrad M f g)
    (x : EuclideanSpace ℝ ι) (hν : 0 < ν) :
    ‖forwardFDGrad ν f x - g x‖ ≤ √(Fintype.card ι) * M / 2 * ν :=
  norm_forwardFDGrad_sub_le_of_isLipschitzGradOn_closedBall
    ((PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hf).subset
      (subset_univ _)) hν

/-- Euclidean `ℓ₂` central finite-difference error bound under `TauCeti.HasLipschitzGrad M f g` and
`ν > 0`: `‖∇_c^ν f(x) - g x‖ ≤ (√|ι| * M / 2) * ν`. -/
theorem norm_centralFDGrad_sub_le {M ν : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : TauCeti.HasLipschitzGrad M f g)
    (x : EuclideanSpace ℝ ι) (hν : 0 < ν) :
    ‖centralFDGrad ν f x - g x‖ ≤ √(Fintype.card ι) * M / 2 * ν :=
  norm_centralFDGrad_sub_le_of_isLipschitzGradOn_closedBall
    ((PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hf).subset
      (subset_univ _)) hν

/-- Under `TauCeti.HasLipschitzGrad M f g`, Mathlib's Riesz `gradient f` agrees with `g`
everywhere. -/
theorem gradient_eq_of_hasLipschitzGrad {M : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : TauCeti.HasLipschitzGrad M f g)
    (x : EuclideanSpace ℝ ι) :
    gradient f x = g x := by
  have hg : HasGradientAt f (g x) x := hf.hasFDerivAt x
  exact hg.gradient

/-- Specialization of `Optimization.norm_forwardFDGrad_sub_le` to `gradient f x` under
`TauCeti.HasLipschitzGrad M f g`. -/
theorem norm_forwardFDGrad_sub_gradient_le_of_hasLipschitzGrad {M ν : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : TauCeti.HasLipschitzGrad M f g) (x : EuclideanSpace ℝ ι) (hν : 0 < ν) :
    ‖forwardFDGrad ν f x - gradient f x‖ ≤ √(Fintype.card ι) * M / 2 * ν := by
  rw [gradient_eq_of_hasLipschitzGrad hf x]
  exact norm_forwardFDGrad_sub_le hf x hν

/-- Euclidean `ℓ₂` forward finite-difference error bound stated directly in terms of
`Differentiable ℝ f` and `M`-Lipschitzness of `gradient f`: for `ν > 0`,
`‖∇^ν f(x) - gradient f x‖ ≤ (√|ι| * M / 2) * ν`. -/
theorem norm_forwardFDGrad_sub_gradient_le {M ν : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f)
    (hg : ∀ y z : EuclideanSpace ℝ ι, ‖gradient f y - gradient f z‖ ≤ M * ‖y - z‖)
    (x : EuclideanSpace ℝ ι) (hν : 0 < ν) :
    ‖forwardFDGrad ν f x - gradient f x‖ ≤ √(Fintype.card ι) * M / 2 * ν :=
  norm_forwardFDGrad_sub_le_of_hasGradientAt_closedBall
    (fun y _ ↦ (hf y).hasGradientAt) (fun y _ z _ ↦ hg y z) hν

/-- Euclidean `ℓ₂` central finite-difference error bound stated directly in terms of
`Differentiable ℝ f` and `M`-Lipschitzness of `gradient f`: for `ν > 0`,
`‖∇_c^ν f(x) - gradient f x‖ ≤ (√|ι| * M / 2) * ν`. -/
theorem norm_centralFDGrad_sub_gradient_le {M ν : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f)
    (hg : ∀ y z : EuclideanSpace ℝ ι, ‖gradient f y - gradient f z‖ ≤ M * ‖y - z‖)
    (x : EuclideanSpace ℝ ι) (hν : 0 < ν) :
    ‖centralFDGrad ν f x - gradient f x‖ ≤ √(Fintype.card ι) * M / 2 * ν := by
  by_cases hι : Nonempty ι
  · obtain ⟨j₀⟩ := hι
    have hlip := hg (x + ν • clSingle j₀) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν.le, norm_clSingle, mul_one] at hlip
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hlip) hν
    have hSmooth : TauCeti.HasLipschitzGrad M f (gradient f) :=
      TauCeti.hasLipschitzGrad_iff.2 ⟨hM, fun y ↦ (hf y).hasGradientAt.hasFDerivAt, hg⟩
    exact norm_centralFDGrad_sub_le hSmooth x hν
  · rw [not_nonempty_iff] at hι
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [Subsingleton.elim (centralFDGrad ν f x - gradient f x) 0, norm_zero, hcard]
    simp

private lemma tendsto_forwardFDGrad_nhdsNE_zero_of_hasFDerivAt {f : EuclideanSpace ℝ ι → ℝ}
    {g_x x : EuclideanSpace ℝ ι} (hf : HasFDerivAt f (innerSL ℝ g_x) x) :
    Tendsto (fun ν : ℝ ↦ forwardFDGrad ν f x) (𝓝[≠] 0) (𝓝 g_x) := by
  have hcoord : ∀ j : ι, Tendsto (fun ν : ℝ ↦ forwardFDQuot ν f x j) (𝓝[≠] 0) (𝓝 (g_x j)) := by
    intro j
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • clSingle j) (clSingle j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (clSingle j)).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ g_x) (x + (0 : ℝ) • clSingle j) := by
      simpa using hf
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • clSingle j)) (g_x j) 0 := by
      have hc := hf0.comp_hasDerivAt (0 : ℝ) hpath
      simpa [Function.comp_def, inner_clSingle_right] using hc
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hcomp
    refine hslope.congr fun t ↦ ?_
    rw [forwardFDQuot_def]
    change t⁻¹ • (f (x + (0 + t) • clSingle j) - f (x + 0 • clSingle j)) =
      (f (x + t • clSingle j) - f x) / t
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
  have hpi : Tendsto (fun ν : ℝ ↦ (forwardFDQuot ν f x : ι → ℝ)) (𝓝[≠] 0) (𝓝 g_x.ofLp) :=
    tendsto_pi_nhds.2 hcoord
  have hcont : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous
  exact (hcont.tendsto g_x.ofLp).comp hpi

/-- Pointwise right-hand consistency: if `f` has Fréchet derivative `innerSL ℝ g_x` at `x`, then
`∇^ν f(x) → g_x` as `ν → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_forwardFDGrad_nhdsGT_zero_of_hasFDerivAt {f : EuclideanSpace ℝ ι → ℝ}
    {g_x x : EuclideanSpace ℝ ι} (hf : HasFDerivAt f (innerSL ℝ g_x) x) :
    Tendsto (fun ν : ℝ ↦ forwardFDGrad ν f x) (𝓝[>] 0) (𝓝 g_x) :=
  (tendsto_forwardFDGrad_nhdsNE_zero_of_hasFDerivAt hf).mono_left (nhdsGT_le_nhdsNE 0)

/-- Pointwise right-hand consistency for `HasGradientAt`: if `HasGradientAt f g_x x`, then
`∇^ν f(x) → g_x` as `ν → 0⁺`. -/
theorem tendsto_forwardFDGrad_nhdsGT_zero_of_hasGradientAt {f : EuclideanSpace ℝ ι → ℝ}
    {g_x x : EuclideanSpace ℝ ι} (hf : HasGradientAt f g_x x) :
    Tendsto (fun ν : ℝ ↦ forwardFDGrad ν f x) (𝓝[>] 0) (𝓝 g_x) :=
  tendsto_forwardFDGrad_nhdsGT_zero_of_hasFDerivAt hf.hasFDerivAt

/-- Pointwise right-hand consistency for `gradient f x` at any point where `f` is Fréchet
differentiable. -/
theorem tendsto_forwardFDGrad_nhdsGT_zero_gradient {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun ν : ℝ ↦ forwardFDGrad ν f x) (𝓝[>] 0) (𝓝 (gradient f x)) :=
  tendsto_forwardFDGrad_nhdsGT_zero_of_hasGradientAt hf.hasGradientAt

/-- Pointwise right-hand consistency of central differences: if `f` has Fréchet derivative
`innerSL ℝ g_x` at `x`, then `∇_c^ν f(x) → g_x` as `ν → 0⁺`. -/
theorem tendsto_centralFDGrad_nhdsGT_zero_of_hasFDerivAt {f : EuclideanSpace ℝ ι → ℝ}
    {g_x x : EuclideanSpace ℝ ι} (hf : HasFDerivAt f (innerSL ℝ g_x) x) :
    Tendsto (fun ν : ℝ ↦ centralFDGrad ν f x) (𝓝[>] 0) (𝓝 g_x) := by
  have hpos := tendsto_forwardFDGrad_nhdsGT_zero_of_hasFDerivAt hf
  have hneg_map : Tendsto (fun ν : ℝ ↦ -ν) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using tendsto_neg (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      exact neg_ne_zero.2 hν.ne'
  have hneg : Tendsto (fun ν : ℝ ↦ forwardFDGrad (-ν) f x) (𝓝[>] 0) (𝓝 g_x) :=
    (tendsto_forwardFDGrad_nhdsNE_zero_of_hasFDerivAt hf).comp hneg_map
  have havg : Tendsto (fun ν : ℝ ↦ (2 : ℝ)⁻¹ • (forwardFDGrad ν f x + forwardFDGrad (-ν) f x))
      (𝓝[>] 0) (𝓝 ((2 : ℝ)⁻¹ • (g_x + g_x))) :=
    (hpos.add hneg).const_smul (2 : ℝ)⁻¹
  have hsum : (2 : ℝ)⁻¹ • (g_x + g_x) = g_x := by
    ext j
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [hsum] at havg
  exact havg.congr fun ν ↦ (centralFDGrad_eq_half_smul_add ν f x).symm

/-- Pointwise right-hand consistency of central differences for `HasGradientAt`: if
`HasGradientAt f g_x x`, then `∇_c^ν f(x) → g_x` as `ν → 0⁺`. -/
theorem tendsto_centralFDGrad_nhdsGT_zero_of_hasGradientAt {f : EuclideanSpace ℝ ι → ℝ}
    {g_x x : EuclideanSpace ℝ ι} (hf : HasGradientAt f g_x x) :
    Tendsto (fun ν : ℝ ↦ centralFDGrad ν f x) (𝓝[>] 0) (𝓝 g_x) :=
  tendsto_centralFDGrad_nhdsGT_zero_of_hasFDerivAt hf.hasFDerivAt

/-- Joint moving-point consistency under `TauCeti.HasLipschitzGrad M f g`: along any filter or
sequence where `u k → x`, `ν k → 0`, and `0 < ν k` eventually, `∇^{ν k} f(u k) → g x`. -/
theorem tendsto_forwardFDGrad_of_hasLipschitzGrad {α : Type*} {l : Filter α} {M : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : TauCeti.HasLipschitzGrad M f g) {u : α → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    {ν : α → ℝ} (hu : Tendsto u l (𝓝 x)) (hν : Tendsto ν l (𝓝 0))
    (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ forwardFDGrad (ν k) f (u k)) l (𝓝 (g x)) := by
  have herr_zero : Tendsto (fun k ↦ ‖forwardFDGrad (ν k) f (u k) - g (u k)‖) l (𝓝 0) := by
    have hmaj : Tendsto (fun k ↦ √(Fintype.card ι) * M / 2 * ν k) l (𝓝 0) := by
      simpa using hν.const_mul (√(Fintype.card ι) * M / 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [hν_pos] with k hk
    exact norm_forwardFDGrad_sub_le hf (u k) hk
  have hdiff : Tendsto (fun k ↦ forwardFDGrad (ν k) f (u k) - g (u k)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 herr_zero
  have hg_cont : Tendsto (fun k ↦ g (u k)) l (𝓝 (g x)) :=
    (hf.continuous_grad.tendsto x).comp hu
  simpa using hdiff.add hg_cont

/-- Joint moving-point consistency for `Optimization.centralFDGrad` under
`TauCeti.HasLipschitzGrad M f g`. -/
theorem tendsto_centralFDGrad_of_hasLipschitzGrad {α : Type*} {l : Filter α} {M : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : TauCeti.HasLipschitzGrad M f g) {u : α → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    {ν : α → ℝ} (hu : Tendsto u l (𝓝 x)) (hν : Tendsto ν l (𝓝 0))
    (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ centralFDGrad (ν k) f (u k)) l (𝓝 (g x)) := by
  have herr_zero : Tendsto (fun k ↦ ‖centralFDGrad (ν k) f (u k) - g (u k)‖) l (𝓝 0) := by
    have hmaj : Tendsto (fun k ↦ √(Fintype.card ι) * M / 2 * ν k) l (𝓝 0) := by
      simpa using hν.const_mul (√(Fintype.card ι) * M / 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [hν_pos] with k hk
    exact norm_centralFDGrad_sub_le hf (u k) hk
  have hdiff : Tendsto (fun k ↦ centralFDGrad (ν k) f (u k) - g (u k)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 herr_zero
  have hg_cont : Tendsto (fun k ↦ g (u k)) l (𝓝 (g x)) :=
    (hf.continuous_grad.tendsto x).comp hu
  simpa using hdiff.add hg_cont

/-- Joint moving-point consistency stated directly for `gradient f` when `f` is globally
differentiable with `M`-Lipschitz gradient. -/
theorem tendsto_forwardFDGrad_gradient {α : Type*} {l : Filter α} {M : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hg : ∀ y z : EuclideanSpace ℝ ι, ‖gradient f y - gradient f z‖ ≤ M * ‖y - z‖)
    {u : α → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι} {ν : α → ℝ}
    (hu : Tendsto u l (𝓝 x)) (hν : Tendsto ν l (𝓝 0)) (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ forwardFDGrad (ν k) f (u k)) l (𝓝 (gradient f x)) := by
  by_cases hι : Nonempty ι
  · obtain ⟨j₀⟩ := hι
    have hlip := hg (clSingle j₀) 0
    rw [sub_zero, norm_clSingle, mul_one] at hlip
    have hM : 0 ≤ M := (norm_nonneg _).trans hlip
    have hSmooth : TauCeti.HasLipschitzGrad M f (gradient f) :=
      TauCeti.hasLipschitzGrad_iff.2 ⟨hM, fun y ↦ (hf y).hasGradientAt.hasFDerivAt, hg⟩
    exact tendsto_forwardFDGrad_of_hasLipschitzGrad hSmooth hu hν hν_pos
  · rw [not_nonempty_iff] at hι
    exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _

/-- Joint moving-point consistency of `Optimization.centralFDGrad` stated directly for `gradient f`
when `f` is globally differentiable with `M`-Lipschitz gradient. -/
theorem tendsto_centralFDGrad_gradient {α : Type*} {l : Filter α} {M : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hg : ∀ y z : EuclideanSpace ℝ ι, ‖gradient f y - gradient f z‖ ≤ M * ‖y - z‖)
    {u : α → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι} {ν : α → ℝ}
    (hu : Tendsto u l (𝓝 x)) (hν : Tendsto ν l (𝓝 0)) (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ centralFDGrad (ν k) f (u k)) l (𝓝 (gradient f x)) := by
  by_cases hι : Nonempty ι
  · obtain ⟨j₀⟩ := hι
    have hlip := hg (clSingle j₀) 0
    rw [sub_zero, norm_clSingle, mul_one] at hlip
    have hM : 0 ≤ M := (norm_nonneg _).trans hlip
    have hSmooth : TauCeti.HasLipschitzGrad M f (gradient f) :=
      TauCeti.hasLipschitzGrad_iff.2 ⟨hM, fun y ↦ (hf y).hasGradientAt.hasFDerivAt, hg⟩
    exact tendsto_centralFDGrad_of_hasLipschitzGrad hSmooth hu hν hν_pos
  · rw [not_nonempty_iff] at hι
    exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _

end ExactnessAndSmoothness

/-! ### Two-dimensional tightness and step-size sharpness witnesses -/

section Witnesses

/-- For every `0 ≤ M`, the scaled isotropic quadratic `y ↦ (M / 2) * ‖y‖ ^ 2` on
`EuclideanSpace ℝ ι` is globally `M`-smooth with gradient `y ↦ M • y`. -/
theorem hasLipschitzGrad_half_mul_norm_sq {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 ≤ M) :
    TauCeti.HasLipschitzGrad M (fun y : EuclideanSpace ℝ ι ↦ M / 2 * ‖y‖ ^ 2)
      (fun y ↦ M • y) := by
  have h1 := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ ι)
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨hM, fun y ↦ ?_, fun y z ↦ ?_⟩
  · have hd := (h1.hasFDerivAt y).const_smul M
    have hfun : (fun w : EuclideanSpace ℝ ι ↦ M / 2 * ‖w‖ ^ 2) =
        M • (fun w : EuclideanSpace ℝ ι ↦ ‖w‖ ^ 2 / 2) := by
      ext w
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    refine hd.congr_fderiv ?_
    ext v
    simp [id_eq]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hM]

/-- Tightness witness on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): for all `M ≥ 0`, `ν > 0`, and
`x ∈ ℝ²`, the isotropic quadratic `f(y) = (M / 2) * ‖y‖ ^ 2` achieves exact equality
`‖∇^ν f(x) - M • x‖ = (√2 * M / 2) * ν` in the Berahas–Cao–Choromanski–Scheinberg bound. -/
theorem norm_forwardFDGrad_half_mul_norm_sq_sub_eq_fin_two {M ν : ℝ} (hM : 0 ≤ M) (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖forwardFDGrad ν (fun y : EuclideanSpace ℝ (Fin 2) ↦ M / 2 * ‖y‖ ^ 2) x - M • x‖ =
      √2 * M / 2 * ν := by
  rw [forwardFDGrad_half_mul_norm_sq hν.ne', add_sub_cancel_left]
  have hnonneg : 0 ≤ √2 * M / 2 * ν := by positivity
  have hsq : ‖(M * ν / 2) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 =
      (√2 * M / 2 * ν) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_one]
    calc
      (M * ν / 2) ^ 2 + (M * ν / 2) ^ 2 = 2 * (M / 2 * ν) ^ 2 := by ring
      _ = √2 ^ 2 * (M / 2 * ν) ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = (√2 * M / 2 * ν) ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).1 hsq

/-- Tightness witness on `ℝ²` stated directly against `gradient`: for all `M ≥ 0`, `ν > 0`, and
`x ∈ ℝ²`, `‖∇^ν ((M / 2) ‖·‖²)(x) - gradient ((M / 2) ‖·‖²) x‖ = (√2 * M / 2) * ν`. -/
theorem norm_forwardFDGrad_half_mul_norm_sq_sub_gradient_eq_fin_two {M ν : ℝ} (hM : 0 ≤ M)
    (hν : 0 < ν) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖forwardFDGrad ν (fun y : EuclideanSpace ℝ (Fin 2) ↦ M / 2 * ‖y‖ ^ 2) x -
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ M / 2 * ‖y‖ ^ 2) x‖ =
      √2 * M / 2 * ν := by
  rw [gradient_eq_of_hasLipschitzGrad (hasLipschitzGrad_half_mul_norm_sq hM) x]
  exact norm_forwardFDGrad_half_mul_norm_sq_sub_eq_fin_two hM hν x

/-- Sharpness of `ν > 0` on `ℝ²`: there exist a `1`-smooth quadratic `f` with gradient `g` and a
point `x ∈ ℝ²` at which `ν = 0` strictly violates `‖∇^ν f(x) - g x‖ ≤ (√2 * M / 2) * ν` for both
the forward and central finite-difference gradient estimators. -/
theorem exists_fin_two_forwardFDGrad_zero_step_gt :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      TauCeti.HasLipschitzGrad 1 f g ∧
        √2 * (1 : ℝ) / 2 * 0 < ‖forwardFDGrad 0 f x - g x‖ ∧
        √2 * (1 : ℝ) / 2 * 0 < ‖centralFDGrad 0 f x - g x‖ := by
  refine ⟨fun y ↦ 1 / 2 * ‖y‖ ^ 2, fun y ↦ (1 : ℝ) • y, EuclideanSpace.single 0 1,
    hasLipschitzGrad_half_mul_norm_sq zero_le_one, ?_, ?_⟩
  · have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 0
    simp [hnorm]
  · have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 0
    simp [hnorm]

end Witnesses

end Optimization

end
