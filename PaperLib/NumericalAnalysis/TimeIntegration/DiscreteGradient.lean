/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Unified Hilbert and Euclidean Discrete Gradients
Canonical Hilbert-space, normed-space, and Euclidean (`Fin n → ℝ` / `EuclideanSpace ℝ (Fin d)`)
discrete-gradient infrastructure under standard Lean axioms, unifying:

1. **Hilbert-space discrete gradient predicates** (`PaperLib.NumericalAnalysis`):
   `IsHilbertDiscreteGrad`, `IsHilbertConsistentDiscreteGrad`,
   `IsHilbertTwoPointDiscreteGrad`, `IsSymmetricHilbertTwoPointDiscreteGrad`, algebraic closure,
   continuity-implies-consistency, and 1D scalar uniqueness.
2. **Canonical discrete gradient constructions** (`PaperLib.NumericalAnalysis`):
   - Averaged Vector Field chord operator `avfChord` on real normed spaces, time-symmetry, affine
     equivariance, discrete chain rule, and `C¹` / `HasFDerivAt` verification.
   - Gonzalez midpoint discrete gradient `hilbertGonzalezDiscreteGrad` on real Hilbert spaces,
     unconditional directionality, and linearity/quadratic exactness.
   - Euclidean Itoh–Abe coordinate increment discrete gradient `euclidItohAbeDiscreteGrad`.
3. **Euclidean (`Fin n → ℝ`) skew-gradient infrastructure** (`NumericalAnalysis`):
   `IsDiscreteGradient`, `IsLinearGradientPreserving`, `IsDiscreteSkewGradientStep`,
   `avgDiscreteGradient`, `midpointDiscreteGradient` (factored onto `hilbertGonzalezDiscreteGrad`),
   `coordHybrid`, `coordDiscreteGradient`, bridges between Hilbert and Euclidean formulations, and
   non-degenerate coupled quartic witnesses.

## References
- R. I. McLachlan, G. R. W. Quispel, and N. Robidoux, *Geometric integration using discrete
  gradients*, Philos. Trans. R. Soc. Lond. Ser. A Math. Phys. Eng. Sci. **357** (1999), no. 1754,
  1021–1045, doi:10.1098/rsta.1999.0363.
- O. Gonzalez, *Time integration and discrete Hamiltonian systems*, J. Nonlinear Sci. **6**
  (1996), no. 5, 449–467, doi:10.1007/BF02440162.
- T. Itoh and K. Abe, *Hamiltonian-conserving discrete canonical equations based on variational
  difference quotients*, J. Comput. Phys. **76** (1988), no. 1, 85–102,
  doi:10.1016/0021-9991(88)90132-5.
- G. R. W. Quispel and D. I. McLaren, *A new class of energy-preserving numerical integration
  methods*, J. Phys. A **41** (2008), no. 4, 045206, doi:10.1088/1751-8113/41/4/045206.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, 2nd ed., Springer-Verlag, Berlin, 2006,
  doi:10.1007/3-540-30666-8.
* Alexandre Anahory Simoes, David Martín de Diego, Bernhard Maschke, *Discrete gradient methods
  for irreversible port-Hamiltonian systems*, arXiv:2303.08034 (2023) (source licensed under CC
  BY 4.0). -/

public section

open scoped InnerProductSpace Matrix Topology

namespace PaperLib.NumericalAnalysis

/-! ### Canonical Hilbert-Space Discrete Gradient Predicates -/

section HilbertCore

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical discrete chain-rule (mean-value / secant) predicate on a real inner product space:
`dg` satisfies `⟪dg x y, y - x⟫_ℝ = E y - E x` for all `x, y : H`. -/
@[expose] def IsHilbertDiscreteGrad (E : H → ℝ) (dg : H → H → H) : Prop :=
  ∀ x y : H, ⟪dg x y, y - x⟫_ℝ = E y - E x

theorem isHilbertDiscreteGrad_def (E : H → ℝ) (dg : H → H → H) :
    IsHilbertDiscreteGrad E dg = ∀ x y : H, ⟪dg x y, y - x⟫_ℝ = E y - E x := rfl

@[grind =]
theorem isHilbertDiscreteGrad_iff {E : H → ℝ} {dg : H → H → H} :
    IsHilbertDiscreteGrad E dg ↔ ∀ x y : H, ⟪dg x y, y - x⟫_ℝ = E y - E x := Iff.rfl

theorem IsHilbertDiscreteGrad.inner_sub {E : H → ℝ} {dg : H → H → H}
    (hdg : IsHilbertDiscreteGrad E dg) (x y : H) : ⟪dg x y, y - x⟫_ℝ = E y - E x :=
  hdg x y

theorem isHilbertDiscreteGrad_const (c : ℝ) :
    IsHilbertDiscreteGrad (fun _ : H ↦ c) (fun _ _ ↦ 0) := fun x y ↦ by simp

theorem IsHilbertDiscreteGrad.add {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsHilbertDiscreteGrad E₁ g₁) (h₂ : IsHilbertDiscreteGrad E₂ g₂) :
    IsHilbertDiscreteGrad (fun z ↦ E₁ z + E₂ z) (fun x y ↦ g₁ x y + g₂ x y) :=
  fun x y ↦ by rw [inner_add_left, h₁ x y, h₂ x y]; ring

theorem IsHilbertDiscreteGrad.sub {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsHilbertDiscreteGrad E₁ g₁) (h₂ : IsHilbertDiscreteGrad E₂ g₂) :
    IsHilbertDiscreteGrad (fun z ↦ E₁ z - E₂ z) (fun x y ↦ g₁ x y - g₂ x y) :=
  fun x y ↦ by rw [inner_sub_left, h₁ x y, h₂ x y]; ring

theorem IsHilbertDiscreteGrad.smul (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertDiscreteGrad E g) :
    IsHilbertDiscreteGrad (fun z ↦ c * E z) (fun x y ↦ c • g x y) :=
  fun x y ↦ by rw [real_inner_smul_left, h x y]; ring

theorem IsHilbertDiscreteGrad.neg {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertDiscreteGrad E g) :
    IsHilbertDiscreteGrad (fun z ↦ -E z) (fun x y ↦ -g x y) :=
  fun x y ↦ by rw [inner_neg_left, h x y]; ring

theorem IsHilbertDiscreteGrad.const_add (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertDiscreteGrad E g) : IsHilbertDiscreteGrad (fun z ↦ c + E z) g :=
  fun x y ↦ by rw [h x y]; ring

theorem IsHilbertDiscreteGrad.add_const (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertDiscreteGrad E g) : IsHilbertDiscreteGrad (fun z ↦ E z + c) g :=
  fun x y ↦ by rw [h x y]; ring

end HilbertCore

section HilbertConsistency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Diagonal consistency of a Hilbert-space discrete gradient: `dg x x = gradient E x`. -/
@[expose] def IsHilbertConsistentDiscreteGrad (E : H → ℝ) (dg : H → H → H) : Prop :=
  ∀ x : H, dg x x = gradient E x

theorem isHilbertConsistentDiscreteGrad_def (E : H → ℝ) (dg : H → H → H) :
    IsHilbertConsistentDiscreteGrad E dg = ∀ x : H, dg x x = gradient E x := rfl

@[grind =]
theorem isHilbertConsistentDiscreteGrad_iff {E : H → ℝ} {dg : H → H → H} :
    IsHilbertConsistentDiscreteGrad E dg ↔ ∀ x : H, dg x x = gradient E x := Iff.rfl

theorem IsHilbertConsistentDiscreteGrad.apply {E : H → ℝ} {dg : H → H → H}
    (hdg : IsHilbertConsistentDiscreteGrad E dg) (x : H) : dg x x = gradient E x := hdg x

/-- Any discrete gradient `dg` of `E` continuous in its second argument at `x` yields
`HasGradientAt E (dg x x) x`. -/
theorem hasGradientAt_of_isHilbertDiscreteGrad_continuousAt {E : H → ℝ} {dg : H → H → H}
    (hdg : IsHilbertDiscreteGrad E dg) {x : H} (hcont : ContinuousAt (fun y ↦ dg x y) x) :
    HasGradientAt E (dg x x) x := by
  refine hasGradientAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have hball : ∀ᶠ y in 𝓝 x, ‖dg x y - dg x x‖ ≤ c := by
    filter_upwards [hcont.tendsto (Metric.closedBall_mem_nhds (dg x x) hc)] with y hy
    simpa [dist_eq_norm] using hy
  filter_upwards [hball] with y hy
  have hdiff : E y - E x - ⟪dg x x, y - x⟫_ℝ = ⟪dg x y - dg x x, y - x⟫_ℝ := by
    rw [inner_sub_left, hdg x y]
  rw [hdiff, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

/-- Continuity along the diagonal implies consistency of a discrete gradient. -/
theorem isHilbertConsistentDiscreteGrad_of_continuousAt {E : H → ℝ} {dg : H → H → H}
    (hdg : IsHilbertDiscreteGrad E dg) (hcont : ∀ x : H, ContinuousAt (fun y ↦ dg x y) x) :
    IsHilbertConsistentDiscreteGrad E dg :=
  fun x ↦ (hasGradientAt_of_isHilbertDiscreteGrad_continuousAt hdg (hcont x)).gradient.symm

theorem isHilbertConsistentDiscreteGrad_const (c : ℝ) :
    IsHilbertConsistentDiscreteGrad (fun _ : H ↦ c) (fun _ _ ↦ 0) := fun x ↦ by simp

theorem IsHilbertConsistentDiscreteGrad.add {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsHilbertConsistentDiscreteGrad E₁ g₁) (h₂ : IsHilbertConsistentDiscreteGrad E₂ g₂)
    (d₁ : Differentiable ℝ E₁) (d₂ : Differentiable ℝ E₂) :
    IsHilbertConsistentDiscreteGrad (fun z ↦ E₁ z + E₂ z) (fun x y ↦ g₁ x y + g₂ x y) :=
  fun x ↦ by change g₁ x x + g₂ x x = gradient (E₁ + E₂) x
             rw [TauCeti.gradient_add (d₁ x) (d₂ x), h₁ x, h₂ x]

theorem IsHilbertConsistentDiscreteGrad.sub {E₁ E₂ : H → ℝ} {g₁ g₂ : H → H → H}
    (h₁ : IsHilbertConsistentDiscreteGrad E₁ g₁) (h₂ : IsHilbertConsistentDiscreteGrad E₂ g₂)
    (d₁ : Differentiable ℝ E₁) (d₂ : Differentiable ℝ E₂) :
    IsHilbertConsistentDiscreteGrad (fun z ↦ E₁ z - E₂ z) (fun x y ↦ g₁ x y - g₂ x y) :=
  fun x ↦ by change g₁ x x - g₂ x x = gradient (E₁ - E₂) x
             rw [TauCeti.gradient_sub (d₁ x) (d₂ x), h₁ x, h₂ x]

theorem IsHilbertConsistentDiscreteGrad.smul (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertConsistentDiscreteGrad E g) :
    IsHilbertConsistentDiscreteGrad (fun z ↦ c * E z) (fun x y ↦ c • g x y) :=
  fun x ↦ by change c • g x x = gradient (c • E) x
             rw [TauCeti.gradient_const_smul, RCLike.conj_to_real, h x]

theorem IsHilbertConsistentDiscreteGrad.neg {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertConsistentDiscreteGrad E g) :
    IsHilbertConsistentDiscreteGrad (fun z ↦ -E z) (fun x y ↦ -g x y) :=
  fun x ↦ by change -g x x = gradient (-E) x; rw [TauCeti.gradient_neg, h x]

theorem IsHilbertConsistentDiscreteGrad.const_add (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertConsistentDiscreteGrad E g) :
    IsHilbertConsistentDiscreteGrad (fun z ↦ c + E z) g :=
  fun x ↦ by rw [h x, gradient, gradient, fderiv_const_add c]

theorem IsHilbertConsistentDiscreteGrad.add_const (c : ℝ) {E : H → ℝ} {g : H → H → H}
    (h : IsHilbertConsistentDiscreteGrad E g) :
    IsHilbertConsistentDiscreteGrad (fun z ↦ E z + c) g :=
  fun x ↦ by rw [h x, gradient, gradient, fderiv_add_const c]

end HilbertConsistency

section HilbertScalarUniqueness

/-- **1D scalar uniqueness**: any discrete gradient `dg` of `E : ℝ → ℝ` equals
`(E y - E x) / (y - x)` whenever `y ≠ x`. -/
theorem IsHilbertDiscreteGrad.real_eq_div {E : ℝ → ℝ} {dg : ℝ → ℝ → ℝ}
    (hdg : IsHilbertDiscreteGrad E dg) {x y : ℝ} (hyx : y ≠ x) :
    dg x y = (E y - E x) / (y - x) := by
  have hinner := hdg x y
  rw [RCLike.inner_apply, RCLike.conj_to_real] at hinner
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hyx) (by linarith)

theorem isHilbertDiscreteGrad_real_iff {E : ℝ → ℝ} {dg : ℝ → ℝ → ℝ} :
    IsHilbertDiscreteGrad E dg ↔ ∀ x y : ℝ, y ≠ x → dg x y = (E y - E x) / (y - x) := by
  refine ⟨fun hdg _ _ hyx ↦ hdg.real_eq_div hyx, fun h x y ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [h x y hyx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hyx)]

theorem isHilbertDiscreteGrad_real_unique {E : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    (h₁ : IsHilbertDiscreteGrad E g₁) (h₂ : IsHilbertDiscreteGrad E g₂)
    {x y : ℝ} (hyx : y ≠ x) : g₁ x y = g₂ x y := by
  rw [h₁.real_eq_div hyx, h₂.real_eq_div hyx]

end HilbertScalarUniqueness

section HilbertTwoPoint

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two-point discrete gradient predicate with explicit gradient field `gradE : H → H` on a real
inner product space: secant identity `⟪dg x y, y - x⟫_ℝ = E y - E x` and consistency
`dg x x = gradE x`. -/
@[expose] def IsHilbertTwoPointDiscreteGrad (E : H → ℝ) (gradE : H → H)
    (dg : H → H → H) : Prop :=
  IsHilbertDiscreteGrad E dg ∧ ∀ x : H, dg x x = gradE x

theorem isHilbertTwoPointDiscreteGrad_def (E : H → ℝ) (gradE : H → H) (dg : H → H → H) :
    IsHilbertTwoPointDiscreteGrad E gradE dg =
      (IsHilbertDiscreteGrad E dg ∧ ∀ x : H, dg x x = gradE x) := rfl

@[grind =]
theorem isHilbertTwoPointDiscreteGrad_iff {E : H → ℝ} {gradE : H → H} {dg : H → H → H} :
    IsHilbertTwoPointDiscreteGrad E gradE dg ↔
      IsHilbertDiscreteGrad E dg ∧ ∀ x : H, dg x x = gradE x := Iff.rfl

theorem IsHilbertTwoPointDiscreteGrad.toHilbertDiscreteGrad {E : H → ℝ} {gradE : H → H}
    {dg : H → H → H} (hdg : IsHilbertTwoPointDiscreteGrad E gradE dg) :
    IsHilbertDiscreteGrad E dg := hdg.1
theorem IsHilbertTwoPointDiscreteGrad.secant {E : H → ℝ} {gradE : H → H} {dg : H → H → H}
    (hdg : IsHilbertTwoPointDiscreteGrad E gradE dg) (x y : H) :
    ⟪dg x y, y - x⟫_ℝ = E y - E x := hdg.1 x y
theorem IsHilbertTwoPointDiscreteGrad.consistent {E : H → ℝ} {gradE : H → H} {dg : H → H → H}
    (hdg : IsHilbertTwoPointDiscreteGrad E gradE dg) (x : H) : dg x x = gradE x := hdg.2 x

/-- Symmetric two-point discrete gradient predicate: `IsHilbertTwoPointDiscreteGrad` plus swap
symmetry `dg y x = dg x y`. -/
@[expose] def IsSymmetricHilbertTwoPointDiscreteGrad (E : H → ℝ) (gradE : H → H)
    (dg : H → H → H) : Prop :=
  IsHilbertTwoPointDiscreteGrad E gradE dg ∧ ∀ x y : H, dg y x = dg x y

theorem isSymmetricHilbertTwoPointDiscreteGrad_def (E : H → ℝ) (gradE : H → H)
    (dg : H → H → H) :
    IsSymmetricHilbertTwoPointDiscreteGrad E gradE dg =
      (IsHilbertTwoPointDiscreteGrad E gradE dg ∧ ∀ x y : H, dg y x = dg x y) := rfl

@[grind =]
theorem isSymmetricHilbertTwoPointDiscreteGrad_iff {E : H → ℝ} {gradE : H → H}
    {dg : H → H → H} :
    IsSymmetricHilbertTwoPointDiscreteGrad E gradE dg ↔
      IsHilbertTwoPointDiscreteGrad E gradE dg ∧ ∀ x y : H, dg y x = dg x y := Iff.rfl

theorem IsSymmetricHilbertTwoPointDiscreteGrad.toTwoPoint {E : H → ℝ} {gradE : H → H}
    {dg : H → H → H} (hdg : IsSymmetricHilbertTwoPointDiscreteGrad E gradE dg) :
    IsHilbertTwoPointDiscreteGrad E gradE dg := hdg.1
theorem IsSymmetricHilbertTwoPointDiscreteGrad.swap {E : H → ℝ} {gradE : H → H}
    {dg : H → H → H} (hdg : IsSymmetricHilbertTwoPointDiscreteGrad E gradE dg) (x y : H) :
    dg y x = dg x y := hdg.2 x y

end HilbertTwoPoint

section SharedGradientCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[simp]
lemma gradient_inner_right (a x : H) : gradient (fun u ↦ ⟪u, a⟫_ℝ) x = a := by
  have h : (fun u ↦ ⟪u, a⟫_ℝ) = fun u ↦ ⟪a, u⟫_ℝ := funext fun u ↦ real_inner_comm a u
  rw [h, TauCeti.gradient_inner_const_left]

theorem gradient_inner_add_const (a : H) (c : ℝ) (z : H) :
    gradient (fun u : H ↦ ⟪a, u⟫_ℝ + c) z = a := by
  rw [TauCeti.gradient_add_const, TauCeti.gradient_inner_const_left]

theorem gradient_quadratic_affine {M : H →L[ℝ] H} (hM : (M : H →ₗ[ℝ] H).IsSymmetric)
    (b : H) (c : ℝ) (z : H) :
    gradient (fun u : H ↦ (1 / 2 : ℝ) * ⟪u, M u⟫_ℝ + ⟪b, u⟫_ℝ + c) z = M z + b := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  have hq : HasFDerivAt (fun u : H ↦ ⟪u, M u⟫_ℝ) _ z :=
    (hasFDerivAt_id z).inner ℝ M.hasFDerivAt
  have hlin : HasFDerivAt (fun u : H ↦ ⟪b, u⟫_ℝ) (innerSL ℝ b) z := (innerSL ℝ b).hasFDerivAt
  refine (((hq.const_mul (1 / 2 : ℝ)).add hlin).add_const c).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, id_eq]
  rw [inner_add_left, hM.apply_clm z v, real_inner_comm (M v) z, hM.apply_clm v z]; ring

private theorem isSelfAdjoint_isSymmetric {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) :
    (A : H →ₗ[ℝ] H).IsSymmetric := fun u v ↦ by
  simpa [hA.adjoint_eq] using ContinuousLinearMap.adjoint_inner_left A v u

theorem gradient_quadratic (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (x : H) :
    gradient (fun u ↦ (1 / 2 : ℝ) * ⟪u, A u⟫_ℝ) x = A x := by
  simpa using gradient_quadratic_affine (isSelfAdjoint_isSymmetric hA) 0 0 x

/-- Unconditional identification between the `EuclideanSpace ℝ (Fin n)` gradient of
`fun u ↦ H u.ofLp` and `Dynamics.grad H` on `Fin n → ℝ`. -/
theorem euclid_gradient_comp_ofLp {n : ℕ} (H : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    gradient (fun u : EuclideanSpace ℝ (Fin n) ↦ H u.ofLp) (WithLp.toLp 2 z) =
      WithLp.toLp 2 (Dynamics.grad H z) := by
  ext i
  exact TauCeti.gradient_comp_ofLp_apply H (WithLp.toLp 2 z) i

theorem euclid_gradient_apply_eq_partialDeriv {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin d → ℝ) (i : Fin d) :
    gradient E (WithLp.toLp 2 z) i = Dynamics.partialDeriv i (E ∘ WithLp.toLp 2) z := by
  have hcomp : (fun u : EuclideanSpace ℝ (Fin d) ↦ (E ∘ WithLp.toLp 2) u.ofLp) = E :=
    funext fun u ↦ rfl
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i)
    (euclid_gradient_comp_ofLp (E ∘ WithLp.toLp 2) z)
  rw [hcomp] at h; simpa [Dynamics.grad_apply] using h

end SharedGradientCalculus

section CanonicalAVF

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical averaged vector field chord integral
`∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x')` on any real normed space. -/
@[expose] noncomputable def avfChord (f : E → E) (x x' : E) : E :=
  ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x')

theorem avfChord_def (f : E → E) :
    avfChord f = fun x x' ↦ ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x') := rfl
theorem avfChord_apply (f : E → E) (x x' : E) :
    avfChord f x x' = ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x') := rfl

@[simp, grind =]
theorem avfChord_self [CompleteSpace E] (f : E → E) (x : E) : avfChord f x x = f x := by
  rw [avfChord_apply, show (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x)) = fun _ ↦ f x from
    funext fun ξ ↦ by rw [← add_smul, sub_add_cancel, one_smul],
    intervalIntegral.integral_const, sub_zero, one_smul]

theorem avfChord_pi_apply {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : (ι → F) → (ι → F)} {x x' : ι → F}
    (hf : IntervalIntegrable (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1)
    (i : ι) : avfChord f x x' i = ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x') i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ F) i).intervalIntegral_comp_comm hf).symm

theorem avfChord_comm (f : E → E) (x x' : E) : avfChord f x' x = avfChord f x x' := by
  have hsub : (fun ξ : ℝ ↦ f ((1 - ξ) • x' + ξ • x)) =
      fun ξ : ℝ ↦ f ((1 - (1 - ξ)) • x + (1 - ξ) • x') :=
    funext fun ξ ↦ by rw [sub_sub_cancel, add_comm]
  rw [avfChord_apply, hsub,
    intervalIntegral.integral_comp_sub_left (fun t ↦ f ((1 - t) • x + t • x')) 1]
  simp [avfChord_apply]

theorem avfChord_eq_add_smul_sub (f : E → E) (x y : E) :
    avfChord f x y = ∫ t in (0 : ℝ)..1, f (x + t • (y - x)) :=
  intervalIntegral.integral_congr fun t _ ↦ by congr 1; module

end Normed

section NormedComplete

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem avfChord_comp_affine (A : E →L[ℝ] F) (b : F) {f : E → E} {g : F → F}
    (hfg : ∀ z : E, g (A z + b) = A (f z)) {x x' : E}
    (hf : IntervalIntegrable (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1) :
    avfChord g (A x + b) (A x' + b) = A (avfChord f x x') := by
  have hchord : ∀ ξ : ℝ,
      (1 - ξ) • (A x + b) + ξ • (A x' + b) = A ((1 - ξ) • x + ξ • x') + b := fun ξ ↦ by
    rw [smul_add, smul_add, map_add, map_smul, map_smul]
    have hb : (1 - ξ) • b + ξ • b = b := by rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - ξ) • A x + (1 - ξ) • b + (ξ • A x' + ξ • b)
        = ((1 - ξ) • A x + ξ • A x') + ((1 - ξ) • b + ξ • b) := by abel
      _ = (1 - ξ) • A x + ξ • A x' + b := by rw [hb]
  rw [avfChord_apply, avfChord_apply]; simp_rw [hchord, hfg]
  exact A.intervalIntegral_comp_comm hf

theorem avfChord_comp_affine_of_continuous (A : E →L[ℝ] F) (b : F) {f : E → E} {g : F → F}
    (hfg : ∀ z : E, g (A z + b) = A (f z)) (hf : Continuous f) (x x' : E) :
    avfChord g (A x + b) (A x' + b) = A (avfChord f x x') :=
  avfChord_comp_affine A b hfg ((hf.comp (by fun_prop)).intervalIntegrable 0 1)

private lemma intervalIntegral_id_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
    fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
  norm_num

theorem avfChord_affine (L : E →L[ℝ] E) (c x x' : E) :
    avfChord (fun z ↦ L z + c) x x' = L ((1 / 2 : ℝ) • (x + x')) + c := by
  have hiL : IntervalIntegrable (fun ξ : ℝ ↦ L ((1 - ξ) • x + ξ • x'))
      MeasureTheory.volume 0 1 := (L.continuous.comp (by fun_prop)).intervalIntegrable 0 1
  have hic : IntervalIntegrable (fun _ : ℝ ↦ c) MeasureTheory.volume 0 1 := intervalIntegrable_const
  have hint_chord : ∫ ξ in (0 : ℝ)..1, ((1 - ξ) • x + ξ • x') = (1 / 2 : ℝ) • (x + x') := by
    have hi_one_sub : ∫ ξ in (0 : ℝ)..1, (1 - ξ) = 1 / 2 := by
      simpa [intervalIntegral_id_zero_one] using
        intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) 1 (a := 0) (b := 1)
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun ξ : ℝ ↦ (1 - ξ) • x).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun ξ : ℝ ↦ ξ • x').intervalIntegrable 0 1),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      hi_one_sub, intervalIntegral_id_zero_one, smul_add]
  rw [avfChord_apply, intervalIntegral.integral_add hiL hic,
    L.intervalIntegral_comp_comm ((by fun_prop : Continuous fun ξ : ℝ ↦
      (1 - ξ) • x + ξ • x').intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, one_smul, hint_chord]

end NormedComplete

section HilbertAVF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem inner_avfChord_of_hasFDerivAt {E : H → ℝ} {gradE : H → H} {x y : H}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt E (innerSL ℝ (gradE ((1 - t) • x + t • y))) ((1 - t) • x + t • y))
    (hcont : ContinuousOn (fun t : ℝ ↦ gradE ((1 - t) • x + t • y)) (Set.Icc (0 : ℝ) 1)) :
    ⟪avfChord gradE x y, y - x⟫_ℝ = E y - E x := by
  let γ : ℝ → H := fun t ↦ (1 - t) • x + t • y
  have hint : IntervalIntegrable (fun t : ℝ ↦ gradE (γ t)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hcomm : ⟪avfChord gradE x y, y - x⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪gradE (γ t), y - x⟫_ℝ := by
    rw [avfChord_apply, real_inner_comm]
    change innerSL ℝ (y - x) (∫ t in (0 : ℝ)..1, gradE (γ t)) = _
    rw [← (innerSL ℝ (y - x)).intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [innerSL_apply_apply, real_inner_comm]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ E (γ s)) ⟪gradE (γ t), y - x⟫_ℝ t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t := by
      simpa using (hasDerivAt_id t).smul_const y
    have hγ : HasDerivAt γ (y - x) t := by
      convert h1.add h2 using 1; rw [neg_one_smul, one_smul, neg_add_eq_sub]
    have hcomp := (hdiff t (Set.uIcc_of_le (α := ℝ) zero_le_one ▸ ht)).comp_hasDerivAt t hγ
    simpa [Function.comp_def, γ, innerSL_apply_apply] using hcomp
  have hint_sc : IntervalIntegrable (fun t : ℝ ↦ ⟪gradE (γ t), y - x⟫_ℝ)
      MeasureTheory.volume 0 1 := by
    refine ((innerSL ℝ (y - x)).continuous.comp_continuousOn hcont |>.congr fun t _ ↦ ?_)
      |>.intervalIntegrable_of_Icc zero_le_one
    rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sc]; simp [γ]

/-- Pointwise discrete chain rule for `avfChord (gradient E)` along a differentiable segment. -/
theorem inner_avfChord_gradient_sub {E : H → ℝ} {x y : H}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ E (x + t • (y - x)))
    (hcont : ContinuousOn (fun t : ℝ ↦ gradient E (x + t • (y - x))) (Set.Icc (0 : ℝ) 1)) :
    ⟪avfChord (gradient E) x y, y - x⟫_ℝ = E y - E x := by
  have hpt : ∀ t : ℝ, (1 - t) • x + t • y = x + t • (y - x) := fun t ↦ by module
  refine inner_avfChord_of_hasFDerivAt ?_ ?_
  · intro t ht; rw [hpt t]; exact hasGradientAt_iff_hasFDerivAt.mp (hdiff t ht).hasGradientAt
  · simpa only [hpt] using hcont

theorem isHilbertDiscreteGrad_avfChord_of_differentiableOn {E : H → ℝ}
    (hdiff : ∀ x y : H, ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ E (x + t • (y - x)))
    (hcont : ∀ x y : H,
      ContinuousOn (fun t : ℝ ↦ gradient E (x + t • (y - x))) (Set.Icc (0 : ℝ) 1)) :
    IsHilbertDiscreteGrad E (avfChord (gradient E)) :=
  fun x y ↦ inner_avfChord_gradient_sub (hdiff x y) (hcont x y)

theorem isHilbertDiscreteGrad_avfChord_gradient {E : H → ℝ} (hE : ContDiff ℝ 1 E) :
    IsHilbertDiscreteGrad E (avfChord (gradient E)) :=
  isHilbertDiscreteGrad_avfChord_of_differentiableOn
    (fun x y t _ ↦ (hE.differentiable one_ne_zero) (x + t • (y - x)))
    (fun _ _ ↦ ((hE.continuous_gradient one_ne_zero).comp (by fun_prop)).continuousOn)

theorem isSymmetricHilbertTwoPointDiscreteGrad_avfChord_of_hasFDerivAt
    {E : H → ℝ} {gradE : H → H} (hcont : Continuous gradE)
    (hE : ∀ z : H, HasFDerivAt E (innerSL ℝ (gradE z)) z) :
    IsSymmetricHilbertTwoPointDiscreteGrad E gradE (avfChord gradE) := by
  refine ⟨⟨fun x y ↦ ?_, avfChord_self gradE⟩, avfChord_comm gradE⟩
  exact inner_avfChord_of_hasFDerivAt
    (fun t _ ↦ hE ((1 - t) • x + t • y)) ((hcont.comp (by fun_prop)).continuousOn)

theorem avfChord_gradient_inner_add_const (a : H) (c : ℝ) (x y : H) :
    avfChord (gradient (fun u : H ↦ ⟪a, u⟫_ℝ + c)) x y = a := by
  rw [avfChord_apply]; simp_rw [gradient_inner_add_const]; simp

theorem avfChord_gradient_quadratic_affine {M : H →L[ℝ] H}
    (hM : (M : H →ₗ[ℝ] H).IsSymmetric) (b : H) (c : ℝ) (x y : H) :
    avfChord (gradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c)) x y =
      gradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c)
        ((1 / 2 : ℝ) • (x + y)) := by
  rw [gradient_quadratic_affine hM b c]
  have hfun : gradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c) =
      fun z ↦ M z + b := funext (gradient_quadratic_affine hM b c)
  rw [hfun]; exact avfChord_affine M b x y

theorem avfChord_gradient_quadratic {M : H →L[ℝ] H} (hM : (M : H →ₗ[ℝ] H).IsSymmetric)
    (x y : H) :
    avfChord (gradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ)) x y =
      M ((1 / 2 : ℝ) • (x + y)) := by
  have h := avfChord_gradient_quadratic_affine hM 0 0 x y
  rw [gradient_quadratic_affine hM 0 0] at h
  simpa using h

end HilbertAVF

end CanonicalAVF

/-! ### Canonical Hilbert-Space Gonzalez Discrete Gradient -/

section CanonicalGonzalez

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical Gonzalez midpoint discrete gradient on any real Hilbert space `H`:
midpoint gradient `gradient E ((1 / 2) • (x + y))` plus the rank-one directionality correction
along `y - x`. -/
@[expose] noncomputable def hilbertGonzalezDiscreteGrad (E : H → ℝ) (x y : H) : H :=
  let m := (1 / 2 : ℝ) • (x + y)
  let v := y - x
  let g := gradient E m
  g + ((E y - E x - ⟪g, v⟫_ℝ) / ‖v‖ ^ 2) • v

theorem hilbertGonzalezDiscreteGrad_def (E : H → ℝ) (x y : H) :
    hilbertGonzalezDiscreteGrad E x y =
      gradient E ((1 / 2 : ℝ) • (x + y)) +
        ((E y - E x - ⟪gradient E ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ) / ‖y - x‖ ^ 2) •
          (y - x) := rfl

@[simp, grind =]
theorem hilbertGonzalezDiscreteGrad_self (E : H → ℝ) (x : H) :
    hilbertGonzalezDiscreteGrad E x x = gradient E x := by
  have hmid : (1 / 2 : ℝ) • (x + x) = x := by rw [← two_smul ℝ x, smul_smul]; norm_num
  rw [hilbertGonzalezDiscreteGrad_def, hmid]; simp

theorem hilbertGonzalezDiscreteGrad_of_ne (E : H → ℝ) {x y : H} (_hyx : y ≠ x) :
    hilbertGonzalezDiscreteGrad E x y =
      let gm := gradient E ((1 / 2 : ℝ) • (x + y))
      gm + ((E y - E x - ⟪gm, y - x⟫_ℝ) / ‖y - x‖ ^ 2) • (y - x) := rfl

/-- Unconditional directionality property of `hilbertGonzalezDiscreteGrad`. -/
@[simp, grind =]
theorem inner_hilbertGonzalezDiscreteGrad_sub (E : H → ℝ) (x y : H) :
    ⟪hilbertGonzalezDiscreteGrad E x y, y - x⟫_ℝ = E y - E x := by
  rw [hilbertGonzalezDiscreteGrad_def]
  set v := y - x
  by_cases hv : v = 0
  · have hxy : y = x := sub_eq_zero.mp hv; simp [hv, hxy]
  · have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hv2]
    ring

theorem isHilbertDiscreteGrad_hilbertGonzalezDiscreteGrad (E : H → ℝ) :
    IsHilbertDiscreteGrad E (hilbertGonzalezDiscreteGrad E) :=
  fun x y ↦ inner_hilbertGonzalezDiscreteGrad_sub E x y

theorem isHilbertConsistentDiscreteGrad_hilbertGonzalezDiscreteGrad (E : H → ℝ) :
    IsHilbertConsistentDiscreteGrad E (hilbertGonzalezDiscreteGrad E) :=
  fun x ↦ hilbertGonzalezDiscreteGrad_self E x

@[simp]
theorem hilbertGonzalezDiscreteGrad_const (c : ℝ) (x y : H) :
    hilbertGonzalezDiscreteGrad (fun _ ↦ c) x y = 0 := by
  simp [hilbertGonzalezDiscreteGrad_def, gradient_fun_const]

theorem hilbertGonzalezDiscreteGrad_add_const (E : H → ℝ) (c : ℝ) (x y : H) :
    hilbertGonzalezDiscreteGrad (fun u ↦ E u + c) x y = hilbertGonzalezDiscreteGrad E x y := by
  simp [hilbertGonzalezDiscreteGrad_def, TauCeti.gradient_add_const]

theorem hilbertGonzalezDiscreteGrad_sub_const (E : H → ℝ) (c : ℝ) (x y : H) :
    hilbertGonzalezDiscreteGrad (fun u ↦ E u - c) x y = hilbertGonzalezDiscreteGrad E x y := by
  simpa [sub_eq_add_neg] using hilbertGonzalezDiscreteGrad_add_const E (-c) x y

theorem hilbertGonzalezDiscreteGrad_neg (E : H → ℝ) (x y : H) :
    hilbertGonzalezDiscreteGrad (fun u ↦ -E u) x y = -hilbertGonzalezDiscreteGrad E x y := by
  rw [hilbertGonzalezDiscreteGrad_def, hilbertGonzalezDiscreteGrad_def,
    show gradient (fun u ↦ -E u) ((1 / 2 : ℝ) • (x + y)) =
      -gradient E ((1 / 2 : ℝ) • (x + y)) from by
        change gradient (-E) _ = _; rw [TauCeti.gradient_neg],
    show (-E y - -E x - ⟪-gradient E ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ) =
      -(E y - E x - ⟪gradient E ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ) from by
        rw [inner_neg_left]; ring,
    neg_div, neg_smul, neg_add]

theorem hilbertGonzalezDiscreteGrad_const_mul (c : ℝ) (E : H → ℝ) (x y : H) :
    hilbertGonzalezDiscreteGrad (fun u ↦ c * E u) x y =
      c • hilbertGonzalezDiscreteGrad E x y := by
  rw [hilbertGonzalezDiscreteGrad_def, hilbertGonzalezDiscreteGrad_def,
    show gradient (fun u ↦ c * E u) ((1 / 2 : ℝ) • (x + y)) =
      c • gradient E ((1 / 2 : ℝ) • (x + y)) from by
        change gradient (c • E) _ = _; rw [TauCeti.gradient_const_smul c, RCLike.conj_to_real]]
  simp only [real_inner_smul_left, smul_add, smul_smul]; congr 2; ring

theorem hilbertGonzalezDiscreteGrad_add {E₁ E₂ : H → ℝ} {x y : H}
    (h₁ : DifferentiableAt ℝ E₁ ((1 / 2 : ℝ) • (x + y)))
    (h₂ : DifferentiableAt ℝ E₂ ((1 / 2 : ℝ) • (x + y))) :
    hilbertGonzalezDiscreteGrad (fun u ↦ E₁ u + E₂ u) x y =
      hilbertGonzalezDiscreteGrad E₁ x y + hilbertGonzalezDiscreteGrad E₂ x y := by
  rw [hilbertGonzalezDiscreteGrad_def, hilbertGonzalezDiscreteGrad_def,
    hilbertGonzalezDiscreteGrad_def,
    show gradient (fun u ↦ E₁ u + E₂ u) ((1 / 2 : ℝ) • (x + y)) =
      gradient E₁ ((1 / 2 : ℝ) • (x + y)) + gradient E₂ ((1 / 2 : ℝ) • (x + y)) from by
        change gradient (E₁ + E₂) _ = _; rw [TauCeti.gradient_add h₁ h₂],
    inner_add_left]
  rw [show (E₁ y + E₂ y - (E₁ x + E₂ x) -
      (⟪gradient E₁ ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ +
        ⟪gradient E₂ ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ)) / ‖y - x‖ ^ 2 =
      (E₁ y - E₁ x - ⟪gradient E₁ ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ) / ‖y - x‖ ^ 2 +
        (E₂ y - E₂ x - ⟪gradient E₂ ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ) / ‖y - x‖ ^ 2 from by ring,
    add_smul]; abel

theorem hilbertGonzalezDiscreteGrad_sub {E₁ E₂ : H → ℝ} {x y : H}
    (h₁ : DifferentiableAt ℝ E₁ ((1 / 2 : ℝ) • (x + y)))
    (h₂ : DifferentiableAt ℝ E₂ ((1 / 2 : ℝ) • (x + y))) :
    hilbertGonzalezDiscreteGrad (fun u ↦ E₁ u - E₂ u) x y =
      hilbertGonzalezDiscreteGrad E₁ x y - hilbertGonzalezDiscreteGrad E₂ x y := by
  have h : (fun u ↦ E₁ u - E₂ u) = fun u ↦ E₁ u + (-E₂) u := funext fun u ↦ sub_eq_add_neg _ _
  have hneg : hilbertGonzalezDiscreteGrad (-E₂) x y = -hilbertGonzalezDiscreteGrad E₂ x y :=
    hilbertGonzalezDiscreteGrad_neg E₂ x y
  rw [h, hilbertGonzalezDiscreteGrad_add h₁ h₂.neg, hneg, sub_eq_add_neg]

@[simp]
theorem hilbertGonzalezDiscreteGrad_inner_left (a x y : H) :
    hilbertGonzalezDiscreteGrad (fun u ↦ ⟪a, u⟫_ℝ) x y = a := by
  rw [hilbertGonzalezDiscreteGrad_def, TauCeti.gradient_inner_const_left]
  simp [show ⟪a, y⟫_ℝ - ⟪a, x⟫_ℝ - ⟪a, y - x⟫_ℝ = 0 from by rw [inner_sub_right]; ring]

@[simp]
theorem hilbertGonzalezDiscreteGrad_inner_right (a x y : H) :
    hilbertGonzalezDiscreteGrad (fun u ↦ ⟪u, a⟫_ℝ) x y = a := by
  rw [show (fun u ↦ ⟪u, a⟫_ℝ) = fun u ↦ ⟪a, u⟫_ℝ from funext fun u ↦ real_inner_comm a u,
    hilbertGonzalezDiscreteGrad_inner_left]

theorem hilbertGonzalezDiscreteGrad_quadratic_affine {M : H →L[ℝ] H}
    (hM : (M : H →ₗ[ℝ] H).IsSymmetric) (b : H) (c : ℝ) (x y : H) :
    hilbertGonzalezDiscreteGrad (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c) x y =
      gradient (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c)
        ((1 / 2 : ℝ) • (x + y)) := by
  let E : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c
  rw [hilbertGonzalezDiscreteGrad_def]
  have hexact : ⟪gradient E ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ = E y - E x := by
    rw [gradient_quadratic_affine hM b c, map_smul, map_add, inner_add_left,
      real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right, inner_sub_right,
      hM.apply_clm x y, real_inner_comm x (M y), real_inner_comm y (M y), real_inner_comm x (M x)]
    dsimp only [E]; ring
  rw [show E y - E x - ⟪gradient E ((1 / 2 : ℝ) • (x + y)), y - x⟫_ℝ = 0 from by
    rw [hexact, sub_self], zero_div, zero_smul, add_zero]

theorem hilbertGonzalezDiscreteGrad_quadratic (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (x y : H) :
    hilbertGonzalezDiscreteGrad (fun u ↦ (1 / 2 : ℝ) * ⟪u, A u⟫_ℝ) x y =
      A ((1 / 2 : ℝ) • (x + y)) := by
  have h := hilbertGonzalezDiscreteGrad_quadratic_affine (isSelfAdjoint_isSymmetric hA) 0 0 x y
  rw [gradient_quadratic_affine (isSelfAdjoint_isSymmetric hA) 0 0] at h; simpa using h

end CanonicalGonzalez

end PaperLib.NumericalAnalysis

/-! ### Euclidean (`Fin n → ℝ`) Discrete Gradient Infrastructure -/

namespace NumericalAnalysis

/-! #### Core Discrete Gradient Predicates and Skew-Gradient Integrators -/

section Core

variable {n : ℕ}

/-- A continuous map $\bar{\nabla} H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$ is a
discrete gradient of $H : \mathbb{R}^n \to \mathbb{R}$ if it satisfies the discrete mean-value
identity $\bar{\nabla} H(x, x') \cdot (x' - x) = H(x') - H(x)$ for all $x, x'$ and consistency
$\bar{\nabla} H(x, x) = \nabla H(x)$ along the diagonal. -/
@[expose] def IsDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  Continuous (Function.uncurry dg) ∧
    (∀ x x' : Fin n → ℝ, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
    (∀ x : Fin n → ℝ, dg x x = PaperLib.Dynamics.grad H x)

theorem isDiscreteGradient_def (H : (Fin n → ℝ) → ℝ)
    (dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    IsDiscreteGradient H dg =
      (Continuous (Function.uncurry dg) ∧
        (∀ x x' : Fin n → ℝ, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
        (∀ x : Fin n → ℝ, dg x x = PaperLib.Dynamics.grad H x)) := rfl

@[grind =]
theorem isDiscreteGradient_iff {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} :
    IsDiscreteGradient H dg ↔
      Continuous (Function.uncurry dg) ∧
        (∀ x x' : Fin n → ℝ, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
        (∀ x : Fin n → ℝ, dg x x = PaperLib.Dynamics.grad H x) := Iff.rfl

/-- Continuity of the uncurried map `(x, x') ↦ dg x x'` for a discrete gradient. -/
theorem IsDiscreteGradient.continuous {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hdg : IsDiscreteGradient H dg) : Continuous (Function.uncurry dg) := hdg.1

/-- Discrete mean-value (direction-exactness) property `dg x x' ⬝ᵥ (x' - x) = H x' - H x`. -/
theorem IsDiscreteGradient.meanValue {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hdg : IsDiscreteGradient H dg) (x x' : Fin n → ℝ) :
    dotProduct (dg x x') (x' - x) = H x' - H x := hdg.2.1 x x'

/-- Diagonal consistency property `dg x x = Dynamics.grad H x`. -/
theorem IsDiscreteGradient.consistent {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hdg : IsDiscreteGradient H dg) (x : Fin n → ℝ) :
    dg x x = PaperLib.Dynamics.grad H x := hdg.2.2 x

/-- Bridge from `IsDiscreteGradient` on `Fin n → ℝ` to `IsHilbertTwoPointDiscreteGrad` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem IsDiscreteGradient.isHilbertTwoPointDiscreteGrad {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} (hdg : IsDiscreteGradient H dg) :
    PaperLib.NumericalAnalysis.IsHilbertTwoPointDiscreteGrad
      (fun u : EuclideanSpace ℝ (Fin n) ↦ H u.ofLp)
      (fun u ↦ WithLp.toLp 2 (PaperLib.Dynamics.grad H u.ofLp))
      (fun u v ↦ WithLp.toLp 2 (dg u.ofLp v.ofLp)) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · simpa [PiLp.inner_apply, dotProduct, mul_comm] using hdg.meanValue u.ofLp v.ofLp
  · simp [hdg.consistent u.ofLp]

/-- Predicate stating that a discrete-gradient operator `dg` reproduces the constant gradient `c`
on every affine function $x \mapsto c \cdot x + d$. -/
@[expose] def IsLinearGradientPreserving
    (dg : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (c : Fin n → ℝ) (d : ℝ) (x x' : Fin n → ℝ), dg (fun y ↦ dotProduct c y + d) x x' = c

theorem isLinearGradientPreserving_def
    (dg : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    IsLinearGradientPreserving dg =
      ∀ (c : Fin n → ℝ) (d : ℝ) (x x' : Fin n → ℝ),
        dg (fun y ↦ dotProduct c y + d) x x' = c := rfl

/-- One step of a discrete-gradient skew-gradient integrator:
$x' - x = h \, \tilde{J}(x, x', h) \, \bar{\nabla} H(x, x')$. -/
@[expose] def IsDiscreteSkewGradientStep
    (Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) : Prop :=
  x' - x = h • (Jtilde x x' h).mulVec (dgH x x')

theorem isDiscreteSkewGradientStep_def
    (Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) :
    IsDiscreteSkewGradientStep Jtilde dgH h x x' =
      (x' - x = h • (Jtilde x x' h).mulVec (dgH x x')) := rfl

theorem isDiscreteSkewGradientStep_iff_div
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} (hh : h ≠ 0) (x x' : Fin n → ℝ) :
    IsDiscreteSkewGradientStep Jtilde dgH h x x' ↔
      h⁻¹ • (x' - x) = (Jtilde x x' h).mulVec (dgH x x') := by
  rw [isDiscreteSkewGradientStep_def]; constructor
  · intro hstep; rw [hstep, smul_smul, inv_mul_cancel₀ hh, one_smul]
  · intro hdiv; rw [← hdiv, smul_smul, mul_inv_cancel₀ hh, one_smul]

/-- Exact energy preservation for discrete-gradient integrators of skew-gradient systems:
if $\bar{\nabla} H$ is a discrete gradient of $H$ and $\tilde{J}(x, x', h)$ is skew-symmetric,
every step $x' - x = h \, \tilde{J}(x, x', h) \, \bar{\nabla} H(x, x')$ satisfies $H(x') = H(x)$. -/
theorem discreteSkewGradientStep_preserves_hamiltonian
    {H : (Fin n → ℝ) → ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {h : ℝ} {x x' : Fin n → ℝ}
    (hdg : IsDiscreteGradient H dgH)
    (hJ : (Jtilde x x' h).transpose = -(Jtilde x x' h))
    (hstep : IsDiscreteSkewGradientStep Jtilde dgH h x x') :
    H x' = H x := by
  have hsub : H x' - H x = 0 := by
    rw [← hdg.meanValue x x', hstep, dotProduct_smul, smul_eq_mul,
      PaperLib.Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg hJ, mul_zero]
  exact sub_eq_zero.mp hsub

end Core

section Helpers

private lemma continuous_partialDeriv_of_contDiff {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (i : Fin n) : Continuous (PaperLib.Dynamics.partialDeriv i H) := by
  simpa only [PaperLib.Dynamics.partialDeriv_def] using
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_grad_of_contDiff {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) : Continuous (PaperLib.Dynamics.grad H) :=
  continuous_pi fun i ↦ continuous_partialDeriv_of_contDiff hH i

private lemma grad_affine {n : ℕ} (c : Fin n → ℝ) (d : ℝ) (y : Fin n → ℝ) :
    PaperLib.Dynamics.grad (fun z ↦ dotProduct c z + d) y = c := by
  let Z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := 0
  have h0 : (Z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    fun _ _ ↦ by simp [Z]
  have hg := PaperLib.NumericalAnalysis.gradient_quadratic_affine h0 (WithLp.toLp 2 c) d
    (WithLp.toLp 2 y)
  have hcmp := PaperLib.NumericalAnalysis.euclid_gradient_comp_ofLp
    (fun z ↦ dotProduct c z + d) y
  have hfun : (fun u : EuclideanSpace ℝ (Fin n) ↦ dotProduct c u.ofLp + d) =
      fun u ↦ (1 / 2 : ℝ) * ⟪u, Z u⟫_ℝ + ⟪WithLp.toLp 2 c, u⟫_ℝ + d := by
    ext u; simp [Z, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hfun, hg] at hcmp
  simpa [Z] using congrArg WithLp.ofLp hcmp.symm

private lemma hasDerivAt_segment {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (x x' : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ H ((1 - t) • x + t • x'))
      (dotProduct (PaperLib.Dynamics.grad H ((1 - s) • x + s • x')) (x' - x)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • x) ((-1 : ℝ) • x) s := by
    simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const x
  have h2 : HasDerivAt (fun t : ℝ ↦ t • x') ((1 : ℝ) • x') s := by
    simpa using (hasDerivAt_id s).smul_const x'
  have hcurve : HasDerivAt (fun t : ℝ ↦ (1 - t) • x + t • x') (x' - x) s := by
    convert h1.add h2 using 1; rw [neg_one_smul, one_smul, neg_add_eq_sub]
  have hcomp :=
    (hH.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt s hcurve
  rwa [PaperLib.Dynamics.fderiv_apply_eq_dotProduct_grad] at hcomp

end Helpers

section Averaged

variable {n : ℕ}

/-- Mean-value (averaged vector field) discrete gradient:
$\bar{\nabla}_1 H(x, x')_i = \int_0^1 \partial_i H((1 - s) x + s x') \, ds$. -/
@[expose] noncomputable def avgDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (x x' : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∫ s in (0 : ℝ)..1, PaperLib.Dynamics.partialDeriv i H ((1 - s) • x + s • x')

theorem avgDiscreteGradient_def (H : (Fin n → ℝ) → ℝ) :
    avgDiscreteGradient H = fun x x' i ↦ ∫ s in (0 : ℝ)..1,
      PaperLib.Dynamics.partialDeriv i H ((1 - s) • x + s • x') := rfl

@[simp, grind =]
theorem avgDiscreteGradient_apply (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) (i : Fin n) :
    avgDiscreteGradient H x x' i =
      ∫ s in (0 : ℝ)..1, PaperLib.Dynamics.partialDeriv i H ((1 - s) • x + s • x') := rfl

theorem avfChord_grad_eq_avgDiscreteGradient {H : (Fin n → ℝ) → ℝ}
    (hcont : Continuous (PaperLib.Dynamics.grad H)) (x y : Fin n → ℝ) :
    PaperLib.NumericalAnalysis.avfChord (PaperLib.Dynamics.grad H) x y =
      avgDiscreteGradient H x y := by
  ext i
  have hint : IntervalIntegrable
      (fun ξ ↦ PaperLib.Dynamics.grad H ((1 - ξ) • x + ξ • y)) MeasureTheory.volume 0 1 :=
    (hcont.comp (by fun_prop)).intervalIntegrable 0 1
  rw [PaperLib.NumericalAnalysis.avfChord_pi_apply hint i]; rfl

theorem avgDiscreteGradient_diag (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    avgDiscreteGradient H x x = PaperLib.Dynamics.grad H x := by
  ext i
  have hpt : ∀ s : ℝ, (1 - s) • x + s • x = x :=
    fun s ↦ by rw [← add_smul, sub_add_cancel, one_smul]
  simp only [avgDiscreteGradient_apply, hpt, intervalIntegral.integral_const, sub_zero,
    one_smul, PaperLib.Dynamics.grad_apply]

theorem dotProduct_avgDiscreteGradient_sub {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (x x' : Fin n → ℝ) :
    dotProduct (avgDiscreteGradient H x x') (x' - x) = H x' - H x := by
  let g' : ℝ → ℝ := fun s ↦ dotProduct (PaperLib.Dynamics.grad H ((1 - s) • x + s • x')) (x' - x)
  have hint_comp : ∀ i : Fin n, IntervalIntegrable
      (fun s ↦ PaperLib.Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i)
      MeasureTheory.volume 0 1 := fun i ↦
    (((continuous_partialDeriv_of_contDiff hH i).comp (by fun_prop)).mul
      continuous_const).intervalIntegrable 0 1
  have hint_g' : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_comp i).congr
      (fun s _ ↦ Finset.sum_apply s Finset.univ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_segment hH x x' s) hint_g'
  simp only [one_smul, sub_self, sub_zero, zero_smul, add_zero, zero_add] at hftc
  rw [← hftc, dotProduct, show (∫ s in (0 : ℝ)..1, g' s) = ∑ i : Fin n, ∫ s in (0 : ℝ)..1,
    PaperLib.Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i from
      intervalIntegral.integral_finsetSum fun i _ ↦ hint_comp i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [avgDiscreteGradient_apply, intervalIntegral.integral_mul_const]

theorem continuous_avgDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (Function.uncurry (avgDiscreteGradient H)) := by
  refine continuous_pi fun i ↦ ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) ↦
      PaperLib.Dynamics.partialDeriv i H ((1 - s) • p.1 + s • p.2))
    ((continuous_partialDeriv_of_contDiff hH i).comp (by fun_prop)) 0 1

theorem isDiscreteGradient_avgDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    IsDiscreteGradient H (avgDiscreteGradient H) :=
  ⟨continuous_avgDiscreteGradient hH, dotProduct_avgDiscreteGradient_sub hH,
    avgDiscreteGradient_diag H⟩

theorem isLinearGradientPreserving_avgDiscreteGradient :
    IsLinearGradientPreserving (avgDiscreteGradient (n := n)) := by
  intro c d x x'; ext i
  have hpt : ∀ s : ℝ, PaperLib.Dynamics.partialDeriv i (fun y ↦ dotProduct c y + d)
      ((1 - s) • x + s • x') = c i := fun s ↦ by rw [← PaperLib.Dynamics.grad_apply, grad_affine]
  simp only [avgDiscreteGradient_apply, hpt, intervalIntegral.integral_const, sub_zero, one_smul]

end Averaged

section Midpoint

variable {n : ℕ}

/-- Midpoint (Gonzalez) discrete gradient on `Fin n → ℝ`, factored onto
`PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad` via `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def midpointDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (x x' : Fin n → ℝ) : Fin n → ℝ :=
  (PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad
    (fun u : EuclideanSpace ℝ (Fin n) ↦ H u.ofLp) (WithLp.toLp 2 x) (WithLp.toLp 2 x')).ofLp

theorem midpointDiscreteGradient_def (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    midpointDiscreteGradient H x x' =
      if x' = x then PaperLib.Dynamics.grad H x
      else
        let m : Fin n → ℝ := (1 / 2 : ℝ) • (x' + x)
        let v : Fin n → ℝ := x' - x
        PaperLib.Dynamics.grad H m +
          ((H x' - H x - dotProduct (PaperLib.Dynamics.grad H m) v) / dotProduct v v) • v := by
  have hm : (1 / 2 : ℝ) • (WithLp.toLp 2 x + WithLp.toLp 2 x') =
      WithLp.toLp 2 ((1 / 2 : ℝ) • (x' + x)) := by
    ext i; change (1 / 2 : ℝ) * (x i + x' i) = (1 / 2 : ℝ) * (x' i + x i); ring
  have hgrad_m :
      gradient (fun u : EuclideanSpace ℝ (Fin n) ↦ H u.ofLp)
          ((1 / 2 : ℝ) • (WithLp.toLp 2 x + WithLp.toLp 2 x')) =
        WithLp.toLp 2 (PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (x' + x))) := by
    rw [hm, PaperLib.NumericalAnalysis.euclid_gradient_comp_ofLp]
  have hnorm : ‖WithLp.toLp 2 x' - WithLp.toLp 2 x‖ ^ 2 = dotProduct (x' - x) (x' - x) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]
  by_cases hne : x' = x
  · subst hne; simp [midpointDiscreteGradient, PaperLib.NumericalAnalysis.euclid_gradient_comp_ofLp]
  · simp only [hne, ↓reduceIte, midpointDiscreteGradient,
      PaperLib.NumericalAnalysis.hilbertGonzalezDiscreteGrad_def, hgrad_m, hnorm]
    ext i; simp [PiLp.inner_apply, dotProduct, mul_comm]

@[simp]
theorem midpointDiscreteGradient_self (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    midpointDiscreteGradient H x x = PaperLib.Dynamics.grad H x := by
  simp [midpointDiscreteGradient, PaperLib.NumericalAnalysis.euclid_gradient_comp_ofLp]

theorem midpointDiscreteGradient_of_ne (H : (Fin n → ℝ) → ℝ) {x x' : Fin n → ℝ}
    (hne : x' ≠ x) :
    midpointDiscreteGradient H x x' =
      PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (x' + x)) +
        ((H x' - H x - dotProduct (PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (x' + x))) (x' - x)) /
          dotProduct (x' - x) (x' - x)) • (x' - x) := by
  simp [midpointDiscreteGradient_def, hne]

private lemma dotProduct_self_ne_zero_of_ne {v : Fin n → ℝ} (hv : v ≠ 0) : dotProduct v v ≠ 0 := by
  intro hdot; apply hv; ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ mul_self_nonneg (v j)).mp hdot i (Finset.mem_univ i))

theorem dotProduct_midpointDiscreteGradient_sub (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    dotProduct (midpointDiscreteGradient H x x') (x' - x) = H x' - H x := by
  have h := PaperLib.NumericalAnalysis.inner_hilbertGonzalezDiscreteGrad_sub
    (fun u : EuclideanSpace ℝ (Fin n) ↦ H u.ofLp) (WithLp.toLp 2 x) (WithLp.toLp 2 x')
  simpa [midpointDiscreteGradient, PiLp.inner_apply, dotProduct, mul_comm] using h

private lemma abs_proj_coord_le {w v : Fin n → ℝ} (hv : v ≠ 0) (j : Fin n) :
    |((dotProduct w v / dotProduct v v) • v) j| ≤ Real.sqrt (dotProduct w w) := by
  have hvv_pos : 0 < dotProduct v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (dotProduct_self_ne_zero_of_ne hv).symm
  have hww_nonneg : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  have habs_wv : |dotProduct w v| ≤ Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hww_nonneg]
    exact Real.sqrt_le_sqrt (by simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) w v)
  have habs_vj : |v j| ≤ Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (show (v j) ^ 2 ≤ dotProduct v v from by
      simpa only [dotProduct, sq] using Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i))
        (Finset.mem_univ j))
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos hvv_pos]
  calc |dotProduct w v| / dotProduct v v * |v j|
      ≤ (Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct v v)) / dotProduct v v *
          Real.sqrt (dotProduct v v) := by gcongr
    _ = Real.sqrt (dotProduct w w) *
          ((Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v)) / dotProduct v v) := by ring
    _ = Real.sqrt (dotProduct w w) := by
        rw [Real.mul_self_sqrt hvv_pos.le, div_self hvv_pos.ne', mul_one]

theorem continuous_midpointDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (Function.uncurry (midpointDiscreteGradient H)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, x₀'⟩
  have hcontG : Continuous (PaperLib.Dynamics.grad H) := continuous_grad_of_contDiff hH
  by_cases hne : x₀' ≠ x₀
  · have hopen : IsOpen {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 ≠ p.1} :=
      isOpen_ne_fun continuous_snd continuous_fst
    have hev : Function.uncurry (midpointDiscreteGradient H) =ᶠ[𝓝 (x₀, x₀')]
        fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) +
            ((H p.2 - H p.1 -
              dotProduct (PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) (p.2 - p.1)) /
              dotProduct (p.2 - p.1) (p.2 - p.1)) • (p.2 - p.1) := by
      filter_upwards [hopen.mem_nhds hne] with p hp; exact midpointDiscreteGradient_of_ne H hp
    refine ContinuousAt.congr ?_ hev.symm
    have hcontH : Continuous H := hH.continuous
    have hvv_ne := dotProduct_self_ne_zero_of_ne (sub_ne_zero.mpr hne)
    fun_prop (disch := exact hvv_ne)
  · push Not at hne; subst x₀'
    rw [continuousAt_pi]; intro j
    let corr : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ if p.2 = p.1 then 0 else
      (((avgDiscreteGradient H p.1 p.2 - PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) ⬝ᵥ
        (p.2 - p.1) / ((p.2 - p.1) ⬝ᵥ (p.2 - p.1))) • (p.2 - p.1)) j
    have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ midpointDiscreteGradient H p.1 p.2 j) =
        fun p ↦ PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) j + corr p := by
      ext p; by_cases hp : p.2 = p.1
      · have hm : (1 / 2 : ℝ) • (p.1 + p.1) = p.1 := by ext i; simp; ring
        simp only [midpointDiscreteGradient_def, hp, ↓reduceIte, corr, add_zero]; rw [hm]
      · rw [midpointDiscreteGradient_of_ne H hp, Pi.add_apply]; simp only [corr, hp, ↓reduceIte]
        rw [(dotProduct_avgDiscreteGradient_sub hH p.1 p.2).symm, ← sub_dotProduct]
    rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Function.uncurry
        (midpointDiscreteGradient H) p j) = _ from hfun]
    have hm_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) j) :=
      (continuous_apply j).comp (hcontG.comp (by fun_prop))
    have hm0 : (1 / 2 : ℝ) • (x₀ + x₀) = x₀ := by ext i; simp; ring
    let errNorm : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
      Real.sqrt ((avgDiscreteGradient H p.1 p.2 -
        PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) ⬝ᵥ
        (avgDiscreteGradient H p.1 p.2 - PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))))
    have herr_tendsto : Filter.Tendsto errNorm (𝓝 (x₀, x₀)) (𝓝 0) := by
      have hw : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          avgDiscreteGradient H p.1 p.2 - PaperLib.Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) :=
        (continuous_avgDiscreteGradient hH).sub (hcontG.comp (by fun_prop))
      have herr0 : errNorm (x₀, x₀) = 0 := by
        dsimp only [errNorm]; rw [hm0, avgDiscreteGradient_diag, sub_self, zero_dotProduct,
          Real.sqrt_zero]
      exact herr0 ▸ (Real.continuous_sqrt.comp (hw.dotProduct hw)).continuousAt.tendsto
    have hcorr_tendsto : Filter.Tendsto corr (𝓝 (x₀, x₀)) (𝓝 0) := by
      refine squeeze_zero_norm (fun p ↦ ?_) herr_tendsto
      by_cases hp : p.2 = p.1
      · simp only [corr, hp, ↓reduceIte, norm_zero]; exact Real.sqrt_nonneg _
      · simp only [corr, hp, ↓reduceIte, Real.norm_eq_abs]
        exact abs_proj_coord_le (sub_ne_zero.mpr hp) j
    have hsum := hm_cont.continuousAt.tendsto.add hcorr_tendsto
    dsimp only at hsum; rw [hm0, add_zero] at hsum
    rw [ContinuousAt]; dsimp only
    rwa [hm0, show corr (x₀, x₀) = 0 from by simp [corr], add_zero]

theorem isDiscreteGradient_midpointDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    IsDiscreteGradient H (midpointDiscreteGradient H) :=
  ⟨continuous_midpointDiscreteGradient hH, dotProduct_midpointDiscreteGradient_sub H,
    midpointDiscreteGradient_self H⟩

theorem isLinearGradientPreserving_midpointDiscreteGradient :
    IsLinearGradientPreserving (midpointDiscreteGradient (n := n)) := by
  intro c d x x'; by_cases hne : x' = x
  · subst hne; rw [midpointDiscreteGradient_self, grad_affine]
  · rw [midpointDiscreteGradient_of_ne _ hne, grad_affine]
    have hnum : (dotProduct c x' + d) - (dotProduct c x + d) - dotProduct c (x' - x) = 0 := by
      rw [dotProduct_sub]; ring
    rw [hnum, zero_div, zero_smul, add_zero]

end Midpoint

section CoordinateIncrement

variable {n : ℕ}

/-- Hybrid coordinate interpolation point between `x` and `x'` at stage `k : ℕ`:
takes coordinates `x' j` for `j < k` and `x j` for `j ≥ k`. -/
@[expose] def coordHybrid (x x' : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun j : Fin n ↦ if (j : ℕ) < k then x' j else x j

theorem coordHybrid_def (x x' : Fin n → ℝ) (k : ℕ) :
    coordHybrid x x' k = fun j : Fin n ↦ if (j : ℕ) < k then x' j else x j := rfl
@[simp, grind =] theorem coordHybrid_apply (x x' : Fin n → ℝ) (k : ℕ) (j : Fin n) :
    coordHybrid x x' k j = if (j : ℕ) < k then x' j else x j := rfl
theorem coordHybrid_apply_of_lt (x x' : Fin n → ℝ) {k : ℕ} {j : Fin n} (h : (j : ℕ) < k) :
    coordHybrid x x' k j = x' j := by simp [h]
theorem coordHybrid_apply_of_le (x x' : Fin n → ℝ) {k : ℕ} {j : Fin n} (h : k ≤ (j : ℕ)) :
    coordHybrid x x' k j = x j := by simp [not_lt.mpr h]
@[simp] theorem coordHybrid_zero (x x' : Fin n → ℝ) : coordHybrid x x' 0 = x := by ext j; simp
@[simp] theorem coordHybrid_self (x : Fin n → ℝ) (k : ℕ) : coordHybrid x x k = x := by ext j; simp
theorem coordHybrid_of_le (x x' : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    coordHybrid x x' k = x' := by ext j; simp [lt_of_lt_of_le j.isLt hk]

theorem coordHybrid_succ_eq_update (x x' : Fin n → ℝ) (i : Fin n) :
    coordHybrid x x' (i.val + 1) = Function.update (coordHybrid x x' i.val) i (x' i) := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · have hiff : j.val < i.val + 1 ↔ j.val < i.val := by
      have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega
    simp only [coordHybrid_apply, Function.update_apply, hji, ↓reduceIte, hiff]

theorem coordHybrid_succ_eq_add_single (x x' : Fin n → ℝ) (i : Fin n) :
    coordHybrid x x' (i.val + 1) = coordHybrid x x' i.val + (x' i - x i) • Pi.single i 1 := by
  ext j; rw [coordHybrid_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordHybrid_apply]
  rcases lt_trichotomy (j : ℕ) i.val with hlt | heq | hgt
  · simp [hlt, Nat.lt_succ_of_lt hlt, Pi.single_eq_of_ne (Fin.ne_of_val_ne hlt.ne)]
  · obtain rfl := Fin.ext heq; simp
  · have h1 : ¬((j : ℕ) < i.val + 1) := by omega
    have h2 : ¬((j : ℕ) < i.val) := by omega
    simp [h1, h2, Pi.single_eq_of_ne (Fin.ne_of_val_ne hgt.ne')]

/-- Coordinate increment (Itoh–Abe) discrete gradient on `Fin n → ℝ`. -/
@[expose] noncomputable def coordDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (x x' : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if x' i = x i then PaperLib.Dynamics.partialDeriv i H (coordHybrid x x' i.val)
    else (H (coordHybrid x x' (i.val + 1)) - H (coordHybrid x x' i.val)) / (x' i - x i)

theorem coordDiscreteGradient_def (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    coordDiscreteGradient H x x' = fun i ↦ if x' i = x i then
      PaperLib.Dynamics.partialDeriv i H (coordHybrid x x' i.val)
      else (H (coordHybrid x x' (i.val + 1)) - H (coordHybrid x x' i.val)) / (x' i - x i) := rfl
@[simp, grind =] theorem coordDiscreteGradient_apply (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ)
    (i : Fin n) : coordDiscreteGradient H x x' i = if x' i = x i then
      PaperLib.Dynamics.partialDeriv i H (coordHybrid x x' i.val)
      else (H (coordHybrid x x' (i.val + 1)) - H (coordHybrid x x' i.val)) / (x' i - x i) := rfl
theorem coordDiscreteGradient_apply_of_eq (H : (Fin n → ℝ) → ℝ) {x x' : Fin n → ℝ} {i : Fin n}
    (h : x' i = x i) : coordDiscreteGradient H x x' i =
      PaperLib.Dynamics.partialDeriv i H (coordHybrid x x' i.val) := by
  simp [coordDiscreteGradient_apply, h]
theorem coordDiscreteGradient_apply_of_ne (H : (Fin n → ℝ) → ℝ) {x x' : Fin n → ℝ} {i : Fin n}
    (h : x' i ≠ x i) : coordDiscreteGradient H x x' i =
      (H (coordHybrid x x' (i.val + 1)) - H (coordHybrid x x' i.val)) / (x' i - x i) := by
  simp [coordDiscreteGradient_apply, h]
theorem coordDiscreteGradient_self (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDiscreteGradient H x x = PaperLib.Dynamics.grad H x := by
  ext i; simp [PaperLib.Dynamics.grad_apply]

theorem coordDiscreteGradient_congr {H₁ H₂ : (Fin n → ℝ) → ℝ} {x x' : Fin n → ℝ} {i : Fin n}
    (hpre : H₁ =ᶠ[𝓝 (coordHybrid x x' i.val)] H₂)
    (hsucc : H₁ (coordHybrid x x' (i.val + 1)) = H₂ (coordHybrid x x' (i.val + 1))) :
    coordDiscreteGradient H₁ x x' i = coordDiscreteGradient H₂ x x' i := by
  by_cases hxi : x' i = x i
  · rw [coordDiscreteGradient_apply_of_eq _ hxi, coordDiscreteGradient_apply_of_eq _ hxi]
    exact PaperLib.Dynamics.partialDeriv_congr_eventuallyEq i hpre
  · rw [coordDiscreteGradient_apply_of_ne _ hxi, coordDiscreteGradient_apply_of_ne _ hxi,
      hsucc, hpre.eq_of_nhds]

@[simp]
theorem coordDiscreteGradient_const (c : ℝ) (x x' : Fin n → ℝ) :
    coordDiscreteGradient (fun _ ↦ c) x x' = 0 := by
  ext i; by_cases hxi : x' i = x i
  · rw [coordDiscreteGradient_apply_of_eq _ hxi, PaperLib.Dynamics.partialDeriv_const,
      Pi.zero_apply]
  · simp [hxi]

theorem coordDiscreteGradient_add {H₁ H₂ : (Fin n → ℝ) → ℝ} {x x' : Fin n → ℝ} {i : Fin n}
    (h₁ : DifferentiableAt ℝ H₁ (coordHybrid x x' i.val))
    (h₂ : DifferentiableAt ℝ H₂ (coordHybrid x x' i.val)) :
    coordDiscreteGradient (fun y ↦ H₁ y + H₂ y) x x' i =
      coordDiscreteGradient H₁ x x' i + coordDiscreteGradient H₂ x x' i := by
  by_cases hxi : x' i = x i
  · rw [coordDiscreteGradient_apply_of_eq _ hxi, coordDiscreteGradient_apply_of_eq _ hxi,
      coordDiscreteGradient_apply_of_eq _ hxi, PaperLib.Dynamics.partialDeriv_add i h₁ h₂]
  · simp only [coordDiscreteGradient_apply_of_ne _ hxi]; ring

theorem coordDiscreteGradient_sub {H₁ H₂ : (Fin n → ℝ) → ℝ} {x x' : Fin n → ℝ} {i : Fin n}
    (h₁ : DifferentiableAt ℝ H₁ (coordHybrid x x' i.val))
    (h₂ : DifferentiableAt ℝ H₂ (coordHybrid x x' i.val)) :
    coordDiscreteGradient (fun y ↦ H₁ y - H₂ y) x x' i =
      coordDiscreteGradient H₁ x x' i - coordDiscreteGradient H₂ x x' i := by
  by_cases hxi : x' i = x i
  · rw [coordDiscreteGradient_apply_of_eq _ hxi, coordDiscreteGradient_apply_of_eq _ hxi,
      coordDiscreteGradient_apply_of_eq _ hxi, PaperLib.Dynamics.partialDeriv_sub i h₁ h₂]
  · simp only [coordDiscreteGradient_apply_of_ne _ hxi]; ring

theorem coordDiscreteGradient_neg (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    coordDiscreteGradient (fun y ↦ -H y) x x' = -coordDiscreteGradient H x x' := by
  ext i; by_cases hxi : x' i = x i
  · rw [Pi.neg_apply, coordDiscreteGradient_apply_of_eq _ hxi,
      coordDiscreteGradient_apply_of_eq _ hxi, PaperLib.Dynamics.partialDeriv_neg]
  · simp only [Pi.neg_apply, coordDiscreteGradient_apply_of_ne _ hxi]; ring

theorem coordDiscreteGradient_const_smul (c : ℝ) (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    coordDiscreteGradient (fun y ↦ c * H y) x x' = c • coordDiscreteGradient H x x' := by
  ext i; by_cases hxi : x' i = x i
  · rw [Pi.smul_apply, smul_eq_mul, coordDiscreteGradient_apply_of_eq _ hxi,
      coordDiscreteGradient_apply_of_eq _ hxi, PaperLib.Dynamics.partialDeriv_const_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, coordDiscreteGradient_apply_of_ne _ hxi]; ring

theorem coordDiscreteGradient_add_const (H : (Fin n → ℝ) → ℝ) (c : ℝ) (x x' : Fin n → ℝ) :
    coordDiscreteGradient (fun y ↦ H y + c) x x' = coordDiscreteGradient H x x' := by
  ext i; by_cases hxi : x' i = x i
  · rw [coordDiscreteGradient_apply_of_eq _ hxi, coordDiscreteGradient_apply_of_eq _ hxi,
      PaperLib.Dynamics.partialDeriv_apply, PaperLib.Dynamics.partialDeriv_apply, fderiv_add_const]
  · simp only [coordDiscreteGradient_apply_of_ne _ hxi]; ring

theorem dotProduct_coordDiscreteGradient_sub (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    dotProduct (coordDiscreteGradient H x x') (x' - x) = H x' - H x := by
  have hterm : ∀ i : Fin n, coordDiscreteGradient H x x' i * (x' - x) i =
      H (coordHybrid x x' (i.val + 1)) - H (coordHybrid x x' i.val) := fun i ↦ by
    by_cases hxi : x' i = x i
    · have hhyb : coordHybrid x x' (i.val + 1) = coordHybrid x x' i.val := by
        rw [coordHybrid_succ_eq_add_single, hxi, sub_self, zero_smul, add_zero]
      simp [Pi.sub_apply, hxi, hhyb]
    · simp [Pi.sub_apply, hxi, div_mul_cancel₀ _ (sub_ne_zero.mpr hxi)]
  calc dotProduct (coordDiscreteGradient H x x') (x' - x)
      = ∑ i : Fin n, (H (coordHybrid x x' (i.val + 1)) - H (coordHybrid x x' i.val)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ k ∈ Finset.range n,
          (H (coordHybrid x x' (k + 1)) - H (coordHybrid x x' k)) :=
          Fin.sum_univ_eq_sum_range
            (fun k ↦ H (coordHybrid x x' (k + 1)) - H (coordHybrid x x' k)) n
    _ = H (coordHybrid x x' n) - H (coordHybrid x x' 0) :=
          Finset.sum_range_sub (fun k ↦ H (coordHybrid x x' k)) n
    _ = H x' - H x := by rw [coordHybrid_of_le x x' le_rfl, coordHybrid_zero]

theorem dotProduct_coordDiscreteGradient_sub_swap (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    dotProduct (coordDiscreteGradient H x' x) (x' - x) = H x' - H x := by
  rw [show x' - x = -(x - x') by abel, dotProduct_neg, dotProduct_coordDiscreteGradient_sub,
    neg_sub]

private lemma coordDiscreteGradient_eq_intervalIntegral {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (x x' : Fin n → ℝ) (i : Fin n) :
    coordDiscreteGradient H x x' i = ∫ s in (0 : ℝ)..1,
      PaperLib.Dynamics.partialDeriv i H
        (coordHybrid x x' i.val + (s * (x' i - x i)) • Pi.single i 1) := by
  let w := coordHybrid x x' i.val; let δ := x' i - x i
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ PaperLib.Dynamics.partialDeriv i H (w + (s * δ) • Pi.single i (1 : ℝ)) * δ)
      MeasureTheory.volume 0 1 :=
    (((continuous_partialDeriv_of_contDiff hH i).comp (by fun_prop)).mul
      continuous_const).intervalIntegrable 0 1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ H (w + (t * δ) • Pi.single i (1 : ℝ)))
      (PaperLib.Dynamics.partialDeriv i H (w + (s * δ) • Pi.single i (1 : ℝ)) * δ) s :=
    fun s _ ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ w + (t * δ) • Pi.single i (1 : ℝ))
          (δ • Pi.single i (1 : ℝ)) s := by
        simpa using (((hasDerivAt_id s).mul_const δ).smul_const (Pi.single i (1 : ℝ))).const_add w
      have hcomp := (hH.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt s
        hline
      rwa [map_smul, smul_eq_mul, ← PaperLib.Dynamics.partialDeriv_apply, mul_comm] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const, show w + ((1 : ℝ) * δ) • Pi.single i (1 : ℝ) =
    coordHybrid x x' (i.val + 1) from by rw [one_mul, ← coordHybrid_succ_eq_add_single],
    show w + ((0 : ℝ) * δ) • Pi.single i (1 : ℝ) = w from by simp] at hftc
  by_cases hxi : x' i = x i
  · simp only [coordDiscreteGradient_apply, hxi, ↓reduceIte, sub_self, mul_zero, zero_smul,
      add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  · rw [coordDiscreteGradient_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxi,
      ← hftc, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxi)]

theorem continuous_coordDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (Function.uncurry (coordDiscreteGradient H)) := by
  refine continuous_pi fun i ↦ ?_
  have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Function.uncurry
      (coordDiscreteGradient H) p i) = fun p ↦ ∫ s in (0 : ℝ)..1,
        PaperLib.Dynamics.partialDeriv i H
          (coordHybrid p.1 p.2 i.val + (s * (p.2 i - p.1 i)) • Pi.single i 1) := by
    ext p; exact coordDiscreteGradient_eq_intervalIntegral hH p.1 p.2 i
  have hhyb : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordHybrid p.1 p.2 i.val) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : (j : ℕ) < i.val
    · exact ((continuous_apply j).comp continuous_snd).congr fun p ↦ by simp [coordHybrid_apply, hj]
    · exact ((continuous_apply j).comp continuous_fst).congr fun p ↦ by simp [coordHybrid_apply, hj]
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) ↦
      PaperLib.Dynamics.partialDeriv i H
        (coordHybrid p.1 p.2 i.val + (s * (p.2 i - p.1 i)) • Pi.single i 1))
    ((continuous_partialDeriv_of_contDiff hH i).comp ((hhyb.comp continuous_fst).add
      ((continuous_snd.mul ((((continuous_apply i).comp continuous_snd).comp continuous_fst).sub
        (((continuous_apply i).comp continuous_fst).comp continuous_fst))).smul
          continuous_const))) 0 1

theorem isDiscreteGradient_coordDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    IsDiscreteGradient H (coordDiscreteGradient H) :=
  ⟨continuous_coordDiscreteGradient hH, dotProduct_coordDiscreteGradient_sub H,
    coordDiscreteGradient_self H⟩

theorem isLinearGradientPreserving_coordDiscreteGradient :
    IsLinearGradientPreserving (coordDiscreteGradient (n := n)) := by
  intro c d x x'; ext i; by_cases hxi : x' i = x i
  · rw [coordDiscreteGradient_apply, ite_eq_left_iff.mpr fun h ↦ absurd hxi h,
      ← PaperLib.Dynamics.grad_apply, grad_affine]
  · rw [coordDiscreteGradient_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxi]
    have hdiff : (dotProduct c (coordHybrid x x' (i.val + 1)) + d) -
        (dotProduct c (coordHybrid x x' i.val) + d) = c i * (x' i - x i) := by
      rw [coordHybrid_succ_eq_add_single, dotProduct_add, dotProduct_smul, smul_eq_mul,
        show dotProduct c (Pi.single i (1 : ℝ)) = c i by simp [dotProduct, Pi.single_apply]]; ring
    rw [hdiff, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxi)]

end CoordinateIncrement

end NumericalAnalysis

namespace PaperLib.NumericalAnalysis

section CanonicalItohAbe

/-- Canonical Itoh–Abe coordinate increment discrete gradient on `EuclideanSpace ℝ (Fin d)`,
factored onto `NumericalAnalysis.coordDiscreteGradient`. -/
@[expose] noncomputable def euclidItohAbeDiscreteGrad {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (_root_.NumericalAnalysis.coordDiscreteGradient (E ∘ WithLp.toLp 2) x.ofLp y.ofLp)

theorem euclidItohAbeDiscreteGrad_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclidItohAbeDiscreteGrad E x y = WithLp.toLp 2
      (_root_.NumericalAnalysis.coordDiscreteGradient (E ∘ WithLp.toLp 2) x.ofLp y.ofLp) := rfl

@[simp, grind =]
theorem euclidItohAbeDiscreteGrad_self {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidItohAbeDiscreteGrad E x x = gradient E x := by
  ext i
  change (_root_.NumericalAnalysis.coordDiscreteGradient (E ∘ WithLp.toLp 2) x.ofLp x.ofLp) i =
    gradient E x i
  rw [_root_.NumericalAnalysis.coordDiscreteGradient_self, PaperLib.Dynamics.grad_apply,
    ← euclid_gradient_apply_eq_partialDeriv]

theorem isHilbertDiscreteGrad_euclidItohAbeDiscreteGrad {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHilbertDiscreteGrad E (euclidItohAbeDiscreteGrad E) := by
  intro x y
  simpa [euclidItohAbeDiscreteGrad, PiLp.inner_apply, dotProduct, mul_comm] using
    _root_.NumericalAnalysis.dotProduct_coordDiscreteGradient_sub (E ∘ WithLp.toLp 2) x.ofLp y.ofLp

theorem isHilbertConsistentDiscreteGrad_euclidItohAbeDiscreteGrad {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHilbertConsistentDiscreteGrad E (euclidItohAbeDiscreteGrad E) :=
  fun x ↦ euclidItohAbeDiscreteGrad_self E x

/-- Gradient of a diagonal quadratic-affine functional on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_diag_quadratic_affine {d : ℕ} (a b : Fin d → ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u : EuclideanSpace ℝ (Fin d) ↦
        (∑ j : Fin d, ((1 / 2 : ℝ) * a j * u j ^ 2 + b j * u j)) + c) z =
      WithLp.toLp 2 fun i ↦ a i * z i + b i := by
  let g : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ a i * z i + b i
  have hf : ∀ j : Fin d, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * a j * t ^ 2 + b j * t)
      (a j * z j + b j) (z j) := fun j ↦
    (((hasDerivAt_pow 2 (z j)).const_mul ((1 / 2 : ℝ) * a j)).add
      ((hasDerivAt_id (z j)).const_mul (b j))).congr_deriv (by ring)
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦
      (∑ j : Fin d, ((1 / 2 : ℝ) * a j * u j ^ 2 + b j * u j)) + c)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g) z := by
    have hterm := fun j : Fin d ↦ (hf j).hasFDerivAt.comp z
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
    refine ((HasFDerivAt.fun_sum fun j _ ↦ hterm j).add_const c).congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, g]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

theorem euclidItohAbeDiscreteGrad_diag_quadratic_affine {d : ℕ} (a b : Fin d → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclidItohAbeDiscreteGrad (fun z : EuclideanSpace ℝ (Fin d) ↦
        (∑ j : Fin d, ((1 / 2 : ℝ) * a j * z j ^ 2 + b j * z j)) + c) x y =
      gradient (fun z : EuclideanSpace ℝ (Fin d) ↦
        (∑ j : Fin d, ((1 / 2 : ℝ) * a j * z j ^ 2 + b j * z j)) + c)
        ((1 / 2 : ℝ) • (x + y)) := by
  let E : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (∑ j : Fin d, ((1 / 2 : ℝ) * a j * z j ^ 2 + b j * z j)) + c
  ext i; rw [gradient_diag_quadratic_affine a b c]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  by_cases hi : y i = x i
  · have hi' : y.ofLp i = x.ofLp i := hi
    change _root_.NumericalAnalysis.coordDiscreteGradient (E ∘ WithLp.toLp 2) x.ofLp y.ofLp i = _
    rw [_root_.NumericalAnalysis.coordDiscreteGradient_apply_of_eq _ hi',
      ← euclid_gradient_apply_eq_partialDeriv E, gradient_diag_quadratic_affine a b c]
    have hloc :
        (WithLp.toLp 2 (_root_.NumericalAnalysis.coordHybrid x.ofLp y.ofLp i.val)) i = x i := by
      change _root_.NumericalAnalysis.coordHybrid x.ofLp y.ofLp i.val i = x i; simp
    change
      a i * (WithLp.toLp 2 (_root_.NumericalAnalysis.coordHybrid x.ofLp y.ofLp i.val)) i + b i = _
    rw [hloc, hi]; ring
  · have hi' : y.ofLp i ≠ x.ofLp i := hi
    change _root_.NumericalAnalysis.coordDiscreteGradient (E ∘ WithLp.toLp 2) x.ofLp y.ofLp i = _
    rw [_root_.NumericalAnalysis.coordDiscreteGradient_apply_of_ne _ hi']
    have hsplit : (E ∘ WithLp.toLp 2)
          (_root_.NumericalAnalysis.coordHybrid x.ofLp y.ofLp (i.val + 1)) -
        (E ∘ WithLp.toLp 2) (_root_.NumericalAnalysis.coordHybrid x.ofLp y.ofLp i.val) =
        ((1 / 2 : ℝ) * a i * y i ^ 2 + b i * y i) -
          ((1 / 2 : ℝ) * a i * x i ^ 2 + b i * x i) := by
      dsimp only [E, Function.comp_def]; rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
        fun h ↦ (h (Finset.mem_univ i)).elim).trans (by simp)
      have hlt : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun h ↦ hj (Fin.ext h); omega
      simp [hlt]
    rw [hsplit, show ((1 / 2 : ℝ) * a i * y i ^ 2 + b i * y i) -
        ((1 / 2 : ℝ) * a i * x i ^ 2 + b i * x i) =
        (a i * ((1 / 2 : ℝ) * (x i + y i)) + b i) * (y i - x i) from by ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hi)]

end CanonicalItohAbe

end PaperLib.NumericalAnalysis

namespace NumericalAnalysis

section Witnesses

/-- Non-quadratic coupled quartic Hamiltonian $H(x_1, x_2) = x_1^4 + x_1 x_2^2 + x_2^2$ on
$\mathbb{R}^2$ (`Fin 2 → ℝ`). -/
@[expose] def coupledQuarticHamiltonian (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ 4 + x 0 * x 1 ^ 2 + x 1 ^ 2

theorem coupledQuarticHamiltonian_def (x : Fin 2 → ℝ) :
    coupledQuarticHamiltonian x = x 0 ^ 4 + x 0 * x 1 ^ 2 + x 1 ^ 2 := rfl

theorem contDiff_coupledQuarticHamiltonian : ContDiff ℝ 1 coupledQuarticHamiltonian := by
  have h0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).of_le le_top
  have h1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).of_le le_top
  exact (ContDiff.add (ContDiff.pow h0 4) (ContDiff.mul h0 (ContDiff.pow h1 2))).add
    (ContDiff.pow h1 2)

theorem isDiscreteGradient_coupledQuartic_avg :
    IsDiscreteGradient coupledQuarticHamiltonian (avgDiscreteGradient coupledQuarticHamiltonian) :=
  isDiscreteGradient_avgDiscreteGradient contDiff_coupledQuarticHamiltonian

theorem isDiscreteGradient_coupledQuartic_midpoint :
    IsDiscreteGradient coupledQuarticHamiltonian
      (midpointDiscreteGradient coupledQuarticHamiltonian) :=
  isDiscreteGradient_midpointDiscreteGradient contDiff_coupledQuarticHamiltonian

theorem isDiscreteGradient_coupledQuartic_coord :
    IsDiscreteGradient coupledQuarticHamiltonian
      (coordDiscreteGradient coupledQuarticHamiltonian) :=
  isDiscreteGradient_coordDiscreteGradient contDiff_coupledQuarticHamiltonian

theorem exists_not_isDiscreteGradient :
    ∃ (H : (Fin 2 → ℝ) → ℝ) (dg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      ContDiff ℝ 1 H ∧ ¬ IsDiscreteGradient H dg := by
  refine ⟨coupledQuarticHamiltonian, fun _ _ _ ↦ 0, contDiff_coupledQuarticHamiltonian, ?_⟩
  intro hdg; have hmv := hdg.meanValue ![0, 0] ![1, 0]
  simp [coupledQuarticHamiltonian, dotProduct] at hmv

theorem exists_nonSkew_not_energyPreserving :
    ∃ (H : (Fin 2 → ℝ) → ℝ) (dgH : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ)
      (J : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) (x x' : Fin 2 → ℝ),
      IsDiscreteGradient H dgH ∧ J.transpose ≠ -J ∧
      IsDiscreteSkewGradientStep (fun _ _ _ ↦ J) dgH h x x' ∧ H x' ≠ H x := by
  let H : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have hH : ContDiff ℝ 1 H :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).of_le (m := 1) le_top).pow 2 |>.add
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).of_le (m := 1) le_top).pow 2)
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ _
  have hM : (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    fun u v ↦ by simp [M, real_inner_smul_left, real_inner_smul_right]
  have hq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ H u.ofLp) =
      fun u ↦ (1 / 2 : ℝ) * ⟪u, M u⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ + 0 := by
    ext u; simp [H, M, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hgrad : ∀ y : Fin 2 → ℝ, PaperLib.Dynamics.grad H y = (2 : ℝ) • y := fun y ↦ by
    have hg := PaperLib.NumericalAnalysis.euclid_gradient_comp_ofLp H y
    rw [hq, PaperLib.NumericalAnalysis.gradient_quadratic_affine hM 0 0] at hg
    simpa [M] using congrArg WithLp.ofLp hg.symm
  let x : Fin 2 → ℝ := ![1, 0]; let x' : Fin 2 → ℝ := ![3, 0]
  have hdg_val : avgDiscreteGradient H x x' = ![4, 0] := by
    rw [← avfChord_grad_eq_avgDiscreteGradient (continuous_grad_of_contDiff hH),
      show PaperLib.Dynamics.grad H = fun y ↦ (2 : ℝ) • y from funext hgrad,
      show (fun y : Fin 2 → ℝ ↦ (2 : ℝ) • y) =
        fun y ↦ ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y + 0 from by ext; simp,
      PaperLib.NumericalAnalysis.avfChord_affine]
    ext i; fin_cases i <;> norm_num [x, x']
  have hJ : (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose ≠ -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro h; have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ ↦ m 0 0) h; norm_num at this
  have hstep :
      IsDiscreteSkewGradientStep (fun _ _ _ ↦ 1) (avgDiscreteGradient H) (1 / 2) x x' := by
    rw [isDiscreteSkewGradientStep_def, hdg_val]; ext i; fin_cases i <;> norm_num [x, x']
  exact ⟨H, avgDiscreteGradient H, 1, 1 / 2, x, x', isDiscreteGradient_avgDiscreteGradient hH,
    hJ, hstep, by norm_num [H, x, x']⟩
end Witnesses
end NumericalAnalysis
