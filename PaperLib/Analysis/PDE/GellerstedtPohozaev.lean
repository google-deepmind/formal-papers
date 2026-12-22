module

public import PaperLib.Analysis.PDE.Green.FluxDivergence
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
public import TauCeti.Analysis.Green.Jordan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.JordanCurve.Interval

/-!
# Gellerstedt Mixed-Type Operator, Nonhomogeneous Dilation Flow, and Pohožaev Identity

Develops the mixed-type PDE differential calculus, nonhomogeneous scaling, star-shapedness geometry,
and Jordan-domain Pohožaev integral identity for the Gellerstedt operator
`𝒪(u) = -(y ^ m₁) uₓₓ - (x ^ m₂) uᵧᵧ` on the planar domain `ℂ ≃ ℝ²`:

1. **Differential operators and fluxes**: `MixedTypePDE.gellerstedtOp`,
   `MixedTypePDE.gellerstedtFlux`, `MixedTypePDE.gellerstedtEulerField`,
   `MixedTypePDE.gellerstedtEulerDeriv`, `MixedTypePDE.gellerstedtWeightedGradSq`,
   `MixedTypePDE.gellerstedtQuadraticForm`, and `MixedTypePDE.gellerstedtPohozaevFlux`,
   equipped with untagged `_def` and `@[simp, grind =]` `_apply` APIs.
2. **Nonhomogeneous dilation and flow**: `MixedTypePDE.nonhomogeneousDilate`,
   `MixedTypePDE.nonhomogeneousFlow`, ODE flow derivative `nonhomogeneousFlow_hasDerivAt`,
   asymptotic contraction `tendsto_nonhomogeneousFlow_zero`, infinitesimal dilation derivative
   `gellerstedtEulerDeriv_eq_deriv_comp_dilate`, and weighted operator covariance
   `gellerstedtOp_comp_nonhomogeneousDilate`.
3. **Divergence and Jordan-domain Pohožaev identities**:
   `MixedTypePDE.planarDiv_gellerstedtFlux_eq_gellerstedtOp`,
   `MixedTypePDE.pohozaev_div_identity`, and `MixedTypePDE.pohozaev_integral_identity_jordan`.
4. **D-star-shaped geometry and Dirichlet boundary sign**: `MixedTypePDE.IsDStarShaped`,
   `MixedTypePDE.IsDStarlikeCurve`, `MixedTypePDE.isDStarlikeCurve_of_isDStarShaped_hasDerivAt`,
   `MixedTypePDE.isDStarlikeCurve_of_isDStarShaped`, and
   `MixedTypePDE.dirichlet_pohozaev_boundary_integrand_nonneg`.

## Main declarations

- `MixedTypePDE.gellerstedtOp`, `MixedTypePDE.gellerstedtFlux`,
  `MixedTypePDE.gellerstedtEulerField`, `MixedTypePDE.gellerstedtEulerDeriv`,
  `MixedTypePDE.gellerstedtWeightedGradSq`, `MixedTypePDE.gellerstedtQuadraticForm`,
  `MixedTypePDE.nonhomogeneousDilate`, `MixedTypePDE.nonhomogeneousFlow`,
  `MixedTypePDE.IsDStarShaped`, `MixedTypePDE.IsDStarlikeCurve`,
  `MixedTypePDE.gellerstedtPohozaevFlux`
- `MixedTypePDE.nonhomogeneousFlow_hasDerivAt`, `MixedTypePDE.tendsto_nonhomogeneousFlow_zero`
- `MixedTypePDE.gellerstedtEulerDeriv_eq_deriv_comp_dilate`,
  `MixedTypePDE.gellerstedtOp_comp_nonhomogeneousDilate`
- `MixedTypePDE.planarDiv_gellerstedtFlux_eq_gellerstedtOp`,
  `MixedTypePDE.pohozaev_div_identity`, `MixedTypePDE.pohozaev_integral_identity_jordan`
- `MixedTypePDE.isDStarlikeCurve_of_isDStarShaped_hasDerivAt`,
  `MixedTypePDE.isDStarlikeCurve_of_isDStarShaped`,
  `MixedTypePDE.dirichlet_pohozaev_boundary_integrand_nonneg`

## References

* Carlos Alberto Reyes Peña, Olimpio Hiroshi Miyagaki, Rodrigo da Silva Rodrigues, *Nonexistence
  results for a degenerate Goursat type Problem*, arXiv:2411.03970 (2024) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set PaperLib.Green TauCeti TauCeti.Contour TauCeti.Green
  Topology

namespace MixedTypePDE

/-! ### 1. Definitions and Basic Evaluation API -/

/-- Second-order Gellerstedt mixed-type operator
`-(z.im ^ m₁) ∂ₓₓ u z - (z.re ^ m₂) ∂ᵧᵧ u z` on `ℂ ≃ ℝ²`. -/
def gellerstedtOp (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(z.im ^ m₁) * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 -
    (z.re ^ m₂) * fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I

/-- Defining formula for `MixedTypePDE.gellerstedtOp`. -/
theorem gellerstedtOp_def (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtOp m₁ m₂ u z =
      -(z.im ^ m₁) * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 -
        (z.re ^ m₂) * fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I := by
  unfold gellerstedtOp; rfl

/-- Evaluation formula for `MixedTypePDE.gellerstedtOp`. -/
@[simp, grind =]
theorem gellerstedtOp_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtOp m₁ m₂ u z =
      -(z.im ^ m₁) * fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 -
        (z.re ^ m₂) * fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I :=
  gellerstedtOp_def m₁ m₂ u z

/-- Divergence flux field `(-(z.im ^ m₁) ∂ₓ u z, -(z.re ^ m₂) ∂ᵧ u z)` associated with
`gellerstedtOp`. -/
def gellerstedtFlux (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨-(z.im ^ m₁) * fderiv ℝ u z 1, -(z.re ^ m₂) * fderiv ℝ u z Complex.I⟩

/-- Defining formula for `MixedTypePDE.gellerstedtFlux`. -/
theorem gellerstedtFlux_def (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtFlux m₁ m₂ u z =
      ⟨-(z.im ^ m₁) * fderiv ℝ u z 1, -(z.re ^ m₂) * fderiv ℝ u z Complex.I⟩ := by
  unfold gellerstedtFlux; rfl

/-- Evaluation formula for `MixedTypePDE.gellerstedtFlux`. -/
@[simp, grind =]
theorem gellerstedtFlux_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtFlux m₁ m₂ u z =
      ⟨-(z.im ^ m₁) * fderiv ℝ u z 1, -(z.re ^ m₂) * fderiv ℝ u z Complex.I⟩ :=
  gellerstedtFlux_def m₁ m₂ u z

/-- Real part of `MixedTypePDE.gellerstedtFlux`. -/
theorem gellerstedtFlux_re (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    (gellerstedtFlux m₁ m₂ u z).re = -(z.im ^ m₁) * fderiv ℝ u z 1 := by
  rw [gellerstedtFlux_def]

/-- Imaginary part of `MixedTypePDE.gellerstedtFlux`. -/
theorem gellerstedtFlux_im (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    (gellerstedtFlux m₁ m₂ u z).im = -(z.re ^ m₂) * fderiv ℝ u z Complex.I := by
  rw [gellerstedtFlux_def]

/-- Infinitesimal inward nonhomogeneous Euler vector field `(-α x, -β y)` on `ℂ ≃ ℝ²`. -/
def gellerstedtEulerField (α β : ℝ) (z : ℂ) : ℂ := ⟨-α * z.re, -β * z.im⟩

/-- Defining formula for `MixedTypePDE.gellerstedtEulerField`. -/
theorem gellerstedtEulerField_def (α β : ℝ) (z : ℂ) :
    gellerstedtEulerField α β z = ⟨-α * z.re, -β * z.im⟩ := by
  unfold gellerstedtEulerField; rfl

/-- Evaluation formula for `MixedTypePDE.gellerstedtEulerField`. -/
@[simp, grind =]
theorem gellerstedtEulerField_apply (α β : ℝ) (z : ℂ) :
    gellerstedtEulerField α β z = ⟨-α * z.re, -β * z.im⟩ :=
  gellerstedtEulerField_def α β z

/-- Real part of `MixedTypePDE.gellerstedtEulerField`. -/
theorem gellerstedtEulerField_re (α β : ℝ) (z : ℂ) :
    (gellerstedtEulerField α β z).re = -α * z.re := by
  rw [gellerstedtEulerField_def]

/-- Imaginary part of `MixedTypePDE.gellerstedtEulerField`. -/
theorem gellerstedtEulerField_im (α β : ℝ) (z : ℂ) :
    (gellerstedtEulerField α β z).im = -β * z.im := by
  rw [gellerstedtEulerField_def]

/-- Directional derivative `-α x ∂ₓ u - β y ∂ᵧ u` of `u` along `gellerstedtEulerField α β`. -/
def gellerstedtEulerDeriv (α β : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  -α * z.re * fderiv ℝ u z 1 - β * z.im * fderiv ℝ u z Complex.I

/-- Defining formula for `MixedTypePDE.gellerstedtEulerDeriv`. -/
theorem gellerstedtEulerDeriv_def (α β : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtEulerDeriv α β u z =
      -α * z.re * fderiv ℝ u z 1 - β * z.im * fderiv ℝ u z Complex.I := by
  unfold gellerstedtEulerDeriv; rfl

/-- Evaluation formula for `MixedTypePDE.gellerstedtEulerDeriv`. -/
@[simp, grind =]
theorem gellerstedtEulerDeriv_apply (α β : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtEulerDeriv α β u z =
      -α * z.re * fderiv ℝ u z 1 - β * z.im * fderiv ℝ u z Complex.I :=
  gellerstedtEulerDeriv_def α β u z

/-- Nonnegative weighted squared gradient `|y| ^ m₁ (∂ₓ u)² + |x| ^ m₂ (∂ᵧ u)²`. -/
def gellerstedtWeightedGradSq (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  |z.im| ^ m₁ * (fderiv ℝ u z 1) ^ 2 + |z.re| ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2

/-- Defining formula for `MixedTypePDE.gellerstedtWeightedGradSq`. -/
theorem gellerstedtWeightedGradSq_def (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtWeightedGradSq m₁ m₂ u z =
      |z.im| ^ m₁ * (fderiv ℝ u z 1) ^ 2 + |z.re| ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2 := by
  unfold gellerstedtWeightedGradSq; rfl

/-- Evaluation formula for `MixedTypePDE.gellerstedtWeightedGradSq`. -/
@[simp, grind =]
theorem gellerstedtWeightedGradSq_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtWeightedGradSq m₁ m₂ u z =
      |z.im| ^ m₁ * (fderiv ℝ u z 1) ^ 2 + |z.re| ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2 :=
  gellerstedtWeightedGradSq_def m₁ m₂ u z

/-- Signed Gellerstedt quadratic form `y ^ m₁ (∂ₓ u)² + x ^ m₂ (∂ᵧ u)²`. -/
def gellerstedtQuadraticForm (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  z.im ^ m₁ * (fderiv ℝ u z 1) ^ 2 + z.re ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2

/-- Defining formula for `MixedTypePDE.gellerstedtQuadraticForm`. -/
theorem gellerstedtQuadraticForm_def (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtQuadraticForm m₁ m₂ u z =
      z.im ^ m₁ * (fderiv ℝ u z 1) ^ 2 + z.re ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2 := by
  unfold gellerstedtQuadraticForm; rfl

/-- Evaluation formula for `MixedTypePDE.gellerstedtQuadraticForm`. -/
@[simp, grind =]
theorem gellerstedtQuadraticForm_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtQuadraticForm m₁ m₂ u z =
      z.im ^ m₁ * (fderiv ℝ u z 1) ^ 2 + z.re ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2 :=
  gellerstedtQuadraticForm_def m₁ m₂ u z

/-- Nonhomogeneous anisotropic dilation `(λ ^ (-α) x, λ ^ (-β) y)` on `ℂ ≃ ℝ²`. -/
def nonhomogeneousDilate (α β lam : ℝ) (z : ℂ) : ℂ :=
  ⟨lam ^ (-α) * z.re, lam ^ (-β) * z.im⟩

/-- Defining formula for `MixedTypePDE.nonhomogeneousDilate`. -/
theorem nonhomogeneousDilate_def (α β lam : ℝ) (z : ℂ) :
    nonhomogeneousDilate α β lam z = ⟨lam ^ (-α) * z.re, lam ^ (-β) * z.im⟩ := by
  unfold nonhomogeneousDilate; rfl

/-- Evaluation formula for `MixedTypePDE.nonhomogeneousDilate`. -/
@[simp, grind =]
theorem nonhomogeneousDilate_apply (α β lam : ℝ) (z : ℂ) :
    nonhomogeneousDilate α β lam z = ⟨lam ^ (-α) * z.re, lam ^ (-β) * z.im⟩ :=
  nonhomogeneousDilate_def α β lam z

/-- Real part of `MixedTypePDE.nonhomogeneousDilate`. -/
theorem nonhomogeneousDilate_re (α β lam : ℝ) (z : ℂ) :
    (nonhomogeneousDilate α β lam z).re = lam ^ (-α) * z.re := by
  rw [nonhomogeneousDilate_def]

/-- Imaginary part of `MixedTypePDE.nonhomogeneousDilate`. -/
theorem nonhomogeneousDilate_im (α β lam : ℝ) (z : ℂ) :
    (nonhomogeneousDilate α β lam z).im = lam ^ (-β) * z.im := by
  rw [nonhomogeneousDilate_def]

/-- Exponentially reparametrized dilation flow `(e ^ (-α t) x, e ^ (-β t) y)`. -/
def nonhomogeneousFlow (α β t : ℝ) (z : ℂ) : ℂ :=
  ⟨Real.exp (-α * t) * z.re, Real.exp (-β * t) * z.im⟩

/-- Defining formula for `MixedTypePDE.nonhomogeneousFlow`. -/
theorem nonhomogeneousFlow_def (α β t : ℝ) (z : ℂ) :
    nonhomogeneousFlow α β t z = ⟨Real.exp (-α * t) * z.re, Real.exp (-β * t) * z.im⟩ := by
  unfold nonhomogeneousFlow; rfl

/-- Evaluation formula for `MixedTypePDE.nonhomogeneousFlow`. -/
@[simp, grind =]
theorem nonhomogeneousFlow_apply (α β t : ℝ) (z : ℂ) :
    nonhomogeneousFlow α β t z = ⟨Real.exp (-α * t) * z.re, Real.exp (-β * t) * z.im⟩ :=
  nonhomogeneousFlow_def α β t z

/-- Real part of `MixedTypePDE.nonhomogeneousFlow`. -/
theorem nonhomogeneousFlow_re (α β t : ℝ) (z : ℂ) :
    (nonhomogeneousFlow α β t z).re = Real.exp (-α * t) * z.re := by
  rw [nonhomogeneousFlow_def]

/-- Imaginary part of `MixedTypePDE.nonhomogeneousFlow`. -/
theorem nonhomogeneousFlow_im (α β t : ℝ) (z : ℂ) :
    (nonhomogeneousFlow α β t z).im = Real.exp (-β * t) * z.im := by
  rw [nonhomogeneousFlow_def]

/-- Flow-invariance definition of a `D`-star-shaped planar domain with exponents `(α, β)`:
`closure Ω` is forward-invariant under `nonhomogeneousFlow α β t` for all `t ≥ 0`. -/
def IsDStarShaped (α β : ℝ) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → nonhomogeneousFlow α β t z ∈ closure Ω

/-- Defining formula for `MixedTypePDE.IsDStarShaped`. -/
theorem isDStarShaped_def (α β : ℝ) (Ω : Set ℂ) :
    IsDStarShaped α β Ω =
      ∀ z ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → nonhomogeneousFlow α β t z ∈ closure Ω := by
  unfold IsDStarShaped; rfl

/-- Evaluation formula for `MixedTypePDE.IsDStarShaped`. -/
@[simp, grind =]
theorem isDStarShaped_iff (α β : ℝ) (Ω : Set ℂ) :
    IsDStarShaped α β Ω ↔
      ∀ z ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → nonhomogeneousFlow α β t z ∈ closure Ω := by
  rw [isDStarShaped_def]

/-- Boundary `D`-starlikeness condition along a curve `γ : ℝ → ℂ` on `(a, b)` with orientation
sign `σ : ℤ`, expressing `(α x, β y) · η ≥ 0` almost everywhere on `(a, b)`. -/
def IsDStarlikeCurve (α β : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (σ : ℤ) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo a b)),
    0 ≤ (σ : ℝ) * (α * (γ t).re * (deriv γ t).im - β * (γ t).im * (deriv γ t).re)

/-- Defining formula for `MixedTypePDE.IsDStarlikeCurve`. -/
theorem isDStarlikeCurve_def (α β : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (σ : ℤ) :
    IsDStarlikeCurve α β γ a b σ =
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        0 ≤ (σ : ℝ) * (α * (γ t).re * (deriv γ t).im - β * (γ t).im * (deriv γ t).re) := by
  unfold IsDStarlikeCurve; rfl

/-- Evaluation formula for `MixedTypePDE.IsDStarlikeCurve`. -/
@[simp, grind =]
theorem isDStarlikeCurve_iff (α β : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (σ : ℤ) :
    IsDStarlikeCurve α β γ a b σ ↔
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        0 ≤ (σ : ℝ) * (α * (γ t).re * (deriv γ t).im - β * (γ t).im * (deriv γ t).re) := by
  rw [isDStarlikeCurve_def]

/-- Pohožaev multiplier flux field
`2 * gellerstedtEulerDeriv (m₁ + 2) (m₂ + 2) u z • gellerstedtFlux m₁ m₂ u z +
  gellerstedtQuadraticForm m₁ m₂ u z • ⟨-((m₁ + 2) * z.re), -((m₂ + 2) * z.im)⟩`. -/
def gellerstedtPohozaevFlux (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z • gellerstedtFlux m₁ m₂ u z +
    gellerstedtQuadraticForm m₁ m₂ u z • ⟨-((m₁ + 2 : ℝ) * z.re), -((m₂ + 2 : ℝ) * z.im)⟩

/-- Defining formula for `MixedTypePDE.gellerstedtPohozaevFlux`. -/
theorem gellerstedtPohozaevFlux_def (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtPohozaevFlux m₁ m₂ u z =
      2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z • gellerstedtFlux m₁ m₂ u z +
        gellerstedtQuadraticForm m₁ m₂ u z • ⟨-((m₁ + 2 : ℝ) * z.re), -((m₂ + 2 : ℝ) * z.im)⟩ := by
  unfold gellerstedtPohozaevFlux; rfl

/-- Evaluation formula for `MixedTypePDE.gellerstedtPohozaevFlux`. -/
@[simp, grind =]
theorem gellerstedtPohozaevFlux_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtPohozaevFlux m₁ m₂ u z =
      2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z • gellerstedtFlux m₁ m₂ u z +
        gellerstedtQuadraticForm m₁ m₂ u z • ⟨-((m₁ + 2 : ℝ) * z.re), -((m₂ + 2 : ℝ) * z.im)⟩ :=
  gellerstedtPohozaevFlux_def m₁ m₂ u z

/-- Real part of `MixedTypePDE.gellerstedtPohozaevFlux`. -/
theorem gellerstedtPohozaevFlux_re (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    (gellerstedtPohozaevFlux m₁ m₂ u z).re =
      2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * (gellerstedtFlux m₁ m₂ u z).re -
        gellerstedtQuadraticForm m₁ m₂ u z * ((m₁ + 2 : ℝ) * z.re) := by
  rw [gellerstedtPohozaevFlux_def]
  simp only [add_re, smul_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, smul_eq_mul, mul_neg]
  ring

/-- Imaginary part of `MixedTypePDE.gellerstedtPohozaevFlux`. -/
theorem gellerstedtPohozaevFlux_im (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    (gellerstedtPohozaevFlux m₁ m₂ u z).im =
      2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * (gellerstedtFlux m₁ m₂ u z).im -
        gellerstedtQuadraticForm m₁ m₂ u z * ((m₂ + 2 : ℝ) * z.im) := by
  rw [gellerstedtPohozaevFlux_def]
  simp only [add_im, smul_im, mul_im, re_ofNat, im_ofNat, zero_mul, smul_eq_mul, mul_neg]
  ring

/-! ### 2. Private Calculus Helpers -/

private lemma complex_basis_decomp (w : ℂ) : w = w.re • (1 : ℂ) + w.im • Complex.I := by
  apply Complex.ext <;> simp

private lemma fderiv_apply_decomp (f : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ f z w = w.re * fderiv ℝ f z 1 + w.im * fderiv ℝ f z Complex.I := by
  conv_lhs => rw [complex_basis_decomp w]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma hasFDerivAt_re_c (z : ℂ) : HasFDerivAt Complex.re Complex.reCLM z :=
  Complex.reCLM.hasFDerivAt

private lemma hasFDerivAt_im_c (z : ℂ) : HasFDerivAt Complex.im Complex.imCLM z :=
  Complex.imCLM.hasFDerivAt

private lemma hasFDerivAt_fderiv_apply_c {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    HasFDerivAt (fun w ↦ fderiv ℝ u w v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) z)) z := by
  convert ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v z) using 1
  ext w; simp

private lemma fderiv_apply_symm {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z 1 := by
  rw [(hasFDerivAt_fderiv_apply_c hu 1).fderiv, (hasFDerivAt_fderiv_apply_c hu Complex.I).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq Complex.I 1

private lemma gellerstedtEulerDeriv_eq_fderiv (α β : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtEulerDeriv α β u z = fderiv ℝ u z (gellerstedtEulerField α β z) := by
  rw [fderiv_apply_decomp, gellerstedtEulerField_re, gellerstedtEulerField_im,
    gellerstedtEulerDeriv_apply]
  ring

private lemma hasFDerivAt_re_pow (m : ℕ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ w.re ^ m) (((m : ℝ) * z.re ^ (m - 1)) • Complex.reCLM) z :=
  (hasDerivAt_pow m z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt

private lemma hasFDerivAt_im_pow (m : ℕ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ w.im ^ m) (((m : ℝ) * z.im ^ (m - 1)) • Complex.imCLM) z :=
  (hasDerivAt_pow m z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

/-! ### 3. Flow, Dilation Covariance, and Divergence Identities -/

/-- The curve `t ↦ nonhomogeneousFlow α β t z` is an integral curve of
`gellerstedtEulerField α β`. -/
theorem nonhomogeneousFlow_hasDerivAt (α β t : ℝ) (z : ℂ) :
    HasDerivAt (fun s ↦ nonhomogeneousFlow α β s z)
      (gellerstedtEulerField α β (nonhomogeneousFlow α β t z)) t := by
  have hre : HasDerivAt (fun s ↦ Real.exp (-α * s) * z.re)
      (-α * (Real.exp (-α * t) * z.re)) t := by
    have hs : HasDerivAt (fun s ↦ -α * s) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hs.exp.mul_const z.re)
  have him : HasDerivAt (fun s ↦ Real.exp (-β * s) * z.im)
      (-β * (Real.exp (-β * t) * z.im)) t := by
    have hs : HasDerivAt (fun s ↦ -β * s) (-β) t := by
      simpa using (hasDerivAt_id t).const_mul (-β)
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hs.exp.mul_const z.im)
  have hcomb := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hre.prodMk him)
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · apply Complex.ext
    · simp only [Function.comp_apply, Complex.equivRealProdCLM_symm_apply, add_re, ofReal_re,
        mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, nonhomogeneousFlow_re]
    · simp only [Function.comp_apply, Complex.equivRealProdCLM_symm_apply, add_im, ofReal_im,
        mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, nonhomogeneousFlow_im]
  · apply Complex.ext
    · simp only [ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply, add_re,
        ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        gellerstedtEulerField_re, nonhomogeneousFlow_re]
    · simp only [ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply, add_im,
        ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add,
        gellerstedtEulerField_im, nonhomogeneousFlow_im]

/-- When `0 < α` and `0 < β`, `nonhomogeneousFlow α β t z → 0` as `t → +∞`. -/
theorem tendsto_nonhomogeneousFlow_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℂ) :
    Tendsto (fun t ↦ nonhomogeneousFlow α β t z) atTop (𝓝 0) := by
  have hre : Tendsto (fun t ↦ Real.exp (-α * t) * z.re) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ -α * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hmul).mul_const z.re
  have him : Tendsto (fun t ↦ Real.exp (-β * t) * z.im) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ -β * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hmul).mul_const z.im
  have hcomb : Tendsto (fun t ↦ Complex.equivRealProdCLM.symm
      (Real.exp (-α * t) * z.re, Real.exp (-β * t) * z.im))
      atTop (𝓝 (Complex.equivRealProdCLM.symm (0, 0))) :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp (hre.prodMk_nhds him)
  refine (hcomb.congr' (Filter.Eventually.of_forall fun t ↦ ?_)).trans ?_
  · apply Complex.ext
    · simp only [Complex.equivRealProdCLM_symm_apply, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero, nonhomogeneousFlow_re]
    · simp only [Complex.equivRealProdCLM_symm_apply, add_im, ofReal_im, mul_im, ofReal_re, I_im,
        mul_one, I_re, mul_zero, add_zero, zero_add, nonhomogeneousFlow_im]
  · simp

/-- Infinitesimal generator of `nonhomogeneousDilate` at `lam = 1`:
`d/dλ [u(ϕ_λ(z))]_{λ = 1} = gellerstedtEulerDeriv α β u z`. -/
theorem gellerstedtEulerDeriv_eq_deriv_comp_dilate {α β : ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    deriv (fun lam : ℝ ↦ u (nonhomogeneousDilate α β lam z)) 1 =
      gellerstedtEulerDeriv α β u z := by
  have hre : HasDerivAt (fun lam : ℝ ↦ lam ^ (-α) * z.re) (-α * z.re) 1 := by
    have hp : HasDerivAt (fun lam : ℝ ↦ lam ^ (-α)) (-α * (1 : ℝ) ^ (-α - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa using hp.mul_const z.re
  have him : HasDerivAt (fun lam : ℝ ↦ lam ^ (-β) * z.im) (-β * z.im) 1 := by
    have hp : HasDerivAt (fun lam : ℝ ↦ lam ^ (-β)) (-β * (1 : ℝ) ^ (-β - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa using hp.mul_const z.im
  have hdil : HasDerivAt (fun lam : ℝ ↦ nonhomogeneousDilate α β lam z)
      (gellerstedtEulerField α β z) 1 := by
    have hcomb := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 1 (hre.prodMk him)
    refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ ?_)).congr_deriv ?_
    · apply Complex.ext
      · simp only [Function.comp_apply, Complex.equivRealProdCLM_symm_apply, add_re, ofReal_re,
          mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
          nonhomogeneousDilate_re]
      · simp only [Function.comp_apply, Complex.equivRealProdCLM_symm_apply, add_im, ofReal_im,
          mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add,
          nonhomogeneousDilate_im]
    · apply Complex.ext
      · simp only [ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply, add_re,
          ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
          gellerstedtEulerField_re]
      · simp only [ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply, add_im,
          ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add,
          gellerstedtEulerField_im]
  have h1 : nonhomogeneousDilate α β 1 z = z := by
    apply Complex.ext
    · rw [nonhomogeneousDilate_re]; simp
    · rw [nonhomogeneousDilate_im]; simp
  have hcomp := hu.hasFDerivAt.comp_hasDerivAt_of_eq 1 hdil h1.symm
  rw [show (fun lam : ℝ ↦ u (nonhomogeneousDilate α β lam z)) =
      u ∘ (fun lam : ℝ ↦ nonhomogeneousDilate α β lam z) from rfl, hcomp.deriv,
    gellerstedtEulerDeriv_eq_fderiv]

private noncomputable def dilateCLM (α β lam : ℝ) : ℂ →L[ℝ] ℂ :=
  (lam ^ (-α) • Complex.reCLM).smulRight (1 : ℂ) +
    (lam ^ (-β) • Complex.imCLM).smulRight Complex.I

private lemma dilateCLM_apply (α β lam : ℝ) (z : ℂ) :
    dilateCLM α β lam z = nonhomogeneousDilate α β lam z := by
  apply Complex.ext
  · simp [dilateCLM]
  · simp [dilateCLM]

private lemma dilateCLM_one (α β lam : ℝ) : dilateCLM α β lam 1 = (lam ^ (-α) : ℝ) • (1 : ℂ) := by
  apply Complex.ext <;> simp [dilateCLM]

private lemma dilateCLM_I (α β lam : ℝ) :
    dilateCLM α β lam Complex.I = (lam ^ (-β) : ℝ) • Complex.I := by
  apply Complex.ext <;> simp [dilateCLM]

private lemma contDiff_nonhomogeneousDilate (α β lam : ℝ) :
    ContDiff ℝ 2 (nonhomogeneousDilate α β lam) := by
  have heq : nonhomogeneousDilate α β lam = dilateCLM α β lam := by
    funext w
    exact (dilateCLM_apply α β lam w).symm
  rw [heq]
  exact (dilateCLM α β lam).contDiff

private lemma fderiv_nonhomogeneousDilate (α β lam : ℝ) (z : ℂ) :
    fderiv ℝ (nonhomogeneousDilate α β lam) z = dilateCLM α β lam := by
  have heq : nonhomogeneousDilate α β lam = dilateCLM α β lam := by
    funext w
    exact (dilateCLM_apply α β lam w).symm
  rw [heq]
  exact (dilateCLM α β lam).hasFDerivAt.fderiv

private lemma snd_fderiv_nonhomogeneousDilate (α β lam : ℝ) (z : ℂ) :
    fderiv ℝ (fderiv ℝ (nonhomogeneousDilate α β lam)) z = 0 := by
  have heq : fderiv ℝ (nonhomogeneousDilate α β lam) = fun _ ↦ dilateCLM α β lam :=
    funext (fderiv_nonhomogeneousDilate α β lam)
  rw [heq]
  simp

/-- Weighted dilation covariance of `gellerstedtOp` under
`nonhomogeneousDilate (m₁ + 2) (m₂ + 2) lam` (`0 < lam`):
`𝒪(u ∘ ϕ_lam)(z) = lam ^ (m₁ * m₂ - 4) * 𝒪(u)(ϕ_lam(z))`. -/
theorem gellerstedtOp_comp_nonhomogeneousDilate {m₁ m₂ : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z)) :
    gellerstedtOp m₁ m₂
      (fun w ↦ u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam w)) z =
      lam ^ ((m₁ : ℝ) * m₂ - 4) *
        gellerstedtOp m₁ m₂ u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z) := by
  let α : ℝ := m₁ + 2
  let β : ℝ := m₂ + 2
  let φ : ℂ → ℂ := nonhomogeneousDilate α β lam
  have hφ2 : ContDiffAt ℝ 2 φ z := (contDiff_nonhomogeneousDilate α β lam).contDiffAt
  have h11 : fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w 1) z 1 =
      fderiv ℝ (fderiv ℝ (u ∘ φ)) z 1 1 :=
    (hasFDerivAt_fderiv_apply_c (hu.comp z hφ2) 1).fderiv ▸ rfl
  have hII : fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w Complex.I) z Complex.I =
      fderiv ℝ (fderiv ℝ (u ∘ φ)) z Complex.I Complex.I :=
    (hasFDerivAt_fderiv_apply_c (hu.comp z hφ2) Complex.I).fderiv ▸ rfl
  have hu11 : fderiv ℝ (fun w ↦ fderiv ℝ u w 1) (φ z) 1 =
      fderiv ℝ (fderiv ℝ u) (φ z) 1 1 :=
    (hasFDerivAt_fderiv_apply_c hu 1).fderiv ▸ rfl
  have huII : fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) (φ z) Complex.I =
      fderiv ℝ (fderiv ℝ u) (φ z) Complex.I Complex.I :=
    (hasFDerivAt_fderiv_apply_c hu Complex.I).fderiv ▸ rfl
  have hcomp1 := TauCeti.fderiv_fderiv_comp_apply hu hφ2 1 1
  have hcompI := TauCeti.fderiv_fderiv_comp_apply hu hφ2 Complex.I Complex.I
  rw [fderiv_nonhomogeneousDilate, dilateCLM_one, snd_fderiv_nonhomogeneousDilate] at hcomp1
  rw [fderiv_nonhomogeneousDilate, dilateCLM_I, snd_fderiv_nonhomogeneousDilate] at hcompI
  simp only [zero_apply, map_zero, add_zero, ContinuousLinearMap.map_smul,
    smul_apply, smul_eq_mul] at hcomp1 hcompI
  have hy : z.im ^ m₁ = lam ^ ((m₁ : ℝ) * β) * (φ z).im ^ m₁ := by
    calc
      z.im ^ m₁ = (lam ^ β * (lam ^ (-β) * z.im)) ^ m₁ := by
        rw [← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = (lam ^ β) ^ m₁ * (φ z).im ^ m₁ := by rw [nonhomogeneousDilate_im, mul_pow]
      _ = lam ^ ((m₁ : ℝ) * β) * (φ z).im ^ m₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, mul_comm β (m₁ : ℝ)]
  have hx : z.re ^ m₂ = lam ^ ((m₂ : ℝ) * α) * (φ z).re ^ m₂ := by
    calc
      z.re ^ m₂ = (lam ^ α * (lam ^ (-α) * z.re)) ^ m₂ := by
        rw [← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = (lam ^ α) ^ m₂ * (φ z).re ^ m₂ := by rw [nonhomogeneousDilate_re, mul_pow]
      _ = lam ^ ((m₂ : ℝ) * α) * (φ z).re ^ m₂ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, mul_comm α (m₂ : ℝ)]
  have hexp1 : lam ^ ((m₁ : ℝ) * β) * (lam ^ (-α) * lam ^ (-α)) = lam ^ ((m₁ : ℝ) * m₂ - 4) := by
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1
    dsimp only [α, β]
    ring
  have hexp2 : lam ^ ((m₂ : ℝ) * α) * (lam ^ (-β) * lam ^ (-β)) = lam ^ ((m₁ : ℝ) * m₂ - 4) := by
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1
    dsimp only [α, β]
    ring
  rw [gellerstedtOp_apply, gellerstedtOp_apply]
  change -(z.im ^ m₁) * fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w 1) z 1 -
      (z.re ^ m₂) * fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w Complex.I) z Complex.I = _
  rw [h11, hII, hcomp1, hcompI, hu11, huII, hy, hx]
  calc
    -(lam ^ ((m₁ : ℝ) * β) * (φ z).im ^ m₁) *
          (lam ^ (-α) * (lam ^ (-α) * fderiv ℝ (fderiv ℝ u) (φ z) 1 1)) -
        lam ^ ((m₂ : ℝ) * α) * (φ z).re ^ m₂ *
          (lam ^ (-β) * (lam ^ (-β) * fderiv ℝ (fderiv ℝ u) (φ z) Complex.I Complex.I))
      = (lam ^ ((m₁ : ℝ) * β) * (lam ^ (-α) * lam ^ (-α))) *
          (-((φ z).im ^ m₁) * fderiv ℝ (fderiv ℝ u) (φ z) 1 1) +
        (lam ^ ((m₂ : ℝ) * α) * (lam ^ (-β) * lam ^ (-β))) *
          (-((φ z).re ^ m₂) * fderiv ℝ (fderiv ℝ u) (φ z) Complex.I Complex.I) := by ring
    _ = lam ^ ((m₁ : ℝ) * m₂ - 4) *
          (-((φ z).im ^ m₁) * fderiv ℝ (fderiv ℝ u) (φ z) 1 1 -
            (φ z).re ^ m₂ * fderiv ℝ (fderiv ℝ u) (φ z) Complex.I Complex.I) := by
      rw [hexp1, hexp2]; ring

/-- The planar divergence of `gellerstedtFlux m₁ m₂ u` equals `gellerstedtOp m₁ m₂ u` at every
`C²` point `z`. -/
theorem planarDiv_gellerstedtFlux_eq_gellerstedtOp {m₁ m₂ : ℕ} {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    planarDiv (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) z = gellerstedtOp m₁ m₂ u z := by
  have him_pow := (hasFDerivAt_im_pow m₁ z).neg
  have hre_pow := (hasFDerivAt_re_pow m₂ z).neg
  have hu1 := hasFDerivAt_fderiv_apply_c hu 1
  have huI := hasFDerivAt_fderiv_apply_c hu Complex.I
  have hX : HasFDerivAt (fun w ↦ -(w.im ^ m₁) * fderiv ℝ u w 1)
      ((-(z.im ^ m₁)) • ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z)) +
        fderiv ℝ u z 1 • (-(((m₁ : ℝ) * z.im ^ (m₁ - 1)) • Complex.imCLM))) z :=
    him_pow.mul hu1
  have hY : HasFDerivAt (fun w ↦ -(w.re ^ m₂) * fderiv ℝ u w Complex.I)
      ((-(z.re ^ m₂)) • ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp
          (fderiv ℝ (fderiv ℝ u) z)) +
        fderiv ℝ u z Complex.I • (-(((m₂ : ℝ) * z.re ^ (m₂ - 1)) • Complex.reCLM))) z :=
    hre_pow.mul huI
  rw [planarDiv_apply, gellerstedtOp_apply]
  simp_rw [gellerstedtFlux_re, gellerstedtFlux_im]
  rw [hX.fderiv, hY.fderiv, (hasFDerivAt_fderiv_apply_c hu 1).fderiv,
    (hasFDerivAt_fderiv_apply_c hu Complex.I).fderiv]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Complex.imCLM_apply, Complex.reCLM_apply, one_im, I_re,
    smul_eq_mul, mul_zero, neg_zero, add_zero]
  ring

/-- Pointwise Pohožaev divergence identity at a `C²` point `z` for `gellerstedtPohozaevFlux`:
`div(gellerstedtPohozaevFlux m₁ m₂ u)(z) =
  2 * gellerstedtEulerDeriv (m₁ + 2) (m₂ + 2) u z * gellerstedtOp m₁ m₂ u z -
  ((m₁ : ℝ) + m₂ + m₁ * m₂) * gellerstedtQuadraticForm m₁ m₂ u z`. -/
theorem pohozaev_div_identity {m₁ m₂ : ℕ} {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    planarDiv (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) z =
      2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * gellerstedtOp m₁ m₂ u z -
        ((m₁ : ℝ) + m₂ + m₁ * m₂) * gellerstedtQuadraticForm m₁ m₂ u z := by
  let α : ℝ := m₁ + 2
  let β : ℝ := m₂ + 2
  let Du : ℂ → ℝ := fun w ↦ gellerstedtEulerDeriv α β u w
  let Fx : ℂ → ℝ := fun w ↦ (gellerstedtFlux m₁ m₂ u w).re
  let Fy : ℂ → ℝ := fun w ↦ (gellerstedtFlux m₁ m₂ u w).im
  let Q : ℂ → ℝ := fun w ↦ gellerstedtQuadraticForm m₁ m₂ u w
  let u₁ : ℂ → ℝ := fun w ↦ fderiv ℝ u w 1
  let u₂ : ℂ → ℝ := fun w ↦ fderiv ℝ u w Complex.I
  have hu₁ : HasFDerivAt u₁ ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    hasFDerivAt_fderiv_apply_c hu 1
  have hu₂ : HasFDerivAt u₂
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    hasFDerivAt_fderiv_apply_c hu Complex.I
  have hx_mul_u₁ : HasFDerivAt (fun w ↦ (-α) * w.re * u₁ w)
      (((-α) * z.re) • ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z)) +
        u₁ z • ((-α) • Complex.reCLM)) z :=
    ((hasFDerivAt_re_c z).const_mul (-α)).mul hu₁
  have hy_mul_u₂ : HasFDerivAt (fun w ↦ β * w.im * u₂ w)
      ((β * z.im) • ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z)) +
        u₂ z • (β • Complex.imCLM)) z :=
    ((hasFDerivAt_im_c z).const_mul β).mul hu₂
  have hDu_deriv : HasFDerivAt Du
      ((((-α) * z.re) • ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z)) +
        u₁ z • ((-α) • Complex.reCLM)) -
      ((β * z.im) • ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z)) +
        u₂ z • (β • Complex.imCLM))) z := by
    have heq : Du = (fun w ↦ (-α) * w.re * u₁ w - β * w.im * u₂ w) := by
      ext w
      dsimp only [Du, u₁, u₂]
      rw [gellerstedtEulerDeriv_apply]
    rw [heq]
    exact hx_mul_u₁.sub hy_mul_u₂
  have hDu : DifferentiableAt ℝ Du z := hDu_deriv.differentiableAt
  have hDu_fderiv : fderiv ℝ Du z =
      (((-α) * z.re) • ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z)) +
        u₁ z • ((-α) • Complex.reCLM)) -
      ((β * z.im) • ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z)) +
        u₂ z • (β • Complex.imCLM)) :=
    hDu_deriv.fderiv
  have hFx_d : HasFDerivAt Fx
      ((-(z.im ^ m₁)) • ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z)) +
        u₁ z • (-(((m₁ : ℝ) * z.im ^ (m₁ - 1)) • Complex.imCLM))) z :=
    (hasFDerivAt_im_pow m₁ z).neg.mul hu₁
  have hFy_d : HasFDerivAt Fy
      ((-(z.re ^ m₂)) • ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp
          (fderiv ℝ (fderiv ℝ u) z)) +
        u₂ z • (-(((m₂ : ℝ) * z.re ^ (m₂ - 1)) • Complex.reCLM))) z :=
    (hasFDerivAt_re_pow m₂ z).neg.mul hu₂
  have hq1_p : HasFDerivAt (fun w ↦ u₁ w ^ 2)
      ((2 * u₁ z) • ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z))) z := by
    have hp := (hasDerivAt_pow 2 (u₁ z)).comp_hasFDerivAt z hu₁
    refine hp.congr_fderiv ?_
    ext w
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hq2_p : HasFDerivAt (fun w ↦ u₂ w ^ 2)
      ((2 * u₂ z) • ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp
        (fderiv ℝ (fderiv ℝ u) z))) z := by
    have hp := (hasDerivAt_pow 2 (u₂ z)).comp_hasFDerivAt z hu₂
    refine hp.congr_fderiv ?_
    ext w
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hQ_d : HasFDerivAt Q
      ((z.im ^ m₁ • ((2 * u₁ z) •
          ((ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z))) +
        u₁ z ^ 2 • (((m₁ : ℝ) * z.im ^ (m₁ - 1)) • Complex.imCLM)) +
       (z.re ^ m₂ • ((2 * u₂ z) •
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z))) +
        u₂ z ^ 2 • (((m₂ : ℝ) * z.re ^ (m₂ - 1)) • Complex.reCLM))) z := by
    have heq : Q = (fun w ↦ w.im ^ m₁ * u₁ w ^ 2 + w.re ^ m₂ * u₂ w ^ 2) := by
      ext w; exact gellerstedtQuadraticForm_apply m₁ m₂ u w
    rw [heq]
    exact ((hasFDerivAt_im_pow m₁ z).mul hq1_p).add ((hasFDerivAt_re_pow m₂ z).mul hq2_p)
  have hdiv_FxFy : planarDiv Fx Fy z = gellerstedtOp m₁ m₂ u z :=
    planarDiv_gellerstedtFlux_eq_gellerstedtOp hu
  have hQx : DifferentiableAt ℝ (fun w ↦ Q w * (α * w.re)) z :=
    hQ_d.differentiableAt.mul ((hasFDerivAt_re_c z).const_mul α).differentiableAt
  have hQy : DifferentiableAt ℝ (fun w ↦ Q w * (β * w.im)) z :=
    hQ_d.differentiableAt.mul ((hasFDerivAt_im_c z).const_mul β).differentiableAt
  have hDFx : DifferentiableAt ℝ (fun w ↦ 2 * Du w * Fx w) z :=
    (hDu.const_mul (2 : ℝ)).mul hFx_d.differentiableAt
  have hDFy : DifferentiableAt ℝ (fun w ↦ 2 * Du w * Fy w) z :=
    (hDu.const_mul (2 : ℝ)).mul hFy_d.differentiableAt
  have hsplit : planarDiv (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) z =
      planarDiv (fun w ↦ 2 * Du w * Fx w) (fun w ↦ 2 * Du w * Fy w) z -
        planarDiv (fun w ↦ Q w * (α * w.re)) (fun w ↦ Q w * (β * w.im)) z := by
    have hre : (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re) =
        (fun w ↦ 2 * Du w * Fx w) - (fun w ↦ Q w * (α * w.re)) := by
      ext w; exact gellerstedtPohozaevFlux_re m₁ m₂ u w
    have him : (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) =
        (fun w ↦ 2 * Du w * Fy w) - (fun w ↦ Q w * (β * w.im)) := by
      ext w; exact gellerstedtPohozaevFlux_im m₁ m₂ u w
    rw [hre, him]
    exact planarDiv_sub hDFx hDFy hQx hQy
  have hdiv1 : planarDiv (fun w ↦ 2 * Du w * Fx w) (fun w ↦ 2 * Du w * Fy w) z =
      (2 * Du z) * gellerstedtOp m₁ m₂ u z +
        (2 * fderiv ℝ Du z 1 * Fx z + 2 * fderiv ℝ Du z Complex.I * Fy z) := by
    have heq1 : (fun w ↦ 2 * Du w * Fx w) = fun w ↦ (2 * Du w) * Fx w := by
      ext w; ring
    have heq2 : (fun w ↦ 2 * Du w * Fy w) = fun w ↦ (2 * Du w) * Fy w := by
      ext w; ring
    rw [heq1, heq2, planarDiv_mul_left (hDu.const_mul (2 : ℝ)) hFx_d.differentiableAt
      hFy_d.differentiableAt, hdiv_FxFy]
    have h2Du : fderiv ℝ (fun w ↦ 2 * Du w) z = (2 : ℝ) • fderiv ℝ Du z :=
      (hDu.hasFDerivAt.const_mul (2 : ℝ)).fderiv
    rw [h2Du]
    simp only [smul_apply, smul_eq_mul]
  have hdiv2 : planarDiv (fun w ↦ Q w * (α * w.re)) (fun w ↦ Q w * (β * w.im)) z =
      fderiv ℝ Q z 1 * (α * z.re) + fderiv ℝ Q z Complex.I * (β * z.im) +
        (α + β) * Q z := by
    have h1 : HasFDerivAt (fun w ↦ Q w * (α * w.re))
        (Q z • (α • Complex.reCLM) + (α * z.re) • fderiv ℝ Q z) z :=
      hQ_d.differentiableAt.hasFDerivAt.mul ((hasFDerivAt_re_c z).const_mul α)
    have h2 : HasFDerivAt (fun w ↦ Q w * (β * w.im))
        (Q z • (β • Complex.imCLM) + (β * z.im) • fderiv ℝ Q z) z :=
      hQ_d.differentiableAt.hasFDerivAt.mul ((hasFDerivAt_im_c z).const_mul β)
    rw [planarDiv_apply, h1.fderiv, h2.fderiv]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re, I_im,
      smul_eq_mul, mul_one]
    ring
  have hDu1 : fderiv ℝ Du z 1 = -α * u₁ z - α * z.re * fderiv ℝ u₁ z 1 -
      β * z.im * fderiv ℝ u₂ z 1 := by
    rw [hDu_fderiv]
    simp only [sub_apply, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re,
      one_im, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
      hu₁.fderiv, hu₂.fderiv]
    ring
  have hDuI : fderiv ℝ Du z Complex.I = -β * u₂ z - α * z.re * fderiv ℝ u₁ z Complex.I -
      β * z.im * fderiv ℝ u₂ z Complex.I := by
    rw [hDu_fderiv]
    simp only [sub_apply, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, I_re,
      I_im, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
      hu₁.fderiv, hu₂.fderiv]
    ring
  have hQ1 : fderiv ℝ Q z 1 =
      2 * z.im ^ m₁ * u₁ z * fderiv ℝ u₁ z 1 +
      2 * z.re ^ m₂ * u₂ z * fderiv ℝ u₂ z 1 +
      (m₂ : ℝ) * z.re ^ (m₂ - 1) * u₂ z ^ 2 := by
    rw [hQ_d.fderiv]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re, one_im,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
      hu₁.fderiv, hu₂.fderiv]
    ring
  have hQI : fderiv ℝ Q z Complex.I =
      2 * z.im ^ m₁ * u₁ z * fderiv ℝ u₁ z Complex.I +
      2 * z.re ^ m₂ * u₂ z * fderiv ℝ u₂ z Complex.I +
      (m₁ : ℝ) * z.im ^ (m₁ - 1) * u₁ z ^ 2 := by
    rw [hQ_d.fderiv]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, I_re, I_im,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
      hu₁.fderiv, hu₂.fderiv]
    ring
  have hsymm : fderiv ℝ u₁ z Complex.I = fderiv ℝ u₂ z 1 := fderiv_apply_symm hu
  have hpow1 : z.im * z.im ^ (m₁ - 1) * (m₁ : ℝ) = (m₁ : ℝ) * z.im ^ m₁ := by
    cases m₁ with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one]
      rw [pow_succ']
      ring
  have hpow2 : z.re * z.re ^ (m₂ - 1) * (m₂ : ℝ) = (m₂ : ℝ) * z.re ^ m₂ := by
    cases m₂ with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one]
      rw [pow_succ']
      ring
  rw [hsplit, hdiv1, hdiv2, hDu1, hDuI, hQ1, hQI]
  dsimp only [Fx, Fy, Q]
  rw [gellerstedtFlux_re, gellerstedtFlux_im, gellerstedtQuadraticForm_apply]
  change 2 * Du z * gellerstedtOp m₁ m₂ u z +
      (2 * (-α * u₁ z - α * z.re * fderiv ℝ u₁ z 1 - β * z.im * fderiv ℝ u₂ z 1) *
          (-(z.im ^ m₁) * u₁ z) +
        2 * (-β * u₂ z - α * z.re * fderiv ℝ u₁ z Complex.I -
          β * z.im * fderiv ℝ u₂ z Complex.I) * (-(z.re ^ m₂) * u₂ z)) -
      ((2 * z.im ^ m₁ * u₁ z * fderiv ℝ u₁ z 1 + 2 * z.re ^ m₂ * u₂ z * fderiv ℝ u₂ z 1 +
          (m₂ : ℝ) * z.re ^ (m₂ - 1) * u₂ z ^ 2) * (α * z.re) +
        (2 * z.im ^ m₁ * u₁ z * fderiv ℝ u₁ z Complex.I +
          2 * z.re ^ m₂ * u₂ z * fderiv ℝ u₂ z Complex.I +
          (m₁ : ℝ) * z.im ^ (m₁ - 1) * u₁ z ^ 2) * (β * z.im) +
        (α + β) * (z.im ^ m₁ * u₁ z ^ 2 + z.re ^ m₂ * u₂ z ^ 2)) = _
  rw [hsymm]
  dsimp only [α, β, Du]
  linear_combination -(u₂ z ^ 2 * ((m₁ : ℝ) + 2) * hpow2) -
    u₁ z ^ 2 * ((m₂ : ℝ) + 2) * hpow1

/-! ### 4. Jordan-Domain Pohožaev Integral Identity and D-Star-Shaped Boundary Sign -/

private lemma contDiffOn_fderiv_apply_c {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (v : ℂ) :
    ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ u w v) U :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hU (by norm_num))

private lemma contDiffOn_gellerstedtEulerDeriv {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u) U := by
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := Complex.imCLM.contDiff.contDiffOn
  have heq : gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u =
      fun w ↦ (-(m₁ + 2 : ℝ) * w.re) * fderiv ℝ u w 1 -
        ((m₂ + 2 : ℝ) * w.im) * fderiv ℝ u w Complex.I := by
    ext w; exact gellerstedtEulerDeriv_apply (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u w
  rw [heq]
  exact ((contDiffOn_const.mul hre).mul (contDiffOn_fderiv_apply_c hU hu 1)).sub
    ((contDiffOn_const.mul him).mul (contDiffOn_fderiv_apply_c hU hu Complex.I))

private lemma contDiffOn_gellerstedtFlux_re_im {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) U ∧
      ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) U := by
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := Complex.imCLM.contDiff.contDiffOn
  have hfx : (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) =
      fun w ↦ -(w.im ^ m₁) * fderiv ℝ u w 1 := by
    ext w; exact gellerstedtFlux_re m₁ m₂ u w
  have hfy : (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) =
      fun w ↦ -(w.re ^ m₂) * fderiv ℝ u w Complex.I := by
    ext w; exact gellerstedtFlux_im m₁ m₂ u w
  rw [hfx, hfy]
  exact ⟨((him.pow m₁).neg).mul (contDiffOn_fderiv_apply_c hU hu 1),
    ((hre.pow m₂).neg).mul (contDiffOn_fderiv_apply_c hU hu Complex.I)⟩

private lemma contDiffOn_gellerstedtQuadraticForm {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (gellerstedtQuadraticForm m₁ m₂ u) U := by
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := Complex.imCLM.contDiff.contDiffOn
  have heq : gellerstedtQuadraticForm m₁ m₂ u =
      fun w ↦ w.im ^ m₁ * (fderiv ℝ u w 1) ^ 2 + w.re ^ m₂ * (fderiv ℝ u w Complex.I) ^ 2 := by
    ext w; exact gellerstedtQuadraticForm_apply m₁ m₂ u w
  rw [heq]
  exact ((him.pow m₁).mul ((contDiffOn_fderiv_apply_c hU hu 1).pow 2)).add
    ((hre.pow m₂).mul ((contDiffOn_fderiv_apply_c hU hu Complex.I).pow 2))

private lemma contDiffOn_gellerstedtPohozaevFlux_re_im {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re) U ∧
      ContDiffOn ℝ 1 (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) U := by
  have hDu := contDiffOn_gellerstedtEulerDeriv (m₁ := m₁) (m₂ := m₂) hU hu
  obtain ⟨hFx, hFy⟩ := contDiffOn_gellerstedtFlux_re_im (m₁ := m₁) (m₂ := m₂) hU hu
  have hQ := contDiffOn_gellerstedtQuadraticForm (m₁ := m₁) (m₂ := m₂) hU hu
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := Complex.imCLM.contDiff.contDiffOn
  have hpx : (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re) =
      fun w ↦ 2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u w *
        (gellerstedtFlux m₁ m₂ u w).re - gellerstedtQuadraticForm m₁ m₂ u w *
        ((m₁ + 2 : ℝ) * w.re) := by
    ext w; exact gellerstedtPohozaevFlux_re m₁ m₂ u w
  have hpy : (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) =
      fun w ↦ 2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u w *
        (gellerstedtFlux m₁ m₂ u w).im - gellerstedtQuadraticForm m₁ m₂ u w *
        ((m₂ + 2 : ℝ) * w.im) := by
    ext w; exact gellerstedtPohozaevFlux_im m₁ m₂ u w
  rw [hpx, hpy]
  exact ⟨((contDiffOn_const.mul hDu).mul hFx).sub (hQ.mul (contDiffOn_const.mul hre)),
    ((contDiffOn_const.mul hDu).mul hFy).sub (hQ.mul (contDiffOn_const.mul him))⟩

/-- **Jordan-domain Pohožaev integral identity** for `𝒪(u) = f(u)` on `Ω = filledHull C \ C`,
where `C = γ '' uIcc a b` is the trace of a simple closed absolutely continuous curve `γ` (`a < b`,
`γ a = γ b`, `InjOn γ (Ico a b)`), `F ∈ C¹(ℝ)` satisfies `F' = f`, and `u ∈ C²(U)` on an open
neighborhood `U ⊇ filledHull C`. Letting `σ = jordanSign γ a b`, `ω₁ = gellerstedtPohozaevFlux`,
and `ω₂(z) = -(2 F(u(z)) ⟨-(m₁+2) x, -(m₂+2) y⟩ + (m₁ + m₂ + m₁ m₂) u(z) gellerstedtFlux(z))`,
the identity expresses the weighted interior integral
`((m₁ : ℝ) + m₂ + 4) ∫_Ω F(u) - ((m₁ : ℝ) + m₂ + m₁ m₂) / 2 ∫_Ω u f(u)` as
`(1 / 2) * σ * ∫_a^b (fluxFun ω₁_re ω₁_im γ t + fluxFun ω₂_re ω₂_im γ t) dt`. -/
theorem pohozaev_integral_identity_jordan {m₁ m₂ : ℕ} {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hF : ContDiff ℝ 1 F) (hF' : ∀ r : ℝ, deriv F r = f r)
    (hpde : ∀ z ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
      gellerstedtOp m₁ m₂ u z = f (u z)) :
    let Ω := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
    let σ := jordanSign γ a b
    let ω₁ := fun w ↦ gellerstedtPohozaevFlux m₁ m₂ u w
    let ω₂ := fun w ↦
      -(2 * F (u w)) • ⟨-((m₁ + 2 : ℝ) * w.re), -((m₂ + 2 : ℝ) * w.im)⟩ -
        (((m₁ : ℝ) + m₂ + m₁ * m₂) * u w) • gellerstedtFlux m₁ m₂ u w
    IntegrableOn (fun z ↦ F (u z)) Ω ∧
      IntegrableOn (fun z ↦ u z * f (u z)) Ω ∧
      IntervalIntegrable (fluxFun (fun w ↦ (ω₁ w).re) (fun w ↦ (ω₁ w).im) γ) volume a b ∧
      IntervalIntegrable (fluxFun (fun w ↦ (ω₂ w).re) (fun w ↦ (ω₂ w).im) γ) volume a b ∧
      ((m₁ : ℝ) + m₂ + 4) * (∫ z in Ω, F (u z)) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in Ω, u z * f (u z) =
        (1 / 2 : ℝ) * (σ : ℝ) *
          ∫ t in a..b, fluxFun (fun w ↦ (ω₁ w).re) (fun w ↦ (ω₁ w).im) γ t +
            fluxFun (fun w ↦ (ω₂ w).re) (fun w ↦ (ω₂ w).im) γ t := by
  intro Ω σ ω₁ ω₂
  have hΩ_meas : MeasurableSet Ω :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hΩU : Ω ⊆ U := sdiff_subset.trans hregion
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hFu : ContDiffOn ℝ 1 (fun w ↦ F (u w)) U := hF.comp_contDiffOn hu1
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := Complex.imCLM.contDiff.contDiffOn
  obtain ⟨hFx, hFy⟩ := contDiffOn_gellerstedtFlux_re_im (m₁ := m₁) (m₂ := m₂) hU hu
  obtain ⟨hω₁x, hω₁y⟩ := contDiffOn_gellerstedtPohozaevFlux_re_im (m₁ := m₁) (m₂ := m₂) hU hu
  let c : ℝ := (m₁ : ℝ) + m₂ + m₁ * m₂
  have hω₂x_eq : (fun w ↦ (ω₂ w).re) = fun w ↦
      2 * F (u w) * ((m₁ + 2 : ℝ) * w.re) - c * u w * (gellerstedtFlux m₁ m₂ u w).re := by
    ext w
    dsimp only [ω₂, c]
    simp only [sub_re, smul_re, neg_mul, smul_eq_mul, mul_neg, neg_neg]
  have hω₂y_eq : (fun w ↦ (ω₂ w).im) = fun w ↦
      2 * F (u w) * ((m₂ + 2 : ℝ) * w.im) - c * u w * (gellerstedtFlux m₁ m₂ u w).im := by
    ext w
    dsimp only [ω₂, c]
    simp only [sub_im, smul_im, neg_mul, smul_eq_mul, mul_neg, neg_neg]
  have hω₂x : ContDiffOn ℝ 1 (fun w ↦ (ω₂ w).re) U := by
    rw [hω₂x_eq]
    exact ((contDiffOn_const.mul hFu).mul (contDiffOn_const.mul hre)).sub
      ((contDiffOn_const.mul hu1).mul hFx)
  have hω₂y : ContDiffOn ℝ 1 (fun w ↦ (ω₂ w).im) U := by
    rw [hω₂y_eq]
    exact ((contDiffOn_const.mul hFu).mul (contDiffOn_const.mul him)).sub
      ((contDiffOn_const.mul hu1).mul hFy)
  have hG₁ := green_ac_flux_jordan hab hγ hclosed hinj hU hregion hω₁x hω₁y
  have hG₂ := green_ac_flux_jordan hab hγ hclosed hinj hU hregion hω₂x hω₂y
  have hdiv_F : EqOn (fun z ↦ fderiv ℝ (fun w ↦ F (u w) * ((m₁ + 2 : ℝ) * w.re)) z 1 +
        fderiv ℝ (fun w ↦ F (u w) * ((m₂ + 2 : ℝ) * w.im)) z Complex.I)
      (fun z ↦ ((m₁ : ℝ) + m₂ + 4) * F (u z) -
        gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * f (u z)) Ω := by
    intro z hz
    dsimp only
    have huz_at : ContDiffAt ℝ 2 u z := (hu z (hΩU hz)).contDiffAt (hU.mem_nhds (hΩU hz))
    have huz_diff : DifferentiableAt ℝ u z := huz_at.differentiableAt (by norm_num)
    have hFz_diff : DifferentiableAt ℝ F (u z) :=
      (hF.contDiffAt).differentiableAt one_ne_zero
    have hFu_der : HasFDerivAt (fun w ↦ F (u w)) (f (u z) • fderiv ℝ u z) z := by
      have hcomp := (hFz_diff.hasDerivAt.comp_hasFDerivAt z huz_diff.hasFDerivAt)
      rwa [hFz_diff.hasDerivAt.deriv, hF' (u z)] at hcomp
    have h1 := hFu_der.mul ((hasFDerivAt_re_c z).const_mul (m₁ + 2 : ℝ))
    have h2 := hFu_der.mul ((hasFDerivAt_im_c z).const_mul (m₂ + 2 : ℝ))
    have h1d : fderiv ℝ (fun w ↦ F (u w) * ((m₁ + 2 : ℝ) * w.re)) z =
        F (u z) • (m₁ + 2 : ℝ) • Complex.reCLM +
          ((m₁ + 2 : ℝ) * z.re) • f (u z) • fderiv ℝ u z := h1.fderiv
    have h2d : fderiv ℝ (fun w ↦ F (u w) * ((m₂ + 2 : ℝ) * w.im)) z =
        F (u z) • (m₂ + 2 : ℝ) • Complex.imCLM +
          ((m₂ + 2 : ℝ) * z.im) • f (u z) • fderiv ℝ u z := h2.fderiv
    rw [h1d, h2d]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re, I_im,
      smul_eq_mul, mul_one, gellerstedtEulerDeriv_apply]
    ring
  have hdiv_uF : EqOn (fun z ↦ fderiv ℝ (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).re) z 1 +
        fderiv ℝ (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).im) z Complex.I)
      (fun z ↦ u z * f (u z) - gellerstedtQuadraticForm m₁ m₂ u z) Ω := by
    intro z hz
    dsimp only
    have huz_at : ContDiffAt ℝ 2 u z := (hu z (hΩU hz)).contDiffAt (hU.mem_nhds (hΩU hz))
    have huz_diff : DifferentiableAt ℝ u z := huz_at.differentiableAt (by norm_num)
    have hFx_diff : DifferentiableAt ℝ (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) z :=
      ((hFx z (hΩU hz)).contDiffAt (hU.mem_nhds (hΩU hz))).differentiableAt one_ne_zero
    have hFy_diff : DifferentiableAt ℝ (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) z :=
      ((hFy z (hΩU hz)).contDiffAt (hU.mem_nhds (hΩU hz))).differentiableAt one_ne_zero
    rw [← planarDiv_apply, planarDiv_mul_left huz_diff hFx_diff hFy_diff,
      planarDiv_gellerstedtFlux_eq_gellerstedtOp huz_at, hpde z hz,
      gellerstedtFlux_re, gellerstedtFlux_im, gellerstedtQuadraticForm_apply]
    ring
  have hdiv_ω₁ : EqOn (fun z ↦ fderiv ℝ (fun w ↦ (ω₁ w).re) z 1 +
        fderiv ℝ (fun w ↦ (ω₁ w).im) z Complex.I)
      (fun z ↦ 2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * f (u z) -
        c * gellerstedtQuadraticForm m₁ m₂ u z) Ω := by
    intro z hz
    have huz_at : ContDiffAt ℝ 2 u z := (hu z (hΩU hz)).contDiffAt (hU.mem_nhds (hΩU hz))
    dsimp only
    rw [← planarDiv_apply, pohozaev_div_identity huz_at, hpde z hz]
  have hdiv_ω₂ : EqOn (fun z ↦ fderiv ℝ (fun w ↦ (ω₂ w).re) z 1 +
        fderiv ℝ (fun w ↦ (ω₂ w).im) z Complex.I)
      (fun z ↦ 2 * (((m₁ : ℝ) + m₂ + 4) * F (u z) -
          gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * f (u z)) -
        c * (u z * f (u z) - gellerstedtQuadraticForm m₁ m₂ u z)) Ω := by
    intro z hz
    have hF1_diff : DifferentiableAt ℝ (fun w ↦ F (u w) * ((m₁ + 2 : ℝ) * w.re)) z :=
      (((hFu.mul ((contDiffOn_const (c := (m₁ + 2 : ℝ))).mul hre)) z (hΩU hz)).contDiffAt
        (hU.mem_nhds (hΩU hz))).differentiableAt one_ne_zero
    have hF2_diff : DifferentiableAt ℝ (fun w ↦ F (u w) * ((m₂ + 2 : ℝ) * w.im)) z :=
      (((hFu.mul ((contDiffOn_const (c := (m₂ + 2 : ℝ))).mul him)) z (hΩU hz)).contDiffAt
        (hU.mem_nhds (hΩU hz))).differentiableAt one_ne_zero
    have huFx_diff : DifferentiableAt ℝ (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).re) z :=
      (((hu1.mul hFx) z (hΩU hz)).contDiffAt (hU.mem_nhds (hΩU hz))).differentiableAt one_ne_zero
    have huFy_diff : DifferentiableAt ℝ (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).im) z :=
      (((hu1.mul hFy) z (hΩU hz)).contDiffAt (hU.mem_nhds (hΩU hz))).differentiableAt one_ne_zero
    have hx_rew : (fun w ↦ (ω₂ w).re) =
        (fun w ↦ 2 * (F (u w) * ((m₁ + 2 : ℝ) * w.re))) -
        (fun w ↦ c * (u w * (gellerstedtFlux m₁ m₂ u w).re)) := by
      ext w
      have hw := congrFun hω₂x_eq w
      dsimp only [Pi.sub_apply] at hw ⊢
      rw [hw]
      ring
    have hy_rew : (fun w ↦ (ω₂ w).im) =
        (fun w ↦ 2 * (F (u w) * ((m₂ + 2 : ℝ) * w.im))) -
        (fun w ↦ c * (u w * (gellerstedtFlux m₁ m₂ u w).im)) := by
      ext w
      have hw := congrFun hω₂y_eq w
      dsimp only [Pi.sub_apply] at hw ⊢
      rw [hw]
      ring
    have hF_eval : planarDiv (fun w ↦ F (u w) * ((m₁ + 2 : ℝ) * w.re))
        (fun w ↦ F (u w) * ((m₂ + 2 : ℝ) * w.im)) z =
        ((m₁ : ℝ) + m₂ + 4) * F (u z) -
          gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * f (u z) := by
      rw [planarDiv_apply]; exact hdiv_F hz
    have huF_eval : planarDiv (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).re)
        (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).im) z =
        u z * f (u z) - gellerstedtQuadraticForm m₁ m₂ u z := by
      rw [planarDiv_apply]; exact hdiv_uF hz
    dsimp only
    rw [← planarDiv_apply, hx_rew, hy_rew,
      planarDiv_sub (hF1_diff.const_mul 2) (hF2_diff.const_mul 2)
        (huFx_diff.const_mul c) (huFy_diff.const_mul c),
      planarDiv_const_mul 2 hF1_diff hF2_diff, planarDiv_const_mul c huFx_diff huFy_diff,
      hF_eval, huF_eval]
  have hsum_eq : EqOn (fun z ↦ (fderiv ℝ (fun w ↦ (ω₁ w).re) z 1 +
          fderiv ℝ (fun w ↦ (ω₁ w).im) z Complex.I) +
        (fderiv ℝ (fun w ↦ (ω₂ w).re) z 1 + fderiv ℝ (fun w ↦ (ω₂ w).im) z Complex.I))
      (fun z ↦ 2 * ((m₁ : ℝ) + m₂ + 4) * F (u z) - c * (u z * f (u z))) Ω := by
    intro z hz
    have h1 := hdiv_ω₁ hz
    have h2 := hdiv_ω₂ hz
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hK_compact : IsCompact (filledHull (γ '' uIcc a b)) :=
    Metric.isCompact_of_isClosed_isBounded
      (IsClosed.isClosed_filledHull (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed)
      (isBounded_filledHull.mpr
        (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isBounded)
  have hint_Fu : IntegrableOn (fun z ↦ F (u z)) Ω :=
    ((hFu.continuousOn.mono hregion).integrableOn_compact hK_compact).mono_set sdiff_subset
  have hf_cont : Continuous f := by
    have heq : f = deriv F := by ext r; exact (hF' r).symm
    rw [heq]
    exact hF.continuous_deriv le_rfl
  have huf_cont : ContinuousOn (fun z ↦ u z * f (u z)) (filledHull (γ '' uIcc a b)) :=
    (hu1.continuousOn.mono hregion).mul (hf_cont.comp_continuousOn' (hu1.continuousOn.mono hregion))
  have hint_uf : IntegrableOn (fun z ↦ u z * f (u z)) Ω :=
    (huf_cont.integrableOn_compact hK_compact).mono_set sdiff_subset
  have hi₁ : IntervalIntegrable (fluxFun (fun w ↦ (ω₁ w).re) (fun w ↦ (ω₁ w).im) γ)
      volume a b := by
    have heq : fluxFun (fun w ↦ (ω₁ w).re) (fun w ↦ (ω₁ w).im) γ =
        fun t ↦ (gellerstedtPohozaevFlux m₁ m₂ u (γ t)).re * (deriv γ t).im -
          (gellerstedtPohozaevFlux m₁ m₂ u (γ t)).im * (deriv γ t).re := by
      ext t; exact fluxFun_apply _ _ γ t
    rw [heq]
    exact hG₁.1
  have hi₂ : IntervalIntegrable (fluxFun (fun w ↦ (ω₂ w).re) (fun w ↦ (ω₂ w).im) γ)
      volume a b := by
    have heq : fluxFun (fun w ↦ (ω₂ w).re) (fun w ↦ (ω₂ w).im) γ =
        fun t ↦ (ω₂ (γ t)).re * (deriv γ t).im - (ω₂ (γ t)).im * (deriv γ t).re := by
      ext t; exact fluxFun_apply _ _ γ t
    rw [heq]
    exact hG₂.1
  refine ⟨hint_Fu, hint_uf, hi₁, hi₂, ?_⟩
  have hadd_bdry : ∫ t in a..b, fluxFun (fun w ↦ (ω₁ w).re) (fun w ↦ (ω₁ w).im) γ t +
      fluxFun (fun w ↦ (ω₂ w).re) (fun w ↦ (ω₂ w).im) γ t =
      (σ : ℝ) * ∫ z in Ω, 2 * ((m₁ : ℝ) + m₂ + 4) * F (u z) - c * (u z * f (u z)) := by
    rw [intervalIntegral.integral_add hi₁ hi₂]
    simp_rw [fluxFun_apply]
    rw [hG₁.2.2, hG₂.2.2, ← mul_add, ← integral_add hG₁.2.1 hG₂.2.1,
      setIntegral_congr_fun hΩ_meas hsum_eq]
  have hσsq : (σ : ℝ) * (σ : ℝ) = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  have hint_mul₁ : IntegrableOn (fun z ↦ 2 * ((m₁ : ℝ) + m₂ + 4) * F (u z)) Ω :=
    Integrable.const_mul hint_Fu (2 * ((m₁ : ℝ) + m₂ + 4))
  have hint_mul₂ : IntegrableOn (fun z ↦ c * (u z * f (u z))) Ω :=
    Integrable.const_mul hint_uf c
  have hint_split : (∫ z in Ω, 2 * ((m₁ : ℝ) + m₂ + 4) * F (u z) - c * (u z * f (u z))) =
      (2 * ((m₁ : ℝ) + m₂ + 4) * ∫ z in Ω, F (u z)) - c * ∫ z in Ω, u z * f (u z) := by
    have hsub := integral_sub hint_mul₁ hint_mul₂
    rw [integral_const_mul, integral_const_mul] at hsub
    exact hsub
  have hrhs : (1 / 2 : ℝ) * (σ : ℝ) *
      ((σ : ℝ) * ∫ z in Ω, 2 * ((m₁ : ℝ) + m₂ + 4) * F (u z) - c * (u z * f (u z))) =
      ((m₁ : ℝ) + m₂ + 4) * (∫ z in Ω, F (u z)) - c / 2 * ∫ z in Ω, u z * f (u z) := by
    rw [hint_split, ← mul_assoc ((1 / 2 : ℝ) * (σ : ℝ)) (σ : ℝ),
      mul_assoc (1 / 2 : ℝ) (σ : ℝ) (σ : ℝ), hσsq, mul_one]
    ring
  rw [hadd_bdry, hrhs]

/-- **Geometric `D`-starlikeness criterion at a regular boundary point**: if `Ω = filledHull C \ C`
is forward-invariant under `nonhomogeneousFlow α β` (`IsDStarShaped α β Ω`), and `γ` is a simple
closed absolutely continuous curve tracing `C = γ '' uIcc a b` with nonzero derivative `v` at
`t₀ ∈ Ioo a b`, then `(α * (γ t₀).re * v.im - β * (γ t₀).im * v.re) * jordanSign γ a b ≥ 0`. -/
theorem isDStarlikeCurve_of_isDStarShaped_hasDerivAt {α β : ℝ} {γ : ℝ → ℂ} {a b t₀ : ℝ} {v : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b))
    (hstar : IsDStarShaped α β (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)))
    (ht₀ : t₀ ∈ Ioo a b) (hd : HasDerivAt γ v t₀) (hv : v ≠ 0) :
    0 ≤ (jordanSign γ a b : ℝ) *
      (α * (γ t₀).re * v.im - β * (γ t₀).im * v.re) := by
  let C : Set ℂ := γ '' uIcc a b
  let Ω : Set ℂ := filledHull C \ C
  let σ : ℝ := jordanSign γ a b
  let n_in : ℂ := σ • (Complex.I * v)
  let V : ℂ := gellerstedtEulerField α β (γ t₀)
  have hC : IsJordanCurve C := by
    change IsJordanCurve (γ '' uIcc a b)
    rw [uIcc_of_le hab.le]
    exact isJordanCurve_image_Icc hab (uIcc_of_le hab.le ▸ hγ.continuousOn) hclosed hinj
  have hcl : closure Ω = filledHull C := hC.closure_filledHull_sdiff
  have hz₀ : γ t₀ ∈ closure Ω := by
    rw [hcl]
    exact subset_filledHull ⟨t₀, uIcc_of_le hab.le ▸ Ioo_subset_Icc_self ht₀, rfl⟩
  have hflow_mem : ∀ t : ℝ, 0 ≤ t → nonhomogeneousFlow α β t (γ t₀) ∈ filledHull C := by
    intro t ht
    rw [← hcl]
    exact hstar (γ t₀) hz₀ t ht
  have hev_normal := hγ.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
    hclosed hinj ht₀ hd hv
  have hflow_deriv : HasDerivAt (fun t ↦ nonhomogeneousFlow α β t (γ t₀)) V 0 := by
    have h0 := nonhomogeneousFlow_hasDerivAt α β 0 (γ t₀)
    have hinit : nonhomogeneousFlow α β 0 (γ t₀) = γ t₀ := by
      apply Complex.ext <;> simp
    rwa [hinit] at h0
  have hinner_eq : ((starRingEnd ℂ) V * n_in).re =
      σ * (α * (γ t₀).re * v.im - β * (γ t₀).im * v.re) := by
    dsimp only [V, n_in]
    rw [Complex.real_smul]
    simp only [mul_re, mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, gellerstedtEulerField_re,
      gellerstedtEulerField_im, zero_mul, sub_zero, one_mul, add_zero, zero_add]
    ring
  rw [← hinner_eq]
  by_contra hlt
  push Not at hlt
  have h_im_neg : σ * (V / v).im < 0 := by
    have hnormSq : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
    have hid : σ * (V / v).im = ((starRingEnd ℂ) V * n_in).re / Complex.normSq v := by
      rw [Complex.div_im, hinner_eq]
      dsimp only [V]
      rw [gellerstedtEulerField_re, gellerstedtEulerField_im]
      field_simp [hnormSq.ne']
      ring
    rw [hid]
    exact div_neg_of_neg_of_pos hlt hnormSq
  have hσ_sq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  have hσ_abs : |σ| = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  have h_re_slope : HasDerivAt (fun t ↦ ((γ t - γ t₀) / v).re) 1 t₀ := by
    simpa [Function.comp_def, div_self hv] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ ((hd.sub_const (γ t₀)).div_const v)
  have h_im_slope : HasDerivAt (fun t ↦ ((γ t - γ t₀) / v).im) 0 t₀ := by
    simpa [Function.comp_def, div_self hv] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ ((hd.sub_const (γ t₀)).div_const v)
  set m : ℝ := -(σ * (V / v).im) with hm_def
  have hm_pos : 0 < m := by linarith
  set k : ℝ := m / (2 * (|(V / v).re| + 1)) with hk_def
  have hdenom_pos : 0 < |(V / v).re| + 1 := by positivity
  have hk_pos : 0 < k := div_pos hm_pos (by positivity)
  have hk_bd : k * |(V / v).re| < m / 2 := by
    dsimp only [k]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg (V / v).re]
  obtain ⟨δ₁, hδ₁, hre_bd⟩ :=
    Metric.eventually_nhds_iff.mp (h_re_slope.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨δ₂, hδ₂, him_bd⟩ :=
    Metric.eventually_nhds_iff.mp (h_im_slope.isLittleO.bound (half_pos hk_pos))
  set δ : ℝ := min (δ₁ / 2) (min (δ₂ / 2) (min ((t₀ - a) / 2) ((b - t₀) / 2)))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁)
    (lt_min (half_pos hδ₂) (lt_min (half_pos (sub_pos.mpr ht₀.1)) (half_pos (sub_pos.mpr ht₀.2))))
  have haδ : a ≤ t₀ - δ := by
    have : δ ≤ (t₀ - a) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [ht₀.1]
  have hbδ : t₀ + δ ≤ b := by
    have : δ ≤ (b - t₀) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [ht₀.2]
  have hγ_outer_closed : IsClosed (γ '' Icc a (t₀ - δ) ∪ γ '' Icc (t₀ + δ) b) :=
    ((isCompact_Icc.image_of_continuousOn
      (hγ.continuousOn.mono (uIcc_of_le hab.le ▸ Icc_subset_Icc le_rfl (by linarith)))).union
      (isCompact_Icc.image_of_continuousOn
        (hγ.continuousOn.mono
          (uIcc_of_le hab.le ▸ Icc_subset_Icc (by linarith) le_rfl)))).isClosed
  have hz₀_not_outer : γ t₀ ∉ γ '' Icc a (t₀ - δ) ∪ γ '' Icc (t₀ + δ) b := by
    rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
    · have ht_ico : t ∈ Ico a b := ⟨ht.1, by linarith [ht.2, ht₀.2]⟩
      have heq_t := hinj ht_ico ⟨ht₀.1.le, ht₀.2⟩ heq
      linarith [ht.2]
    · rcases ht.2.eq_or_lt with rfl | htb
      · rw [← hclosed] at heq
        have heq_t := hinj ⟨le_rfl, hab⟩ ⟨ht₀.1.le, ht₀.2⟩ heq
        linarith [ht₀.1]
      · have ht_ico : t ∈ Ico a b := ⟨by linarith [ht.1, ht₀.1], htb⟩
        have heq_t := hinj ht_ico ⟨ht₀.1.le, ht₀.2⟩ heq
        linarith [ht.1]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (hγ_outer_closed.isOpen_compl.mem_nhds hz₀_not_outer)
  let ψ₁ : ℂ → ℝ := fun w ↦ σ * (w / v).im + k * (w / v).re
  let ψ₂ : ℂ → ℝ := fun w ↦ σ * (w / v).im - k * (w / v).re
  have hψ₁ : IsLinearMap ℝ ψ₁ :=
    { map_add x y := by simp only [ψ₁, add_div, Complex.add_im, Complex.add_re]; ring
      map_smul c x := by
        simp only [ψ₁, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, smul_eq_mul, mul_div_assoc]; ring }
  have hψ₂ : IsLinearMap ℝ ψ₂ :=
    { map_add x y := by simp only [ψ₂, add_div, Complex.add_im, Complex.add_re]; ring
      map_smul c x := by
        simp only [ψ₂, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, smul_eq_mul, mul_div_assoc]; ring }
  let S : Set ℂ :=
    ball (γ t₀) r ∩ {w : ℂ | ψ₁ (w - γ t₀) < 0} ∩ {w : ℂ | ψ₂ (w - γ t₀) < 0}
  have hS_open : IsOpen S := by
    have hc1 : Continuous (fun w : ℂ ↦ ψ₁ (w - γ t₀)) := by
      dsimp only [ψ₁]; fun_prop
    have hc2 : Continuous (fun w : ℂ ↦ ψ₂ (w - γ t₀)) := by
      dsimp only [ψ₂]; fun_prop
    exact (isOpen_ball.inter (isOpen_lt hc1 continuous_const)).inter
      (isOpen_lt hc2 continuous_const)
  have hS_convex : Convex ℝ S := by
    have heq₁ : {w : ℂ | ψ₁ (w - γ t₀) < 0} = (fun w ↦ -γ t₀ + w) ⁻¹' {w | ψ₁ w < 0} := by
      ext w; simp [neg_add_eq_sub]
    have heq₂ : {w : ℂ | ψ₂ (w - γ t₀) < 0} = (fun w ↦ -γ t₀ + w) ⁻¹' {w | ψ₂ w < 0} := by
      ext w; simp [neg_add_eq_sub]
    dsimp only [S]
    rw [heq₁, heq₂]
    exact ((convex_ball (γ t₀) r).inter
      ((convex_halfSpace_lt hψ₁ 0).translate_preimage_right _)).inter
      ((convex_halfSpace_lt hψ₂ 0).translate_preimage_right _)
  have hS_disj_C : S ⊆ Cᶜ := by
    rintro w ⟨⟨hw_ball, hw₁⟩, hw₂⟩ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc a b := uIcc_of_le hab.le ▸ ht
    rcases lt_or_ge t (t₀ - δ) with hlt₁ | hge₁
    · exact hr_ball hw_ball (Or.inl ⟨t, ⟨ht'.1, hlt₁.le⟩, rfl⟩)
    · rcases le_or_gt t (t₀ + δ) with hle₂ | hgt₂
      · have hd₁ : dist t t₀ < δ₁ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          have : δ ≤ δ₁ / 2 := min_le_left _ _
          exact ⟨by linarith, by linarith⟩
        have hd₂ : dist t t₀ < δ₂ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          have : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          exact ⟨by linarith, by linarith⟩
        have hre_t := hre_bd hd₁
        have him_t := him_bd hd₂
        simp only [Real.norm_eq_abs, sub_self, zero_div, zero_re, sub_zero, smul_eq_mul,
          mul_one, zero_im, mul_zero] at hre_t him_t
        have hre_ge : 1 / 2 * |t - t₀| ≤ |((γ t - γ t₀) / v).re| := by
          have := abs_sub_abs_le_abs_sub (t - t₀) ((γ t - γ t₀) / v).re
          rw [abs_sub_comm] at hre_t
          linarith [le_abs_self (((γ t - γ t₀) / v).re)]
        have hL_le : |σ * ((γ t - γ t₀) / v).im| ≤ (k / 2) * |t - t₀| := by
          rw [abs_mul, hσ_abs, one_mul]
          exact him_t
        have h_abs_le : |σ * ((γ t - γ t₀) / v).im| ≤ k * |((γ t - γ t₀) / v).re| := by
          nlinarith
        have hψ₁' : σ * ((γ t - γ t₀) / v).im + k * ((γ t - γ t₀) / v).re < 0 := hw₁
        have hψ₂' : σ * ((γ t - γ t₀) / v).im - k * ((γ t - γ t₀) / v).re < 0 := hw₂
        rcases le_total 0 ((γ t - γ t₀) / v).re with hpos_re | hneg_re
        · rw [abs_of_nonneg hpos_re] at h_abs_le
          linarith [neg_abs_le (σ * ((γ t - γ t₀) / v).im)]
        · rw [abs_of_nonpos hneg_re] at h_abs_le
          linarith [neg_abs_le (σ * ((γ t - γ t₀) / v).im)]
      · exact hr_ball hw_ball (Or.inr ⟨t, ⟨hgt₂.le, ht'.2⟩, rfl⟩)
  have hnorm_in_S : ∀ᶠ h : ℝ in 𝓝[>] 0, γ t₀ - h • n_in ∈ S := by
    have hball_h : ∀ᶠ h : ℝ in 𝓝[>] 0, γ t₀ - h • n_in ∈ ball (γ t₀) r := by
      have htend : Tendsto (fun h : ℝ ↦ γ t₀ - h • n_in) (𝓝[>] 0) (𝓝 (γ t₀)) := by
        have hc : Continuous fun h : ℝ ↦ γ t₀ - h • n_in := by fun_prop
        simpa using (hc.tendsto' 0 (γ t₀) (by simp)).mono_left nhdsWithin_le_nhds
      exact htend (Metric.ball_mem_nhds (γ t₀) hr_pos)
    filter_upwards [self_mem_nhdsWithin, hball_h] with h hh hball
    have hdiv_n : (γ t₀ - h • n_in - γ t₀) / v = -((σ * h : ℝ) : ℂ) * Complex.I := by
      dsimp only [n_in]
      rw [sub_sub_cancel_left, Complex.real_smul, Complex.real_smul]
      field_simp [hv]
      simp only [Complex.ofReal_mul]
      ring
    have hval₁ : ψ₁ (γ t₀ - h • n_in - γ t₀) = -h := by
      dsimp only [ψ₁]
      rw [hdiv_n]
      simp only [neg_mul, neg_im, neg_re, mul_im, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero, mul_neg]
      linear_combination -h * hσ_sq
    have hval₂ : ψ₂ (γ t₀ - h • n_in - γ t₀) = -h := by
      dsimp only [ψ₂]
      rw [hdiv_n]
      simp only [neg_mul, neg_im, neg_re, mul_im, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero, mul_neg]
      linear_combination -h * hσ_sq
    refine ⟨⟨hball, ?_⟩, ?_⟩
    · change ψ₁ (γ t₀ - h • n_in - γ t₀) < 0
      rw [hval₁]
      linarith [show (0 : ℝ) < h from hh]
    · change ψ₂ (γ t₀ - h • n_in - γ t₀) < 0
      rw [hval₂]
      linarith [show (0 : ℝ) < h from hh]
  have hflow_in_S : ∀ᶠ t : ℝ in 𝓝[>] 0, nonhomogeneousFlow α β t (γ t₀) ∈ S := by
    have hball_t : ∀ᶠ t : ℝ in 𝓝[>] 0, nonhomogeneousFlow α β t (γ t₀) ∈ ball (γ t₀) r := by
      have htend : Tendsto (fun t : ℝ ↦ nonhomogeneousFlow α β t (γ t₀)) (𝓝[>] 0) (𝓝 (γ t₀)) := by
        simpa using hflow_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact htend (Metric.ball_mem_nhds (γ t₀) hr_pos)
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (nonhomogeneousFlow α β t (γ t₀) - γ t₀))
        (𝓝[>] 0) (𝓝 V) := by
      simpa using hflow_deriv.tendsto_slope_zero_right
    have hψ₁_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * ψ₁ (nonhomogeneousFlow α β t (γ t₀) - γ t₀))
        (𝓝[>] 0) (𝓝 (ψ₁ V)) := by
      have hc : Continuous ψ₁ := by dsimp only [ψ₁]; fun_prop
      have heq : (fun t : ℝ ↦ t⁻¹ * ψ₁ (nonhomogeneousFlow α β t (γ t₀) - γ t₀)) =
          fun t ↦ ψ₁ (t⁻¹ • (nonhomogeneousFlow α β t (γ t₀) - γ t₀)) := by
        ext t; exact (hψ₁.map_smul t⁻¹ _).symm
      rw [heq]
      exact (hc.continuousAt.tendsto).comp hslope
    have hψ₂_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * ψ₂ (nonhomogeneousFlow α β t (γ t₀) - γ t₀))
        (𝓝[>] 0) (𝓝 (ψ₂ V)) := by
      have hc : Continuous ψ₂ := by dsimp only [ψ₂]; fun_prop
      have heq : (fun t : ℝ ↦ t⁻¹ * ψ₂ (nonhomogeneousFlow α β t (γ t₀) - γ t₀)) =
          fun t ↦ ψ₂ (t⁻¹ • (nonhomogeneousFlow α β t (γ t₀) - γ t₀)) := by
        ext t; exact (hψ₂.map_smul t⁻¹ _).symm
      rw [heq]
      exact (hc.continuousAt.tendsto).comp hslope
    have hψ₁_neg : ψ₁ V < 0 := by
      dsimp only [ψ₁]
      have h1 : k * (V / v).re ≤ k * |(V / v).re| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hk_pos.le
      linarith
    have hψ₂_neg : ψ₂ V < 0 := by
      dsimp only [ψ₂]
      have h1 : -(k * (V / v).re) ≤ k * |(V / v).re| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) hk_pos.le
      linarith
    filter_upwards [self_mem_nhdsWithin, hball_t, hψ₁_lim (Iio_mem_nhds hψ₁_neg),
      hψ₂_lim (Iio_mem_nhds hψ₂_neg)] with t ht hball h1 h2
    have ht_pos : 0 < t := ht
    have h1' : ψ₁ (nonhomogeneousFlow α β t (γ t₀) - γ t₀) < 0 := by
      have : t⁻¹ * ψ₁ (nonhomogeneousFlow α β t (γ t₀) - γ t₀) < 0 := h1
      nlinarith [inv_pos.mpr ht_pos]
    have h2' : ψ₂ (nonhomogeneousFlow α β t (γ t₀) - γ t₀) < 0 := by
      have : t⁻¹ * ψ₂ (nonhomogeneousFlow α β t (γ t₀) - γ t₀) < 0 := h2
      nlinarith [inv_pos.mpr ht_pos]
    exact ⟨⟨hball, h1'⟩, h2'⟩
  obtain ⟨h, hh_pos, hh_out, hh_inS⟩ :=
    (eventually_mem_nhdsWithin.and (hev_normal.and hnorm_in_S)).exists
  obtain ⟨t, ht_pos, ht_inS⟩ := (eventually_mem_nhdsWithin.and hflow_in_S).exists
  have hS_sub_cc : S ⊆ connectedComponentIn Cᶜ (γ t₀ - h • n_in) :=
    hS_convex.isPreconnected.subset_connectedComponentIn hh_inS hS_disj_C
  have hflow_not_filled : nonhomogeneousFlow α β t (γ t₀) ∉ filledHull C := by
    have hcc := hC.connectedComponentIn_eq_filledHull_sdiff_or_compl
      (hS_disj_C hh_inS)
    rcases hcc with h_in | h_out
    · exfalso
      have hmem : γ t₀ - h • n_in ∈ filledHull C \ C := by
        rw [← h_in]
        exact mem_connectedComponentIn (hS_disj_C hh_inS)
      exact hh_out.2 hmem.1
    · have hmem := hS_sub_cc ht_inS
      rw [h_out] at hmem
      exact hmem
  exact hflow_not_filled (hflow_mem t ht_pos.le)

/-- **Global `D`-starlikeness criterion along a simple closed absolutely continuous curve**:
if `Ω = filledHull C \ C` is `IsDStarShaped α β Ω` for a simple closed AC curve `γ` (`a < b`,
`γ a = γ b`, `InjOn γ (Ico a b)`), then `IsDStarlikeCurve α β γ a b (jordanSign γ a b)`. -/
theorem isDStarlikeCurve_of_isDStarShaped {α β : ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b))
    (hstar : IsDStarShaped α β (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))) :
    IsDStarlikeCurve α β γ a b (jordanSign γ a b) := by
  rw [isDStarlikeCurve_iff]
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIcc a b → DifferentiableAt ℝ γ t :=
    hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hdiff_rest : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      t ∈ uIcc a b → DifferentiableAt ℝ γ t :=
    ae_restrict_of_ae hdiff
  have hmem_rest : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∈ Ioo a b :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hdiff_rest, hmem_rest] with t ht_diff ht_Ioo
  have ht_uIcc : t ∈ uIcc a b := uIcc_of_le hab.le ▸ Ioo_subset_Icc_self ht_Ioo
  have hdt := ht_diff ht_uIcc
  by_cases hv : deriv γ t = 0
  · simp [hv]
  · exact isDStarlikeCurve_of_isDStarShaped_hasDerivAt hab hγ hclosed hinj hstar ht_Ioo
      hdt.hasDerivAt hv

/-- **Sign of the Pohožaev boundary integrand under homogeneous Dirichlet condition**: if
`deriv (u ∘ γ) t = 0` (e.g. `u (γ t) = 0` along `γ`), `gellerstedtQuadraticForm m₁ m₂ u (γ t) ≥ 0`,
and `(σ : ℝ) * ((m₁ + 2) * (γ t).re * (deriv γ t).im - (m₂ + 2) * (γ t).im * (deriv γ t).re) ≥ 0`
at a point `t`, then `0 ≤ (σ : ℝ) * fluxFun ω₁_re ω₁_im γ t` (where
`ω₁ = gellerstedtPohozaevFlux m₁ m₂ u`). -/
theorem dirichlet_pohozaev_boundary_integrand_nonneg {m₁ m₂ : ℕ} {u : ℂ → ℝ} {γ : ℝ → ℂ}
    {σ : ℤ} {t : ℝ}
    (hu_diff : DifferentiableAt ℝ u (γ t)) (hγ_diff : DifferentiableAt ℝ γ t)
    (hdir_deriv : deriv (u ∘ γ) t = 0)
    (hQ : 0 ≤ gellerstedtQuadraticForm m₁ m₂ u (γ t))
    (hstar : 0 ≤ (σ : ℝ) * ((m₁ + 2 : ℝ) * (γ t).re * (deriv γ t).im -
      (m₂ + 2 : ℝ) * (γ t).im * (deriv γ t).re)) :
    0 ≤ (σ : ℝ) * fluxFun (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) γ t := by
  let x := (γ t).re
  let y := (γ t).im
  let dx := (deriv γ t).re
  let dy := (deriv γ t).im
  let u₁ := fderiv ℝ u (γ t) 1
  let u₂ := fderiv ℝ u (γ t) Complex.I
  let α : ℝ := m₁ + 2
  let β : ℝ := m₂ + 2
  have htan : dx * u₁ + dy * u₂ = 0 := by
    have hcomp := (hu_diff.hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt).deriv
    have heq := fderiv_apply_decomp u (γ t) (deriv γ t)
    rw [← hcomp, hdir_deriv] at heq
    linarith [heq]
  have hid : (σ : ℝ) * fluxFun (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) γ t =
      (σ : ℝ) * (α * x * dy - β * y * dx) * gellerstedtQuadraticForm m₁ m₂ u (γ t) := by
    rw [fluxFun_apply, gellerstedtPohozaevFlux_re, gellerstedtPohozaevFlux_im,
      gellerstedtEulerDeriv_apply, gellerstedtFlux_re, gellerstedtFlux_im,
      gellerstedtQuadraticForm_apply]
    change (σ : ℝ) *
        ((2 * (-α * x * u₁ - β * y * u₂) * (-(y ^ m₁) * u₁) -
            (y ^ m₁ * u₁ ^ 2 + x ^ m₂ * u₂ ^ 2) * (α * x)) * dy -
          (2 * (-α * x * u₁ - β * y * u₂) * (-(x ^ m₂) * u₂) -
            (y ^ m₁ * u₁ ^ 2 + x ^ m₂ * u₂ ^ 2) * (β * y)) * dx) =
      (σ : ℝ) * (α * x * dy - β * y * dx) * (y ^ m₁ * u₁ ^ 2 + x ^ m₂ * u₂ ^ 2)
    linear_combination 2 * (σ : ℝ) * (β * y * y ^ m₁ * u₁ - α * x * x ^ m₂ * u₂) * htan
  rw [hid]
  exact mul_nonneg hstar hQ

end MixedTypePDE
