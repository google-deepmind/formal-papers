/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Foundations of Degenerate Diffusion-Convection-Reaction Traveling Waves

Foundational definitions, regularity theory, endpoint characteristic roots, and reflection duality
for traveling-wave profiles `u(x, t) = φ(x - c t)` of the one-dimensional degenerate
diffusion-convection-reaction equation

`ρ_t + f(ρ)_x = (D(ρ) ρ_x)_x + g(ρ)`,

with profile equation `(D(φ) φ')' + (c - h(φ)) φ' + g(φ) = 0`, where `h = f'` and `D` may vanish
or change sign on `[a₀, b₀]`.

## Main declarations

* `ODE.IsDegenerateTWSol`, `ODE.isDegenerateTWSol_def`, `ODE.isDegenerateTWSol_iff`:
  distributional traveling-wave definition `(D(φ) φ') ∈ L¹_loc(I)` with weak formulation
  `∫ ((D(φ) φ' - f(φ) + c φ) ψ' - g(φ) ψ) = 0` for all `ψ ∈ C_c^∞(I)`.
* `ODE.clampedDiffusivity`, `ODE.kirchhoffFlux`, `ODE.hasDerivAt_kirchhoffFlux`,
  `ODE.IsKirchhoffTWSol`, `ODE.isKirchhoffTWSol_def`, `ODE.isKirchhoffTWSol_iff`:
  Kirchhoff flux antiderivative `A(ρ) = ∫ s in a₀..ρ, clamp(D, [a₀, b₀])(s)` and weak Kirchhoff
  chain-rule / local absolute-continuity predicate `A(φ(y)) - A(φ(x)) = ∫ x..y, D(φ) φ'`.
* `ODE.IsClassicalTWOn`, `ODE.IsC2ClassicalTWOn`, `ODE.IsClassicalAt`, `ODE.IsSharpAt`,
  `ODE.IsSharpAtLiteral`: classical, `C²`, and sharp (local vs global) regularity predicates.
* `ODE.isKirchhoffTWSol_of_isClassicalTWOn`, `ODE.isKirchhoffTWSol_of_isC2ClassicalTWOn`,
  `ODE.contDiffOn_two_of_isKirchhoffTWSol`: equivalence of classical and Kirchhoff weak solutions on
  nondegenerate intervals and Gilding–Kersner `C²` regularity where `D(φ) ≠ 0`.
* `ODE.diffQuot`, `ODE.quadRootMinus`, `ODE.quadRootPlus`: difference quotients `δ(F, φ₀)` and
  endpoint characteristic roots `s_±(γ, c)`.
* `ODE.reflectDiffusivity`, `ODE.reflectReaction`, `ODE.reflectFlux`, `ODE.reflectProfile`,
  `ODE.isDegenerateTWSol_reflectProfile_iff`, `ODE.isKirchhoffTWSol_reflectProfile_iff`,
  `ODE.isClassicalTWOn_reflectProfile_iff`, `ODE.isClassicalAt_reflectProfile_iff`,
  `ODE.isSharpAt_reflectProfile_iff`: exact reflection duality `ρ ↦ a₀ + b₀ - ρ`, `ξ ↦ -ξ`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

/-! ### 1. Traveling-Wave Solution Predicates and Kirchhoff Flux -/

section Solutions

/-- Weak distributional traveling-wave profile on `I ⊆ ℝ` valued in `[a₀, b₀]`, satisfying
`D(φ) φ' ∈ L¹_loc(I)` and `∫ ξ, ((D(φ ξ) φ'(ξ) - f(φ ξ) + c φ(ξ)) ψ'(ξ) - g(φ ξ) ψ(ξ)) = 0`
for all `ψ ∈ C_c^∞(I)`. -/
def IsDegenerateTWSol (a₀ b₀ : ℝ) (f D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ I ∧
    (∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀) ∧
    (∀ᵐ ξ ∂volume.restrict I, DifferentiableAt ℝ φ ξ) ∧
    (∀ x y : ℝ, uIcc x y ⊆ I → IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
      ∫ ξ : ℝ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
        g (φ ξ) * ψ ξ) = 0

/-- Definitional expansion of `ODE.IsDegenerateTWSol`. -/
theorem isDegenerateTWSol_def (a₀ b₀ : ℝ) (f D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ)
    (φ : ℝ → ℝ) :
    IsDegenerateTWSol a₀ b₀ f D g c I φ =
      (ContinuousOn φ I ∧
        (∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀) ∧
        (∀ᵐ ξ ∂volume.restrict I, DifferentiableAt ℝ φ ξ) ∧
        (∀ x y : ℝ, uIcc x y ⊆ I →
          IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
          ∫ ξ : ℝ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
            g (φ ξ) * ψ ξ) = 0) := rfl

@[simp, grind =]
theorem isDegenerateTWSol_iff {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} :
    IsDegenerateTWSol a₀ b₀ f D g c I φ ↔
      ContinuousOn φ I ∧
        (∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀) ∧
        (∀ᵐ ξ ∂volume.restrict I, DifferentiableAt ℝ φ ξ) ∧
        (∀ x y : ℝ, uIcc x y ⊆ I →
          IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
          ∫ ξ : ℝ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
            g (φ ξ) * ψ ξ) = 0 := Iff.rfl

/-- Clamped diffusivity outside `[a₀, b₀]`, equal to `D` on `[a₀, b₀]`. -/
def clampedDiffusivity (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) (D : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  D (Set.projIcc a₀ b₀ hab ρ)

/-- Definitional expansion of `ODE.clampedDiffusivity`. -/
theorem clampedDiffusivity_def (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) (D : ℝ → ℝ) (ρ : ℝ) :
    clampedDiffusivity a₀ b₀ hab D ρ = D (Set.projIcc a₀ b₀ hab ρ) := rfl

@[simp, grind =]
theorem clampedDiffusivity_of_mem {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (D : ℝ → ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Icc a₀ b₀) : clampedDiffusivity a₀ b₀ hab D ρ = D ρ := by
  simp only [clampedDiffusivity, Set.projIcc_of_mem hab hρ]

theorem continuous_clampedDiffusivity {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc a₀ b₀)) : Continuous (clampedDiffusivity a₀ b₀ hab D) :=
  hD.comp_continuous
    (continuous_subtypeVal.comp (continuous_projIcc (a := a₀) (b := b₀) (h := hab)))
    fun ρ ↦ (Set.projIcc a₀ b₀ hab ρ).property

/-- Kirchhoff flux antiderivative `A(ρ) = ∫ s in a₀..ρ, clampedDiffusivity a₀ b₀ hab D s`. -/
def kirchhoffFlux (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) (D : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ s in a₀..ρ, clampedDiffusivity a₀ b₀ hab D s

/-- Definitional expansion of `ODE.kirchhoffFlux`. -/
theorem kirchhoffFlux_def (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) (D : ℝ → ℝ) (ρ : ℝ) :
    kirchhoffFlux a₀ b₀ hab D ρ = ∫ s in a₀..ρ, clampedDiffusivity a₀ b₀ hab D s := rfl

@[simp]
theorem kirchhoffFlux_left (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) (D : ℝ → ℝ) :
    kirchhoffFlux a₀ b₀ hab D a₀ = 0 := by
  simp [kirchhoffFlux]

theorem hasDerivAt_kirchhoffFlux {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc a₀ b₀)) {ρ : ℝ} (hρ : ρ ∈ Icc a₀ b₀) :
    HasDerivAt (kirchhoffFlux a₀ b₀ hab D) (D ρ) ρ := by
  have hc := continuous_clampedDiffusivity hab hD
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a₀ ρ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [clampedDiffusivity_of_mem hab D hρ] at hd
  exact hd

theorem continuous_kirchhoffFlux {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc a₀ b₀)) : Continuous (kirchhoffFlux a₀ b₀ hab D) :=
  intervalIntegral.continuous_primitive
    (fun x y ↦ (continuous_clampedDiffusivity hab hD).intervalIntegrable x y) a₀

/-- Kirchhoff traveling-wave solution: a distributional traveling-wave solution whose composed
Kirchhoff flux `A ∘ φ` satisfies `A(φ(y)) - A(φ(x)) = ∫ ξ in x..y, D(φ ξ) * deriv φ ξ` on every
compact subinterval `[x, y] ⊆ I`. -/
def IsKirchhoffTWSol (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) (f D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ)
    (φ : ℝ → ℝ) : Prop :=
  IsDegenerateTWSol a₀ b₀ f D g c I φ ∧
    ∀ x y : ℝ, uIcc x y ⊆ I →
      kirchhoffFlux a₀ b₀ hab D (φ y) - kirchhoffFlux a₀ b₀ hab D (φ x) =
        ∫ ξ in x..y, D (φ ξ) * deriv φ ξ

/-- Definitional expansion of `ODE.IsKirchhoffTWSol`. -/
theorem isKirchhoffTWSol_def (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) (f D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ)
    (φ : ℝ → ℝ) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I φ =
      (IsDegenerateTWSol a₀ b₀ f D g c I φ ∧
        ∀ x y : ℝ, uIcc x y ⊆ I →
          kirchhoffFlux a₀ b₀ hab D (φ y) - kirchhoffFlux a₀ b₀ hab D (φ x) =
            ∫ ξ in x..y, D (φ ξ) * deriv φ ξ) := rfl

@[simp, grind =]
theorem isKirchhoffTWSol_iff {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I φ ↔
      IsDegenerateTWSol a₀ b₀ f D g c I φ ∧
        ∀ x y : ℝ, uIcc x y ⊆ I →
          kirchhoffFlux a₀ b₀ hab D (φ y) - kirchhoffFlux a₀ b₀ hab D (φ x) =
            ∫ ξ in x..y, D (φ ξ) * deriv φ ξ := Iff.rfl

/-- Classical traveling-wave solution on `I`: `φ` is differentiable on `I`, valued in `[a₀, b₀]`,
`D(φ) φ'` is locally absolutely continuous on `I`, and `(D(φ) φ')' + (c - h(φ)) φ' + g(φ) = 0`
almost everywhere on `I`. -/
def IsClassicalTWOn (a₀ b₀ : ℝ) (h D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀) ∧
    (∀ ξ ∈ I, DifferentiableAt ℝ φ ξ) ∧
    (∀ x y : ℝ, x ≤ y → Icc x y ⊆ I →
      AbsolutelyContinuousOnInterval (fun ξ ↦ D (φ ξ) * deriv φ ξ) x y) ∧
    ∀ᵐ ξ ∂volume.restrict I,
      HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ)
        (-((c - h (φ ξ)) * deriv φ ξ + g (φ ξ))) ξ

/-- Twice continuously differentiable classical traveling-wave solution on an open set `I`. -/
def IsC2ClassicalTWOn (a₀ b₀ : ℝ) (h D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀) ∧
    ContDiffOn ℝ 2 φ I ∧
    ∀ ξ ∈ I,
      HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ)
        (-((c - h (φ ξ)) * deriv φ ξ + g (φ ξ))) ξ

/-- Classical at level `ℓ` inside `I`: `φ` attains `ℓ` at some `ξ_ℓ ∈ I` and is classical on
an open neighborhood `(ξ_ℓ - δ, ξ_ℓ + δ) ⊆ I`. -/
def IsClassicalAt (a₀ b₀ : ℝ) (h D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) (φ : ℝ → ℝ)
    (ℓ : ℝ) : Prop :=
  ∃ ξ_ℓ ∈ I, φ ξ_ℓ = ℓ ∧ ∃ δ > 0, Ioo (ξ_ℓ - δ) (ξ_ℓ + δ) ⊆ I ∧
    IsClassicalTWOn a₀ b₀ h D g c (Ioo (ξ_ℓ - δ) (ξ_ℓ + δ)) φ

/-- Sharp at level `ℓ` inside `I` (local punctured neighborhood): `φ(ξ_ℓ) = ℓ`, `φ` is not
differentiable at `ξ_ℓ`, and `φ` is classical on `(ξ_ℓ - δ, ξ_ℓ)` and `(ξ_ℓ, ξ_ℓ + δ)` for some
`δ > 0` with `(ξ_ℓ - δ, ξ_ℓ + δ) ⊆ I`. -/
def IsSharpAt (a₀ b₀ : ℝ) (h D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ ξ_ℓ ∈ I, φ ξ_ℓ = ℓ ∧ ¬ DifferentiableAt ℝ φ ξ_ℓ ∧
    ∃ δ > 0, Ioo (ξ_ℓ - δ) (ξ_ℓ + δ) ⊆ I ∧
      IsClassicalTWOn a₀ b₀ h D g c (Ioo (ξ_ℓ - δ) ξ_ℓ) φ ∧
      IsClassicalTWOn a₀ b₀ h D g c (Ioo ξ_ℓ (ξ_ℓ + δ)) φ

/-- Literal global punctured sharpness at `ℓ`: `φ(ξ_ℓ) = ℓ`, `φ` is not differentiable at `ξ_ℓ`,
and `φ` is classical on all of `I \ {ξ_ℓ}`. -/
def IsSharpAtLiteral (a₀ b₀ : ℝ) (h D g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) (φ : ℝ → ℝ)
    (ℓ : ℝ) : Prop :=
  ∃ ξ_ℓ ∈ I, φ ξ_ℓ = ℓ ∧ ¬ DifferentiableAt ℝ φ ξ_ℓ ∧
    IsClassicalTWOn a₀ b₀ h D g c (I \ {ξ_ℓ}) φ

theorem IsSharpAtLiteral.isSharpAt {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} {ℓ : ℝ} (hI : IsOpen I)
    (hs : IsSharpAtLiteral a₀ b₀ h D g c I φ ℓ) :
    IsSharpAt a₀ b₀ h D g c I φ ℓ := by
  obtain ⟨ξ, hξ, hφξ, hnd, hc⟩ := hs
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hI ξ hξ
  have hIoo : Ioo (ξ - δ) (ξ + δ) ⊆ I := fun τ hτ ↦
    hsub (by rw [Real.ball_eq_Ioo]; exact hτ)
  have subL : Ioo (ξ - δ) ξ ⊆ I \ {ξ} := fun τ hτ ↦
    ⟨hIoo ⟨hτ.1, hτ.2.trans (lt_add_of_pos_right ξ hδ)⟩, ne_of_lt hτ.2⟩
  have subR : Ioo ξ (ξ + δ) ⊆ I \ {ξ} := fun τ hτ ↦
    ⟨hIoo ⟨(sub_lt_self ξ hδ).trans hτ.1, hτ.2⟩, ne_of_gt hτ.1⟩
  refine ⟨ξ, hξ, hφξ, hnd, δ, hδ, hIoo, ?_, ?_⟩
  · refine ⟨fun τ hτ ↦ hc.1 τ (subL hτ), fun τ hτ ↦ hc.2.1 τ (subL hτ),
      fun x y hxy hsub' ↦ hc.2.2.1 x y hxy (hsub'.trans subL),
      ae_restrict_of_ae_restrict_of_subset subL hc.2.2.2⟩
  · refine ⟨fun τ hτ ↦ hc.1 τ (subR hτ), fun τ hτ ↦ hc.2.1 τ (subR hτ),
      fun x y hxy hsub' ↦ hc.2.2.1 x y hxy (hsub'.trans subR),
      ae_restrict_of_ae_restrict_of_subset subR hc.2.2.2⟩

theorem IsDegenerateTWSol.mono {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {I J : Set ℝ} {φ : ℝ → ℝ}
    (h : IsDegenerateTWSol a₀ b₀ f D g c I φ) (hJI : J ⊆ I) :
    IsDegenerateTWSol a₀ b₀ f D g c J φ :=
  ⟨h.1.mono hJI, fun ξ hξ ↦ h.2.1 ξ (hJI hξ),
    ae_restrict_of_ae_restrict_of_subset hJI h.2.2.1,
    fun x y hxy ↦ h.2.2.2.1 x y (hxy.trans hJI),
    fun ψ hψ hcpt hsupp ↦ h.2.2.2.2 ψ hψ hcpt (hsupp.trans hJI)⟩

theorem IsKirchhoffTWSol.mono {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ} {c : ℝ}
    {I J : Set ℝ} {φ : ℝ → ℝ} (h : IsKirchhoffTWSol a₀ b₀ hab f D g c I φ) (hJI : J ⊆ I) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c J φ :=
  ⟨h.1.mono hJI, fun x y hxy ↦ h.2 x y (hxy.trans hJI)⟩

theorem IsClassicalTWOn.mono {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I J : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) (hJI : J ⊆ I) :
    IsClassicalTWOn a₀ b₀ h D g c J φ :=
  ⟨fun ξ hξ ↦ hφ.1 ξ (hJI hξ), fun ξ hξ ↦ hφ.2.1 ξ (hJI hξ),
    fun x y hxy hsub ↦ hφ.2.2.1 x y hxy (hsub.trans hJI),
    ae_restrict_of_ae_restrict_of_subset hJI hφ.2.2.2⟩

theorem IsClassicalTWOn.continuousOn {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) : ContinuousOn φ I :=
  fun ξ hξ ↦ (hφ.2.1 ξ hξ).continuousAt.continuousWithinAt

theorem IsC2ClassicalTWOn.isClassicalTWOn {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hI : IsOpen I) (hφ : IsC2ClassicalTWOn a₀ b₀ h D g c I φ)
    (hh : ContinuousOn h (Icc a₀ b₀)) (hD : ContinuousOn D (Icc a₀ b₀))
    (hg : ContinuousOn g (Icc a₀ b₀)) :
    IsClassicalTWOn a₀ b₀ h D g c I φ := by
  refine ⟨hφ.1, fun ξ hξ ↦ (hφ.2.1.differentiableOn (by decide) ξ hξ).differentiableAt
    (hI.mem_nhds hξ), fun x y hxy hsub ↦ ?_, ?_⟩
  · have hc_φ' : ContinuousOn (deriv φ) I :=
      (hφ.2.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).continuousOn_deriv_of_isOpen hI le_rfl
    have hc_prod : ContinuousOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) (uIcc x y) := by
      rw [uIcc_of_le hxy]
      exact (hD.comp (hφ.2.1.continuousOn.mono hsub) fun ξ hξ ↦ hφ.1 ξ (hsub hξ)).mul
        (hc_φ'.mono hsub)
    have hc_rhs : ContinuousOn (fun ξ ↦ -((c - h (φ ξ)) * deriv φ ξ + g (φ ξ))) (Icc x y) :=
      (((continuousOn_const.sub (hh.comp (hφ.2.1.continuousOn.mono hsub)
        fun ξ hξ ↦ hφ.1 ξ (hsub hξ))).mul (hc_φ'.mono hsub)).add
        (hg.comp (hφ.2.1.continuousOn.mono hsub) fun ξ hξ ↦ hφ.1 ξ (hsub hξ))).neg
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hc_prod
      countable_empty (fun ξ hξ ↦ ?_) (hc_rhs.intervalIntegrable_of_Icc hxy)
    rw [min_eq_left hxy, max_eq_right hxy] at hξ
    exact hφ.2.2 ξ (hsub (Ioo_subset_Icc_self hξ.1))
  · filter_upwards [ae_restrict_mem hI.measurableSet] with ξ hξ
    exact hφ.2.2 ξ hξ

end Solutions

/-! ### 2. Classical-to-Kirchhoff and Gilding-Kersner Regularity Theorems -/

section Regularity

private lemma exists_Icc_subinterval_of_tsupport {I : Set ℝ} {ψ : ℝ → ℝ} (hI : IsOpen I)
    (hIc : IsConnected I) (hsupp : tsupport ψ ⊆ I) (hψ0 : HasCompactSupport ψ) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I ∧ tsupport ψ ⊆ Ioo a b := by
  by_cases hne : (tsupport ψ).Nonempty
  · have hcpt : IsCompact (tsupport ψ) := hψ0
    obtain ⟨m, hm_mem, hm_min⟩ := hcpt.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hM_mem, hM_max⟩ := hcpt.exists_isMaxOn hne continuousOn_id
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hI m (hsupp hm_mem)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hI M (hsupp hM_mem)
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have hδ_lt₁ : δ < δ₁ := by dsimp only [δ]; linarith [min_le_left δ₁ δ₂]
    have hδ_lt₂ : δ < δ₂ := by dsimp only [δ]; linarith [min_le_right δ₁ δ₂]
    have hm_le_M : m ≤ M := hm_min hM_mem
    have haI : m - δ ∈ I := hb₁ (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    have hbI : M + δ ∈ I := hb₂ (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    have hconv := hIc.isPreconnected.convex
    refine ⟨m - δ, M + δ, by linarith, hconv.ordConnected.out haI hbI, fun x hx ↦ ?_⟩
    have hx₁ : m ≤ x := hm_min hx
    have hx₂ : x ≤ M := hM_max hx
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨x₀, hx₀⟩ := hIc.nonempty
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hI x₀ hx₀
    rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨x₀ - δ / 2, x₀ + δ / 2, by linarith, fun x hx ↦ hb ?_,
      by rw [hne]; exact empty_subset _⟩
    rw [Real.ball_eq_Ioo]; constructor <;> linarith [hx.1, hx.2]

/-- Every classical traveling-wave solution on an open connected interval `I` (with `deriv φ`
locally interval-integrable on `I` and `f' = h` on `[a₀, b₀]`) is a Kirchhoff weak solution
`IsKirchhoffTWSol`. -/
theorem isKirchhoffTWSol_of_isClassicalTWOn {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    {f h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hIc : IsConnected I)
    (hf : ∀ ρ ∈ Icc a₀ b₀, HasDerivWithinAt f (h ρ) (Icc a₀ b₀) ρ)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hh : ContinuousOn h (Icc a₀ b₀))
    (hD : ContinuousOn D (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ)
    (hφ_int : ∀ x y : ℝ, uIcc x y ⊆ I → IntervalIntegrable (deriv φ) volume x y) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I φ := by
  have hfc_φ : ContinuousOn φ I := hφ.continuousOn
  have hf_at : ∀ ξ ∈ I, HasDerivAt (fun τ ↦ f (φ τ)) (h (φ ξ) * deriv φ ξ) ξ := by
    intro ξ hξ
    have hcomp : HasDerivWithinAt (fun τ ↦ f (φ τ)) (h (φ ξ) * deriv φ ξ) I ξ :=
      (hf (φ ξ) (hφ.1 ξ hξ)).comp ξ (hφ.2.1 ξ hξ).hasDerivAt.hasDerivWithinAt
        fun τ hτ ↦ hφ.1 τ hτ
    exact hcomp.hasDerivAt (hI.mem_nhds hξ)
  have hflux_eq : ∀ x y : ℝ, uIcc x y ⊆ I →
      kirchhoffFlux a₀ b₀ hab D (φ y) - kirchhoffFlux a₀ b₀ hab D (φ x) =
        ∫ ξ in x..y, D (φ ξ) * deriv φ ξ := by
    have hxy_le_fun : ∀ u v : ℝ, u ≤ v → Icc u v ⊆ I →
        kirchhoffFlux a₀ b₀ hab D (φ v) - kirchhoffFlux a₀ b₀ hab D (φ u) =
          ∫ ξ in u..v, D (φ ξ) * deriv φ ξ := by
      intro u v huv huvI
      have hderiv_comp : ∀ ξ ∈ uIcc u v,
          HasDerivAt (fun τ ↦ kirchhoffFlux a₀ b₀ hab D (φ τ))
            (D (φ ξ) * deriv φ ξ) ξ := fun ξ hξ ↦
        (hasDerivAt_kirchhoffFlux hab hD (hφ.1 ξ (huvI (uIcc_of_le huv ▸ hξ)))).comp ξ
          (hφ.2.1 ξ (huvI (uIcc_of_le huv ▸ hξ))).hasDerivAt
      have hc_rhs : ContinuousOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) (Icc u v) := by
        simpa only [uIcc_of_le huv] using (hφ.2.2.1 u v huv huvI).continuousOn
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp
        (hc_rhs.intervalIntegrable_of_Icc huv)).symm
    intro x y hxy
    rcases le_total x y with hle | hle
    · rw [uIcc_of_le hle] at hxy; exact hxy_le_fun x y hle hxy
    · rw [uIcc_of_ge hle] at hxy
      rw [intervalIntegral.integral_symm, ← neg_sub, hxy_le_fun y x hle hxy]
  have hae_diff : ∀ᵐ ξ ∂volume.restrict I, DifferentiableAt ℝ φ ξ := by
    filter_upwards [ae_restrict_mem hI.measurableSet] with ξ hξ
    exact hφ.2.1 ξ hξ
  refine ⟨⟨hfc_φ, hφ.1, hae_diff, fun x y hxy ↦ ?_, ?_⟩, hflux_eq⟩
  · rcases le_total x y with hle | hle
    · rw [uIcc_of_le hle] at hxy
      have hc : ContinuousOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) (Icc x y) := by
        simpa only [uIcc_of_le hle] using (hφ.2.2.1 x y hle hxy).continuousOn
      exact hc.intervalIntegrable_of_Icc hle
    · rw [uIcc_of_ge hle] at hxy
      have hc : ContinuousOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) (Icc y x) := by
        simpa only [uIcc_of_le hle] using (hφ.2.2.1 y x hle hxy).continuousOn
      exact (hc.intervalIntegrable_of_Icc hle).symm
  · intro ψ hψ hψ_cpt hsupp
    obtain ⟨a, b, hab_lt, hIcc, hIoo⟩ := exists_Icc_subinterval_of_tsupport hI hIc hsupp hψ_cpt
    have hψ_a : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hIoo h).1.ne rfl
    have hψ_b : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hIoo h).2.ne rfl
    let F : ℝ → ℝ := fun ξ ↦ D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ
    have hψ_ac : AbsolutelyContinuousOnInterval ψ a b :=
      (hψ.contDiffOn.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).absolutelyContinuousOnInterval
    have hZ_ac : AbsolutelyContinuousOnInterval (fun ξ ↦ D (φ ξ) * deriv φ ξ) a b :=
      hφ.2.2.1 a b hab_lt.le hIcc
    have hfc_cont : ContinuousOn (fun ξ ↦ -f (φ ξ) + c * φ ξ) (Icc a b) :=
      ((hfc.comp (hfc_φ.mono hIcc) (fun ξ hξ ↦ hφ.1 ξ (hIcc hξ))).neg).add
        (continuousOn_const.mul (hfc_φ.mono hIcc))
    have hfc_int : IntervalIntegrable (fun ξ ↦ (c - h (φ ξ)) * deriv φ ξ) volume a b := by
      have hh_cont : ContinuousOn (fun ξ ↦ c - h (φ ξ)) (Icc a b) :=
        continuousOn_const.sub (hh.comp (hfc_φ.mono hIcc) (fun ξ hξ ↦ hφ.1 ξ (hIcc hξ)))
      exact (hφ_int a b (by rwa [uIcc_of_le hab_lt.le])).continuousOn_mul
        (uIcc_of_le hab_lt.le ▸ hh_cont)
    have hfc_ac : AbsolutelyContinuousOnInterval (fun ξ ↦ -f (φ ξ) + c * φ ξ) a b := by
      refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        (by rw [uIcc_of_le hab_lt.le]; exact hfc_cont) countable_empty (fun ξ hξ ↦ ?_) hfc_int
      rw [min_eq_left hab_lt.le, max_eq_right hab_lt.le] at hξ
      have hξI := hIcc (Ioo_subset_Icc_self hξ.1)
      exact ((hf_at ξ hξI).neg.add ((hφ.2.1 ξ hξI).hasDerivAt.const_mul c)).congr_deriv
        (by ring)
    have hF_ac : AbsolutelyContinuousOnInterval F a b := by
      convert hZ_ac.add hfc_ac using 1
      funext ξ; simp only [F, Pi.add_apply]; ring
    have hderiv_F : ∀ᵐ ξ ∂volume.restrict (Icc a b), deriv F ξ = -g (φ ξ) := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hIcc hφ.2.2.2
      have h2 := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))
      filter_upwards [h1, h2] with ξ hξ_eq hξ_mem
      have hξI := hIcc hξ_mem
      have hd_fc : HasDerivAt (fun τ ↦ -f (φ τ) + c * φ τ) ((c - h (φ ξ)) * deriv φ ξ) ξ := by
        have hd := (hf_at ξ hξI).neg.add ((hφ.2.1 ξ hξI).hasDerivAt.const_mul c)
        exact hd.congr_deriv (by ring)
      have hF_d : HasDerivAt F (-g (φ ξ)) ξ := by
        convert (hξ_eq.add hd_fc) using 1
        · funext τ; simp only [F, Pi.add_apply]; ring
        · ring
      exact hF_d.deriv
    have h_ibp := hF_ac.integral_mul_deriv_eq_deriv_mul hψ_ac
    rw [hψ_a, hψ_b, mul_zero, mul_zero, sub_self, zero_sub] at h_ibp
    have hI_split : (∫ ξ : ℝ, (F ξ * deriv ψ ξ - g (φ ξ) * ψ ξ)) =
        ∫ ξ in a..b, (F ξ * deriv ψ ξ - g (φ ξ) * ψ ξ) := by
      rw [intervalIntegral.integral_of_le hab_lt.le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
      have hnot : ξ ∉ tsupport ψ := fun h ↦ hξ (Ioo_subset_Ioc_self (hIoo h))
      have hψ0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hψ'0 : deriv ψ ξ = 0 := by
        have hev : ψ =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        simpa only [Pi.zero_def, deriv_const] using hev.deriv_eq
      simp only [hψ0, hψ'0, mul_zero, sub_zero]
    rw [hI_split]
    have hFψ'_int : IntervalIntegrable (fun ξ ↦ F ξ * deriv ψ ξ) volume a b :=
      ((hψ.continuous_deriv (by simp)).intervalIntegrable a b).continuousOn_mul hF_ac.continuousOn
    have hgψ_int : IntervalIntegrable (fun ξ ↦ g (φ ξ) * ψ ξ) volume a b :=
      ((hg.comp (hfc_φ.mono hIcc) (fun ξ hξ ↦ hφ.1 ξ (hIcc hξ))).mul
        (hψ.continuous.continuousOn)).intervalIntegrable_of_Icc hab_lt.le
    rw [intervalIntegral.integral_sub hFψ'_int hgψ_int, h_ibp]
    have hcongr : ∫ ξ in a..b, deriv F ξ * ψ ξ = ∫ ξ in a..b, (-g (φ ξ)) * ψ ξ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_F] with ξ hξ_eq hξ_mem
      have hmem : ξ ∈ Icc a b := by
        simpa only [uIcc_of_le hab_lt.le] using uIoc_subset_uIcc hξ_mem
      rw [hξ_eq hmem]
    rw [hcongr]
    simp_rw [neg_mul]
    rw [intervalIntegral.integral_neg]
    ring

/-- Every `C²` classical traveling-wave solution on an open connected interval `I` is a Kirchhoff
weak solution `IsKirchhoffTWSol`. -/
theorem isKirchhoffTWSol_of_isC2ClassicalTWOn {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    {f h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hIc : IsConnected I)
    (hf : ∀ ρ ∈ Icc a₀ b₀, HasDerivWithinAt f (h ρ) (Icc a₀ b₀) ρ)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hh : ContinuousOn h (Icc a₀ b₀))
    (hD : ContinuousOn D (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφ : IsC2ClassicalTWOn a₀ b₀ h D g c I φ) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I φ := by
  refine isKirchhoffTWSol_of_isClassicalTWOn hab hI hIc hf hfc hh hD hg
    (hφ.isClassicalTWOn hI hh hD hg) fun x y hxy ↦ ?_
  have hc_φ' : ContinuousOn (deriv φ) I :=
    (hφ.2.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).continuousOn_deriv_of_isOpen hI le_rfl
  exact (hc_φ'.mono hxy).intervalIntegrable

private lemma contDiffOn_one_comp_of_mapsTo {a₀ b₀ : ℝ} (hab : a₀ < b₀) {F φ : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hF1 : ContDiffOn ℝ 1 F (Icc a₀ b₀))
    (hφ1 : ContDiffOn ℝ 1 φ J) (hmaps : ∀ ξ ∈ J, φ ξ ∈ Icc a₀ b₀) :
    ContDiffOn ℝ 1 (F ∘ φ) J := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
  have hF_diff : ∀ ρ ∈ Icc a₀ b₀, HasDerivWithinAt F (derivWithin F (Icc a₀ b₀) ρ) (Icc a₀ b₀) ρ :=
    fun ρ hρ ↦ (hF1.differentiableOn (by decide) ρ hρ).hasDerivWithinAt
  have hF'_cont : ContinuousOn (derivWithin F (Icc a₀ b₀)) (Icc a₀ b₀) :=
    hF1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hφ_diff : ∀ ξ ∈ J, HasDerivAt φ (deriv φ ξ) ξ := fun ξ hξ ↦
    ((hφ1.differentiableOn (by decide) ξ hξ).differentiableAt (hJ.mem_nhds hξ)).hasDerivAt
  have hcomp_d : ∀ ξ ∈ J,
      HasDerivAt (F ∘ φ) (derivWithin F (Icc a₀ b₀) (φ ξ) * deriv φ ξ) ξ := fun ξ hξ ↦
    ((hF_diff (φ ξ) (hmaps ξ hξ)).comp ξ (hφ_diff ξ hξ).hasDerivWithinAt
      (fun τ hτ ↦ hmaps τ hτ)).hasDerivAt (hJ.mem_nhds hξ)
  have hc_φ' : ContinuousOn (deriv φ) J := hφ1.continuousOn_deriv_of_isOpen hJ le_rfl
  refine ⟨fun ξ hξ ↦ (hcomp_d ξ hξ).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [contDiffOn_zero]
  refine ((hF'_cont.comp hφ1.continuousOn hmaps).mul hc_φ').congr fun ξ hξ ↦ ?_
  exact (hcomp_d ξ hξ).deriv

private lemma locally_c2_of_isKirchhoffTWSol {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {a b : ℝ} (hab_lt : a < b)
    (hsub : Icc a b ⊆ I)
    (hf1 : ContDiffOn ℝ 1 f (Icc a₀ b₀)) (hD1 : ContDiffOn ℝ 1 D (Icc a₀ b₀))
    (hg : ContinuousOn g (Icc a₀ b₀))
    (hφ : IsKirchhoffTWSol a₀ b₀ hab.le f D g c I φ)
    (hD_ne : ∀ ξ ∈ Ioo a b, D (φ ξ) ≠ 0) :
    ContDiffOn ℝ 2 φ (Ioo a b) ∧
      ∀ ξ ∈ Ioo a b, HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ)
        (-((c - derivWithin f (Icc a₀ b₀) (φ ξ)) * deriv φ ξ + g (φ ξ))) ξ := by
  have hφ_w := hφ.1
  have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsub
  have hgφ_cont : ContinuousOn (fun s ↦ g (φ s)) (Icc a b) :=
    hg.comp (hφ_w.1.mono hsub) fun ξ hξ ↦ hφ_w.2.1 ξ (hsub hξ)
  let G : ℝ → ℝ := fun ξ ↦ ∫ s in a..ξ, g (φ s)
  have hG_deriv : ∀ ξ ∈ Ioo a b, HasDerivAt G (g (φ ξ)) ξ := fun ξ hξ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hgφ_cont.intervalIntegrable_of_Icc hab_lt.le).mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le hab_lt.le ▸ ⟨hξ.1.le, hξ.2.le⟩)))
      ((hgφ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo ξ hξ)
      (hgφ_cont.continuousAt (Icc_mem_nhds hξ.1 hξ.2))
  have hG_cont : ContinuousOn G (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval'
      (μ := volume) (hgφ_cont.intervalIntegrable_of_Icc hab_lt.le) left_mem_uIcc
    simpa only [uIcc_of_le hab_lt.le] using h1
  let F : ℝ → ℝ := fun ξ ↦ D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ + G ξ
  have hF_loc : LocallyIntegrableOn F (Ioo a b) := by
    have hZ_loc : LocallyIntegrableOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) (Ioo a b) :=
      ((hφ_w.2.2.2.1 a b (by rwa [uIcc_of_le hab_lt.le])).1.mono_set
        Ioo_subset_Ioc_self).locallyIntegrableOn
    have hfc_cont : ContinuousOn (fun ξ ↦ -f (φ ξ) + c * φ ξ + G ξ) (Icc a b) :=
      (((hf1.continuousOn.comp (hφ_w.1.mono hsub) fun ξ hξ ↦ hφ_w.2.1 ξ (hsub hξ)).neg).add
        (continuousOn_const.mul (hφ_w.1.mono hsub))).add hG_cont
    have hfc_loc : LocallyIntegrableOn (fun ξ ↦ -f (φ ξ) + c * φ ξ + G ξ) (Ioo a b) :=
      (hfc_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
    convert hZ_loc.add hfc_loc using 1
    funext ξ; simp only [F, Pi.add_apply]; ring
  have hF_weak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ ξ : ℝ, deriv ψ ξ * F ξ = 0 := by
    intro ψ hψ hsupp
    have hcpt : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
    have hweak := hφ_w.2.2.2.2 ψ hψ hcpt (hsupp.trans hIoo)
    have hG_ac : AbsolutelyContinuousOnInterval G a b :=
      (hgφ_cont.intervalIntegrable_of_Icc hab_lt.le).absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc
    have hψ_ac : AbsolutelyContinuousOnInterval ψ a b :=
      (hψ.contDiffOn.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).absolutelyContinuousOnInterval
    have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).1.ne rfl
    have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).2.ne rfl
    have h_ibp := hG_ac.integral_mul_deriv_eq_deriv_mul hψ_ac
    rw [hψa, hψb, mul_zero, mul_zero, sub_self, zero_sub] at h_ibp
    have hG_deriv_ae : ∫ ξ in a..b, deriv G ξ * ψ ξ = ∫ ξ in a..b, g (φ ξ) * ψ ξ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hnb : ∀ᵐ ξ : ℝ, ξ ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [hnb] with ξ hne hξ
      rw [uIoc_of_le hab_lt.le] at hξ
      rw [(hG_deriv ξ ⟨hξ.1, lt_of_le_of_ne hξ.2 hne⟩).deriv]
    have hGψ'_int : IntervalIntegrable (fun ξ ↦ G ξ * deriv ψ ξ) volume a b :=
      ((hψ.continuous_deriv (by simp)).continuousOn.intervalIntegrable_of_Icc
        hab_lt.le).continuousOn_mul (uIcc_of_le hab_lt.le ▸ hG_cont)
    have hMain_int : IntervalIntegrable
        (fun ξ ↦ (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ) volume a b := by
      have hψ'_uIcc : ContinuousOn (deriv ψ) (uIcc a b) := by
        rw [uIcc_of_le hab_lt.le]; exact (hψ.continuous_deriv (by simp)).continuousOn
      have h1 := (hφ_w.2.2.2.1 a b (by rwa [uIcc_of_le hab_lt.le])).mul_continuousOn hψ'_uIcc
      have h2 := (((hf1.continuousOn.comp (hφ_w.1.mono hsub) fun ξ hξ ↦ hφ_w.2.1 ξ
        (hsub hξ)).neg).add ((continuousOn_const (c := c)).mul (hφ_w.1.mono hsub))).mul
        ((hψ.continuous_deriv (by simp)).continuousOn)
      exact (h1.add (h2.intervalIntegrable_of_Icc hab_lt.le)).congr_ae <|
        Filter.Eventually.of_forall fun ξ ↦ by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Function.comp_apply]
          ring
    have hgψ_int : IntervalIntegrable (fun ξ ↦ g (φ ξ) * ψ ξ) volume a b :=
      (hgφ_cont.mul hψ.continuous.continuousOn).intervalIntegrable_of_Icc hab_lt.le
    have hI_F : (∫ ξ : ℝ, deriv ψ ξ * F ξ) = ∫ ξ in a..b, deriv ψ ξ * F ξ := by
      rw [intervalIntegral.integral_of_le hab_lt.le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
      have hnot : ξ ∉ tsupport ψ := fun h ↦ hξ (Ioo_subset_Ioc_self (hsupp h))
      have hev : ψ =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hψ'0 : deriv ψ ξ = 0 := by rw [hev.deriv_eq]; simp
      simp only [hψ'0, zero_mul]
    have hI_w : (∫ ξ : ℝ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
        g (φ ξ) * ψ ξ)) = ∫ ξ in a..b, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) *
        deriv ψ ξ - g (φ ξ) * ψ ξ) := by
      rw [intervalIntegral.integral_of_le hab_lt.le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
      have hnot : ξ ∉ tsupport ψ := fun h ↦ hξ (Ioo_subset_Ioc_self (hsupp h))
      have hψ0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hev : ψ =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hψ'0 : deriv ψ ξ = 0 := by rw [hev.deriv_eq]; simp
      simp only [hψ0, hψ'0, mul_zero, sub_zero]
    rw [hI_w, intervalIntegral.integral_sub hMain_int hgψ_int] at hweak
    rw [hI_F]
    have hsplit : (fun ξ ↦ deriv ψ ξ * F ξ) =
        (fun ξ ↦ (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ +
          G ξ * deriv ψ ξ) := by
      funext ξ; simp only [F]; ring
    rw [hsplit, intervalIntegral.integral_add hMain_int hGψ'_int, h_ibp, hG_deriv_ae]
    linarith
  obtain ⟨K, hK_ae⟩ := hF_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hsupp ↦
    by simpa only [smul_eq_mul] using hF_weak ψ hψ hsupp
  let R : ℝ → ℝ := fun ξ ↦ K + f (φ ξ) - c * φ ξ - G ξ
  have hR_cont : ContinuousOn R (Ioo a b) :=
    (((continuousOn_const.add (hf1.continuousOn.comp (hφ_w.1.mono hIoo)
      fun ξ hξ ↦ hφ_w.2.1 ξ (hIoo hξ))).sub (continuousOn_const.mul (hφ_w.1.mono hIoo))).sub
      (hG_cont.mono Ioo_subset_Icc_self))
  have hZ_eq_R : (fun ξ ↦ D (φ ξ) * deriv φ ξ) =ᵐ[volume.restrict (Ioo a b)] R := by
    filter_upwards [hK_ae] with ξ hξ
    simp only [F] at hξ
    simp only [R]; linarith
  have hφ_deriv : ∀ ξ ∈ Ioo a b, HasDerivAt φ (R ξ / D (φ ξ)) ξ := by
    intro ξ hξ
    have hξ₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hA_eq : ∀ τ ∈ Ioo a b, kirchhoffFlux a₀ b₀ hab.le D (φ τ) =
        kirchhoffFlux a₀ b₀ hab.le D (φ ((a + b) / 2)) + ∫ s in ((a + b) / 2)..τ, R s := by
      intro τ hτ
      have huo : uIcc ((a + b) / 2) τ ⊆ Ioo a b := convex_Ioo a b |>.ordConnected.uIcc_subset hξ₀ hτ
      have hflux := hφ.2 ((a + b) / 2) τ (huo.trans hIoo)
      have hZ_int : ∫ s in ((a + b) / 2)..τ, D (φ s) * deriv φ s =
          ∫ s in ((a + b) / 2)..τ, R s := by
        refine intervalIntegral.integral_congr_ae ?_
        have hrestrict : uIoc ((a + b) / 2) τ ⊆ Ioo a b := uIoc_subset_uIcc.trans huo
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hZ_eq_R] with s hs hs_mem
        exact hs (hrestrict hs_mem)
      linarith
    have hR_int : IntervalIntegrable R volume ((a + b) / 2) ξ :=
      (hR_cont.mono (convex_Ioo a b |>.ordConnected.uIcc_subset hξ₀ hξ)).intervalIntegrable
    have hA_d : HasDerivAt (fun τ ↦ kirchhoffFlux a₀ b₀ hab.le D (φ τ)) (R ξ) ξ := by
      have hd := (intervalIntegral.integral_hasDerivAt_right hR_int
        (hR_cont.stronglyMeasurableAtFilter isOpen_Ioo ξ hξ)
        (hR_cont.continuousAt (isOpen_Ioo.mem_nhds hξ))).const_add
        (kirchhoffFlux a₀ b₀ hab.le D (φ ((a + b) / 2)))
      exact hd.congr_of_eventuallyEq <| by
        filter_upwards [isOpen_Ioo.mem_nhds hξ] with τ hτ
        exact hA_eq τ hτ
    have hφ_c : ContinuousAt φ ξ := (hφ_w.1.mono hIoo).continuousAt (isOpen_Ioo.mem_nhds hξ)
    have hA_root := hasDerivAt_kirchhoffFlux hab.le hD1.continuousOn (hφ_w.2.1 ξ (hIoo hξ))
    exact hA_root.of_comp_left hφ_c hA_d (hD_ne ξ hξ) EventuallyEq.rfl
  have hφ_deriv_eq : EqOn (deriv φ) (fun ξ ↦ R ξ / D (φ ξ)) (Ioo a b) :=
    fun ξ hξ ↦ (hφ_deriv ξ hξ).deriv
  have hD_cont : ContinuousOn D (Icc a₀ b₀) := hD1.continuousOn
  have hφ'_cont : ContinuousOn (deriv φ) (Ioo a b) :=
    (hR_cont.div (hD_cont.comp (hφ_w.1.mono hIoo) fun ξ hξ ↦ hφ_w.2.1 ξ (hIoo hξ))
      hD_ne).congr fun ξ hξ ↦ hφ_deriv_eq hξ
  have hφ_c1 : ContDiffOn ℝ 1 φ (Ioo a b) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun ξ hξ ↦ (hφ_deriv ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), contDiffOn_zero.mpr hφ'_cont⟩
  have hfφ_c1 : ContDiffOn ℝ 1 (f ∘ φ) (Ioo a b) :=
    contDiffOn_one_comp_of_mapsTo hab isOpen_Ioo hf1 hφ_c1 fun ξ hξ ↦ hφ_w.2.1 ξ (hIoo hξ)
  have hDφ_c1 : ContDiffOn ℝ 1 (D ∘ φ) (Ioo a b) :=
    contDiffOn_one_comp_of_mapsTo hab isOpen_Ioo hD1 hφ_c1 fun ξ hξ ↦ hφ_w.2.1 ξ (hIoo hξ)
  have hG_c1 : ContDiffOn ℝ 1 G (Ioo a b) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun ξ hξ ↦ (hG_deriv ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), contDiffOn_zero.mpr ?_⟩
    exact (hgφ_cont.mono Ioo_subset_Icc_self).congr fun ξ hξ ↦ (hG_deriv ξ hξ).deriv
  have hR_c1 : ContDiffOn ℝ 1 R (Ioo a b) :=
    (((contDiffOn_const.add hfφ_c1).sub (contDiffOn_const.mul hφ_c1)).sub hG_c1)
  have hφ'_c1 : ContDiffOn ℝ 1 (deriv φ) (Ioo a b) := by
    exact (hR_c1.div hDφ_c1 hD_ne).congr fun ξ hξ ↦ hφ_deriv_eq hξ
  refine ⟨?_, fun ξ hξ ↦ ?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun ξ hξ ↦ (hφ_deriv ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), hφ'_c1⟩
  · have hZ_eq_R_on : EqOn (fun τ ↦ D (φ τ) * deriv φ τ) R (Ioo a b) := by
      intro τ hτ; dsimp only; rw [hφ_deriv_eq hτ, mul_div_cancel₀ _ (hD_ne τ hτ)]
    have hφ_d_at : HasDerivAt φ (deriv φ ξ) ξ :=
      (hφ_deriv ξ hξ).congr_deriv (hφ_deriv_eq hξ).symm
    have hf_d : HasDerivAt (f ∘ φ) (derivWithin f (Icc a₀ b₀) (φ ξ) * deriv φ ξ) ξ :=
      ((hf1.differentiableOn (by decide) (φ ξ) (hφ_w.2.1 ξ (hIoo hξ))).hasDerivWithinAt.comp ξ
        hφ_d_at.hasDerivWithinAt fun τ hτ ↦ hφ_w.2.1 τ (hIoo hτ)).hasDerivAt
        (isOpen_Ioo.mem_nhds hξ)
    have hR_d :
        HasDerivAt R (-((c - derivWithin f (Icc a₀ b₀) (φ ξ)) * deriv φ ξ + g (φ ξ))) ξ := by
      have hd := ((hasDerivAt_const ξ K |>.add hf_d).sub (hφ_d_at.const_mul c)).sub
        (hG_deriv ξ hξ)
      exact hd.congr_deriv (by ring)
    exact hR_d.congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hξ] with τ hτ
      exact hZ_eq_R_on hτ

/-- **Gilding–Kersner regularity theorem (`[GK, Lemma 2.20]`)**: every Kirchhoff traveling-wave
solution `φ` on an open set `I` with `f, D ∈ C¹[a₀, b₀]` and `g ∈ C⁰[a₀, b₀]` is `C²` and
satisfies the classical ODE everywhere on every open subinterval `J ⊆ I` where `D(φ)` does not
vanish. -/
theorem contDiffOn_two_of_isKirchhoffTWSol {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {f h D g : ℝ → ℝ} {c : ℝ} {I J : Set ℝ} {φ : ℝ → ℝ}
    (hJ : IsOpen J) (hJI : J ⊆ I)
    (hf1 : ContDiffOn ℝ 1 f (Icc a₀ b₀))
    (hf_deriv : ∀ ρ ∈ Icc a₀ b₀, HasDerivWithinAt f (h ρ) (Icc a₀ b₀) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφ : IsKirchhoffTWSol a₀ b₀ hab.le f D g c I φ)
    (hD_ne : ∀ ξ ∈ J, D (φ ξ) ≠ 0) :
    IsC2ClassicalTWOn a₀ b₀ h D g c J φ := by
  have hloc : ∀ ξ ∈ J, ∃ δ > 0, Icc (ξ - δ) (ξ + δ) ⊆ J ∧
      ContDiffOn ℝ 2 φ (Ioo (ξ - δ) (ξ + δ)) ∧
      ∀ τ ∈ Ioo (ξ - δ) (ξ + δ), HasDerivAt (fun s ↦ D (φ s) * deriv φ s)
        (-((c - h (φ τ)) * deriv φ τ + g (φ τ))) τ := by
    intro ξ hξ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ ξ hξ
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hIcc : Icc (ξ - δ) (ξ + δ) ⊆ J := fun τ hτ ↦
      hball (by dsimp only [δ] at hτ; rw [Real.ball_eq_Ioo]; constructor <;> linarith [hτ.1, hτ.2])
    have hIoo : Ioo (ξ - δ) (ξ + δ) ⊆ J := Ioo_subset_Icc_self.trans hIcc
    have hres := locally_c2_of_isKirchhoffTWSol hab (by linarith) (hIcc.trans hJI)
      hf1 hD1 hg hφ (fun τ hτ ↦ hD_ne τ (hIoo hτ))
    refine ⟨δ, hδ, hIcc, hres.1, fun τ hτ ↦ ?_⟩
    have heq : derivWithin f (Icc a₀ b₀) (φ τ) = h (φ τ) :=
      (hf_deriv (φ τ) (hφ.1.2.1 τ (hJI (hIoo hτ)))).derivWithin
        ((uniqueDiffOn_Icc hab) _ (hφ.1.2.1 τ (hJI (hIoo hτ))))
    simpa only [heq] using hres.2 τ hτ
  refine ⟨fun ξ hξ ↦ hφ.1.2.1 ξ (hJI hξ), ?_, fun ξ hξ ↦ ?_⟩
  · rw [hJ.contDiffOn_iff]
    intro ξ hξ
    obtain ⟨δ, hδ, -, hc2, -⟩ := hloc ξ hξ
    exact hc2.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))
  · obtain ⟨δ, hδ, -, -, hd⟩ := hloc ξ hξ
    exact hd ξ ⟨by linarith, by linarith⟩

end Regularity

/-! ### 3. Difference Quotients and Characteristic Quadratic Roots -/

section Algebra

/-- Difference quotient `(F φ - F φ₀) / (φ - φ₀)`. -/
def diffQuot (F : ℝ → ℝ) (φ₀ φ : ℝ) : ℝ := (F φ - F φ₀) / (φ - φ₀)

/-- Definitional expansion of `ODE.diffQuot`. -/
theorem diffQuot_def (F : ℝ → ℝ) (φ₀ φ : ℝ) :
    diffQuot F φ₀ φ = (F φ - F φ₀) / (φ - φ₀) := rfl

@[simp]
theorem diffQuot_self (F : ℝ → ℝ) (φ₀ : ℝ) : diffQuot F φ₀ φ₀ = 0 := by
  simp [diffQuot]

/-- Smaller quadratic characteristic root `s_-(d, g, h, c) = (h - c - √((h - c)² - 4 d g)) / 2`. -/
def quadRootMinus (d g h c : ℝ) : ℝ :=
  ((h - c) - Real.sqrt ((h - c) ^ 2 - 4 * d * g)) / 2

/-- Definitional expansion of `ODE.quadRootMinus`. -/
theorem quadRootMinus_def (d g h c : ℝ) :
    quadRootMinus d g h c = ((h - c) - Real.sqrt ((h - c) ^ 2 - 4 * d * g)) / 2 := rfl

/-- Larger quadratic characteristic root `s_+(d, g, h, c) = (h - c + √((h - c)² - 4 d g)) / 2`. -/
def quadRootPlus (d g h c : ℝ) : ℝ :=
  ((h - c) + Real.sqrt ((h - c) ^ 2 - 4 * d * g)) / 2

/-- Definitional expansion of `ODE.quadRootPlus`. -/
theorem quadRootPlus_def (d g h c : ℝ) :
    quadRootPlus d g h c = ((h - c) + Real.sqrt ((h - c) ^ 2 - 4 * d * g)) / 2 := rfl

theorem quadRootMinus_le_quadRootPlus (d g h c : ℝ) :
    quadRootMinus d g h c ≤ quadRootPlus d g h c := by
  simp only [quadRootMinus, quadRootPlus]; linarith [Real.sqrt_nonneg ((h - c) ^ 2 - 4 * d * g)]

theorem quadRootMinus_add_quadRootPlus (d g h c : ℝ) :
    quadRootMinus d g h c + quadRootPlus d g h c = h - c := by
  simp only [quadRootMinus, quadRootPlus]; ring

theorem quadRootMinus_mul_quadRootPlus {d g h c : ℝ} (hdisc : 4 * d * g ≤ (h - c) ^ 2) :
    quadRootMinus d g h c * quadRootPlus d g h c = d * g := by
  simp only [quadRootMinus, quadRootPlus]
  have hsq : Real.sqrt ((h - c) ^ 2 - 4 * d * g) ^ 2 = (h - c) ^ 2 - 4 * d * g :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  nlinarith

theorem quadRootMinus_sq_sub_add {d g h c : ℝ} (hdisc : 4 * d * g ≤ (h - c) ^ 2) :
    quadRootMinus d g h c ^ 2 - (h - c) * quadRootMinus d g h c + d * g = 0 := by
  rw [← quadRootMinus_add_quadRootPlus d g h c, ← quadRootMinus_mul_quadRootPlus hdisc]; ring

theorem quadRootPlus_sq_sub_add {d g h c : ℝ} (hdisc : 4 * d * g ≤ (h - c) ^ 2) :
    quadRootPlus d g h c ^ 2 - (h - c) * quadRootPlus d g h c + d * g = 0 := by
  rw [← quadRootMinus_add_quadRootPlus d g h c, ← quadRootMinus_mul_quadRootPlus hdisc]; ring

theorem quadRootMinus_neg {d g h c : ℝ} (hcrit : h < c ∨ d * g < 0) :
    quadRootMinus d g h c < 0 := by
  simp only [quadRootMinus]
  rcases hcrit with hhc | hdg
  · linarith [Real.sqrt_nonneg ((h - c) ^ 2 - 4 * d * g)]
  · have hlt : |h - c| < Real.sqrt ((h - c) ^ 2 - 4 * d * g) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [le_abs_self (h - c)]

theorem quadRootPlus_neg {d g h c : ℝ} (hdisc : 4 * d * g ≤ (h - c) ^ 2)
    (hhc : h < c) (hdg : 0 < d * g) : quadRootPlus d g h c < 0 := by
  simp only [quadRootPlus]
  have hlt : Real.sqrt ((h - c) ^ 2 - 4 * d * g) < c - h := by
    rw [← Real.sqrt_sq (sub_pos.mpr hhc).le]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hdisc)
      (by linarith [show (c - h) ^ 2 = (h - c) ^ 2 by ring])
  linarith

theorem quadRootMinus_eq_sub_of_zero {g h c : ℝ} (hc : h < c) :
    quadRootMinus 0 g h c = h - c := by
  simp only [quadRootMinus, mul_zero, zero_mul, sub_zero, Real.sqrt_sq_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hc.le)]; ring

theorem quadRootPlus_eq_zero_of_zero {g h c : ℝ} (hc : h ≤ c) :
    quadRootPlus 0 g h c = 0 := by
  simp only [quadRootPlus, mul_zero, zero_mul, sub_zero, Real.sqrt_sq_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hc)]; ring

theorem quadRootMinus_lt_quadRootPlus {d g h c : ℝ} (hdisc : 4 * d * g < (h - c) ^ 2) :
    quadRootMinus d g h c < quadRootPlus d g h c := by
  simp only [quadRootMinus, quadRootPlus]
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr hdisc)]

end Algebra

/-! ### 4. Reflection Symmetry `(ρ ↦ s - ρ, ξ ↦ -ξ)` -/

section Reflection

/-- Reflected diffusivity `D̄(ρ) = -D(s - ρ)` around center `s`. -/
def reflectDiffusivity (s : ℝ) (D : ℝ → ℝ) (ρ : ℝ) : ℝ := -D (s - ρ)

/-- Definitional expansion of `ODE.reflectDiffusivity`. -/
theorem reflectDiffusivity_def (s : ℝ) (D : ℝ → ℝ) (ρ : ℝ) :
    reflectDiffusivity s D ρ = -D (s - ρ) := rfl

@[simp, grind =]
theorem reflectDiffusivity_apply (s : ℝ) (D : ℝ → ℝ) (ρ : ℝ) :
    reflectDiffusivity s D ρ = -D (s - ρ) := rfl

@[simp]
theorem reflectDiffusivity_reflectDiffusivity (s : ℝ) (D : ℝ → ℝ) :
    reflectDiffusivity s (reflectDiffusivity s D) = D := by
  ext ρ; simp

/-- Reflected reaction `ḡ(ρ) = g(s - ρ)`. -/
def reflectReaction (s : ℝ) (g : ℝ → ℝ) (ρ : ℝ) : ℝ := g (s - ρ)

/-- Definitional expansion of `ODE.reflectReaction`. -/
theorem reflectReaction_def (s : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    reflectReaction s g ρ = g (s - ρ) := rfl

@[simp, grind =]
theorem reflectReaction_apply (s : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    reflectReaction s g ρ = g (s - ρ) := rfl

@[simp]
theorem reflectReaction_reflectReaction (s : ℝ) (g : ℝ → ℝ) :
    reflectReaction s (reflectReaction s g) = g := by
  ext ρ; simp

/-- Reflected convection flux `f̄(ρ) = f(b₀) - f(a₀ + b₀ - ρ)` (or `f(p) - f(s - ρ)` normalized at
basepoint `p`). -/
def reflectFlux (s p : ℝ) (f : ℝ → ℝ) (ρ : ℝ) : ℝ := f p - f (s - ρ)

/-- Definitional expansion of `ODE.reflectFlux`. -/
theorem reflectFlux_def (s p : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    reflectFlux s p f ρ = f p - f (s - ρ) := rfl

@[simp, grind =]
theorem reflectFlux_apply (s p : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    reflectFlux s p f ρ = f p - f (s - ρ) := rfl

/-- Reflected wave profile `φ̄(ξ) = s - φ(-ξ)` mapping non-increasing profiles on `I` to
non-increasing profiles on `-I`. -/
def reflectProfile (s : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) : ℝ := s - φ (-ξ)

/-- Definitional expansion of `ODE.reflectProfile`. -/
theorem reflectProfile_def (s : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    reflectProfile s φ ξ = s - φ (-ξ) := rfl

@[simp, grind =]
theorem reflectProfile_apply (s : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    reflectProfile s φ ξ = s - φ (-ξ) := rfl

@[simp]
theorem reflectProfile_reflectProfile (s : ℝ) (φ : ℝ → ℝ) :
    reflectProfile s (reflectProfile s φ) = φ := by
  ext ξ; simp

theorem diffQuot_reflectFlux (s p : ℝ) (f : ℝ → ℝ) (ρ₀ ρ : ℝ) :
    diffQuot (reflectFlux s p f) ρ₀ ρ = diffQuot f (s - ρ₀) (s - ρ) := by
  simp only [diffQuot, reflectFlux]
  by_cases h : ρ = ρ₀
  · subst h; simp
  · have h' : s - ρ - (s - ρ₀) ≠ 0 := fun heq ↦ h (by linarith)
    field_simp [sub_ne_zero.mpr h, h']
    ring

theorem diffQuot_reflectProduct (s : ℝ) (D g : ℝ → ℝ) (ρ₀ ρ : ℝ) :
    diffQuot (fun r ↦ reflectDiffusivity s D r * reflectReaction s g r) ρ₀ ρ =
      diffQuot (fun r ↦ D r * g r) (s - ρ₀) (s - ρ) := by
  simp only [diffQuot, reflectDiffusivity, reflectReaction]
  by_cases h : ρ = ρ₀
  · subst h; simp
  · have h' : s - ρ - (s - ρ₀) ≠ 0 := fun heq ↦ h (by linarith)
    field_simp [sub_ne_zero.mpr h, h']
    ring

private lemma deriv_reflectProfile (s : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    deriv (reflectProfile s φ) ξ = deriv φ (-ξ) := by
  have hr_eq : reflectProfile s φ = fun τ ↦ s - (φ ∘ Neg.neg) τ := rfl
  by_cases hd : DifferentiableAt ℝ φ (-ξ)
  · have hd' : HasDerivAt (reflectProfile s φ) (deriv φ (-ξ)) ξ := by
      have h1 : HasDerivAt (fun τ ↦ s - (φ ∘ Neg.neg) τ) (-(deriv φ (-ξ) * (-1))) ξ :=
        ((hd.hasDerivAt.comp ξ (hasDerivAt_neg ξ)).const_sub s)
      rw [hr_eq]
      exact h1.congr_deriv (by ring)
    exact hd'.deriv
  · have hnd : ¬ DifferentiableAt ℝ (reflectProfile s φ) ξ := by
      intro hdr
      have hdr' : DifferentiableAt ℝ (reflectProfile s φ) (-(-ξ)) := by
        simpa only [neg_neg] using hdr
      have hd1 : DifferentiableAt ℝ (fun τ ↦ s - ((reflectProfile s φ) ∘ Neg.neg) τ) (-ξ) :=
        ((hdr'.comp (-ξ) (hasDerivAt_neg (-ξ)).differentiableAt).const_sub s)
      have heq : (fun τ ↦ s - ((reflectProfile s φ) ∘ Neg.neg) τ) = φ := by
        ext τ; simp [reflectProfile]
      rw [heq] at hd1
      exact hd hd1
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

private lemma differentiableAt_reflectProfile_iff (s : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    DifferentiableAt ℝ (reflectProfile s φ) ξ ↔ DifferentiableAt ℝ φ (-ξ) := by
  constructor
  · intro hdr
    have hdr' : DifferentiableAt ℝ (reflectProfile s φ) (-(-ξ)) := by
      simpa only [neg_neg] using hdr
    have hd1 : DifferentiableAt ℝ (fun τ ↦ s - ((reflectProfile s φ) ∘ Neg.neg) τ) (-ξ) :=
      ((hdr'.comp (-ξ) (hasDerivAt_neg (-ξ)).differentiableAt).const_sub s)
    have heq : (fun τ ↦ s - ((reflectProfile s φ) ∘ Neg.neg) τ) = φ := by
      ext τ; simp [reflectProfile]
    rwa [heq] at hd1
  · intro hd
    exact (hd.comp ξ (hasDerivAt_neg ξ).differentiableAt).const_sub s

private lemma uIcc_subset_preimage_neg {I : Set ℝ} {x y : ℝ} :
    uIcc x y ⊆ Neg.neg ⁻¹' I ↔ uIcc (-y) (-x) ⊆ I := by
  constructor <;> intro h u hu <;>
    simpa using h (by
      simp only [mem_uIcc] at hu ⊢
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩ : -u ∈ _)

private lemma tsupport_comp_neg_subset (F : ℝ → ℝ) :
    tsupport (fun t ↦ F (-t)) ⊆ Neg.neg ⁻¹' tsupport F :=
  closure_minimal (fun _ ht ↦ subset_tsupport F ht)
    ((isClosed_tsupport F).preimage continuous_neg)

/-- Reflection invariance of distributional traveling-wave solutions on an open connected interval
`I`: `φ̄(ξ) = a₀ + b₀ - φ(-ξ)` solves the reflected equation with `(f̄, D̄, ḡ)` on `Neg.neg ⁻¹' I`
at the same speed `c` iff `φ` solves the original equation with `(f, D, g)` on `I` at speed `c`. -/
theorem isDegenerateTWSol_reflectProfile_iff {a₀ b₀ p : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    {φ : ℝ → ℝ} :
    IsDegenerateTWSol a₀ b₀ (reflectFlux (a₀ + b₀) p f) (reflectDiffusivity (a₀ + b₀) D)
        (reflectReaction (a₀ + b₀) g) c (Neg.neg ⁻¹' I) (reflectProfile (a₀ + b₀) φ) ↔
      IsDegenerateTWSol a₀ b₀ f D g c I φ := by
  let s : ℝ := a₀ + b₀
  have hmap_cont : ContinuousOn (reflectProfile s φ) (Neg.neg ⁻¹' I) ↔ ContinuousOn φ I := by
    constructor
    · intro hc
      have hc' : ContinuousOn (fun ξ ↦ s - reflectProfile s φ (-ξ)) I :=
        continuousOn_const.sub (hc.comp continuous_neg.continuousOn fun ξ hξ ↦ by
          simpa using hξ)
      refine hc'.congr fun ξ _ ↦ ?_; simp [reflectProfile]
    · intro hc
      exact continuousOn_const.sub (hc.comp continuous_neg.continuousOn fun _ h ↦ h)
  have hmap_range : (∀ ξ ∈ Neg.neg ⁻¹' I, reflectProfile s φ ξ ∈ Icc a₀ b₀) ↔
      (∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀) := by
    constructor <;> intro h ξ hξ
    · have h1 := h (-ξ) (by simpa using hξ)
      simp only [reflectProfile, neg_neg, mem_Icc, s] at h1 ⊢
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · have h1 := h (-ξ) hξ
      simp only [reflectProfile, mem_Icc, s] at h1 ⊢
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg _
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hmpr := hmp.restrict_preimage_emb hemb I
  have hpre_neg_I : Neg.neg ⁻¹' (Neg.neg ⁻¹' I) = I := by ext x; simp
  have hmpr' :
      MeasurePreserving Neg.neg (volume.restrict I) (volume.restrict (Neg.neg ⁻¹' I)) := by
    simpa only [hpre_neg_I] using hmp.restrict_preimage_emb hemb (Neg.neg ⁻¹' I)
  have hmap_ae : (∀ᵐ ξ ∂volume.restrict (Neg.neg ⁻¹' I),
        DifferentiableAt ℝ (reflectProfile s φ) ξ) ↔
      (∀ᵐ ξ ∂volume.restrict I, DifferentiableAt ℝ φ ξ) := by
    constructor
    · intro hAE
      filter_upwards [hmpr'.quasiMeasurePreserving.ae hAE] with ξ hξ
      have hξ' : DifferentiableAt ℝ (reflectProfile s φ) (-ξ) := by simpa using hξ
      have hd := (differentiableAt_reflectProfile_iff s φ (-ξ)).mp hξ'
      simpa only [neg_neg] using hd
    · intro hAE
      filter_upwards [hmpr.quasiMeasurePreserving.ae hAE] with ξ hξ
      exact (differentiableAt_reflectProfile_iff s φ ξ).mpr hξ
  have hmap_int : (∀ x y : ℝ, uIcc x y ⊆ Neg.neg ⁻¹' I →
        IntervalIntegrable (fun ξ ↦ reflectDiffusivity s D (reflectProfile s φ ξ) *
          deriv (reflectProfile s φ) ξ) volume x y) ↔
      (∀ x y : ℝ, uIcc x y ⊆ I → IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y) := by
    have heq_fn : (fun ξ ↦ reflectDiffusivity s D (reflectProfile s φ ξ) *
        deriv (reflectProfile s φ) ξ) = (fun ξ ↦ -(D (φ (-ξ)) * deriv φ (-ξ))) := by
      funext ξ
      simp only [reflectDiffusivity, reflectProfile, sub_sub_cancel, deriv_reflectProfile]
      ring
    rw [heq_fn]
    constructor
    · intro h x y hxy
      have h1 := h (-y) (-x) (uIcc_subset_preimage_neg.mpr (by simpa using hxy))
      have hneg : IntervalIntegrable (fun ξ ↦ D (φ (-ξ)) * deriv φ (-ξ)) volume (-y) (-x) := by
        convert h1.neg using 1; ext ξ; simp
      have h2 := (IntervalIntegrable.iff_comp_neg (a := -y) (b := -x)
        (h := eNorm_lt_top.ne)).mp hneg
      simpa only [neg_neg] using h2.symm
    · intro h x y hxy
      have h1 := h (-y) (-x) (uIcc_subset_preimage_neg.mp hxy)
      have h2 := (IntervalIntegrable.iff_comp_neg (a := -y) (b := -x)
        (h := eNorm_lt_top.ne)).mp h1
      convert h2.symm.neg using 1 <;> simp [neg_neg]
  have hintegral_compact_deriv : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ τ : ℝ, deriv χ τ = 0 := by
    intro χ hχ hcpt
    obtain ⟨a, b, hab_lt, -, hIoo⟩ :=
      exists_Icc_subinterval_of_tsupport isOpen_univ isConnected_univ (subset_univ _) hcpt
    have ha0 : χ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hIoo h).1.ne rfl
    have hb0 : χ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hIoo h).2.ne rfl
    have hsplit : (∫ τ : ℝ, deriv χ τ) = ∫ τ in a..b, deriv χ τ := by
      rw [intervalIntegral.integral_of_le hab_lt.le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ ?_).symm
      have hev : χ =ᶠ[𝓝 τ] 0 := notMem_tsupport_iff_eventuallyEq.mp
        fun h ↦ hτ (Ioo_subset_Ioc_self (hIoo h))
      rw [hev.deriv_eq]; simp
    rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hχ.differentiable (by simp) τ).hasDerivAt)
      ((hχ.continuous_deriv (by simp)).intervalIntegrable a b), ha0, hb0, sub_zero]
  have hI_neg_open : IsOpen (Neg.neg ⁻¹' I) := hI.preimage continuous_neg
  have hI_neg_conn : IsConnected (Neg.neg ⁻¹' I) := by
    have heq : Neg.neg ⁻¹' I = (Homeomorph.neg ℝ) '' I := by ext ξ; simp
    rw [heq]
    exact hIc.image (Homeomorph.neg ℝ) continuous_neg.continuousOn
  have h_test_side : ∀ (F_d F_f g0 : ℝ → ℝ) (c0 : ℝ) {J : Set ℝ} (hJo : IsOpen J)
      (hJc : IsConnected J) (φ0 : ℝ → ℝ) (hφc : ContinuousOn φ0 J)
      (hφr : ∀ ξ ∈ J, φ0 ξ ∈ Icc a₀ b₀)
      (hφint : ∀ x y : ℝ, uIcc x y ⊆ J →
        IntervalIntegrable (fun ξ ↦ F_d (φ0 ξ) * deriv φ0 ξ) volume x y)
      (hf0c : ContinuousOn F_f (Icc a₀ b₀)) (hg0 : ContinuousOn g0 (Icc a₀ b₀))
      (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ J),
      Integrable (fun ξ : ℝ ↦ ((F_d (φ0 ξ) * deriv φ0 ξ - F_f (φ0 ξ) + c0 * φ0 ξ) *
        deriv χ ξ - g0 (φ0 ξ) * χ ξ)) := by
    intro F_d F_f g0 c0 J hJo hJc φ0 hφc hφr hφint hf0c hg0 χ hχ hχ_cpt hχ_supp
    obtain ⟨a, b, hab_lt, hIcc, hIoo⟩ := exists_Icc_subinterval_of_tsupport hJo hJc hχ_supp hχ_cpt
    have hZ : IntervalIntegrable (fun ξ ↦ F_d (φ0 ξ) * deriv φ0 ξ) volume a b :=
      hφint a b (by rwa [uIcc_of_le hab_lt.le])
    have hfφ : ContinuousOn (fun ξ ↦ -F_f (φ0 ξ) + c0 * φ0 ξ) (Icc a b) :=
      ((hf0c.comp (hφc.mono hIcc) fun ξ hξ ↦ hφr ξ (hIcc hξ)).neg).add
        (continuousOn_const.mul (hφc.mono hIcc))
    have hχ' : ContinuousOn (deriv χ) (uIcc a b) := by
      rw [uIcc_of_le hab_lt.le]
      exact (hχ.continuous_deriv (by simp)).continuousOn
    have h1 : IntervalIntegrable
        (fun ξ ↦ (F_d (φ0 ξ) * deriv φ0 ξ - F_f (φ0 ξ) + c0 * φ0 ξ) * deriv χ ξ) volume a b :=
      ((hZ.add (hfφ.intervalIntegrable_of_Icc hab_lt.le)).mul_continuousOn hχ').congr_ae <|
        Filter.Eventually.of_forall fun ξ ↦ by dsimp only; ring
    have h2 : IntervalIntegrable (fun ξ ↦ g0 (φ0 ξ) * χ ξ) volume a b :=
      ((hg0.comp (hφc.mono hIcc) fun ξ hξ ↦ hφr ξ (hIcc hξ)).mul
        hχ.continuous.continuousOn).intervalIntegrable_of_Icc hab_lt.le
    have hIon : IntegrableOn (fun ξ ↦ (F_d (φ0 ξ) * deriv φ0 ξ - F_f (φ0 ξ) + c0 * φ0 ξ) *
        deriv χ ξ - g0 (φ0 ξ) * χ ξ) (Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_lt.le).mp (h1.sub h2)
    have hInd : Integrable (Set.indicator (Ioc a b) fun ξ ↦
        (F_d (φ0 ξ) * deriv φ0 ξ - F_f (φ0 ξ) + c0 * φ0 ξ) * deriv χ ξ - g0 (φ0 ξ) * χ ξ) :=
      hIon.integrable_indicator measurableSet_Ioc
    refine hInd.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Ioc a b
    · simp [Set.indicator_of_mem hξ]
    · have hnot : ξ ∉ tsupport χ := fun h ↦ hξ (Ioo_subset_Ioc_self (hIoo h))
      have hχ0 : χ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hev : χ =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hχ'0 : deriv χ ξ = 0 := by rw [hev.deriv_eq]; simp
      simp [Set.indicator_of_notMem hξ, hχ0, hχ'0]
  have hfl_cont : ContinuousOn (reflectFlux s p f) (Icc a₀ b₀) :=
    continuousOn_const.sub
      (hfc.comp (Continuous.continuousOn (by fun_prop : Continuous fun t ↦ s - t))
        fun ρ hρ ↦ ⟨by linarith [hρ.2], by linarith [hρ.1]⟩)
  have hgr_cont : ContinuousOn (reflectReaction s g) (Icc a₀ b₀) :=
    hg.comp (Continuous.continuousOn (by fun_prop : Continuous fun t ↦ s - t))
      fun ρ hρ ↦ ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  constructor
  · rintro ⟨hc, hr, hae, hint, hw⟩
    refine ⟨hmap_cont.mp hc, hmap_range.mp hr, hmap_ae.mp hae, hmap_int.mp hint, ?_⟩
    intro ψ hψ hcpt hsupp
    let χ : ℝ → ℝ := fun t ↦ ψ (-t)
    have hχ : ContDiff ℝ ∞ χ := hψ.comp contDiff_neg
    have hχ_cpt : HasCompactSupport χ := hcpt.comp_homeomorph (Homeomorph.neg ℝ)
    have hχ_supp : tsupport χ ⊆ Neg.neg ⁻¹' I :=
      (tsupport_comp_neg_subset ψ).trans (preimage_mono hsupp)
    have hderiv_χ : ∀ t, deriv χ t = -deriv ψ (-t) := fun t ↦ by
      have hd : HasDerivAt (ψ ∘ Neg.neg) (-deriv ψ (-t)) t :=
        ((hψ.differentiable (by simp) (-t)).hasDerivAt.comp t
          (hasDerivAt_neg t)).congr_deriv (by ring)
      exact hd.deriv
    have h_const_zero : (∫ t : ℝ, (f p - c * s) * deriv ψ (-t)) = 0 := by
      rw [MeasureTheory.integral_const_mul]
      have hch := hmp.integral_comp hemb (fun τ ↦ deriv ψ τ)
      change (f p - c * s) * (∫ t : ℝ, deriv ψ (-t)) = 0
      rw [hch, hintegral_compact_deriv ψ hψ hcpt, mul_zero]
    have h_eq : (fun t : ℝ ↦ ((reflectDiffusivity s D (reflectProfile s φ t) *
        deriv (reflectProfile s φ) t - reflectFlux s p f (reflectProfile s φ t) +
        c * reflectProfile s φ t) * deriv χ t -
        reflectReaction s g (reflectProfile s φ t) * χ t)) =
        (fun t : ℝ ↦ ((D (φ (-t)) * deriv φ (-t) - f (φ (-t)) + c * φ (-t)) *
          deriv ψ (-t) - g (φ (-t)) * ψ (-t)) + (f p - c * s) * deriv ψ (-t)) := by
      funext t
      simp only [reflectDiffusivity, reflectProfile, reflectFlux, reflectReaction,
        deriv_reflectProfile, hderiv_χ, sub_sub_cancel, χ]
      ring
    have hI1 : Integrable (fun τ : ℝ ↦ ((D (φ τ) * deriv φ τ - f (φ τ) + c * φ τ) *
        deriv ψ τ - g (φ τ) * ψ τ)) :=
      h_test_side D f g c hI hIc φ (hmap_cont.mp hc) (hmap_range.mp hr) (hmap_int.mp hint)
        hfc hg ψ hψ hcpt hsupp
    have hI1_neg : Integrable (fun t : ℝ ↦ ((D (φ (-t)) * deriv φ (-t) - f (φ (-t)) +
        c * φ (-t)) * deriv ψ (-t) - g (φ (-t)) * ψ (-t))) :=
      hmp.integrable_comp_of_integrable hI1
    have hI2 : Integrable (fun t : ℝ ↦ (f p - c * s) * deriv ψ (-t)) :=
      (continuous_const.mul ((hψ.continuous_deriv (by simp)).comp
        continuous_neg)).integrable_of_hasCompactSupport
        ((hcpt.deriv.comp_homeomorph (Homeomorph.neg ℝ)).mul_left)
    have hsum := hw χ hχ hχ_cpt hχ_supp
    rw [h_eq, integral_add hI1_neg hI2, h_const_zero, add_zero] at hsum
    rwa [hmp.integral_comp hemb (fun τ ↦ ((D (φ τ) * deriv φ τ - f (φ τ) + c * φ τ) *
      deriv ψ τ - g (φ τ) * ψ τ))] at hsum
  · rintro ⟨hc, hr, hae, hint, hw⟩
    refine ⟨hmap_cont.mpr hc, hmap_range.mpr hr, hmap_ae.mpr hae, hmap_int.mpr hint, ?_⟩
    intro ψ hψ hcpt hsupp
    let χ : ℝ → ℝ := fun t ↦ ψ (-t)
    have hχ : ContDiff ℝ ∞ χ := hψ.comp contDiff_neg
    have hχ_cpt : HasCompactSupport χ := hcpt.comp_homeomorph (Homeomorph.neg ℝ)
    have hχ_supp : tsupport χ ⊆ I := fun t ht ↦ by
      have ht' := hsupp (tsupport_comp_neg_subset ψ ht)
      simpa only [mem_preimage, neg_neg] using ht'
    have hderiv_psi : ∀ t, deriv ψ t = -deriv χ (-t) := fun t ↦ by
      have hψ_eq : ψ = fun τ ↦ (χ ∘ Neg.neg) τ := by ext τ; simp [χ]
      have hd : HasDerivAt (χ ∘ Neg.neg) (-deriv χ (-t)) t :=
        ((hχ.differentiable (by simp) (-t)).hasDerivAt.comp t
          (hasDerivAt_neg t)).congr_deriv (by ring)
      conv_lhs => rw [hψ_eq]
      exact hd.deriv
    have h_const_zero : (∫ t : ℝ, (f p - c * s) * deriv χ (-t)) = 0 := by
      rw [MeasureTheory.integral_const_mul]
      have hch := hmp.integral_comp hemb (fun τ ↦ deriv χ τ)
      change (f p - c * s) * (∫ t : ℝ, deriv χ (-t)) = 0
      rw [hch, hintegral_compact_deriv χ hχ hχ_cpt, mul_zero]
    have h_eq : (fun t : ℝ ↦ ((reflectDiffusivity s D (reflectProfile s φ t) *
        deriv (reflectProfile s φ) t - reflectFlux s p f (reflectProfile s φ t) +
        c * reflectProfile s φ t) * deriv ψ t -
        reflectReaction s g (reflectProfile s φ t) * ψ t)) =
        (fun t : ℝ ↦ ((D (φ (-t)) * deriv φ (-t) - f (φ (-t)) + c * φ (-t)) *
          deriv χ (-t) - g (φ (-t)) * χ (-t)) + (f p - c * s) * deriv χ (-t)) := by
      funext t
      simp only [reflectDiffusivity, reflectProfile, reflectFlux, reflectReaction,
        deriv_reflectProfile, hderiv_psi, sub_sub_cancel, χ, neg_neg]
      ring
    have hI1 : Integrable (fun τ : ℝ ↦ ((D (φ τ) * deriv φ τ - f (φ τ) + c * φ τ) *
        deriv χ τ - g (φ τ) * χ τ)) :=
      h_test_side D f g c hI hIc φ hc hr hint hfc hg χ hχ hχ_cpt hχ_supp
    have hI1_neg : Integrable (fun t : ℝ ↦ ((D (φ (-t)) * deriv φ (-t) - f (φ (-t)) +
        c * φ (-t)) * deriv χ (-t) - g (φ (-t)) * χ (-t))) :=
      hmp.integrable_comp_of_integrable hI1
    have hI2 : Integrable (fun t : ℝ ↦ (f p - c * s) * deriv χ (-t)) :=
      (continuous_const.mul ((hχ.continuous_deriv (by simp)).comp
        continuous_neg)).integrable_of_hasCompactSupport
        ((hχ_cpt.deriv.comp_homeomorph (Homeomorph.neg ℝ)).mul_left)
    rw [h_eq, integral_add hI1_neg hI2, h_const_zero, add_zero]
    rw [hmp.integral_comp hemb (fun τ ↦ ((D (φ τ) * deriv φ τ - f (φ τ) + c * φ τ) *
      deriv χ τ - g (φ τ) * χ τ))]
    exact hw χ hχ hχ_cpt hχ_supp

private lemma kirchhoffFlux_reflectDiffusivity_sub {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc a₀ b₀)) {u v : ℝ} (hu : u ∈ Icc a₀ b₀) (hv : v ∈ Icc a₀ b₀) :
    kirchhoffFlux a₀ b₀ hab (reflectDiffusivity (a₀ + b₀) D) (a₀ + b₀ - v) -
        kirchhoffFlux a₀ b₀ hab (reflectDiffusivity (a₀ + b₀) D) (a₀ + b₀ - u) =
      kirchhoffFlux a₀ b₀ hab D v - kirchhoffFlux a₀ b₀ hab D u := by
  let s : ℝ := a₀ + b₀
  have hDr : ContinuousOn (reflectDiffusivity s D) (Icc a₀ b₀) :=
    (hD.comp (Continuous.continuousOn (by fun_prop : Continuous fun t ↦ s - t))
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg
  have hcr : Continuous (clampedDiffusivity a₀ b₀ hab (reflectDiffusivity s D)) :=
    continuous_clampedDiffusivity hab hDr
  have hc : Continuous (clampedDiffusivity a₀ b₀ hab D) := continuous_clampedDiffusivity hab hD
  have hsub1 : kirchhoffFlux a₀ b₀ hab (reflectDiffusivity s D) (s - v) -
      kirchhoffFlux a₀ b₀ hab (reflectDiffusivity s D) (s - u) =
      ∫ t in (s - u)..(s - v), clampedDiffusivity a₀ b₀ hab (reflectDiffusivity s D) t := by
    simp only [kirchhoffFlux]
    exact intervalIntegral.integral_interval_sub_left
      (hcr.intervalIntegrable _ _) (hcr.intervalIntegrable _ _)
  have hsub2 : kirchhoffFlux a₀ b₀ hab D v - kirchhoffFlux a₀ b₀ hab D u =
      ∫ t in u..v, clampedDiffusivity a₀ b₀ hab D t := by
    simp only [kirchhoffFlux]
    exact intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have hu' : s - u ∈ Icc a₀ b₀ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hv' : s - v ∈ Icc a₀ b₀ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hcl : EqOn (clampedDiffusivity a₀ b₀ hab (reflectDiffusivity s D))
      (fun t ↦ -clampedDiffusivity a₀ b₀ hab D (s - t)) (uIcc (s - u) (s - v)) := by
    intro t ht
    have ht_mem : t ∈ Icc a₀ b₀ := convex_Icc a₀ b₀ |>.ordConnected.uIcc_subset hu' hv' ht
    have hst_mem : s - t ∈ Icc a₀ b₀ := ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
    simp only [clampedDiffusivity_of_mem hab _ ht_mem, clampedDiffusivity_of_mem hab _ hst_mem,
      reflectDiffusivity]
  rw [hsub1, hsub2, intervalIntegral.integral_congr hcl, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (f := clampedDiffusivity a₀ b₀ hab D) s,
    show s - (s - v) = v by ring, show s - (s - u) = u by ring,
    intervalIntegral.integral_symm v u]

/-- Reflection invariance of Kirchhoff traveling-wave solutions on an open connected interval `I`:
`φ̄(ξ) = a₀ + b₀ - φ(-ξ)` is a Kirchhoff solution for `(f̄, D̄, ḡ)` on `Neg.neg ⁻¹' I` iff `φ`
is a Kirchhoff solution for `(f, D, g)` on `I`. -/
theorem isKirchhoffTWSol_reflectProfile_iff {a₀ b₀ p : ℝ} (hab : a₀ ≤ b₀)
    {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hD : ContinuousOn D (Icc a₀ b₀))
    (hg : ContinuousOn g (Icc a₀ b₀)) {φ : ℝ → ℝ} :
    IsKirchhoffTWSol a₀ b₀ hab (reflectFlux (a₀ + b₀) p f) (reflectDiffusivity (a₀ + b₀) D)
        (reflectReaction (a₀ + b₀) g) c (Neg.neg ⁻¹' I) (reflectProfile (a₀ + b₀) φ) ↔
      IsKirchhoffTWSol a₀ b₀ hab f D g c I φ := by
  let s : ℝ := a₀ + b₀
  have hdeg := isDegenerateTWSol_reflectProfile_iff (p := p) (f := f) (D := D) (g := g)
    (c := c) hI hIc hfc hg (φ := φ)
  have hint_eq : ∀ x y : ℝ,
      (∫ ξ in x..y, reflectDiffusivity s D (reflectProfile s φ ξ) *
        deriv (reflectProfile s φ) ξ) =
      ∫ τ in (-x)..(-y), D (φ τ) * deriv φ τ := by
    intro x y
    have heq_fn : (fun ξ ↦ reflectDiffusivity s D (reflectProfile s φ ξ) *
        deriv (reflectProfile s φ) ξ) = (fun ξ ↦ -(D (φ (-ξ)) * deriv φ (-ξ))) := by
      funext ξ
      simp only [reflectDiffusivity, reflectProfile, sub_sub_cancel, deriv_reflectProfile]
      ring
    rw [heq_fn, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg (f := fun τ ↦ D (φ τ) * deriv φ τ),
      intervalIntegral.integral_symm (-y) (-x)]
  constructor
  · rintro ⟨hw, hfl⟩
    refine ⟨hdeg.mp hw, fun x y hxy ↦ ?_⟩
    have hxy_neg : uIcc (-y) (-x) ⊆ Neg.neg ⁻¹' I :=
      uIcc_subset_preimage_neg.mpr (by simpa using hxy)
    have h1 := hfl (-y) (-x) hxy_neg
    have h_ux : φ x ∈ Icc a₀ b₀ := ((hdeg.mp hw).2.1 x (hxy left_mem_uIcc))
    have h_uy : φ y ∈ Icc a₀ b₀ := ((hdeg.mp hw).2.1 y (hxy right_mem_uIcc))
    have hlhs := kirchhoffFlux_reflectDiffusivity_sub hab hD h_uy h_ux
    have h1' : kirchhoffFlux a₀ b₀ hab (reflectDiffusivity s D) (s - φ x) -
        kirchhoffFlux a₀ b₀ hab (reflectDiffusivity s D) (s - φ y) =
        ∫ ξ in (-y)..(-x), reflectDiffusivity s D (reflectProfile s φ ξ) *
          deriv (reflectProfile s φ) ξ := by
      simpa only [reflectProfile, neg_neg] using h1
    rw [hlhs, hint_eq (-y) (-x)] at h1'
    simp only [neg_neg] at h1'
    rw [← neg_sub (kirchhoffFlux a₀ b₀ hab D (φ x)) (kirchhoffFlux a₀ b₀ hab D (φ y)),
      h1', intervalIntegral.integral_symm x y, neg_neg]
  · rintro ⟨hw, hfl⟩
    refine ⟨hdeg.mpr hw, fun x y hxy ↦ ?_⟩
    have hxy_pos : uIcc (-y) (-x) ⊆ I := uIcc_subset_preimage_neg.mp hxy
    have h1 := hfl (-y) (-x) hxy_pos
    have h_ux : φ (-x) ∈ Icc a₀ b₀ := hw.2.1 (-x) (hxy_pos right_mem_uIcc)
    have h_uy : φ (-y) ∈ Icc a₀ b₀ := hw.2.1 (-y) (hxy_pos left_mem_uIcc)
    have hlhs := kirchhoffFlux_reflectDiffusivity_sub hab hD h_ux h_uy
    have hrhs : (∫ ξ in x..y, reflectDiffusivity s D (reflectProfile s φ ξ) *
        deriv (reflectProfile s φ) ξ) = -(∫ ξ in (-y)..(-x), D (φ ξ) * deriv φ ξ) := by
      rw [hint_eq x y, intervalIntegral.integral_symm (-y) (-x)]
    rw [hrhs]
    simpa only [reflectProfile] using
      by rw [hlhs, ← neg_sub (kirchhoffFlux a₀ b₀ hab D (φ (-x)))
          (kirchhoffFlux a₀ b₀ hab D (φ (-y))), h1]

/-- Reflection invariance of classical traveling-wave solutions on an open set `I`: `φ̄(ξ) = a₀ +
b₀ - φ(-ξ)` is classical for `(h̄, D̄, ḡ)` on `Neg.neg ⁻¹' I` iff `φ` is classical for
`(h, D, g)` on `I`. -/
theorem isClassicalTWOn_reflectProfile_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} :
    IsClassicalTWOn a₀ b₀ (reflectReaction (a₀ + b₀) h) (reflectDiffusivity (a₀ + b₀) D)
        (reflectReaction (a₀ + b₀) g) c (Neg.neg ⁻¹' I) (reflectProfile (a₀ + b₀) φ) ↔
      IsClassicalTWOn a₀ b₀ h D g c I φ := by
  let s : ℝ := a₀ + b₀
  have hmap_range : (∀ ξ ∈ Neg.neg ⁻¹' I, reflectProfile s φ ξ ∈ Icc a₀ b₀) ↔
      (∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀) := by
    constructor <;> intro h' ξ hξ
    · have h1 := h' (-ξ) (by simpa using hξ)
      simp only [reflectProfile, neg_neg, mem_Icc, s] at h1 ⊢
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · have h1 := h' (-ξ) hξ
      simp only [reflectProfile, mem_Icc, s] at h1 ⊢
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hmap_diff : (∀ ξ ∈ Neg.neg ⁻¹' I, DifferentiableAt ℝ (reflectProfile s φ) ξ) ↔
      (∀ ξ ∈ I, DifferentiableAt ℝ φ ξ) := by
    constructor
    · intro h' ξ hξ
      have h1 : DifferentiableAt ℝ (reflectProfile s φ) (-ξ) := h' (-ξ) (by simpa using hξ)
      have h2 := (differentiableAt_reflectProfile_iff s φ (-ξ)).mp h1
      simpa only [neg_neg] using h2
    · intro h' ξ hξ
      exact (differentiableAt_reflectProfile_iff s φ ξ).mpr (h' (-ξ) hξ)
  have hZ_eq : (fun τ ↦ reflectDiffusivity s D (reflectProfile s φ τ) *
      deriv (reflectProfile s φ) τ) = fun τ ↦ -(D (φ (-τ)) * deriv φ (-τ)) := by
    funext τ
    simp only [reflectDiffusivity, reflectProfile, sub_sub_cancel, deriv_reflectProfile]
    ring
  have hmap_neg : ∀ {u v : ℝ},
      MapsTo (fun τ : ℝ ↦ (-1 : ℝ) * τ + 0) (uIcc u v) (uIcc (-v) (-u)) := by
    intro u v τ hτ
    simp only [neg_one_mul, add_zero, mem_uIcc] at hτ ⊢
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hAC_neg_iff : ∀ {F : ℝ → ℝ} {x y : ℝ},
      AbsolutelyContinuousOnInterval (fun τ ↦ F (-τ)) x y ↔
        AbsolutelyContinuousOnInterval F (-y) (-x) := by
    intro F x y
    constructor <;> intro hAC
    · have h1 := hAC.comp_affine (-1) 0 (by simpa only [neg_neg] using hmap_neg (u := -y) (v := -x))
      exact h1.congr fun τ _ ↦ by simp
    · have h1 := hAC.comp_affine (-1) 0 (hmap_neg (u := x) (v := y))
      exact h1.congr fun τ _ ↦ by simp
  have hmap_AC : (∀ x y : ℝ, x ≤ y → Icc x y ⊆ Neg.neg ⁻¹' I →
        AbsolutelyContinuousOnInterval (fun τ ↦ reflectDiffusivity s D (reflectProfile s φ τ) *
          deriv (reflectProfile s φ) τ) x y) ↔
      (∀ x y : ℝ, x ≤ y → Icc x y ⊆ I →
        AbsolutelyContinuousOnInterval (fun τ ↦ D (φ τ) * deriv φ τ) x y) := by
    let Z : ℝ → ℝ := fun τ ↦ D (φ τ) * deriv φ τ
    have hZ_neg : ∀ x y : ℝ, AbsolutelyContinuousOnInterval
        (fun τ ↦ reflectDiffusivity s D (reflectProfile s φ τ) *
          deriv (reflectProfile s φ) τ) x y ↔
        AbsolutelyContinuousOnInterval Z (-y) (-x) := by
      intro x y
      have h1 : AbsolutelyContinuousOnInterval (fun τ ↦ -(Z (-τ))) x y ↔
          AbsolutelyContinuousOnInterval (fun τ ↦ Z (-τ)) x y :=
        ⟨fun h ↦ by convert h.neg using 1; funext τ; simp, fun h ↦ h.neg⟩
      rw [hZ_eq]
      exact h1.trans (hAC_neg_iff (F := Z))
    constructor
    · intro h x y hxy hsub
      have hsub' : Icc (-y) (-x) ⊆ Neg.neg ⁻¹' I := fun τ hτ ↦
        hsub ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simpa only [neg_neg] using (hZ_neg (-y) (-x)).mp (h (-y) (-x) (by linarith) hsub')
    · intro h x y hxy hsub
      have hsub' : Icc (-y) (-x) ⊆ I := fun τ hτ ↦ by
        have hmem := hsub (show -τ ∈ Icc x y from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        simpa only [mem_preimage, neg_neg] using hmem
      exact (hZ_neg x y).mpr (h (-y) (-x) (by linarith) hsub')
  have hderiv_pt : ∀ ξ : ℝ,
      HasDerivAt (fun τ ↦ reflectDiffusivity s D (reflectProfile s φ τ) *
          deriv (reflectProfile s φ) τ)
        (-((c - reflectReaction s h (reflectProfile s φ ξ)) *
          deriv (reflectProfile s φ) ξ + reflectReaction s g (reflectProfile s φ ξ))) ξ ↔
      HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ)
        (-((c - h (φ (-ξ))) * deriv φ (-ξ) + g (φ (-ξ)))) (-ξ) := by
    intro ξ
    rw [hZ_eq]
    have hrhs : -((c - reflectReaction s h (reflectProfile s φ ξ)) *
          deriv (reflectProfile s φ) ξ + reflectReaction s g (reflectProfile s φ ξ)) =
        -((c - h (φ (-ξ))) * deriv φ (-ξ) + g (φ (-ξ))) := by
      simp only [reflectReaction, reflectProfile, sub_sub_cancel, deriv_reflectProfile]
    rw [hrhs]
    constructor
    · intro hd
      have hd' : HasDerivAt (fun τ ↦ -(D (φ (-τ)) * deriv φ (-τ)))
          (-((c - h (φ (-ξ))) * deriv φ (-ξ) + g (φ (-ξ)))) (-(-ξ)) := by
        simpa only [neg_neg] using hd
      have hfn_eq : (fun τ ↦ -((fun t ↦ -(D (φ (-t)) * deriv φ (-t))) (-τ))) =
          fun τ ↦ D (φ τ) * deriv φ τ := by ext τ; simp
      have h1 : HasDerivAt (fun τ ↦ -((fun t ↦ -(D (φ (-t)) * deriv φ (-t))) (-τ)))
          (-((c - h (φ (-ξ))) * deriv φ (-ξ) + g (φ (-ξ)))) (-ξ) :=
        ((hd'.comp (-ξ) (hasDerivAt_neg (-ξ))).neg).congr_deriv (by ring)
      rwa [hfn_eq] at h1
    · intro hd
      have h1 : HasDerivAt (fun τ ↦ -(D (φ (-τ)) * deriv φ (-τ)))
          (-((c - h (φ (-ξ))) * deriv φ (-ξ) + g (φ (-ξ)))) ξ :=
        ((hd.comp ξ (hasDerivAt_neg ξ)).neg).congr_deriv (by ring)
      exact h1
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg _
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hmpr := hmp.restrict_preimage_emb hemb I
  have hmpr' :
      MeasurePreserving Neg.neg (volume.restrict I) (volume.restrict (Neg.neg ⁻¹' I)) := by
    simpa only [show Neg.neg ⁻¹' (Neg.neg ⁻¹' I) = I by ext; simp] using
      hmp.restrict_preimage_emb hemb (Neg.neg ⁻¹' I)
  have hmap_ae : (∀ᵐ ξ ∂volume.restrict (Neg.neg ⁻¹' I),
        HasDerivAt (fun τ ↦ reflectDiffusivity s D (reflectProfile s φ τ) *
            deriv (reflectProfile s φ) τ)
          (-((c - reflectReaction s h (reflectProfile s φ ξ)) *
            deriv (reflectProfile s φ) ξ + reflectReaction s g (reflectProfile s φ ξ))) ξ) ↔
      (∀ᵐ ξ ∂volume.restrict I,
        HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ)
          (-((c - h (φ ξ)) * deriv φ ξ + g (φ ξ))) ξ) := by
    constructor <;> intro hAE
    · filter_upwards [hmpr'.quasiMeasurePreserving.ae hAE] with ξ hξ
      simpa only [neg_neg] using (hderiv_pt (-ξ)).mp (by simpa using hξ)
    · filter_upwards [hmpr.quasiMeasurePreserving.ae hAE] with ξ hξ
      exact (hderiv_pt ξ).mpr hξ
  exact and_congr hmap_range (and_congr hmap_diff (and_congr hmap_AC hmap_ae))

private lemma preimage_neg_Ioo (a b : ℝ) : Neg.neg ⁻¹' Ioo a b = Ioo (-b) (-a) := by
  ext τ; simp only [mem_preimage, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma Ioo_subset_preimage_neg_iff (I : Set ℝ) (ξ δ : ℝ) :
    Ioo (-ξ - δ) (-ξ + δ) ⊆ Neg.neg ⁻¹' I ↔ Ioo (ξ - δ) (ξ + δ) ⊆ I := by
  constructor <;> intro hsub τ hτ
  · have hm := hsub
      (show -τ ∈ Ioo (-ξ - δ) (-ξ + δ) from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    simpa only [mem_preimage, neg_neg] using hm
  · exact hsub ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

/-- Reflection invariance of classicality at level `ℓ`: `φ̄` is classical at `a₀ + b₀ - ℓ` on
`Neg.neg ⁻¹' I` iff `φ` is classical at `ℓ` on `I`. -/
theorem isClassicalAt_reflectProfile_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ℓ : ℝ} :
    IsClassicalAt a₀ b₀ (reflectReaction (a₀ + b₀) h) (reflectDiffusivity (a₀ + b₀) D)
        (reflectReaction (a₀ + b₀) g) c (Neg.neg ⁻¹' I) (reflectProfile (a₀ + b₀) φ)
        (a₀ + b₀ - ℓ) ↔
      IsClassicalAt a₀ b₀ h D g c I φ ℓ := by
  constructor
  · rintro ⟨ξr, hξr, hval, δ, hδ, hsub, hcl⟩
    refine ⟨-ξr, hξr, ?_, δ, hδ, ?_, ?_⟩
    · simp only [reflectProfile] at hval; linarith
    · intro τ hτ
      have hm := hsub
        (show -τ ∈ Ioo (ξr - δ) (ξr + δ) from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      simpa only [mem_preimage, neg_neg] using hm
    · rw [show Ioo (ξr - δ) (ξr + δ) = Neg.neg ⁻¹' Ioo (-ξr - δ) (-ξr + δ) from by
        rw [preimage_neg_Ioo]; ring_nf] at hcl
      exact isClassicalTWOn_reflectProfile_iff.mp hcl
  · rintro ⟨ξ, hξ, hval, δ, hδ, hsub, hcl⟩
    refine ⟨-ξ, by simpa using hξ, ?_, δ, hδ, (Ioo_subset_preimage_neg_iff I ξ δ).mpr hsub, ?_⟩
    · simp only [reflectProfile, neg_neg, hval]
    · rw [show Ioo (-ξ - δ) (-ξ + δ) = Neg.neg ⁻¹' Ioo (ξ - δ) (ξ + δ) from by
        rw [preimage_neg_Ioo]; ring_nf]
      exact isClassicalTWOn_reflectProfile_iff.mpr hcl

/-- Reflection invariance of sharpness at level `ℓ`: `φ̄` is sharp at `a₀ + b₀ - ℓ` on
`Neg.neg ⁻¹' I` iff `φ` is sharp at `ℓ` on `I`. -/
theorem isSharpAt_reflectProfile_iff {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ℓ : ℝ} :
    IsSharpAt a₀ b₀ (reflectReaction (a₀ + b₀) h) (reflectDiffusivity (a₀ + b₀) D)
        (reflectReaction (a₀ + b₀) g) c (Neg.neg ⁻¹' I) (reflectProfile (a₀ + b₀) φ)
        (a₀ + b₀ - ℓ) ↔
      IsSharpAt a₀ b₀ h D g c I φ ℓ := by
  let s : ℝ := a₀ + b₀
  constructor
  · rintro ⟨ξr, hξr, hval, hnd, δ, hδ, hsub, hcL, hcR⟩
    refine ⟨-ξr, hξr, ?_, ?_, δ, hδ, ?_, ?_, ?_⟩
    · simp only [reflectProfile] at hval; linarith
    · rwa [← differentiableAt_reflectProfile_iff s φ ξr]
    · intro τ hτ
      have hm := hsub
        (show -τ ∈ Ioo (ξr - δ) (ξr + δ) from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      simpa only [mem_preimage, neg_neg] using hm
    · rw [show Ioo ξr (ξr + δ) = Neg.neg ⁻¹' Ioo (-ξr - δ) (-ξr) from by
        rw [preimage_neg_Ioo]; ring_nf] at hcR
      exact isClassicalTWOn_reflectProfile_iff.mp hcR
    · rw [show Ioo (ξr - δ) ξr = Neg.neg ⁻¹' Ioo (-ξr) (-ξr + δ) from by
        rw [preimage_neg_Ioo]; ring_nf] at hcL
      exact isClassicalTWOn_reflectProfile_iff.mp hcL
  · rintro ⟨ξ, hξ, hval, hnd, δ, hδ, hsub, hcL, hcR⟩
    refine ⟨-ξ, by simpa using hξ, ?_, ?_, δ, hδ,
      (Ioo_subset_preimage_neg_iff I ξ δ).mpr hsub, ?_, ?_⟩
    · simp only [reflectProfile, neg_neg, hval]
    · rwa [differentiableAt_reflectProfile_iff s φ (-ξ), neg_neg]
    · rw [show Ioo (-ξ - δ) (-ξ) = Neg.neg ⁻¹' Ioo ξ (ξ + δ) from by
        rw [preimage_neg_Ioo]; ring_nf]
      exact isClassicalTWOn_reflectProfile_iff.mpr hcR
    · rw [show Ioo (-ξ) (-ξ + δ) = Neg.neg ⁻¹' Ioo (ξ - δ) ξ from by
        rw [preimage_neg_Ioo]; ring_nf]
      exact isClassicalTWOn_reflectProfile_iff.mpr hcL

end Reflection

end ODE

end
