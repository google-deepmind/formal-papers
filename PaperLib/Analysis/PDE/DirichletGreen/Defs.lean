/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.PDE.GreenFunction.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Dirichlet Green Kernels

This module defines canonical predicates for Dirichlet Green kernels
(`PDE.IsDirichletGreenKernel`) and Dini-regular Dirichlet Green kernels
(`PDE.IsDiniDirichletGreenKernel`) of second-order divergence-form elliptic operators
`L u = -div (a ∇ u)` on open domains `Ω ⊆ EuclideanSpace ℝ (Fin m)` (`m ≥ 3`), and establishes
basic weak-gradient identities and sharpness obstructions under standard Lean axioms.

## Main declarations

* `PDE.IsDirichletGreenKernel`: measurable, off-diagonally nonnegative Green kernel
  satisfying weak gradient reproducing `a(φ, G(x, ·)) = φ(x)`, two-sided Newtonian singularity
  bounds `K₂ ‖x - y‖^(2 - m) ≤ G x y ≤ K₁ ‖x - y‖^(2 - m)`, and `H¹₀(Ω)` Dirichlet forcing
  representation.
* `PDE.IsDiniDirichletGreenKernel`: Dini-regular refinement adding off-diagonal `C¹`
  regularity, joint continuity of `∇_y G` and `D_x ∇_y G`, gradient bounds `C₁ ‖x - y‖^(1 - m)`,
  and the mixed derivative bound `C₂ ‖x - y‖^(-m)`.
* `PDE.IsDiniDirichletGreenKernel.hasWeakFDerivOn_gradient`,
  `PDE.IsDiniDirichletGreenKernel.reproducing`: identification of the weak gradient with
  the classical gradient `∇ (G x)` and classical reproducing formula.
* `PDE.not_exists_isDirichletGreenKernel_zero`: sharpness obstruction showing the zero
  operator `a = 0` on a nonempty open set admits no Dirichlet Green kernel.
* `PDE.not_isDirichletGreenKernel_ballGreenKernel_two`: dimension-`2` obstruction showing
  `TauCeti.ballGreenKernel 2` fails to be a Dirichlet Green kernel.

## References

* Grigori Rozenblum, Nikolai Shirokov, *Approximation of functions on a compact set by solutions
  of elliptic equations. Quantitative results*, arXiv:2307.11219 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### Dirichlet Green Kernel Predicates -/

section Definitions

/-- A measurable kernel `G : ℝ^m × ℝ^m → ℝ` is a **Dirichlet Green kernel** for the divergence-form
operator `-div (a ∇ ·)` on an open set `Ω ⊆ ℝ^m` with constants `K₁, K₂ > 0` if `G` is
nonnegative off the diagonal on `Ω × Ω`, locally integrable in `y`, weakly differentiable in `y`
with weak reproducing identity `∫_Ω B_{a(y)}(gradY x y, ∇ φ y) = φ x`, satisfies the two-sided
Newtonian bounds `G(x, y) ≤ K₁ ‖x - y‖^(2 - m)` on `Ω × Ω` and
`K₂ ‖x - y‖^(2 - m) ≤ G(x, y)` whenever `‖x - y‖ < dist(x, ∂Ω) / 2`, and represents the
`H¹₀(Ω)` Dirichlet solution of `-div (a ∇ u) = ψ` for every test function `ψ ∈ C_c^∞(Ω)`. -/
def IsDirichletGreenKernel {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (K₁ K₂ : ℝ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  0 < K₁ ∧ 0 < K₂ ∧
    Measurable (Function.uncurry G) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y → 0 ≤ G x y) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      LocallyIntegrableOn (G x) (Ω : Set (EuclideanSpace ℝ (Fin m))) volume) ∧
    (∃ gradY : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
        HasWeakFDerivOn volume Ω (G x) (fun y ↦ innerSL ℝ (gradY x y)) ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
            matrixBilinearForm (a y) (gradY x y) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y) =
            φ x) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
        G x y ≤ K₁ * ‖x - y‖ ^ (2 - (m : ℝ))) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
        ‖x - y‖ < Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))) / 2 →
          K₂ * ‖x - y‖ ^ (2 - (m : ℝ)) ≤ G x y) ∧
    (∀ ψ : 𝓓(Ω, ℝ), ∃ u : W1p0 volume Ω 2,
      IsWeakSolutionDirichlet a 0 0 (testFunctionLp 2 ψ) u ∧
      (W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
          fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), G x y * ψ y))

/-- Definitional unfolding equality for `PDE.IsDirichletGreenKernel`. -/
theorem isDirichletGreenKernel_def {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (K₁ K₂ : ℝ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsDirichletGreenKernel Ω a K₁ K₂ G =
      (0 < K₁ ∧ 0 < K₂ ∧
        Measurable (Function.uncurry G) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y → 0 ≤ G x y) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          LocallyIntegrableOn (G x) (Ω : Set (EuclideanSpace ℝ (Fin m))) volume) ∧
        (∃ gradY :
            EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
            HasWeakFDerivOn volume Ω (G x) (fun y ↦ innerSL ℝ (gradY x y)) ∧
            ∀ φ : 𝓓(Ω, ℝ),
              ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
                matrixBilinearForm (a y) (gradY x y) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y) =
                φ x) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            G x y ≤ K₁ * ‖x - y‖ ^ (2 - (m : ℝ))) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            ‖x - y‖ < Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))) / 2 →
              K₂ * ‖x - y‖ ^ (2 - (m : ℝ)) ≤ G x y) ∧
        (∀ ψ : 𝓓(Ω, ℝ), ∃ u : W1p0 volume Ω 2,
          IsWeakSolutionDirichlet a 0 0 (testFunctionLp 2 ψ) u ∧
          (W1p.value (u : W1p volume Ω 2)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
              fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), G x y * ψ y))) :=
  rfl

/-- Characterization of `PDE.IsDirichletGreenKernel`. -/
@[simp, grind =]
theorem isDirichletGreenKernel_iff {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {K₁ K₂ : ℝ} {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} :
    IsDirichletGreenKernel Ω a K₁ K₂ G ↔
      0 < K₁ ∧ 0 < K₂ ∧
        Measurable (Function.uncurry G) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y → 0 ≤ G x y) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          LocallyIntegrableOn (G x) (Ω : Set (EuclideanSpace ℝ (Fin m))) volume) ∧
        (∃ gradY :
            EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
            HasWeakFDerivOn volume Ω (G x) (fun y ↦ innerSL ℝ (gradY x y)) ∧
            ∀ φ : 𝓓(Ω, ℝ),
              ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
                matrixBilinearForm (a y) (gradY x y) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y) =
                φ x) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            G x y ≤ K₁ * ‖x - y‖ ^ (2 - (m : ℝ))) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            ‖x - y‖ < Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))) / 2 →
              K₂ * ‖x - y‖ ^ (2 - (m : ℝ)) ≤ G x y) ∧
        (∀ ψ : 𝓓(Ω, ℝ), ∃ u : W1p0 volume Ω 2,
          IsWeakSolutionDirichlet a 0 0 (testFunctionLp 2 ψ) u ∧
          (W1p.value (u : W1p volume Ω 2)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
              fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), G x y * ψ y)) :=
  Iff.rfl

theorem IsDirichletGreenKernel.K₁_pos {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G) : 0 < K₁ := hG.1

theorem IsDirichletGreenKernel.K₂_pos {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G) : 0 < K₂ := hG.2.1

theorem IsDirichletGreenKernel.measurable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G) : Measurable (Function.uncurry G) := hG.2.2.1

theorem IsDirichletGreenKernel.nonneg {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hxy : x ≠ y) : 0 ≤ G x y :=
  hG.2.2.2.1 x hx y hy hxy

theorem IsDirichletGreenKernel.locallyIntegrableOn {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    LocallyIntegrableOn (G x) (Ω : Set (EuclideanSpace ℝ (Fin m))) volume :=
  hG.2.2.2.2.1 x hx

theorem IsDirichletGreenKernel.upper {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hxy : x ≠ y) :
    G x y ≤ K₁ * ‖x - y‖ ^ (2 - (m : ℝ)) :=
  hG.2.2.2.2.2.2.1 x hx y hy hxy

theorem IsDirichletGreenKernel.lower {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hxy : x ≠ y)
    (hnear : ‖x - y‖ < Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))) / 2) :
    K₂ * ‖x - y‖ ^ (2 - (m : ℝ)) ≤ G x y :=
  hG.2.2.2.2.2.2.2.1 x hx y hy hxy hnear

theorem IsDirichletGreenKernel.exists_weakSolutionDirichlet {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDirichletGreenKernel Ω a K₁ K₂ G) (ψ : 𝓓(Ω, ℝ)) :
    ∃ u : W1p0 volume Ω 2,
      IsWeakSolutionDirichlet a 0 0 (testFunctionLp 2 ψ) u ∧
      (W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
          fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))), G x y * ψ y) :=
  hG.2.2.2.2.2.2.2.2 ψ

/-- A **Dini Dirichlet Green kernel** is a Dirichlet Green kernel `G` with constants
`C₁, C₂ > 0` satisfying off-diagonal `C¹` regularity in `x`, `y`, and `x ↦ ∇_y G(x, y)`, joint
continuity of `(x, y) ↦ ∇_y G(x, y)` and `(x, y) ↦ D_x ∇_y G(x, y)` off the diagonal, first
gradient bounds `C₁ ‖x - y‖^(1 - m)`, and the mixed gradient bound `C₂ ‖x - y‖^(-m)`. -/
def IsDiniDirichletGreenKernel {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (K₁ K₂ C₁ C₂ : ℝ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  IsDirichletGreenKernel Ω a K₁ K₂ G ∧
    0 < C₁ ∧ 0 < C₂ ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ContDiffOn ℝ 1 (G x) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x})) ∧
    (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ContDiffOn ℝ 1 (fun z ↦ G z y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y})) ∧
    (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ContDiffOn ℝ 1 (fun z ↦ ∇ (G z) y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y})) ∧
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ∇ (G p.1) p.2)
      {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} ∧
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun z ↦ ∇ (G z) p.2) p.1)
      {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
        ‖∇ (fun z ↦ G z y) x‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ)) ∧
        ‖∇ (G x) y‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ))) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
        ‖fderiv ℝ (fun z ↦ ∇ (G z) y) x‖ ≤ C₂ * ‖x - y‖ ^ (-(m : ℝ)))

/-- Definitional unfolding equality for `PDE.IsDiniDirichletGreenKernel`. -/
theorem isDiniDirichletGreenKernel_def {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (K₁ K₂ C₁ C₂ : ℝ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G =
      (IsDirichletGreenKernel Ω a K₁ K₂ G ∧
        0 < C₁ ∧ 0 < C₂ ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ContDiffOn ℝ 1 (G x) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x})) ∧
        (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ContDiffOn ℝ 1 (fun z ↦ G z y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y})) ∧
        (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ContDiffOn ℝ 1 (fun z ↦ ∇ (G z) y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y})) ∧
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ∇ (G p.1) p.2)
          {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
            p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} ∧
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
            fderiv ℝ (fun z ↦ ∇ (G z) p.2) p.1)
          {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
            p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            ‖∇ (fun z ↦ G z y) x‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ)) ∧
            ‖∇ (G x) y‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ))) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            ‖fderiv ℝ (fun z ↦ ∇ (G z) y) x‖ ≤ C₂ * ‖x - y‖ ^ (-(m : ℝ)))) :=
  rfl

/-- Characterization of `PDE.IsDiniDirichletGreenKernel`. -/
@[simp, grind =]
theorem isDiniDirichletGreenKernel_iff {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {K₁ K₂ C₁ C₂ : ℝ} {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} :
    IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G ↔
      IsDirichletGreenKernel Ω a K₁ K₂ G ∧
        0 < C₁ ∧ 0 < C₂ ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ContDiffOn ℝ 1 (G x) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x})) ∧
        (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ContDiffOn ℝ 1 (fun z ↦ G z y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y})) ∧
        (∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ContDiffOn ℝ 1 (fun z ↦ ∇ (G z) y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y})) ∧
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ∇ (G p.1) p.2)
          {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
            p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} ∧
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
            fderiv ℝ (fun z ↦ ∇ (G z) p.2) p.1)
          {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
            p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            ‖∇ (fun z ↦ G z y) x‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ)) ∧
            ‖∇ (G x) y‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ))) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), x ≠ y →
            ‖fderiv ℝ (fun z ↦ ∇ (G z) y) x‖ ≤ C₂ * ‖x - y‖ ^ (-(m : ℝ))) :=
  Iff.rfl

theorem IsDiniDirichletGreenKernel.toDirichlet {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G) :
    IsDirichletGreenKernel Ω a K₁ K₂ G := hG.1

theorem IsDiniDirichletGreenKernel.C₁_pos {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G) : 0 < C₁ := hG.2.1

theorem IsDiniDirichletGreenKernel.C₂_pos {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G) : 0 < C₂ := hG.2.2.1

theorem IsDiniDirichletGreenKernel.contDiffOn_right {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    ContDiffOn ℝ 1 (G x) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x}) :=
  hG.2.2.2.1 x hx

theorem IsDiniDirichletGreenKernel.contDiffOn_left {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    ContDiffOn ℝ 1 (fun z ↦ G z y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y}) :=
  hG.2.2.2.2.1 y hy

theorem IsDiniDirichletGreenKernel.contDiffOn_gradY_left {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    ContDiffOn ℝ 1 (fun z ↦ ∇ (G z) y) ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {y}) :=
  hG.2.2.2.2.2.1 y hy

theorem IsDiniDirichletGreenKernel.continuousOn_gradY {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ∇ (G p.1) p.2)
      {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} :=
  hG.2.2.2.2.2.2.1

theorem IsDiniDirichletGreenKernel.continuousOn_fderiv_gradY {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun z ↦ ∇ (G z) p.2) p.1)
      {p | p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧
        p.2 ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) ∧ p.1 ≠ p.2} :=
  hG.2.2.2.2.2.2.2.1

theorem IsDiniDirichletGreenKernel.norm_grad_left_le {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hxy : x ≠ y) :
    ‖∇ (fun z ↦ G z y) x‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ)) :=
  (hG.2.2.2.2.2.2.2.2.1 x hx y hy hxy).1

theorem IsDiniDirichletGreenKernel.norm_grad_right_le {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hxy : x ≠ y) :
    ‖∇ (G x) y‖ ≤ C₁ * ‖x - y‖ ^ (1 - (m : ℝ)) :=
  (hG.2.2.2.2.2.2.2.2.1 x hx y hy hxy).2

theorem IsDiniDirichletGreenKernel.norm_fderiv_gradY_le {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hxy : x ≠ y) :
    ‖fderiv ℝ (fun z ↦ ∇ (G z) y) x‖ ≤ C₂ * ‖x - y‖ ^ (-(m : ℝ)) :=
  hG.2.2.2.2.2.2.2.2.2 x hx y hy hxy

end Definitions

/-! ### Classical and Weak Gradients of Dini Green Kernels -/

section WeakGradientAPI

private lemma restrict_sdiff_null_eq {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (s t : Set E) (ht : μ t = 0) :
    μ.restrict (s \ t) = μ.restrict s := by
  refine Measure.ext fun u hu ↦ ?_
  rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
    show u ∩ (s \ t) = (u ∩ s) \ t by ext y; simp [and_assoc]]
  exact measure_sdiff_null ht

private lemma nontrivial_euclideanSpace_of_pos {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma locallyIntegrableOn_grad_right_of_isDini {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    LocallyIntegrableOn (∇ (G x)) (Ω : Set (EuclideanSpace ℝ (Fin m))) volume := by
  have := nontrivial_euclideanSpace_of_pos hm
  have hopen_off : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x}) :=
    Ω.isOpen.sdiff isClosed_singleton
  have hmeas_off : ContinuousOn (fun y ↦ ∇ (G x) y)
      ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x}) := by
    have hfd := (hG.contDiffOn_right hx).continuousOn_fderiv_of_isOpen hopen_off le_rfl
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp_continuousOn
      hfd
  have haesm : AEStronglyMeasurable (∇ (G x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    have hae : AEStronglyMeasurable (fun y ↦ ∇ (G x) y)
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x})) :=
      hmeas_off.aestronglyMeasurable hopen_off.measurableSet
    rwa [restrict_sdiff_null_eq volume (Ω : Set _) {x} (measure_singleton x)] at hae
  have hnorm_loc : LocallyIntegrable
      (C₁ • fun y : EuclideanSpace ℝ (Fin m) ↦ ‖x - y‖ ^ (1 - (m : ℝ))) volume := by
    have hm' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) < 1 - (m : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact (TauCeti.locallyIntegrable_norm_sub_rpow (mu := volume) hm' x).smul C₁
  have haesm_ind : AEStronglyMeasurable ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (∇ (G x)))
      volume :=
    (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).mpr haesm
  have hind : LocallyIntegrableOn ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (∇ (G x)))
      (Ω : Set (EuclideanSpace ℝ (Fin m))) volume := by
    refine (hnorm_loc.locallyIntegrableOn (Ω : Set _)).mono haesm_ind ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hne
    have hxy : x ≠ y := fun h ↦ hne h.symm
    simp only [Pi.smul_apply, smul_eq_mul, Set.indicator]
    split_ifs with hyΩ
    · rw [Real.norm_of_nonneg (mul_nonneg hG.C₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))]
      exact hG.norm_grad_right_le hx hyΩ hxy
    · rw [norm_zero]
      exact norm_nonneg _
  refine LocallyIntegrableOn.congr ?_ hind
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact Set.indicator_of_mem hy _

/-- On a Dini Dirichlet Green kernel (`m ≥ 1`), the classical gradient `∇ (G x)` is a weak
gradient of `G x` on `Ω`. -/
theorem IsDiniDirichletGreenKernel.hasWeakFDerivOn_gradient {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    HasWeakFDerivOn volume Ω (G x) (fun y ↦ innerSL ℝ (∇ (G x) y)) := by
  have := nontrivial_euclideanSpace_of_pos hm
  obtain ⟨gradY, hgradY⟩ := hG.toDirichlet.2.2.2.2.2.1
  obtain ⟨hw, _⟩ := hgradY x hx
  let V : Opens (EuclideanSpace ℝ (Fin m)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin m))) \ {x}, Ω.isOpen.sdiff isClosed_singleton⟩
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Ω := Set.sdiff_subset
  have hloc_V : LocallyIntegrableOn (fderiv ℝ (G x)) V volume := by
    have hloc := locallyIntegrableOn_grad_right_of_isDini hm hG hx
    let toDualL : EuclideanSpace ℝ (Fin m) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin m))).toContinuousLinearEquiv.toContinuousLinearMap
    have hfd_eq : fderiv ℝ (G x) = toDualL ∘ ∇ (G x) := by
      ext y v; simp [toDualL, toDual_gradient]
    rw [hfd_eq]
    exact toDualL.locallyIntegrableOn_comp (hloc.mono_set hV_sub)
  have hdiff_V : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin m))), DifferentiableAt ℝ (G x) y :=
    fun y hy ↦ ((hG.contDiffOn_right hx).differentiableOn one_ne_zero y hy).differentiableAt
      (V.isOpen.mem_nhds hy)
  have hae_V : (fun y ↦ innerSL ℝ (gradY x y)) =ᵐ[volume.restrict V] fderiv ℝ (G x) :=
    (hw.mono hV_sub).ae_eq_fderiv hloc_V hdiff_V
  have hae_Ω : (fun y ↦ innerSL ℝ (gradY x y)) =ᵐ[volume.restrict Ω]
      fun y ↦ innerSL ℝ (∇ (G x) y) := by
    have hae' : (fun y ↦ innerSL ℝ (gradY x y)) =ᵐ[volume.restrict Ω] fderiv ℝ (G x) := by
      change (fun y ↦ innerSL ℝ (gradY x y)) =ᵐ[volume.restrict (V : Set _)] fderiv ℝ (G x)
        at hae_V
      rwa [show (V : Set _) = (Ω : Set _) \ {x} from rfl,
        restrict_sdiff_null_eq volume (Ω : Set _) {x} (measure_singleton x)] at hae_V
    refine hae'.trans (ae_of_all _ fun y ↦ ?_)
    ext v; simp
  exact hw.congr_ae_deriv hae_Ω

/-- On a Dini Dirichlet Green kernel (`m ≥ 1`), the classical gradient `∇ (G x)` satisfies the
Green reproducing identity against every test function `φ ∈ C_c^∞(Ω)`. -/
theorem IsDiniDirichletGreenKernel.reproducing {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {K₁ K₂ C₁ C₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hG : IsDiniDirichletGreenKernel Ω a K₁ K₂ C₁ C₂ G)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (φ : 𝓓(Ω, ℝ)) :
    ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin m))),
      matrixBilinearForm (a y) (∇ (G x) y) (∇ (φ : EuclideanSpace ℝ (Fin m) → ℝ) y) = φ x := by
  obtain ⟨gradY, hgradY⟩ := hG.toDirichlet.2.2.2.2.2.1
  obtain ⟨hw_orig, hrep⟩ := hgradY x hx
  have hw_grad := hG.hasWeakFDerivOn_gradient hm hx
  have hae_dual : (fun y ↦ innerSL ℝ (gradY x y)) =ᵐ[volume.restrict Ω]
      fun y ↦ innerSL ℝ (∇ (G x) y) := hw_orig.ae_eq hw_grad
  have hae_grad : gradY x =ᵐ[volume.restrict Ω] ∇ (G x) := by
    filter_upwards [hae_dual] with y hy
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).injective (by
      ext v
      have h := DFunLike.congr_fun hy v
      simpa [InnerProductSpace.toDual_apply_apply] using h)
  rw [← hrep φ]
  refine integral_congr_ae ?_
  filter_upwards [hae_grad] with y hy
  rw [hy]

end WeakGradientAPI

/-! ### Obstructions and Sharpness Witnesses -/

section Sharpness

/-- **Zero-operator obstruction**: on any nonempty open set `Ω ⊆ ℝ^m`, the degenerate coefficient
field `a = 0` admits no Dirichlet Green kernel. -/
theorem not_exists_isDirichletGreenKernel_zero {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    ¬ ∃ (K₁ K₂ : ℝ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ),
      IsDirichletGreenKernel Ω (fun _ ↦ 0) K₁ K₂ G := by
  rintro ⟨K₁, K₂, G, hG⟩
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨φ, -, -, hφ_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := (⊤ : ℕ∞))
    (μ := volume) Ω.isOpen ⟨x₀, hx₀⟩ Subset.rfl
  have hex : ∃ y₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      (φ : EuclideanSpace ℝ (Fin m) → ℝ) y₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hint0 : ∫ x : EuclideanSpace ℝ (Fin m), (φ : EuclideanSpace ℝ (Fin m) → ℝ) x = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))
      · exact hall y hy
      · exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (φ.tsupport_subset hmem)
    linarith
  obtain ⟨y₀, hy₀, hφy₀⟩ := hex
  obtain ⟨gradY, hgradY⟩ := hG.2.2.2.2.2.1
  have hrep := (hgradY y₀ hy₀).2 φ
  simp only [matrixBilinearForm_apply, Matrix.zero_mulVec, dotProduct_zero, integral_zero] at hrep
  exact hφy₀ hrep.symm

/-- **Dimension-`2` Newtonian failure**: `TauCeti.ballGreenKernel 2` is identically zero because
`newtonianKernel 2 = 0`, so it is not a Dirichlet Green kernel for `-Δ` on the planar unit disk. -/
theorem not_isDirichletGreenKernel_ballGreenKernel_two :
    ¬ ∃ (K₁ K₂ : ℝ),
      IsDirichletGreenKernel
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) K₁ K₂ (TauCeti.ballGreenKernel 2) := by
  rintro ⟨K₁, K₂, hG⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.mem_ball_self zero_lt_one
  obtain ⟨φ, -, -, hφ_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := (⊤ : ℕ∞))
    (μ := volume) Ω.isOpen ⟨0, h0⟩ Subset.rfl
  have hex : ∃ y₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hint0 : ∫ x : EuclideanSpace ℝ (Fin 2), (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      · exact hall y hy
      · exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (φ.tsupport_subset hmem)
    linarith
  obtain ⟨y₀, hy₀, hφy₀⟩ := hex
  have hG0 : ∀ z : EuclideanSpace ℝ (Fin 2), TauCeti.ballGreenKernel 2 y₀ z = 0 := fun z ↦ by
    rw [TauCeti.ballGreenKernel_def, TauCeti.ballGreenCorrector_def, TauCeti.newtonianKernel_def]
    simp
  obtain ⟨gradY, hgradY⟩ := hG.2.2.2.2.2.1
  obtain ⟨hw, hrep⟩ := hgradY y₀ hy₀
  have hw0 : HasWeakFDerivOn volume Ω (TauCeti.ballGreenKernel 2 y₀) (fun _ ↦ 0) :=
    hasWeakFDerivOn_zero.congr_ae (ae_of_all _ fun z ↦ (hG0 z).symm)
  have hae : (fun z ↦ innerSL ℝ (gradY y₀ z)) =ᵐ[volume.restrict Ω] (fun _ ↦ 0) :=
    hw.ae_eq hw0
  have hae0 : gradY y₀ =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hae] with z hz
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by
      ext v
      have h := DFunLike.congr_fun hz v
      simpa [InnerProductSpace.toDual_apply_apply] using h)
  have hzero : ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      matrixBilinearForm ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z) (gradY y₀ z)
        (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae0] with z hz
    simp [hz]
  have hrep_y₀ := hrep φ
  change ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      matrixBilinearForm ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z) (gradY y₀ z)
        (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) = φ y₀ at hrep_y₀
  rw [hzero] at hrep_y₀
  exact hφy₀ hrep_y₀.symm

end Sharpness

end PDE
