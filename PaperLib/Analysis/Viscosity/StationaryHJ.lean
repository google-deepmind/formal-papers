/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stationary and Backward-Time First-Order Hamilton–Jacobi Viscosity Solutions

First-order viscosity solution theory for stationary and backward-time Hamilton–Jacobi equations
in the Bardi–Capuzzo-Dolcetta and Crandall–Lions conventions:

1. **Stationary first-order Hamilton–Jacobi equations** $F(x, \nabla q(x)) = 0$ on
   $\Omega \subseteq E$ (`IsStationaryHJSubsolutionOn`, `IsStationaryHJSupersolutionOn`,
   `IsStationaryHJSolutionOn`), with negation duality, Bellman-sign characterizations, congruence,
   open-subdomain monotonicity, union gluing, strict-touching equivalence, classical $C^1$
   consistency, and exact equivalence with time-independent evolutionary solutions on open nonempty
   time sets.
2. **Backward-time first-order Hamilton–Jacobi equations**
   $-\partial_t u(t, x) + F(x, \nabla_x u(t, x)) = 0$ both on arbitrary space-time sets
   $Q \subseteq \mathbb{R} \times E$ (`IsBackwardHJSubsolutionOnSet`,
   `IsBackwardHJSupersolutionOnSet`, `IsBackwardHJSolutionOnSet`) and on cylindrical domains
   $I \times \Omega$ (`IsBackwardHJSubsolutionOn`, `IsBackwardHJSupersolutionOn`,
   `IsBackwardHJSolutionOn`), together with cylindrical bridges, negation duality, Bellman-sign
   characterizations, exact time-reversal equivalence $v(s, x) = u(T - s, x)$, strict-touching
   equivalence, open-subdomain monotonicity, union gluing, and classical $C^1$ consistency.

## Main declarations

* `Viscosity.IsStationaryHJSubsolutionOn`, `Viscosity.IsStationaryHJSupersolutionOn`,
  `Viscosity.IsStationaryHJSolutionOn`, `Viscosity.isStationaryHJSolutionOn_iff_classical`,
  `Viscosity.isStationaryHJSolutionOn_iff_evolutive`.
* `Viscosity.IsBackwardHJSubsolutionOnSet`, `Viscosity.IsBackwardHJSupersolutionOnSet`,
  `Viscosity.IsBackwardHJSolutionOnSet`, `Viscosity.IsBackwardHJSubsolutionOn`,
  `Viscosity.IsBackwardHJSupersolutionOn`, `Viscosity.IsBackwardHJSolutionOn`,
  `Viscosity.isBackwardHJSubsolutionOn_iff_evolutive_timeReversal`,
  `Viscosity.isBackwardHJSolutionOn_iff_evolutive_timeReversal`,
  `Viscosity.isBackwardHJSolutionOnSet_iff_classical`.
* `Viscosity.not_differentiableAt_eikonalCone_fin1`,
  `Viscosity.isStationaryHJSolutionOn_eikonalCone_fin1`,
  `Viscosity.not_isStationaryHJSolutionOn_neg_eikonalCone_fin1`.

## References

* Mallory E. Gaspard, Alexander Vladimirsky, *Optimal Driving Under Traffic Signal Uncertainty*,
  arXiv:2201.04521 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Viscosity

open TauCeti.PDE

/-! ### Section 1: Stationary First-Order Hamilton–Jacobi Viscosity Solutions -/

section StationaryHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `q : E → ℝ` is a stationary first-order Hamilton–Jacobi viscosity **subsolution** of
$F(x, \nabla q(x)) = 0$ on `Ω` if whenever a $C^1$ test function `φ` touches `q` from above at `x₀`
on `Ω`, we have `F x₀ (gradient φ x₀) ≤ 0`. -/
def IsStationaryHJSubsolutionOn (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) : Prop :=
  ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn Ω q φ x₀ →
    F x₀ (gradient φ x₀) ≤ 0

/-- `q : E → ℝ` is a stationary first-order Hamilton–Jacobi viscosity **supersolution** of
$F(x, \nabla q(x)) = 0$ on `Ω` if whenever a $C^1$ test function `φ` touches `q` from below at `x₀`
on `Ω`, we have `0 ≤ F x₀ (gradient φ x₀)`. -/
def IsStationaryHJSupersolutionOn (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) : Prop :=
  ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn Ω q φ x₀ →
    0 ≤ F x₀ (gradient φ x₀)

/-- `q : E → ℝ` is a stationary first-order Hamilton–Jacobi viscosity **solution** of
$F(x, \nabla q(x)) = 0$ on `Ω` if it is both a stationary subsolution and a stationary supersolution
on `Ω`. -/
def IsStationaryHJSolutionOn (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) : Prop :=
  IsStationaryHJSubsolutionOn F Ω q ∧ IsStationaryHJSupersolutionOn F Ω q

/-- Definitional unfolding of `IsStationaryHJSubsolutionOn`. -/
theorem isStationaryHJSubsolutionOn_def (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) :
    IsStationaryHJSubsolutionOn F Ω q =
      (∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn Ω q φ x₀ →
        F x₀ (gradient φ x₀) ≤ 0) := by
  rw [IsStationaryHJSubsolutionOn]

/-- Definitional unfolding of `IsStationaryHJSupersolutionOn`. -/
theorem isStationaryHJSupersolutionOn_def (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) :
    IsStationaryHJSupersolutionOn F Ω q =
      (∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn Ω q φ x₀ →
        0 ≤ F x₀ (gradient φ x₀)) := by
  rw [IsStationaryHJSupersolutionOn]

/-- Definitional unfolding of `IsStationaryHJSolutionOn`. -/
theorem isStationaryHJSolutionOn_def (F : E → E → ℝ) (Ω : Set E) (q : E → ℝ) :
    IsStationaryHJSolutionOn F Ω q =
      (IsStationaryHJSubsolutionOn F Ω q ∧ IsStationaryHJSupersolutionOn F Ω q) := by
  rw [IsStationaryHJSolutionOn]

@[simp, grind =]
theorem isStationaryHJSubsolutionOn_iff {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSubsolutionOn F Ω q ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn Ω q φ x₀ →
        F x₀ (gradient φ x₀) ≤ 0 := by
  rw [isStationaryHJSubsolutionOn_def]

@[simp, grind =]
theorem isStationaryHJSupersolutionOn_iff {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSupersolutionOn F Ω q ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn Ω q φ x₀ →
        0 ≤ F x₀ (gradient φ x₀) := by
  rw [isStationaryHJSupersolutionOn_def]

@[simp, grind =]
theorem isStationaryHJSolutionOn_iff {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSolutionOn F Ω q ↔
      IsStationaryHJSubsolutionOn F Ω q ∧ IsStationaryHJSupersolutionOn F Ω q := by
  rw [isStationaryHJSolutionOn_def]

/-- Negation duality for stationary Hamilton–Jacobi viscosity supersolutions. -/
theorem isStationaryHJSupersolutionOn_iff_neg {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSupersolutionOn F Ω q ↔
      IsStationaryHJSubsolutionOn (fun x p ↦ -F x (-p)) Ω (-q) := by
  rw [isStationaryHJSupersolutionOn_iff, isStationaryHJSubsolutionOn_iff]
  constructor
  · intro h x₀ φ hφ ht
    have ht' : TouchesFromBelowOn Ω q (-φ) x₀ := by
      rw [touchesFromBelowOn_iff_neg, neg_neg]
      exact ht
    have hres := h x₀ (-φ) hφ.neg ht'
    rw [TauCeti.gradient_neg] at hres
    linarith
  · intro h x₀ φ hφ ht
    have hres := h x₀ (-φ) hφ.neg (touchesFromBelowOn_iff_neg.mp ht)
    rw [TauCeti.gradient_neg, neg_neg] at hres
    linarith

/-- Negation duality for stationary Hamilton–Jacobi viscosity subsolutions. -/
theorem isStationaryHJSubsolutionOn_iff_neg {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSubsolutionOn F Ω q ↔
      IsStationaryHJSupersolutionOn (fun x p ↦ -F x (-p)) Ω (-q) := by
  rw [isStationaryHJSupersolutionOn_iff_neg]
  simp only [neg_neg]

/-- Negation duality for stationary Hamilton–Jacobi viscosity solutions. -/
theorem IsStationaryHJSolutionOn.neg {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ}
    (h : IsStationaryHJSolutionOn F Ω q) :
    IsStationaryHJSolutionOn (fun x p ↦ -F x (-p)) Ω (-q) :=
  ⟨isStationaryHJSupersolutionOn_iff_neg.mp h.2, isStationaryHJSubsolutionOn_iff_neg.mp h.1⟩

/-- Bellman-sign characterization of stationary viscosity subsolutions: for `F x p = -G x p`,
touching from above gives `0 ≤ G x₀ (gradient φ x₀)`. -/
theorem isStationaryHJSubsolutionOn_neg_iff {G : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSubsolutionOn (fun x p ↦ -G x p) Ω q ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn Ω q φ x₀ →
        0 ≤ G x₀ (gradient φ x₀) := by
  simp only [isStationaryHJSubsolutionOn_iff, Left.neg_nonpos_iff]

/-- Bellman-sign characterization of stationary viscosity supersolutions: for `F x p = -G x p`,
touching from below gives `G x₀ (gradient φ x₀) ≤ 0`. -/
theorem isStationaryHJSupersolutionOn_neg_iff {G : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSupersolutionOn (fun x p ↦ -G x p) Ω q ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TouchesFromBelowOn Ω q φ x₀ →
        G x₀ (gradient φ x₀) ≤ 0 := by
  simp only [isStationaryHJSupersolutionOn_iff, Left.nonneg_neg_iff]

/-- Open-subdomain monotonicity for `IsStationaryHJSubsolutionOn`. -/
theorem IsStationaryHJSubsolutionOn.mono {F : E → E → ℝ} {Ω Ω' : Set E} {q : E → ℝ}
    (h : IsStationaryHJSubsolutionOn F Ω q) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsStationaryHJSubsolutionOn F Ω' q := by
  rw [isStationaryHJSubsolutionOn_iff] at h ⊢
  intro x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  refine h x₀ φ hφ (touchesFromAboveOn_iff.mpr ⟨hsub ht.1, ht.2.1, ?_⟩)
  have hle := ht.2.2
  rw [nhdsWithin_eq_nhds.mpr (hΩ'.mem_nhds ht.1)] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Open-subdomain monotonicity for `IsStationaryHJSupersolutionOn`. -/
theorem IsStationaryHJSupersolutionOn.mono {F : E → E → ℝ} {Ω Ω' : Set E} {q : E → ℝ}
    (h : IsStationaryHJSupersolutionOn F Ω q) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsStationaryHJSupersolutionOn F Ω' q :=
  isStationaryHJSupersolutionOn_iff_neg.mpr
    ((isStationaryHJSupersolutionOn_iff_neg.mp h).mono hΩ' hsub)

/-- Open-subdomain monotonicity for `IsStationaryHJSolutionOn`. -/
theorem IsStationaryHJSolutionOn.mono {F : E → E → ℝ} {Ω Ω' : Set E} {q : E → ℝ}
    (h : IsStationaryHJSolutionOn F Ω q) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsStationaryHJSolutionOn F Ω' q :=
  ⟨h.1.mono hΩ' hsub, h.2.mono hΩ' hsub⟩

/-- Congruence of `IsStationaryHJSubsolutionOn` under functions and Hamiltonians agreeing on
`Ω`. -/
theorem IsStationaryHJSubsolutionOn.congr {F₁ F₂ : E → E → ℝ} {Ω : Set E} {q₁ q₂ : E → ℝ}
    (h : IsStationaryHJSubsolutionOn F₁ Ω q₁)
    (hF : ∀ x ∈ Ω, ∀ p, F₁ x p = F₂ x p) (hq : ∀ x ∈ Ω, q₁ x = q₂ x) :
    IsStationaryHJSubsolutionOn F₂ Ω q₂ := by
  rw [isStationaryHJSubsolutionOn_iff] at h ⊢
  intro x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  rw [← hF x₀ ht.1 (gradient φ x₀)]
  refine h x₀ φ hφ (touchesFromAboveOn_iff.mpr ⟨ht.1, (hq x₀ ht.1).trans ht.2.1, ?_⟩)
  filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hyΩ
  rwa [hq y hyΩ]

/-- Congruence of `IsStationaryHJSupersolutionOn` under functions and Hamiltonians agreeing on
`Ω`. -/
theorem IsStationaryHJSupersolutionOn.congr {F₁ F₂ : E → E → ℝ} {Ω : Set E} {q₁ q₂ : E → ℝ}
    (h : IsStationaryHJSupersolutionOn F₁ Ω q₁)
    (hF : ∀ x ∈ Ω, ∀ p, F₁ x p = F₂ x p) (hq : ∀ x ∈ Ω, q₁ x = q₂ x) :
    IsStationaryHJSupersolutionOn F₂ Ω q₂ := by
  rw [isStationaryHJSupersolutionOn_iff_neg] at h ⊢
  exact h.congr (fun x hx p ↦ by rw [hF x hx (-p)]) fun x hx ↦ by simp [hq x hx]

/-- Congruence of `IsStationaryHJSolutionOn` under functions and Hamiltonians agreeing on `Ω`. -/
theorem IsStationaryHJSolutionOn.congr {F₁ F₂ : E → E → ℝ} {Ω : Set E} {q₁ q₂ : E → ℝ}
    (h : IsStationaryHJSolutionOn F₁ Ω q₁)
    (hF : ∀ x ∈ Ω, ∀ p, F₁ x p = F₂ x p) (hq : ∀ x ∈ Ω, q₁ x = q₂ x) :
    IsStationaryHJSolutionOn F₂ Ω q₂ :=
  ⟨h.1.congr hF hq, h.2.congr hF hq⟩

/-- Union gluing for `IsStationaryHJSubsolutionOn`. -/
theorem IsStationaryHJSubsolutionOn.union {F : E → E → ℝ} {Ω₁ Ω₂ : Set E} {q : E → ℝ}
    (h₁ : IsStationaryHJSubsolutionOn F Ω₁ q) (h₂ : IsStationaryHJSubsolutionOn F Ω₂ q) :
    IsStationaryHJSubsolutionOn F (Ω₁ ∪ Ω₂) q := by
  rw [isStationaryHJSubsolutionOn_iff]
  intro x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  rcases ht.1 with hx₁ | hx₂
  · exact isStationaryHJSubsolutionOn_iff.mp h₁ x₀ φ hφ (touchesFromAboveOn_iff.mpr
      ⟨hx₁, ht.2.1, ht.2.2.filter_mono (nhdsWithin_mono _ subset_union_left)⟩)
  · exact isStationaryHJSubsolutionOn_iff.mp h₂ x₀ φ hφ (touchesFromAboveOn_iff.mpr
      ⟨hx₂, ht.2.1, ht.2.2.filter_mono (nhdsWithin_mono _ subset_union_right)⟩)

/-- Union gluing for `IsStationaryHJSupersolutionOn`. -/
theorem IsStationaryHJSupersolutionOn.union {F : E → E → ℝ} {Ω₁ Ω₂ : Set E} {q : E → ℝ}
    (h₁ : IsStationaryHJSupersolutionOn F Ω₁ q) (h₂ : IsStationaryHJSupersolutionOn F Ω₂ q) :
    IsStationaryHJSupersolutionOn F (Ω₁ ∪ Ω₂) q :=
  isStationaryHJSupersolutionOn_iff_neg.mpr
    ((isStationaryHJSupersolutionOn_iff_neg.mp h₁).union
      (isStationaryHJSupersolutionOn_iff_neg.mp h₂))

/-- Union gluing for `IsStationaryHJSolutionOn`. -/
theorem IsStationaryHJSolutionOn.union {F : E → E → ℝ} {Ω₁ Ω₂ : Set E} {q : E → ℝ}
    (h₁ : IsStationaryHJSolutionOn F Ω₁ q) (h₂ : IsStationaryHJSolutionOn F Ω₂ q) :
    IsStationaryHJSolutionOn F (Ω₁ ∪ Ω₂) q :=
  ⟨h₁.1.union h₂.1, h₁.2.union h₂.2⟩

private lemma gradient_add_norm_sq_sub (φ : E → ℝ) (x₀ : E)
    (hφ : DifferentiableAt ℝ φ x₀) :
    gradient (fun x ↦ φ x + ‖x - x₀‖ ^ 2) x₀ = gradient φ x₀ := by
  have hsub : HasFDerivAt (fun x : E ↦ x - x₀) (ContinuousLinearMap.id ℝ E) x₀ :=
    (hasFDerivAt_id x₀).sub_const x₀
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using hsub.norm_sq
  have htot : fderiv ℝ (fun x ↦ φ x + ‖x - x₀‖ ^ 2) x₀ = fderiv ℝ φ x₀ :=
    (hφ.hasFDerivAt.add hnorm).fderiv.trans (add_zero _)
  simp only [gradient, htot]

/-- **Strict-touching equivalence for stationary viscosity subsolutions**: testing against
`TouchesFromAboveOn` is equivalent to testing against `StrictTouchesFromAboveOn`. -/
theorem isStationaryHJSubsolutionOn_iff_strict {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSubsolutionOn F Ω q ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → StrictTouchesFromAboveOn Ω q φ x₀ →
        F x₀ (gradient φ x₀) ≤ 0 := by
  rw [isStationaryHJSubsolutionOn_iff]
  refine ⟨fun h x₀ φ hφ ht ↦ h x₀ φ hφ ht.touchesFromAboveOn, fun h x₀ φ hφ ht ↦ ?_⟩
  let ψ : E → ℝ := fun x ↦ φ x + ‖x - x₀‖ ^ 2
  have hψ_cd : ContDiffAt ℝ 1 ψ x₀ := by
    have hq : ContDiff ℝ ⊤ (fun x : E ↦ ‖x - x₀‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact hφ.add (hq.contDiffAt.of_le (by simp))
  have hψ_st : StrictTouchesFromAboveOn Ω q ψ x₀ := by
    rw [touchesFromAboveOn_iff] at ht
    rw [strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, by simp [ψ, ht.2.1], ht.2.2.mono fun y hy hne ↦ ?_⟩
    have hpos : 0 < ‖y - x₀‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    change q y < φ y + ‖y - x₀‖ ^ 2
    linarith
  have hres := h x₀ ψ hψ_cd hψ_st
  rwa [gradient_add_norm_sq_sub φ x₀ (hφ.differentiableAt one_ne_zero)] at hres

/-- **Strict-touching equivalence for stationary viscosity supersolutions**: testing against
`TouchesFromBelowOn` is equivalent to testing against `StrictTouchesFromBelowOn`. -/
theorem isStationaryHJSupersolutionOn_iff_strict {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ} :
    IsStationaryHJSupersolutionOn F Ω q ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → StrictTouchesFromBelowOn Ω q φ x₀ →
        0 ≤ F x₀ (gradient φ x₀) := by
  rw [isStationaryHJSupersolutionOn_iff_neg, isStationaryHJSubsolutionOn_iff_strict]
  constructor
  · intro h x₀ φ hφ ht
    have hres := h x₀ (-φ) hφ.neg (strictTouchesFromBelowOn_iff_neg.mp ht)
    rw [TauCeti.gradient_neg, neg_neg] at hres
    linarith
  · intro h x₀ φ hφ ht
    have ht' : StrictTouchesFromBelowOn Ω q (-φ) x₀ := by
      rw [strictTouchesFromBelowOn_iff_neg, neg_neg]
      exact ht
    have hres := h x₀ (-φ) hφ.neg ht'
    rw [TauCeti.gradient_neg] at hres
    linarith

private lemma gradient_eq_of_touchesFromAboveOn {Ω : Set E} {q φ : E → ℝ} {x₀ : E}
    (hΩ : IsOpen Ω) (hq : ContDiffAt ℝ 1 q x₀) (hφ : ContDiffAt ℝ 1 φ x₀)
    (ht : TouchesFromAboveOn Ω q φ x₀) :
    gradient φ x₀ = gradient q x₀ := by
  rw [touchesFromAboveOn_iff] at ht
  rcases ht with ⟨hx₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at hle
  have hmax : IsLocalMax (fun x ↦ q x - φ x) x₀ := by
    filter_upwards [hle] with x hx
    linarith
  have h0 := hmax.fderiv_eq_zero
  have hsub : fderiv ℝ (fun x ↦ q x - φ x) x₀ = fderiv ℝ q x₀ - fderiv ℝ φ x₀ :=
    fderiv_sub (hq.differentiableAt one_ne_zero) (hφ.differentiableAt one_ne_zero)
  have hf_eq : fderiv ℝ φ x₀ = fderiv ℝ q x₀ := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  simp only [gradient, hf_eq]

/-- **Classical $C^1$ equivalence for stationary viscosity subsolutions** on open `Ω`. -/
theorem isStationaryHJSubsolutionOn_iff_classical {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ}
    (hΩ : IsOpen Ω) (hq : ContDiffOn ℝ 1 q Ω) :
    IsStationaryHJSubsolutionOn F Ω q ↔ ∀ x₀ ∈ Ω, F x₀ (gradient q x₀) ≤ 0 := by
  rw [isStationaryHJSubsolutionOn_iff]
  refine ⟨fun h x₀ hx₀ ↦ h x₀ q (hq.contDiffAt (hΩ.mem_nhds hx₀))
    (touchesFromAboveOn_iff.mpr ⟨hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩), fun h x₀ φ hφ ht ↦ ?_⟩
  have hx₀ : x₀ ∈ Ω := (touchesFromAboveOn_iff.mp ht).1
  rw [gradient_eq_of_touchesFromAboveOn hΩ (hq.contDiffAt (hΩ.mem_nhds hx₀)) hφ ht]
  exact h x₀ hx₀

/-- **Classical $C^1$ equivalence for stationary viscosity supersolutions** on open `Ω`. -/
theorem isStationaryHJSupersolutionOn_iff_classical {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ}
    (hΩ : IsOpen Ω) (hq : ContDiffOn ℝ 1 q Ω) :
    IsStationaryHJSupersolutionOn F Ω q ↔ ∀ x₀ ∈ Ω, 0 ≤ F x₀ (gradient q x₀) := by
  have hq_neg : ContDiffOn ℝ 1 (-q) Ω := hq.neg
  rw [isStationaryHJSupersolutionOn_iff_neg,
    isStationaryHJSubsolutionOn_iff_classical hΩ hq_neg]
  constructor
  · intro h x₀ hx₀
    have hres := h x₀ hx₀
    have hg : gradient (-q) x₀ = -gradient q x₀ := by
      change gradient (fun x ↦ -q x) x₀ = -gradient q x₀
      exact TauCeti.gradient_neg
    rw [hg, neg_neg] at hres
    linarith
  · intro h x₀ hx₀
    have hres := h x₀ hx₀
    have hg : gradient (-q) x₀ = -gradient q x₀ := by
      change gradient (fun x ↦ -q x) x₀ = -gradient q x₀
      exact TauCeti.gradient_neg
    rw [hg, neg_neg]
    linarith

/-- **Classical $C^1$ equivalence for stationary viscosity solutions** on open `Ω`. -/
theorem isStationaryHJSolutionOn_iff_classical {F : E → E → ℝ} {Ω : Set E} {q : E → ℝ}
    (hΩ : IsOpen Ω) (hq : ContDiffOn ℝ 1 q Ω) :
    IsStationaryHJSolutionOn F Ω q ↔ ∀ x₀ ∈ Ω, F x₀ (gradient q x₀) = 0 := by
  rw [isStationaryHJSolutionOn_iff, isStationaryHJSubsolutionOn_iff_classical hΩ hq,
    isStationaryHJSupersolutionOn_iff_classical hΩ hq]
  exact ⟨fun ⟨h1, h2⟩ x₀ hx₀ ↦ le_antisymm (h1 x₀ hx₀) (h2 x₀ hx₀),
    fun h ↦ ⟨fun x₀ hx₀ ↦ (h x₀ hx₀).le, fun x₀ hx₀ ↦ (h x₀ hx₀).ge⟩⟩

/-- **Time-independent evolutionary equivalence (subsolutions)**: on any open nonempty time set `I`,
`q` is a stationary viscosity subsolution on `Ω` if and only if `(t, x) ↦ q x` is an evolutionary
viscosity subsolution on `I ×ˢ Ω`. -/
theorem isStationaryHJSubsolutionOn_iff_evolutive {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {q : E → ℝ} (hI : IsOpen I) (hIne : I.Nonempty) :
    IsStationaryHJSubsolutionOn F Ω q ↔
      IsEvolutiveHJSubsolutionOn F I Ω (fun _ x ↦ q x) := by
  rw [isStationaryHJSubsolutionOn_iff, isEvolutiveHJSubsolutionOn_iff]
  constructor
  · intro h t₀ x₀ Φ hΦ ht
    rw [touchesEvoFromAboveOn_iff] at ht
    rcases ht with ⟨ht₀, hx₀, heq, hle⟩
    have hmin_t : IsLocalMin (fun t ↦ Φ t x₀) t₀ := by
      have hslice_mem : MapsTo (fun t : ℝ ↦ (t, x₀)) I (I ×ˢ Ω) := fun t ht ↦ ⟨ht, hx₀⟩
      have hslice_ev : ∀ᶠ t in 𝓝[I] t₀, q x₀ ≤ Φ t x₀ :=
        ((continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
          hslice_mem).eventually hle
      rw [nhdsWithin_eq_nhds.mpr (hI.mem_nhds ht₀)] at hslice_ev
      filter_upwards [hslice_ev] with t ht_le
      rwa [← heq]
    have hd0 : deriv (fun t ↦ Φ t x₀) t₀ = 0 := hmin_t.deriv_eq_zero
    have hΦx_cd : ContDiffAt ℝ 1 (Φ t₀) x₀ := by
      have hinr : ContDiffAt ℝ 1 (fun x : E ↦ (t₀, x)) x₀ :=
        contDiffAt_const.prodMk contDiffAt_id
      simpa [Function.comp_def] using hΦ.comp x₀ hinr
    have htouch_x : TouchesFromAboveOn Ω q (Φ t₀) x₀ := by
      rw [touchesFromAboveOn_iff]
      refine ⟨hx₀, heq, ?_⟩
      have hmaps : MapsTo (fun x : E ↦ (t₀, x)) Ω (I ×ˢ Ω) := fun x hx ↦ ⟨ht₀, hx⟩
      exact ((continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
        hmaps).eventually hle
    rw [hd0, zero_add]
    exact h x₀ (Φ t₀) hΦx_cd htouch_x
  · intro h x₀ φ hφ ht
    obtain ⟨t₀, ht₀⟩ := hIne
    rw [touchesFromAboveOn_iff] at ht
    let Φ : ℝ → E → ℝ := fun _ x ↦ φ x
    have hΦ_cd : ContDiffAt ℝ 1 (Function.uncurry Φ) (t₀, x₀) := by
      change ContDiffAt ℝ 1 (φ ∘ Prod.snd) (t₀, x₀)
      exact hφ.comp (t₀, x₀) contDiffAt_snd
    have hΦ_touch : TouchesEvoFromAboveOn I Ω (fun _ x ↦ q x) Φ t₀ x₀ := by
      rw [touchesEvoFromAboveOn_iff]
      refine ⟨ht₀, ht.1, ht.2.1, ?_⟩
      have hmaps : MapsTo (Prod.snd : ℝ × E → E) (I ×ˢ Ω) Ω := fun z hz ↦ hz.2
      have hten : Tendsto (Prod.snd : ℝ × E → E) (𝓝[I ×ˢ Ω] (t₀, x₀)) (𝓝[Ω] x₀) :=
        continuous_snd.continuousWithinAt.tendsto_nhdsWithin hmaps
      exact (hten.eventually ht.2.2).mono fun z hz ↦ hz
    have hres := h t₀ x₀ Φ hΦ_cd hΦ_touch
    simpa [Φ] using hres

/-- **Time-independent evolutionary equivalence (supersolutions)** on open nonempty `I`. -/
theorem isStationaryHJSupersolutionOn_iff_evolutive {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {q : E → ℝ} (hI : IsOpen I) (hIne : I.Nonempty) :
    IsStationaryHJSupersolutionOn F Ω q ↔
      IsEvolutiveHJSupersolutionOn F I Ω (fun _ x ↦ q x) := by
  rw [isStationaryHJSupersolutionOn_iff_neg, isEvolutiveHJSupersolutionOn_iff_neg,
    isStationaryHJSubsolutionOn_iff_evolutive hI hIne]
  rfl

/-- **Time-independent evolutionary equivalence (solutions)** on open nonempty `I`. -/
theorem isStationaryHJSolutionOn_iff_evolutive {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {q : E → ℝ} (hI : IsOpen I) (hIne : I.Nonempty) :
    IsStationaryHJSolutionOn F Ω q ↔
      IsEvolutiveHJSolutionOn F I Ω (fun _ x ↦ q x) := by
  rw [isStationaryHJSolutionOn_iff, isEvolutiveHJSolutionOn_iff,
    isStationaryHJSubsolutionOn_iff_evolutive hI hIne,
    isStationaryHJSupersolutionOn_iff_evolutive hI hIne]

end StationaryHJ

/-! ### Section 2: Backward-Time First-Order Hamilton–Jacobi Viscosity Solutions -/

section BackwardHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → ℝ` is a backward-time Hamilton–Jacobi viscosity **subsolution** of
$-\partial_t u + F(x, \nabla_x u) = 0$ on a general space-time set `Q ⊆ ℝ × E` if whenever a $C^1$
test function `φ` touches `u` from above at `(t₀, x₀)` on `Q`, we have
`-deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0`. -/
def IsBackwardHJSubsolutionOnSet (F : E → E → ℝ) (Q : Set (ℝ × E)) (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesFromAboveOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
    -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a backward-time Hamilton–Jacobi viscosity **supersolution** of
$-\partial_t u + F(x, \nabla_x u) = 0$ on a general space-time set `Q ⊆ ℝ × E` if whenever a $C^1$
test function `φ` touches `u` from below at `(t₀, x₀)` on `Q`, we have
`0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀)`. -/
def IsBackwardHJSupersolutionOnSet (F : E → E → ℝ) (Q : Set (ℝ × E)) (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesFromBelowOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
    0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀)

/-- `u : ℝ → E → ℝ` is a backward-time Hamilton–Jacobi viscosity **solution** on `Q ⊆ ℝ × E` if it
is both a backward-time subsolution and a backward-time supersolution on `Q`. -/
def IsBackwardHJSolutionOnSet (F : E → E → ℝ) (Q : Set (ℝ × E)) (u : ℝ → E → ℝ) : Prop :=
  IsBackwardHJSubsolutionOnSet F Q u ∧ IsBackwardHJSupersolutionOnSet F Q u

/-- Cylindrical backward-time Hamilton–Jacobi viscosity **subsolution** on `I ×ˢ Ω`. -/
def IsBackwardHJSubsolutionOn (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
    -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0

/-- Cylindrical backward-time Hamilton–Jacobi viscosity **supersolution** on `I ×ˢ Ω`. -/
def IsBackwardHJSupersolutionOn (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
    0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀)

/-- Cylindrical backward-time Hamilton–Jacobi viscosity **solution** on `I ×ˢ Ω`. -/
def IsBackwardHJSolutionOn (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  IsBackwardHJSubsolutionOn F I Ω u ∧ IsBackwardHJSupersolutionOn F I Ω u

/-- Definitional unfolding of `IsBackwardHJSubsolutionOnSet`. -/
theorem isBackwardHJSubsolutionOnSet_def (F : E → E → ℝ) (Q : Set (ℝ × E)) (u : ℝ → E → ℝ) :
    IsBackwardHJSubsolutionOnSet F Q u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesFromAboveOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsBackwardHJSubsolutionOnSet]

/-- Definitional unfolding of `IsBackwardHJSupersolutionOnSet`. -/
theorem isBackwardHJSupersolutionOnSet_def (F : E → E → ℝ) (Q : Set (ℝ × E)) (u : ℝ → E → ℝ) :
    IsBackwardHJSupersolutionOnSet F Q u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesFromBelowOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀)) := by
  rw [IsBackwardHJSupersolutionOnSet]

/-- Definitional unfolding of `IsBackwardHJSolutionOnSet`. -/
theorem isBackwardHJSolutionOnSet_def (F : E → E → ℝ) (Q : Set (ℝ × E)) (u : ℝ → E → ℝ) :
    IsBackwardHJSolutionOnSet F Q u =
      (IsBackwardHJSubsolutionOnSet F Q u ∧ IsBackwardHJSupersolutionOnSet F Q u) := by
  rw [IsBackwardHJSolutionOnSet]

/-- Definitional unfolding of `IsBackwardHJSubsolutionOn`. -/
theorem isBackwardHJSubsolutionOn_def (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) :
    IsBackwardHJSubsolutionOn F I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsBackwardHJSubsolutionOn]

/-- Definitional unfolding of `IsBackwardHJSupersolutionOn`. -/
theorem isBackwardHJSupersolutionOn_def (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsBackwardHJSupersolutionOn F I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀)) := by
  rw [IsBackwardHJSupersolutionOn]

/-- Definitional unfolding of `IsBackwardHJSolutionOn`. -/
theorem isBackwardHJSolutionOn_def (F : E → E → ℝ) (I : Set ℝ) (Ω : Set E) (u : ℝ → E → ℝ) :
    IsBackwardHJSolutionOn F I Ω u =
      (IsBackwardHJSubsolutionOn F I Ω u ∧ IsBackwardHJSupersolutionOn F I Ω u) := by
  rw [IsBackwardHJSolutionOn]

@[simp, grind =]
theorem isBackwardHJSubsolutionOnSet_iff {F : E → E → ℝ} {Q : Set (ℝ × E)} {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOnSet F Q u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesFromAboveOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSubsolutionOnSet_def]

@[simp, grind =]
theorem isBackwardHJSupersolutionOnSet_iff {F : E → E → ℝ} {Q : Set (ℝ × E)} {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOnSet F Q u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesFromBelowOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSupersolutionOnSet_def]

@[simp, grind =]
theorem isBackwardHJSolutionOnSet_iff {F : E → E → ℝ} {Q : Set (ℝ × E)} {u : ℝ → E → ℝ} :
    IsBackwardHJSolutionOnSet F Q u ↔
      IsBackwardHJSubsolutionOnSet F Q u ∧ IsBackwardHJSupersolutionOnSet F Q u := by
  rw [isBackwardHJSolutionOnSet_def]

/-- Bridge between cylindrical `IsBackwardHJSubsolutionOn` and `IsBackwardHJSubsolutionOnSet` on
`I ×ˢ Ω`. -/
theorem isBackwardHJSubsolutionOn_iff_onSet {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔ IsBackwardHJSubsolutionOnSet F (I ×ˢ Ω) u := by
  simp only [isBackwardHJSubsolutionOn_def, isBackwardHJSubsolutionOnSet_iff,
    touchesEvoFromAboveOn_iff_touchesFromAboveOn]

/-- Bridge between cylindrical `IsBackwardHJSupersolutionOn` and `IsBackwardHJSupersolutionOnSet` on
`I ×ˢ Ω`. -/
theorem isBackwardHJSupersolutionOn_iff_onSet {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔ IsBackwardHJSupersolutionOnSet F (I ×ˢ Ω) u := by
  simp only [isBackwardHJSupersolutionOn_def, isBackwardHJSupersolutionOnSet_iff,
    touchesEvoFromBelowOn_iff_touchesFromBelowOn]

/-- Bridge between cylindrical `IsBackwardHJSolutionOn` and `IsBackwardHJSolutionOnSet` on
`I ×ˢ Ω`. -/
theorem isBackwardHJSolutionOn_iff_onSet {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSolutionOn F I Ω u ↔ IsBackwardHJSolutionOnSet F (I ×ˢ Ω) u := by
  rw [isBackwardHJSolutionOn_def, isBackwardHJSolutionOnSet_iff,
    isBackwardHJSubsolutionOn_iff_onSet, isBackwardHJSupersolutionOn_iff_onSet]

@[simp, grind =]
theorem isBackwardHJSubsolutionOn_iff {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSubsolutionOn_def]

@[simp, grind =]
theorem isBackwardHJSupersolutionOn_iff {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSupersolutionOn_def]

@[simp, grind =]
theorem isBackwardHJSolutionOn_iff {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsBackwardHJSolutionOn F I Ω u ↔
      IsBackwardHJSubsolutionOn F I Ω u ∧ IsBackwardHJSupersolutionOn F I Ω u := by
  rw [isBackwardHJSolutionOn_def]

/-- Negation duality for `IsBackwardHJSupersolutionOnSet`. -/
theorem isBackwardHJSupersolutionOnSet_iff_neg {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOnSet F Q u ↔
      IsBackwardHJSubsolutionOnSet (fun x p ↦ -F x (-p)) Q (fun t x ↦ -u t x) := by
  rw [isBackwardHJSupersolutionOnSet_iff, isBackwardHJSubsolutionOnSet_iff]
  constructor
  · intro h t₀ x₀ φ hφ ht
    have hcd : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
      exact hφ.neg
    have ht' : TouchesFromBelowOn Q (Function.uncurry u)
        (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      rw [touchesFromBelowOn_iff_neg]
      simpa only [touchesFromAboveOn_iff, Function.uncurry, Pi.neg_apply, neg_neg] using ht
    have hres := h t₀ x₀ (fun t x ↦ -φ t x) hcd ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg] at hres
    linarith
  · intro h t₀ x₀ φ hφ ht
    have hcd : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
      exact hφ.neg
    have ht' : TouchesFromAboveOn Q (Function.uncurry fun t x ↦ -u t x)
        (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      rw [touchesFromBelowOn_iff_neg] at ht
      simpa only [touchesFromAboveOn_iff, Function.uncurry, Pi.neg_apply] using ht
    have hres := h t₀ x₀ (fun t x ↦ -φ t x) hcd ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg, neg_neg, neg_neg] at hres
    linarith

/-- Negation duality for `IsBackwardHJSubsolutionOnSet`. -/
theorem isBackwardHJSubsolutionOnSet_iff_neg {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOnSet F Q u ↔
      IsBackwardHJSupersolutionOnSet (fun x p ↦ -F x (-p)) Q (fun t x ↦ -u t x) := by
  rw [isBackwardHJSupersolutionOnSet_iff_neg]
  simp only [neg_neg]

/-- Negation duality for cylindrical `IsBackwardHJSupersolutionOn`. -/
theorem isBackwardHJSupersolutionOn_iff_neg {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      IsBackwardHJSubsolutionOn (fun x p ↦ -F x (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isBackwardHJSupersolutionOn_iff_onSet, isBackwardHJSubsolutionOn_iff_onSet,
    isBackwardHJSupersolutionOnSet_iff_neg]

/-- Negation duality for cylindrical `IsBackwardHJSubsolutionOn`. -/
theorem isBackwardHJSubsolutionOn_iff_neg {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      IsBackwardHJSupersolutionOn (fun x p ↦ -F x (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isBackwardHJSubsolutionOn_iff_onSet, isBackwardHJSupersolutionOn_iff_onSet,
    isBackwardHJSubsolutionOnSet_iff_neg]

/-- Bellman-sign characterization of `IsBackwardHJSubsolutionOnSet`: for `F x p = -G x p`,
touching from above gives `0 ≤ deriv (fun t ↦ φ t x₀) t₀ + G x₀ (gradient (φ t₀) x₀)`. -/
theorem isBackwardHJSubsolutionOnSet_neg_iff {G : E → E → ℝ} {Q : Set (ℝ × E)} {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOnSet (fun x p ↦ -G x p) Q u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesFromAboveOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + G x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSubsolutionOnSet_iff]
  exact forall₃_congr fun _ _ _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Bellman-sign characterization of `IsBackwardHJSupersolutionOnSet`: for `F x p = -G x p`,
touching from below gives `deriv (fun t ↦ φ t x₀) t₀ + G x₀ (gradient (φ t₀) x₀) ≤ 0`. -/
theorem isBackwardHJSupersolutionOnSet_neg_iff {G : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOnSet (fun x p ↦ -G x p) Q u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesFromBelowOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        deriv (fun t ↦ φ t x₀) t₀ + G x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSupersolutionOnSet_iff]
  exact forall₃_congr fun _ _ _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Bellman-sign characterization of cylindrical `IsBackwardHJSubsolutionOn`. -/
theorem isBackwardHJSubsolutionOn_neg_iff {G : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn (fun x p ↦ -G x p) I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + G x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSubsolutionOn_iff_onSet, isBackwardHJSubsolutionOnSet_neg_iff]
  simp only [touchesEvoFromAboveOn_iff_touchesFromAboveOn]

/-- Bellman-sign characterization of cylindrical `IsBackwardHJSupersolutionOn`. -/
theorem isBackwardHJSupersolutionOn_neg_iff {G : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn (fun x p ↦ -G x p) I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + G x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSupersolutionOn_iff_onSet, isBackwardHJSupersolutionOnSet_neg_iff]
  simp only [touchesEvoFromBelowOn_iff_touchesFromBelowOn]

private lemma deriv_comp_sub_const_left (T s₀ : ℝ) (g : ℝ → ℝ)
    (hg : DifferentiableAt ℝ g (T - s₀)) :
    deriv (fun s ↦ g (T - s)) s₀ = -deriv g (T - s₀) := by
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) s₀ := by
    have h := (hasDerivAt_const s₀ T).sub (hasDerivAt_id s₀)
    have heq : (0 : ℝ) - 1 = -1 := by ring
    exact heq ▸ h
  have hcomp := (hg.hasDerivAt.comp s₀ hsub).deriv
  simpa [Function.comp_def] using hcomp

/-- **Exact time-reversal equivalence (subsolutions)**: `u` is a backward-time viscosity subsolution
on `I ×ˢ Ω` if and only if `v(s, x) = u(T - s, x)` is an evolutionary viscosity subsolution on
`((T - ·) ⁻¹' I) ×ˢ Ω`. -/
theorem isBackwardHJSubsolutionOn_iff_evolutive_timeReversal {F : E → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (T : ℝ) :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      IsEvolutiveHJSubsolutionOn F ((fun s ↦ T - s) ⁻¹' I) Ω (fun s x ↦ u (T - s) x) := by
  rw [isBackwardHJSubsolutionOn_iff, isEvolutiveHJSubsolutionOn_iff]
  let τ : ℝ × E → ℝ × E := fun q ↦ (T - q.1, q.2)
  have hτ_cd : ContDiff ℝ 1 τ := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  constructor
  · intro h s₀ x₀ ψ hψ ht
    rw [touchesEvoFromAboveOn_iff] at ht
    rcases ht with ⟨hs₀, hx₀, heq, hle⟩
    set t₀ : ℝ := T - s₀
    let φ : ℝ → E → ℝ := fun t x ↦ ψ (T - t) x
    have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) := by
      change ContDiffAt ℝ 1 (Function.uncurry ψ ∘ τ) (t₀, x₀)
      have hτ_at : τ (t₀, x₀) = (s₀, x₀) := by simp [τ, t₀]
      exact (hτ_at ▸ hψ).comp (t₀, x₀) hτ_cd.contDiffAt
    have hφ_touch : TouchesEvoFromAboveOn I Ω u φ t₀ x₀ := by
      rw [touchesEvoFromAboveOn_iff]
      refine ⟨hs₀, hx₀, by simpa [φ, t₀] using heq, ?_⟩
      have hmaps : MapsTo τ (I ×ˢ Ω) (((fun s ↦ T - s) ⁻¹' I) ×ˢ Ω) := fun q hq ↦ by
        refine ⟨?_, hq.2⟩
        change T - (T - q.1) ∈ I
        simpa using hq.1
      have hτ_at : τ (t₀, x₀) = (s₀, x₀) := by simp [τ, t₀]
      have htend : Tendsto τ (𝓝[I ×ˢ Ω] (t₀, x₀))
          (𝓝[((fun s ↦ T - s) ⁻¹' I) ×ˢ Ω] (s₀, x₀)) := by
        rw [← hτ_at]
        exact hτ_cd.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps
      exact (htend.eventually hle).mono fun q hq ↦ by simpa [φ, τ] using hq
    have hres := h t₀ x₀ φ hφ_cd hφ_touch
    have hψ_diff : DifferentiableAt ℝ (fun s ↦ ψ s x₀) s₀ := by
      have hline : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x₀)) s₀ :=
        differentiableAt_id.prodMk (differentiableAt_const x₀)
      simpa [Function.comp_def] using (hψ.differentiableAt one_ne_zero).comp s₀ hline
    have hd : deriv (fun t ↦ φ t x₀) t₀ = -deriv (fun s ↦ ψ s x₀) s₀ := by
      have hψ_at : DifferentiableAt ℝ (fun s ↦ ψ s x₀) (T - t₀) := by simpa [t₀] using hψ_diff
      simpa [φ, t₀] using deriv_comp_sub_const_left T t₀ (fun s ↦ ψ s x₀) hψ_at
    have hg : gradient (φ t₀) x₀ = gradient (ψ s₀) x₀ := by simp [φ, t₀]
    rw [hd, neg_neg, hg] at hres
    exact hres
  · intro h t₀ x₀ φ hφ ht
    rw [touchesEvoFromAboveOn_iff] at ht
    rcases ht with ⟨ht₀, hx₀, heq, hle⟩
    set s₀ : ℝ := T - t₀
    let ψ : ℝ → E → ℝ := fun s x ↦ φ (T - s) x
    have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (s₀, x₀) := by
      change ContDiffAt ℝ 1 (Function.uncurry φ ∘ τ) (s₀, x₀)
      have hτ_at : τ (s₀, x₀) = (t₀, x₀) := by simp [τ, s₀]
      exact (hτ_at ▸ hφ).comp (s₀, x₀) hτ_cd.contDiffAt
    have hψ_touch : TouchesEvoFromAboveOn ((fun s ↦ T - s) ⁻¹' I) Ω
        (fun s x ↦ u (T - s) x) ψ s₀ x₀ := by
      rw [touchesEvoFromAboveOn_iff]
      have hs₀_mem : s₀ ∈ (fun s ↦ T - s) ⁻¹' I := by
        change T - s₀ ∈ I
        simpa [s₀] using ht₀
      refine ⟨hs₀_mem, hx₀, by simpa [ψ, s₀] using heq, ?_⟩
      have hmaps : MapsTo τ (((fun s ↦ T - s) ⁻¹' I) ×ˢ Ω) (I ×ˢ Ω) := fun q hq ↦ ⟨hq.1, hq.2⟩
      have hτ_at : τ (s₀, x₀) = (t₀, x₀) := by simp [τ, s₀]
      have htend : Tendsto τ (𝓝[((fun s ↦ T - s) ⁻¹' I) ×ˢ Ω] (s₀, x₀))
          (𝓝[I ×ˢ Ω] (t₀, x₀)) := by
        rw [← hτ_at]
        exact hτ_cd.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps
      exact (htend.eventually hle).mono fun q hq ↦ by simpa [ψ, τ] using hq
    have hres := h s₀ x₀ ψ hψ_cd hψ_touch
    have hφ_diff : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
      have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
        differentiableAt_id.prodMk (differentiableAt_const x₀)
      simpa [Function.comp_def] using (hφ.differentiableAt one_ne_zero).comp t₀ hline
    have hd : deriv (fun s ↦ ψ s x₀) s₀ = -deriv (fun t ↦ φ t x₀) t₀ := by
      have hφ_at : DifferentiableAt ℝ (fun t ↦ φ t x₀) (T - s₀) := by simpa [s₀] using hφ_diff
      simpa [ψ, s₀] using deriv_comp_sub_const_left T s₀ (fun t ↦ φ t x₀) hφ_at
    have hg : gradient (ψ s₀) x₀ = gradient (φ t₀) x₀ := by simp [ψ, s₀]
    rwa [hd, hg] at hres

/-- **Exact time-reversal equivalence (supersolutions)** for backward-time Hamilton–Jacobi
equations. -/
theorem isBackwardHJSupersolutionOn_iff_evolutive_timeReversal {F : E → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (T : ℝ) :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      IsEvolutiveHJSupersolutionOn F ((fun s ↦ T - s) ⁻¹' I) Ω (fun s x ↦ u (T - s) x) := by
  rw [isBackwardHJSupersolutionOn_iff_neg, isEvolutiveHJSupersolutionOn_iff_neg,
    isBackwardHJSubsolutionOn_iff_evolutive_timeReversal T]

/-- **Exact time-reversal equivalence (solutions)** for backward-time Hamilton–Jacobi equations. -/
theorem isBackwardHJSolutionOn_iff_evolutive_timeReversal {F : E → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (T : ℝ) :
    IsBackwardHJSolutionOn F I Ω u ↔
      IsEvolutiveHJSolutionOn F ((fun s ↦ T - s) ⁻¹' I) Ω (fun s x ↦ u (T - s) x) := by
  rw [isBackwardHJSolutionOn_iff, isEvolutiveHJSolutionOn_iff,
    isBackwardHJSubsolutionOn_iff_evolutive_timeReversal T,
    isBackwardHJSupersolutionOn_iff_evolutive_timeReversal T]

private lemma deriv_add_spaceTimeQuad_back {E₀ : Type*} [NormedAddCommGroup E₀]
    (φ : ℝ → E₀ → ℝ) (t₀ : ℝ) (x₀ : E₀)
    (hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀) :
    deriv (fun t ↦ φ t x₀ + ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) t₀ =
      deriv (fun t ↦ φ t x₀) t₀ := by
  have hq : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) 0 t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) ((2 : ℕ) * (t₀ - t₀) ^ (2 - 1) * 1) t₀ :=
      h1.pow 2
    simpa using h2.add_const (‖x₀ - x₀‖ ^ 2)
  exact (hφt.hasDerivAt.add hq).deriv.trans (add_zero _)

private lemma gradient_add_spaceTimeQuad_back (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀) :
    gradient (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      gradient (φ t₀) x₀ := by
  have hsub : HasFDerivAt (fun x : E ↦ x - x₀) (ContinuousLinearMap.id ℝ E) x₀ :=
    (hasFDerivAt_id x₀).sub_const x₀
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using hsub.norm_sq
  have hq : HasFDerivAt (fun x : E ↦ (t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using hnorm.const_add ((t₀ - t₀) ^ 2)
  have htot : fderiv ℝ (fun x ↦ φ t₀ x + ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (fun x ↦ φ t₀ x) x₀ :=
    (hφx.hasFDerivAt.add hq).fderiv.trans (add_zero _)
  simp only [gradient, htot]

/-- **Strict-touching equivalence for `IsBackwardHJSubsolutionOnSet`** on arbitrary
`Q ⊆ ℝ × E`. -/
theorem isBackwardHJSubsolutionOnSet_iff_strict {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOnSet F Q u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesFromAboveOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSubsolutionOnSet_iff]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ h t₀ x₀ φ hφ ht.touchesFromAboveOn, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hquad_cd : ContDiff ℝ ⊤ (fun q : ℝ × E ↦ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) :=
    ((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ Function.uncurry φ q + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.add (hquad_cd.contDiffAt.of_le (by simp))
  have hψ_st : StrictTouchesFromAboveOn Q (Function.uncurry u) (Function.uncurry ψ) (t₀, x₀) := by
    rw [touchesFromAboveOn_iff] at ht
    rw [strictTouchesFromAboveOn_iff]
    refine ⟨ht.1, ?_, ht.2.2.mono fun q hq hne ↦ ?_⟩
    · simp only [ψ, Function.uncurry, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, norm_zero, add_zero]
      simpa [Function.uncurry] using ht.2.1
    · have hne' : q.1 ≠ t₀ ∨ q.2 ≠ x₀ := by
        by_contra hnot
        push Not at hnot
        exact hne (Prod.ext hnot.1 hnot.2)
      have hpos : 0 < (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by
        rcases hne' with htne | hxne
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr htne)) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxne)))
      change u q.1 q.2 < φ q.1 q.2 + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)
      change u q.1 q.2 ≤ φ q.1 q.2 at hq
      linarith
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
      differentiableAt_id.prodMk (differentiableAt_const x₀)
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    have hline : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
      (differentiableAt_const t₀).prodMk differentiableAt_id
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline
  have hres := h t₀ x₀ ψ hψ_cd hψ_st
  rwa [deriv_add_spaceTimeQuad_back φ t₀ x₀ hφt, gradient_add_spaceTimeQuad_back φ t₀ x₀ hφx]
    at hres

/-- **Strict-touching equivalence for `IsBackwardHJSupersolutionOnSet`** on arbitrary
`Q ⊆ ℝ × E`. -/
theorem isBackwardHJSupersolutionOnSet_iff_strict {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOnSet F Q u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesFromBelowOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀) →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSupersolutionOnSet_iff_neg, isBackwardHJSubsolutionOnSet_iff_strict]
  constructor
  · intro h t₀ x₀ φ hφ ht
    have hcd : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
      exact hφ.neg
    have ht' : StrictTouchesFromAboveOn Q (Function.uncurry fun t x ↦ -u t x)
        (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      rw [strictTouchesFromBelowOn_iff_neg] at ht
      simpa only [strictTouchesFromAboveOn_iff, Function.uncurry, Pi.neg_apply] using ht
    have hres := h t₀ x₀ (fun t x ↦ -φ t x) hcd ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg, neg_neg, neg_neg] at hres
    linarith
  · intro h t₀ x₀ φ hφ ht
    have hcd : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
      exact hφ.neg
    have ht' : StrictTouchesFromBelowOn Q (Function.uncurry u)
        (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
      rw [strictTouchesFromBelowOn_iff_neg]
      simpa only [strictTouchesFromAboveOn_iff, Function.uncurry, Pi.neg_apply, neg_neg] using ht
    have hres := h t₀ x₀ (fun t x ↦ -φ t x) hcd ht'
    have hd : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
    have hg : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
    rw [hd, hg] at hres
    linarith

/-- **Strict-touching equivalence for cylindrical `IsBackwardHJSubsolutionOn`**. -/
theorem isBackwardHJSubsolutionOn_iff_strict {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSubsolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardHJSubsolutionOn_iff_onSet, isBackwardHJSubsolutionOnSet_iff_strict]
  simp only [strictTouchesEvoFromAboveOn_iff_strictTouchesFromAboveOn]

/-- **Strict-touching equivalence for cylindrical `IsBackwardHJSupersolutionOn`**. -/
theorem isBackwardHJSupersolutionOn_iff_strict {F : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardHJSupersolutionOn F I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        StrictTouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + F x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardHJSupersolutionOn_iff_onSet, isBackwardHJSupersolutionOnSet_iff_strict]
  simp only [strictTouchesEvoFromBelowOn_iff_strictTouchesFromBelowOn]

/-- Open-subdomain monotonicity for `IsBackwardHJSubsolutionOnSet`. -/
theorem IsBackwardHJSubsolutionOnSet.mono {F : E → E → ℝ} {Q Q' : Set (ℝ × E)} {u : ℝ → E → ℝ}
    (h : IsBackwardHJSubsolutionOnSet F Q u) (hQ' : IsOpen Q') (hsub : Q' ⊆ Q) :
    IsBackwardHJSubsolutionOnSet F Q' u := by
  rw [isBackwardHJSubsolutionOnSet_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  refine h t₀ x₀ φ hφ (touchesFromAboveOn_iff.mpr ⟨hsub ht.1, ht.2.1, ?_⟩)
  have hle := ht.2.2
  rw [nhdsWithin_eq_nhds.mpr (hQ'.mem_nhds ht.1)] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Open-subdomain monotonicity for `IsBackwardHJSupersolutionOnSet`. -/
theorem IsBackwardHJSupersolutionOnSet.mono {F : E → E → ℝ} {Q Q' : Set (ℝ × E)} {u : ℝ → E → ℝ}
    (h : IsBackwardHJSupersolutionOnSet F Q u) (hQ' : IsOpen Q') (hsub : Q' ⊆ Q) :
    IsBackwardHJSupersolutionOnSet F Q' u :=
  isBackwardHJSupersolutionOnSet_iff_neg.mpr
    ((isBackwardHJSupersolutionOnSet_iff_neg.mp h).mono hQ' hsub)

/-- Open-subdomain monotonicity for `IsBackwardHJSolutionOnSet`. -/
theorem IsBackwardHJSolutionOnSet.mono {F : E → E → ℝ} {Q Q' : Set (ℝ × E)} {u : ℝ → E → ℝ}
    (h : IsBackwardHJSolutionOnSet F Q u) (hQ' : IsOpen Q') (hsub : Q' ⊆ Q) :
    IsBackwardHJSolutionOnSet F Q' u :=
  ⟨h.1.mono hQ' hsub, h.2.mono hQ' hsub⟩

/-- Open-subdomain monotonicity for cylindrical `IsBackwardHJSubsolutionOn`. -/
theorem IsBackwardHJSubsolutionOn.mono {F : E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOn F I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSubsolutionOn F I' Ω' u :=
  isBackwardHJSubsolutionOn_iff_onSet.mpr
    ((isBackwardHJSubsolutionOn_iff_onSet.mp h).mono hIΩ' (Set.prod_mono hI hΩ))

/-- Open-subdomain monotonicity for cylindrical `IsBackwardHJSupersolutionOn`. -/
theorem IsBackwardHJSupersolutionOn.mono {F : E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOn F I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSupersolutionOn F I' Ω' u :=
  isBackwardHJSupersolutionOn_iff_onSet.mpr
    ((isBackwardHJSupersolutionOn_iff_onSet.mp h).mono hIΩ' (Set.prod_mono hI hΩ))

/-- Open-subdomain monotonicity for cylindrical `IsBackwardHJSolutionOn`. -/
theorem IsBackwardHJSolutionOn.mono {F : E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardHJSolutionOn F I Ω u) (hIΩ' : IsOpen (I' ×ˢ Ω'))
    (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardHJSolutionOn F I' Ω' u :=
  ⟨h.1.mono hIΩ' hI hΩ, h.2.mono hIΩ' hI hΩ⟩

/-- Congruence of `IsBackwardHJSubsolutionOnSet` under functions and Hamiltonians agreeing on
`Q`. -/
theorem IsBackwardHJSubsolutionOnSet.congr {F₁ F₂ : E → E → ℝ} {Q : Set (ℝ × E)}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOnSet F₁ Q u₁)
    (hF : ∀ q ∈ Q, ∀ p, F₁ q.2 p = F₂ q.2 p) (hu : ∀ q ∈ Q, u₁ q.1 q.2 = u₂ q.1 q.2) :
    IsBackwardHJSubsolutionOnSet F₂ Q u₂ := by
  rw [isBackwardHJSubsolutionOnSet_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  rw [← hF (t₀, x₀) ht.1 (gradient (φ t₀) x₀)]
  refine h t₀ x₀ φ hφ (touchesFromAboveOn_iff.mpr
    ⟨ht.1, (hu (t₀, x₀) ht.1).trans ht.2.1, ?_⟩)
  filter_upwards [ht.2.2, self_mem_nhdsWithin] with q hq hqQ
  change u₁ q.1 q.2 ≤ φ q.1 q.2
  rw [hu q hqQ]
  exact hq

/-- Congruence of `IsBackwardHJSupersolutionOnSet` under functions and Hamiltonians agreeing on
`Q`. -/
theorem IsBackwardHJSupersolutionOnSet.congr {F₁ F₂ : E → E → ℝ} {Q : Set (ℝ × E)}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOnSet F₁ Q u₁)
    (hF : ∀ q ∈ Q, ∀ p, F₁ q.2 p = F₂ q.2 p) (hu : ∀ q ∈ Q, u₁ q.1 q.2 = u₂ q.1 q.2) :
    IsBackwardHJSupersolutionOnSet F₂ Q u₂ := by
  rw [isBackwardHJSupersolutionOnSet_iff_neg] at h ⊢
  exact h.congr (fun q hq p ↦ by rw [hF q hq (-p)]) fun q hq ↦ by rw [hu q hq]

/-- Congruence of `IsBackwardHJSolutionOnSet` under functions and Hamiltonians agreeing on `Q`. -/
theorem IsBackwardHJSolutionOnSet.congr {F₁ F₂ : E → E → ℝ} {Q : Set (ℝ × E)}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSolutionOnSet F₁ Q u₁)
    (hF : ∀ q ∈ Q, ∀ p, F₁ q.2 p = F₂ q.2 p) (hu : ∀ q ∈ Q, u₁ q.1 q.2 = u₂ q.1 q.2) :
    IsBackwardHJSolutionOnSet F₂ Q u₂ :=
  ⟨h.1.congr hF hu, h.2.congr hF hu⟩

/-- Congruence of cylindrical `IsBackwardHJSubsolutionOn` on `I ×ˢ Ω`. -/
theorem IsBackwardHJSubsolutionOn.congr {F₁ F₂ : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSubsolutionOn F₁ I Ω u₁)
    (hF : ∀ x ∈ Ω, ∀ p, F₁ x p = F₂ x p) (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardHJSubsolutionOn F₂ I Ω u₂ :=
  isBackwardHJSubsolutionOn_iff_onSet.mpr <|
    (isBackwardHJSubsolutionOn_iff_onSet.mp h).congr
      (fun q hq p ↦ hF q.2 hq.2 p) (fun q hq ↦ hu q.1 hq.1 q.2 hq.2)

/-- Congruence of cylindrical `IsBackwardHJSupersolutionOn` on `I ×ˢ Ω`. -/
theorem IsBackwardHJSupersolutionOn.congr {F₁ F₂ : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSupersolutionOn F₁ I Ω u₁)
    (hF : ∀ x ∈ Ω, ∀ p, F₁ x p = F₂ x p) (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardHJSupersolutionOn F₂ I Ω u₂ :=
  isBackwardHJSupersolutionOn_iff_onSet.mpr <|
    (isBackwardHJSupersolutionOn_iff_onSet.mp h).congr
      (fun q hq p ↦ hF q.2 hq.2 p) (fun q hq ↦ hu q.1 hq.1 q.2 hq.2)

/-- Congruence of cylindrical `IsBackwardHJSolutionOn` on `I ×ˢ Ω`. -/
theorem IsBackwardHJSolutionOn.congr {F₁ F₂ : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardHJSolutionOn F₁ I Ω u₁)
    (hF : ∀ x ∈ Ω, ∀ p, F₁ x p = F₂ x p) (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardHJSolutionOn F₂ I Ω u₂ :=
  ⟨h.1.congr hF hu, h.2.congr hF hu⟩

/-- Union gluing for `IsBackwardHJSubsolutionOnSet`. -/
theorem IsBackwardHJSubsolutionOnSet.union {F : E → E → ℝ} {Q₁ Q₂ : Set (ℝ × E)} {u : ℝ → E → ℝ}
    (h₁ : IsBackwardHJSubsolutionOnSet F Q₁ u) (h₂ : IsBackwardHJSubsolutionOnSet F Q₂ u) :
    IsBackwardHJSubsolutionOnSet F (Q₁ ∪ Q₂) u := by
  rw [isBackwardHJSubsolutionOnSet_iff]
  intro t₀ x₀ φ hφ ht
  rw [touchesFromAboveOn_iff] at ht
  rcases ht.1 with hq₁ | hq₂
  · exact isBackwardHJSubsolutionOnSet_iff.mp h₁ t₀ x₀ φ hφ (touchesFromAboveOn_iff.mpr
      ⟨hq₁, ht.2.1, ht.2.2.filter_mono (nhdsWithin_mono _ subset_union_left)⟩)
  · exact isBackwardHJSubsolutionOnSet_iff.mp h₂ t₀ x₀ φ hφ (touchesFromAboveOn_iff.mpr
      ⟨hq₂, ht.2.1, ht.2.2.filter_mono (nhdsWithin_mono _ subset_union_right)⟩)

/-- Union gluing for `IsBackwardHJSupersolutionOnSet`. -/
theorem IsBackwardHJSupersolutionOnSet.union {F : E → E → ℝ} {Q₁ Q₂ : Set (ℝ × E)}
    {u : ℝ → E → ℝ}
    (h₁ : IsBackwardHJSupersolutionOnSet F Q₁ u) (h₂ : IsBackwardHJSupersolutionOnSet F Q₂ u) :
    IsBackwardHJSupersolutionOnSet F (Q₁ ∪ Q₂) u :=
  isBackwardHJSupersolutionOnSet_iff_neg.mpr
    ((isBackwardHJSupersolutionOnSet_iff_neg.mp h₁).union
      (isBackwardHJSupersolutionOnSet_iff_neg.mp h₂))

/-- Union gluing for `IsBackwardHJSolutionOnSet`. -/
theorem IsBackwardHJSolutionOnSet.union {F : E → E → ℝ} {Q₁ Q₂ : Set (ℝ × E)} {u : ℝ → E → ℝ}
    (h₁ : IsBackwardHJSolutionOnSet F Q₁ u) (h₂ : IsBackwardHJSolutionOnSet F Q₂ u) :
    IsBackwardHJSolutionOnSet F (Q₁ ∪ Q₂) u :=
  ⟨h₁.1.union h₂.1, h₁.2.union h₂.2⟩

private lemma deriv_eq_and_gradient_eq_of_touchesFromAboveOn_set {Q : Set (ℝ × E)}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hQ : IsOpen Q)
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TouchesFromAboveOn Q (Function.uncurry u) (Function.uncurry φ) (t₀, x₀)) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ ∧
      gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
  rw [touchesFromAboveOn_iff] at ht
  rcases ht with ⟨hq₀, heq, hle⟩
  change u t₀ x₀ = φ t₀ x₀ at heq
  rw [nhdsWithin_eq_nhds.mpr (hQ.mem_nhds hq₀)] at hle
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀) := hu.differentiableAt one_ne_zero
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) := hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hut : DifferentiableAt ℝ (fun t ↦ u t x₀) t₀ := by
    simpa [Function.comp_def] using hu_diff.comp t₀ hline_t
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline_t
  have hux : DifferentiableAt ℝ (fun x ↦ u t₀ x) x₀ := by
    simpa [Function.comp_def] using hu_diff.comp x₀ hline_x
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline_x
  have hmax_t : IsLocalMax (fun t ↦ u t x₀ - φ t x₀) t₀ := by
    have hslice : ∀ᶠ t in 𝓝 t₀, u t x₀ ≤ φ t x₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with t ht_le
    change u t x₀ - φ t x₀ ≤ u t₀ x₀ - φ t₀ x₀
    change u t x₀ ≤ φ t x₀ at ht_le
    linarith [heq]
  have hd_eq : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ := by
    have h0 := hmax_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ u t x₀ - φ t x₀) t₀ =
        deriv (fun t ↦ u t x₀) t₀ - deriv (fun t ↦ φ t x₀) t₀ :=
      (hut.hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  have hmax_x : IsLocalMax (fun x ↦ u t₀ x - φ t₀ x) x₀ := by
    have hslice : ∀ᶠ x in 𝓝 x₀, u t₀ x ≤ φ t₀ x :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with x hx_le
    change u t₀ x - φ t₀ x ≤ u t₀ x₀ - φ t₀ x₀
    linarith [heq]
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ u t₀ x) x₀ := by
    have h0 := hmax_x.fderiv_eq_zero
    have hsub : fderiv ℝ (fun x ↦ u t₀ x - φ t₀ x) x₀ =
        fderiv ℝ (fun x ↦ u t₀ x) x₀ - fderiv ℝ (fun x ↦ φ t₀ x) x₀ :=
      fderiv_sub hux hφx
    exact (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  exact ⟨hd_eq, by simp only [gradient, hf_eq]⟩

/-- **Classical $C^1$ equivalence for `IsBackwardHJSubsolutionOnSet`** on open `Q ⊆ ℝ × E`. -/
theorem isBackwardHJSubsolutionOnSet_iff_classical {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} (hQ : IsOpen Q) (hu : ContDiffOn ℝ 1 (Function.uncurry u) Q) :
    IsBackwardHJSubsolutionOnSet F Q u ↔
      ∀ q ∈ Q, -deriv (fun t ↦ u t q.2) q.1 + F q.2 (gradient (u q.1) q.2) ≤ 0 := by
  rw [isBackwardHJSubsolutionOnSet_iff]
  refine ⟨fun h ⟨t₀, x₀⟩ hq₀ ↦ h t₀ x₀ u (hu.contDiffAt (hQ.mem_nhds hq₀))
    (touchesFromAboveOn_iff.mpr ⟨hq₀, rfl, .of_forall fun _ ↦ le_rfl⟩),
    fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  have hq₀ : (t₀, x₀) ∈ Q := (touchesFromAboveOn_iff.mp ht).1
  obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesFromAboveOn_set hQ
    (hu.contDiffAt (hQ.mem_nhds hq₀)) hφ ht
  rw [hd, hg]
  exact h (t₀, x₀) hq₀

/-- **Classical $C^1$ equivalence for `IsBackwardHJSupersolutionOnSet`** on open `Q ⊆ ℝ × E`. -/
theorem isBackwardHJSupersolutionOnSet_iff_classical {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} (hQ : IsOpen Q) (hu : ContDiffOn ℝ 1 (Function.uncurry u) Q) :
    IsBackwardHJSupersolutionOnSet F Q u ↔
      ∀ q ∈ Q, 0 ≤ -deriv (fun t ↦ u t q.2) q.1 + F q.2 (gradient (u q.1) q.2) := by
  have hu_neg : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ -u t x) Q := by
    change ContDiffOn ℝ 1 (fun q ↦ -Function.uncurry u q) Q
    exact hu.neg
  rw [isBackwardHJSupersolutionOnSet_iff_neg,
    isBackwardHJSubsolutionOnSet_iff_classical hQ hu_neg]
  constructor
  · intro h q hq
    have hres := h q hq
    have hd : deriv (fun t ↦ -u t q.2) q.1 = -deriv (fun t ↦ u t q.2) q.1 := deriv.neg
    have hg : gradient (fun x ↦ -u q.1 x) q.2 = -gradient (u q.1) q.2 := TauCeti.gradient_neg
    rw [hd, hg, neg_neg, neg_neg] at hres
    linarith
  · intro h q hq
    have hres := h q hq
    have hd : deriv (fun t ↦ -u t q.2) q.1 = -deriv (fun t ↦ u t q.2) q.1 := deriv.neg
    have hg : gradient (fun x ↦ -u q.1 x) q.2 = -gradient (u q.1) q.2 := TauCeti.gradient_neg
    rw [hd, hg, neg_neg, neg_neg]
    linarith

/-- **Classical $C^1$ equivalence for `IsBackwardHJSolutionOnSet`** on open `Q ⊆ ℝ × E`. -/
theorem isBackwardHJSolutionOnSet_iff_classical {F : E → E → ℝ} {Q : Set (ℝ × E)}
    {u : ℝ → E → ℝ} (hQ : IsOpen Q) (hu : ContDiffOn ℝ 1 (Function.uncurry u) Q) :
    IsBackwardHJSolutionOnSet F Q u ↔
      ∀ q ∈ Q, -deriv (fun t ↦ u t q.2) q.1 + F q.2 (gradient (u q.1) q.2) = 0 := by
  rw [isBackwardHJSolutionOnSet_iff, isBackwardHJSubsolutionOnSet_iff_classical hQ hu,
    isBackwardHJSupersolutionOnSet_iff_classical hQ hu]
  exact ⟨fun ⟨h1, h2⟩ q hq ↦ le_antisymm (h1 q hq) (h2 q hq),
    fun h ↦ ⟨fun q hq ↦ (h q hq).le, fun q hq ↦ (h q hq).ge⟩⟩

end BackwardHJ

/-! ### Section 3: Non-$C^1$ Stationary Eikonal Cone Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section StationaryWitnesses

private def e1UnitStat : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)

private lemma norm_e1UnitStat : ‖e1UnitStat‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e1UnitStat]

private lemma hasDerivAt_ray_fin1 {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hφ : DifferentiableAt ℝ φ x₀)
    (v : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • v)) ⟪gradient φ x₀, v⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hc : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hφ.hasFDerivAt
  have hres := hc.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • v)) (fderiv ℝ φ x₀ v) 0 at hres
  rwa [← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-- The eikonal cone `q x = 1 - ‖x‖` on `EuclideanSpace ℝ (Fin 1)` is not differentiable at `0`
(hence not $C^1$ on `ball 0 1`). -/
theorem not_differentiableAt_eikonalCone_fin1 :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖x‖) 0 := by
  intro hd
  have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ t • e1UnitStat) 0 :=
    differentiableAt_id.smul_const e1UnitStat
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - |t|) 0 := by
    have h0 : (0 : ℝ) • e1UnitStat = 0 := zero_smul ℝ e1UnitStat
    have hc := (h0 ▸ hd).comp (0 : ℝ) hlin
    refine hc.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp [norm_smul, norm_e1UnitStat, Real.norm_eq_abs]
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hsub := (differentiableAt_const (1 : ℝ)).sub hcomp
    refine hsub.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    change |t| = (1 : ℝ) - (1 - |t|)
    ring
  have h1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ habs.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).congr_of_mem (fun _ hy ↦ abs_of_nonneg hy) Set.self_mem_Ici
  have h2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
    (uniqueDiffOn_Iic _ _ Set.self_mem_Iic).eq_deriv _ habs.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).neg.congr_of_mem (fun _ hy ↦ abs_of_nonpos hy) Set.self_mem_Iic
  linarith

/-- **Non-$C^1$ viscosity solution witness**: the cone `q x = 1 - ‖x‖` on
`EuclideanSpace ℝ (Fin 1)` is a stationary Hamilton–Jacobi viscosity solution of the eikonal
equation `‖∇q‖ - 1 = 0` on `Metric.ball 0 1`. -/
theorem isStationaryHJSolutionOn_eikonalCone_fin1 :
    IsStationaryHJSolutionOn (fun (_ : EuclideanSpace ℝ (Fin 1)) p ↦ ‖p‖ - 1) (Metric.ball 0 1)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖x‖) := by
  rw [isStationaryHJSolutionOn_iff]
  constructor
  · rw [isStationaryHJSubsolutionOn_iff]
    intro x₀ φ hφ ht
    rw [touchesFromAboveOn_iff] at ht
    rcases ht with ⟨hx₀, heq, hle⟩
    rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hx₀)] at hle
    have hφ_diff : DifferentiableAt ℝ φ x₀ := hφ.differentiableAt one_ne_zero
    have hdir : ∀ v : EuclideanSpace ℝ (Fin 1), -‖v‖ ≤ ⟪gradient φ x₀, v⟫_ℝ := fun v ↦ by
      have hsl : Tendsto (slope (fun s : ℝ ↦ φ (x₀ + s • v)) 0) (𝓝[>] 0)
          (𝓝 ⟪gradient φ x₀, v⟫_ℝ) :=
        (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_ray_fin1 hφ_diff v)).mono_left
          (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
      have hline_cont : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 := by fun_prop
      have hle_ray : ∀ᶠ t : ℝ in 𝓝[>] 0, -‖v‖ ≤ slope (fun s : ℝ ↦ φ (x₀ + s • v)) 0 t := by
        filter_upwards [self_mem_nhdsWithin,
          (hline_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by simpa using hle)] with t ht_pos ht_le
        have hpos : 0 < t := ht_pos
        have h1 : ‖x₀ + t • v‖ ≤ ‖x₀‖ + t * ‖v‖ := by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] using norm_add_le x₀ (t • v)
        rw [slope_def_field]
        simp only [zero_smul, add_zero, sub_zero]
        have hdiv : -(t * ‖v‖) / t ≤ (φ (x₀ + t • v) - φ x₀) / t :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
        rwa [neg_div, mul_div_cancel_left₀ ‖v‖ hpos.ne'] at hdiv
      have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact ge_of_tendsto hsl hle_ray
    have hself := hdir (-gradient φ x₀)
    rw [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq] at hself
    by_cases hp0 : ‖gradient φ x₀‖ = 0
    · linarith
    · have hp_pos : 0 < ‖gradient φ x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
      nlinarith
  · rw [isStationaryHJSupersolutionOn_iff]
    intro x₀ φ hφ ht
    rw [touchesFromBelowOn_iff] at ht
    rcases ht with ⟨hx₀, heq, hle⟩
    rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hx₀)] at hle
    have hφ_diff : DifferentiableAt ℝ φ x₀ := hφ.differentiableAt one_ne_zero
    have hslope_lim : ∀ v : EuclideanSpace ℝ (Fin 1),
        Tendsto (slope (fun s : ℝ ↦ φ (x₀ + s • v)) 0) (𝓝[>] 0) (𝓝 ⟪gradient φ x₀, v⟫_ℝ) :=
      fun v ↦ (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_ray_fin1 hφ_diff v)).mono_left
        (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    by_cases hx0 : x₀ = 0
    · subst hx0
      have hray0 : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = 1 → ⟪gradient φ 0, u⟫_ℝ ≤ -1 :=
        fun u hu ↦ by
          have hline_cont :
              ContinuousAt (fun t : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1)) + t • u) 0 := by fun_prop
          refine le_of_tendsto (hslope_lim u) ?_
          filter_upwards [self_mem_nhdsWithin,
            (hline_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by simpa using hle)] with t ht_pos ht_le
          have hpos : 0 < t := ht_pos
          rw [slope_def_field]
          simp only [zero_add, zero_smul, sub_zero] at ht_le ⊢
          rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hpos] at ht_le
          rw [norm_zero, sub_zero] at heq
          exact (div_le_iff₀ hpos).mpr (by linarith)
      have h1 := hray0 e1UnitStat norm_e1UnitStat
      have h2 := hray0 (-e1UnitStat) (by simp [norm_e1UnitStat])
      rw [inner_neg_right] at h2
      linarith
    · have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
      let e : EuclideanSpace ℝ (Fin 1) := ‖x₀‖⁻¹ • x₀
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      have h1 : ⟪gradient φ x₀, e⟫_ℝ ≤ -1 := by
        have hline_cont : ContinuousAt (fun t : ℝ ↦ x₀ + t • e) 0 := by fun_prop
        refine le_of_tendsto (hslope_lim e) ?_
        filter_upwards [self_mem_nhdsWithin,
          (hline_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by simpa using hle)] with t ht_pos ht_le
        have hpos : 0 < t := ht_pos
        have hnorm_add : ‖x₀ + t • e‖ = ‖x₀‖ + t := by
          have hsmul : x₀ + t • e = (1 + t * ‖x₀‖⁻¹) • x₀ := by
            dsimp [e]; rw [smul_smul, add_smul, one_smul]
          have hc_pos : 0 < 1 + t * ‖x₀‖⁻¹ := by positivity
          rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, add_mul, one_mul,
            mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
        rw [slope_def_field]
        simp only [zero_smul, add_zero, sub_zero]
        rw [hnorm_add] at ht_le
        exact (div_le_iff₀ hpos).mpr (by linarith)
      have hcs : |⟪gradient φ x₀, e⟫_ℝ| ≤ ‖gradient φ x₀‖ := by
        simpa [he_norm] using abs_real_inner_le_norm (gradient φ x₀) e
      have hge1 : 1 ≤ |⟪gradient φ x₀, e⟫_ℝ| := by rw [abs_of_neg (by linarith)]; linarith
      linarith

/-- **Sharpness witness (sign irreversibility)**: the negated cone `-q x = ‖x‖ - 1` fails to be a
stationary viscosity supersolution (and hence is not a stationary viscosity solution) of
`‖∇w‖ - 1 = 0` on `Metric.ball 0 1`. -/
theorem not_isStationaryHJSolutionOn_neg_eikonalCone_fin1 :
    ¬ IsStationaryHJSolutionOn (fun (_ : EuclideanSpace ℝ (Fin 1)) p ↦ ‖p‖ - 1) (Metric.ball 0 1)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ - 1) := by
  intro hsol
  have hsup := isStationaryHJSupersolutionOn_iff.mp (isStationaryHJSolutionOn_iff.mp hsol).2
  have htouch : TouchesFromBelowOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ - 1)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ)) 0 := by
    rw [touchesFromBelowOn_iff]
    refine ⟨Metric.mem_ball_self one_pos, by simp, .of_forall fun y ↦ ?_⟩
    linarith [norm_nonneg y]
  have hbad := hsup 0 (fun _ ↦ -1) contDiffAt_const htouch
  have hg : gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ)) 0 = 0 := by
    simp [gradient]
  rw [hg, norm_zero] at hbad
  linarith

end StationaryWitnesses

end Viscosity
