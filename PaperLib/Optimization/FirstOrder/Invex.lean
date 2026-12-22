/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.Preinvex
public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# First-Order Differentiable Invexity and Stationarity-Optimality Equivalence

This module develops Hanson's first-order differentiable invexity on real normed vector spaces and
the Craven–Glover / Ben-Israel–Mond stationarity characterization under standard Lean axioms:

1. **Core API**: `Optimization.IsInvexWrtOn` and `Optimization.IsInvexOn` via within-domain Fréchet
   derivatives `fderivWithin`, together with open-domain characterizations.
2. **Preinvexity & convexity bridges**: `Optimization.IsPreinvexOn.isInvexWrtOn` and
   `Optimization.ConvexOn.isInvexWrtOn_sub`.
3. **Stationarity-optimality equivalence**: `Optimization.isInvexOn_iff_stationary_isMinOn`,
   local-to-global optimality, and strict uniqueness from a unique stationary global minimizer.
4. **Closure calculus**: constant shifts, shared-bifunction sums, nonnegative scalings, separable
   Cartesian-product sums, and pullbacks along continuous linear equivalences.
5. **Non-convex invex models**: complete optimality, boundary/infinity blow-up, stationarity,
   invexity, and non-convexity theory for `x ↦ a * Real.log x + b / x` on `(0, +∞)` and
   `X ↦ a * Real.log X.det + b * (X⁻¹ * P).trace` on `Optimization.spdCone n`.

## References

* Diyou Liu, Mohammad Khosravi, *Probabilistic Formulations for System Identification of Linear
  Dynamics with Bilinear Observation Models*, arXiv:2502.15667 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Optimization

/-! ### 1–4a. Core API, Preinvex/Convex Bridges, Stationarity, and Single-Space Closure -/

section NormedSpaceTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order differentiable invexity of `f : E → ℝ` on `s` with respect to `η : E → E → E`:
`f` is differentiable within `s` at every `x ∈ s` and `fderivWithin ℝ f s x (η y x) ≤ f y - f x`
for all `x, y ∈ s`. -/
def IsInvexWrtOn (η : E → E → E) (s : Set E) (f : E → ℝ) : Prop :=
  (∀ x ∈ s, DifferentiableWithinAt ℝ f s x) ∧
    ∀ x ∈ s, ∀ y ∈ s, fderivWithin ℝ f s x (η y x) ≤ f y - f x

/-- First-order differentiable invexity of `f : E → ℝ` on `s`: there exists `η : E → E → E` with
`IsInvexWrtOn η s f`. -/
def IsInvexOn (s : Set E) (f : E → ℝ) : Prop := ∃ η : E → E → E, IsInvexWrtOn η s f

theorem isInvexWrtOn_def {η : E → E → E} {s : Set E} {f : E → ℝ} :
    IsInvexWrtOn η s f ↔ (∀ x ∈ s, DifferentiableWithinAt ℝ f s x) ∧
      ∀ x ∈ s, ∀ y ∈ s, fderivWithin ℝ f s x (η y x) ≤ f y - f x := Iff.rfl

theorem isInvexOn_def {s : Set E} {f : E → ℝ} :
    IsInvexOn s f ↔ ∃ η : E → E → E, IsInvexWrtOn η s f := Iff.rfl

theorem IsInvexWrtOn.differentiableWithinAt {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) {x : E} (hx : x ∈ s) : DifferentiableWithinAt ℝ f s x := hf.1 x hx

theorem IsInvexWrtOn.differentiableOn {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) : DifferentiableOn ℝ f s := hf.1

theorem IsInvexWrtOn.fderivWithin_le_sub {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    fderivWithin ℝ f s x (η y x) ≤ f y - f x := hf.2 x hx y hy

theorem IsInvexWrtOn.isInvexOn {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) : IsInvexOn s f := ⟨η, hf⟩

theorem IsInvexOn.differentiableWithinAt {s : Set E} {f : E → ℝ}
    (hf : IsInvexOn s f) {x : E} (hx : x ∈ s) : DifferentiableWithinAt ℝ f s x :=
  let ⟨_, h⟩ := hf; h.differentiableWithinAt hx

theorem IsInvexOn.differentiableOn {s : Set E} {f : E → ℝ} (hf : IsInvexOn s f) :
    DifferentiableOn ℝ f s := fun _ hx ↦ hf.differentiableWithinAt hx

/-- On an open set `s`, `IsInvexWrtOn η s f` is equivalent to ambient Fréchet differentiability on
`s` together with `fderiv ℝ f x (η y x) ≤ f y - f x` for all `x, y ∈ s`. -/
theorem isInvexWrtOn_iff_of_isOpen {η : E → E → E} {s : Set E} {f : E → ℝ} (hs : IsOpen s) :
    IsInvexWrtOn η s f ↔ (∀ x ∈ s, DifferentiableAt ℝ f x) ∧
      ∀ x ∈ s, ∀ y ∈ s, fderiv ℝ f x (η y x) ≤ f y - f x := by
  rw [isInvexWrtOn_def]
  refine and_congr (forall₂_congr fun x hx ↦
    ⟨fun h ↦ h.differentiableAt (hs.mem_nhds hx), fun h ↦ h.differentiableWithinAt⟩)
    (forall₂_congr fun x hx ↦ forall₂_congr fun _ _ ↦ ?_)
  rw [fderivWithin_of_isOpen hs hx]

/-- On an open set `s`, `IsInvexOn s f` reduces to ambient Fréchet derivatives `fderiv ℝ f x`. -/
theorem isInvexOn_iff_of_isOpen {s : Set E} {f : E → ℝ} (hs : IsOpen s) :
    IsInvexOn s f ↔ ∃ η : E → E → E, (∀ x ∈ s, DifferentiableAt ℝ f x) ∧
      ∀ x ∈ s, ∀ y ∈ s, fderiv ℝ f x (η y x) ≤ f y - f x := by
  rw [isInvexOn_def]; exact exists_congr fun _ ↦ isInvexWrtOn_iff_of_isOpen hs

theorem IsInvexWrtOn.differentiableAt {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) (hs : IsOpen s) {x : E} (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  ((isInvexWrtOn_iff_of_isOpen hs).mp hf).1 x hx

theorem IsInvexWrtOn.fderiv_le_sub {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) (hs : IsOpen s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    fderiv ℝ f x (η y x) ≤ f y - f x := ((isInvexWrtOn_iff_of_isOpen hs).mp hf).2 x hx y hy

theorem IsInvexOn.differentiableAt {s : Set E} {f : E → ℝ}
    (hf : IsInvexOn s f) (hs : IsOpen s) {x : E} (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  let ⟨_, h⟩ := hf; h.differentiableAt hs hx

/-- Every within-domain differentiable `η`-preinvex function `f : E → ℝ` on `s` is `η`-invex. -/
theorem IsPreinvexOn.isInvexWrtOn {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hpre : _root_.IsPreinvexOn ℝ η s f) (hd : ∀ x ∈ s, DifferentiableWithinAt ℝ f s x) :
    IsInvexWrtOn η s f := by
  refine ⟨hd, fun x hx y hy ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ x + t • η y x
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_deriv : HasDerivWithinAt γ (η y x) (Icc (0 : ℝ) 1) 0 := by
    have h1 : HasDerivAt γ (η y x) 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (η y x)).const_add x
    exact h1.hasDerivWithinAt
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f s x) s (γ 0) :=
    hγ0.symm ▸ (hd x hx).hasFDerivWithinAt
  have hcomp : HasDerivWithinAt (f ∘ γ) (fderivWithin ℝ f s x (η y x)) (Ioi (0 : ℝ)) 0 :=
    (hfd.comp_hasDerivWithinAt 0 hγ_deriv fun t ht ↦ hpre.1 hx hy ht.1 ht.2).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hcomp) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hbound := hpre.le_sub_mul_add_mul hx hy ht.1.le ht.2.le
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero, hγ0, div_le_iff₀ ht.1]
  dsimp only [γ]; linarith

theorem IsPreinvexOn.isInvexOn {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hpre : _root_.IsPreinvexOn ℝ η s f) (hd : ∀ x ∈ s, DifferentiableWithinAt ℝ f s x) :
    IsInvexOn s f := (IsPreinvexOn.isInvexWrtOn hpre hd).isInvexOn

/-- Every within-domain differentiable convex function on `s` is invex wrt `(y, x) ↦ y - x`. -/
theorem ConvexOn.isInvexWrtOn_sub {s : Set E} {f : E → ℝ}
    (hconv : _root_.ConvexOn ℝ s f) (hd : ∀ x ∈ s, DifferentiableWithinAt ℝ f s x) :
    IsInvexWrtOn (fun y x ↦ y - x) s f :=
  IsPreinvexOn.isInvexWrtOn (isPreinvexOn_sub_iff_convexOn.mpr hconv) hd

theorem ConvexOn.isInvexOn {s : Set E} {f : E → ℝ}
    (hconv : _root_.ConvexOn ℝ s f) (hd : ∀ x ∈ s, DifferentiableWithinAt ℝ f s x) :
    IsInvexOn s f := (ConvexOn.isInvexWrtOn_sub hconv hd).isInvexOn

/-- Any `x ∈ s` with `fderivWithin ℝ f s x = 0` globally minimizes an `η`-invex function `f`. -/
theorem IsInvexWrtOn.isMinOn_of_fderivWithin_eq_zero {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) {x : E} (hx : x ∈ s) (h0 : fderivWithin ℝ f s x = 0) :
    IsMinOn f s x := fun _ hy ↦ by
  have hle := hf.fderivWithin_le_sub hx hy
  rw [h0, zero_apply] at hle; exact sub_nonneg.mp hle

theorem IsInvexOn.isMinOn_of_fderivWithin_eq_zero {s : Set E} {f : E → ℝ}
    (hf : IsInvexOn s f) {x : E} (hx : x ∈ s) (h0 : fderivWithin ℝ f s x = 0) :
    IsMinOn f s x := let ⟨_, h⟩ := hf; h.isMinOn_of_fderivWithin_eq_zero hx h0

theorem IsInvexWrtOn.isMinOn_of_fderiv_eq_zero {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) (hs : IsOpen s) {x : E} (hx : x ∈ s) (h0 : fderiv ℝ f x = 0) :
    IsMinOn f s x :=
  hf.isMinOn_of_fderivWithin_eq_zero hx ((fderivWithin_of_isOpen hs hx).trans h0)

theorem IsInvexOn.isMinOn_of_fderiv_eq_zero {s : Set E} {f : E → ℝ}
    (hf : IsInvexOn s f) (hs : IsOpen s) {x : E} (hx : x ∈ s) (h0 : fderiv ℝ f x = 0) :
    IsMinOn f s x := let ⟨_, h⟩ := hf; h.isMinOn_of_fderiv_eq_zero hs hx h0

theorem IsInvexOn.isMinOn_of_isLocalMin {s : Set E} {f : E → ℝ}
    (hf : IsInvexOn s f) (hs : IsOpen s) {x : E} (hx : x ∈ s) (hloc : IsLocalMin f x) :
    IsMinOn f s x := hf.isMinOn_of_fderiv_eq_zero hs hx hloc.fderiv_eq_zero

theorem IsInvexOn.isMinOn_of_isLocalMinOn {s : Set E} {f : E → ℝ}
    (hf : IsInvexOn s f) (hs : IsOpen s) {x : E} (hx : x ∈ s) (hloc : IsLocalMinOn f s x) :
    IsMinOn f s x := hf.isMinOn_of_isLocalMin hs hx (hloc.isLocalMin (hs.mem_nhds hx))

/-- **Craven–Glover / Ben-Israel–Mond stationarity characterization**: on an open set `s`, a
Fréchet-differentiable `f : E → ℝ` is invex on `s` iff every stationary point in `s` globally
minimizes `f` on `s`. -/
theorem isInvexOn_iff_stationary_isMinOn {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    IsInvexOn s f ↔ ∀ x ∈ s, fderiv ℝ f x = 0 → IsMinOn f s x := by
  refine ⟨fun hinv x hx h0 ↦ hinv.isMinOn_of_fderiv_eq_zero hs hx h0, fun hstat ↦ ?_⟩
  classical
  rw [isInvexOn_iff_of_isOpen hs]
  let η : E → E → E := fun y x ↦
    if h : ∃ v : E, fderiv ℝ f x v ≠ 0 then ((f y - f x) / fderiv ℝ f x h.choose) • h.choose else 0
  refine ⟨η, hf, fun x hx y hy ↦ ?_⟩
  dsimp only [η]; split_ifs with hex
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hex.choose_spec]
  · push Not at hex; rw [map_zero]
    exact sub_nonneg.mpr (hstat x hx (ContinuousLinearMap.ext hex) hy)

/-- Invexity on an open set `s` from a unique stationary global minimizer `x₀`. -/
theorem IsInvexOn.of_unique_stationary_isMinOn {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {x₀ : E} (hmin : IsMinOn f s x₀) (huniq : ∀ x ∈ s, fderiv ℝ f x = 0 → x = x₀) :
    IsInvexOn s f :=
  (isInvexOn_iff_stationary_isMinOn hs hf).mpr fun x hx h0 ↦ huniq x hx h0 ▸ hmin

/-- Local minimizer characterization when `x₀` is the unique stationary point on open invex `s`. -/
theorem IsInvexOn.isLocalMin_iff_eq_of_unique_stationary {s : Set E} {f : E → ℝ}
    (hinv : IsInvexOn s f) (hs : IsOpen s) {x₀ : E}
    (huniq : ∀ x ∈ s, fderiv ℝ f x = 0 ↔ x = x₀) {x : E} (hx : x ∈ s) :
    IsLocalMin f x ↔ x = x₀ := by
  refine ⟨fun hloc ↦ (huniq x hx).mp hloc.fderiv_eq_zero, ?_⟩
  rintro rfl
  exact (hinv.isMinOn_of_fderiv_eq_zero hs hx ((huniq x hx).mpr rfl)).isLocalMin (hs.mem_nhds hx)

/-- **Unique stationary global minimizer theorem**: if `x₀ ∈ s` globally minimizes `f` on open `s`
and is the unique stationary point on `s`, then `f` is invex on `s`, `x₀` is the unique local
minimizer in `s`, and `x₀` is the strict global minimizer on `s`. -/
theorem unique_isLocalMin_and_strict_min_of_unique_stationary_isMinOn {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {x₀ : E} (hx₀ : x₀ ∈ s) (hmin : IsMinOn f s x₀)
    (huniq : ∀ x ∈ s, fderiv ℝ f x = 0 → x = x₀) :
    IsInvexOn s f ∧ (∀ x ∈ s, IsLocalMin f x ↔ x = x₀) ∧ ∀ y ∈ s, y ≠ x₀ → f x₀ < f y := by
  have hloc₀ : IsLocalMin f x₀ := hmin.isLocalMin (hs.mem_nhds hx₀)
  have hiff : ∀ x ∈ s, fderiv ℝ f x = 0 ↔ x = x₀ := fun x hx ↦
    ⟨huniq x hx, fun h ↦ h ▸ hloc₀.fderiv_eq_zero⟩
  have hinv : IsInvexOn s f := IsInvexOn.of_unique_stationary_isMinOn hs hf hmin huniq
  refine ⟨hinv, fun x hx ↦ hinv.isLocalMin_iff_eq_of_unique_stationary hs hiff hx,
    fun y hy hne ↦ lt_of_le_of_ne (hmin hy) fun heq ↦ hne ?_⟩
  have hminy : IsMinOn f s y := fun z hz ↦ heq ▸ hmin hz
  exact huniq y hy (hminy.isLocalMin (hs.mem_nhds hy)).fderiv_eq_zero

theorem IsInvexWrtOn.add_const {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hf : IsInvexWrtOn η s f) (c : ℝ) : IsInvexWrtOn η s (fun x ↦ f x + c) := by
  refine ⟨fun x hx ↦ (hf.differentiableWithinAt hx).add_const c, fun x hx y hy ↦ ?_⟩
  rw [fderivWithin_add_const]; linarith [hf.fderivWithin_le_sub hx hy]

theorem IsInvexOn.add_const {s : Set E} {f : E → ℝ} (hf : IsInvexOn s f) (c : ℝ) :
    IsInvexOn s (fun x ↦ f x + c) := let ⟨_, h⟩ := hf; (h.add_const c).isInvexOn

theorem IsInvexWrtOn.add {η : E → E → E} {s : Set E} {f g : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsInvexWrtOn η s f) (hg : IsInvexWrtOn η s g) :
    IsInvexWrtOn η s (fun x ↦ f x + g x) := by
  refine ⟨fun x hx ↦ (hf.differentiableWithinAt hx).add (hg.differentiableWithinAt hx),
    fun x hx y hy ↦ ?_⟩
  change fderivWithin ℝ (f + g) s x (η y x) ≤ (f y + g y) - (f x + g x)
  rw [fderivWithin_add (hs x hx) (hf.differentiableWithinAt hx) (hg.differentiableWithinAt hx),
    add_apply]
  linarith [hf.fderivWithin_le_sub hx hy, hg.fderivWithin_le_sub hx hy]

theorem IsInvexWrtOn.smul {η : E → E → E} {s : Set E} {f : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsInvexWrtOn η s f) {c : ℝ} (hc : 0 ≤ c) :
    IsInvexWrtOn η s (fun x ↦ c * f x) := by
  refine ⟨fun x hx ↦ (hf.differentiableWithinAt hx).const_mul c, fun x hx y hy ↦ ?_⟩
  change fderivWithin ℝ (c • f) s x (η y x) ≤ c * f y - c * f x
  rw [fderivWithin_const_smul (hs x hx) (hf.differentiableWithinAt hx) c, smul_apply, smul_eq_mul,
    ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hf.fderivWithin_le_sub hx hy) hc

theorem IsInvexOn.smul {s : Set E} {f : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsInvexOn s f) {c : ℝ} (hc : 0 ≤ c) :
    IsInvexOn s (fun x ↦ c * f x) := let ⟨_, h⟩ := hf; (h.smul hs hc).isInvexOn

end NormedSpaceTheory

/-! ### 4b. Product and Continuous Linear Equivalence Closure -/

section ProductAndEquiv

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Separable Cartesian-product sum closure for `IsInvexWrtOn` on `UniqueDiffOn ℝ` domains. -/
theorem IsInvexWrtOn.prod_add {η₁ : E₁ → E₁ → E₁} {η₂ : E₂ → E₂ → E₂}
    {s₁ : Set E₁} {s₂ : Set E₂} {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
    (hs₁ : UniqueDiffOn ℝ s₁) (hs₂ : UniqueDiffOn ℝ s₂)
    (hf₁ : IsInvexWrtOn η₁ s₁ f₁) (hf₂ : IsInvexWrtOn η₂ s₂ f₂) :
    IsInvexWrtOn (fun q p : E₁ × E₂ ↦ (η₁ q.1 p.1, η₂ q.2 p.2)) (s₁ ×ˢ s₂)
      (fun p ↦ f₁ p.1 + f₂ p.2) := by
  have hprod : ∀ p ∈ s₁ ×ˢ s₂,
      HasFDerivWithinAt (fun r : E₁ × E₂ ↦ f₁ r.1 + f₂ r.2)
        ((fderivWithin ℝ f₁ s₁ p.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
          (fderivWithin ℝ f₂ s₂ p.2).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) (s₁ ×ˢ s₂) p :=
    fun p hp ↦
      ((hf₁.differentiableWithinAt hp.1).hasFDerivWithinAt.comp p
        hasFDerivAt_fst.hasFDerivWithinAt mapsTo_fst_prod).add
      ((hf₂.differentiableWithinAt hp.2).hasFDerivWithinAt.comp p
        hasFDerivAt_snd.hasFDerivWithinAt mapsTo_snd_prod)
  refine ⟨fun p hp ↦ (hprod p hp).differentiableWithinAt, fun p hp q hq ↦ ?_⟩
  rw [(hprod p hp).fderivWithin ((hs₁.prod hs₂) p hp)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  linarith [hf₁.fderivWithin_le_sub hp.1 hq.1, hf₂.fderivWithin_le_sub hp.2 hq.2]

theorem IsInvexOn.prod_add {s₁ : Set E₁} {s₂ : Set E₂} {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
    (hs₁ : UniqueDiffOn ℝ s₁) (hs₂ : UniqueDiffOn ℝ s₂)
    (hf₁ : IsInvexOn s₁ f₁) (hf₂ : IsInvexOn s₂ f₂) :
    IsInvexOn (s₁ ×ˢ s₂) (fun p : E₁ × E₂ ↦ f₁ p.1 + f₂ p.2) :=
  let ⟨_, h₁⟩ := hf₁; let ⟨_, h₂⟩ := hf₂; (h₁.prod_add hs₁ hs₂ h₂).isInvexOn

/-- Pullback of `IsInvexWrtOn` along `e : E₁ ≃L[ℝ] E₂` on an open set `s ⊆ E₂`. -/
theorem IsInvexWrtOn.comp_continuousLinearEquiv {η : E₂ → E₂ → E₂} {s : Set E₂} {f : E₂ → ℝ}
    (hs : IsOpen s) (hf : IsInvexWrtOn η s f) (e : E₁ ≃L[ℝ] E₂) :
    IsInvexWrtOn (fun y x ↦ e.symm (η (e y) (e x))) (e ⁻¹' s) (fun x ↦ f (e x)) := by
  rw [isInvexWrtOn_iff_of_isOpen (hs.preimage e.continuous)]
  have hd : ∀ x ∈ e ⁻¹' s,
      HasFDerivAt (fun z ↦ f (e z)) ((fderiv ℝ f (e x)).comp (e : E₁ →L[ℝ] E₂)) x := fun x hx ↦
    (hf.differentiableAt hs hx).hasFDerivAt.comp x e.hasFDerivAt
  refine ⟨fun x hx ↦ (hd x hx).differentiableAt, fun x hx y hy ↦ ?_⟩
  rw [(hd x hx).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact hf.fderiv_le_sub hs hx hy

theorem IsInvexOn.comp_continuousLinearEquiv {s : Set E₂} {f : E₂ → ℝ}
    (hs : IsOpen s) (hf : IsInvexOn s f) (e : E₁ ≃L[ℝ] E₂) :
    IsInvexOn (e ⁻¹' s) (fun x ↦ f (e x)) :=
  let ⟨_, h⟩ := hf; (h.comp_continuousLinearEquiv hs e).isInvexOn

end ProductAndEquiv

/-! ### 5. Scalar Log-Reciprocal Non-Convex Invex Family -/

/-- Exact Itakura–Saito representation of the scalar log-reciprocal optimality gap. -/
theorem log_add_div_sub_min_eq_mul_logDetScalar {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    (a * Real.log x + b / x) - (a * Real.log (b / a) + a) =
      a * PaperLib.Matrix.logDetScalar ((b / a) / x) := by
  rw [PaperLib.Matrix.logDetScalar_def, Real.log_div (div_pos hb ha).ne' hx.ne']
  have hmul : a * ((b / a) / x) = b / x := by field_simp [ha.ne']
  linarith

/-- Boundary blow-up at `0⁺` for `x ↦ a * Real.log x + b / x` (`a, b > 0`). -/
theorem tendsto_log_add_div_nhdsWithin_zero_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ a * Real.log x + b / x) (𝓝[>] 0) atTop := by
  let k : ℝ := 2 * a / b
  have hk : 0 < k := div_pos (mul_pos zero_lt_two ha) hb
  refine tendsto_atTop_mono' _ ?_
    ((Tendsto.const_mul_atTop (half_pos hb) tendsto_inv_nhdsGT_zero).atTop_add
      (tendsto_const_nhds (x := a - a * Real.log k)))
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hk hx))
  rw [Real.log_inv, Real.log_mul hk.ne' hx.ne'] at hlog
  have hterm : a * (k * x)⁻¹ = (b / 2) * x⁻¹ := by
    dsimp only [k]; field_simp [ha.ne', hb.ne', hx.ne']
  linarith [mul_le_mul_of_nonneg_left hlog ha.le, div_eq_mul_inv b x]

/-- Coercivity at `+∞` for `x ↦ a * Real.log x + b / x` (`a, b > 0`). -/
theorem tendsto_log_add_div_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ a * Real.log x + b / x) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop ha Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; linarith [div_pos hb hx]

/-- Derivative of `x ↦ a * Real.log x + b / x` at `x > 0`. -/
theorem hasDerivAt_log_add_div (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ ↦ a * Real.log z + b / z) (a * x⁻¹ - b / x ^ 2) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ a * Real.log z) (a * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul a
  have h2 : HasDerivAt (fun z : ℝ ↦ b / z) (-(b / x ^ 2)) x :=
    (((hasDerivAt_inv hx.ne').const_mul b).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ div_eq_mul_inv b z)).congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (sub_eq_add_neg _ _).symm

/-- Unique stationary point of `x ↦ a * Real.log x + b / x` on `(0, +∞)`. -/
theorem deriv_log_add_div_eq_zero_iff {a x : ℝ} (b : ℝ) (ha : 0 < a) (hx : 0 < x) :
    deriv (fun z : ℝ ↦ a * Real.log z + b / z) x = 0 ↔ x = b / a := by
  rw [(hasDerivAt_log_add_div a b hx).deriv,
    show a * x⁻¹ - b / x ^ 2 = (a * x - b) / x ^ 2 by field_simp [hx.ne'],
    div_eq_zero_iff, sq_eq_zero_iff]
  refine ⟨fun h ↦ h.elim (fun hs ↦ eq_div_of_mul_eq ha.ne' (by linarith)) (absurd · hx.ne'),
    fun h ↦ Or.inl ?_⟩
  rw [h, mul_div_cancel₀ _ ha.ne', sub_self]

/-- Global optimality of `b / a` for `x ↦ a * Real.log x + b / x` on `(0, +∞)`. -/
theorem isMinOn_log_add_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMinOn (fun x : ℝ ↦ a * Real.log x + b / x) (Ioi 0) (b / a) := fun x (hx : 0 < x) ↦ by
  have hval : a * Real.log (b / a) + b / (b / a) = a * Real.log (b / a) + a := by
    congr 1; field_simp [ha.ne', hb.ne']
  have hnn := mul_nonneg ha.le (PaperLib.Matrix.logDetScalar_nonneg (div_pos (div_pos hb ha) hx))
  change a * Real.log (b / a) + b / (b / a) ≤ a * Real.log x + b / x
  linarith [log_add_div_sub_min_eq_mul_logDetScalar ha hb hx]

/-- Strict global optimality of `b / a` for `x ↦ a * Real.log x + b / x` on `(0, +∞)`. -/
theorem strict_min_log_add_div_Ioi {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hne : x ≠ b / a) :
    a * Real.log (b / a) + a < a * Real.log x + b / x := by
  have hne1 : (b / a) / x ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hx.ne').mp h1).symm
  have hpos := mul_pos ha
    (PaperLib.Matrix.logDetScalar_pos_of_ne_one (div_pos (div_pos hb ha) hx) hne1)
  linarith [log_add_div_sub_min_eq_mul_logDetScalar ha hb hx]

/-- Differentiable invexity of `x ↦ a * Real.log x + b / x` on `(0, +∞)`. -/
theorem isInvexOn_log_add_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsInvexOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ a * Real.log x + b / x) := by
  refine IsInvexOn.of_unique_stationary_isMinOn isOpen_Ioi
    (fun x hx ↦ (hasDerivAt_log_add_div a b hx).differentiableAt)
    (isMinOn_log_add_div_Ioi ha hb) fun x hx h0 ↦ ?_
  have hd : HasDerivAt (fun z : ℝ ↦ a * Real.log z + b / z) 0 x := by
    simpa only [zero_apply] using
      (h0 ▸ (hasDerivAt_log_add_div a b hx).differentiableAt.hasFDerivAt).hasDerivAt
  exact (deriv_log_add_div_eq_zero_iff b ha hx).mp hd.deriv

/-- Genuine non-convexity of `x ↦ a * Real.log x + b / x` on `(0, +∞)` (`a, b > 0`). -/
theorem not_convexOn_log_add_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ _root_.ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ a * Real.log x + b / x) := by
  intro hconv
  let r : ℝ := b / a
  have hr : 0 < r := div_pos hb ha
  have hmid := hconv.2 (show 2 * r ∈ Ioi (0 : ℝ) from mul_pos zero_lt_two hr)
    (show 6 * r ∈ Ioi (0 : ℝ) from mul_pos (by norm_num) hr)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * (2 * r) + (1 / 2 : ℝ) * (6 * r) = 4 * r by ring,
    show b / (2 * r) = a / 2 by dsimp [r]; field_simp [ha.ne', hb.ne'],
    show b / (6 * r) = a / 6 by dsimp [r]; field_simp [ha.ne', hb.ne'],
    show b / (4 * r) = a / 4 by dsimp [r]; field_simp [ha.ne', hb.ne'],
    Real.log_mul (by norm_num) hr.ne', Real.log_mul (by norm_num) hr.ne',
    Real.log_mul (by norm_num) hr.ne'] at hmid
  have hlog : Real.log 2 + Real.log 6 - 2 * Real.log 4 = Real.log (3 / 4 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      show 2 * Real.log 4 = Real.log (4 ^ 2 : ℝ) by rw [Real.log_pow]; norm_num,
      ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlt34 : Real.log (3 / 4 : ℝ) < -1 / 4 :=
    (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hgap : (1 / 2 : ℝ) * (a * (Real.log 2 + Real.log r) + a / 2) +
      (1 / 2 : ℝ) * (a * (Real.log 6 + Real.log r) + a / 6) -
      (a * (Real.log 4 + Real.log r) + a / 4) =
      a * ((1 / 2 : ℝ) * (Real.log 2 + Real.log 6 - 2 * Real.log 4) + 1 / 12) := by ring
  rw [hlog] at hgap
  linarith [mul_neg_of_pos_of_neg ha (show (1 / 2 : ℝ) * Real.log (3 / 4) + 1 / 12 < 0 by linarith)]

/-! ### 6. Positive-Definite Matrix Log-Det + Trace-Inverse Family -/

/-- The open symmetric positive-definite cone inside `selfAdjoint (Matrix n n ℝ)`. -/
def spdCone (n : Type*) : Set (selfAdjoint (Matrix n n ℝ)) :=
  {X : selfAdjoint (Matrix n n ℝ) | (X : Matrix n n ℝ).PosDef}

theorem spdCone_def (n : Type*) :
    spdCone n = {X : selfAdjoint (Matrix n n ℝ) | (X : Matrix n n ℝ).PosDef} := by rfl

@[simp, grind =]
theorem mem_spdCone_iff {n : Type*} {X : selfAdjoint (Matrix n n ℝ)} :
    X ∈ spdCone n ↔ (X : Matrix n n ℝ).PosDef := by rfl

theorem isOpen_spdCone (n : Type*) [Finite n] : IsOpen (spdCone n) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint

theorem convex_spdCone (n : Type*) : Convex ℝ (spdCone n) := fun X hX Y hY a b ha hb hab ↦ by
  change ((a • X + b • Y : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ).PosDef
  rw [AddSubgroup.coe_add, selfAdjoint.val_smul, selfAdjoint.val_smul]
  exact TauCeti.convex_setOfPred_posDef hX hY ha hb hab

/-- The matrix log-determinant plus trace-inverse objective
`X ↦ a * Real.log X.det + b * (X⁻¹ * P).trace` on `selfAdjoint (Matrix n n ℝ)`. -/
def spdLogDetTraceInv {n : Type*} [Fintype n] [DecidableEq n]
    (a b : ℝ) (P : Matrix n n ℝ) (X : selfAdjoint (Matrix n n ℝ)) : ℝ :=
  a * Real.log (X : Matrix n n ℝ).det + b * ((X : Matrix n n ℝ)⁻¹ * P).trace

theorem spdLogDetTraceInv_def {n : Type*} [Fintype n] [DecidableEq n] (a b : ℝ) (P : Matrix n n ℝ) :
    spdLogDetTraceInv a b P = fun X : selfAdjoint (Matrix n n ℝ) ↦
      a * Real.log (X : Matrix n n ℝ).det + b * ((X : Matrix n n ℝ)⁻¹ * P).trace := by rfl

@[simp, grind =]
theorem spdLogDetTraceInv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (a b : ℝ) (P : Matrix n n ℝ) (X : selfAdjoint (Matrix n n ℝ)) :
    spdLogDetTraceInv a b P X =
      a * Real.log (X : Matrix n n ℝ).det + b * ((X : Matrix n n ℝ)⁻¹ * P).trace := by rfl

private def selfAdjointToPiCLM (n : Type*) :
    selfAdjoint (Matrix n n ℝ) →L[ℝ] (n → n → ℝ) where
  toFun X i j := (X : Matrix n n ℝ) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtypeVal

section NormBoundAux

open scoped Matrix.Norms.Elementwise

private lemma abs_entry_le_trace_of_posDef {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (i j : n) : |A i j| ≤ A.trace := by
  classical
  have hdiag : ∀ k : n, 0 ≤ A k k := fun k ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hA.posSemidef.re_dotProduct_nonneg (Pi.single k (1 : ℝ))
  have hsym : A j i = A i j := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
      congrFun (congrFun hA.isHermitian i) j
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (hdiag i)]
    exact Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ i)
  · let ei : n → ℝ := Pi.single i 1
    let ej : n → ℝ := Pi.single j 1
    have hsingle : ∀ (k : n) (v : n → ℝ), Pi.single k (1 : ℝ) ⬝ᵥ v = v k := fun k v ↦ by
      simp [dotProduct, Pi.single_apply]
    have hqp : 0 ≤ (ei + ej) ⬝ᵥ A *ᵥ (ei + ej) := by
      simpa using hA.posSemidef.re_dotProduct_nonneg (ei + ej)
    have hqn : 0 ≤ (ei - ej) ⬝ᵥ A *ᵥ (ei - ej) := by
      simpa using hA.posSemidef.re_dotProduct_nonneg (ei - ej)
    simp only [ei, ej, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_single_one,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, hsingle,
      Matrix.col_apply, hsym] at hqp hqn
    have hpair : A i i + A j j ≤ A.trace := by
      rw [← Finset.sum_pair (f := fun k ↦ A k k) hij, Matrix.trace]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hdiag k
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hpair

private lemma norm_le_trace_of_mem_spdCone {n : Type*} [Fintype n]
    {X : selfAdjoint (Matrix n n ℝ)} (hX : X ∈ spdCone n) : ‖X‖ ≤ (X : Matrix n n ℝ).trace := by
  classical
  have htr : 0 ≤ (X : Matrix n n ℝ).trace := Finset.sum_nonneg fun i _ ↦ by
    simpa [Matrix.diag_apply, dotProduct, Matrix.mulVec, Pi.single_apply] using
      hX.posSemidef.re_dotProduct_nonneg (Pi.single i (1 : ℝ))
  change ‖(X : Matrix n n ℝ)‖ ≤ (X : Matrix n n ℝ).trace
  rw [Matrix.norm_le_iff htr]
  intro i j; rw [Real.norm_eq_abs]; exact abs_entry_le_trace_of_posDef hX i j

end NormBoundAux

section SpdAlgebraAndCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact Stein-loss decomposition of `spdLogDetTraceInv` on `spdCone n`. -/
theorem spdLogDetTraceInv_sub_eq_mul_logDetDiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) {X : selfAdjoint (Matrix n n ℝ)} (hX : X ∈ spdCone n) :
    spdLogDetTraceInv a b P X - (a * Real.log ((b / a) • P).det + a * Fintype.card n) =
      a * PaperLib.Matrix.logDetDiv ((b / a) • P) (X : Matrix n n ℝ) := by
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det (hP.smul (div_pos hb ha)) hX]
  simp only [RCLike.re_to_real, spdLogDetTraceInv_apply, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  rw [Matrix.trace_mul_comm P (X : Matrix n n ℝ)⁻¹]
  have hab : a * (b / a * ((X : Matrix n n ℝ)⁻¹ * P).trace) =
      b * ((X : Matrix n n ℝ)⁻¹ * P).trace := by field_simp [ha.ne']
  linarith

theorem spdLogDetTraceInv_opt_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) {X : selfAdjoint (Matrix n n ℝ)}
    (hX : X ∈ spdCone n) (hopt : (X : Matrix n n ℝ) = (b / a) • P) :
    spdLogDetTraceInv a b P X = a * Real.log ((b / a) • P).det + a * Fintype.card n := by
  have h := spdLogDetTraceInv_sub_eq_mul_logDetDiv ha hb hP hX
  rw [hopt, PaperLib.Matrix.PosDef.logDetDiv_self (hP.smul (div_pos hb ha)), mul_zero,
    sub_eq_zero] at h
  exact h

/-- Global optimality of `(b / a) • P` for `spdLogDetTraceInv a b P` on `spdCone n`. -/
theorem isMinOn_spdLogDetTraceInv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    let X₀ : selfAdjoint (Matrix n n ℝ) :=
      (b / a) • ⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩
    X₀ ∈ spdCone n ∧ IsMinOn (spdLogDetTraceInv a b P) (spdCone n) X₀ := by
  intro X₀
  have hX₀ : X₀ ∈ spdCone n := hP.smul (div_pos hb ha)
  refine ⟨hX₀, fun X hX ↦ ?_⟩
  have hval := spdLogDetTraceInv_opt_val ha hb hP hX₀ rfl
  have hnn := mul_nonneg ha.le
    (PaperLib.Matrix.PosDef.logDetDiv_nonneg (hP.smul (div_pos hb ha)) hX)
  change spdLogDetTraceInv a b P X₀ ≤ spdLogDetTraceInv a b P X
  linarith [spdLogDetTraceInv_sub_eq_mul_logDetDiv ha hb hP hX]

/-- Strict global optimality of `(b / a) • P` for `spdLogDetTraceInv a b P` on `spdCone n`. -/
theorem strict_min_spdLogDetTraceInv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) {X : selfAdjoint (Matrix n n ℝ)}
    (hX : X ∈ spdCone n) (hne : (X : Matrix n n ℝ) ≠ (b / a) • P) :
    a * Real.log ((b / a) • P).det + a * Fintype.card n < spdLogDetTraceInv a b P X := by
  have hpos := mul_pos ha
    (PaperLib.Matrix.PosDef.logDetDiv_pos_of_ne (hP.smul (div_pos hb ha)) hX hne.symm)
  linarith [spdLogDetTraceInv_sub_eq_mul_logDetDiv ha hb hP hX]

/-- **Boundary blow-up on `spdCone n`**: approaching `X₀ ∉ spdCone n` through `spdCone n` sends
`spdLogDetTraceInv a b P` to `+∞`. -/
theorem tendsto_spdLogDetTraceInv_atTop_of_not_posDef {α : Type*} {l : Filter α}
    {f : α → selfAdjoint (Matrix n n ℝ)} {X₀ : selfAdjoint (Matrix n n ℝ)}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P : Matrix n n ℝ} (hP : P.PosDef)
    (hf : Tendsto f l (𝓝 X₀)) (hpd : ∀ᶠ z in l, f z ∈ spdCone n) (hX₀ : X₀ ∉ spdCone n) :
    Tendsto (fun z ↦ spdLogDetTraceInv a b P (f z)) l atTop := by
  let c₀ : ℝ := (2 * a) * Real.log ((b / (2 * a)) • P).det + (2 * a) * Fintype.card n
  have h2a : 0 < 2 * a := mul_pos zero_lt_two ha
  have hneg_log : Tendsto (fun z ↦ -Real.log (f z : Matrix n n ℝ).det) l atTop :=
    Matrix.tendsto_neg_log_det_atTop_of_not_posDef
      (continuous_subtypeVal.continuousAt.tendsto.comp hf) hpd hX₀
  refine tendsto_atTop_mono' _ ?_
    ((Tendsto.const_mul_atTop ha hneg_log).atTop_add (tendsto_const_nhds (x := c₀)))
  filter_upwards [hpd] with z hz
  have hdiff := spdLogDetTraceInv_sub_eq_mul_logDetDiv h2a hb hP hz
  have hnn := mul_nonneg h2a.le
    (PaperLib.Matrix.PosDef.logDetDiv_nonneg (hP.smul (div_pos hb h2a)) hz)
  simp only [spdLogDetTraceInv_apply] at hdiff ⊢; linarith

section OperatorDerivAux

open scoped Matrix.Norms.Operator

private lemma hasFDerivAt_spdLogDetTraceInv_pi (a b : ℝ) (P : Matrix n n ℝ)
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    HasFDerivAt
      (fun M : n → n → ℝ ↦ a * Real.log (Matrix.of M).det + b * ((Matrix.of M)⁻¹ * P).trace)
      (((a • ((⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ :
            Matrix n n ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) A⁻¹))) +
        b • (((⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ :
            Matrix n n ℝ →L[ℝ] ℝ).comp ((ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip P)).comp
          (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) A⁻¹ A⁻¹))).comp
        { (Matrix.ofLinearEquiv ℝ).toLinearMap with cont := by exact continuous_id })
      (fun i j ↦ A i j) := by
  let ofCLM : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    { (Matrix.ofLinearEquiv ℝ).toLinearMap with cont := by exact continuous_id }
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ := ⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩
  let mulP : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip P
  let u : (Matrix n n ℝ)ˣ := Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hinv : HasFDerivAt (fun M : Matrix n n ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) A⁻¹ A⁻¹) A :=
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u).congr_of_eventuallyEq
      (Eventually.of_forall fun M ↦ Matrix.nonsing_inv_eq_ringInverse (A := M))
  have htr_inv := (trCLM.comp mulP).hasFDerivAt.comp A hinv
  exact (((Matrix.hasFDerivAt_log_det_of_posDef hA).const_smul a).fun_add
    (htr_inv.const_smul b)).comp (fun i j ↦ A i j) ofCLM.hasFDerivAt

end OperatorDerivAux

open scoped Matrix.Norms.Elementwise

/-- **Coercivity at infinity on `spdCone n`**: if `‖f z‖ → +∞` in `spdCone n`, then
`spdLogDetTraceInv a b P (f z) → +∞`. -/
theorem tendsto_spdLogDetTraceInv_atTop_of_norm_atTop {α : Type*} {l : Filter α}
    {f : α → selfAdjoint (Matrix n n ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef)
    (hnorm : Tendsto (fun z ↦ ‖f z‖) l atTop) (hpd : ∀ᶠ z in l, f z ∈ spdCone n) :
    Tendsto (fun z ↦ spdLogDetTraceInv a b P (f z)) l atTop := by
  rcases eq_or_neBot l with rfl | hneBot
  · exact tendsto_bot
  · by_cases hne : Nonempty n
    · classical
      have hcard_pos : 0 < Fintype.card n := Fintype.card_pos
      let i₀ : Fin (Fintype.card n) := ⟨0, hcard_pos⟩
      have hX₀ : ((b / a) • P).PosDef := hP.smul (div_pos hb ha)
      let μ₀ : ℝ := hX₀.isHermitian.eigenvalues₀ i₀
      have hμ₀ : 0 < μ₀ := hX₀.isHermitian.posDef_iff_eigenvalues₀_pos.mp hX₀ i₀
      let eigMax : selfAdjoint (Matrix n n ℝ) → ℝ := fun X ↦
        if h : (X : Matrix n n ℝ).PosDef then h.isHermitian.eigenvalues₀ i₀ else 1
      have heig_atTop : Tendsto (fun z ↦ eigMax (f z)) l atTop := by
        refine tendsto_atTop_mono' _ ?_
          (Tendsto.const_mul_atTop (inv_pos.mpr (Nat.cast_pos.mpr hcard_pos)) hnorm)
        filter_upwards [hpd] with z (hz : (f z : Matrix n n ℝ).PosDef)
        rw [show eigMax (f z) = hz.isHermitian.eigenvalues₀ i₀ by simp [eigMax, hz],
          inv_mul_le_iff₀ (Nat.cast_pos.mpr hcard_pos)]
        let e : Fin (Fintype.card n) ≃ n :=
          Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
        have htr : (f z : Matrix n n ℝ).trace = ∑ k, hz.isHermitian.eigenvalues₀ k := by
          have h1 : (f z : Matrix n n ℝ).trace = ∑ j, hz.isHermitian.eigenvalues j := by
            simpa using hz.isHermitian.trace_eq_sum_eigenvalues
          rw [h1, ← Equiv.sum_comp e]
          exact Finset.sum_congr rfl fun k _ ↦ hz.isHermitian.eigenvalues_apply_equivOfCardEq k
        have hsum_le : ∑ k, hz.isHermitian.eigenvalues₀ k ≤
            Fintype.card n * hz.isHermitian.eigenvalues₀ i₀ := by
          calc ∑ k, hz.isHermitian.eigenvalues₀ k
              ≤ ∑ _k : Fin (Fintype.card n), hz.isHermitian.eigenvalues₀ i₀ :=
                Finset.sum_le_sum fun k _ ↦ hz.isHermitian.eigenvalues₀_antitone (Fin.zero_le k)
            _ = Fintype.card n * hz.isHermitian.eigenvalues₀ i₀ := by simp
        exact (norm_le_trace_of_mem_spdCone hz).trans (htr ▸ hsum_le)
      let c₁ : ℝ := a * Real.log ((b / a) • P).det + a * Fintype.card n - a * Real.log μ₀ - a
      refine tendsto_atTop_mono' _ ?_
        (((tendsto_log_add_div_atTop ha (mul_pos ha hμ₀)).comp heig_atTop).atTop_add
          (tendsto_const_nhds (x := c₁)))
      filter_upwards [hpd] with z (hz : (f z : Matrix n n ℝ).PosDef)
      have hsingle : PaperLib.Matrix.logDetScalar (μ₀ / hz.isHermitian.eigenvalues₀ i₀) ≤
          PaperLib.Matrix.logDetDiv ((b / a) • P) (f z : Matrix n n ℝ) :=
        (Finset.single_le_sum (fun k _ ↦ PaperLib.Matrix.logDetScalar_nonneg
          (div_pos (hX₀.isHermitian.posDef_iff_eigenvalues₀_pos.mp hX₀ k)
            (hz.isHermitian.posDef_iff_eigenvalues₀_pos.mp hz k)))
          (Finset.mem_univ i₀)).trans
          (PaperLib.Matrix.PosDef.sum_logDetScalar_eigenvalues₀_div_le_logDetDiv hX₀ hz)
      have hmul := mul_le_mul_of_nonneg_left hsingle ha.le
      have hdiff := spdLogDetTraceInv_sub_eq_mul_logDetDiv ha hb hP hz
      dsimp only [Function.comp_apply]
      rw [show eigMax (f z) = hz.isHermitian.eigenvalues₀ i₀ by simp [eigMax, hz]]
      have hlog : a * PaperLib.Matrix.logDetScalar (μ₀ / hz.isHermitian.eigenvalues₀ i₀) =
          a * Real.log (hz.isHermitian.eigenvalues₀ i₀) +
            (a * μ₀) / hz.isHermitian.eigenvalues₀ i₀ - a * Real.log μ₀ - a := by
        rw [PaperLib.Matrix.logDetScalar_def,
          Real.log_div hμ₀.ne' (hz.isHermitian.posDef_iff_eigenvalues₀_pos.mp hz i₀).ne']
        ring
      linarith
    · have : IsEmpty n := not_nonempty_iff.mp hne
      have hzero : ∀ z, ‖f z‖ = 0 := fun z ↦
        le_antisymm ((Matrix.norm_le_iff le_rfl).mpr fun i ↦ isEmptyElim i) (norm_nonneg _)
      obtain ⟨z, hz⟩ := (hnorm.eventually_ge_atTop 1).exists
      linarith [hzero z]

/-- Fréchet differentiability of `spdLogDetTraceInv a b P` at every `X ∈ spdCone n`. -/
theorem differentiableAt_spdLogDetTraceInv (a b : ℝ) (P : Matrix n n ℝ)
    {X : selfAdjoint (Matrix n n ℝ)} (hX : X ∈ spdCone n) :
    DifferentiableAt ℝ (spdLogDetTraceInv a b P) X := by
  have : ContinuousSMul ℝ (selfAdjoint (Matrix n n ℝ)) := by
    refine ⟨(Topology.IsInducing.mk rfl : Topology.IsInducing
      (Subtype.val : selfAdjoint (Matrix n n ℝ) → Matrix n n ℝ)).continuous_iff.mpr ?_⟩
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
  have hd : HasFDerivAt (spdLogDetTraceInv a b P) _ X :=
    ((hasFDerivAt_spdLogDetTraceInv_pi a b P hX).comp X
      (selfAdjointToPiCLM n).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  exact hd.differentiableAt

/-- Explicit Fréchet derivative of `spdLogDetTraceInv a b P` at `X ∈ spdCone n`. -/
theorem fderiv_spdLogDetTraceInv_apply (a b : ℝ) (P : Matrix n n ℝ)
    {X : selfAdjoint (Matrix n n ℝ)} (hX : X ∈ spdCone n) (H : selfAdjoint (Matrix n n ℝ)) :
    fderiv ℝ (spdLogDetTraceInv a b P) X H =
      a * ((X : Matrix n n ℝ)⁻¹ * (H : Matrix n n ℝ)).trace -
        b * ((X : Matrix n n ℝ)⁻¹ * (H : Matrix n n ℝ) * (X : Matrix n n ℝ)⁻¹ * P).trace := by
  have : ContinuousSMul ℝ (selfAdjoint (Matrix n n ℝ)) := by
    refine ⟨(Topology.IsInducing.mk rfl : Topology.IsInducing
      (Subtype.val : selfAdjoint (Matrix n n ℝ) → Matrix n n ℝ)).continuous_iff.mpr ?_⟩
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
  have hd : HasFDerivAt (spdLogDetTraceInv a b P) _ X :=
    ((hasFDerivAt_spdLogDetTraceInv_pi a b P hX).comp X
      (selfAdjointToPiCLM n).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  rw [DFunLike.congr_fun hd.fderiv H]
  change a * ((X : Matrix n n ℝ)⁻¹ * (H : Matrix n n ℝ)).trace +
    b * (-((X : Matrix n n ℝ)⁻¹ * (H : Matrix n n ℝ) * (X : Matrix n n ℝ)⁻¹) * P).trace = _
  rw [Matrix.neg_mul, Matrix.trace_neg]; ring

/-- Unique stationary point of `spdLogDetTraceInv a b P` on `spdCone n`. -/
theorem fderiv_spdLogDetTraceInv_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) {X : selfAdjoint (Matrix n n ℝ)} (hX : X ∈ spdCone n) :
    fderiv ℝ (spdLogDetTraceInv a b P) X = 0 ↔ (X : Matrix n n ℝ) = (b / a) • P := by
  refine ⟨fun h0 ↦ ?_, fun hopt ↦ ?_⟩
  · set A : Matrix n n ℝ := (X : Matrix n n ℝ)
    set G : Matrix n n ℝ := a • A⁻¹ - b • (A⁻¹ * P * A⁻¹)
    have hAinv_sym : A⁻¹ᵀ = A⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hX.inv.isHermitian
    have hPsym : Pᵀ = P := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian
    have hG_sym : Gᵀ = G := by
      simp only [G, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, hAinv_sym,
        hPsym, Matrix.mul_assoc]
    have hG_sa : IsSelfAdjoint G := by
      rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG_sym
    have hH0 : fderiv ℝ (spdLogDetTraceInv a b P) X ⟨G, hG_sa⟩ = 0 := by rw [h0, zero_apply]
    rw [fderiv_spdLogDetTraceInv_apply a b P hX ⟨G, hG_sa⟩] at hH0
    have hcyc : (A⁻¹ * G * A⁻¹ * P).trace = (A⁻¹ * P * A⁻¹ * G).trace := by
      calc (A⁻¹ * G * A⁻¹ * P).trace = ((A⁻¹ * G) * (A⁻¹ * P)).trace := by simp [Matrix.mul_assoc]
        _ = ((A⁻¹ * P) * (A⁻¹ * G)).trace := Matrix.trace_mul_comm _ _
        _ = (A⁻¹ * P * A⁻¹ * G).trace := by simp [Matrix.mul_assoc]
    have htr_eq : (Gᵀ * G).trace = a * (A⁻¹ * G).trace - b * (A⁻¹ * G * A⁻¹ * P).trace := by
      rw [hG_sym, hcyc]
      simp only [G, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul]
    have hsq0 : ∑ i : n, ∑ j : n, G j i ^ 2 = 0 := by
      have h1 : (Gᵀ * G).trace = ∑ i : n, ∑ j : n, G j i ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      linarith
    have hG0 : G = 0 := by
      ext j i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun m _ ↦ sq_nonneg (G m k)).mp hsq0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (G m i)).mp
        hi0 j (Finset.mem_univ j))
    have hdetA : IsUnit A.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
    have hmul : A * G * A = a • A - b • P := by
      calc A * G * A = a • (A * A⁻¹ * A) - b • ((A * A⁻¹) * P * (A⁻¹ * A)) := by
            simp only [G, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
              Matrix.mul_assoc]
        _ = a • A - b • P := by
            rw [A.mul_nonsing_inv hdetA, A.nonsing_inv_mul hdetA, Matrix.one_mul, Matrix.mul_one,
              Matrix.one_mul]
    rw [hG0, Matrix.mul_zero, Matrix.zero_mul] at hmul
    calc A = a⁻¹ • (a • A) := by rw [inv_smul_smul₀ ha.ne']
      _ = (b / a) • P := by rw [sub_eq_zero.mp hmul.symm, smul_smul, div_eq_inv_mul]
  · obtain ⟨hX₀, hmin₀⟩ := isMinOn_spdLogDetTraceInv ha hb hP
    have hXeq : X = (b / a) • ⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩ :=
      Subtype.ext hopt
    rw [hXeq]
    exact (hmin₀.isLocalMin ((isOpen_spdCone n).mem_nhds hX₀)).fderiv_eq_zero

/-- Differentiable invexity of `spdLogDetTraceInv a b P` on `spdCone n`. -/
theorem isInvexOn_spdLogDetTraceInv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) : IsInvexOn (spdCone n) (spdLogDetTraceInv a b P) := by
  obtain ⟨_, hmin₀⟩ := isMinOn_spdLogDetTraceInv ha hb hP
  refine IsInvexOn.of_unique_stationary_isMinOn (isOpen_spdCone n)
    (fun X hX ↦ differentiableAt_spdLogDetTraceInv a b P hX) hmin₀ fun X hX h0 ↦ ?_
  exact Subtype.ext ((fderiv_spdLogDetTraceInv_eq_zero_iff ha hb hP hX).mp h0)

/-- Local minimizer characterization of `spdLogDetTraceInv a b P` on `spdCone n`. -/
theorem isLocalMin_spdLogDetTraceInv_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) {X : selfAdjoint (Matrix n n ℝ)} (hX : X ∈ spdCone n) :
    IsLocalMin (spdLogDetTraceInv a b P) X ↔ (X : Matrix n n ℝ) = (b / a) • P := by
  let X₀ : selfAdjoint (Matrix n n ℝ) :=
    (b / a) • ⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩
  have hiff : ∀ Y ∈ spdCone n, fderiv ℝ (spdLogDetTraceInv a b P) Y = 0 ↔ Y = X₀ := fun Y hY ↦
    (fderiv_spdLogDetTraceInv_eq_zero_iff ha hb hP hY).trans
      ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  exact ((isInvexOn_spdLogDetTraceInv ha hb hP).isLocalMin_iff_eq_of_unique_stationary
    (isOpen_spdCone n) hiff hX).trans ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩

/-- Genuine non-convexity of `spdLogDetTraceInv a b P` on `spdCone n` when `n` is nonempty. -/
theorem not_convexOn_spdLogDetTraceInv [Nonempty n] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    ¬ _root_.ConvexOn ℝ (spdCone n) (spdLogDetTraceInv a b P) := by
  intro hconv
  have hN : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Ps : selfAdjoint (Matrix n n ℝ) :=
    ⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩
  let ray : ℝ →ₗ[ℝ] selfAdjoint (Matrix n n ℝ) := LinearMap.toSpanSingleton ℝ _ Ps
  have hmaps : MapsTo ray (Ioi (0 : ℝ)) (spdCone n) := fun t (ht : 0 < t) ↦ hP.smul ht
  have hpull : _root_.ConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ spdLogDetTraceInv a b P (ray t)) :=
    ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ by
      have hlin : ray (u • x + v • y) = u • ray x + v • ray y := by
        rw [map_add, map_smul, map_smul]
      dsimp only; rw [hlin]; exact hconv.2 (hmaps hx) (hmaps hy) hu hv huv⟩
  have hcongr : _root_.ConvexOn ℝ (Ioi (0 : ℝ))
      (fun t ↦ (a * Fintype.card n) * Real.log t + (b * Fintype.card n) / t) := by
    refine (hpull.add (convexOn_const (-a * Real.log P.det) (convex_Ioi (0 : ℝ)))).congr
      fun t (ht : 0 < t) ↦ ?_
    have hray : (ray t : Matrix n n ℝ) = t • P := rfl
    have hdetP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
    have hlog : Real.log (t • P).det = Fintype.card n * Real.log t + Real.log P.det := by
      rw [Matrix.det_smul, Real.log_mul (pow_pos ht _).ne' hP.det_pos.ne', Real.log_pow]
    have htr : ((t • P)⁻¹ * P).trace = (Fintype.card n : ℝ) / t := by
      have hinv : (t • P)⁻¹ = t⁻¹ • P⁻¹ := Matrix.inv_eq_right_inv (by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ ht.ne', one_smul, P.mul_nonsing_inv hdetP])
      rw [hinv, Matrix.smul_mul, Matrix.trace_smul, P.nonsing_inv_mul hdetP, Matrix.trace_one,
        smul_eq_mul, div_eq_inv_mul]
    simp only [Pi.add_apply, spdLogDetTraceInv_apply, hray, hlog, htr]; ring
  exact not_convexOn_log_add_div_Ioi (mul_pos ha hN) (mul_pos hb hN) hcongr

end SpdAlgebraAndCalculus

end Optimization
