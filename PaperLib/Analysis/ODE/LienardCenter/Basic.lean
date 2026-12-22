/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Inverse

/-!
# Liénard Solution Predicates, Sabatini Tau, and Cherkas Coordinates

Reusable foundations for scalar Liénard equations `y'' + f(y) y' + g(y) = 0`:
local/global Liénard solution predicates, local phase and isochronous centers, Sabatini's tau
functional, analyticity of primitives, and the real-analytic Cherkas coordinate transformation
with its odd local inverse.

## References

* Olga S. Rozanova, *Criterion of singularity formation for radial solutions of the pressureless
  Euler-Poisson equations in exceptional dimension*, arXiv:2408.13794 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Interval

namespace ODE

/-! ### 1. Liénard Solution Predicates, Centers, and Sabatini's Tau Functional -/

section LienardPredicates

/-- A function `y : ℝ → ℝ` is a **Liénard solution on `S`** for `(f, g)` if there exists
`y' : ℝ → ℝ` with `HasDerivWithinAt y (y' t) S t` and
`HasDerivWithinAt y' (-(f (y t) * y' t + g (y t))) S t` for all `t ∈ S`. -/
def IsLienardSolOn (f g : ℝ → ℝ) (S : Set ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ y' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt y' (-(f (y t) * y' t + g (y t))) S t)

/-- Defining equality for `ODE.IsLienardSolOn`. -/
theorem isLienardSolOn_def (f g : ℝ → ℝ) (S : Set ℝ) (y : ℝ → ℝ) :
    IsLienardSolOn f g S y = (∃ y' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
      (∀ t ∈ S, HasDerivWithinAt y' (-(f (y t) * y' t + g (y t))) S t)) := rfl

/-- Equational characterization of `ODE.IsLienardSolOn`. -/
@[simp, grind =]
theorem isLienardSolOn_iff {f g : ℝ → ℝ} {S : Set ℝ} {y : ℝ → ℝ} :
    IsLienardSolOn f g S y ↔ ∃ y' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
      (∀ t ∈ S, HasDerivWithinAt y' (-(f (y t) * y' t + g (y t))) S t) := Iff.rfl

/-- Restricting a Liénard solution from `S₂` to any subset `S₁ ⊆ S₂`. -/
theorem IsLienardSolOn.mono {f g : ℝ → ℝ} {S₁ S₂ : Set ℝ} {y : ℝ → ℝ}
    (h : IsLienardSolOn f g S₂ y) (hsub : S₁ ⊆ S₂) : IsLienardSolOn f g S₁ y :=
  let ⟨y', hy, hy'⟩ := h
  ⟨y', fun t ht ↦ (hy t (hsub ht)).mono hsub, fun t ht ↦ (hy' t (hsub ht)).mono hsub⟩

/-- Any Liénard solution on `S` is continuous on `S`. -/
theorem IsLienardSolOn.continuousOn {f g : ℝ → ℝ} {S : Set ℝ} {y : ℝ → ℝ}
    (h : IsLienardSolOn f g S y) : ContinuousOn y S :=
  let ⟨_, hy, _⟩ := h; fun t ht ↦ (hy t ht).continuousWithinAt

/-- A function `y : ℝ → ℝ` is a **global Liénard solution** for `(f, g)` on `ℝ`. -/
def IsLienardSol (f g : ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
    (∀ t, HasDerivAt y' (-(f (y t) * y' t + g (y t))) t)

/-- Defining equality for `ODE.IsLienardSol`. -/
theorem isLienardSol_def (f g : ℝ → ℝ) (y : ℝ → ℝ) :
    IsLienardSol f g y = (∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
      (∀ t, HasDerivAt y' (-(f (y t) * y' t + g (y t))) t)) := rfl

/-- Equational characterization of `ODE.IsLienardSol`. -/
@[simp, grind =]
theorem isLienardSol_iff {f g : ℝ → ℝ} {y : ℝ → ℝ} :
    IsLienardSol f g y ↔ ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
      (∀ t, HasDerivAt y' (-(f (y t) * y' t + g (y t))) t) := Iff.rfl

/-- Solving the Liénard equation on `Set.univ` is equivalent to solving it globally on `ℝ`. -/
theorem isLienardSolOn_univ_iff (f g : ℝ → ℝ) (y : ℝ → ℝ) :
    IsLienardSolOn f g univ y ↔ IsLienardSol f g y := by
  simp only [isLienardSolOn_iff, isLienardSol_iff, mem_univ, forall_const, hasDerivWithinAt_univ]

/-- Restricting a global Liénard solution to any subset `S ⊆ ℝ`. -/
theorem IsLienardSol.on {f g : ℝ → ℝ} {y : ℝ → ℝ} (h : IsLienardSol f g y) (S : Set ℝ) :
    IsLienardSolOn f g S y := ((isLienardSolOn_univ_iff f g y).mpr h).mono (subset_univ S)

/-- A global Liénard solution has `HasDerivAt y (deriv y t) t` everywhere on `ℝ`. -/
theorem IsLienardSol.hasDerivAt_deriv {f g : ℝ → ℝ} {y : ℝ → ℝ} (h : IsLienardSol f g y) (t : ℝ) :
    HasDerivAt y (deriv y t) t := let ⟨_, hy, _⟩ := h; (hy t).deriv ▸ hy t

/-- A global Liénard solution satisfies `HasDerivAt (deriv y) (-(f (y t) * deriv y t + g (y t))) t`
for all `t : ℝ`. -/
theorem IsLienardSol.hasDerivAt_second {f g : ℝ → ℝ} {y : ℝ → ℝ} (h : IsLienardSol f g y) (t : ℝ) :
    HasDerivAt (deriv y) (-(f (y t) * deriv y t + g (y t))) t := by
  rcases h with ⟨y', hy, hy'⟩
  have hderiv_eq : deriv y = y' := funext fun s ↦ (hy s).deriv; rw [hderiv_eq]; exact hy' t

/-- Every global Liénard solution is continuous on `ℝ`. -/
theorem IsLienardSol.continuous {f g : ℝ → ℝ} {y : ℝ → ℝ} (h : IsLienardSol f g y) : Continuous y :=
  continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt_deriv t).continuousAt

/-- Every global Liénard solution has continuous derivative on `ℝ`. -/
theorem IsLienardSol.continuous_deriv {f g : ℝ → ℝ} {y : ℝ → ℝ} (h : IsLienardSol f g y) :
    Continuous (deriv y) :=
  continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt_second t).continuousAt

/-- Time-shift invariance of global Liénard solutions. -/
theorem IsLienardSol.comp_add_const {f g : ℝ → ℝ} {y : ℝ → ℝ} (h : IsLienardSol f g y) (τ : ℝ) :
    IsLienardSol f g (fun t ↦ y (t + τ)) :=
  ⟨fun t ↦ deriv y (t + τ),
   fun t ↦ by simpa [Function.comp_def] using
     (h.hasDerivAt_deriv (t + τ)).comp t ((hasDerivAt_id' t).add_const τ),
   fun t ↦ by simpa [Function.comp_def] using
     (h.hasDerivAt_second (t + τ)).comp t ((hasDerivAt_id' t).add_const τ)⟩

/-- Time-reversal odd reflection `t ↦ -y (-t)` preserves global Liénard solutions whose values
remain in an oddness region for `f` and `g`. -/
theorem IsLienardSol.neg_comp_neg_of_odd {f g : ℝ → ℝ} {y : ℝ → ℝ} (h : IsLienardSol f g y)
    (hf_odd : ∀ t, f (-y t) = -f (y t)) (hg_odd : ∀ t, g (-y t) = -g (y t)) :
    IsLienardSol f g (fun t ↦ -y (-t)) :=
  ⟨fun t ↦ deriv y (-t),
   fun t ↦ (((h.hasDerivAt_deriv (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by simp),
   fun t ↦ ((h.hasDerivAt_second (-t)).comp t (hasDerivAt_neg t)).congr_deriv
     (by rw [hf_odd (-t), hg_odd (-t)]; ring)⟩

/-- The origin `(0, 0)` is a **local phase center** for `(f, g)` if every neighborhood of `(0, 0)`
contains a smaller neighborhood such that every nonzero initial state spawns a strictly minimally
periodic global Liénard solution staying inside the outer neighborhood. -/
def IsPhaseCenter (f g : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) → ‖(y₀, v₀)‖ < δ →
    ∃ y : ℝ → ℝ, ∃ T > 0, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
      Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
      ∀ t, ‖(y t, deriv y t)‖ < ε

/-- Defining equality for `ODE.IsPhaseCenter`. -/
theorem isPhaseCenter_def (f g : ℝ → ℝ) :
    IsPhaseCenter f g = (∀ ε > 0, ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) → ‖(y₀, v₀)‖ < δ →
      ∃ y : ℝ → ℝ, ∃ T > 0, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
        Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
        ∀ t, ‖(y t, deriv y t)‖ < ε) := rfl

/-- Equational characterization of `ODE.IsPhaseCenter`. -/
@[simp, grind =]
theorem isPhaseCenter_iff {f g : ℝ → ℝ} :
    IsPhaseCenter f g ↔ ∀ ε > 0, ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) → ‖(y₀, v₀)‖ < δ →
      ∃ y : ℝ → ℝ, ∃ T > 0, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
        Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
        ∀ t, ‖(y t, deriv y t)‖ < ε := Iff.rfl

/-- The origin `(0, 0)` is an **isochronous center** for `(f, g)` if a single period `T > 0`
serves as the strict minimal period of every small nontrivial Liénard orbit near `(0, 0)`. -/
def IsIsochronousCenter (f g : ℝ → ℝ) : Prop :=
  ∃ T > 0, ∀ ε > 0, ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) → ‖(y₀, v₀)‖ < δ →
    ∃ y : ℝ → ℝ, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
      Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
      ∀ t, ‖(y t, deriv y t)‖ < ε

/-- Defining equality for `ODE.IsIsochronousCenter`. -/
theorem isIsochronousCenter_def (f g : ℝ → ℝ) :
    IsIsochronousCenter f g = (∃ T > 0, ∀ ε > 0, ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) →
      ‖(y₀, v₀)‖ < δ → ∃ y : ℝ → ℝ, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
        Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
        ∀ t, ‖(y t, deriv y t)‖ < ε) := rfl

/-- Equational characterization of `ODE.IsIsochronousCenter`. -/
@[simp, grind =]
theorem isIsochronousCenter_iff {f g : ℝ → ℝ} :
    IsIsochronousCenter f g ↔ ∃ T > 0, ∀ ε > 0, ∃ δ > 0, ∀ y₀ v₀ : ℝ, (y₀, v₀) ≠ (0, 0) →
      ‖(y₀, v₀)‖ < δ → ∃ y : ℝ → ℝ, IsLienardSol f g y ∧ y 0 = y₀ ∧ deriv y 0 = v₀ ∧
        Function.Periodic y T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic y T') ∧
        ∀ t, ‖(y t, deriv y t)‖ < ε := Iff.rfl

/-- Every isochronous center is a local phase center. -/
theorem IsIsochronousCenter.isPhaseCenter {f g : ℝ → ℝ} (h : IsIsochronousCenter f g) :
    IsPhaseCenter f g :=
  let ⟨T, hT, h⟩ := h; fun ε hε ↦ let ⟨δ, hδ, h'⟩ := h ε hε
  ⟨δ, hδ, fun y₀ v₀ hne hnorm ↦ let ⟨y, hy⟩ := h' y₀ v₀ hne hnorm; ⟨y, T, hT, hy⟩⟩

/-- **Sabatini's tau functional** `τ(y) = (∫₀ʸ s f(s) ds)² - y³ (g(y) - g'(0) y)`. -/
noncomputable def sabatiniTau (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..y, s * f s) ^ 2 - y ^ 3 * (g y - deriv g 0 * y)

/-- Defining equality for `ODE.sabatiniTau`. -/
theorem sabatiniTau_def (f g : ℝ → ℝ) :
    sabatiniTau f g = fun y ↦ (∫ s in (0 : ℝ)..y, s * f s) ^ 2 - y ^ 3 * (g y - deriv g 0 * y) :=
  rfl

/-- Evaluation formula for `ODE.sabatiniTau`. -/
@[grind =]
theorem sabatiniTau_apply (f g : ℝ → ℝ) (y : ℝ) :
    sabatiniTau f g y = (∫ s in (0 : ℝ)..y, s * f s) ^ 2 - y ^ 3 * (g y - deriv g 0 * y) := rfl

/-- Sabatini's tau functional vanishes at the origin. -/
@[simp] theorem sabatiniTau_zero (f g : ℝ → ℝ) : sabatiniTau f g 0 = 0 := by
  simp [sabatiniTau_apply]

end LienardPredicates

/-! ### 2. Analytic Primitives, Parity, Sabatini Tau Analyticity, and Cherkas Coordinates -/

section AnalyticAndCherkas

/-- If `φ : ℝ → ℝ` is analytic at `0`, then `y ↦ ∫ s in (0 : ℝ)..y, φ s` is analytic at `0`. -/
theorem analyticAt_intervalIntegral_zero {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) :
    AnalyticAt ℝ (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, φ s) 0 := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
  have hL1 : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := .of_forall fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht; refine (L t).opNorm_le_bound zero_le_one fun w ↦ ?_
    change ‖t • w‖ ≤ 1 * ‖w‖; rw [norm_smul, Real.norm_of_nonneg ht.1.le, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg w) ht.2
  refine (analyticAt_id.mul (hφ.intervalIntegral_comp
    (by fun_prop : Continuous L).aestronglyMeasurable hL1)).congr (.of_forall fun y ↦ ?_)
  change y * ∫ t in (0 : ℝ)..1, φ (0 + L t (y - 0)) = ∫ s in (0 : ℝ)..y, φ s
  simp only [L, zero_add, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [intervalIntegral.mul_integral_comp_mul_right, zero_mul, one_mul]

/-- If `φ : ℝ → ℝ` is continuous near `0`, then `y ↦ ∫ s in (0 : ℝ)..y, φ s` has derivative `φ y`
near `0`. -/
theorem hasDerivAt_intervalIntegral_zero {φ : ℝ → ℝ} (hφ : ∀ᶠ y in 𝓝 (0 : ℝ), ContinuousAt φ y) :
    ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, φ s) (φ y) y := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hφ
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with y hy
  have hmem : ∀ s ∈ uIcc (0 : ℝ) y, s ∈ ball (0 : ℝ) r := fun s hs ↦ by
    rw [mem_ball_zero_iff] at hy ⊢; rcases le_total 0 y with hy0 | hy0
    · rw [uIcc_of_le hy0] at hs; rw [Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt ((Real.norm_of_nonneg hy0).symm ▸ hy)
    · rw [uIcc_of_ge hy0] at hs; rw [Real.norm_of_nonpos hs.2]
      exact (neg_le_neg hs.1).trans_lt ((Real.norm_of_nonpos hy0).symm ▸ hy)
  have hc1 : ContinuousOn φ (uIcc 0 y) := fun s hs ↦ (hball s (hmem s hs)).continuousWithinAt
  have hc2 : ContinuousOn φ (ball 0 r) := fun s hs ↦ (hball s hs).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hc1.intervalIntegrable
    (hc2.stronglyMeasurableAtFilter isOpen_ball y hy) (hball y hy)

private lemma mem_uIcc_abs_lt {r y s : ℝ} (hy : |y| < r) (hs : s ∈ uIcc (0 : ℝ) y) : |s| < r := by
  rcases le_total 0 y with hy0 | hy0
  · rw [uIcc_of_le hy0] at hs; rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt (by simpa [abs_of_nonneg hy0] using hy)
  · rw [uIcc_of_ge hy0] at hs; rw [abs_of_nonpos hs.2]
    exact (neg_le_neg hs.1).trans_lt (by simpa [abs_of_nonpos hy0] using hy)

/-- If `φ` is odd on `(-r, r)`, then `y ↦ ∫ s in (0 : ℝ)..y, φ s` is even on `(-r, r)`. -/
theorem intervalIntegral_zero_neg_of_odd {φ : ℝ → ℝ} {r y : ℝ}
    (hodd : ∀ s, |s| < r → φ (-s) = -φ s) (hy : |y| < r) :
    (∫ s in (0 : ℝ)..(-y), φ s) = ∫ s in (0 : ℝ)..y, φ s := by
  have hc : (∫ s in (0 : ℝ)..y, φ (-s)) = -∫ s in (0 : ℝ)..(-y), φ s := by
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have h2 : (∫ s in (0 : ℝ)..y, φ (-s)) = -(∫ s in (0 : ℝ)..y, φ s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s hs ↦ hodd s (mem_uIcc_abs_lt hy hs)
  linarith

/-- If `φ` is even on `(-r, r)`, then `y ↦ ∫ s in (0 : ℝ)..y, φ s` is odd on `(-r, r)`. -/
theorem intervalIntegral_zero_neg_of_even {φ : ℝ → ℝ} {r y : ℝ}
    (heven : ∀ s, |s| < r → φ (-s) = φ s) (hy : |y| < r) :
    (∫ s in (0 : ℝ)..(-y), φ s) = -(∫ s in (0 : ℝ)..y, φ s) := by
  have hc : (∫ s in (0 : ℝ)..y, φ (-s)) = -∫ s in (0 : ℝ)..(-y), φ s := by
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have h2 : (∫ s in (0 : ℝ)..y, φ (-s)) = ∫ s in (0 : ℝ)..y, φ s :=
    intervalIntegral.integral_congr fun s hs ↦ heven s (mem_uIcc_abs_lt hy hs)
  linarith

/-- Sabatini's tau functional is analytic at `0` whenever `f` and `g` are analytic at `0`. -/
theorem analyticAt_sabatiniTau {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (sabatiniTau f g) 0 :=
  ((analyticAt_intervalIntegral_zero (analyticAt_id.mul hf)).pow 2).sub
    ((analyticAt_id.pow 3).mul (hg.sub (analyticAt_const.mul analyticAt_id)))

/-- `Real.sqrt` is real-analytic at every strictly positive real number `c > 0`. -/
theorem analyticAt_real_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  have hpow : AnalyticAt ℝ (fun x : ℝ ↦ √c * (1 + (x - c) / c) ^ ((1 : ℝ) / 2)) c :=
    analyticAt_const.mul
      ((Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt.comp_of_eq
        ((analyticAt_id.sub analyticAt_const).div analyticAt_const hc.ne') (by simp))
  refine hpow.congr ?_
  filter_upwards [Ioi_mem_nhds hc] with x hx
  rw [show 1 + (x - c) / c = x / c by field_simp [hc.ne']; ring, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.div_rpow hx.le hc.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne']

/-- **Cherkas coordinate transformation** associated with a restoring force `g : ℝ → ℝ`:
`u(y) = y * √(2 * dslope (dslope (fun x ↦ ∫₀ˣ g) 0) 0 y)`. -/
noncomputable def cherkasCoord (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  y * √(2 * dslope (dslope (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) 0) 0 y)

/-- Defining equality for `ODE.cherkasCoord`. -/
theorem cherkasCoord_def (g : ℝ → ℝ) : cherkasCoord g =
    fun y ↦ y * √(2 * dslope (dslope (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) 0) 0 y) := rfl

/-- Evaluation formula for `ODE.cherkasCoord`. -/
@[grind =]
theorem cherkasCoord_apply (g : ℝ → ℝ) (y : ℝ) : cherkasCoord g y =
    y * √(2 * dslope (dslope (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) 0) 0 y) := rfl

/-- The Cherkas coordinate vanishes at the origin. -/
@[simp] theorem cherkasCoord_zero (g : ℝ → ℝ) : cherkasCoord g 0 = 0 := by
  simp [cherkasCoord_apply]

private lemma cherkas_h_aux {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0) :
    let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s; let h : ℝ → ℝ := dslope (dslope G 0) 0
    AnalyticAt ℝ G 0 ∧ AnalyticAt ℝ h 0 ∧ (∀ y, G y = y ^ 2 * h y) ∧ 2 * h 0 = deriv g 0 := by
  intro G h; have hG_an : AnalyticAt ℝ G 0 := analyticAt_intervalIntegral_zero hg
  have hh_an : AnalyticAt ℝ h 0 := (hG_an.dslope 0).dslope 0
  have hG_deriv := hasDerivAt_intervalIntegral_zero
    (hg.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt)
  have hG1_0 : dslope G 0 0 = 0 := by rw [dslope_same, hG_deriv.self_of_nhds.deriv, hg0]
  have hG_eq : ∀ y : ℝ, G y = y ^ 2 * h y := fun y ↦ by
    have h1 := sub_smul_dslope G 0 y; have h2 := sub_smul_dslope (dslope G 0) 0 y
    rw [sub_zero, smul_eq_mul, show G 0 = 0 by simp [G], sub_zero] at h1
    rw [sub_zero, smul_eq_mul, hG1_0, sub_zero] at h2
    calc G y = y * dslope G 0 y := h1.symm
      _ = y * (y * h y) := by rw [h2]
      _ = y ^ 2 * h y := by ring
  have hg_eq : ∀ᶠ y in 𝓝 (0 : ℝ), g y = y * (2 * h y + y * deriv h y) := by
    filter_upwards [hG_deriv, hh_an.eventually_analyticAt] with y hyG hyh
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2 * h x) (2 * y * h y + y ^ 2 * deriv h y) y := by
      convert ((hasDerivAt_pow 2 y).mul hyh.differentiableAt.hasDerivAt).congr_deriv ?_ using 1
      ring
    linarith [hyG.unique (hpow.congr_of_eventuallyEq (.of_forall fun x ↦ hG_eq x))]
  have hderiv_g : HasDerivAt (fun y : ℝ ↦ y * (2 * h y + y * deriv h y)) (2 * h 0) 0 := by
    simpa using (hasDerivAt_id' 0).fun_mul ((hh_an.differentiableAt.hasDerivAt.const_mul 2).add
      ((hasDerivAt_id' 0).fun_mul hh_an.deriv.differentiableAt.hasDerivAt))
  exact ⟨hG_an, hh_an, hG_eq, ((hderiv_g.congr_of_eventuallyEq hg_eq).deriv).symm⟩

/-- Analyticity of `cherkasCoord g` at `0` when `g` is analytic at `0`, `g 0 = 0`,
and `0 < deriv g 0`. -/
theorem analyticAt_cherkasCoord {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0)
    (hg'0 : 0 < deriv g 0) : AnalyticAt ℝ (cherkasCoord g) 0 := by
  obtain ⟨-, hh_an, -, hderiv⟩ := cherkas_h_aux hg hg0
  exact analyticAt_id.mul ((analyticAt_real_sqrt (by rw [hderiv]; exact hg'0)).comp
    (analyticAt_const.mul hh_an))

/-- Derivative of the Cherkas coordinate at `0` equals `√(deriv g 0)`. -/
theorem deriv_cherkasCoord_zero {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0)
    (hg'0 : 0 < deriv g 0) : deriv (cherkasCoord g) 0 = √(deriv g 0) := by
  obtain ⟨-, hh_an, -, hderiv⟩ := cherkas_h_aux hg hg0
  let s : ℝ → ℝ := fun y ↦ √(2 * dslope (dslope (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) 0) 0 y)
  have hs_an : AnalyticAt ℝ s 0 :=
    (analyticAt_real_sqrt (by rw [hderiv]; exact hg'0)).comp (analyticAt_const.mul hh_an)
  have hu : HasDerivAt (cherkasCoord g) (1 * s 0 + 0 * deriv s 0) 0 := by
    simpa only [cherkasCoord_def] using (hasDerivAt_id' 0).fun_mul hs_an.differentiableAt.hasDerivAt
  rw [hu.deriv, one_mul, zero_mul, add_zero]; dsimp only [s]; rw [hderiv]

/-- Core germ identities of the Cherkas coordinate transformation `u = cherkasCoord g` near `0`. -/
theorem cherkasCoord_properties {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0) :
    ∀ᶠ y in 𝓝 (0 : ℝ), cherkasCoord g (-y) = -cherkasCoord g y ∧
      (cherkasCoord g y) ^ 2 = 2 * ∫ s in (0 : ℝ)..y, g s ∧
      cherkasCoord g y * deriv (cherkasCoord g) y = g y ∧ 0 < deriv (cherkasCoord g) y := by
  obtain ⟨-, hh_an, hG_eq, hderiv⟩ := cherkas_h_aux hg hg0
  let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  let h : ℝ → ℝ := dslope (dslope G 0) 0; let u : ℝ → ℝ := cherkasCoord g
  have hu_an : AnalyticAt ℝ u 0 := analyticAt_cherkasCoord hg hg0 hg'0
  have hh_pos : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < 2 * h y :=
    (hh_an.continuousAt.const_mul 2).tendsto.eventually (hderiv ▸ Ioi_mem_nhds hg'0)
  have hG_deriv := hasDerivAt_intervalIntegral_zero
    (hg.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt)
  have hu_deriv : ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt u (deriv u y) y :=
    hu_an.eventually_analyticAt.mono fun _ hy ↦ hy.differentiableAt.hasDerivAt
  have hdu_pos : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < deriv u y := hu_an.deriv.continuousAt.tendsto.eventually
    (by rw [deriv_cherkasCoord_zero hg hg0 hg'0]; exact Ioi_mem_nhds (Real.sqrt_pos.mpr hg'0))
  obtain ⟨r, hr, hg_odd_ball⟩ := Metric.eventually_nhds_iff_ball.1 hg_odd
  have hG_even : ∀ᶠ y in 𝓝 (0 : ℝ), G (-y) = G y := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hr] with y hy
    exact intervalIntegral_zero_neg_of_odd (fun s hs ↦ hg_odd_ball s
      (mem_ball_zero_iff.mpr (by simpa [Real.norm_eq_abs] using hs)))
      (by simpa [mem_ball_zero_iff] using hy)
  have hh_even : ∀ᶠ y in 𝓝 (0 : ℝ), h (-y) = h y := by
    filter_upwards [hG_even] with y hy; rcases eq_or_ne y 0 with rfl | hne
    · simp
    · have h1 := hG_eq y; have h2 := hG_eq (-y); dsimp only [G, h] at hy h1 h2 ⊢
      rw [hy, h1, neg_sq] at h2; exact mul_left_cancel₀ (pow_ne_zero 2 hne) h2.symm
  filter_upwards [hh_pos, hh_pos.eventually_nhds, hG_deriv, hu_deriv, hdu_pos, hh_even] with
    y hy_pos hy_pos_ev hyG hyu hydu hyh
  have hu_sq : u y ^ 2 = 2 * G y := by
    dsimp only [u, G, h]; rw [cherkasCoord_apply, mul_pow, Real.sq_sqrt hy_pos.le]
    have h1 := hG_eq y; dsimp only [G, h] at h1; rw [h1]; ring
  have hu_sq_ev : (fun x ↦ 2 * G x) =ᶠ[𝓝 y] (fun x ↦ u x ^ 2) := by
    filter_upwards [hy_pos_ev] with x hx
    dsimp only [u, G, h]; rw [cherkasCoord_apply, mul_pow, Real.sq_sqrt hx.le]
    have h1 := hG_eq x; dsimp only [G, h] at h1; rw [h1]; ring
  have hu_ode : u y * deriv u y = g y := by
    have h_lhs : HasDerivAt (fun x ↦ u x ^ 2) (2 * u y * deriv u y) y := by
      convert (hyu.pow 2).congr_deriv ?_ using 1; ring
    linarith [(h_lhs.congr_of_eventuallyEq hu_sq_ev).unique (hyG.const_mul 2)]
  have hu_odd_y : u (-y) = -u y := by
    dsimp only [u]; rw [cherkasCoord_apply, cherkasCoord_apply]
    change (-y) * √(2 * h (-y)) = -(y * √(2 * h y)); rw [hyh]; ring
  exact ⟨hu_odd_y, hu_sq, hu_ode, hydu⟩

/-- **Odd analytic local inverse** of the Cherkas coordinate `u = cherkasCoord g` inside any
prescribed neighborhood of `0`. -/
theorem exists_cherkasInverse {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0)
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ (φ : ℝ → ℝ) (r₁ u₀ M_φ : ℝ), 0 < r₁ ∧ r₁ ≤ r_max ∧ 0 < u₀ ∧ 0 ≤ M_φ ∧
      AnalyticAt ℝ φ 0 ∧ φ 0 = 0 ∧
      (∀ y ∈ Icc (-r₁) r₁, cherkasCoord g (-y) = -cherkasCoord g y ∧
        (cherkasCoord g y) ^ 2 = 2 * ∫ s in (0 : ℝ)..y, g s ∧
        cherkasCoord g y * deriv (cherkasCoord g) y = g y ∧
        HasDerivAt (cherkasCoord g) (deriv (cherkasCoord g) y) y ∧
        0 < deriv (cherkasCoord g) y ∧ φ (cherkasCoord g y) = y) ∧
      (∀ w ∈ Icc (-u₀) u₀, φ w ∈ Ioo (-r₁) r₁ ∧ cherkasCoord g (φ w) = w ∧
        φ (-w) = -φ w ∧ HasDerivAt φ (deriv φ w) w ∧ 0 < deriv φ w ∧ |deriv φ w| ≤ M_φ) := by
  let u := cherkasCoord g; have hu_an : AnalyticAt ℝ u 0 := analyticAt_cherkasCoord hg hg0 hg'0
  have hdu0_pos : 0 < deriv u 0 := by
    rw [deriv_cherkasCoord_zero hg hg0 hg'0]; exact Real.sqrt_pos.mpr hg'0
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ deriv u 0 * x, invFun := fun x ↦ (deriv u 0)⁻¹ * x
      map_add' := fun x y ↦ mul_add _ _ _
      map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hdu0_pos.ne', one_mul]
      right_inv := fun x ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hdu0_pos.ne', one_mul]
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hL : fderiv ℝ u 0 = (L : ℝ →L[ℝ] ℝ) := by
    ext1; simp [L, hu_an.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  obtain ⟨r_good, hr_good, hball_good⟩ := Metric.eventually_nhds_iff_ball.1
    ((cherkasCoord_properties hg hg_odd hg0 hg'0).and
      (hu_an.eventually_analyticAt.mono fun _ hy ↦ hy.differentiableAt.hasDerivAt))
  obtain ⟨Θ, hΘ_coe, h0_src, hsrc_sub, _, hsymm_an⟩ :=
    hu_an.exists_openPartialHomeomorph hL (ball_mem_nhds 0 (lt_min hr_max hr_good))
  obtain ⟨r₁', hr₁', hball_src⟩ := Metric.isOpen_iff.1 Θ.open_source 0 h0_src
  let r₁ := r₁' / 2; have hr₁_pos : 0 < r₁ := half_pos hr₁'
  have hIcc_r₁_src : Icc (-r₁) r₁ ⊆ Θ.source := fun y hy ↦ hball_src <| by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hy.1, show r₁ = r₁' / 2 from rfl],
      by linarith [hy.2, show r₁ = r₁' / 2 from rfl]⟩
  have h0_tgt : (0 : ℝ) ∈ Θ.target := by simpa [hΘ_coe, u] using Θ.map_source h0_src
  have h0_symm : Θ.symm 0 = 0 := by simpa [hΘ_coe, u] using Θ.left_inv h0_src
  have hsymm_nhds : ∀ᶠ x in 𝓝 (Θ.symm 0), x ∈ Ioo (-r₁) r₁ := by
    rw [h0_symm]; exact Ioo_mem_nhds (by linarith) hr₁_pos
  obtain ⟨u₀', hu₀', hball_tgt⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.inter_mem
    (Θ.open_target.mem_nhds h0_tgt)
    ((Θ.continuousOn_symm.continuousAt (Θ.open_target.mem_nhds h0_tgt)).tendsto hsymm_nhds))
  let u₀ := u₀' / 2; have hu₀_pos : 0 < u₀ := half_pos hu₀'
  have hIcc_u₀_tgt : ∀ w ∈ Icc (-u₀) u₀, w ∈ Θ.target ∧ Θ.symm w ∈ Ioo (-r₁) r₁ := fun w hw ↦
    hball_tgt w <| by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hw.1, show u₀ = u₀' / 2 from rfl],
        by linarith [hw.2, show u₀ = u₀' / 2 from rfl]⟩
  obtain ⟨M_φ', hM_φ'⟩ := isCompact_Icc.exists_bound_of_continuousOn (fun w hw ↦
    (hsymm_an w (hIcc_u₀_tgt w hw).1).deriv.continuousAt.continuousWithinAt)
  refine ⟨Θ.symm, r₁, u₀, max M_φ' 0, hr₁_pos, ?_, hu₀_pos, le_max_right _ _,
    hsymm_an 0 h0_tgt, h0_symm, ?_, ?_⟩
  · have hmem := hsrc_sub (hIcc_r₁_src ⟨by linarith, le_rfl⟩)
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hr₁_pos.le] at hmem
    exact (le_of_lt hmem).trans (min_le_left _ _)
  · intro y hy; have hsrc := hIcc_r₁_src hy
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hball_good y
      (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp (hsrc_sub hsrc)).trans_le (min_le_right _ _)))
    exact ⟨h1, h2, h3, h5, h4,
      by rw [show cherkasCoord g y = u y from rfl, ← hΘ_coe]; exact Θ.left_inv hsrc⟩
  · intro w hw; obtain ⟨hw_tgt, hφw_Ioo⟩ := hIcc_u₀_tgt w hw
    have hu_φw : u (Θ.symm w) = w := by simpa [hΘ_coe] using Θ.right_inv hw_tgt
    have hu_φnw : u (Θ.symm (-w)) = -w := by
      simpa [hΘ_coe] using Θ.right_inv (hIcc_u₀_tgt (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩).1
    have hlt := mem_ball_zero_iff.mp (hsrc_sub (hIcc_r₁_src (Ioo_subset_Icc_self hφw_Ioo)))
    obtain ⟨⟨hodd_φw, -, -, hdu_pos⟩, hdu_φw⟩ := hball_good (Θ.symm w)
      (mem_ball_zero_iff.mpr (hlt.trans_le (min_le_right _ _)))
    have hneg_eq : Θ.symm (-w) = -Θ.symm w := Θ.injOn (hIcc_r₁_src (Ioo_subset_Icc_self
      (hIcc_u₀_tgt (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩).2)) (hIcc_r₁_src ⟨by
        linarith [hφw_Ioo.2], by linarith [hφw_Ioo.1]⟩) (by
          rw [hΘ_coe, hu_φnw]
          exact ((hodd_φw : u (-(Θ.symm w)) = -u (Θ.symm w)).trans
            (congrArg Neg.neg hu_φw)).symm)
    have hφ_diff : HasDerivAt Θ.symm (deriv Θ.symm w) w :=
      (hsymm_an w hw_tgt).differentiableAt.hasDerivAt
    have hinv_deriv : deriv u (Θ.symm w) * deriv Θ.symm w = 1 := by
      have hev : id =ᶠ[𝓝 w] (fun z ↦ u (Θ.symm z)) := by
        filter_upwards [Θ.open_target.mem_nhds hw_tgt] with z hz
        simpa [hΘ_coe] using (Θ.right_inv hz).symm
      simpa using ((hdu_φw.comp w hφ_diff).congr_of_eventuallyEq hev).unique (hasDerivAt_id' w)
    exact ⟨hφw_Ioo, hu_φw, hneg_eq, hφ_diff, by nlinarith,
      (by simpa [Real.norm_eq_abs] using hM_φ' w hw : |deriv Θ.symm w| ≤ M_φ').trans
        (le_max_left _ _)⟩

end AnalyticAndCherkas


end ODE
