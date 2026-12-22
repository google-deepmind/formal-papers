/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Integrating-Factor Theory for Scalar Linear Inhomogeneous First-Order ODEs

Reusable theory for scalar linear inhomogeneous first-order ordinary differential equations
`y'(s) = g(s) * y(s) + h(s)`, covering both forward initial-value problems (`y(a) = y₀`) and
backward terminal-value problems (`y(b) = y₁`), in the pointwise differentiable (`HasDerivWithinAt`
and `HasDerivAt`) and measurable `IntervalIntegrable` Carathéodory integral-equation settings.

## Main declarations

* `ODE.forwardIntegratingFactor`, `ODE.forwardIntegratingFactor_def`,
  `ODE.forwardIntegratingFactor_apply`, `ODE.forwardIntegratingFactor_init`,
  `ODE.forwardIntegratingFactor_hom`, `ODE.forwardIntegratingFactor_eq_exp_mul`:
  closed-form forward integrating-factor operator and its basic algebraic identities.
* `ODE.hasDerivWithinAt_forwardIntegratingFactor`, `ODE.hasDerivAt_forwardIntegratingFactor`,
  `ODE.hasDerivAt_forwardIntegratingFactor_of_mem_interior`,
  `ODE.hasDerivAt_forwardIntegratingFactor_Ioo`, `ODE.continuousOn_forwardIntegratingFactor`,
  `ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt`,
  `ODE.eq_forwardIntegratingFactor_of_hasDerivAt_Icc`,
  `ODE.existsUnique_forward_scalarLinearODE_Icc`, `ODE.existsUnique_forward_scalarLinearODE`:
  differentiability, uniqueness, and well-posedness for forward scalar linear ODEs.
* `ODE.absolutelyContinuousOnInterval_forwardIntegratingFactor`,
  `ODE.forwardIntegratingFactor_integralEq_uIcc`, `ODE.forwardIntegratingFactor_integralEq`,
  `ODE.eq_forwardIntegratingFactor_of_integralEq_uIcc`,
  `ODE.eq_forwardIntegratingFactor_of_integralEq`:
  measurable `IntervalIntegrable` Carathéodory integral-equation equivalence for forward equations.
* `ODE.backwardIntegratingFactor`, `ODE.backwardIntegratingFactor_def`,
  `ODE.backwardIntegratingFactor_apply`,
  `ODE.backwardIntegratingFactor_eq_forwardIntegratingFactor`, `ODE.backwardIntegratingFactor_term`,
  `ODE.backwardIntegratingFactor_hom`, `ODE.backwardIntegratingFactor_eq_exp_mul`,
  `ODE.hasDerivWithinAt_backwardIntegratingFactor`, `ODE.hasDerivAt_backwardIntegratingFactor`,
  `ODE.hasDerivAt_backwardIntegratingFactor_of_mem_interior`,
  `ODE.hasDerivAt_backwardIntegratingFactor_Ioo`, `ODE.continuousOn_backwardIntegratingFactor`,
  `ODE.eq_backwardIntegratingFactor_of_hasDerivWithinAt`,
  `ODE.eq_backwardIntegratingFactor_of_hasDerivAt_Icc`,
  `ODE.existsUnique_backward_scalarLinearODE_Icc`, `ODE.existsUnique_backward_scalarLinearODE`,
  `ODE.absolutelyContinuousOnInterval_backwardIntegratingFactor`,
  `ODE.backwardIntegratingFactor_integralEq`, `ODE.eq_backwardIntegratingFactor_of_integralEq`:
  symmetric backward terminal-value theory.
* `ODE.forwardIntegratingFactor_const_witness`, `ODE.backwardIntegratingFactor_const_witness`,
  `ODE.not_unique_scalarLinearODE_without_init`:
  explicit constant-coefficient witnesses and initial-condition sharpness counterexample.

## References

* Jiguang Yu, Louis Shuo Wang, Ye Liang, *Age-Structured Harvesting Models: A Structural
  Comparison of Rate-Control and Effort-Control Optimality Systems*, arXiv:2603.09767 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace ODE

/-! ### 1. Forward integrating-factor formula and algebraic properties -/

section ForwardBasic

/-- **Forward integrating-factor formula** for the scalar linear inhomogeneous initial-value
problem `y'(s) = g(s) * y(s) + h(s)` with `y(a) = y₀`. -/
noncomputable def forwardIntegratingFactor (a : ℝ) (g h : ℝ → ℝ) (y₀ : ℝ) (s : ℝ) : ℝ :=
  y₀ * Real.exp (∫ ξ in a..s, g ξ) + ∫ τ in a..s, Real.exp (∫ ξ in τ..s, g ξ) * h τ

/-- Function-level unfolding of `ODE.forwardIntegratingFactor`. -/
theorem forwardIntegratingFactor_def (a : ℝ) (g h : ℝ → ℝ) (y₀ : ℝ) :
    forwardIntegratingFactor a g h y₀ = fun s ↦
      y₀ * Real.exp (∫ ξ in a..s, g ξ) + ∫ τ in a..s, Real.exp (∫ ξ in τ..s, g ξ) * h τ :=
  rfl

/-- Pointwise evaluation formula for `ODE.forwardIntegratingFactor`. -/
@[simp, grind =]
theorem forwardIntegratingFactor_apply (a : ℝ) (g h : ℝ → ℝ) (y₀ s : ℝ) :
    forwardIntegratingFactor a g h y₀ s =
      y₀ * Real.exp (∫ ξ in a..s, g ξ) + ∫ τ in a..s, Real.exp (∫ ξ in τ..s, g ξ) * h τ :=
  rfl

/-- At the initial time `s = a`, `ODE.forwardIntegratingFactor a g h y₀` takes the value `y₀`. -/
theorem forwardIntegratingFactor_init (a : ℝ) (g h : ℝ → ℝ) (y₀ : ℝ) :
    forwardIntegratingFactor a g h y₀ a = y₀ := by
  simp

/-- Homogeneous specialization (`h = 0`) of `ODE.forwardIntegratingFactor`. -/
theorem forwardIntegratingFactor_hom (a : ℝ) (g : ℝ → ℝ) (y₀ s : ℝ) :
    forwardIntegratingFactor a g 0 y₀ s = y₀ * Real.exp (∫ ξ in a..s, g ξ) := by
  simp

/-- Factored representation of `ODE.forwardIntegratingFactor` pulling `Real.exp (∫ ξ in a..s, g ξ)`
outside the integral, valid whenever `g` is interval integrable on `a..s`. -/
theorem forwardIntegratingFactor_eq_exp_mul {a s : ℝ} {g h : ℝ → ℝ} {y₀ : ℝ}
    (hg : IntervalIntegrable g volume a s) :
    forwardIntegratingFactor a g h y₀ s =
      Real.exp (∫ ξ in a..s, g ξ) *
        (y₀ + ∫ τ in a..s, Real.exp (-∫ ξ in a..τ, g ξ) * h τ) := by
  have hcongr : EqOn (fun τ ↦ Real.exp (∫ ξ in τ..s, g ξ) * h τ)
      (fun τ ↦ Real.exp (∫ ξ in a..s, g ξ) * (Real.exp (-∫ ξ in a..τ, g ξ) * h τ))
      (uIcc a s) := by
    intro τ hτ
    have hadd : (∫ ξ in a..τ, g ξ) + ∫ ξ in τ..s, g ξ = ∫ ξ in a..s, g ξ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set (uIcc_subset_uIcc_left hτ))
        (hg.mono_set (uIcc_subset_uIcc_right hτ))
    have hsplit : ∫ ξ in τ..s, g ξ = (∫ ξ in a..s, g ξ) + -∫ ξ in a..τ, g ξ := by
      linarith
    dsimp only
    rw [hsplit, Real.exp_add, mul_assoc]
  rw [forwardIntegratingFactor_apply, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, mul_add, mul_comm y₀]

end ForwardBasic

/-! ### 2. Local clamping helper on order-connected subsets of `ℝ` -/

section OrdConnectedHelpers

private lemma exists_Icc_subset_mem_nhdsWithin {J : Set ℝ} (hJc : J.OrdConnected)
    {a s : ℝ} (ha : a ∈ J) (hs : s ∈ J) :
    ∃ m M : ℝ, m ≤ M ∧ Icc m M ⊆ J ∧ a ∈ Icc m M ∧ s ∈ Icc m M ∧ Icc m M ∈ 𝓝[J] s := by
  by_cases hright : ∃ r ∈ J, s < r
  · obtain ⟨r, hrJ, hsr⟩ := hright
    by_cases hleft : ∃ l ∈ J, l < s
    · obtain ⟨l, hlJ, hls⟩ := hleft
      refine ⟨min a l, max a r, (min_le_right a l).trans (hls.le.trans (hsr.le.trans
        (le_max_right a r))), ?_, ⟨min_le_left _ _, le_max_left _ _⟩,
        ⟨(min_le_right a l).trans hls.le, hsr.le.trans (le_max_right a r)⟩, ?_⟩
      · have hmJ : min a l ∈ J := by
          rcases le_total a l with h | h <;> simp [h, ha, hlJ]
        have hMJ : max a r ∈ J := by
          rcases le_total a r with h | h <;> simp [h, ha, hrJ]
        simpa only [uIcc_of_le ((min_le_right a l).trans
          (hls.le.trans (hsr.le.trans (le_max_right a r))))] using hJc.uIcc_subset hmJ hMJ
      · exact nhdsWithin_le_nhds (Icc_mem_nhds
          (lt_of_le_of_lt (min_le_right a l) hls) (lt_of_lt_of_le hsr (le_max_right a r)))
    · have hJ_ge : J ⊆ Ici s := fun t ht ↦ not_lt.mp fun hlt ↦ hleft ⟨t, ht, hlt⟩
      have hsa : s ≤ a := hJ_ge ha
      let M : ℝ := max a r
      have hsM : s ≤ M := hsa.trans (le_max_left a r)
      have hMJ : M ∈ J := by
        rcases le_total a r with h | h <;> simp [M, h, ha, hrJ]
      refine ⟨s, M, hsM, ?_, ⟨hsa, le_max_left a r⟩, ⟨le_rfl, hsM⟩, ?_⟩
      · simpa only [uIcc_of_le hsM] using hJc.uIcc_subset hs hMJ
      · refine Filter.mem_of_superset (inter_mem_nhdsWithin J (Iio_mem_nhds
          (lt_of_lt_of_le hsr (le_max_right a r)))) fun t ⟨htJ, htM⟩ ↦ ?_
        exact ⟨hJ_ge htJ, htM.le⟩
  · have hJ_le : J ⊆ Iic s := fun t ht ↦ not_lt.mp fun hlt ↦ hright ⟨t, ht, hlt⟩
    have has : a ≤ s := hJ_le ha
    by_cases hleft : ∃ l ∈ J, l < s
    · obtain ⟨l, hlJ, hls⟩ := hleft
      let m : ℝ := min a l
      have hms : m ≤ s := (min_le_right a l).trans hls.le
      have hmJ : m ∈ J := by
        rcases le_total a l with h | h <;> simp [m, h, ha, hlJ]
      refine ⟨m, s, hms, ?_, ⟨min_le_left a l, has⟩, ⟨hms, le_rfl⟩, ?_⟩
      · simpa only [uIcc_of_le hms] using hJc.uIcc_subset hmJ hs
      · refine Filter.mem_of_superset (inter_mem_nhdsWithin J (Ioi_mem_nhds
          (lt_of_le_of_lt (min_le_right a l) hls))) fun t ⟨htJ, htm⟩ ↦ ?_
        exact ⟨htm.le, hJ_le htJ⟩
    · have hJ_ge : J ⊆ Ici s := fun t ht ↦ not_lt.mp fun hlt ↦ hleft ⟨t, ht, hlt⟩
      have hsa : a = s := le_antisymm (hJ_le ha) (hJ_ge ha)
      refine ⟨s, s, le_rfl, ?_, ⟨hsa.ge, hsa.le⟩, ⟨le_rfl, le_rfl⟩, ?_⟩
      · simpa only [Icc_self, singleton_subset_iff] using hs
      · refine Filter.mem_of_superset self_mem_nhdsWithin fun t htJ ↦ ?_
        exact ⟨hJ_ge htJ, hJ_le htJ⟩

private lemma forwardIntegratingFactor_congr_uIcc {a t : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ} (y₀ : ℝ)
    (hg : EqOn g₁ g₂ (uIcc a t)) (hh : EqOn h₁ h₂ (uIcc a t)) :
    forwardIntegratingFactor a g₁ h₁ y₀ t = forwardIntegratingFactor a g₂ h₂ y₀ t := by
  simp only [forwardIntegratingFactor_apply]
  have hexp : ∫ ξ in a..t, g₁ ξ = ∫ ξ in a..t, g₂ ξ := intervalIntegral.integral_congr hg
  have hint : ∫ τ in a..t, Real.exp (∫ ξ in τ..t, g₁ ξ) * h₁ τ =
      ∫ τ in a..t, Real.exp (∫ ξ in τ..t, g₂ ξ) * h₂ τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [intervalIntegral.integral_congr (hg.mono (uIcc_subset_uIcc_right hτ)), hh hτ]
  rw [hexp, hint]

end OrdConnectedHelpers

/-! ### 3. Forward differentiability, uniqueness, and well-posedness -/

section ForwardDiff

/-- For globally continuous `g` and `h`, `ODE.forwardIntegratingFactor a g h y₀` is everywhere
differentiable on `ℝ` and solves `y'(s) = g(s) * y(s) + h(s)`. -/
theorem hasDerivAt_forwardIntegratingFactor {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) (a y₀ s : ℝ) :
    HasDerivAt (forwardIntegratingFactor a g h y₀)
      (g s * forwardIntegratingFactor a g h y₀ s + h s) s := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (∫ ξ in a..t, g ξ)
  let I : ℝ → ℝ := fun t ↦ y₀ + ∫ τ in a..t, Real.exp (-∫ ξ in a..τ, g ξ) * h τ
  have hG_cont : Continuous (fun t ↦ ∫ ξ in a..t, g ξ) :=
    (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have hφ_cont : Continuous (fun τ ↦ Real.exp (-∫ ξ in a..τ, g ξ) * h τ) :=
    (Real.continuous_exp.comp hG_cont.neg).mul hh
  have hE : HasDerivAt E (E s * g s) s := (hg.integral_hasStrictDerivAt a s).hasDerivAt.exp
  have hI : HasDerivAt I (Real.exp (-∫ ξ in a..s, g ξ) * h s) s :=
    (hφ_cont.integral_hasStrictDerivAt a s).hasDerivAt.const_add y₀
  have hmul : HasDerivAt (fun t ↦ E t * I t)
      ((E s * g s) * I s + E s * (Real.exp (-∫ ξ in a..s, g ξ) * h s)) s :=
    hE.mul hI
  have heq : ∀ t : ℝ, E t * I t = forwardIntegratingFactor a g h y₀ t := fun t ↦
    (forwardIntegratingFactor_eq_exp_mul (hg.intervalIntegrable a t)).symm
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (heq t).symm)).congr_deriv ?_
  have hcancel : E s * Real.exp (-∫ ξ in a..s, g ξ) = 1 := by
    simp only [E, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (E s * g s) * I s + E s * (Real.exp (-∫ ξ in a..s, g ξ) * h s)
        = g s * (E s * I s) + (E s * Real.exp (-∫ ξ in a..s, g ξ)) * h s := by ring
    _ = g s * forwardIntegratingFactor a g h y₀ s + h s := by
        rw [heq s, hcancel, one_mul]

/-- On an order-connected set `J` containing `a`, if `g` and `h` are continuous on `J`, then
`ODE.forwardIntegratingFactor a g h y₀` has derivative `g(s) * y(s) + h(s)` within `J` at every
`s ∈ J`. -/
theorem hasDerivWithinAt_forwardIntegratingFactor {J : Set ℝ} (hJc : J.OrdConnected)
    {a s : ℝ} (ha : a ∈ J) (hs : s ∈ J) {g h : ℝ → ℝ}
    (hg : ContinuousOn g J) (hh : ContinuousOn h J) (y₀ : ℝ) :
    HasDerivWithinAt (forwardIntegratingFactor a g h y₀)
      (g s * forwardIntegratingFactor a g h y₀ s + h s) J s := by
  obtain ⟨m, M, hmM, hsub, ha_mem, hs_mem, hnhds⟩ := exists_Icc_subset_mem_nhdsWithin hJc ha hs
  let g' : ℝ → ℝ := fun t ↦ g (projIcc m M hmM t)
  let h' : ℝ → ℝ := fun t ↦ h (projIcc m M hmM t)
  have hg' : Continuous g' := (hg.mono hsub).comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun t ↦ Subtype.mem _
  have hh' : Continuous h' := (hh.mono hsub).comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun t ↦ Subtype.mem _
  have hcongr_Icc : ∀ t ∈ Icc m M,
      forwardIntegratingFactor a g h y₀ t = forwardIntegratingFactor a g' h' y₀ t := fun t ht ↦
    forwardIntegratingFactor_congr_uIcc y₀
      (fun ξ hξ ↦ by simp only [g', projIcc_of_mem hmM (uIcc_subset_Icc ha_mem ht hξ)])
      (fun τ hτ ↦ by simp only [h', projIcc_of_mem hmM (uIcc_subset_Icc ha_mem ht hτ)])
  have hd := (hasDerivAt_forwardIntegratingFactor hg' hh' a y₀ s).hasDerivWithinAt (s := J)
  have hgs : g' s = g s := by simp only [g', projIcc_of_mem hmM hs_mem]
  have hhs : h' s = h s := by simp only [h', projIcc_of_mem hmM hs_mem]
  refine (hd.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun t ht ↦ hcongr_Icc t ht)
    (hcongr_Icc s hs_mem)).congr_deriv ?_
  rw [hgs, hhs, hcongr_Icc s hs_mem]

/-- If `J` is order-connected, `a ∈ J`, and `g, h` are continuous on `J`, then
`ODE.forwardIntegratingFactor a g h y₀` is continuous on `J`. -/
theorem continuousOn_forwardIntegratingFactor {J : Set ℝ} (hJc : J.OrdConnected)
    {a : ℝ} (ha : a ∈ J) {g h : ℝ → ℝ} (hg : ContinuousOn g J) (hh : ContinuousOn h J)
    (y₀ : ℝ) : ContinuousOn (forwardIntegratingFactor a g h y₀) J := fun _ hs ↦
  (hasDerivWithinAt_forwardIntegratingFactor hJc ha hs hg hh y₀).continuousWithinAt

/-- At any interior point `s ∈ interior J` of an order-connected set `J` containing `a`, if `g` and
`h` are continuous on `J`, then `ODE.forwardIntegratingFactor a g h y₀` has two-sided derivative
`g(s) * y(s) + h(s)` at `s`. -/
theorem hasDerivAt_forwardIntegratingFactor_of_mem_interior {J : Set ℝ} (hJc : J.OrdConnected)
    {a s : ℝ} (ha : a ∈ J) (hs : s ∈ interior J) {g h : ℝ → ℝ}
    (hg : ContinuousOn g J) (hh : ContinuousOn h J) (y₀ : ℝ) :
    HasDerivAt (forwardIntegratingFactor a g h y₀)
      (g s * forwardIntegratingFactor a g h y₀ s + h s) s :=
  (hasDerivWithinAt_forwardIntegratingFactor hJc ha (interior_subset hs) hg hh y₀).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hs)

/-- Interior `HasDerivAt` specialization on `Ioo a b` for `g, h` continuous on `Icc a b`. -/
theorem hasDerivAt_forwardIntegratingFactor_Ioo {a b s : ℝ} (hs : s ∈ Ioo a b)
    {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) (y₀ : ℝ) :
    HasDerivAt (forwardIntegratingFactor a g h y₀)
      (g s * forwardIntegratingFactor a g h y₀ s + h s) s :=
  hasDerivAt_forwardIntegratingFactor_of_mem_interior ordConnected_Icc
    (left_mem_Icc.mpr (hs.1.le.trans hs.2.le)) (by simpa only [interior_Icc] using hs) hg hh y₀

/-- **Uniqueness on an order-connected set `J`:** any solution of `y'(s) = g(s) * y(s) + h(s)`
within `J` satisfying `y(a) = y₀` coincides on `J` with `ODE.forwardIntegratingFactor a g h y₀`. -/
theorem eq_forwardIntegratingFactor_of_hasDerivWithinAt {J : Set ℝ} (hJc : J.OrdConnected)
    {a y₀ : ℝ} (ha : a ∈ J) {g h y : ℝ → ℝ}
    (hg : ContinuousOn g J) (hh : ContinuousOn h J)
    (hya : y a = y₀) (hy : ∀ s ∈ J, HasDerivWithinAt y (g s * y s + h s) J s) :
    ∀ s ∈ J, y s = forwardIntegratingFactor a g h y₀ s := by
  let P : ℝ → ℝ := fun s ↦ y s - forwardIntegratingFactor a g h y₀ s
  have hP : ∀ s ∈ J, HasDerivWithinAt P (g s • P s) J s := by
    intro s hs
    refine ((hy s hs).sub
      (hasDerivWithinAt_forwardIntegratingFactor hJc ha hs hg hh y₀)).congr_deriv ?_
    simp only [P, smul_eq_mul]
    ring
  intro s hs
  have hconst := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hg hP ha hs
  have hPa : P a = 0 := by simp [P, hya]
  rw [hPa, smul_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- **Compact-interval uniqueness with interior derivative:** if `a ≤ b`, `g` and `h` are
continuous on `Icc a b`, `y` is continuous on `Icc a b` with `y a = y₀`, and
`HasDerivAt y (g s * y s + h s) s` holds for all `s ∈ Ioo a b`, then
`y s = ODE.forwardIntegratingFactor a g h y₀ s` for all `s ∈ Icc a b`. -/
theorem eq_forwardIntegratingFactor_of_hasDerivAt_Icc {a b y₀ : ℝ} (hab : a ≤ b)
    {g h y : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hy_cont : ContinuousOn y (Icc a b)) (hya : y a = y₀)
    (hy : ∀ s ∈ Ioo a b, HasDerivAt y (g s * y s + h s) s) :
    ∀ s ∈ Icc a b, y s = forwardIntegratingFactor a g h y₀ s := by
  let z : ℝ → ℝ := fun s ↦ y s - forwardIntegratingFactor a g h y₀ s
  have hz_cont : ContinuousOn z (Icc a b) := hy_cont.sub
    (continuousOn_forwardIntegratingFactor ordConnected_Icc (left_mem_Icc.mpr hab) hg hh y₀)
  have hz_a : z a = 0 := by simp [z, hya]
  have hz_deriv : ∀ s ∈ Ioo a b, HasDerivAt z (g s * z s) s := by
    intro s hs
    refine ((hy s hs).sub (hasDerivAt_forwardIntegratingFactor_Ioo hs hg hh y₀)).congr_deriv ?_
    dsimp only [z]
    ring
  intro s hs
  have hsubIcc : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have hsubIoo : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hs.2
  have hup : z s ≤ z a * Real.exp (∫ t in a..s, g t) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul hs.1 (hz_cont.mono hsubIcc)
      (hg.mono (Ioo_subset_Icc_self.trans hsubIcc))
      ((hg.mono hsubIcc).intervalIntegrable_of_Icc hs.1)
      (fun t ht ↦ hz_deriv t (hsubIoo ht)) (fun _ _ ↦ le_rfl)
  have hlo : -z s ≤ (-z a) * Real.exp (∫ t in a..s, g t) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul hs.1 (hz_cont.mono hsubIcc).fun_neg
      (hg.mono (Ioo_subset_Icc_self.trans hsubIcc))
      ((hg.mono hsubIcc).intervalIntegrable_of_Icc hs.1)
      (fun t ht ↦ by
        simpa only [mul_neg] using (hz_deriv t (hsubIoo ht)).fun_neg)
      (fun _ _ ↦ le_rfl)
  rw [hz_a, zero_mul] at hup
  rw [hz_a, neg_zero, zero_mul] at hlo
  have hz_nonneg : 0 ≤ z s := by linarith
  exact sub_eq_zero.mp (le_antisymm hup hz_nonneg)

/-- **Existence and uniqueness on `[a, b]` for forward scalar linear ODEs:** for `a ≤ b`,
`g, h` continuous on `Icc a b`, and `y₀ : ℝ`, there exists a continuous solution on `Icc a b`
with `y a = y₀`, solving `y'(s) = g(s) * y(s) + h(s)` within `Icc a b` on `Icc a b` and in the
two-sided sense on `Ioo a b`, unique among all continuous functions on `Icc a b` solving the same
equation on `Ioo a b` with initial value `y₀` at `a`. -/
theorem existsUnique_forward_scalarLinearODE_Icc {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ,
      ContinuousOn y (Icc a b) ∧ y a = y₀ ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt y (g s * y s + h s) (Icc a b) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt y (g s * y s + h s) s) ∧
      ∀ z : ℝ → ℝ, ContinuousOn z (Icc a b) → z a = y₀ →
        (∀ s ∈ Ioo a b, HasDerivAt z (g s * z s + h s) s) →
        ∀ s ∈ Icc a b, z s = y s :=
  ⟨forwardIntegratingFactor a g h y₀,
    continuousOn_forwardIntegratingFactor ordConnected_Icc (left_mem_Icc.mpr hab) hg hh y₀,
    forwardIntegratingFactor_init a g h y₀,
    fun _ hs ↦ hasDerivWithinAt_forwardIntegratingFactor ordConnected_Icc
      (left_mem_Icc.mpr hab) hs hg hh y₀,
    fun _ hs ↦ hasDerivAt_forwardIntegratingFactor_Ioo hs hg hh y₀,
    fun _ hz_cont hza hz s hs ↦
      eq_forwardIntegratingFactor_of_hasDerivAt_Icc hab hg hh hz_cont hza hz s hs⟩

/-- **Global existence and uniqueness on `ℝ` for forward scalar linear ODEs:** for globally
continuous `g, h : ℝ → ℝ` and `a, y₀ : ℝ`, there is a unique function `y : ℝ → ℝ` satisfying
`y a = y₀` and `∀ s, HasDerivAt y (g s * y s + h s) s`. -/
theorem existsUnique_forward_scalarLinearODE {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) (a y₀ : ℝ) :
    ∃! y : ℝ → ℝ, y a = y₀ ∧ ∀ s : ℝ, HasDerivAt y (g s * y s + h s) s := by
  refine ⟨forwardIntegratingFactor a g h y₀,
    ⟨forwardIntegratingFactor_init a g h y₀,
      fun s ↦ hasDerivAt_forwardIntegratingFactor hg hh a y₀ s⟩,
    ?_⟩
  rintro y ⟨hya, hy⟩
  ext s
  exact eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_univ (mem_univ a)
    hg.continuousOn hh.continuousOn hya (fun t _ ↦ (hy t).hasDerivWithinAt) s (mem_univ s)

end ForwardDiff

/-! ### 4. Measurable / `IntervalIntegrable` forward integral-equation equivalence -/

section ForwardIntegralEq

/-- For `g` and `h` interval integrable on `a..b`, `ODE.forwardIntegratingFactor a g h y₀` is
absolutely continuous on `uIcc a b`. -/
theorem absolutelyContinuousOnInterval_forwardIntegratingFactor {a b : ℝ} {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) (y₀ : ℝ) :
    AbsolutelyContinuousOnInterval (forwardIntegratingFactor a g h y₀) a b := by
  let G : ℝ → ℝ := fun s ↦ ∫ ξ in a..s, g ξ
  have hG_ac : AbsolutelyContinuousOnInterval G a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (G s)) a b :=
    hG_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hEneg_cont : ContinuousOn (fun s ↦ Real.exp (-G s)) (uIcc a b) :=
    Real.continuous_exp.comp_continuousOn hG_ac.continuousOn.neg
  have hφ_int : IntervalIntegrable (fun τ ↦ Real.exp (-G τ) * h τ) volume a b :=
    hh.continuousOn_mul hEneg_cont
  have hI_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ y₀ + ∫ τ in a..s, Real.exp (-G τ) * h τ) a b :=
    (LipschitzWith.const y₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hφ_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine (hE_ac.fun_mul hI_ac).congr fun s hs ↦ ?_
  exact (forwardIntegratingFactor_eq_exp_mul (hg.mono_set (uIcc_subset_uIcc_left hs))).symm

/-- Orientation-independent unordered-interval integral equation for
`ODE.forwardIntegratingFactor`: whenever `g` and `h` are interval integrable on `a..b`,
`y := ODE.forwardIntegratingFactor a g h y₀` satisfies
`y s = y₀ + ∫ τ in a..s, (g τ * y τ + h τ)` for every `s ∈ uIcc a b`. -/
theorem forwardIntegratingFactor_integralEq_uIcc {a b : ℝ} {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) (y₀ : ℝ) :
    ∀ s ∈ uIcc a b,
      forwardIntegratingFactor a g h y₀ s =
        y₀ + ∫ τ in a..s, (g τ * forwardIntegratingFactor a g h y₀ τ + h τ) := by
  let G : ℝ → ℝ := fun s ↦ ∫ ξ in a..s, g ξ
  have hG_ac : AbsolutelyContinuousOnInterval G a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (G s)) a b :=
    hG_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hEneg_cont : ContinuousOn (fun s ↦ Real.exp (-G s)) (uIcc a b) :=
    Real.continuous_exp.comp_continuousOn hG_ac.continuousOn.neg
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-G τ) * h τ
  have hφ_int : IntervalIntegrable φ volume a b := hh.continuousOn_mul hEneg_cont
  let I : ℝ → ℝ := fun s ↦ y₀ + ∫ τ in a..s, φ τ
  have hI_ac : AbsolutelyContinuousOnInterval I a b :=
    (LipschitzWith.const y₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hφ_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  let P : ℝ → ℝ := fun s ↦ Real.exp (G s) * I s
  have hP_ac : AbsolutelyContinuousOnInterval P a b := hE_ac.fun_mul hI_ac
  have hP_eq : ∀ s ∈ uIcc a b, P s = forwardIntegratingFactor a g h y₀ s := fun s hs ↦
    (forwardIntegratingFactor_eq_exp_mul (hg.mono_set (uIcc_subset_uIcc_left hs))).symm
  have hP_deriv : ∀ᵐ τ, τ ∈ uIcc a b → HasDerivAt P (g τ * P τ + h τ) τ := by
    filter_upwards [hg.ae_hasDerivAt_integral, hφ_int.ae_hasDerivAt_integral]
      with τ hGτ hIτ hτ
    have hEτ : HasDerivAt (fun x ↦ Real.exp (G x)) (Real.exp (G τ) * g τ) τ :=
      (hGτ hτ a left_mem_uIcc).exp
    have hIτ' : HasDerivAt I (φ τ) τ :=
      (hIτ hτ a left_mem_uIcc).const_add y₀
    refine (hEτ.mul hIτ').congr_deriv ?_
    have hcancel : Real.exp (G τ) * Real.exp (-G τ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp (G τ) * g τ * I τ + Real.exp (G τ) * φ τ
          = g τ * P τ + (Real.exp (G τ) * Real.exp (-G τ)) * h τ := by
              dsimp only [P, φ]; ring
      _ = g τ * P τ + h τ := by rw [hcancel, one_mul]
  intro s hs
  have hsub : uIcc a s ⊆ uIcc a b := uIcc_subset_uIcc_left hs
  have hftc : ∫ τ in a..s, deriv P τ = P s - P a :=
    (hP_ac.mono hsub).integral_deriv_eq_sub
  have hint_eq : ∫ τ in a..s, deriv P τ =
      ∫ τ in a..s, (g τ * forwardIntegratingFactor a g h y₀ τ + h τ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hP_deriv] with τ hτ hτ_mem
    have hτ_ab : τ ∈ uIcc a b := hsub (uIoc_subset_uIcc hτ_mem)
    rw [(hτ hτ_ab).deriv, hP_eq τ hτ_ab]
  have hPa : P a = y₀ := by simp [P, G, I]
  rw [← hP_eq s hs]
  linarith [hftc, hint_eq, hPa]

/-- **Integral equation for `ODE.forwardIntegratingFactor` on `[a, b]`:** for `a ≤ b` and
`g, h` interval integrable on `a..b`, `y := ODE.forwardIntegratingFactor a g h y₀` satisfies
`y s = y₀ + ∫ τ in a..s, (g τ * y τ + h τ)` for all `s ∈ Icc a b`. -/
theorem forwardIntegratingFactor_integralEq {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) (y₀ : ℝ) :
    ∀ s ∈ Icc a b,
      forwardIntegratingFactor a g h y₀ s =
        y₀ + ∫ τ in a..s, (g τ * forwardIntegratingFactor a g h y₀ τ + h τ) := by
  simpa only [uIcc_of_le hab] using forwardIntegratingFactor_integralEq_uIcc hg hh y₀

/-- Orientation-independent uniqueness for the Carathéodory linear integral equation on
`uIcc a b`: if `g`, `h`, and `τ ↦ g τ * y τ` are interval integrable on `a..b` and
`y s = y₀ + ∫ τ in a..s, (g τ * y τ + h τ)` on `uIcc a b`, then
`y s = ODE.forwardIntegratingFactor a g h y₀ s` for all `s ∈ uIcc a b`. -/
theorem eq_forwardIntegratingFactor_of_integralEq_uIcc {a b y₀ : ℝ} {g h y : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b)
    (hgy : IntervalIntegrable (fun τ ↦ g τ * y τ) volume a b)
    (hy_eq : ∀ s ∈ uIcc a b, y s = y₀ + ∫ τ in a..s, (g τ * y τ + h τ)) :
    ∀ s ∈ uIcc a b, y s = forwardIntegratingFactor a g h y₀ s := by
  let G : ℝ → ℝ := fun s ↦ ∫ ξ in a..s, g ξ
  have hG_ac : AbsolutelyContinuousOnInterval G a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hEneg_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-G s)) a b :=
    hG_ac.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  let Y : ℝ → ℝ := fun s ↦ y₀ + ∫ τ in a..s, (g τ * y τ + h τ)
  have hf_int : IntervalIntegrable (fun τ ↦ g τ * y τ + h τ) volume a b := hgy.add hh
  have hY_ac : AbsolutelyContinuousOnInterval Y a b :=
    (LipschitzWith.const y₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hf_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  let Q : ℝ → ℝ := fun s ↦ Real.exp (-G s) * Y s
  have hQ_ac : AbsolutelyContinuousOnInterval Q a b := hEneg_ac.fun_mul hY_ac
  have hQ_deriv : ∀ᵐ τ, τ ∈ uIcc a b → HasDerivAt Q (Real.exp (-G τ) * h τ) τ := by
    filter_upwards [hg.ae_hasDerivAt_integral, hf_int.ae_hasDerivAt_integral]
      with τ hGτ hYτ hτ
    have hEnegτ : HasDerivAt (fun x ↦ Real.exp (-G x)) (Real.exp (-G τ) * (-g τ)) τ :=
      (hGτ hτ a left_mem_uIcc).neg.exp
    have hYτ' : HasDerivAt Y (g τ * y τ + h τ) τ :=
      (hYτ hτ a left_mem_uIcc).const_add y₀
    refine (hEnegτ.mul hYτ').congr_deriv ?_
    dsimp only [Y]
    rw [← hy_eq τ hτ]
    ring
  intro s hs
  have hsub : uIcc a s ⊆ uIcc a b := uIcc_subset_uIcc_left hs
  have hftc : ∫ τ in a..s, deriv Q τ = Q s - Q a :=
    (hQ_ac.mono hsub).integral_deriv_eq_sub
  have hint_eq : ∫ τ in a..s, deriv Q τ = ∫ τ in a..s, Real.exp (-G τ) * h τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hQ_deriv] with τ hτ hτ_mem
    exact (hτ (hsub (uIoc_subset_uIcc hτ_mem))).deriv
  have hQa : Q a = y₀ := by simp [Q, G, Y]
  have hQs_eq : Real.exp (-G s) * Y s = y₀ + ∫ τ in a..s, Real.exp (-G τ) * h τ := by
    dsimp only [Q] at hftc hQa
    linarith [hftc, hint_eq, hQa]
  have hYs_eq : Y s = Real.exp (G s) * (y₀ + ∫ τ in a..s, Real.exp (-G τ) * h τ) := by
    rw [← hQs_eq, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hy_eq s hs]
  change Y s = forwardIntegratingFactor a g h y₀ s
  rw [hYs_eq, ← forwardIntegratingFactor_eq_exp_mul (hg.mono_set hsub)]

/-- **Uniqueness for the Carathéodory linear integral equation on `[a, b]`:** if `a ≤ b`,
`g`, `h`, and `τ ↦ g τ * y τ` are interval integrable on `a..b`, and
`y s = y₀ + ∫ τ in a..s, (g τ * y τ + h τ)` for all `s ∈ Icc a b`, then
`y s = ODE.forwardIntegratingFactor a g h y₀ s` for all `s ∈ Icc a b`. -/
theorem eq_forwardIntegratingFactor_of_integralEq {a b y₀ : ℝ} (hab : a ≤ b)
    {g h y : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b)
    (hgy : IntervalIntegrable (fun τ ↦ g τ * y τ) volume a b)
    (hy_eq : ∀ s ∈ Icc a b, y s = y₀ + ∫ τ in a..s, (g τ * y τ + h τ)) :
    ∀ s ∈ Icc a b, y s = forwardIntegratingFactor a g h y₀ s := by
  simpa only [uIcc_of_le hab] using
    eq_forwardIntegratingFactor_of_integralEq_uIcc hg hh hgy
      (by simpa only [uIcc_of_le hab] using hy_eq)

end ForwardIntegralEq

/-! ### 5. Symmetric backward terminal-value theory -/

section BackwardBasic

/-- **Backward integrating-factor formula** for the scalar linear inhomogeneous terminal-value
problem `y'(s) = g(s) * y(s) + h(s)` with `y(b) = y₁`. -/
noncomputable def backwardIntegratingFactor (b : ℝ) (g h : ℝ → ℝ) (y₁ : ℝ) (s : ℝ) : ℝ :=
  y₁ * Real.exp (-∫ ξ in s..b, g ξ) - ∫ τ in s..b, Real.exp (-∫ ξ in s..τ, g ξ) * h τ

/-- Function-level unfolding of `ODE.backwardIntegratingFactor`. -/
theorem backwardIntegratingFactor_def (b : ℝ) (g h : ℝ → ℝ) (y₁ : ℝ) :
    backwardIntegratingFactor b g h y₁ = fun s ↦
      y₁ * Real.exp (-∫ ξ in s..b, g ξ) - ∫ τ in s..b, Real.exp (-∫ ξ in s..τ, g ξ) * h τ :=
  rfl

/-- Pointwise evaluation formula for `ODE.backwardIntegratingFactor`. -/
@[simp, grind =]
theorem backwardIntegratingFactor_apply (b : ℝ) (g h : ℝ → ℝ) (y₁ s : ℝ) :
    backwardIntegratingFactor b g h y₁ s =
      y₁ * Real.exp (-∫ ξ in s..b, g ξ) - ∫ τ in s..b, Real.exp (-∫ ξ in s..τ, g ξ) * h τ :=
  rfl

/-- Orientation-reversal bridge identifying `ODE.backwardIntegratingFactor b g h y₁` identically
with `ODE.forwardIntegratingFactor b g h y₁`. -/
theorem backwardIntegratingFactor_eq_forwardIntegratingFactor (b : ℝ) (g h : ℝ → ℝ) (y₁ : ℝ) :
    backwardIntegratingFactor b g h y₁ = forwardIntegratingFactor b g h y₁ := by
  ext s
  simp only [backwardIntegratingFactor_apply, forwardIntegratingFactor_apply]
  have h1 : -∫ ξ in s..b, g ξ = ∫ ξ in b..s, g ξ :=
    (intervalIntegral.integral_symm s b).symm
  have h2 : (∫ τ in s..b, Real.exp (-∫ ξ in s..τ, g ξ) * h τ) =
      -∫ τ in b..s, Real.exp (∫ ξ in τ..s, g ξ) * h τ := by
    rw [intervalIntegral.integral_symm b s]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [(intervalIntegral.integral_symm s τ).symm]
  rw [h1, h2, sub_neg_eq_add]

/-- At the terminal time `s = b`, `ODE.backwardIntegratingFactor b g h y₁` takes the value `y₁`. -/
theorem backwardIntegratingFactor_term (b : ℝ) (g h : ℝ → ℝ) (y₁ : ℝ) :
    backwardIntegratingFactor b g h y₁ b = y₁ := by
  simp

/-- Homogeneous specialization (`h = 0`) of `ODE.backwardIntegratingFactor`. -/
theorem backwardIntegratingFactor_hom (b : ℝ) (g : ℝ → ℝ) (y₁ s : ℝ) :
    backwardIntegratingFactor b g 0 y₁ s = y₁ * Real.exp (-∫ ξ in s..b, g ξ) := by
  simp

/-- Factored representation of `ODE.backwardIntegratingFactor` pulling
`Real.exp (-∫ ξ in s..b, g ξ)` outside the integral, valid whenever `g` is interval integrable on
`s..b`. -/
theorem backwardIntegratingFactor_eq_exp_mul {s b : ℝ} {g h : ℝ → ℝ} {y₁ : ℝ}
    (hg : IntervalIntegrable g volume s b) :
    backwardIntegratingFactor b g h y₁ s =
      Real.exp (-∫ ξ in s..b, g ξ) *
        (y₁ - ∫ τ in s..b, Real.exp (∫ ξ in τ..b, g ξ) * h τ) := by
  have hcongr : EqOn (fun τ ↦ Real.exp (-∫ ξ in s..τ, g ξ) * h τ)
      (fun τ ↦ Real.exp (-∫ ξ in s..b, g ξ) * (Real.exp (∫ ξ in τ..b, g ξ) * h τ))
      (uIcc s b) := by
    intro τ hτ
    have hadd : (∫ ξ in s..τ, g ξ) + ∫ ξ in τ..b, g ξ = ∫ ξ in s..b, g ξ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set (uIcc_subset_uIcc_left hτ))
        (hg.mono_set (uIcc_subset_uIcc_right hτ))
    have hsplit : -∫ ξ in s..τ, g ξ = (-∫ ξ in s..b, g ξ) + ∫ ξ in τ..b, g ξ := by
      linarith
    dsimp only
    rw [hsplit, Real.exp_add, mul_assoc]
  rw [backwardIntegratingFactor_apply, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, mul_sub, mul_comm y₁]

end BackwardBasic

section BackwardDiff

/-- For globally continuous `g` and `h`, `ODE.backwardIntegratingFactor b g h y₁` is everywhere
differentiable on `ℝ` and solves `y'(s) = g(s) * y(s) + h(s)`. -/
theorem hasDerivAt_backwardIntegratingFactor {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) (b y₁ s : ℝ) :
    HasDerivAt (backwardIntegratingFactor b g h y₁)
      (g s * backwardIntegratingFactor b g h y₁ s + h s) s := by
  rw [backwardIntegratingFactor_eq_forwardIntegratingFactor]
  exact hasDerivAt_forwardIntegratingFactor hg hh b y₁ s

/-- On an order-connected set `J` containing `b`, if `g` and `h` are continuous on `J`, then
`ODE.backwardIntegratingFactor b g h y₁` has derivative `g(s) * y(s) + h(s)` within `J` at every
`s ∈ J`. -/
theorem hasDerivWithinAt_backwardIntegratingFactor {J : Set ℝ} (hJc : J.OrdConnected)
    {b s : ℝ} (hb : b ∈ J) (hs : s ∈ J) {g h : ℝ → ℝ}
    (hg : ContinuousOn g J) (hh : ContinuousOn h J) (y₁ : ℝ) :
    HasDerivWithinAt (backwardIntegratingFactor b g h y₁)
      (g s * backwardIntegratingFactor b g h y₁ s + h s) J s := by
  rw [backwardIntegratingFactor_eq_forwardIntegratingFactor]
  exact hasDerivWithinAt_forwardIntegratingFactor hJc hb hs hg hh y₁

/-- If `J` is order-connected, `b ∈ J`, and `g, h` are continuous on `J`, then
`ODE.backwardIntegratingFactor b g h y₁` is continuous on `J`. -/
theorem continuousOn_backwardIntegratingFactor {J : Set ℝ} (hJc : J.OrdConnected)
    {b : ℝ} (hb : b ∈ J) {g h : ℝ → ℝ} (hg : ContinuousOn g J) (hh : ContinuousOn h J)
    (y₁ : ℝ) : ContinuousOn (backwardIntegratingFactor b g h y₁) J := fun _ hs ↦
  (hasDerivWithinAt_backwardIntegratingFactor hJc hb hs hg hh y₁).continuousWithinAt

/-- At any interior point `s ∈ interior J` of an order-connected set `J` containing `b`, if `g` and
`h` are continuous on `J`, then `ODE.backwardIntegratingFactor b g h y₁` has two-sided derivative
`g(s) * y(s) + h(s)` at `s`. -/
theorem hasDerivAt_backwardIntegratingFactor_of_mem_interior {J : Set ℝ} (hJc : J.OrdConnected)
    {b s : ℝ} (hb : b ∈ J) (hs : s ∈ interior J) {g h : ℝ → ℝ}
    (hg : ContinuousOn g J) (hh : ContinuousOn h J) (y₁ : ℝ) :
    HasDerivAt (backwardIntegratingFactor b g h y₁)
      (g s * backwardIntegratingFactor b g h y₁ s + h s) s :=
  (hasDerivWithinAt_backwardIntegratingFactor hJc hb (interior_subset hs) hg hh y₁).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hs)

/-- Interior `HasDerivAt` specialization on `Ioo a b` for `g, h` continuous on `Icc a b`. -/
theorem hasDerivAt_backwardIntegratingFactor_Ioo {a b s : ℝ} (hs : s ∈ Ioo a b)
    {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) (y₁ : ℝ) :
    HasDerivAt (backwardIntegratingFactor b g h y₁)
      (g s * backwardIntegratingFactor b g h y₁ s + h s) s :=
  hasDerivAt_backwardIntegratingFactor_of_mem_interior ordConnected_Icc
    (right_mem_Icc.mpr (hs.1.le.trans hs.2.le)) (by simpa only [interior_Icc] using hs) hg hh y₁

/-- **Backward uniqueness on an order-connected set `J`:** any solution of
`y'(s) = g(s) * y(s) + h(s)` within `J` satisfying `y(b) = y₁` coincides on `J` with
`ODE.backwardIntegratingFactor b g h y₁`. -/
theorem eq_backwardIntegratingFactor_of_hasDerivWithinAt {J : Set ℝ} (hJc : J.OrdConnected)
    {b y₁ : ℝ} (hb : b ∈ J) {g h y : ℝ → ℝ}
    (hg : ContinuousOn g J) (hh : ContinuousOn h J)
    (hyb : y b = y₁) (hy : ∀ s ∈ J, HasDerivWithinAt y (g s * y s + h s) J s) :
    ∀ s ∈ J, y s = backwardIntegratingFactor b g h y₁ s := by
  rw [backwardIntegratingFactor_eq_forwardIntegratingFactor]
  exact eq_forwardIntegratingFactor_of_hasDerivWithinAt hJc hb hg hh hyb hy

/-- **Backward compact-interval uniqueness with interior derivative:** if `a ≤ b`, `g` and `h`
are continuous on `Icc a b`, `y` is continuous on `Icc a b` with `y b = y₁`, and
`HasDerivAt y (g s * y s + h s) s` holds for all `s ∈ Ioo a b`, then
`y s = ODE.backwardIntegratingFactor b g h y₁ s` for all `s ∈ Icc a b`. -/
theorem eq_backwardIntegratingFactor_of_hasDerivAt_Icc {a b y₁ : ℝ} (hab : a ≤ b)
    {g h y : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hy_cont : ContinuousOn y (Icc a b)) (hyb : y b = y₁)
    (hy : ∀ s ∈ Ioo a b, HasDerivAt y (g s * y s + h s) s) :
    ∀ s ∈ Icc a b, y s = backwardIntegratingFactor b g h y₁ s := by
  let z : ℝ → ℝ := fun s ↦ y s - backwardIntegratingFactor b g h y₁ s
  have hz_cont : ContinuousOn z (Icc a b) := hy_cont.sub
    (continuousOn_backwardIntegratingFactor ordConnected_Icc (right_mem_Icc.mpr hab) hg hh y₁)
  have hz_b : z b = 0 := by simp [z, hyb]
  have hz_deriv : ∀ s ∈ Ioo a b, HasDerivAt z (g s * z s) s := by
    intro s hs
    refine ((hy s hs).sub (hasDerivAt_backwardIntegratingFactor_Ioo hs hg hh y₁)).congr_deriv ?_
    dsimp only [z]
    ring
  intro s hs
  have hsubIcc : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hsubIoo : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo hs.1 le_rfl
  have hup : z s * Real.exp (-(∫ t in s..b, -g t)) ≤ z b :=
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hs.2 (hz_cont.mono hsubIcc)
      (hg.mono (Ioo_subset_Icc_self.trans hsubIcc)).neg
      ((hg.mono hsubIcc).intervalIntegrable_of_Icc hs.2).neg
      (fun t ht ↦ hz_deriv t (hsubIoo ht))
      (fun t _ ↦ by ring_nf; exact le_rfl)
  have hlo : (-z s) * Real.exp (-(∫ t in s..b, -g t)) ≤ -z b :=
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hs.2 (hz_cont.mono hsubIcc).fun_neg
      (hg.mono (Ioo_subset_Icc_self.trans hsubIcc)).neg
      ((hg.mono hsubIcc).intervalIntegrable_of_Icc hs.2).neg
      (fun t ht ↦ by
        simpa only [mul_neg] using (hz_deriv t (hsubIoo ht)).fun_neg)
      (fun t _ ↦ by
        change 0 ≤ -(g t * z t) + -g t * -z t
        ring_nf
        exact le_rfl)
  rw [hz_b] at hup hlo
  have hzs_le : z s ≤ 0 := nonpos_of_mul_nonpos_left hup (Real.exp_pos _)
  have hnzs_le : -z s ≤ 0 := nonpos_of_mul_nonpos_left (by simpa only [neg_zero] using hlo)
    (Real.exp_pos _)
  have hzs_ge : 0 ≤ z s := by linarith
  exact sub_eq_zero.mp (le_antisymm hzs_le hzs_ge)

/-- **Existence and uniqueness on `[a, b]` for backward terminal-value scalar linear ODEs:** for
`a ≤ b`, `g, h` continuous on `Icc a b`, and `y₁ : ℝ`, there exists a continuous solution on
`Icc a b` with `y b = y₁`, solving `y'(s) = g(s) * y(s) + h(s)` within `Icc a b` on `Icc a b` and
in the two-sided sense on `Ioo a b`, unique among all continuous functions on `Icc a b` solving the
same equation on `Ioo a b` with terminal value `y₁` at `b`. -/
theorem existsUnique_backward_scalarLinearODE_Icc {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) (y₁ : ℝ) :
    ∃ y : ℝ → ℝ,
      ContinuousOn y (Icc a b) ∧ y b = y₁ ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt y (g s * y s + h s) (Icc a b) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt y (g s * y s + h s) s) ∧
      ∀ z : ℝ → ℝ, ContinuousOn z (Icc a b) → z b = y₁ →
        (∀ s ∈ Ioo a b, HasDerivAt z (g s * z s + h s) s) →
        ∀ s ∈ Icc a b, z s = y s :=
  ⟨backwardIntegratingFactor b g h y₁,
    continuousOn_backwardIntegratingFactor ordConnected_Icc (right_mem_Icc.mpr hab) hg hh y₁,
    backwardIntegratingFactor_term b g h y₁,
    fun _ hs ↦ hasDerivWithinAt_backwardIntegratingFactor ordConnected_Icc
      (right_mem_Icc.mpr hab) hs hg hh y₁,
    fun _ hs ↦ hasDerivAt_backwardIntegratingFactor_Ioo hs hg hh y₁,
    fun _ hz_cont hzb hz s hs ↦
      eq_backwardIntegratingFactor_of_hasDerivAt_Icc hab hg hh hz_cont hzb hz s hs⟩

/-- **Global existence and uniqueness on `ℝ` for backward terminal-value scalar linear ODEs:** for
globally continuous `g, h : ℝ → ℝ` and `b, y₁ : ℝ`, there is a unique function `y : ℝ → ℝ`
satisfying `y b = y₁` and `∀ s, HasDerivAt y (g s * y s + h s) s`. -/
theorem existsUnique_backward_scalarLinearODE {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) (b y₁ : ℝ) :
    ∃! y : ℝ → ℝ, y b = y₁ ∧ ∀ s : ℝ, HasDerivAt y (g s * y s + h s) s := by
  refine ⟨backwardIntegratingFactor b g h y₁,
    ⟨backwardIntegratingFactor_term b g h y₁,
      fun s ↦ hasDerivAt_backwardIntegratingFactor hg hh b y₁ s⟩,
    ?_⟩
  rintro y ⟨hyb, hy⟩
  ext s
  exact eq_backwardIntegratingFactor_of_hasDerivWithinAt ordConnected_univ (mem_univ b)
    hg.continuousOn hh.continuousOn hyb (fun t _ ↦ (hy t).hasDerivWithinAt) s (mem_univ s)

end BackwardDiff

section BackwardIntegralEq

/-- For `g` and `h` interval integrable on `a..b`, `ODE.backwardIntegratingFactor b g h y₁` is
absolutely continuous on `uIcc a b`. -/
theorem absolutelyContinuousOnInterval_backwardIntegratingFactor {a b : ℝ} {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) (y₁ : ℝ) :
    AbsolutelyContinuousOnInterval (backwardIntegratingFactor b g h y₁) a b := by
  rw [backwardIntegratingFactor_eq_forwardIntegratingFactor]
  exact (absolutelyContinuousOnInterval_forwardIntegratingFactor hg.symm hh.symm y₁).symm

/-- **Integral equation for `ODE.backwardIntegratingFactor` on `[a, b]`:** for `a ≤ b` and
`g, h` interval integrable on `a..b`, `y := ODE.backwardIntegratingFactor b g h y₁` satisfies
`y s = y₁ - ∫ τ in s..b, (g τ * y τ + h τ)` for all `s ∈ Icc a b`. -/
theorem backwardIntegratingFactor_integralEq {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) (y₁ : ℝ) :
    ∀ s ∈ Icc a b,
      backwardIntegratingFactor b g h y₁ s =
        y₁ - ∫ τ in s..b, (g τ * backwardIntegratingFactor b g h y₁ τ + h τ) := by
  intro s hs
  have hs_u : s ∈ uIcc b a := by rwa [uIcc_comm, uIcc_of_le hab]
  have hfwd := forwardIntegratingFactor_integralEq_uIcc hg.symm hh.symm y₁ s hs_u
  rw [← backwardIntegratingFactor_eq_forwardIntegratingFactor] at hfwd
  rwa [intervalIntegral.integral_symm s b, ← sub_eq_add_neg] at hfwd

/-- **Backward uniqueness for the Carathéodory linear integral equation on `[a, b]`:** if `a ≤ b`,
`g`, `h`, and `τ ↦ g τ * y τ` are interval integrable on `a..b`, and
`y s = y₁ - ∫ τ in s..b, (g τ * y τ + h τ)` for all `s ∈ Icc a b`, then
`y s = ODE.backwardIntegratingFactor b g h y₁ s` for all `s ∈ Icc a b`. -/
theorem eq_backwardIntegratingFactor_of_integralEq {a b y₁ : ℝ} (hab : a ≤ b)
    {g h y : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b)
    (hgy : IntervalIntegrable (fun τ ↦ g τ * y τ) volume a b)
    (hy_eq : ∀ s ∈ Icc a b, y s = y₁ - ∫ τ in s..b, (g τ * y τ + h τ)) :
    ∀ s ∈ Icc a b, y s = backwardIntegratingFactor b g h y₁ s := by
  have hy_eq' : ∀ s ∈ uIcc b a, y s = y₁ + ∫ τ in b..s, (g τ * y τ + h τ) := by
    intro s hs
    have hs_Icc : s ∈ Icc a b := by rwa [uIcc_comm, uIcc_of_le hab] at hs
    rw [intervalIntegral.integral_symm s b, ← sub_eq_add_neg]
    exact hy_eq s hs_Icc
  intro s hs
  have hs_u : s ∈ uIcc b a := by rwa [uIcc_comm, uIcc_of_le hab]
  rw [backwardIntegratingFactor_eq_forwardIntegratingFactor]
  exact eq_forwardIntegratingFactor_of_integralEq_uIcc hg.symm hh.symm hgy.symm hy_eq' s hs_u

end BackwardIntegralEq

/-! ### 6. Explicit constant-coefficient and sharpness witnesses -/

section Witnesses

/-- **Forward constant-coefficient witness:** solving `y'(s) = -y(s) + 1` with `y(0) = 0` via
`ODE.forwardIntegratingFactor` gives `1 - Real.exp (-s)` for every `s : ℝ`. -/
theorem forwardIntegratingFactor_const_witness (s : ℝ) :
    forwardIntegratingFactor 0 (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 s =
      1 - Real.exp (-s) := by
  let y : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hy0 : y 0 = 0 := by simp [y]
  have hy : ∀ t ∈ univ, HasDerivWithinAt y ((-1 : ℝ) * y t + 1) univ t := fun t _ ↦ by
    have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    have hd : HasDerivAt y (Real.exp (-t)) t := by
      simpa only [zero_sub, neg_neg] using (hasDerivAt_const t (1 : ℝ)).fun_sub hd_exp
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp only [y]
    ring
  exact (eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_univ (mem_univ 0)
    continuousOn_const continuousOn_const hy0 hy s (mem_univ s)).symm

/-- **Backward constant-coefficient witness:** solving `λ'(s) = λ(s) - 1` with `λ(1) = 0` via
`ODE.backwardIntegratingFactor` gives `1 - Real.exp (s - 1)` for every `s : ℝ`. -/
theorem backwardIntegratingFactor_const_witness (s : ℝ) :
    backwardIntegratingFactor 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) 0 s =
      1 - Real.exp (s - 1) := by
  let l : ℝ → ℝ := fun t ↦ 1 - Real.exp (t - 1)
  have hl1 : l 1 = 0 := by simp [l]
  have hl : ∀ t ∈ univ, HasDerivWithinAt l ((1 : ℝ) * l t + (-1 : ℝ)) univ t := fun t _ ↦ by
    have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (r - 1)) (Real.exp (t - 1)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const (1 : ℝ)).exp
    have hd : HasDerivAt l (-Real.exp (t - 1)) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub hd_exp
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp only [l]
    ring
  exact (eq_backwardIntegratingFactor_of_hasDerivWithinAt ordConnected_univ (mem_univ 1)
    continuousOn_const continuousOn_const hl1 hl s (mem_univ s)).symm

/-- **Sharpness counterexample (dropping the initial condition):** the linear ODE
`y'(s) = -y(s) + 1` admits two everywhere-differentiable global solutions differing at every
`s : ℝ` when the initial condition `y(0) = y₀` is omitted. -/
theorem not_unique_scalarLinearODE_without_init :
    ∃ y₁ y₂ : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt y₁ ((-1 : ℝ) * y₁ s + 1) s) ∧
      (∀ s : ℝ, HasDerivAt y₂ ((-1 : ℝ) * y₂ s + 1) s) ∧
      ∀ s : ℝ, y₁ s ≠ y₂ s := by
  refine ⟨fun _ ↦ (1 : ℝ), fun s ↦ 1 - Real.exp (-s), fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · simpa only [mul_one, neg_add_cancel] using hasDerivAt_const s (1 : ℝ)
  · have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg s).exp
    convert (hasDerivAt_const s (1 : ℝ)).fun_sub hd_exp using 1
    ring
  · intro heq
    have hpos : (0 : ℝ) < Real.exp (-s) := Real.exp_pos (-s)
    linarith

end Witnesses

end ODE
