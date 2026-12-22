/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.UnitaryPropagator
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

/-!
# Second- and Fourth-Order Magnus Expansions and Propagator Error Bounds

Second- and fourth-order Magnus exponential integrators for non-autonomous linear ODEs
$Y'(t) = A(t) Y(t)$ in real Banach algebras and $C^\star$-rings, following Magnus (1954),
Iserles–Munthe-Kaas–Nørsett–Zanna (2000), and Hochbruck–Lubich (2003).

## Main declarations

* `magnusTerm1`, `magnusTerm2`, `magnusOrder2`, `magnusOrder4`, `star_magnus*`,
  `exp_magnus*_mem_unitary`, `norm_magnusTerm*`: Magnus truncations, skew-adjointness, unitarity,
  and norm bounds.
* `leftDysonTerm`, `continuous_leftDysonTerm`, `op_leftDysonTerm`, `hasSum_leftDysonTerm`,
  `norm_leftDysonTerm_le`, `leftDysonTerm_one_shift_eq_magnusTerm1`, `leftDysonTerm_two_shift_eq`:
  left Dyson iterated integrals and exact Dyson–Magnus identities.
* `norm_linearPropagator_sub_exp_magnusOrder2_le`,
  `norm_linearPropagator_sub_exp_magnusOrder4_le`,
  `norm_linearPropagator_sub_exp_magnusOrder4_le_of_contDiff`: $O(h^3)$ and $O(h^5)$ local error
  bounds in real Banach $C^\star$-rings.
* `norm_leftOrderedProd_sub_leftOrderedProd_le_of_mem_unitary`,
  `norm_linearPropagator_sub_leftOrderedProd_magnusOrder2_le`,
  `norm_linearPropagator_sub_leftOrderedProd_magnusOrder4_le`: unitary telescoping and global
  propagator error bounds.
* `magnusWitnessPath`, `magnusWitnessPath_skewAdjoint`, `magnusTerm2_magnusWitnessPath_ne_zero`,
  `magnusWitnessPath_order2_and_order4_bounds`: concrete $2 \times 2$ non-autonomous Pauli witness.

## References

* Guannan Chen, Mohammadali Foroozandeh, Chris Budd, Pranav Singh, *Quantum simulation of
  highly-oscillatory many-body Hamiltonians for near-term devices*, arXiv:2312.08310 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set intervalIntegral
open scoped Nat Interval

namespace NumericalAnalysis

/-! ### 1. Second- and Fourth-Order Magnus Truncations -/

section MagnusDefs

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- First Magnus expansion term $\Omega_1(t_0, h) = \int_0^h A(t_0 + \zeta)\,d\zeta$. -/
@[expose]
def magnusTerm1 (A : ℝ → B) (t₀ h : ℝ) : B := ∫ ζ in (0 : ℝ)..h, A (t₀ + ζ)

/-- Unfolded integral formula for `NumericalAnalysis.magnusTerm1`. -/
theorem magnusTerm1_def (A : ℝ → B) (t₀ h : ℝ) :
    magnusTerm1 A t₀ h = ∫ ζ in (0 : ℝ)..h, A (t₀ + ζ) := rfl

/-- At step size `0`, the first Magnus term vanishes. -/
@[simp, grind =]
theorem magnusTerm1_zero (A : ℝ → B) (t₀ : ℝ) : magnusTerm1 A t₀ 0 = 0 := by simp [magnusTerm1_def]

/-- Second Magnus expansion term
$\Omega_2(t_0, h) = -\frac{1}{2} \int_0^h \int_0^\zeta [A(t_0 + \xi), A(t_0 + \zeta)]\,d\xi\,d\zeta
  = \frac{1}{2} \int_0^h \int_0^\zeta [A(t_0 + \zeta), A(t_0 + \xi)]\,d\xi\,d\zeta$. -/
@[expose]
def magnusTerm2 (A : ℝ → B) (t₀ h : ℝ) : B :=
  -(1 / 2 : ℝ) • ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ,
    (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ))

/-- Unfolded double-integral formula for `NumericalAnalysis.magnusTerm2`. -/
theorem magnusTerm2_def (A : ℝ → B) (t₀ h : ℝ) :
    magnusTerm2 A t₀ h = -(1 / 2 : ℝ) • ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ,
      (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ)) := rfl

/-- At step size `0`, the second Magnus term vanishes. -/
@[simp, grind =]
theorem magnusTerm2_zero (A : ℝ → B) (t₀ : ℝ) : magnusTerm2 A t₀ 0 = 0 := by simp [magnusTerm2_def]

/-- For a constant (autonomous) generator `A`, the second Magnus term vanishes identically. -/
@[simp]
theorem magnusTerm2_const (a : B) (t₀ h : ℝ) : magnusTerm2 (fun _ ↦ a) t₀ h = 0 := by
  simp [magnusTerm2_def]

/-- Second-order Magnus exponent $\Omega^{[2]}(t_0, h) = \Omega_1(t_0, h)$. -/
@[expose]
def magnusOrder2 (A : ℝ → B) (t₀ h : ℝ) : B := magnusTerm1 A t₀ h

/-- Unfolded formula for `NumericalAnalysis.magnusOrder2`. -/
theorem magnusOrder2_def (A : ℝ → B) (t₀ h : ℝ) : magnusOrder2 A t₀ h = magnusTerm1 A t₀ h := rfl

/-- At step size `0`, the second-order Magnus exponent vanishes. -/
@[simp, grind =]
theorem magnusOrder2_zero (A : ℝ → B) (t₀ : ℝ) : magnusOrder2 A t₀ 0 = 0 := by
  simp [magnusOrder2_def]

/-- Fourth-order Magnus exponent $\Omega^{[4]}(t_0, h) = \Omega_1(t_0, h) + \Omega_2(t_0, h)$. -/
@[expose]
def magnusOrder4 (A : ℝ → B) (t₀ h : ℝ) : B := magnusTerm1 A t₀ h + magnusTerm2 A t₀ h

/-- Unfolded sum formula for `NumericalAnalysis.magnusOrder4`. -/
theorem magnusOrder4_def (A : ℝ → B) (t₀ h : ℝ) :
    magnusOrder4 A t₀ h = magnusTerm1 A t₀ h + magnusTerm2 A t₀ h := rfl

/-- At step size `0`, the fourth-order Magnus exponent vanishes. -/
@[simp, grind =]
theorem magnusOrder4_zero (A : ℝ → B) (t₀ : ℝ) : magnusOrder4 A t₀ 0 = 0 := by
  simp [magnusOrder4_def]

/-- Norm bound for the first Magnus term: if `‖A s‖ ≤ ρ` on `[t₀, t₀ + h]` with `0 ≤ h`, then
`‖magnusTerm1 A t₀ h‖ ≤ ρ * h`. -/
theorem norm_magnusTerm1_le {A : ℝ → B} {t₀ h ρ : ℝ} (hh : 0 ≤ h)
    (hA : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ) : ‖magnusTerm1 A t₀ h‖ ≤ ρ * h := by
  rw [magnusTerm1_def]
  have hb : ∀ ζ ∈ uIoc (0 : ℝ) h, ‖A (t₀ + ζ)‖ ≤ ρ := fun ζ hζ ↦ by
    rw [uIoc_of_le hh] at hζ; exact hA (t₀ + ζ) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  simpa only [sub_zero, abs_of_nonneg hh] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

private lemma norm_magnusTerm2_of_comm_bound {A : ℝ → B} {t₀ h K : ℝ} (hh : 0 ≤ h)
    (hcomm : ∀ ζ ∈ Ioc (0 : ℝ) h, ∀ ξ ∈ uIoc (0 : ℝ) ζ,
      ‖A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ)‖ ≤ K) :
    ‖magnusTerm2 A t₀ h‖ ≤ (1 / 4 : ℝ) * K * h ^ 2 := by
  rw [magnusTerm2_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have houter : ∀ ζ ∈ Ioc (0 : ℝ) h,
      ‖∫ ξ in (0 : ℝ)..ζ, (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ))‖ ≤ K * ζ :=
    fun ζ hζ ↦ by simpa only [sub_zero, abs_of_nonneg hζ.1.le] using
      intervalIntegral.norm_integral_le_of_norm_le_const (hcomm ζ hζ)
  have hint : ‖∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ,
        (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ))‖ ≤ (1 / 2 : ℝ) * K * h ^ 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hh (Filter.Eventually.of_forall houter)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  nlinarith

omit [NormedAlgebra ℝ B] in
private lemma norm_comm_le_of_norm_le {x y : B} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y - y * x‖ ≤ 2 * a * b := by
  linarith [norm_sub_le (x * y) (y * x),
    (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ha),
    (norm_mul_le y x).trans (mul_le_mul hy hx (norm_nonneg _) hb)]

/-- Basic quadratic norm bound for the second Magnus term: if `‖A s‖ ≤ ρ` on `[t₀, t₀ + h]` with
`0 ≤ h`, then `‖magnusTerm2 A t₀ h‖ ≤ (1 / 2) * ρ ^ 2 * h ^ 2`. -/
theorem norm_magnusTerm2_le {A : ℝ → B} {t₀ h ρ : ℝ} (hh : 0 ≤ h)
    (hA : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ) :
    ‖magnusTerm2 A t₀ h‖ ≤ (1 / 2 : ℝ) * ρ ^ 2 * h ^ 2 := by
  have hρ : 0 ≤ ρ := (norm_nonneg (A t₀)).trans (hA t₀ ⟨le_rfl, by linarith⟩)
  refine (norm_magnusTerm2_of_comm_bound (K := 2 * ρ ^ 2) hh fun ζ hζ ξ hξ ↦ ?_).trans_eq (by ring)
  rw [uIoc_of_le hζ.1.le] at hξ
  exact (norm_comm_le_of_norm_le hρ hρ (hA _ ⟨by linarith [hξ.1], by linarith [hξ.2, hζ.2]⟩)
    (hA _ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)).trans_eq (by ring)

/-- Lipschitz-refined cubic norm bound for the second Magnus term: if `‖A s‖ ≤ ρ` and
`‖A s₁ - A s₂‖ ≤ γ₁ * |s₁ - s₂|` on `[t₀, t₀ + h]` with `0 ≤ h`, then
`‖magnusTerm2 A t₀ h‖ ≤ (1 / 6) * γ₁ * ρ * h ^ 3`. -/
theorem norm_magnusTerm2_le_of_lipschitz {A : ℝ → B} {t₀ h ρ γ₁ : ℝ} (hh : 0 ≤ h)
    (hA : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ)
    (hlip : ∀ s₁ ∈ Icc t₀ (t₀ + h), ∀ s₂ ∈ Icc t₀ (t₀ + h),
      ‖A s₁ - A s₂‖ ≤ γ₁ * |s₁ - s₂|) :
    ‖magnusTerm2 A t₀ h‖ ≤ (1 / 6 : ℝ) * γ₁ * ρ * h ^ 3 := by
  have hρ : 0 ≤ ρ := (norm_nonneg (A t₀)).trans (hA t₀ ⟨le_rfl, by linarith⟩)
  rw [magnusTerm2_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have houter : ∀ ζ ∈ Ioc (0 : ℝ) h,
      ‖∫ ξ in (0 : ℝ)..ζ, (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ))‖ ≤
        (γ₁ * ρ) * ζ ^ 2 := fun ζ hζ ↦ by
    have hζm : t₀ + ζ ∈ Icc t₀ (t₀ + h) := ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    have hinner : ∀ ξ ∈ Ioc (0 : ℝ) ζ,
        ‖A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ)‖ ≤ (2 * γ₁ * ρ) * (ζ - ξ) := by
      intro ξ hξ
      have hξm : t₀ + ξ ∈ Icc t₀ (t₀ + h) := ⟨by linarith [hξ.1], by linarith [hξ.2, hζ.2]⟩
      have hdiff : ‖A (t₀ + ξ) - A (t₀ + ζ)‖ ≤ γ₁ * (ζ - ξ) := by
        simpa only [show (t₀ + ξ) - (t₀ + ζ) = -(ζ - ξ) by ring, abs_neg,
          abs_of_nonneg (by linarith [hξ.2] : 0 ≤ ζ - ξ)] using hlip _ hξm _ hζm
      rw [show A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ) =
        (A (t₀ + ξ) - A (t₀ + ζ)) * A (t₀ + ζ) - A (t₀ + ζ) * (A (t₀ + ξ) - A (t₀ + ζ)) by
        noncomm_ring]
      exact (norm_comm_le_of_norm_le ((norm_nonneg _).trans hdiff) hρ hdiff (hA _ hζm)).trans_eq
        (by ring)
    refine (intervalIntegral.norm_integral_le_of_norm_le hζ.1.le
      (Filter.Eventually.of_forall hinner)
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      ).trans_eq ?_
    have hsub : ∫ x in (0 : ℝ)..ζ, (ζ - x) = ζ ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
        intervalIntegral.integral_const, integral_id]; simp only [sub_zero, smul_eq_mul]; ring
    rw [intervalIntegral.integral_const_mul, hsub]; ring
  have hint : ‖∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ,
        (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ))‖ ≤ (1 / 3 : ℝ) * γ₁ * ρ * h ^ 3 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hh (Filter.Eventually.of_forall houter)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  nlinarith

private lemma norm_magnusTerm2_le_of_midpoint_lip {A : ℝ → B} {A₀ : B} {t₀ h ρ γ₁ : ℝ}
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁)
    (hA_norm : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ) (hA₀ : ‖A₀‖ ≤ ρ)
    (hA_lip : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s - A₀‖ ≤ γ₁ * |s - (t₀ + h / 2)|) :
    ‖magnusTerm2 A t₀ h‖ ≤ (1 / 2 : ℝ) * γ₁ * ρ * h ^ 3 := by
  refine (norm_magnusTerm2_of_comm_bound (K := 2 * γ₁ * ρ * h) hh fun ζ hζ ξ hξ ↦ ?_).trans_eq
    (by ring)
  rw [uIoc_of_le hζ.1.le] at hξ
  have hξm : t₀ + ξ ∈ Icc t₀ (t₀ + h) := ⟨by linarith [hξ.1], by linarith [hξ.2, hζ.2]⟩
  have hζm : t₀ + ζ ∈ Icc t₀ (t₀ + h) := ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have hξd : ‖A (t₀ + ξ) - A₀‖ ≤ γ₁ * (h / 2) := (hA_lip _ hξm).trans <|
    mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hξ.1, hξ.2, hζ.2], by linarith [hξ.2, hζ.2]⟩) hγ₁
  have hζd : ‖A (t₀ + ζ) - A₀‖ ≤ γ₁ * (h / 2) := (hA_lip _ hζm).trans <|
    mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hζ.1], by linarith [hζ.2]⟩) hγ₁
  rw [show A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ) =
    ((A (t₀ + ξ) - A₀) * A (t₀ + ζ) - A (t₀ + ζ) * (A (t₀ + ξ) - A₀)) +
      (A₀ * (A (t₀ + ζ) - A₀) - (A (t₀ + ζ) - A₀) * A₀) by noncomm_ring]
  linarith [norm_add_le ((A (t₀ + ξ) - A₀) * A (t₀ + ζ) - A (t₀ + ζ) * (A (t₀ + ξ) - A₀))
      (A₀ * (A (t₀ + ζ) - A₀) - (A (t₀ + ζ) - A₀) * A₀),
    norm_comm_le_of_norm_le (by positivity) hρ hξd (hA_norm _ hζm),
    norm_comm_le_of_norm_le hρ (by positivity) hA₀ hζd]

end MagnusDefs

section MagnusSkew

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private lemma intervalIntegral_star [StarRing B] [ContinuousStar B] {f : ℝ → B}
    (hf : Continuous f) (a b : ℝ) : star (∫ s in a..b, f s) = ∫ s in a..b, star (f s) := by
  have : StarModule ℝ B :=
    ⟨fun r x ↦ by simpa using map_real_smul (starAddEquiv : B ≃+ B) continuous_star r x⟩
  exact ((starL ℝ : B ≃L[ℝ] B).toContinuousLinearMap.intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

private lemma magnusTerm2_inner_eq {A : ℝ → B} (hA : Continuous A) (t₀ ζ : ℝ) :
    ∫ ξ in (0 : ℝ)..ζ, (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ)) =
      (∫ ξ in (0 : ℝ)..ζ, A (t₀ + ξ)) * A (t₀ + ζ) -
        A (t₀ + ζ) * (∫ ξ in (0 : ℝ)..ζ, A (t₀ + ξ)) := by
  have hp : Continuous fun s ↦ A (t₀ + s) := hA.comp (continuous_const.add continuous_id)
  have h1 : Continuous fun ξ ↦ A (t₀ + ξ) * A (t₀ + ζ) := hp.mul continuous_const
  have h2 : Continuous fun ξ ↦ A (t₀ + ζ) * A (t₀ + ξ) := continuous_const.mul hp
  rw [intervalIntegral.integral_sub (μ := MeasureTheory.volume)
    (h1.intervalIntegrable 0 ζ) (h2.intervalIntegrable 0 ζ)]
  have hl := ((ContinuousLinearMap.mul ℝ B).flip (A (t₀ + ζ))).intervalIntegral_comp_comm
    (hp.intervalIntegrable (μ := MeasureTheory.volume) 0 ζ)
  have hr := (ContinuousLinearMap.mul ℝ B (A (t₀ + ζ))).intervalIntegral_comp_comm
    (hp.intervalIntegrable (μ := MeasureTheory.volume) 0 ζ)
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
    congrArg₂ (· - ·) hl hr

/-- For a continuous skew-adjoint path `A`, the first Magnus term is skew-adjoint. -/
theorem star_magnusTerm1 [StarRing B] [ContinuousStar B] {A : ℝ → B} (hA : Continuous A)
    (hskew : ∀ t, star (A t) = -A t) (t₀ h : ℝ) :
    star (magnusTerm1 A t₀ h) = -magnusTerm1 A t₀ h := by
  have hp : Continuous fun ζ ↦ A (t₀ + ζ) := hA.comp (continuous_const.add continuous_id)
  rw [magnusTerm1_def, intervalIntegral_star hp]; simp only [hskew, intervalIntegral.integral_neg]

/-- For a continuous skew-adjoint path `A`, the second Magnus term is skew-adjoint. -/
theorem star_magnusTerm2 [StarRing B] [ContinuousStar B] {A : ℝ → B} (hA : Continuous A)
    (hskew : ∀ t, star (A t) = -A t) (t₀ h : ℝ) :
    star (magnusTerm2 A t₀ h) = -magnusTerm2 A t₀ h := by
  have : StarModule ℝ B :=
    ⟨fun r x ↦ by simpa using map_real_smul (starAddEquiv : B ≃+ B) continuous_star r x⟩
  have hp : Continuous fun s ↦ A (t₀ + s) := hA.comp (continuous_const.add continuous_id)
  have hM1_c : Continuous fun ζ ↦ ∫ ξ in (0 : ℝ)..ζ, A (t₀ + ξ) :=
    continuous_primitive (fun _ _ ↦ hp.intervalIntegrable _ _) 0
  have houter_c : Continuous fun ζ ↦ ∫ ξ in (0 : ℝ)..ζ,
      (A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ)) := by
    simp_rw [magnusTerm2_inner_eq hA t₀]; exact (hM1_c.mul hp).sub (hp.mul hM1_c)
  rw [magnusTerm2_def, star_smul, star_trivial, intervalIntegral_star houter_c, ← smul_neg,
    ← intervalIntegral.integral_neg]
  congr 1; refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
  have hsub_c : Continuous fun ξ ↦ A (t₀ + ξ) * A (t₀ + ζ) - A (t₀ + ζ) * A (t₀ + ξ) :=
    (hp.mul continuous_const).sub (continuous_const.mul hp)
  rw [intervalIntegral_star hsub_c, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by
    simp only [star_sub, star_mul, hskew, neg_mul, mul_neg, neg_neg, neg_sub]

/-- For a continuous skew-adjoint path `A`, the second-order Magnus exponent is skew-adjoint. -/
theorem star_magnusOrder2 [StarRing B] [ContinuousStar B] {A : ℝ → B} (hA : Continuous A)
    (hskew : ∀ t, star (A t) = -A t) (t₀ h : ℝ) :
    star (magnusOrder2 A t₀ h) = -magnusOrder2 A t₀ h := star_magnusTerm1 hA hskew t₀ h

/-- For a continuous skew-adjoint path `A`, the fourth-order Magnus exponent is skew-adjoint. -/
theorem star_magnusOrder4 [StarRing B] [ContinuousStar B] {A : ℝ → B} (hA : Continuous A)
    (hskew : ∀ t, star (A t) = -A t) (t₀ h : ℝ) :
    star (magnusOrder4 A t₀ h) = -magnusOrder4 A t₀ h := by
  rw [magnusOrder4_def, star_add, star_magnusTerm1 hA hskew, star_magnusTerm2 hA hskew, neg_add]

/-- The exponential of the second-order Magnus truncation of a continuous skew-adjoint path is
unitary. -/
theorem exp_magnusOrder2_mem_unitary [StarRing B] [ContinuousStar B] {A : ℝ → B}
    (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t) (t₀ h : ℝ) :
    NormedSpace.exp (magnusOrder2 A t₀ h) ∈ unitary B := by
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (star_magnusOrder2 hA hskew t₀ h))

/-- The exponential of the fourth-order Magnus truncation of a continuous skew-adjoint path is
unitary. -/
theorem exp_magnusOrder4_mem_unitary [StarRing B] [ContinuousStar B] {A : ℝ → B}
    (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t) (t₀ h : ℝ) :
    NormedSpace.exp (magnusOrder4 A t₀ h) ∈ unitary B := by
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (star_magnusOrder4 hA hskew t₀ h))

end MagnusSkew

/-! ### 2. Left Dyson Iterated Integrals and Exact Dyson–Magnus Identities -/

section LeftDyson

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The `n`-th iterated integral term of the left Dyson series of `p : ℝ → B`:
`leftDysonTerm p 0 t = 1` and `leftDysonTerm p (n + 1) t = ∫ s in 0..t, p s * leftDysonTerm p n s`.
-/
@[expose]
def leftDysonTerm (p : ℝ → B) : ℕ → ℝ → B
  | 0, _ => 1
  | n + 1, t => ∫ s in (0 : ℝ)..t, p s * leftDysonTerm p n s

/-- Base case `n = 0` of `NumericalAnalysis.leftDysonTerm`. -/
@[simp, grind =]
theorem leftDysonTerm_zero (p : ℝ → B) (t : ℝ) : leftDysonTerm p 0 t = 1 := rfl

/-- Recursive step of `NumericalAnalysis.leftDysonTerm`. -/
theorem leftDysonTerm_succ (p : ℝ → B) (n : ℕ) (t : ℝ) :
    leftDysonTerm p (n + 1) t = ∫ s in (0 : ℝ)..t, p s * leftDysonTerm p n s := rfl

/-- Every positive-order left Dyson term vanishes at time `0`. -/
@[simp, grind =]
theorem leftDysonTerm_succ_zero (p : ℝ → B) (n : ℕ) : leftDysonTerm p (n + 1) 0 = 0 := by
  simp [leftDysonTerm_succ]

/-- The left Dyson terms of a continuous path are continuous in time. -/
theorem continuous_leftDysonTerm {p : ℝ → B} (hp : Continuous p) (n : ℕ) :
    Continuous (leftDysonTerm p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hmul : Continuous fun s ↦ p s * leftDysonTerm p n s := hp.mul ih
    simpa only [funext (leftDysonTerm_succ p n)] using
      continuous_primitive (fun _ _ ↦ hmul.intervalIntegrable _ _) 0

/-- Passing to the opposite algebra identifies `leftDysonTerm p n t` with `TauCeti.dysonTerm` of
the opposite path `s ↦ MulOpposite.op (p s)`. -/
theorem op_leftDysonTerm [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) (n : ℕ) (t : ℝ) :
    MulOpposite.op (leftDysonTerm p n t) =
      TauCeti.dysonTerm (fun s ↦ MulOpposite.op (p s)) n t := by
  induction n generalizing t with
  | zero => simp [leftDysonTerm_zero]
  | succ n ih =>
    rw [leftDysonTerm_succ, TauCeti.dysonTerm_succ]
    have hint : IntervalIntegrable (fun s ↦ p s * leftDysonTerm p n s) MeasureTheory.volume 0 t :=
      (hp.mul (continuous_leftDysonTerm hp n)).intervalIntegrable 0 t
    let e := (MulOpposite.opContinuousLinearEquiv ℝ : B ≃L[ℝ] Bᵐᵒᵖ).toContinuousLinearMap
    simpa only [e, ContinuousLinearEquiv.coe_coe, MulOpposite.opContinuousLinearEquiv_apply,
      Function.comp_def, MulOpposite.op_mul, ih] using (e.intervalIntegral_comp_comm hint).symm

/-- The left Dyson iterated integrals sum to `TauCeti.dysonSeriesLeft p t` for any continuous path
`p` in a complete real Banach algebra. -/
theorem hasSum_leftDysonTerm [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) (t : ℝ) :
    HasSum (fun n ↦ leftDysonTerm p n t) (TauCeti.dysonSeriesLeft p t) := by
  have hunop := (TauCeti.hasSum_dysonSeries (MulOpposite.continuous_op.comp hp) t).map
    (MulOpposite.opContinuousLinearEquiv ℝ : B ≃L[ℝ] Bᵐᵒᵖ).symm.toAddMonoidHom
    (MulOpposite.opContinuousLinearEquiv ℝ).symm.continuous
  have hsum_eq :
      (MulOpposite.opContinuousLinearEquiv ℝ : B ≃L[ℝ] Bᵐᵒᵖ).symm.toAddMonoidHom
        (TauCeti.dysonSeries (MulOpposite.op ∘ p) t) = TauCeti.dysonSeriesLeft p t := by
    change MulOpposite.unop (TauCeti.dysonSeries (fun s ↦ MulOpposite.op (p s)) t) = _
    rw [← TauCeti.op_dysonSeriesLeft, MulOpposite.unop_op]
  rw [hsum_eq] at hunop; refine hunop.congr_fun fun n ↦ ?_
  change leftDysonTerm p n t =
    MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (p s)) n t)
  rw [← op_leftDysonTerm hp n t, MulOpposite.unop_op]

/-- Factorial norm bound for `leftDysonTerm` using only a bound on the unordered interval `[[0, h]]`
(in particular on `[0, h]` when `0 ≤ h`). -/
theorem norm_leftDysonTerm_le {p : ℝ → B} {h ρ : ℝ}
    (hρ : ∀ s ∈ uIcc (0 : ℝ) h, ‖p s‖ ≤ ρ) (n : ℕ) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) h) :
    ‖leftDysonTerm p n t‖ ≤ ‖(1 : B)‖ * (ρ * |t|) ^ n / (n ! : ℝ) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg (p 0)).trans (hρ 0 Set.left_mem_uIcc)
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    set K := ‖(1 : B)‖ * ρ ^ (n + 1) / (n ! : ℝ)
    have hbound : ∀ s ∈ uIoc (0 : ℝ) t, ‖p s * leftDysonTerm p n s‖ ≤ K * |s| ^ n := fun s hs ↦ by
      have hsh := Set.uIcc_subset_uIcc Set.left_mem_uIcc ht (Set.uIoc_subset_uIcc hs)
      exact ((norm_mul_le _ _).trans (mul_le_mul (hρ s hsh) (ih hsh) (norm_nonneg _) hρ0)).trans_eq
        (by simp only [K]; ring)
    rw [leftDysonTerm_succ]
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable _ _)).trans_eq ?_
    have hint : |∫ s in (0 : ℝ)..t, |s| ^ n| = |t| ^ (n + 1) / (n + 1 : ℝ) := by
      have h := integral_pow_abs_sub_uIoc (a := (0 : ℝ)) (b := t) (n := n)
      simp only [sub_zero] at h; rw [abs_intervalIntegral_eq, h, abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint, abs_of_nonneg (by positivity),
      Nat.factorial_succ]; simp only [K]; push_cast; field_simp; ring

/-- Exact first-order Dyson–Magnus identity: the degree-1 left Dyson term of the shifted path
`s ↦ A (t₀ + s)` equals `magnusTerm1 A t₀ h`. -/
theorem leftDysonTerm_one_shift_eq_magnusTerm1 (A : ℝ → B) (t₀ h : ℝ) :
    leftDysonTerm (fun s ↦ A (t₀ + s)) 1 h = magnusTerm1 A t₀ h := by
  simp [leftDysonTerm, magnusTerm1_def]

/-- Exact second-order Dyson–Magnus identity: for any continuous path `A : ℝ → B`,
$D_2(h) = \frac{1}{2} \Omega_1(t_0, h)^2 + \Omega_2(t_0, h)$, proved directly via the fundamental
theorem of calculus. -/
theorem leftDysonTerm_two_shift_eq [CompleteSpace B] {A : ℝ → B} (hA : Continuous A) (t₀ h : ℝ) :
    leftDysonTerm (fun s ↦ A (t₀ + s)) 2 h =
      (1 / 2 : ℝ) • (magnusTerm1 A t₀ h ^ 2) + magnusTerm2 A t₀ h := by
  let p : ℝ → B := fun s ↦ A (t₀ + s); let M₁ : ℝ → B := fun t ↦ ∫ s in (0 : ℝ)..t, p s
  have hp : Continuous p := hA.comp (continuous_const.add continuous_id)
  have hM₁_d : ∀ t, HasDerivAt M₁ (p t) t := fun t ↦ (hp.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hM₁_c : Continuous M₁ := continuous_iff_continuousAt.mpr fun t ↦ (hM₁_d t).continuousAt
  have hD2_d : ∀ t, HasDerivAt (leftDysonTerm p 2) (p t * M₁ t) t := fun t ↦ by
    rw [show leftDysonTerm p 2 = fun τ ↦ ∫ s in (0 : ℝ)..τ, p s * M₁ s by
      ext τ; rw [leftDysonTerm_succ]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [leftDysonTerm, M₁] ]
    exact ((hp.mul hM₁_c).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hM2_d : ∀ t, HasDerivAt (magnusTerm2 A t₀)
      (-(1 / 2 : ℝ) • (M₁ t * p t - p t * M₁ t)) t := fun t ↦ by
    rw [show magnusTerm2 A t₀ =
        fun τ ↦ -(1 / 2 : ℝ) • ∫ ζ in (0 : ℝ)..τ, (M₁ ζ * p ζ - p ζ * M₁ ζ) by
      ext τ; rw [magnusTerm2_def]; congr 1
      exact intervalIntegral.integral_congr fun ζ _ ↦ magnusTerm2_inner_eq hA t₀ ζ]
    exact ((((hM₁_c.mul hp).sub (hp.mul hM₁_c)).integral_hasStrictDerivAt 0 t).hasDerivAt
      ).const_smul (-(1 / 2 : ℝ))
  have hsq_d : ∀ t, HasDerivAt (fun τ ↦ (1 / 2 : ℝ) • (M₁ τ ^ 2))
      ((1 / 2 : ℝ) • (p t * M₁ t + M₁ t * p t)) t := fun t ↦
    (((hM₁_d t).mul (hM₁_d t)).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [sq])
  let D : ℝ → B := fun t ↦ leftDysonTerm p 2 t - ((1 / 2 : ℝ) • (M₁ t ^ 2) + magnusTerm2 A t₀ t)
  have hD_d : ∀ t, HasDerivAt D 0 t := fun t ↦
    ((hD2_d t).sub ((hsq_d t).add (hM2_d t))).congr_deriv (by module)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hD_d t).differentiableAt)
    (fun t ↦ (hD_d t).deriv) h 0
  rw [show D 0 = 0 by simp [D, M₁] ] at hconst; exact sub_eq_zero.mp hconst

end LeftDyson

/-! ### 3. Sharp Second- and Fourth-Order Magnus Local Error Bounds -/

private lemma norm_add_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_sub_le (a + b) c, norm_add_le a b]

private lemma norm_add_sub_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_sub_le (a + b - c) d, norm_add_sub_le a b c]

private lemma norm_add_sub_sub_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b - c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  linarith [norm_sub_le (a + b - c - d) e, norm_add_sub_sub_le a b c d]

section CStarHelpers

variable {B : Type*} [NormedRing B] [StarRing B] [CStarRing B]

private lemma norm_one_le_one_of_cstarRing : ‖(1 : B)‖ ≤ 1 := by
  by_cases h : Nontrivial B
  · exact le_of_eq CStarRing.norm_one
  · rw [not_nontrivial_iff_subsingleton] at h; simp [Subsingleton.elim (1 : B) 0]

private lemma norm_le_one_of_mem_unitary {U : B} (hU : U ∈ unitary B) : ‖U‖ ≤ 1 := by
  by_cases h : Nontrivial B
  · exact le_of_eq (CStarRing.norm_of_mem_unitary hU)
  · rw [not_nontrivial_iff_subsingleton] at h; simp [Subsingleton.elim U 0]

private lemma norm_pow_add_sub_pow_le (x y : B) :
    ∀ n : ℕ, ‖(x + y) ^ n - x ^ n‖ ≤ (‖x‖ + ‖y‖) ^ n - ‖x‖ ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := norm_pow_add_sub_pow_le x y n
    have hpow : ‖(x + y) ^ n‖ ≤ (‖x‖ + ‖y‖) ^ n := by
      cases n with
      | zero => simpa using norm_one_le_one_of_cstarRing (B := B)
      | succ k =>
        exact (norm_pow_le' (x + y) k.succ_pos).trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) _)
    rw [show (x + y) ^ (n + 1) - x ^ (n + 1) = x * ((x + y) ^ n - x ^ n) + y * (x + y) ^ n by
      rw [pow_succ' (x + y) n, pow_succ' x n]; noncomm_ring]
    linarith [norm_add_le (x * ((x + y) ^ n - x ^ n)) (y * (x + y) ^ n),
      (norm_mul_le x ((x + y) ^ n - x ^ n)).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _)),
      (norm_mul_le y ((x + y) ^ n)).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)),
      show ‖x‖ * ((‖x‖ + ‖y‖) ^ n - ‖x‖ ^ n) + ‖y‖ * (‖x‖ + ‖y‖) ^ n =
        (‖x‖ + ‖y‖) ^ (n + 1) - ‖x‖ ^ (n + 1) by ring]

omit [StarRing B] [CStarRing B] in
private lemma norm_pow_sub_pow_le {x y : B} {M : ℝ} (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ∀ n : ℕ, ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1 : ℝ) * M ^ n * ‖x - y‖
  | 0 => by simp
  | n + 1 => by
    have ih := norm_pow_sub_pow_le hM hx hy n
    have hxpow : ‖x ^ (n + 1)‖ ≤ M ^ (n + 1) :=
      (norm_pow_le' x (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
    rw [show x ^ (n + 2) - y ^ (n + 2) =
      (x - y) * x ^ (n + 1) + y * (x ^ (n + 1) - y ^ (n + 1)) by
      rw [pow_succ' x (n + 1), pow_succ' y (n + 1)]; noncomm_ring]
    have hring : ‖x - y‖ * M ^ (n + 1) + M * ((n + 1 : ℝ) * M ^ n * ‖x - y‖) =
        ((n + 1 : ℕ) + 1 : ℝ) * M ^ (n + 1) * ‖x - y‖ := by push_cast; ring
    linarith [norm_add_le ((x - y) * x ^ (n + 1)) (y * (x ^ (n + 1) - y ^ (n + 1))),
      (norm_mul_le (x - y) (x ^ (n + 1))).trans (mul_le_mul_of_nonneg_left hxpow (norm_nonneg _)),
      (norm_mul_le y (x ^ (n + 1) - y ^ (n + 1))).trans (mul_le_mul hy ih (norm_nonneg _) hM)]

private lemma norm_exp_higher_M2_terms_le [NormedAlgebra ℝ B] {M₁ M₂ : B}
    {h ρ γ₁ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁) (hρh : ρ * h ≤ 1)
    (hM₁ : ‖M₁‖ ≤ ρ * h) (hM₂ : ‖M₂‖ ≤ (1 / 2 : ℝ) * γ₁ * ρ * h ^ 3)
    (hM₂_rh : ‖M₂‖ ≤ (1 / 2 : ℝ) * (ρ * h)) :
    ‖(1 / 2 : ℝ) • M₂ ^ 2‖ + ‖(1 / 6 : ℝ) • ((M₁ + M₂) ^ 3 - M₁ ^ 3)‖ +
        ‖(1 / 24 : ℝ) • ((M₁ + M₂) ^ 4 - M₁ ^ 4)‖ ≤
      (1 / 8 : ℝ) * γ₁ ^ 2 * ρ * h ^ 5 + (3 / 4 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 := by
  have hρh0 : 0 ≤ ρ * h := mul_nonneg hρ hh
  have hC : ‖(1 / 2 : ℝ) • M₂ ^ 2‖ ≤ (1 / 8 : ℝ) * γ₁ ^ 2 * ρ * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
    have hm := (norm_mul_le M₂ M₂).trans (mul_le_mul hM₂ hM₂ (norm_nonneg _) (by positivity))
    nlinarith [show 0 ≤ γ₁ ^ 2 * ρ * h ^ 5 by positivity,
      show (1 / 2 : ℝ) * ((1 / 2 : ℝ) * γ₁ * ρ * h ^ 3 * ((1 / 2 : ℝ) * γ₁ * ρ * h ^ 3)) =
        (1 / 8 : ℝ) * (ρ * h) * (γ₁ ^ 2 * ρ * h ^ 5) by ring]
  have hD : ‖(1 / 6 : ℝ) • ((M₁ + M₂) ^ 3 - M₁ ^ 3)‖ ≤ (1 / 2 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 := (norm_pow_add_sub_pow_le M₁ M₂ 3).trans_eq
      (show (‖M₁‖ + ‖M₂‖) ^ 3 - ‖M₁‖ ^ 3 =
        ‖M₂‖ * (3 * ‖M₁‖ ^ 2 + 3 * ‖M₁‖ * ‖M₂‖ + ‖M₂‖ ^ 2) by ring)
    have hinner : 3 * ‖M₁‖ ^ 2 + 3 * ‖M₁‖ * ‖M₂‖ + ‖M₂‖ ^ 2 ≤ (19 / 4 : ℝ) * (ρ * h) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hM₁ 2,
        mul_le_mul hM₁ hM₂_rh (norm_nonneg _) hρh0, pow_le_pow_left₀ (norm_nonneg _) hM₂_rh 2]
    linarith [mul_le_mul hM₂ hinner (by positivity) (by positivity),
      show 0 ≤ γ₁ * ρ ^ 3 * h ^ 5 by positivity,
      show ((1 / 2 : ℝ) * γ₁ * ρ * h ^ 3) * ((19 / 4 : ℝ) * (ρ * h) ^ 2) =
        (19 / 8 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 by ring]
  have hE : ‖(1 / 24 : ℝ) • ((M₁ + M₂) ^ 4 - M₁ ^ 4)‖ ≤ (1 / 4 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4 := (norm_pow_add_sub_pow_le M₁ M₂ 4).trans_eq
      (show (‖M₁‖ + ‖M₂‖) ^ 4 - ‖M₁‖ ^ 4 =
        ‖M₂‖ * (4 * ‖M₁‖ ^ 3 + 6 * ‖M₁‖ ^ 2 * ‖M₂‖ + 4 * ‖M₁‖ * ‖M₂‖ ^ 2 + ‖M₂‖ ^ 3) by ring)
    have hinner : 4 * ‖M₁‖ ^ 3 + 6 * ‖M₁‖ ^ 2 * ‖M₂‖ + 4 * ‖M₁‖ * ‖M₂‖ ^ 2 + ‖M₂‖ ^ 3 ≤
        (65 / 8 : ℝ) * (ρ * h) ^ 2 := by
      have hcube : (ρ * h) ^ 3 ≤ (ρ * h) ^ 2 := by nlinarith [sq_nonneg (ρ * h)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hM₁ 3,
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hM₁ 2) hM₂_rh (norm_nonneg _) (by positivity),
        mul_le_mul hM₁ (pow_le_pow_left₀ (norm_nonneg _) hM₂_rh 2) (by positivity) hρh0,
        pow_le_pow_left₀ (norm_nonneg _) hM₂_rh 3]
    linarith [mul_le_mul hM₂ hinner (by positivity) (by positivity),
      show 0 ≤ γ₁ * ρ ^ 3 * h ^ 5 by positivity,
      show ((1 / 2 : ℝ) * γ₁ * ρ * h ^ 3) * ((65 / 8 : ℝ) * (ρ * h) ^ 2) =
        (65 / 16 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 by ring]
  linarith

end CStarHelpers

section LocalError

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

omit [CompleteSpace B] in
private lemma expPartialSum_three (x : B) :
    ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • x ^ k) = 1 + x + (1 / 2 : ℝ) • x ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial]; norm_num

omit [CompleteSpace B] in
private lemma expPartialSum_five (x : B) :
    ∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ • x ^ k) =
      1 + x + (1 / 2 : ℝ) • x ^ 2 + (1 / 6 : ℝ) • x ^ 3 + (1 / 24 : ℝ) • x ^ 4 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial]; norm_num

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]

private lemma exp_three_halves_le_nine : Real.exp (3 / 2 : ℝ) ≤ 9 := by
  have h1 : Real.exp (3 / 2 : ℝ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  nlinarith [exp_one_le_three, Real.exp_pos 1,
    show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private lemma norm_tsum_sub_partialSum_le {f : ℕ → B} {S : B}
    (hsum : HasSum f S) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ n, ‖f n‖ ≤ r ^ n / (n ! : ℝ)) (m : ℕ) :
    ‖S - ∑ k ∈ Finset.range m, f k‖ ≤ r ^ m / (m ! : ℝ) * Real.exp r := by
  have htail : HasSum (fun k ↦ f (k + m)) (S - ∑ k ∈ Finset.range m, f k) := by
    rw [hasSum_nat_add_iff' m]; exact hsum
  have hdom : HasSum (fun k ↦ r ^ m / (m ! : ℝ) * (r ^ k / (k ! : ℝ)))
      (r ^ m / (m ! : ℝ) * Real.exp r) := by
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_apply_eq_div'] using
      (NormedSpace.expSeries_div_hasSum_exp r).mul_left (r ^ m / (m ! : ℝ))
  have hbound : ∀ k, ‖f (k + m)‖ ≤ r ^ m / (m ! : ℝ) * (r ^ k / (k ! : ℝ)) := fun k ↦ by
    refine (hf (k + m)).trans ?_
    have hfac : (m ! : ℝ) * (k ! : ℝ) ≤ ((k + m)! : ℝ) := by
      have hnat : m ! * k ! ≤ (k + m)! := by
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
        have hpos : 1 ≤ (k + m).choose m := Nat.choose_pos (Nat.le_add_left m k)
        rw [Nat.add_sub_cancel] at hch; nlinarith
      exact_mod_cast hnat
    rw [pow_add, mul_comm (r ^ k) (r ^ m), ← mul_div_mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hns : Summable fun k ↦ ‖f (k + m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hdom.summable
  rw [← htail.tsum_eq]
  exact (norm_tsum_le_tsum_norm hns).trans
    ((hns.tsum_le_tsum hbound hdom.summable).trans_eq hdom.tsum_eq)

private lemma norm_dysonSeriesLeft_sub_partialSum_le [StarRing B] [CStarRing B]
    {p : ℝ → B} (hp : Continuous p) {h ρ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hbound : ∀ s ∈ Icc (0 : ℝ) h, ‖p s‖ ≤ ρ) (m : ℕ) :
    ‖TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range m, leftDysonTerm p k h‖ ≤
      (ρ * h) ^ m / (m ! : ℝ) * Real.exp (ρ * h) := by
  refine norm_tsum_sub_partialSum_le (hasSum_leftDysonTerm hp h) (by positivity) (fun n ↦ ?_) m
  have huIcc : ∀ s ∈ uIcc (0 : ℝ) h, ‖p s‖ ≤ ρ := by rwa [uIcc_of_le hh]
  have h1 := norm_leftDysonTerm_le huIcc n Set.right_mem_uIcc
  rw [abs_of_nonneg hh] at h1
  exact (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    norm_one_le_one_of_cstarRing (by positivity)) (by positivity))).trans_eq (by ring)

private lemma norm_exp_sub_partialSum_le [StarRing B] [CStarRing B] (x : B) (m : ℕ) :
    ‖NormedSpace.exp x - ∑ k ∈ Finset.range m, ((k ! : ℝ)⁻¹ • x ^ k)‖ ≤
      ‖x‖ ^ m / (m ! : ℝ) * Real.exp ‖x‖ := by
  refine norm_tsum_sub_partialSum_le (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
    (norm_nonneg x) (fun n ↦ ?_) m
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]; gcongr
  cases n with
  | zero => simpa using norm_one_le_one_of_cstarRing (B := B)
  | succ k => exact norm_pow_le' x k.succ_pos

private lemma leftDysonTerm_const (a : B) (n : ℕ) (t : ℝ) :
    leftDysonTerm (fun _ ↦ a) n t = (t ^ n / (n ! : ℝ)) • a ^ n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [leftDysonTerm_succ]; simp_rw [ih, mul_smul_comm, ← pow_succ']
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      zero_pow (Nat.succ_ne_zero n), sub_zero]
    congr 1; field_simp

omit [CompleteSpace B] in
private lemma norm_leftDysonTerm_sub_le [StarRing B] [CStarRing B] {p q : ℝ → B}
    (hp : Continuous p) (hq : Continuous q) {h M δ : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hpM : ∀ s ∈ Icc (0 : ℝ) h, ‖p s‖ ≤ M) (hqM : ∀ s ∈ Icc (0 : ℝ) h, ‖q s‖ ≤ M)
    (hpq : ∀ s ∈ Icc (0 : ℝ) h, ‖p s - q s‖ ≤ δ) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    ‖leftDysonTerm p (n + 1) t - leftDysonTerm q (n + 1) t‖ ≤
      δ * M ^ n * t ^ (n + 1) / (n ! : ℝ) := by
  have hpu : ∀ s ∈ uIcc (0 : ℝ) h, ‖p s‖ ≤ M := by rwa [uIcc_of_le hh]
  induction n generalizing t with
  | zero =>
    rw [leftDysonTerm_succ, leftDysonTerm_succ]
    simp only [leftDysonTerm_zero, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
    have hdiff : ∀ s ∈ uIoc (0 : ℝ) t, ‖p s - q s‖ ≤ δ := fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; exact hpq s ⟨hs.1.le, hs.2.trans ht.2⟩
    simpa only [sub_zero, abs_of_nonneg ht.1, zero_add, pow_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hdiff
  | succ n ih =>
    have hp1 : Continuous fun s ↦ p s * leftDysonTerm p (n + 1) s :=
      hp.mul (continuous_leftDysonTerm hp (n + 1))
    have hq1 : Continuous fun s ↦ q s * leftDysonTerm q (n + 1) s :=
      hq.mul (continuous_leftDysonTerm hq (n + 1))
    rw [leftDysonTerm_succ, leftDysonTerm_succ, ← intervalIntegral.integral_sub
      (μ := MeasureTheory.volume) (hp1.intervalIntegrable 0 t) (hq1.intervalIntegrable 0 t)]
    set K := δ * M ^ (n + 1) * ((n + 2 : ℝ) / ((n + 1)! : ℝ))
    have hbound : ∀ s ∈ Ioc (0 : ℝ) t,
        ‖p s * leftDysonTerm p (n + 1) s - q s * leftDysonTerm q (n + 1) s‖ ≤
          K * s ^ (n + 1) := fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1.le
      have hsm : s ∈ Icc (0 : ℝ) h := ⟨hs0, hs.2.trans ht.2⟩
      have hsu : s ∈ uIcc (0 : ℝ) h := by rwa [uIcc_of_le hh]
      have hDp : ‖leftDysonTerm p (n + 1) s‖ ≤ (M * s) ^ (n + 1) / ((n + 1)! : ℝ) := by
        have h1 := norm_leftDysonTerm_le hpu (n + 1) hsu; rw [abs_of_nonneg hs0] at h1
        exact (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          norm_one_le_one_of_cstarRing (by positivity)) (by positivity))).trans_eq (by ring)
      have hK : δ * ((M * s) ^ (n + 1) / ((n + 1)! : ℝ)) +
          M * (δ * M ^ n * s ^ (n + 1) / (n ! : ℝ)) = K * s ^ (n + 1) := by
        simp only [K, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp; ring
      rw [show p s * leftDysonTerm p (n + 1) s - q s * leftDysonTerm q (n + 1) s =
        (p s - q s) * leftDysonTerm p (n + 1) s +
          q s * (leftDysonTerm p (n + 1) s - leftDysonTerm q (n + 1) s) by noncomm_ring]
      linarith [norm_add_le ((p s - q s) * leftDysonTerm p (n + 1) s)
          (q s * (leftDysonTerm p (n + 1) s - leftDysonTerm q (n + 1) s)),
        (norm_mul_le (p s - q s) (leftDysonTerm p (n + 1) s)).trans
          (mul_le_mul (hpq s hsm) hDp (norm_nonneg _) hδ),
        (norm_mul_le (q s) (leftDysonTerm p (n + 1) s - leftDysonTerm q (n + 1) s)).trans
          (mul_le_mul (hqM s hsm) (ih hsm) (norm_nonneg _) hM)]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall hbound)
      ((continuous_const.mul (continuous_id.pow (n + 1))).intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [K, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; field_simp; ring

private def poly6 (c₂ c₃ c₄ c₅ c₆ τ : ℝ) : ℝ :=
  c₂ * τ ^ 2 + c₃ * τ ^ 3 + c₄ * τ ^ 4 + c₅ * τ ^ 5 + c₆ * τ ^ 6

omit [CompleteSpace B] in
private lemma continuous_affine (A₀ A₁ : B) (h : ℝ) :
    Continuous (fun s : ℝ ↦ A₀ + (s - h / 2) • A₁) :=
  continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

omit [CompleteSpace B] in
private lemma hasDerivAt_poly6 (c₂ c₃ c₄ c₅ c₆ s : ℝ) (v : B) :
    HasDerivAt (fun τ ↦ poly6 c₂ c₃ c₄ c₅ c₆ τ • v)
      ((2 * c₂ * s + 3 * c₃ * s ^ 2 + 4 * c₄ * s ^ 3 + 5 * c₅ * s ^ 4 + 6 * c₆ * s ^ 5) • v) s :=
  ((((((hasDerivAt_pow 2 s).const_mul c₂).fun_add
    ((hasDerivAt_pow 3 s).const_mul c₃)).fun_add
    ((hasDerivAt_pow 4 s).const_mul c₄)).fun_add
    ((hasDerivAt_pow 5 s).const_mul c₅)).fun_add
    ((hasDerivAt_pow 6 s).const_mul c₆)).congr_deriv (by ring) |>.smul_const v

private lemma leftDysonTerm_affine_one (A₀ A₁ : B) (h t : ℝ) :
    leftDysonTerm (fun s ↦ A₀ + (s - h / 2) • A₁) 1 t =
      t • A₀ + (t ^ 2 / 2 - h * t / 2) • A₁ := by
  let P : ℝ → B := fun τ ↦ τ • A₀ + (τ ^ 2 / 2 - h * τ / 2) • A₁
  have hP : ∀ s, HasDerivAt P (A₀ + (s - h / 2) • A₁) s := fun s ↦ by
    have h1 := (hasDerivAt_id' s).smul_const A₀
    have h2 := ((((hasDerivAt_pow 2 s).div_const 2).fun_sub
      (((hasDerivAt_id' s).const_mul h).div_const 2)).congr_deriv
      (by ring : (2 : ℝ) * s ^ (2 - 1) / 2 - h * 1 / 2 = s - h / 2)).smul_const A₁
    simpa only [one_smul] using h1.fun_add h2
  simpa only [leftDysonTerm_succ, leftDysonTerm_zero, mul_one, show P 0 = 0 by simp [P], sub_zero]
    using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP s)
      ((continuous_affine A₀ A₁ h).intervalIntegrable 0 t)

private lemma leftDysonTerm_affine_two (A₀ A₁ : B) (h t : ℝ) :
    leftDysonTerm (fun s ↦ A₀ + (s - h / 2) • A₁) 2 t =
      (t ^ 2 / 2) • (A₀ * A₀) + (t ^ 3 / 6 - h * t ^ 2 / 4) • (A₀ * A₁) +
        (t ^ 3 / 3 - h * t ^ 2 / 4) • (A₁ * A₀) +
        (t ^ 4 / 8 - h * t ^ 3 / 4 + h ^ 2 * t ^ 2 / 8) • (A₁ * A₁) := by
  let L : ℝ → B := fun s ↦ A₀ + (s - h / 2) • A₁
  let P : ℝ → B := fun τ ↦
    poly6 (1 / 2) 0 0 0 0 τ • (A₀ * A₀) + poly6 (-h / 4) (1 / 6) 0 0 0 τ • (A₀ * A₁) +
      poly6 (-h / 4) (1 / 3) 0 0 0 τ • (A₁ * A₀) +
      poly6 (h ^ 2 / 8) (-h / 4) (1 / 8) 0 0 τ • (A₁ * A₁)
  have hP : ∀ s, HasDerivAt P (L s * leftDysonTerm L 1 s) s := fun s ↦ by
    refine ((((hasDerivAt_poly6 (1 / 2) 0 0 0 0 s (A₀ * A₀)).fun_add
      (hasDerivAt_poly6 (-h / 4) (1 / 6) 0 0 0 s (A₀ * A₁))).fun_add
      (hasDerivAt_poly6 (-h / 4) (1 / 3) 0 0 0 s (A₁ * A₀))).fun_add
      (hasDerivAt_poly6 (h ^ 2 / 8) (-h / 4) (1 / 8) 0 0 s (A₁ * A₁))).congr_deriv ?_
    rw [leftDysonTerm_affine_one]
    simp only [L, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; module
  have hL : Continuous L := continuous_affine A₀ A₁ h
  have hD2 : leftDysonTerm L 2 t = P t := by
    simpa only [leftDysonTerm_succ, show P 0 = 0 by simp [P, poly6], sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP s)
        ((hL.mul (continuous_leftDysonTerm hL 1)).intervalIntegrable 0 t)
  rw [hD2]; dsimp only [P, poly6]; module

private lemma magnusTerm2_affine (A₀ A₁ : B) (h : ℝ) :
    magnusTerm2 (fun s ↦ A₀ + (s - h / 2) • A₁) 0 h = (h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁) := by
  let L : ℝ → B := fun s ↦ A₀ + (s - h / 2) • A₁
  have hD2 := leftDysonTerm_two_shift_eq (continuous_affine A₀ A₁ h) 0 h
  simp only [zero_add] at hD2
  have hM1 : magnusTerm1 L 0 h = h • A₀ := by
    have h1 := leftDysonTerm_one_shift_eq_magnusTerm1 L 0 h; simp only [zero_add] at h1
    rw [← h1, leftDysonTerm_affine_one, show h ^ 2 / 2 - h * h / 2 = 0 by ring, zero_smul, add_zero]
  rw [leftDysonTerm_affine_two A₀ A₁ h h, hM1,
    show (1 / 2 : ℝ) • (h • A₀) ^ 2 = (h ^ 2 / 2) • (A₀ * A₀) by
      rw [sq, smul_mul_smul_comm, smul_smul]; congr 1; ring] at hD2
  rw [eq_sub_of_add_eq' hD2.symm]; module

private lemma leftDysonTerm_affine_three_residual (A₀ A₁ : B) (h : ℝ) :
    leftDysonTerm (fun s ↦ A₀ + (s - h / 2) • A₁) 3 h -
      ((1 / 6 : ℝ) • (h • A₀) ^ 3 +
        (1 / 2 : ℝ) • ((h • A₀) * ((h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)) +
          ((h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)) * (h • A₀))) =
      (h ^ 5 / 240) • (A₀ * (A₁ * A₁) - (2 : ℝ) • (A₁ * (A₀ * A₁)) + A₁ * (A₁ * A₀)) := by
  let L : ℝ → B := fun s ↦ A₀ + (s - h / 2) • A₁
  let P : ℝ → B := fun τ ↦
    poly6 0 (1 / 6) 0 0 0 τ • (A₀ * (A₀ * A₀)) +
    poly6 0 (-h / 12) (1 / 24) 0 0 τ • (A₀ * (A₀ * A₁)) +
    poly6 0 (-h / 12) (1 / 12) 0 0 τ • (A₀ * (A₁ * A₀)) +
    poly6 0 (h ^ 2 / 24) (-h / 16) (1 / 40) 0 τ • (A₀ * (A₁ * A₁)) +
    poly6 0 (-h / 12) (1 / 8) 0 0 τ • (A₁ * (A₀ * A₀)) +
    poly6 0 (h ^ 2 / 24) (-h / 12) (1 / 30) 0 τ • (A₁ * (A₀ * A₁)) +
    poly6 0 (h ^ 2 / 24) (-5 * h / 48) (1 / 15) 0 τ • (A₁ * (A₁ * A₀)) +
    poly6 0 (-h ^ 3 / 48) (h ^ 2 / 16) (-h / 16) (1 / 48) τ • (A₁ * (A₁ * A₁))
  have hP : ∀ s, HasDerivAt P (L s * leftDysonTerm L 2 s) s := fun s ↦ by
    refine ((((((((hasDerivAt_poly6 0 (1 / 6) 0 0 0 s (A₀ * (A₀ * A₀))).fun_add
      (hasDerivAt_poly6 0 (-h / 12) (1 / 24) 0 0 s (A₀ * (A₀ * A₁)))).fun_add
      (hasDerivAt_poly6 0 (-h / 12) (1 / 12) 0 0 s (A₀ * (A₁ * A₀)))).fun_add
      (hasDerivAt_poly6 0 (h ^ 2 / 24) (-h / 16) (1 / 40) 0 s (A₀ * (A₁ * A₁)))).fun_add
      (hasDerivAt_poly6 0 (-h / 12) (1 / 8) 0 0 s (A₁ * (A₀ * A₀)))).fun_add
      (hasDerivAt_poly6 0 (h ^ 2 / 24) (-h / 12) (1 / 30) 0 s (A₁ * (A₀ * A₁)))).fun_add
      (hasDerivAt_poly6 0 (h ^ 2 / 24) (-5 * h / 48) (1 / 15) 0 s (A₁ * (A₁ * A₀)))).fun_add
      (hasDerivAt_poly6 0 (-h ^ 3 / 48) (h ^ 2 / 16) (-h / 16) (1 / 48) s
        (A₁ * (A₁ * A₁)))).congr_deriv ?_
    rw [leftDysonTerm_affine_two]
    simp only [L, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; module
  have hL : Continuous L := continuous_affine A₀ A₁ h
  have hD3 : leftDysonTerm L 3 h = P h := by
    simpa only [leftDysonTerm_succ, show P 0 = 0 by simp [P, poly6], sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP s)
        ((hL.mul (continuous_leftDysonTerm hL 2)).intervalIntegrable 0 h)
  rw [hD3, show (1 / 6 : ℝ) • (h • A₀) ^ 3 = (h ^ 3 / 6) • (A₀ * (A₀ * A₀)) by
    rw [pow_succ', sq, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]; congr 1; ring]
  have hcomm : (1 / 2 : ℝ) • ((h • A₀) * ((h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)) +
      ((h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)) * (h • A₀)) =
      (h ^ 4 / 24) • (A₁ * (A₀ * A₀)) - (h ^ 4 / 24) • (A₀ * (A₀ * A₁)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, smul_add, smul_sub,
      smul_smul, show (1 / 2 : ℝ) * (h * (h ^ 3 / 12)) = h ^ 4 / 24 by ring,
      show (1 / 2 : ℝ) * (h ^ 3 / 12 * h) = h ^ 4 / 24 by ring]; module
  rw [hcomm]; dsimp only [P, poly6]; module

private lemma norm_dyson_tail3_le [StarRing B] [CStarRing B] {p : ℝ → B} (hp : Continuous p)
    {h ρ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hsmall : ρ * h ≤ 1)
    (hp_norm : ∀ s ∈ Icc (0 : ℝ) h, ‖p s‖ ≤ ρ) :
    ‖TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 3, leftDysonTerm p k h‖ ≤
      (1 / 2 : ℝ) * ρ ^ 3 * h ^ 3 := by
  have h1 := norm_dysonSeriesLeft_sub_partialSum_le hp hh hρ hp_norm 3
  have hexp : Real.exp (ρ * h) ≤ 3 := (Real.exp_le_exp.mpr hsmall).trans exp_one_le_three
  rw [show (3 ! : ℝ) = 6 by norm_num] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)

private lemma norm_dysonSeriesLeft_sub_exp_magnusOrder4_le_cube [StarRing B] [CStarRing B]
    {A : ℝ → B} (hA : Continuous A) {t₀ h ρ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hsmall : ρ * h ≤ 1) (hA_norm : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ) :
    ‖TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder4 A t₀ h)‖ ≤
      7 * ρ ^ 3 * h ^ 3 := by
  let p : ℝ → B := fun s ↦ A (t₀ + s)
  have hp : Continuous p := hA.comp (continuous_const.add continuous_id)
  have hp_norm : ∀ s ∈ Icc (0 : ℝ) h, ‖p s‖ ≤ ρ := fun s hs ↦
    hA_norm (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hshift : TauCeti.linearPropagator A (t₀ + h) t₀ = TauCeti.dysonSeriesLeft p h := by
    simpa only [add_sub_cancel_left] using (TauCeti.dysonSeriesLeft_shift hA (t₀ + h) t₀).symm
  let M₁ : B := magnusTerm1 A t₀ h; let M₂ : B := magnusTerm2 A t₀ h; let Ω : B := M₁ + M₂
  have hρh0 : 0 ≤ ρ * h := mul_nonneg hρ hh
  have hM₁ : ‖M₁‖ ≤ ρ * h := norm_magnusTerm1_le hh hA_norm
  have hM₂ : ‖M₂‖ ≤ (1 / 2 : ℝ) * ρ ^ 2 * h ^ 2 := norm_magnusTerm2_le hh hA_norm
  have hM₂' : ‖M₂‖ ≤ (1 / 2 : ℝ) * (ρ * h) := by
    nlinarith [show ρ ^ 2 * h ^ 2 = (ρ * h) * (ρ * h) by ring]
  have hΩ : ‖Ω‖ ≤ (3 / 2 : ℝ) * (ρ * h) := (norm_add_le M₁ M₂).trans (by linarith)
  have hD_tail := norm_dyson_tail3_le hp hh hρ hsmall hp_norm
  have hE_tail : ‖NormedSpace.exp Ω - ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • Ω ^ k)‖ ≤
      (81 / 16 : ℝ) * ρ ^ 3 * h ^ 3 := by
    have h1 := norm_exp_sub_partialSum_le Ω 3
    have hexp : Real.exp ‖Ω‖ ≤ 9 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans exp_three_halves_le_nine
    rw [show (3 ! : ℝ) = 6 by norm_num] at h1
    exact (h1.trans (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hΩ 3)
      (by positivity)) hexp (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)
  have hmid : (∑ k ∈ Finset.range 3, leftDysonTerm p k h) -
      (∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • Ω ^ k)) =
      -(1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁ + M₂ * M₂) := by
    rw [expPartialSum_three, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      leftDysonTerm_zero, leftDysonTerm_one_shift_eq_magnusTerm1, leftDysonTerm_two_shift_eq hA,
      show Ω ^ 2 = M₁ ^ 2 + M₁ * M₂ + M₂ * M₁ + M₂ * M₂ by
        dsimp only [Ω]; rw [sq, sq]; noncomm_ring]
    dsimp only [Ω, M₁, M₂]; module
  have hmid_norm : ‖-(1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁ + M₂ * M₂)‖ ≤
      (5 / 8 : ℝ) * ρ ^ 3 * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    linarith [norm_add_le (M₁ * M₂ + M₂ * M₁) (M₂ * M₂), norm_add_le (M₁ * M₂) (M₂ * M₁),
      ((norm_mul_le M₁ M₂).trans (mul_le_mul hM₁ hM₂ (norm_nonneg _) hρh0)).trans_eq
        (show ρ * h * ((1 / 2 : ℝ) * ρ ^ 2 * h ^ 2) = (1 / 2 : ℝ) * ρ ^ 3 * h ^ 3 by ring),
      ((norm_mul_le M₂ M₁).trans (mul_le_mul hM₂ hM₁ (norm_nonneg _) (by positivity))).trans_eq
        (show (1 / 2 : ℝ) * ρ ^ 2 * h ^ 2 * (ρ * h) = (1 / 2 : ℝ) * ρ ^ 3 * h ^ 3 by ring),
      ((norm_mul_le M₂ M₂).trans (mul_le_mul hM₂ hM₂' (norm_nonneg _) (by positivity))).trans_eq
        (show (1 / 2 : ℝ) * ρ ^ 2 * h ^ 2 * ((1 / 2 : ℝ) * (ρ * h)) =
          (1 / 4 : ℝ) * ρ ^ 3 * h ^ 3 by ring)]
  rw [show TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder4 A t₀ h) =
      (TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 3, leftDysonTerm p k h) +
        (-(1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁ + M₂ * M₂)) -
        (NormedSpace.exp Ω - ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • Ω ^ k)) by
      rw [hshift, magnusOrder4_def, ← hmid]; abel]
  linarith only [norm_add_sub_le
    (TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 3, leftDysonTerm p k h)
    (-(1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁ + M₂ * M₂))
    (NormedSpace.exp Ω - ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • Ω ^ k)),
    hD_tail, hmid_norm, hE_tail, show 0 ≤ ρ ^ 3 * h ^ 3 by positivity]

/-- **Second-order Magnus local error bound.** For a continuous skew-adjoint path `A : ℝ → B` in a
complete real Banach $C^\star$-ring satisfying `‖A s‖ ≤ ρ` and
`‖A s₁ - A s₂‖ ≤ γ₁ * |s₁ - s₂|` on `[t₀, t₀ + h]` (`0 ≤ h`), the second-order Magnus step
approximates the exact propagator `TauCeti.linearPropagator A (t₀ + h) t₀` with error at most
`2 * (ρ ^ 3 + γ₁ * ρ) * h ^ 3`. -/
theorem norm_linearPropagator_sub_exp_magnusOrder2_le [StarRing B] [CStarRing B]
    {A : ℝ → B} (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t)
    {t₀ h ρ γ₁ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁)
    (hA_norm : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ)
    (hA_lip : ∀ s₁ ∈ Icc t₀ (t₀ + h), ∀ s₂ ∈ Icc t₀ (t₀ + h),
      ‖A s₁ - A s₂‖ ≤ γ₁ * |s₁ - s₂|) :
    ‖TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder2 A t₀ h)‖ ≤
      2 * (ρ ^ 3 + γ₁ * ρ) * h ^ 3 := by
  by_cases hlarge : 1 ≤ ρ * h
  · have hU :=
      norm_le_one_of_mem_unitary (TauCeti.linearPropagator_mem_unitary hA hskew (t₀ + h) t₀)
    have hV := norm_le_one_of_mem_unitary (exp_magnusOrder2_mem_unitary hA hskew t₀ h)
    linarith [one_le_pow₀ hlarge (n := 3), show 0 ≤ 2 * (γ₁ * ρ) * h ^ 3 by positivity,
      norm_sub_le (TauCeti.linearPropagator A (t₀ + h) t₀) (NormedSpace.exp (magnusOrder2 A t₀ h)),
      show (ρ * h) ^ 3 = ρ ^ 3 * h ^ 3 by ring]
  · push Not at hlarge
    let p : ℝ → B := fun s ↦ A (t₀ + s); let M₁ : B := magnusTerm1 A t₀ h
    have hp : Continuous p := hA.comp (continuous_const.add continuous_id)
    have hp_norm : ∀ s ∈ Icc (0 : ℝ) h, ‖p s‖ ≤ ρ := fun s hs ↦
      hA_norm (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hshift : TauCeti.linearPropagator A (t₀ + h) t₀ = TauCeti.dysonSeriesLeft p h := by
      simpa only [add_sub_cancel_left] using (TauCeti.dysonSeriesLeft_shift hA (t₀ + h) t₀).symm
    have hM₁ : ‖M₁‖ ≤ ρ * h := norm_magnusTerm1_le hh hA_norm
    have hM₂ : ‖magnusTerm2 A t₀ h‖ ≤ (1 / 6 : ℝ) * γ₁ * ρ * h ^ 3 :=
      norm_magnusTerm2_le_of_lipschitz hh hA_norm hA_lip
    have hD_tail := norm_dyson_tail3_le hp hh hρ hlarge.le hp_norm
    have hE_tail : ‖NormedSpace.exp M₁ - ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • M₁ ^ k)‖ ≤
        (1 / 2 : ℝ) * ρ ^ 3 * h ^ 3 := by
      have h1 := norm_exp_sub_partialSum_le M₁ 3
      have hexp : Real.exp ‖M₁‖ ≤ 3 :=
        (Real.exp_le_exp.mpr (hM₁.trans hlarge.le)).trans exp_one_le_three
      rw [show (3 ! : ℝ) = 6 by norm_num] at h1
      exact (h1.trans (mul_le_mul (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hM₁ 3) (by positivity)) hexp
        (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)
    have hmid : (∑ k ∈ Finset.range 3, leftDysonTerm p k h) -
        (∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • M₁ ^ k)) = magnusTerm2 A t₀ h := by
      rw [expPartialSum_three, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        leftDysonTerm_zero, leftDysonTerm_one_shift_eq_magnusTerm1, leftDysonTerm_two_shift_eq hA]
      dsimp only [M₁]; abel
    rw [show TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder2 A t₀ h) =
        (TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 3, leftDysonTerm p k h) +
          magnusTerm2 A t₀ h -
          (NormedSpace.exp M₁ - ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • M₁ ^ k)) by
        rw [hshift, magnusOrder2_def, ← hmid]; abel]
    linarith only [norm_add_sub_le
      (TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 3, leftDysonTerm p k h)
      (magnusTerm2 A t₀ h) (NormedSpace.exp M₁ - ∑ k ∈ Finset.range 3, ((k ! : ℝ)⁻¹ • M₁ ^ k)),
      hD_tail, hM₂, hE_tail, show 0 ≤ ρ ^ 3 * h ^ 3 by positivity,
      show 0 ≤ γ₁ * ρ * h ^ 3 by positivity]

omit [CompleteSpace B] in
private lemma magnusOrder4_partialSum_sub_eq (M₁ M₂ D₃ D₄ : B) :
    (1 + M₁ + ((1 / 2 : ℝ) • M₁ ^ 2 + M₂) + D₃ + D₄) -
      (1 + (M₁ + M₂) + (1 / 2 : ℝ) • (M₁ + M₂) ^ 2 + (1 / 6 : ℝ) • (M₁ + M₂) ^ 3 +
        (1 / 24 : ℝ) • (M₁ + M₂) ^ 4) =
      (D₃ - ((1 / 6 : ℝ) • M₁ ^ 3 + (1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁))) +
        (D₄ - (1 / 24 : ℝ) • M₁ ^ 4) - (1 / 2 : ℝ) • M₂ ^ 2 -
        (1 / 6 : ℝ) • ((M₁ + M₂) ^ 3 - M₁ ^ 3) - (1 / 24 : ℝ) • ((M₁ + M₂) ^ 4 - M₁ ^ 4) := by
  rw [show (M₁ + M₂) ^ 2 = M₁ ^ 2 + M₁ * M₂ + M₂ * M₁ + M₂ ^ 2 by rw [sq, sq, sq]; noncomm_ring]
  module

private lemma norm_magnusOrder4_termA_le {D3p M₁ M₂ A₀ A₁ : B} {h ρ γ₁ γ₂ : ℝ}
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₁h : γ₁ * h ≤ ρ)
    (hA₀ : ‖A₀‖ ≤ ρ) (hA₁ : ‖A₁‖ ≤ γ₁) (hM₁ : ‖M₁‖ ≤ ρ * h) (hM₁L : ‖h • A₀‖ ≤ ρ * h)
    (hM₂ : ‖M₂‖ ≤ (1 / 2 : ℝ) * γ₁ * ρ * h ^ 3)
    (hM₁_diff : ‖M₁ - h • A₀‖ ≤ (1 / 8 : ℝ) * γ₂ * h ^ 3)
    (hM₂_diff : ‖M₂ - (h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)‖ ≤ (5 / 16 : ℝ) * γ₂ * ρ * h ^ 4)
    (hD3_diff : ‖D3p - leftDysonTerm (fun s ↦ A₀ + (s - h / 2) • A₁) 3 h‖ ≤
      (9 / 64 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5) :
    ‖D3p - ((1 / 6 : ℝ) • M₁ ^ 3 + (1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁))‖ ≤
      γ₂ * ρ ^ 2 * h ^ 5 + (1 / 60 : ℝ) * γ₁ ^ 2 * ρ * h ^ 5 := by
  set M₁L : B := h • A₀; set M₂L : B := (h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)
  set D3L : B := leftDysonTerm (fun s ↦ A₀ + (s - h / 2) • A₁) 3 h
  have hρh0 : 0 ≤ ρ * h := mul_nonneg hρ hh
  have hresL : ‖D3L - ((1 / 6 : ℝ) • M₁L ^ 3 + (1 / 2 : ℝ) • (M₁L * M₂L + M₂L * M₁L))‖ ≤
      (1 / 60 : ℝ) * γ₁ ^ 2 * ρ * h ^ 5 := by
    rw [leftDysonTerm_affine_three_residual A₀ A₁ h, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have h1 : ‖A₀ * (A₁ * A₁)‖ ≤ ρ * γ₁ ^ 2 :=
      ((norm_mul_le _ _).trans (mul_le_mul hA₀ ((norm_mul_le _ _).trans
        (mul_le_mul hA₁ hA₁ (norm_nonneg _) hγ₁)) (norm_nonneg _) hρ)).trans_eq (by ring)
    have h2 : ‖(2 : ℝ) • (A₁ * (A₀ * A₁))‖ ≤ 2 * (ρ * γ₁ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [(norm_mul_le A₁ (A₀ * A₁)).trans (mul_le_mul hA₁
        ((norm_mul_le A₀ A₁).trans (mul_le_mul hA₀ hA₁ (norm_nonneg _) hρ)) (norm_nonneg _) hγ₁)]
    have h3 : ‖A₁ * (A₁ * A₀)‖ ≤ ρ * γ₁ ^ 2 :=
      ((norm_mul_le _ _).trans (mul_le_mul hA₁ ((norm_mul_le _ _).trans
        (mul_le_mul hA₁ hA₀ (norm_nonneg _) hγ₁)) (norm_nonneg _) hγ₁)).trans_eq (by ring)
    have hsum : ‖A₀ * (A₁ * A₁) - (2 : ℝ) • (A₁ * (A₀ * A₁)) + A₁ * (A₁ * A₀)‖ ≤
        4 * (ρ * γ₁ ^ 2) := by
      linarith only [norm_add_le (A₀ * (A₁ * A₁) - (2 : ℝ) • (A₁ * (A₀ * A₁))) (A₁ * (A₁ * A₀)),
        norm_sub_le (A₀ * (A₁ * A₁)) ((2 : ℝ) • (A₁ * (A₀ * A₁))), h1, h2, h3]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hcube : ‖(1 / 6 : ℝ) • (M₁ ^ 3 - M₁L ^ 3)‖ ≤ (1 / 16 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 := norm_pow_sub_pow_le hρh0 hM₁ hM₁L 2; norm_num at h3
    linarith only [h3.trans (mul_le_mul_of_nonneg_left hM₁_diff (by positivity)),
      show (1 / 6 : ℝ) * (3 * (ρ * h) ^ 2 * ((1 / 8 : ℝ) * γ₂ * h ^ 3)) =
        (1 / 16 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 by ring]
  have s3 : (1 / 8 : ℝ) * γ₂ * h ^ 3 * ((1 / 2 : ℝ) * γ₁ * ρ * h ^ 3) ≤
      (1 / 16 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    nlinarith [show 0 ≤ γ₂ * ρ * h ^ 5 by positivity,
      show (1 / 8 : ℝ) * γ₂ * h ^ 3 * ((1 / 2 : ℝ) * γ₁ * ρ * h ^ 3) =
        (1 / 16 : ℝ) * (γ₁ * h) * (γ₂ * ρ * h ^ 5) by ring]
  have hlr : ‖M₁ * M₂ - M₁L * M₂L‖ ≤ (3 / 8 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    rw [show M₁ * M₂ - M₁L * M₂L = (M₁ - M₁L) * M₂ + M₁L * (M₂ - M₂L) by noncomm_ring]
    linarith only [norm_add_le ((M₁ - M₁L) * M₂) (M₁L * (M₂ - M₂L)),
      (norm_mul_le (M₁ - M₁L) M₂).trans (mul_le_mul hM₁_diff hM₂ (norm_nonneg _) (by positivity)),
      (norm_mul_le M₁L (M₂ - M₂L)).trans (mul_le_mul hM₁L hM₂_diff (norm_nonneg _) hρh0), s3]
  have hrl : ‖M₂ * M₁ - M₂L * M₁L‖ ≤ (3 / 8 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    rw [show M₂ * M₁ - M₂L * M₁L = M₂ * (M₁ - M₁L) + (M₂ - M₂L) * M₁L by noncomm_ring]
    linarith only [norm_add_le (M₂ * (M₁ - M₁L)) ((M₂ - M₂L) * M₁L),
      (norm_mul_le M₂ (M₁ - M₁L)).trans (mul_le_mul hM₂ hM₁_diff (norm_nonneg _) (by positivity)),
      (norm_mul_le (M₂ - M₂L) M₁L).trans (mul_le_mul hM₂_diff hM₁L (norm_nonneg _) (by positivity)),
      s3]
  have hhalf : ‖(1 / 2 : ℝ) • ((M₁ * M₂ - M₁L * M₂L) + (M₂ * M₁ - M₂L * M₁L))‖ ≤
      (3 / 8 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith only [norm_add_le (M₁ * M₂ - M₁L * M₂L) (M₂ * M₁ - M₂L * M₁L), hlr, hrl]
  rw [show D3p - ((1 / 6 : ℝ) • M₁ ^ 3 + (1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁)) =
      (D3p - D3L) + (D3L - ((1 / 6 : ℝ) • M₁L ^ 3 + (1 / 2 : ℝ) • (M₁L * M₂L + M₂L * M₁L))) -
        (1 / 6 : ℝ) • (M₁ ^ 3 - M₁L ^ 3) -
        (1 / 2 : ℝ) • ((M₁ * M₂ - M₁L * M₂L) + (M₂ * M₁ - M₂L * M₁L)) by module]
  linarith only [norm_add_sub_sub_le (D3p - D3L)
    (D3L - ((1 / 6 : ℝ) • M₁L ^ 3 + (1 / 2 : ℝ) • (M₁L * M₂L + M₂L * M₁L)))
    ((1 / 6 : ℝ) • (M₁ ^ 3 - M₁L ^ 3))
    ((1 / 2 : ℝ) • ((M₁ * M₂ - M₁L * M₂L) + (M₂ * M₁ - M₂L * M₁L))),
    hD3_diff, hresL, hcube, hhalf, show 0 ≤ γ₂ * ρ ^ 2 * h ^ 5 by positivity]

private lemma norm_magnusOrder4_termB_le [StarRing B] [CStarRing B] {D4p M₁ A₀ A₁ : B}
    {h ρ γ₁ γ₂ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hρh : ρ * h ≤ 1) (hA₀ : ‖A₀‖ ≤ ρ) (hA₁ : ‖A₁‖ ≤ γ₁)
    (hLM : ∀ s ∈ Icc (0 : ℝ) h, ‖A₀ + (s - h / 2) • A₁‖ ≤ (3 / 2 : ℝ) * ρ)
    (hM₁ : ‖M₁‖ ≤ ρ * h) (hM₁L : ‖h • A₀‖ ≤ ρ * h)
    (hM₁_diff : ‖M₁ - h • A₀‖ ≤ (1 / 8 : ℝ) * γ₂ * h ^ 3)
    (hD4_diff : ‖D4p - leftDysonTerm (fun s ↦ A₀ + (s - h / 2) • A₁) 4 h‖ ≤
      (9 / 128 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5) :
    ‖D4p - (1 / 24 : ℝ) • M₁ ^ 4‖ ≤
      (1 / 2 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 + (1 / 2 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 := by
  let L : ℝ → B := fun s ↦ A₀ + (s - h / 2) • A₁
  have hD4_c : leftDysonTerm (fun _ ↦ A₀) 4 h = (1 / 24 : ℝ) • (h • A₀) ^ 4 := by
    rw [leftDysonTerm_const, show (4 ! : ℝ) = 24 by norm_num, smul_pow, smul_smul]; congr 1; ring
  have hL_c : ‖leftDysonTerm L 4 h - leftDysonTerm (fun _ ↦ A₀) 4 h‖ ≤
      (9 / 32 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 := by
    have h1 := norm_leftDysonTerm_sub_le (δ := (1 / 2 : ℝ) * γ₁ * h)
      (continuous_affine A₀ A₁ h) continuous_const hh (by positivity) (by positivity) hLM
      (fun _ _ ↦ hA₀.trans (by linarith)) (fun s hs ↦ by
        rw [show L s - A₀ = (s - h / 2) • A₁ by simp [L], norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) hA₁ (norm_nonneg _)
          (by positivity)).trans_eq (by ring)) 3 ⟨hh, le_rfl⟩
    rw [show (3 ! : ℝ) = 6 by norm_num] at h1; exact h1.trans_eq (by ring)
  have hpow4 : ‖(1 / 24 : ℝ) • (M₁ ^ 4 - (h • A₀) ^ 4)‖ ≤ (1 / 48 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4 := norm_pow_sub_pow_le (mul_nonneg hρ hh) hM₁ hM₁L 3; norm_num at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left hM₁_diff (by positivity))
    nlinarith [show 0 ≤ γ₂ * ρ ^ 2 * h ^ 5 by positivity,
      show (1 / 24 : ℝ) * (4 * (ρ * h) ^ 3 * ((1 / 8 : ℝ) * γ₂ * h ^ 3)) =
        (1 / 48 : ℝ) * (ρ * h) * (γ₂ * ρ ^ 2 * h ^ 5) by ring]
  rw [show D4p - (1 / 24 : ℝ) • M₁ ^ 4 =
      (D4p - leftDysonTerm L 4 h) + (leftDysonTerm L 4 h - leftDysonTerm (fun _ ↦ A₀) 4 h) -
        (1 / 24 : ℝ) • (M₁ ^ 4 - (h • A₀) ^ 4) by rw [hD4_c]; module]
  linarith only [norm_add_sub_le (D4p - leftDysonTerm L 4 h)
    (leftDysonTerm L 4 h - leftDysonTerm (fun _ ↦ A₀) 4 h) ((1 / 24 : ℝ) • (M₁ ^ 4 - (h • A₀) ^ 4)),
    hD4_diff, hL_c, hpow4,
    show 0 ≤ γ₂ * ρ ^ 2 * h ^ 5 by positivity, show 0 ≤ γ₁ * ρ ^ 3 * h ^ 5 by positivity]

private lemma norm_linearPropagator_sub_exp_magnusOrder4_small_regime [StarRing B] [CStarRing B]
    {A : ℝ → B} (hA : Continuous A) {A₀ A₁ : B} {t₀ h ρ γ₁ γ₂ : ℝ}
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hρh : ρ * h ≤ 1) (hγ₁h : γ₁ * h ≤ ρ)
    (hA_norm : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ) (hA₀ : ‖A₀‖ ≤ ρ) (hA₁ : ‖A₁‖ ≤ γ₁)
    (hA_lip : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s - A₀‖ ≤ γ₁ * |s - (t₀ + h / 2)|)
    (hA_quad : ∀ s ∈ Icc t₀ (t₀ + h),
      ‖A s - (A₀ + (s - (t₀ + h / 2)) • A₁)‖ ≤ (1 / 2 : ℝ) * γ₂ * (s - (t₀ + h / 2)) ^ 2) :
    ‖TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder4 A t₀ h)‖ ≤
      8 * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * h ^ 5 := by
  let p : ℝ → B := fun s ↦ A (t₀ + s); let L : ℝ → B := fun s ↦ A₀ + (s - h / 2) • A₁
  have hp : Continuous p := hA.comp (continuous_const.add continuous_id)
  have hL : Continuous L := continuous_affine A₀ A₁ h
  have hρh0 : 0 ≤ ρ * h := mul_nonneg hρ hh; have hM0 : 0 ≤ (3 / 2 : ℝ) * ρ := by positivity
  have hp_norm : ∀ s ∈ Icc (0 : ℝ) h, ‖p s‖ ≤ ρ := fun s hs ↦
    hA_norm (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpM : ∀ s ∈ Icc (0 : ℝ) h, ‖p s‖ ≤ (3 / 2 : ℝ) * ρ := fun s hs ↦
    (hp_norm s hs).trans (by linarith)
  have hLM : ∀ s ∈ Icc (0 : ℝ) h, ‖L s‖ ≤ (3 / 2 : ℝ) * ρ := fun s hs ↦ by
    have hm : ‖(s - h / 2) • A₁‖ ≤ (h / 2) * γ₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) hA₁ (norm_nonneg _)
        (by positivity)
    linarith [norm_add_le A₀ ((s - h / 2) • A₁)]
  have hpL : ∀ s ∈ Icc (0 : ℝ) h, ‖p s - L s‖ ≤ (1 / 8 : ℝ) * γ₂ * h ^ 2 := fun s hs ↦ by
    have hsq : (s - h / 2) ^ 2 ≤ (h / 2) ^ 2 := by nlinarith [hs.1, hs.2]
    have hq := hA_quad (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [show t₀ + s - (t₀ + h / 2) = s - h / 2 by ring] at hq
    exact (hq.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by ring)
  have hshift : TauCeti.linearPropagator A (t₀ + h) t₀ = TauCeti.dysonSeriesLeft p h := by
    simpa only [add_sub_cancel_left] using (TauCeti.dysonSeriesLeft_shift hA (t₀ + h) t₀).symm
  let M₁ : B := magnusTerm1 A t₀ h; let M₂ : B := magnusTerm2 A t₀ h; let Ω : B := M₁ + M₂
  have hM₁ : ‖M₁‖ ≤ ρ * h := norm_magnusTerm1_le hh hA_norm
  have hM₁L : ‖h • A₀‖ ≤ ρ * h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, mul_comm]
    exact mul_le_mul_of_nonneg_right hA₀ hh
  have hM₂ : ‖M₂‖ ≤ (1 / 2 : ℝ) * γ₁ * ρ * h ^ 3 :=
    norm_magnusTerm2_le_of_midpoint_lip hh hρ hγ₁ hA_norm hA₀ hA_lip
  have hM₂_rh : ‖M₂‖ ≤ (1 / 2 : ℝ) * (ρ * h) := by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ₁h hρh0) hh
    nlinarith [show γ₁ * ρ * h ^ 3 = (γ₁ * h) * (ρ * h) * h by ring,
      show ρ * (ρ * h) * h = (ρ * h) * (ρ * h) by ring]
  have hΩ : ‖Ω‖ ≤ (3 / 2 : ℝ) * (ρ * h) := (norm_add_le M₁ M₂).trans (by linarith)
  have hD_tail : ‖TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 5, leftDysonTerm p k h‖ ≤
      (1 / 40 : ℝ) * ρ ^ 5 * h ^ 5 := by
    have h1 := norm_dysonSeriesLeft_sub_partialSum_le hp hh hρ hp_norm 5
    have hexp : Real.exp (ρ * h) ≤ 3 := (Real.exp_le_exp.mpr hρh).trans exp_one_le_three
    rw [show (5 ! : ℝ) = 120 by norm_num] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)
  have hE_tail : ‖NormedSpace.exp Ω - ∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ • Ω ^ k)‖ ≤
      ρ ^ 5 * h ^ 5 := by
    have h1 := norm_exp_sub_partialSum_le Ω 5
    have hexp : Real.exp ‖Ω‖ ≤ 9 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans exp_three_halves_le_nine
    rw [show (5 ! : ℝ) = 120 by norm_num] at h1
    have h2 : _ ≤ (2187 / 3840 : ℝ) * ρ ^ 5 * h ^ 5 :=
      (h1.trans (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hΩ 5)
        (by positivity)) hexp (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)
    nlinarith [show 0 ≤ ρ ^ 5 * h ^ 5 by positivity]
  have hδ0 : 0 ≤ (1 / 8 : ℝ) * γ₂ * h ^ 2 := by positivity
  have hD1L : leftDysonTerm L 1 h = h • A₀ := by
    rw [leftDysonTerm_affine_one, show h ^ 2 / 2 - h * h / 2 = 0 by ring, zero_smul, add_zero]
  have hM₁_diff : ‖M₁ - h • A₀‖ ≤ (1 / 8 : ℝ) * γ₂ * h ^ 3 := by
    have h1 := norm_leftDysonTerm_sub_le hp hL hh hM0 hδ0 hpM hLM hpL 0 ⟨hh, le_rfl⟩
    rw [leftDysonTerm_one_shift_eq_magnusTerm1, hD1L] at h1
    simpa only [pow_zero, mul_one, pow_one, Nat.factorial_zero, Nat.cast_one, div_one] using
      h1.trans_eq (by ring)
  have hD2_diff : ‖leftDysonTerm p 2 h - leftDysonTerm L 2 h‖ ≤ (3 / 16 : ℝ) * γ₂ * ρ * h ^ 4 := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
      (norm_leftDysonTerm_sub_le hp hL hh hM0 hδ0 hpM hLM hpL 1 ⟨hh, le_rfl⟩).trans_eq (by ring)
  have hM₂_diff : ‖M₂ - (h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)‖ ≤ (5 / 16 : ℝ) * γ₂ * ρ * h ^ 4 := by
    have hD2p := leftDysonTerm_two_shift_eq hA t₀ h
    have hD2L := leftDysonTerm_two_shift_eq hL 0 h; simp only [zero_add] at hD2L
    have hM1L_eq : magnusTerm1 L 0 h = h • A₀ := by
      have h1 := leftDysonTerm_one_shift_eq_magnusTerm1 L 0 h
      simp only [zero_add] at h1; rw [← h1, hD1L]
    rw [hM1L_eq, magnusTerm2_affine A₀ A₁ h] at hD2L
    have h2 := norm_pow_sub_pow_le hρh0 hM₁ hM₁L 1; norm_num at h2
    have hsq : ‖(1 / 2 : ℝ) • (M₁ ^ 2 - (h • A₀) ^ 2)‖ ≤ (1 / 8 : ℝ) * γ₂ * ρ * h ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith only [h2.trans (mul_le_mul_of_nonneg_left hM₁_diff (by positivity)),
        show (1 / 2 : ℝ) * (2 * (ρ * h) * ((1 / 8 : ℝ) * γ₂ * h ^ 3)) =
          (1 / 8 : ℝ) * γ₂ * ρ * h ^ 4 by ring]
    rw [show M₂ - (h ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁) =
        (leftDysonTerm p 2 h - leftDysonTerm L 2 h) - (1 / 2 : ℝ) • (M₁ ^ 2 - (h • A₀) ^ 2) by
      dsimp only [M₁, M₂]; rw [eq_sub_of_add_eq' hD2p.symm, eq_sub_of_add_eq' hD2L.symm]; module]
    linarith only [norm_sub_le (leftDysonTerm p 2 h - leftDysonTerm L 2 h)
      ((1 / 2 : ℝ) • (M₁ ^ 2 - (h • A₀) ^ 2)), hD2_diff, hsq]
  have hD3_diff : ‖leftDysonTerm p 3 h - leftDysonTerm L 3 h‖ ≤
      (9 / 64 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    have h1 := norm_leftDysonTerm_sub_le hp hL hh hM0 hδ0 hpM hLM hpL 2 ⟨hh, le_rfl⟩
    rw [show (2 ! : ℝ) = 2 by norm_num] at h1; exact h1.trans_eq (by ring)
  have hD4_diff : ‖leftDysonTerm p 4 h - leftDysonTerm L 4 h‖ ≤
      (9 / 128 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by
    have h1 := norm_leftDysonTerm_sub_le hp hL hh hM0 hδ0 hpM hLM hpL 3 ⟨hh, le_rfl⟩
    rw [show (3 ! : ℝ) = 6 by norm_num,
      show (1 / 8 : ℝ) * γ₂ * h ^ 2 * ((3 / 2 : ℝ) * ρ) ^ 3 * h ^ 4 / 6 =
        (9 / 128 : ℝ) * (ρ * h) * (γ₂ * ρ ^ 2 * h ^ 5) by ring] at h1
    nlinarith [show 0 ≤ γ₂ * ρ ^ 2 * h ^ 5 by positivity]
  have hmid_norm : ‖(∑ k ∈ Finset.range 5, leftDysonTerm p k h) -
        (∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ • Ω ^ k))‖ ≤
      (3 / 2 : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 + (5 / 4 : ℝ) * γ₁ * ρ ^ 3 * h ^ 5 +
        (1 / 60 + 1 / 8 : ℝ) * γ₁ ^ 2 * ρ * h ^ 5 := by
    rw [expPartialSum_five, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, leftDysonTerm_zero,
      leftDysonTerm_one_shift_eq_magnusTerm1, leftDysonTerm_two_shift_eq hA,
      magnusOrder4_partialSum_sub_eq M₁ M₂ (leftDysonTerm p 3 h) (leftDysonTerm p 4 h)]
    linarith only [norm_add_sub_sub_sub_le
      (leftDysonTerm p 3 h - ((1 / 6 : ℝ) • M₁ ^ 3 + (1 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁)))
      (leftDysonTerm p 4 h - (1 / 24 : ℝ) • M₁ ^ 4) ((1 / 2 : ℝ) • M₂ ^ 2)
      ((1 / 6 : ℝ) • ((M₁ + M₂) ^ 3 - M₁ ^ 3)) ((1 / 24 : ℝ) • ((M₁ + M₂) ^ 4 - M₁ ^ 4)),
      norm_magnusOrder4_termA_le hh hρ hγ₁ hγ₂ hγ₁h hA₀ hA₁ hM₁ hM₁L hM₂
        hM₁_diff hM₂_diff hD3_diff,
      norm_magnusOrder4_termB_le hh hρ hγ₁ hγ₂ hρh hA₀ hA₁ hLM hM₁ hM₁L hM₁_diff hD4_diff,
      norm_exp_higher_M2_terms_le hh hρ hγ₁ hρh hM₁ hM₂ hM₂_rh]
  rw [show TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder4 A t₀ h) =
      (TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 5, leftDysonTerm p k h) +
        ((∑ k ∈ Finset.range 5, leftDysonTerm p k h) -
          (∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ • Ω ^ k))) -
        (NormedSpace.exp Ω - ∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ • Ω ^ k)) by
      rw [hshift, magnusOrder4_def]; abel]
  linarith only [norm_add_sub_le
    (TauCeti.dysonSeriesLeft p h - ∑ k ∈ Finset.range 5, leftDysonTerm p k h)
    ((∑ k ∈ Finset.range 5, leftDysonTerm p k h) - (∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ • Ω ^ k)))
    (NormedSpace.exp Ω - ∑ k ∈ Finset.range 5, ((k ! : ℝ)⁻¹ • Ω ^ k)),
    hD_tail, hmid_norm, hE_tail, show 0 ≤ ρ ^ 5 * h ^ 5 by positivity,
    show 0 ≤ γ₁ * ρ ^ 3 * h ^ 5 by positivity, show 0 ≤ γ₁ ^ 2 * ρ * h ^ 5 by positivity,
    show 0 ≤ γ₂ * ρ ^ 2 * h ^ 5 by positivity]

/-- **Fourth-order Magnus local error bound (midpoint Taylor form).** For a continuous skew-adjoint
path `A : ℝ → B` in a complete real Banach $C^\star$-ring satisfying a second-order Taylor
approximation around the step midpoint `t₀ + h / 2` with bounds `ρ, γ₁, γ₂`, the fourth-order
Magnus step approximates `TauCeti.linearPropagator A (t₀ + h) t₀` with error at most
`8 * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * h ^ 5`. -/
theorem norm_linearPropagator_sub_exp_magnusOrder4_le [StarRing B] [CStarRing B]
    {A : ℝ → B} (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t)
    {A₀ A₁ : B} {t₀ h ρ γ₁ γ₂ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hA_norm : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ) (hA₀ : ‖A₀‖ ≤ ρ) (hA₁ : ‖A₁‖ ≤ γ₁)
    (hA_lip : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s - A₀‖ ≤ γ₁ * |s - (t₀ + h / 2)|)
    (hA_quad : ∀ s ∈ Icc t₀ (t₀ + h),
      ‖A s - (A₀ + (s - (t₀ + h / 2)) • A₁)‖ ≤ (1 / 2 : ℝ) * γ₂ * (s - (t₀ + h / 2)) ^ 2) :
    ‖TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder4 A t₀ h)‖ ≤
      8 * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * h ^ 5 := by
  by_cases h1 : 1 ≤ ρ * h
  · have hU :=
      norm_le_one_of_mem_unitary (TauCeti.linearPropagator_mem_unitary hA hskew (t₀ + h) t₀)
    have hV := norm_le_one_of_mem_unitary (exp_magnusOrder4_mem_unitary hA hskew t₀ h)
    linarith [one_le_pow₀ h1 (n := 5),
      show 0 ≤ 8 * (γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * h ^ 5 by positivity,
      norm_sub_le (TauCeti.linearPropagator A (t₀ + h) t₀) (NormedSpace.exp (magnusOrder4 A t₀ h)),
      show (ρ * h) ^ 5 = ρ ^ 5 * h ^ 5 by ring]
  · push Not at h1
    by_cases h2 : ρ ≤ γ₁ * h
    · have hcube := norm_dysonSeriesLeft_sub_exp_magnusOrder4_le_cube hA hh hρ h1.le hA_norm
      have hdom : ρ ^ 3 * h ^ 3 ≤ γ₁ ^ 2 * ρ * h ^ 5 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ h2 2)
          (show 0 ≤ ρ * h ^ 3 by positivity)).trans_eq (by ring) |>.trans_eq' (by ring)
      linarith [show 0 ≤ (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₂ * ρ ^ 2) * h ^ 5 by positivity,
        show 0 ≤ γ₁ ^ 2 * ρ * h ^ 5 by positivity]
    · push Not at h2
      exact norm_linearPropagator_sub_exp_magnusOrder4_small_regime hA hh hρ hγ₁ hγ₂ h1.le h2.le
        hA_norm hA₀ hA₁ hA_lip hA_quad

private lemma norm_sub_le_of_deriv_bound {f : ℝ → B} (hf : Differentiable ℝ f)
    (hdf : Continuous (deriv f)) {a b m C : ℝ} (hm : m ∈ Icc a b)
    (hd : ∀ u ∈ Icc a b, ‖deriv f u‖ ≤ C) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖f s - f m‖ ≤ C * |s - m| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hf u).hasDerivAt)
    (hdf.intervalIntegrable m s)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦
    hd u (Set.uIcc_subset_Icc hm hs (Set.uIoc_subset_uIcc hu))

/-- **Fourth-order Magnus local error bound ($C^2$ form).** If `A : ℝ → B` is twice continuously
differentiable and skew-adjoint with `‖A s‖ ≤ ρ`, `‖deriv A s‖ ≤ γ₁`, and
`‖deriv (deriv A) s‖ ≤ γ₂` on `[t₀, t₀ + h]` (`0 ≤ h`), then
`‖TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder4 A t₀ h)‖ ≤
  8 * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * h ^ 5`. -/
theorem norm_linearPropagator_sub_exp_magnusOrder4_le_of_contDiff [StarRing B] [CStarRing B]
    {A : ℝ → B} (hA : ContDiff ℝ 2 A) (hskew : ∀ t, star (A t) = -A t)
    {t₀ h ρ γ₁ γ₂ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hA_norm : ∀ s ∈ Icc t₀ (t₀ + h), ‖A s‖ ≤ ρ)
    (hA_d1 : ∀ s ∈ Icc t₀ (t₀ + h), ‖deriv A s‖ ≤ γ₁)
    (hA_d2 : ∀ s ∈ Icc t₀ (t₀ + h), ‖deriv (deriv A) s‖ ≤ γ₂) :
    ‖TauCeti.linearPropagator A (t₀ + h) t₀ - NormedSpace.exp (magnusOrder4 A t₀ h)‖ ≤
      8 * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * h ^ 5 := by
  let m : ℝ := t₀ + h / 2
  have hm : m ∈ Icc t₀ (t₀ + h) := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hA_diff : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hA1_c1 : ContDiff ℝ 1 (deriv A) := ((contDiff_succ_iff_deriv (n := 1)).mp hA).2.2
  have hA1_cont : Continuous (deriv A) := hA1_c1.continuous
  have hA2_cont : Continuous (deriv (deriv A)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hA1_c1).2.2.continuous
  have hd1_lip (u : ℝ) (hu : u ∈ Icc t₀ (t₀ + h)) :=
    norm_sub_le_of_deriv_bound (hA1_c1.differentiable (by norm_num)) hA2_cont hm hA_d2 hu
  have hquad : ∀ s ∈ Icc t₀ (t₀ + h),
      ‖A s - (A m + (s - m) • deriv A m)‖ ≤ (1 / 2 : ℝ) * γ₂ * (s - m) ^ 2 := fun s hs ↦ by
    let g : ℝ → B := fun u ↦ A u - (A m + (u - m) • deriv A m)
    have hg_d : ∀ u, HasDerivAt g (deriv A u - deriv A m) u := fun u ↦
      (hA_diff u).hasDerivAt.sub (by simpa only [one_smul] using
        (((hasDerivAt_id' u).sub_const m).smul_const (deriv A m)).const_add (A m))
    have hftc : ∫ u in m..s, (deriv A u - deriv A m) = g s := by
      simpa only [show g m = 0 by simp [g], sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_d u)
          ((hA1_cont.sub continuous_const).intervalIntegrable m s)
    change ‖g s‖ ≤ _; rw [← hftc]
    have hbound : ∀ u ∈ uIoc m s, ‖deriv A u - deriv A m‖ ≤ γ₂ * |u - m| := fun u hu ↦
      hd1_lip u (Set.uIcc_subset_Icc hm hs (Set.uIoc_subset_uIcc hu))
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      ((continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable _ _)
      ).trans_eq ?_
    have hint : |∫ u in m..s, |u - m| ^ 1| = |s - m| ^ 2 / 2 := by
      rw [abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc (a := m) (b := s) (n := 1),
        abs_of_nonneg (by positivity)]; norm_num
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hγ₂,
      show (fun u : ℝ ↦ |u - m|) = fun u : ℝ ↦ |u - m| ^ 1 from funext fun _ ↦ (pow_one _).symm,
      hint, sq_abs]; ring
  exact norm_linearPropagator_sub_exp_magnusOrder4_le hA.continuous hskew hh hρ hγ₁ hγ₂ hA_norm
    (hA_norm m hm) (hA_d1 m hm) (fun s hs ↦ norm_sub_le_of_deriv_bound hA_diff hA1_cont hm hA_d1 hs)
    hquad

end LocalError

/-! ### 4. Global Propagator Error Bounds -/

section GlobalError

variable {B : Type*} [NormedRing B] [StarRing B] [CStarRing B]

/-- **Unitary telescoping bound for left-ordered products.** In a $C^\star$-ring, if two sequences
of unitary factors `U, V : ℕ → B` are multiplied in left-ordered fashion over `k < n`, then
`‖leftOrderedProd n U - leftOrderedProd n V‖ ≤ ∑ k ∈ Finset.range n, ‖U k - V k‖`. -/
theorem norm_leftOrderedProd_sub_leftOrderedProd_le_of_mem_unitary {U V : ℕ → B} {n : ℕ}
    (hU : ∀ k < n, U k ∈ unitary B) (hV : ∀ k < n, V k ∈ unitary B) :
    ‖TauCeti.leftOrderedProd n U - TauCeti.leftOrderedProd n V‖ ≤
      ∑ k ∈ Finset.range n, ‖U k - V k‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hPU := TauCeti.leftOrderedProd_mem_unitary fun k hk ↦ hU k (Nat.lt_succ_of_lt hk)
    rw [show TauCeti.leftOrderedProd (m + 1) U - TauCeti.leftOrderedProd (m + 1) V =
      (U m - V m) * TauCeti.leftOrderedProd m U +
        V m * (TauCeti.leftOrderedProd m U - TauCeti.leftOrderedProd m V) by
      simp only [TauCeti.leftOrderedProd_succ]; noncomm_ring, Finset.sum_range_succ]
    have h1 := norm_add_le ((U m - V m) * TauCeti.leftOrderedProd m U)
      (V m * (TauCeti.leftOrderedProd m U - TauCeti.leftOrderedProd m V))
    rw [CStarRing.norm_mul_mem_unitary _ hPU,
      CStarRing.norm_mem_unitary_mul _ (hV m (Nat.lt_succ_self m))] at h1
    linarith [ih (fun k hk ↦ hU k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hV k (Nat.lt_succ_of_lt hk))]

private lemma uniformGrid_step_subset {t₀ T : ℝ} {N k : ℕ} (hT : 0 ≤ T) (hN : 0 < N)
    (hk : k < N) :
    Icc (t₀ + (k : ℝ) * (T / N)) (t₀ + (k : ℝ) * (T / N) + T / N) ⊆ Icc t₀ (t₀ + T) := by
  intro s hs; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 ≤ T / (N : ℝ) := div_nonneg hT hNpos.le
  have hk1 : ((k : ℝ) + 1) * (T / N) ≤ (N : ℝ) * (T / N) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hk : k + 1 ≤ N)) hh
  exact ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg k) hh],
    by linarith [hs.2, hk1, mul_div_cancel₀ T hNpos.ne']⟩

variable [NormedAlgebra ℝ B] [CompleteSpace B]

private lemma norm_linearPropagator_sub_uniformGrid_le {A : ℝ → B} (hA : Continuous A)
    (hskew : ∀ t, star (A t) = -A t) {step : ℝ → ℝ → B}
    (hstep_u : ∀ s δ, step s δ ∈ unitary B) {t₀ T E : ℝ} {N : ℕ} (hN : 0 < N)
    (hstep_err : ∀ k < N,
      ‖TauCeti.linearPropagator A (t₀ + (k : ℝ) * (T / N) + T / N) (t₀ + (k : ℝ) * (T / N)) -
          step (t₀ + (k : ℝ) * (T / N)) (T / N)‖ ≤ E) :
    ‖TauCeti.linearPropagator A (t₀ + T) t₀ -
        TauCeti.leftOrderedProd N (fun k ↦ step (t₀ + (k : ℝ) * (T / N)) (T / N))‖ ≤
      (N : ℝ) * E := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let τ : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * (T / N)
  have hgrid : TauCeti.linearPropagator A (t₀ + T) t₀ =
      TauCeti.leftOrderedProd N (fun k ↦ TauCeti.linearPropagator A (τ (k + 1)) (τ k)) := by
    have h0 : τ 0 = t₀ := by simp [τ]
    have hN' : τ N = t₀ + T := by simp [τ, mul_div_cancel₀ _ hNpos.ne']
    simpa only [h0, hN'] using TauCeti.linearPropagator_grid_eq_leftOrderedProd hA τ N
  rw [hgrid]
  refine (norm_leftOrderedProd_sub_leftOrderedProd_le_of_mem_unitary
    (fun k _ ↦ TauCeti.linearPropagator_mem_unitary hA hskew (τ (k + 1)) (τ k))
    (fun k _ ↦ hstep_u (τ k) (T / N))).trans ?_
  have hb : ∀ k ∈ Finset.range N,
      ‖TauCeti.linearPropagator A (τ (k + 1)) (τ k) - step (τ k) (T / N)‖ ≤ E := fun k hk ↦ by
    rw [show τ (k + 1) = τ k + T / N by simp only [τ, Nat.cast_add, Nat.cast_one]; ring]
    exact hstep_err k (Finset.mem_range.mp hk)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hb

/-- **Global second-order Magnus propagator error bound.** Dividing `[t₀, t₀ + T]` (`0 ≤ T`) into
`N > 0` uniform steps of size `h = T / N`, the left-ordered product of second-order Magnus
exponential steps approximates `TauCeti.linearPropagator A (t₀ + T) t₀` with error at most
`2 * T * (ρ ^ 3 + γ₁ * ρ) * (T / N) ^ 2`. -/
theorem norm_linearPropagator_sub_leftOrderedProd_magnusOrder2_le
    {A : ℝ → B} (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t)
    {t₀ T ρ γ₁ : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁)
    (hA_norm : ∀ s ∈ Icc t₀ (t₀ + T), ‖A s‖ ≤ ρ)
    (hA_lip : ∀ s₁ ∈ Icc t₀ (t₀ + T), ∀ s₂ ∈ Icc t₀ (t₀ + T),
      ‖A s₁ - A s₂‖ ≤ γ₁ * |s₁ - s₂|) :
    ‖TauCeti.linearPropagator A (t₀ + T) t₀ - TauCeti.leftOrderedProd N
        (fun k ↦ NormedSpace.exp (magnusOrder2 A (t₀ + (k : ℝ) * (T / N)) (T / N)))‖ ≤
      2 * T * (ρ ^ 3 + γ₁ * ρ) * (T / N) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (norm_linearPropagator_sub_uniformGrid_le hA hskew
    (step := fun s δ ↦ NormedSpace.exp (magnusOrder2 A s δ))
    (E := 2 * (ρ ^ 3 + γ₁ * ρ) * (T / N) ^ 3)
    (fun s δ ↦ exp_magnusOrder2_mem_unitary hA hskew s δ) hN fun k hk ↦ ?_).trans_eq
    (by field_simp [hNpos.ne'])
  have hsub := uniformGrid_step_subset (t₀ := t₀) hT hN hk
  exact norm_linearPropagator_sub_exp_magnusOrder2_le hA hskew (div_nonneg hT hNpos.le) hρ hγ₁
    (fun s hs ↦ hA_norm s (hsub hs)) (fun s₁ hs₁ s₂ hs₂ ↦ hA_lip s₁ (hsub hs₁) s₂ (hsub hs₂))

/-- **Global fourth-order Magnus propagator error bound.** Dividing `[t₀, t₀ + T]` (`0 ≤ T`) into
`N > 0` uniform steps of size `h = T / N`, the left-ordered product of fourth-order Magnus
exponential steps approximates `TauCeti.linearPropagator A (t₀ + T) t₀` with error at most
`8 * T * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * (T / N) ^ 4`. -/
theorem norm_linearPropagator_sub_leftOrderedProd_magnusOrder4_le
    {A : ℝ → B} (hA : ContDiff ℝ 2 A) (hskew : ∀ t, star (A t) = -A t)
    {t₀ T ρ γ₁ γ₂ : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 0 < N)
    (hρ : 0 ≤ ρ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hA_norm : ∀ s ∈ Icc t₀ (t₀ + T), ‖A s‖ ≤ ρ)
    (hA_d1 : ∀ s ∈ Icc t₀ (t₀ + T), ‖deriv A s‖ ≤ γ₁)
    (hA_d2 : ∀ s ∈ Icc t₀ (t₀ + T), ‖deriv (deriv A) s‖ ≤ γ₂) :
    ‖TauCeti.linearPropagator A (t₀ + T) t₀ - TauCeti.leftOrderedProd N
        (fun k ↦ NormedSpace.exp (magnusOrder4 A (t₀ + (k : ℝ) * (T / N)) (T / N)))‖ ≤
      8 * T * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * (T / N) ^ 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (norm_linearPropagator_sub_uniformGrid_le hA.continuous hskew
    (step := fun s δ ↦ NormedSpace.exp (magnusOrder4 A s δ))
    (E := 8 * (ρ ^ 5 + γ₁ * ρ ^ 3 + γ₁ ^ 2 * ρ + γ₂ * ρ ^ 2) * (T / N) ^ 5)
    (fun s δ ↦ exp_magnusOrder4_mem_unitary hA.continuous hskew s δ) hN fun k hk ↦ ?_).trans_eq
    (by field_simp [hNpos.ne'])
  have hsub := uniformGrid_step_subset (t₀ := t₀) hT hN hk
  exact norm_linearPropagator_sub_exp_magnusOrder4_le_of_contDiff hA hskew (div_nonneg hT hNpos.le)
    hρ hγ₁ hγ₂ (fun s hs ↦ hA_norm s (hsub hs)) (fun s hs ↦ hA_d1 s (hsub hs))
    (fun s hs ↦ hA_d2 s (hsub hs))

end GlobalError

/-! ### 5. Concrete Non-Autonomous Two-by-Two Unitary Witness -/

section Witness

open scoped Matrix Matrix.Norms.L2Operator

private def magnusWitnessX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0

private def magnusWitnessZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Non-autonomous skew-Hermitian $2 \times 2$ generator path $A(t) = -i (t X + Z)$. -/
def magnusWitnessPath (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • ((t : ℂ) • (Matrix.of fun i j ↦ if i ≠ j then 1 else 0) +
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0)

private lemma magnusWitnessPath_eq (t : ℝ) :
    magnusWitnessPath t = (-Complex.I) • ((t : ℂ) • magnusWitnessX + magnusWitnessZ) := rfl

/-- `magnusWitnessPath` is skew-adjoint (`A(t)ᴴ = -A(t)`) at every time `t : ℝ`. -/
theorem magnusWitnessPath_skewAdjoint (t : ℝ) :
    star (magnusWitnessPath t) = -magnusWitnessPath t := by
  have hX : star magnusWitnessX = magnusWitnessX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [magnusWitnessX]
  have hZ : star magnusWitnessZ = magnusWitnessZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [magnusWitnessZ]
  simp only [magnusWitnessPath_eq, star_add, star_smul, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, hX, hZ, neg_neg, neg_smul]

/-- The second Magnus commutator term of `magnusWitnessPath` on `[0, 1]` is nonzero, certifying
genuine non-commutativity of the time-dependent generator. -/
theorem magnusTerm2_magnusWitnessPath_ne_zero : magnusTerm2 magnusWitnessPath 0 1 ≠ 0 := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • magnusWitnessX
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • magnusWitnessZ + (1 / 2 : ℝ) • A₁
  have hpath : magnusWitnessPath = fun s ↦ A₀ + (s - 1 / 2) • A₁ := by
    ext s i j; simp only [magnusWitnessPath_eq, A₀, A₁, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]; push_cast; ring
  rw [hpath, magnusTerm2_affine A₀ A₁ 1]; intro hzero
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hzero
  have hcalc : (((1 : ℝ) ^ 3 / 12) • (A₁ * A₀ - A₀ * A₁)) 0 1 = (1 / 6 : ℂ) := by
    simp only [A₀, A₁, magnusWitnessX, magnusWitnessZ, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Complex.real_smul]; norm_num
  rw [hcalc] at hentry; norm_num at hentry

private lemma norm_eq_one_of_star_mul_self {M : Matrix (Fin 2) (Fin 2) ℂ} (h : star M * M = 1) :
    ‖M‖ = 1 := by
  have hsq : ‖M‖ * ‖M‖ = 1 := by rw [← CStarRing.norm_star_mul_self, h, CStarRing.norm_one]
  nlinarith [norm_nonneg M]

/-- Joint intended-domain witness: on `[0, 1]`, `magnusWitnessPath` satisfies all hypotheses of
both the second-order and fourth-order local and global Magnus error bounds with `ρ = 2`,
`γ₁ = 1`, `γ₂ = 0`. -/
theorem magnusWitnessPath_order2_and_order4_bounds {N : ℕ} (hN : 0 < N) :
    ‖TauCeti.linearPropagator magnusWitnessPath 1 0 - TauCeti.leftOrderedProd N
        (fun k ↦ NormedSpace.exp (magnusOrder2 magnusWitnessPath ((k : ℝ) * (1 / N)) (1 / N)))‖ ≤
      20 * (1 / (N : ℝ)) ^ 2 ∧
    ‖TauCeti.linearPropagator magnusWitnessPath 1 0 - TauCeti.leftOrderedProd N
        (fun k ↦ NormedSpace.exp (magnusOrder4 magnusWitnessPath ((k : ℝ) * (1 / N)) (1 / N)))‖ ≤
      336 * (1 / (N : ℝ)) ^ 4 := by
  let B₁ := (-Complex.I) • magnusWitnessX; let B₀ := (-Complex.I) • magnusWitnessZ
  have hfn : magnusWitnessPath = fun t : ℝ ↦ t • B₁ + B₀ := by
    ext t i j; simp only [magnusWitnessPath_eq, B₁, B₀, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]; ring
  have hX_norm : ‖magnusWitnessX‖ = 1 := norm_eq_one_of_star_mul_self <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [magnusWitnessX, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ_norm : ‖magnusWitnessZ‖ = 1 := norm_eq_one_of_star_mul_self <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [magnusWitnessZ, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  have hB₁_norm : ‖B₁‖ = 1 := by simp [B₁, norm_smul, hX_norm]
  have hB₀_norm : ‖B₀‖ = 1 := by simp [B₀, norm_smul, hZ_norm]
  have hC2 : ContDiff ℝ 2 magnusWitnessPath := by
    rw [hfn]; exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hd1 : ∀ t, deriv magnusWitnessPath t = B₁ := fun t ↦ by
    rw [hfn]; exact (by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const B₁).add_const B₀
      : HasDerivAt (fun τ : ℝ ↦ τ • B₁ + B₀) B₁ t).deriv
  have hd2 : ∀ t, deriv (deriv magnusWitnessPath) t = 0 := fun t ↦ by
    rw [show deriv magnusWitnessPath = fun _ ↦ B₁ from funext hd1]; exact deriv_const t B₁
  have hnorm : ∀ s ∈ Icc (0 : ℝ) (0 + 1), ‖magnusWitnessPath s‖ ≤ 2 := fun s hs ↦ by
    rw [hfn]; have hsm : ‖s • B₁‖ = s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hB₁_norm, mul_one]
    linarith [norm_add_le (s • B₁) B₀, hs.2]
  have hlip : ∀ s₁ ∈ Icc (0 : ℝ) (0 + 1), ∀ s₂ ∈ Icc (0 : ℝ) (0 + 1),
      ‖magnusWitnessPath s₁ - magnusWitnessPath s₂‖ ≤ 1 * |s₁ - s₂| := fun s₁ _ s₂ _ ↦ by
    rw [show magnusWitnessPath s₁ - magnusWitnessPath s₂ = (s₁ - s₂) • B₁ by rw [hfn]; module,
      norm_smul, Real.norm_eq_abs, hB₁_norm, mul_one, one_mul]
  have h2 := norm_linearPropagator_sub_leftOrderedProd_magnusOrder2_le hC2.continuous
    magnusWitnessPath_skewAdjoint (t₀ := 0) (T := 1) (ρ := 2) (γ₁ := 1)
    zero_le_one hN (by norm_num) (by norm_num) hnorm hlip
  have h4 := norm_linearPropagator_sub_leftOrderedProd_magnusOrder4_le hC2
    magnusWitnessPath_skewAdjoint (t₀ := 0) (T := 1) (ρ := 2) (γ₁ := 1) (γ₂ := 0)
    zero_le_one hN (by norm_num) (by norm_num) le_rfl hnorm
    (fun s _ ↦ by rw [hd1 s, hB₁_norm]) (fun s _ ↦ by rw [hd2 s, norm_zero])
  simp only [zero_add] at h2 h4; exact ⟨h2.trans_eq (by ring), h4.trans_eq (by ring)⟩

end Witness
end NumericalAnalysis
