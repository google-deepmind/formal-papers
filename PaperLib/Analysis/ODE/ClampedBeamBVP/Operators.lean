/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ClampedBeamBVP.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Clamped-Beam Fourth-Order Integral Operators, Regularity Lift, and BVP Equivalence

Hermite cubic boundary interpolation, clamped-beam integral operators
$\mathcal{G}_0, \mathcal{G}_1, \mathcal{G}_2, \mathcal{G}_3$ on $[0, 1]$, linearity, boundary
vanishing, sharp $L^\infty$ estimates, interior positivity, $C^n \to C^{n+4-m}$ regularity lifting,
four-fold integration by parts, complete classical BVP equivalence, and polynomial/trigonometric
witnesses for $u^{(4)} = \varphi$ with $u(0) = a$, $u(1) = b$, $u'(0) = c$, $u'(1) = d$.

## Main declarations

* Cubic Hermite interpolant: `ODE.clampedBeamBoundaryPoly`, its boundary evaluations, derivatives,
  and $C^\infty$ regularity.
* Integral operators: `ODE.clampedBeamOp0`, `ODE.clampedBeamOp1`, `ODE.clampedBeamOp2`,
  `ODE.clampedBeamOp3`, linearity, boundary vanishing, sharp $L^\infty$ bounds, difference bounds,
  and positivity `ODE.clampedBeamOp0_pos`.
* Regularity lift and IBP: `hasDerivWithinAt_clampedBeamOp3` through
  `hasDerivWithinAt_clampedBeamOp0`, `contDiffOn_clampedBeamOp3` through
  `contDiffOn_clampedBeamOp0`, `eqOn_clampedBeamOp0_of_contDiffOn` through
  `eqOn_clampedBeamOp3_of_contDiffOn`.
* Classical BVP equivalence and witnesses: `ODE.IsClampedBeamBVPSol`,
  `ODE.isClampedBeamBVPSol_iff_eqOn`, `ODE.isClampedBeamBVPSol_iff_iteratedDeriv`,
  `ODE.clampedBeamOp0_const_one` through `ODE.clampedBeamOp3_const_one`,
  `ODE.clampedBeamOp0_cos_two_pi` through `ODE.clampedBeamOp3_cos_two_pi`,
  `ODE.clampedBeamBVP_quad_boundary_necessity`.

## References

* Dang Quang A, Nguyen Thanh Huong, Dang Quang Long, *Existence results and numerical solution
  of fully fourth order nonlinear functional differential equations*, arXiv:2208.05685 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace ODE

private lemma hasDerivAt_poly4 {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ a₃ a₄ s : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4)
    (hf' : f' = a₁ + 2 * a₂ * s + 3 * a₃ * s ^ 2 + 4 * a₄ * s ^ 3) : HasDerivAt f f' s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s :=
    ((hasDerivAt_const s a₁).fun_mul (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 := (hasDerivAt_const s a₂).fun_mul (hasDerivAt_pow 2 s)
  have h3 := (hasDerivAt_const s a₃).fun_mul (hasDerivAt_pow 3 s)
  have h4 := (hasDerivAt_const s a₄).fun_mul (hasDerivAt_pow 4 s)
  convert ((((hasDerivAt_const s a₀).fun_add h1).fun_add h2).fun_add h3).fun_add h4 using 1
  · exact funext hf
  · rw [hf']; ring

/-! ### 1. Cubic Hermite Boundary Interpolant -/

section BoundaryPoly

/-- Cubic Hermite interpolant on `[0, 1]` matching `u(0) = a`, `u(1) = b`, `u'(0) = c`,
`u'(1) = d`. -/
noncomputable def clampedBeamBoundaryPoly (a b c d t : ℝ) : ℝ :=
  a + c * t + (3 * (b - a) - 2 * c - d) * t ^ 2 + (2 * (a - b) + c + d) * t ^ 3

/-- Definitional formula for `ODE.clampedBeamBoundaryPoly`. -/
theorem clampedBeamBoundaryPoly_def (a b c d t : ℝ) :
    clampedBeamBoundaryPoly a b c d t =
      a + c * t + (3 * (b - a) - 2 * c - d) * t ^ 2 + (2 * (a - b) + c + d) * t ^ 3 := rfl

/-- Functional formula for `ODE.clampedBeamBoundaryPoly`. -/
theorem clampedBeamBoundaryPoly_fun (a b c d : ℝ) :
    clampedBeamBoundaryPoly a b c d = fun t ↦
      a + c * t + (3 * (b - a) - 2 * c - d) * t ^ 2 + (2 * (a - b) + c + d) * t ^ 3 := rfl

@[simp, grind =] theorem clampedBeamBoundaryPoly_zero (a b c d : ℝ) :
    clampedBeamBoundaryPoly a b c d 0 = a := by simp [clampedBeamBoundaryPoly]

@[simp, grind =] theorem clampedBeamBoundaryPoly_one (a b c d : ℝ) :
    clampedBeamBoundaryPoly a b c d 1 = b := by simp [clampedBeamBoundaryPoly]; ring

/-- First derivative of `ODE.clampedBeamBoundaryPoly` at any `t : ℝ`. -/
theorem hasDerivAt_clampedBeamBoundaryPoly (a b c d t : ℝ) :
    HasDerivAt (clampedBeamBoundaryPoly a b c d)
      (c + 2 * (3 * (b - a) - 2 * c - d) * t + 3 * (2 * (a - b) + c + d) * t ^ 2) t :=
  hasDerivAt_poly4 a c (3 * (b - a) - 2 * c - d) (2 * (a - b) + c + d) 0 t
    (fun s ↦ by rw [clampedBeamBoundaryPoly_def]; ring) (by ring)

/-- Exact ordinary derivative of `ODE.clampedBeamBoundaryPoly`. -/
theorem deriv_clampedBeamBoundaryPoly (a b c d t : ℝ) :
    deriv (clampedBeamBoundaryPoly a b c d) t =
      c + 2 * (3 * (b - a) - 2 * c - d) * t + 3 * (2 * (a - b) + c + d) * t ^ 2 :=
  (hasDerivAt_clampedBeamBoundaryPoly a b c d t).deriv

/-- Exact derivative within `[0, 1]` of `ODE.clampedBeamBoundaryPoly`. -/
theorem derivWithin_clampedBeamBoundaryPoly (a b c d : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    derivWithin (clampedBeamBoundaryPoly a b c d) (Icc 0 1) t =
      c + 2 * (3 * (b - a) - 2 * c - d) * t + 3 * (2 * (a - b) + c + d) * t ^ 2 :=
  (hasDerivAt_clampedBeamBoundaryPoly a b c d t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

@[simp, grind =] theorem deriv_clampedBeamBoundaryPoly_zero (a b c d : ℝ) :
    deriv (clampedBeamBoundaryPoly a b c d) 0 = c := by rw [deriv_clampedBeamBoundaryPoly]; ring

@[simp, grind =] theorem deriv_clampedBeamBoundaryPoly_one (a b c d : ℝ) :
    deriv (clampedBeamBoundaryPoly a b c d) 1 = d := by rw [deriv_clampedBeamBoundaryPoly]; ring

@[simp, grind =] theorem derivWithin_clampedBeamBoundaryPoly_zero (a b c d : ℝ) :
    derivWithin (clampedBeamBoundaryPoly a b c d) (Icc 0 1) 0 = c := by
  rw [derivWithin_clampedBeamBoundaryPoly a b c d (left_mem_Icc.mpr zero_le_one)]; ring

@[simp, grind =] theorem derivWithin_clampedBeamBoundaryPoly_one (a b c d : ℝ) :
    derivWithin (clampedBeamBoundaryPoly a b c d) (Icc 0 1) 1 = d := by
  rw [derivWithin_clampedBeamBoundaryPoly a b c d (right_mem_Icc.mpr zero_le_one)]; ring

/-- Exact second iterated derivative of `ODE.clampedBeamBoundaryPoly`. -/
theorem iteratedDeriv_two_clampedBeamBoundaryPoly (a b c d t : ℝ) :
    iteratedDeriv 2 (clampedBeamBoundaryPoly a b c d) t =
      2 * (3 * (b - a) - 2 * c - d) + 6 * (2 * (a - b) + c + d) * t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (clampedBeamBoundaryPoly a b c d) = fun s ↦
      c + 2 * (3 * (b - a) - 2 * c - d) * s + 3 * (2 * (a - b) + c + d) * s ^ 2 :=
    funext (deriv_clampedBeamBoundaryPoly a b c d)
  rw [hfn]
  exact (hasDerivAt_poly4 c (2 * (3 * (b - a) - 2 * c - d))
    (3 * (2 * (a - b) + c + d)) 0 0 t (fun _ ↦ by ring) (by ring)).deriv

/-- Exact third iterated derivative of `ODE.clampedBeamBoundaryPoly`. -/
theorem iteratedDeriv_three_clampedBeamBoundaryPoly (a b c d t : ℝ) :
    iteratedDeriv 3 (clampedBeamBoundaryPoly a b c d) t = 6 * (2 * (a - b) + c + d) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 2 (clampedBeamBoundaryPoly a b c d) = fun s ↦
      2 * (3 * (b - a) - 2 * c - d) + 6 * (2 * (a - b) + c + d) * s :=
    funext (iteratedDeriv_two_clampedBeamBoundaryPoly a b c d)
  rw [hfn]
  exact (hasDerivAt_poly4 (2 * (3 * (b - a) - 2 * c - d)) (6 * (2 * (a - b) + c + d))
    0 0 0 t (fun _ ↦ by ring) (by ring)).deriv

@[simp, grind =] theorem iteratedDeriv_four_clampedBeamBoundaryPoly (a b c d t : ℝ) :
    iteratedDeriv 4 (clampedBeamBoundaryPoly a b c d) t = 0 := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 3 (clampedBeamBoundaryPoly a b c d) =
      fun _ ↦ 6 * (2 * (a - b) + c + d) :=
    funext (iteratedDeriv_three_clampedBeamBoundaryPoly a b c d)
  rw [hfn, deriv_const]

/-- Smoothness of `ODE.clampedBeamBoundaryPoly` of arbitrary order on `ℝ`. -/
theorem contDiff_clampedBeamBoundaryPoly (a b c d : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (clampedBeamBoundaryPoly a b c d) := by
  rw [clampedBeamBoundaryPoly_fun]; fun_prop

/-- Smoothness of `ODE.clampedBeamBoundaryPoly` of arbitrary order on `[0, 1]`. -/
theorem contDiffOn_clampedBeamBoundaryPoly (a b c d : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (clampedBeamBoundaryPoly a b c d) (Icc 0 1) :=
  (contDiff_clampedBeamBoundaryPoly a b c d n).contDiffOn

/-- Exact second iterated derivative within `[0, 1]` of `ODE.clampedBeamBoundaryPoly`. -/
theorem iteratedDerivWithin_two_clampedBeamBoundaryPoly (a b c d : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    iteratedDerivWithin 2 (clampedBeamBoundaryPoly a b c d) (Icc 0 1) t =
      2 * (3 * (b - a) - 2 * c - d) + 6 * (2 * (a - b) + c + d) * t := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((contDiff_clampedBeamBoundaryPoly a b c d 2).contDiffAt) ht]
  exact iteratedDeriv_two_clampedBeamBoundaryPoly a b c d t

/-- Exact third iterated derivative within `[0, 1]` of `ODE.clampedBeamBoundaryPoly`. -/
theorem iteratedDerivWithin_three_clampedBeamBoundaryPoly (a b c d : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    iteratedDerivWithin 3 (clampedBeamBoundaryPoly a b c d) (Icc 0 1) t =
      6 * (2 * (a - b) + c + d) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((contDiff_clampedBeamBoundaryPoly a b c d 3).contDiffAt) ht]
  exact iteratedDeriv_three_clampedBeamBoundaryPoly a b c d t

@[simp, grind =] theorem iteratedDerivWithin_four_clampedBeamBoundaryPoly (a b c d : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    iteratedDerivWithin 4 (clampedBeamBoundaryPoly a b c d) (Icc 0 1) t = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((contDiff_clampedBeamBoundaryPoly a b c d 4).contDiffAt) ht]
  exact iteratedDeriv_four_clampedBeamBoundaryPoly a b c d t

end BoundaryPoly

/-! ### 2. Clamped-Beam Integral Operators, Linearity, Positivity, and Sharp $L^\infty$ Bounds -/

section IntegralOperators

/-- Fourth-order clamped-beam Green integral operator `G₀` on `[0, 1]`. -/
noncomputable def clampedBeamOp0 (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, clampedBeamGreen0 t s * φ s

/-- First-derivative clamped-beam Green integral operator `G₁` on `[0, 1]`. -/
noncomputable def clampedBeamOp1 (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, clampedBeamGreen1 t s * φ s

/-- Second-derivative clamped-beam Green integral operator `G₂` on `[0, 1]`. -/
noncomputable def clampedBeamOp2 (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, clampedBeamGreen2 t s * φ s

/-- Third-derivative clamped-beam Green integral operator `G₃` on `[0, 1]`. -/
noncomputable def clampedBeamOp3 (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, clampedBeamGreen3 t s * φ s

/-- Definitional formula for `ODE.clampedBeamOp0`. -/
theorem clampedBeamOp0_def (φ : ℝ → ℝ) :
    clampedBeamOp0 φ = fun t ↦ ∫ s in (0 : ℝ)..1, clampedBeamGreen0 t s * φ s := rfl

/-- Pointwise formula for `ODE.clampedBeamOp0`. -/
theorem clampedBeamOp0_apply (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp0 φ t = ∫ s in (0 : ℝ)..1, clampedBeamGreen0 t s * φ s := rfl

/-- Definitional formula for `ODE.clampedBeamOp1`. -/
theorem clampedBeamOp1_def (φ : ℝ → ℝ) :
    clampedBeamOp1 φ = fun t ↦ ∫ s in (0 : ℝ)..1, clampedBeamGreen1 t s * φ s := rfl

/-- Pointwise formula for `ODE.clampedBeamOp1`. -/
theorem clampedBeamOp1_apply (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp1 φ t = ∫ s in (0 : ℝ)..1, clampedBeamGreen1 t s * φ s := rfl

/-- Definitional formula for `ODE.clampedBeamOp2`. -/
theorem clampedBeamOp2_def (φ : ℝ → ℝ) :
    clampedBeamOp2 φ = fun t ↦ ∫ s in (0 : ℝ)..1, clampedBeamGreen2 t s * φ s := rfl

/-- Pointwise formula for `ODE.clampedBeamOp2`. -/
theorem clampedBeamOp2_apply (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp2 φ t = ∫ s in (0 : ℝ)..1, clampedBeamGreen2 t s * φ s := rfl

/-- Definitional formula for `ODE.clampedBeamOp3`. -/
theorem clampedBeamOp3_def (φ : ℝ → ℝ) :
    clampedBeamOp3 φ = fun t ↦ ∫ s in (0 : ℝ)..1, clampedBeamGreen3 t s * φ s := rfl

/-- Pointwise formula for `ODE.clampedBeamOp3`. -/
theorem clampedBeamOp3_apply (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp3 φ t = ∫ s in (0 : ℝ)..1, clampedBeamGreen3 t s * φ s := rfl

/-- Equivalence of `ODE.clampedBeamOp3` with the midpoint-averaged kernel
`ODE.clampedBeamGreen3Star`. -/
theorem clampedBeamOp3_eq_star (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp3 φ t = ∫ s in (0 : ℝ)..1, clampedBeamGreen3Star t s * φ s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume t] with s hne _
  rw [clampedBeamGreen3_eq_star_of_ne hne]

@[simp, grind =] theorem clampedBeamOp0_zero (t : ℝ) : clampedBeamOp0 0 t = 0 := by
  simp [clampedBeamOp0]

@[simp, grind =] theorem clampedBeamOp1_zero (t : ℝ) : clampedBeamOp1 0 t = 0 := by
  simp [clampedBeamOp1]

@[simp, grind =] theorem clampedBeamOp2_zero (t : ℝ) : clampedBeamOp2 0 t = 0 := by
  simp [clampedBeamOp2]

@[simp, grind =] theorem clampedBeamOp3_zero (t : ℝ) : clampedBeamOp3 0 t = 0 := by
  simp [clampedBeamOp3]

@[simp] theorem clampedBeamOp0_smul (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp0 (fun s ↦ c * φ s) t = c * clampedBeamOp0 φ t := by
  simp only [clampedBeamOp0_apply, ← intervalIntegral.integral_const_mul]; congr 1 with s; ring

@[simp] theorem clampedBeamOp1_smul (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp1 (fun s ↦ c * φ s) t = c * clampedBeamOp1 φ t := by
  simp only [clampedBeamOp1_apply, ← intervalIntegral.integral_const_mul]; congr 1 with s; ring

@[simp] theorem clampedBeamOp2_smul (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp2 (fun s ↦ c * φ s) t = c * clampedBeamOp2 φ t := by
  simp only [clampedBeamOp2_apply, ← intervalIntegral.integral_const_mul]; congr 1 with s; ring

@[simp] theorem clampedBeamOp3_smul (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    clampedBeamOp3 (fun s ↦ c * φ s) t = c * clampedBeamOp3 φ t := by
  simp only [clampedBeamOp3_apply, ← intervalIntegral.integral_const_mul]; congr 1 with s; ring

private lemma intervalIntegrable_clampedBeamGreen3_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) (t a b : ℝ) (hab : [[a, b]] ⊆ Icc 0 1) :
    IntervalIntegrable (fun s ↦ clampedBeamGreen3 t s * φ s) volume a b := by
  have hφ_ab : IntervalIntegrable φ volume a b :=
    hφ.mono_set (by rw [uIcc_of_le (zero_le_one (α := ℝ))]; exact hab)
  have hpoly : Continuous (fun s : ℝ ↦ s ^ 2 * (3 - 2 * s)) := by fun_prop
  have hp : IntervalIntegrable (fun s ↦ s ^ 2 * (3 - 2 * s) * φ s) volume a b :=
    hφ_ab.continuousOn_mul hpoly.continuousOn
  have hind : IntervalIntegrable (fun s ↦ (Ici t).indicator φ s) volume a b := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp hφ_ab).indicator measurableSet_Ici
  refine (hp.sub hind).congr_ae (ae_restrict_of_ae (ae_of_all _ fun s ↦ ?_))
  dsimp only
  rcases lt_or_ge s t with hlt | hge
  · rw [clampedBeamGreen3_of_lt hlt, Set.indicator_of_notMem (not_le.mpr hlt), sub_zero]
  · rw [clampedBeamGreen3_of_ge hge, Set.indicator_of_mem (mem_Ici.mpr hge)]; ring

private lemma integral_mul_add_sub_continuous {K φ₁ φ₂ : ℝ → ℝ} (hK : Continuous K)
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) :
    (∫ s in (0 : ℝ)..1, K s * (φ₁ s + φ₂ s)) =
      (∫ s in (0 : ℝ)..1, K s * φ₁ s) + ∫ s in (0 : ℝ)..1, K s * φ₂ s ∧
    (∫ s in (0 : ℝ)..1, K s * (φ₁ s - φ₂ s)) =
      (∫ s in (0 : ℝ)..1, K s * φ₁ s) - ∫ s in (0 : ℝ)..1, K s * φ₂ s := by
  have hi₁ := h₁.continuousOn_mul hK.continuousOn
  have hi₂ := h₂.continuousOn_mul hK.continuousOn
  exact ⟨by simpa only [mul_add] using intervalIntegral.integral_add hi₁ hi₂,
    by simpa only [mul_sub] using intervalIntegral.integral_sub hi₁ hi₂⟩

/-- Additivity of `ODE.clampedBeamOp0` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp0_add {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp0 (fun s ↦ φ₁ s + φ₂ s) t = clampedBeamOp0 φ₁ t + clampedBeamOp0 φ₂ t :=
  (integral_mul_add_sub_continuous (continuous_clampedBeamGreen0_right t) h₁ h₂).1

/-- Subtractivity of `ODE.clampedBeamOp0` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp0_sub {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp0 (fun s ↦ φ₁ s - φ₂ s) t = clampedBeamOp0 φ₁ t - clampedBeamOp0 φ₂ t :=
  (integral_mul_add_sub_continuous (continuous_clampedBeamGreen0_right t) h₁ h₂).2

/-- Additivity of `ODE.clampedBeamOp1` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp1_add {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp1 (fun s ↦ φ₁ s + φ₂ s) t = clampedBeamOp1 φ₁ t + clampedBeamOp1 φ₂ t :=
  (integral_mul_add_sub_continuous (continuous_clampedBeamGreen1_right t) h₁ h₂).1

/-- Subtractivity of `ODE.clampedBeamOp1` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp1_sub {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp1 (fun s ↦ φ₁ s - φ₂ s) t = clampedBeamOp1 φ₁ t - clampedBeamOp1 φ₂ t :=
  (integral_mul_add_sub_continuous (continuous_clampedBeamGreen1_right t) h₁ h₂).2

/-- Additivity of `ODE.clampedBeamOp2` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp2_add {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp2 (fun s ↦ φ₁ s + φ₂ s) t = clampedBeamOp2 φ₁ t + clampedBeamOp2 φ₂ t :=
  (integral_mul_add_sub_continuous (continuous_clampedBeamGreen2_right t) h₁ h₂).1

/-- Subtractivity of `ODE.clampedBeamOp2` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp2_sub {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp2 (fun s ↦ φ₁ s - φ₂ s) t = clampedBeamOp2 φ₁ t - clampedBeamOp2 φ₂ t :=
  (integral_mul_add_sub_continuous (continuous_clampedBeamGreen2_right t) h₁ h₂).2

/-- Additivity of `ODE.clampedBeamOp3` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp3_add {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp3 (fun s ↦ φ₁ s + φ₂ s) t = clampedBeamOp3 φ₁ t + clampedBeamOp3 φ₂ t := by
  have hi₁ := intervalIntegrable_clampedBeamGreen3_mul h₁ t 0 1
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)
  have hi₂ := intervalIntegrable_clampedBeamGreen3_mul h₂ t 0 1
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)
  simpa only [clampedBeamOp3_apply, mul_add] using intervalIntegral.integral_add hi₁ hi₂

/-- Subtractivity of `ODE.clampedBeamOp3` on interval-integrable functions over `[0, 1]`. -/
theorem clampedBeamOp3_sub {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (t : ℝ) :
    clampedBeamOp3 (fun s ↦ φ₁ s - φ₂ s) t = clampedBeamOp3 φ₁ t - clampedBeamOp3 φ₂ t := by
  have hi₁ := intervalIntegrable_clampedBeamGreen3_mul h₁ t 0 1
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)
  have hi₂ := intervalIntegrable_clampedBeamGreen3_mul h₂ t 0 1
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)
  simpa only [clampedBeamOp3_apply, mul_sub] using intervalIntegral.integral_sub hi₁ hi₂

/-- Congruence of `ODE.clampedBeamOp0` on `[0, 1]`. -/
theorem clampedBeamOp0_congr_Icc {φ₁ φ₂ : ℝ → ℝ} (hEq : EqOn φ₁ φ₂ (Icc 0 1)) (t : ℝ) :
    clampedBeamOp0 φ₁ t = clampedBeamOp0 φ₂ t :=
  intervalIntegral.integral_congr fun _ hs ↦ by rw [hEq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)]

/-- Congruence of `ODE.clampedBeamOp1` on `[0, 1]`. -/
theorem clampedBeamOp1_congr_Icc {φ₁ φ₂ : ℝ → ℝ} (hEq : EqOn φ₁ φ₂ (Icc 0 1)) (t : ℝ) :
    clampedBeamOp1 φ₁ t = clampedBeamOp1 φ₂ t :=
  intervalIntegral.integral_congr fun _ hs ↦ by rw [hEq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)]

/-- Congruence of `ODE.clampedBeamOp2` on `[0, 1]`. -/
theorem clampedBeamOp2_congr_Icc {φ₁ φ₂ : ℝ → ℝ} (hEq : EqOn φ₁ φ₂ (Icc 0 1)) (t : ℝ) :
    clampedBeamOp2 φ₁ t = clampedBeamOp2 φ₂ t :=
  intervalIntegral.integral_congr fun _ hs ↦ by rw [hEq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)]

/-- Congruence of `ODE.clampedBeamOp3` on `[0, 1]`. -/
theorem clampedBeamOp3_congr_Icc {φ₁ φ₂ : ℝ → ℝ} (hEq : EqOn φ₁ φ₂ (Icc 0 1)) (t : ℝ) :
    clampedBeamOp3 φ₁ t = clampedBeamOp3 φ₂ t :=
  intervalIntegral.integral_congr fun _ hs ↦ by rw [hEq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)]

@[simp, grind =] theorem clampedBeamOp0_zero_left (φ : ℝ → ℝ) : clampedBeamOp0 φ 0 = 0 := by
  rw [clampedBeamOp0_apply]
  convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) using 1
  exact intervalIntegral.integral_congr fun _ hs ↦ by
    rw [clampedBeamGreen0_zero_left (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs).1, zero_mul]

@[simp, grind =] theorem clampedBeamOp0_one_left (φ : ℝ → ℝ) : clampedBeamOp0 φ 1 = 0 := by
  rw [clampedBeamOp0_apply]
  convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) using 1
  exact intervalIntegral.integral_congr fun _ hs ↦ by
    rw [clampedBeamGreen0_one_left (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs).2, zero_mul]

@[simp, grind =] theorem clampedBeamOp1_zero_left (φ : ℝ → ℝ) : clampedBeamOp1 φ 0 = 0 := by
  rw [clampedBeamOp1_apply]
  convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) using 1
  exact intervalIntegral.integral_congr fun _ hs ↦ by
    rw [clampedBeamGreen1_zero_left (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs).1, zero_mul]

@[simp, grind =] theorem clampedBeamOp1_one_left (φ : ℝ → ℝ) : clampedBeamOp1 φ 1 = 0 := by
  rw [clampedBeamOp1_apply]
  convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) using 1
  exact intervalIntegral.integral_congr fun _ hs ↦ by
    rw [clampedBeamGreen1_one_left (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs).2, zero_mul]

private lemma abs_integral_mul_le_mul_integral_abs {K φ : ℝ → ℝ} {M : ℝ}
    (hK : IntervalIntegrable K volume 0 1) (hKφ : IntervalIntegrable (fun s ↦ K s * φ s) volume 0 1)
    (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) :
    |∫ s in (0 : ℝ)..1, K s * φ s| ≤ M * ∫ s in (0 : ℝ)..1, |K s| := by
  have h2 := hK.abs.const_mul M
  calc |∫ s in (0 : ℝ)..1, K s * φ s|
      ≤ ∫ s in (0 : ℝ)..1, |K s * φ s| :=
        intervalIntegral.abs_integral_le_integral_abs (zero_le_one (α := ℝ))
    _ ≤ ∫ s in (0 : ℝ)..1, M * |K s| :=
        intervalIntegral.integral_mono_on (zero_le_one (α := ℝ)) hKφ.abs h2 fun s hs ↦ by
          rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM s hs) (abs_nonneg _)
    _ = M * ∫ s in (0 : ℝ)..1, |K s| := intervalIntegral.integral_const_mul M _

/-- Sharp $L^\infty$ bound `|ODE.clampedBeamOp0 φ t| ≤ (1 / 384) * M` on `[0, 1]`. -/
theorem abs_clampedBeamOp0_le {φ : ℝ → ℝ} {M t : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp0 φ t| ≤ (1 / 384 : ℝ) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hK := intervalIntegrable_clampedBeamGreen0 t 0 1
  have hKφ := ((continuous_clampedBeamGreen0_right t).continuousOn.mul hφ).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  exact (abs_integral_mul_le_mul_integral_abs hK hKφ hM).trans
    ((mul_le_mul_of_nonneg_left (integral_abs_clampedBeamGreen0_le ht) hM_nn).trans_eq
      (mul_comm M _))

/-- Strict $L^\infty$ bound `|ODE.clampedBeamOp0 φ t| < (1 / 384) * M` for `0 < M` and
`t ≠ 1 / 2`. -/
theorem abs_clampedBeamOp0_lt_of_ne_half {φ : ℝ → ℝ} {M t : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (hM_pos : 0 < M)
    (ht : t ∈ Icc 0 1) (hne : t ≠ 1 / 2) : |clampedBeamOp0 φ t| < (1 / 384 : ℝ) * M := by
  have hK := intervalIntegrable_clampedBeamGreen0 t 0 1
  have hKφ := ((continuous_clampedBeamGreen0_right t).continuousOn.mul hφ).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hlt : ∫ s in (0 : ℝ)..1, |clampedBeamGreen0 t s| < 1 / 384 := by
    have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen0 t s| =
        ∫ s in (0 : ℝ)..1, clampedBeamGreen0 t s :=
      intervalIntegral.integral_congr fun _ hs ↦
        abs_of_nonneg (clampedBeamGreen0_nonneg ht (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
    rw [hc, integral_clampedBeamGreen0_eq ht]
    have hdiff : (1 / 16 : ℝ) - t ^ 2 * (1 - t) ^ 2 =
        (1 / 4 + t * (1 - t)) * (t - 1 / 2) ^ 2 := by ring
    have hpos : 0 < (1 / 4 + t * (1 - t)) * (t - 1 / 2) ^ 2 :=
      mul_pos (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  exact (abs_integral_mul_le_mul_integral_abs hK hKφ hM).trans_lt
    ((mul_lt_mul_of_pos_left hlt hM_pos).trans_eq (mul_comm M _))

/-- Sharp $L^\infty$ bound `|ODE.clampedBeamOp1 φ t| ≤ (1 / (72 * Real.sqrt 3)) * M` on
`[0, 1]`. -/
theorem abs_clampedBeamOp1_le {φ : ℝ → ℝ} {M t : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp1 φ t| ≤ (1 / (72 * Real.sqrt 3)) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hK := intervalIntegrable_clampedBeamGreen1 t 0 1
  have hKφ := ((continuous_clampedBeamGreen1_right t).continuousOn.mul hφ).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  exact (abs_integral_mul_le_mul_integral_abs hK hKφ hM).trans
    ((mul_le_mul_of_nonneg_left (integral_abs_clampedBeamGreen1_le ht) hM_nn).trans_eq
      (mul_comm M _))

/-- Sharp $L^\infty$ bound `|ODE.clampedBeamOp2 φ t| ≤ (1 / 12) * M` on `[0, 1]`. -/
theorem abs_clampedBeamOp2_le {φ : ℝ → ℝ} {M t : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp2 φ t| ≤ (1 / 12 : ℝ) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hK := intervalIntegrable_clampedBeamGreen2 t 0 1
  have hKφ := ((continuous_clampedBeamGreen2_right t).continuousOn.mul hφ).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  exact (abs_integral_mul_le_mul_integral_abs hK hKφ hM).trans
    ((mul_le_mul_of_nonneg_left (integral_abs_clampedBeamGreen2_le ht) hM_nn).trans_eq
      (mul_comm M _))

/-- Sharp $L^\infty$ bound `|ODE.clampedBeamOp3 φ t| ≤ (1 / 2) * M` on `[0, 1]`. -/
theorem abs_clampedBeamOp3_le {φ : ℝ → ℝ} {M t : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp3 φ t| ≤ (1 / 2 : ℝ) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hK := intervalIntegrable_clampedBeamGreen3 t
  have hKφ := intervalIntegrable_clampedBeamGreen3_mul
    (hφ.intervalIntegrable_of_Icc zero_le_one) t 0 1
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)
  exact (abs_integral_mul_le_mul_integral_abs hK hKφ hM).trans
    ((mul_le_mul_of_nonneg_left (integral_abs_clampedBeamGreen3_le ht) hM_nn).trans_eq
      (mul_comm M _))

/-- Sharp $L^\infty$ difference bound for `ODE.clampedBeamOp0` on `[0, 1]`. -/
theorem abs_clampedBeamOp0_sub_le {φ₁ φ₂ : ℝ → ℝ} {M t : ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 1)) (hφ₂ : ContinuousOn φ₂ (Icc 0 1))
    (hM : ∀ s ∈ Icc 0 1, |φ₁ s - φ₂ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp0 φ₁ t - clampedBeamOp0 φ₂ t| ≤ (1 / 384 : ℝ) * M := by
  rw [← clampedBeamOp0_sub (hφ₁.intervalIntegrable_of_Icc zero_le_one)
    (hφ₂.intervalIntegrable_of_Icc zero_le_one) t]
  exact abs_clampedBeamOp0_le (hφ₁.sub hφ₂) hM ht

/-- Sharp $L^\infty$ difference bound for `ODE.clampedBeamOp1` on `[0, 1]`. -/
theorem abs_clampedBeamOp1_sub_le {φ₁ φ₂ : ℝ → ℝ} {M t : ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 1)) (hφ₂ : ContinuousOn φ₂ (Icc 0 1))
    (hM : ∀ s ∈ Icc 0 1, |φ₁ s - φ₂ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp1 φ₁ t - clampedBeamOp1 φ₂ t| ≤ (1 / (72 * Real.sqrt 3)) * M := by
  rw [← clampedBeamOp1_sub (hφ₁.intervalIntegrable_of_Icc zero_le_one)
    (hφ₂.intervalIntegrable_of_Icc zero_le_one) t]
  exact abs_clampedBeamOp1_le (hφ₁.sub hφ₂) hM ht

/-- Sharp $L^\infty$ difference bound for `ODE.clampedBeamOp2` on `[0, 1]`. -/
theorem abs_clampedBeamOp2_sub_le {φ₁ φ₂ : ℝ → ℝ} {M t : ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 1)) (hφ₂ : ContinuousOn φ₂ (Icc 0 1))
    (hM : ∀ s ∈ Icc 0 1, |φ₁ s - φ₂ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp2 φ₁ t - clampedBeamOp2 φ₂ t| ≤ (1 / 12 : ℝ) * M := by
  rw [← clampedBeamOp2_sub (hφ₁.intervalIntegrable_of_Icc zero_le_one)
    (hφ₂.intervalIntegrable_of_Icc zero_le_one) t]
  exact abs_clampedBeamOp2_le (hφ₁.sub hφ₂) hM ht

/-- Sharp $L^\infty$ difference bound for `ODE.clampedBeamOp3` on `[0, 1]`. -/
theorem abs_clampedBeamOp3_sub_le {φ₁ φ₂ : ℝ → ℝ} {M t : ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 1)) (hφ₂ : ContinuousOn φ₂ (Icc 0 1))
    (hM : ∀ s ∈ Icc 0 1, |φ₁ s - φ₂ s| ≤ M) (ht : t ∈ Icc 0 1) :
    |clampedBeamOp3 φ₁ t - clampedBeamOp3 φ₂ t| ≤ (1 / 2 : ℝ) * M := by
  rw [← clampedBeamOp3_sub (hφ₁.intervalIntegrable_of_Icc zero_le_one)
    (hφ₂.intervalIntegrable_of_Icc zero_le_one) t]
  exact abs_clampedBeamOp3_le (hφ₁.sub hφ₂) hM ht

/-- Strict interior positivity of `ODE.clampedBeamOp0` on `(0, 1)`. -/
theorem clampedBeamOp0_pos {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hnn : ∀ s ∈ Icc 0 1, 0 ≤ φ s) (hpos : ∃ s₀ ∈ Icc 0 1, 0 < φ s₀)
    {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < clampedBeamOp0 φ t := by
  obtain ⟨s₀, hs₀, hφ₀⟩ := hpos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hφ s₀ hs₀) (φ s₀ / 2) (by linarith)
  let r : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
  have hr_le : r ≤ 1 / 2 := min_le_left _ _
  let s₁ : ℝ := (1 - r) * s₀ + r * (1 / 2)
  have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [s₁]
    exact ⟨by nlinarith [hs₀.1, hr_pos, hr_le], by nlinarith [hs₀.2, hr_pos, hr_le]⟩
  have hs₁_dist : dist s₁ s₀ < δ := by
    rw [Real.dist_eq, show s₁ - s₀ = r * (1 / 2 - s₀) by dsimp only [s₁]; ring,
      abs_mul, abs_of_pos hr_pos]
    have hhalf : |1 / 2 - s₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩
    exact (mul_le_mul (min_le_right _ _) hhalf (abs_nonneg _) (by positivity)).trans_lt
      (by linarith)
  have hlt := hδ (Ioo_subset_Icc_self hs₁_Ioo) hs₁_dist
  rw [Real.dist_eq] at hlt
  exact intervalIntegral.integral_pos zero_lt_one
    ((continuous_clampedBeamGreen0_right t).continuousOn.mul hφ)
    (fun s hs ↦ mul_nonneg (clampedBeamGreen0_nonneg (Ioo_subset_Icc_self ht)
      (Ioc_subset_Icc_self hs)) (hnn s (Ioc_subset_Icc_self hs)))
    ⟨s₁, Ioo_subset_Icc_self hs₁_Ioo,
      mul_pos (clampedBeamGreen0_pos ht hs₁_Ioo) (by linarith [(abs_lt.mp hlt).1])⟩

end IntegralOperators

/-! ### 3. Successive Differentiation and $C^n \to C^{n+4-m}$ Regularity Lift -/

section RegularityLift

private lemma hasDerivWithinAt_pow_mul_integrals {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, s ^ j * φ s) (t ^ j * φ t) (Icc 0 1) t ∧
      HasDerivWithinAt (fun x ↦ ∫ s in x..1, s ^ j * φ s) (-(t ^ j * φ t)) (Icc 0 1) t := by
  have hfact : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
  have hf : ContinuousOn (fun s : ℝ ↦ s ^ j * φ s) (Icc 0 1) :=
    ((continuous_pow j).continuousOn).mul hφ
  exact ⟨intervalIntegral.integral_hasDerivWithinAt_right
      ((hf.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht),
    intervalIntegral.integral_hasDerivWithinAt_left
      ((hf.mono (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)⟩

private lemma integral_poly3_mul_ae {φ f : ℝ → ℝ} {a b c₀ c₁ c₂ c₃ : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hab : [[a, b]] ⊆ Icc 0 1)
    (hf : ∀ᵐ s ∂volume, s ∈ Ι a b → f s = (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) * φ s) :
    ∫ s in a..b, f s =
      c₀ * (∫ s in a..b, s ^ 0 * φ s) + c₁ * (∫ s in a..b, s ^ 1 * φ s) +
        c₂ * (∫ s in a..b, s ^ 2 * φ s) + c₃ * (∫ s in a..b, s ^ 3 * φ s) := by
  have hi : ∀ j : ℕ, IntervalIntegrable (fun s : ℝ ↦ s ^ j * φ s) volume a b := fun j ↦
    ((((continuous_pow j).continuousOn).mul hφ).mono hab).intervalIntegrable
  have hcongr : ∫ s in a..b, f s = ∫ s in a..b,
      c₀ * (s ^ 0 * φ s) + c₁ * (s ^ 1 * φ s) + c₂ * (s ^ 2 * φ s) + c₃ * (s ^ 3 * φ s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hf] with s hs_eq hs_mem
    rw [hs_eq hs_mem]; ring
  rw [hcongr, intervalIntegral.integral_add
      (((hi 0).const_mul c₀).add ((hi 1).const_mul c₁) |>.add ((hi 2).const_mul c₂))
      ((hi 3).const_mul c₃),
    intervalIntegral.integral_add (((hi 0).const_mul c₀).add ((hi 1).const_mul c₁))
      ((hi 2).const_mul c₂),
    intervalIntegral.integral_add ((hi 0).const_mul c₀) ((hi 1).const_mul c₁),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma hasDerivWithinAt_split_poly_op
    {K K' : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    {p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ → ℝ}
    {p₀' p₁' p₂' p₃' q₀' q₁' q₂' q₃' : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hKL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ≤ x, K x s = p₀ x + p₁ x * s + p₂ x * s ^ 2 + p₃ x * s ^ 3)
    (hKR : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s, x ≤ s → K x s = q₀ x + q₁ x * s + q₂ x * s ^ 2 + q₃ x * s ^ 3)
    (hK'L : ∀ s < t, K' t s = p₀' + p₁' * s + p₂' * s ^ 2 + p₃' * s ^ 3)
    (hK'R : ∀ s, t ≤ s → K' t s = q₀' + q₁' * s + q₂' * s ^ 2 + q₃' * s ^ 3)
    (hK_int : ∀ x ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun s ↦ K x s * φ s) volume 0 1)
    (hK'_int : IntervalIntegrable (fun s ↦ K' t s * φ s) volume 0 1)
    (hp₀ : HasDerivAt p₀ p₀' t) (hp₁ : HasDerivAt p₁ p₁' t)
    (hp₂ : HasDerivAt p₂ p₂' t) (hp₃ : HasDerivAt p₃ p₃' t)
    (hq₀ : HasDerivAt q₀ q₀' t) (hq₁ : HasDerivAt q₁ q₁' t)
    (hq₂ : HasDerivAt q₂ q₂' t) (hq₃ : HasDerivAt q₃ q₃' t) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..1, K x s * φ s)
      (∫ s in (0 : ℝ)..1, K' t s * φ s) (Icc 0 1) t := by
  let I : ℕ → ℝ → ℝ := fun j x ↦ ∫ s in (0 : ℝ)..x, s ^ j * φ s
  let J : ℕ → ℝ → ℝ := fun j x ↦ ∫ s in x..1, s ^ j * φ s
  let F : ℝ → ℝ := fun x ↦
    (p₀ x * I 0 x + p₁ x * I 1 x + p₂ x * I 2 x + p₃ x * I 3 x) +
      (q₀ x * J 0 x + q₁ x * J 1 x + q₂ x * J 2 x + q₃ x * J 3 x)
  have hI0 := (hasDerivWithinAt_pow_mul_integrals hφ 0 ht).1
  have hI1 := (hasDerivWithinAt_pow_mul_integrals hφ 1 ht).1
  have hI2 := (hasDerivWithinAt_pow_mul_integrals hφ 2 ht).1
  have hI3 := (hasDerivWithinAt_pow_mul_integrals hφ 3 ht).1
  have hJ0 := (hasDerivWithinAt_pow_mul_integrals hφ 0 ht).2
  have hJ1 := (hasDerivWithinAt_pow_mul_integrals hφ 1 ht).2
  have hJ2 := (hasDerivWithinAt_pow_mul_integrals hφ 2 ht).2
  have hJ3 := (hasDerivWithinAt_pow_mul_integrals hφ 3 ht).2
  have hF_deriv : HasDerivWithinAt F
      ((p₀' * I 0 t + p₀ t * (t ^ 0 * φ t) + (p₁' * I 1 t + p₁ t * (t ^ 1 * φ t)) +
        (p₂' * I 2 t + p₂ t * (t ^ 2 * φ t)) + (p₃' * I 3 t + p₃ t * (t ^ 3 * φ t))) +
        (q₀' * J 0 t + q₀ t * (-(t ^ 0 * φ t)) + (q₁' * J 1 t + q₁ t * (-(t ^ 1 * φ t))) +
        (q₂' * J 2 t + q₂ t * (-(t ^ 2 * φ t))) + (q₃' * J 3 t + q₃ t * (-(t ^ 3 * φ t)))))
      (Icc 0 1) t :=
    ((((hp₀.hasDerivWithinAt.mul hI0).add (hp₁.hasDerivWithinAt.mul hI1)).add
      (hp₂.hasDerivWithinAt.mul hI2)).add (hp₃.hasDerivWithinAt.mul hI3)).add
      ((((hq₀.hasDerivWithinAt.mul hJ0).add (hq₁.hasDerivWithinAt.mul hJ1)).add
        (hq₂.hasDerivWithinAt.mul hJ2)).add (hq₃.hasDerivWithinAt.mul hJ3))
  have hEq : EqOn (fun x ↦ ∫ s in (0 : ℝ)..1, K x s * φ s) F (Icc 0 1) := fun x hx ↦ by
    have hsubL : [[(0 : ℝ), x]] ⊆ Icc 0 1 := by
      rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
    have hsubR : [[x, (1 : ℝ)]] ⊆ Icc 0 1 := by
      rw [uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1
    have hsub01 : [[(0 : ℝ), x]] ⊆ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one]; exact hsubL
    have hsub11 : [[x, (1 : ℝ)]] ⊆ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one]; exact hsubR
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      ((hK_int x hx).mono_set hsub01) ((hK_int x hx).mono_set hsub11)).symm
    have hL : ∫ s in (0 : ℝ)..x, K x s * φ s =
        p₀ x * I 0 x + p₁ x * I 1 x + p₂ x * I 2 x + p₃ x * I 3 x :=
      integral_poly3_mul_ae hφ hsubL (ae_of_all _ fun s hs ↦ by
        rw [hKL x hx s (uIoc_of_le hx.1 ▸ hs).2])
    have hR : ∫ s in x..1, K x s * φ s =
        q₀ x * J 0 x + q₁ x * J 1 x + q₂ x * J 2 x + q₃ x * J 3 x :=
      integral_poly3_mul_ae hφ hsubR (ae_of_all _ fun s hs ↦ by
        rw [hKR x hx s (uIoc_of_le hx.2 ▸ hs).1.le])
    dsimp only; rw [hsp, hL, hR]
  have hK'_split : ∫ s in (0 : ℝ)..1, K' t s * φ s =
      (∫ s in (0 : ℝ)..t, K' t s * φ s) + ∫ s in t..1, K' t s * φ s := by
    have hsubL : [[(0 : ℝ), t]] ⊆ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
    have hsubR : [[t, (1 : ℝ)]] ⊆ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hK'_int.mono_set hsubL) (hK'_int.mono_set hsubR)).symm
  have hL' : ∫ s in (0 : ℝ)..t, K' t s * φ s =
      p₀' * I 0 t + p₁' * I 1 t + p₂' * I 2 t + p₃' * I 3 t := by
    refine integral_poly3_mul_ae hφ
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2) ?_
    filter_upwards [Measure.ae_ne volume t] with s hne hs
    rw [hK'L s (lt_of_le_of_ne (uIoc_of_le ht.1 ▸ hs).2 hne)]
  have hR' : ∫ s in t..1, K' t s * φ s =
      q₀' * J 0 t + q₁' * J 1 t + q₂' * J 2 t + q₃' * J 3 t :=
    integral_poly3_mul_ae hφ (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1)
      (ae_of_all _ fun s hs ↦ by rw [hK'R s (uIoc_of_le ht.2 ▸ hs).1.le])
  have hdiag : p₀ t + p₁ t * t + p₂ t * t ^ 2 + p₃ t * t ^ 3 =
      q₀ t + q₁ t * t + q₂ t * t ^ 2 + q₃ t * t ^ 3 :=
    (hKL t ht t le_rfl).symm.trans (hKR t ht t le_rfl)
  have hval : (p₀' * I 0 t + p₀ t * (t ^ 0 * φ t) + (p₁' * I 1 t + p₁ t * (t ^ 1 * φ t)) +
        (p₂' * I 2 t + p₂ t * (t ^ 2 * φ t)) + (p₃' * I 3 t + p₃ t * (t ^ 3 * φ t))) +
        (q₀' * J 0 t + q₀ t * (-(t ^ 0 * φ t)) + (q₁' * J 1 t + q₁ t * (-(t ^ 1 * φ t))) +
        (q₂' * J 2 t + q₂ t * (-(t ^ 2 * φ t))) + (q₃' * J 3 t + q₃ t * (-(t ^ 3 * φ t)))) =
      ∫ s in (0 : ℝ)..1, K' t s * φ s := by
    rw [hK'_split, hL', hR']
    have hdiff_zero : ((p₀ t + p₁ t * t + p₂ t * t ^ 2 + p₃ t * t ^ 3) -
        (q₀ t + q₁ t * t + q₂ t * t ^ 2 + q₃ t * t ^ 3)) * φ t = 0 := by
      rw [hdiag, sub_self, zero_mul]
    simp only [pow_zero, pow_one] at *
    linarith
  exact (hval ▸ hF_deriv).congr_of_mem hEq ht

/-- Derivative within `[0, 1]` of `ODE.clampedBeamOp3 φ` equals `φ`. -/
theorem hasDerivWithinAt_clampedBeamOp3 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (clampedBeamOp3 φ) (φ t) (Icc 0 1) t := by
  have hpoly : Continuous (fun s : ℝ ↦ s ^ 2 * (3 - 2 * s)) := by fun_prop
  have hφ_int := hφ.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h_const : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * (3 - 2 * s) * φ s) volume 0 1 :=
    hφ_int.continuousOn_mul hpoly.continuousOn
  let C : ℝ := ∫ s in (0 : ℝ)..1, s ^ 2 * (3 - 2 * s) * φ s
  have hEq : EqOn (clampedBeamOp3 φ) (fun x ↦ C - ∫ s in x..1, φ s) (Icc 0 1) := fun x hx ↦ by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_clampedBeamGreen3_mul hφ_int x 0 x
        (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
      (intervalIntegrable_clampedBeamGreen3_mul hφ_int x x 1
        (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1))).symm
    have hL : ∫ s in (0 : ℝ)..x, clampedBeamGreen3 x s * φ s =
        ∫ s in (0 : ℝ)..x, s ^ 2 * (3 - 2 * s) * φ s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume x] with s hne hs
      rw [clampedBeamGreen3_of_lt (lt_of_le_of_ne (uIoc_of_le hx.1 ▸ hs).2 hne)]
    have hR : ∫ s in x..1, clampedBeamGreen3 x s * φ s =
        (∫ s in x..1, s ^ 2 * (3 - 2 * s) * φ s) - ∫ s in x..1, φ s := by
      have hi₁ : IntervalIntegrable (fun s ↦ s ^ 2 * (3 - 2 * s) * φ s) volume x 1 :=
        h_const.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1)
      have hi₂ : IntervalIntegrable φ volume x 1 :=
        hφ_int.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1)
      have hc : ∫ s in x..1, clampedBeamGreen3 x s * φ s =
          ∫ s in x..1, (s ^ 2 * (3 - 2 * s) * φ s - φ s) :=
        intervalIntegral.integral_congr fun _ hs ↦ by
          rw [clampedBeamGreen3_of_ge (uIcc_of_le hx.2 ▸ hs).1]; ring
      rw [hc, intervalIntegral.integral_sub hi₁ hi₂]
    have hspC : C = (∫ s in (0 : ℝ)..x, s ^ 2 * (3 - 2 * s) * φ s) +
        ∫ s in x..1, s ^ 2 * (3 - 2 * s) * φ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (h_const.mono_set (by
          rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2))
        (h_const.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1))).symm
    rw [clampedBeamOp3_apply, hsp, hL, hR, hspC]; ring
  have hJ : HasDerivWithinAt (fun x ↦ ∫ s in x..1, φ s) (-(φ t)) (Icc 0 1) t := by
    simpa only [pow_zero, one_mul] using (hasDerivWithinAt_pow_mul_integrals hφ 0 ht).2
  have hd : HasDerivWithinAt (fun x ↦ C - ∫ s in x..1, φ s) (0 - -(φ t)) (Icc 0 1) t :=
    (hasDerivWithinAt_const t (Icc 0 1) C).sub hJ
  rw [sub_neg_eq_add, zero_add] at hd
  exact hd.congr_of_mem hEq ht

/-- Derivative within `[0, 1]` of `ODE.clampedBeamOp2 φ` equals `ODE.clampedBeamOp3 φ`. -/
theorem hasDerivWithinAt_clampedBeamOp2 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (clampedBeamOp2 φ) (clampedBeamOp3 φ t) (Icc 0 1) t := by
  have hφ_int := hφ.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  refine hasDerivWithinAt_split_poly_op (K := clampedBeamGreen2) (K' := clampedBeamGreen3) hφ ht
    (p₀ := fun _ ↦ 0) (p₁ := fun _ ↦ 0) (p₂ := fun x ↦ 3 * x - 2) (p₃ := fun x ↦ 1 - 2 * x)
    (q₀ := fun x ↦ -x) (q₁ := fun _ ↦ 1) (q₂ := fun x ↦ 3 * x - 2) (q₃ := fun x ↦ 1 - 2 * x)
    (p₀' := 0) (p₁' := 0) (p₂' := 3) (p₃' := -2)
    (q₀' := -1) (q₁' := 0) (q₂' := 3) (q₃' := -2)
    (fun x _ s hs ↦ by rw [clampedBeamGreen2_of_le hs]; ring)
    (fun x _ s hs ↦ by rw [clampedBeamGreen2_of_ge hs]; ring)
    (fun s hs ↦ by rw [clampedBeamGreen3_of_lt hs]; ring)
    (fun s hs ↦ by rw [clampedBeamGreen3_of_ge hs]; ring)
    (fun x _ ↦ hφ_int.continuousOn_mul (continuous_clampedBeamGreen2_right x).continuousOn)
    (intervalIntegrable_clampedBeamGreen3_mul hφ_int t 0 1
      (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl))
    (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (hasDerivAt_poly4 (-2) 3 0 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 1 (-2) 0 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 (-1) 0 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_const t 1)
    (hasDerivAt_poly4 (-2) 3 0 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 1 (-2) 0 0 0 t (fun _ ↦ by ring) (by ring))

/-- Derivative within `[0, 1]` of `ODE.clampedBeamOp1 φ` equals `ODE.clampedBeamOp2 φ`. -/
theorem hasDerivWithinAt_clampedBeamOp1 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (clampedBeamOp1 φ) (clampedBeamOp2 φ t) (Icc 0 1) t := by
  have hφ_int := hφ.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  refine hasDerivWithinAt_split_poly_op (K := clampedBeamGreen1) (K' := clampedBeamGreen2) hφ ht
    (p₀ := fun _ ↦ 0) (p₁ := fun _ ↦ 0) (p₂ := fun x ↦ (1 - x) * (1 - 3 * x) / 2)
    (p₃ := fun x ↦ x * (1 - x))
    (q₀ := fun x ↦ -(x ^ 2 / 2)) (q₁ := fun x ↦ x)
    (q₂ := fun x ↦ x * (3 * x - 4) / 2) (q₃ := fun x ↦ x * (1 - x))
    (p₀' := 0) (p₁' := 0) (p₂' := 3 * t - 2) (p₃' := 1 - 2 * t)
    (q₀' := -t) (q₁' := 1) (q₂' := 3 * t - 2) (q₃' := 1 - 2 * t)
    (fun x _ s hs ↦ by rw [clampedBeamGreen1_of_le hs]; ring)
    (fun x _ s hs ↦ by rw [clampedBeamGreen1_of_ge hs]; ring)
    (fun s hs ↦ by rw [clampedBeamGreen2_of_le hs.le]; ring)
    (fun s hs ↦ by rw [clampedBeamGreen2_of_ge hs]; ring)
    (fun x _ ↦ hφ_int.continuousOn_mul (continuous_clampedBeamGreen1_right x).continuousOn)
    (hφ_int.continuousOn_mul (continuous_clampedBeamGreen2_right t).continuousOn)
    (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (hasDerivAt_poly4 (1 / 2) (-2) (3 / 2) 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 1 (-1) 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 0 (-(1 / 2)) 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_id t)
    (hasDerivAt_poly4 0 (-2) (3 / 2) 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 1 (-1) 0 0 t (fun _ ↦ by ring) (by ring))

/-- Derivative within `[0, 1]` of `ODE.clampedBeamOp0 φ` equals `ODE.clampedBeamOp1 φ`. -/
theorem hasDerivWithinAt_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (clampedBeamOp0 φ) (clampedBeamOp1 φ t) (Icc 0 1) t := by
  have hφ_int := hφ.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  refine hasDerivWithinAt_split_poly_op (K := clampedBeamGreen0) (K' := clampedBeamGreen1) hφ ht
    (p₀ := fun _ ↦ 0) (p₁ := fun _ ↦ 0) (p₂ := fun x ↦ x * (1 - x) ^ 2 / 2)
    (p₃ := fun x ↦ -((1 - x) ^ 2 * (1 + 2 * x) / 6))
    (q₀ := fun x ↦ -(x ^ 3 / 6)) (q₁ := fun x ↦ x ^ 2 / 2)
    (q₂ := fun x ↦ x ^ 2 * (x - 2) / 2) (q₃ := fun x ↦ x ^ 2 * (3 - 2 * x) / 6)
    (p₀' := 0) (p₁' := 0) (p₂' := (1 - t) * (1 - 3 * t) / 2) (p₃' := t * (1 - t))
    (q₀' := -(t ^ 2 / 2)) (q₁' := t) (q₂' := t * (3 * t - 4) / 2) (q₃' := t * (1 - t))
    (fun x _ s hs ↦ by rw [clampedBeamGreen0_of_le hs]; ring)
    (fun x _ s hs ↦ by rw [clampedBeamGreen0_of_ge hs]; ring)
    (fun s hs ↦ by rw [clampedBeamGreen1_of_le hs.le]; ring)
    (fun s hs ↦ by rw [clampedBeamGreen1_of_ge hs]; ring)
    (fun x _ ↦ hφ_int.continuousOn_mul (continuous_clampedBeamGreen0_right x).continuousOn)
    (hφ_int.continuousOn_mul (continuous_clampedBeamGreen1_right t).continuousOn)
    (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (hasDerivAt_poly4 0 (1 / 2) (-1) (1 / 2) 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 (-(1 / 6)) 0 (1 / 2) (-(1 / 3)) 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 0 0 (-(1 / 6)) 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 0 (1 / 2) 0 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 0 (-1) (1 / 2) 0 t (fun _ ↦ by ring) (by ring))
    (hasDerivAt_poly4 0 0 (1 / 2) (-(1 / 3)) 0 t (fun _ ↦ by ring) (by ring))

/-- Regularity lift for `ODE.clampedBeamOp3`: `C^n → C^(n + 1)` on `[0, 1]`. -/
theorem contDiffOn_clampedBeamOp3 (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ (Icc 0 1)) :
    ContDiffOn ℝ (n + 1 : ℕ) (clampedBeamOp3 φ) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by norm_cast,
    contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hasDerivWithinAt_clampedBeamOp3 hφ.continuousOn hx).differentiableWithinAt,
    fun htop ↦ by simp at htop, hφ.congr fun x hx ↦
      (hasDerivWithinAt_clampedBeamOp3 hφ.continuousOn hx).derivWithin (hud x hx)⟩

/-- Regularity lift for `ODE.clampedBeamOp2`: `C^n → C^(n + 2)` on `[0, 1]`. -/
theorem contDiffOn_clampedBeamOp2 (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ (Icc 0 1)) :
    ContDiffOn ℝ (n + 2 : ℕ) (clampedBeamOp2 φ) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  rw [show ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 from by norm_cast,
    contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hasDerivWithinAt_clampedBeamOp2 hφ.continuousOn hx).differentiableWithinAt,
    fun htop ↦ by simp at htop, (contDiffOn_clampedBeamOp3 n hφ).congr fun x hx ↦
      (hasDerivWithinAt_clampedBeamOp2 hφ.continuousOn hx).derivWithin (hud x hx)⟩

/-- Regularity lift for `ODE.clampedBeamOp1`: `C^n → C^(n + 3)` on `[0, 1]`. -/
theorem contDiffOn_clampedBeamOp1 (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ (Icc 0 1)) :
    ContDiffOn ℝ (n + 3 : ℕ) (clampedBeamOp1 φ) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  rw [show ((n + 3 : ℕ) : WithTop ℕ∞) = ((n + 2 : ℕ) : WithTop ℕ∞) + 1 from by norm_cast,
    contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hasDerivWithinAt_clampedBeamOp1 hφ.continuousOn hx).differentiableWithinAt,
    fun htop ↦ by simp at htop, (contDiffOn_clampedBeamOp2 n hφ).congr fun x hx ↦
      (hasDerivWithinAt_clampedBeamOp1 hφ.continuousOn hx).derivWithin (hud x hx)⟩

/-- Regularity lift for `ODE.clampedBeamOp0`: `C^n → C^(n + 4)` on `[0, 1]`. -/
theorem contDiffOn_clampedBeamOp0 (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ (Icc 0 1)) :
    ContDiffOn ℝ (n + 4 : ℕ) (clampedBeamOp0 φ) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  rw [show ((n + 4 : ℕ) : WithTop ℕ∞) = ((n + 3 : ℕ) : WithTop ℕ∞) + 1 from by norm_cast,
    contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hasDerivWithinAt_clampedBeamOp0 hφ.continuousOn hx).differentiableWithinAt,
    fun htop ↦ by simp at htop, (contDiffOn_clampedBeamOp1 n hφ).congr fun x hx ↦
      (hasDerivWithinAt_clampedBeamOp0 hφ.continuousOn hx).derivWithin (hud x hx)⟩

/-- Fourth-order regularity of `ODE.clampedBeamOp0 φ` for continuous `φ` on `[0, 1]`. -/
theorem contDiffOn_four_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContDiffOn ℝ 4 (clampedBeamOp0 φ) (Icc 0 1) :=
  contDiffOn_clampedBeamOp0 0 (contDiffOn_zero.mpr hφ)

/-- Continuity of `ODE.clampedBeamOp0 φ` on `[0, 1]` for continuous `φ`. -/
theorem continuousOn_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (clampedBeamOp0 φ) (Icc 0 1) :=
  (contDiffOn_four_clampedBeamOp0 hφ).continuousOn

/-- Continuity of `ODE.clampedBeamOp1 φ` on `[0, 1]` for continuous `φ`. -/
theorem continuousOn_clampedBeamOp1 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (clampedBeamOp1 φ) (Icc 0 1) :=
  (contDiffOn_clampedBeamOp1 0 (contDiffOn_zero.mpr hφ)).continuousOn

/-- Continuity of `ODE.clampedBeamOp2 φ` on `[0, 1]` for continuous `φ`. -/
theorem continuousOn_clampedBeamOp2 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (clampedBeamOp2 φ) (Icc 0 1) :=
  (contDiffOn_clampedBeamOp2 0 (contDiffOn_zero.mpr hφ)).continuousOn

/-- Continuity of `ODE.clampedBeamOp3 φ` on `[0, 1]` for continuous `φ`. -/
theorem continuousOn_clampedBeamOp3 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (clampedBeamOp3 φ) (Icc 0 1) :=
  (contDiffOn_clampedBeamOp3 0 (contDiffOn_zero.mpr hφ)).continuousOn

/-- Exact first derivative within `[0, 1]` of `ODE.clampedBeamOp0 φ`. -/
theorem derivWithin_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (derivWithin (clampedBeamOp0 φ) (Icc 0 1)) (clampedBeamOp1 φ) (Icc 0 1) :=
  fun t ht ↦ (hasDerivWithinAt_clampedBeamOp0 hφ ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Exact first derivative within `[0, 1]` of `ODE.clampedBeamOp1 φ`. -/
theorem derivWithin_clampedBeamOp1 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (derivWithin (clampedBeamOp1 φ) (Icc 0 1)) (clampedBeamOp2 φ) (Icc 0 1) :=
  fun t ht ↦ (hasDerivWithinAt_clampedBeamOp1 hφ ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Exact first derivative within `[0, 1]` of `ODE.clampedBeamOp2 φ`. -/
theorem derivWithin_clampedBeamOp2 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (derivWithin (clampedBeamOp2 φ) (Icc 0 1)) (clampedBeamOp3 φ) (Icc 0 1) :=
  fun t ht ↦ (hasDerivWithinAt_clampedBeamOp2 hφ ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Exact first derivative within `[0, 1]` of `ODE.clampedBeamOp3 φ`. -/
theorem derivWithin_clampedBeamOp3 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (derivWithin (clampedBeamOp3 φ) (Icc 0 1)) φ (Icc 0 1) :=
  fun t ht ↦ (hasDerivWithinAt_clampedBeamOp3 hφ ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Exact second iterated derivative within `[0, 1]` of `ODE.clampedBeamOp0 φ`. -/
theorem iteratedDerivWithin_two_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (iteratedDerivWithin 2 (clampedBeamOp0 φ) (Icc 0 1)) (clampedBeamOp2 φ) (Icc 0 1) :=
  fun t ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (derivWithin_clampedBeamOp0 hφ) (derivWithin_clampedBeamOp0 hφ ht)]
    exact derivWithin_clampedBeamOp1 hφ ht

/-- Exact third iterated derivative within `[0, 1]` of `ODE.clampedBeamOp0 φ`. -/
theorem iteratedDerivWithin_three_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (iteratedDerivWithin 3 (clampedBeamOp0 φ) (Icc 0 1)) (clampedBeamOp3 φ) (Icc 0 1) :=
  fun t ht ↦ by
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (iteratedDerivWithin_two_clampedBeamOp0 hφ)
        (iteratedDerivWithin_two_clampedBeamOp0 hφ ht)]
    exact derivWithin_clampedBeamOp2 hφ ht

/-- Exact fourth iterated derivative within `[0, 1]` of `ODE.clampedBeamOp0 φ`. -/
theorem iteratedDerivWithin_four_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (iteratedDerivWithin 4 (clampedBeamOp0 φ) (Icc 0 1)) φ (Icc 0 1) :=
  fun t ht ↦ by
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (iteratedDerivWithin_three_clampedBeamOp0 hφ)
        (iteratedDerivWithin_three_clampedBeamOp0 hφ ht)]
    exact derivWithin_clampedBeamOp3 hφ ht

/-- Exact interior fourth iterated derivative `iteratedDeriv 4 (ODE.clampedBeamOp0 φ) t = φ t`
on `(0, 1)`. -/
theorem iteratedDeriv_four_clampedBeamOp0 {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    iteratedDeriv 4 (clampedBeamOp0 φ) t = φ t := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((contDiffOn_four_clampedBeamOp0 hφ).contDiffAt (Icc_mem_nhds ht.1 ht.2))
    (Ioo_subset_Icc_self ht)]
  exact iteratedDerivWithin_four_clampedBeamOp0 hφ (Ioo_subset_Icc_self ht)

end RegularityLift

/-! ### 4. Four-Fold Integration by Parts and Classical BVP Equivalence -/

section BVPEquivalence

private noncomputable def g0L (t s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (s ^ 2 * (1 - t) ^ 2 * (3 * t - s - 2 * t * s))

private noncomputable def g0L' (t s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - t) ^ 2 * s * (2 * t - (1 + 2 * t) * s)

private noncomputable def g0L'' (t s : ℝ) : ℝ :=
  (1 - t) ^ 2 * (t - (1 + 2 * t) * s)

private noncomputable def g0L''' (t _s : ℝ) : ℝ :=
  -((1 - t) ^ 2 * (1 + 2 * t))

private noncomputable def g0R (t s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (t ^ 2 * (1 - s) ^ 2 * (3 * s - t - 2 * t * s))

private noncomputable def g0R' (t s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t ^ 2 * (1 - s) * (1 - (3 - 2 * t) * s)

private noncomputable def g0R'' (t s : ℝ) : ℝ :=
  t ^ 2 * (t - 2 + (3 - 2 * t) * s)

private noncomputable def g0R''' (t _s : ℝ) : ℝ :=
  t ^ 2 * (3 - 2 * t)

private lemma g0L_deriv (t s : ℝ) :
    HasDerivAt (g0L t) (g0L' t s) s ∧ HasDerivAt (g0L' t) (g0L'' t s) s ∧
      HasDerivAt (g0L'' t) (g0L''' t s) s ∧ HasDerivAt (g0L''' t) 0 s :=
  ⟨hasDerivAt_poly4 0 0 ((1 - t) ^ 2 * t / 2) (-((1 - t) ^ 2 * (1 + 2 * t) / 6)) 0 s
      (fun _ ↦ by dsimp only [g0L]; ring) (by dsimp only [g0L']; ring),
   hasDerivAt_poly4 0 ((1 - t) ^ 2 * t) (-((1 - t) ^ 2 * (1 + 2 * t) / 2)) 0 0 s
      (fun _ ↦ by dsimp only [g0L']; ring) (by dsimp only [g0L'']; ring),
   hasDerivAt_poly4 ((1 - t) ^ 2 * t) (-((1 - t) ^ 2 * (1 + 2 * t))) 0 0 0 s
      (fun _ ↦ by dsimp only [g0L'']; ring) (by dsimp only [g0L''']; ring),
   hasDerivAt_const s _⟩

private lemma g0R_deriv (t s : ℝ) :
    HasDerivAt (g0R t) (g0R' t s) s ∧ HasDerivAt (g0R' t) (g0R'' t s) s ∧
      HasDerivAt (g0R'' t) (g0R''' t s) s ∧ HasDerivAt (g0R''' t) 0 s :=
  ⟨hasDerivAt_poly4 (-(t ^ 3 / 6)) (t ^ 2 / 2) (t ^ 2 * (t - 2) / 2)
      (t ^ 2 * (3 - 2 * t) / 6) 0 s
      (fun _ ↦ by dsimp only [g0R]; ring) (by dsimp only [g0R']; ring),
   hasDerivAt_poly4 (t ^ 2 / 2) (t ^ 2 * (t - 2)) (t ^ 2 * (3 - 2 * t) / 2) 0 0 s
      (fun _ ↦ by dsimp only [g0R']; ring) (by dsimp only [g0R'']; ring),
   hasDerivAt_poly4 (t ^ 2 * (t - 2)) (t ^ 2 * (3 - 2 * t)) 0 0 0 s
      (fun _ ↦ by dsimp only [g0R'']; ring) (by dsimp only [g0R''']; ring),
   hasDerivAt_const s _⟩

private lemma integral_poly_mul_iteratedDerivWithin_four {u p₀ p₁ p₂ p₃ : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiffOn ℝ 4 u (Icc 0 1)) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hp₀ : ∀ s, HasDerivAt p₀ (p₁ s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₂ s) s)
    (hp₂ : ∀ s, HasDerivAt p₂ (p₃ s) s) (hp₃ : ∀ s, HasDerivAt p₃ 0 s) :
    ∫ s in a..b, p₀ s * iteratedDerivWithin 4 u (Icc 0 1) s =
      (p₀ b * iteratedDerivWithin 3 u (Icc 0 1) b - p₁ b * iteratedDerivWithin 2 u (Icc 0 1) b +
          p₂ b * derivWithin u (Icc 0 1) b - p₃ b * u b) -
        (p₀ a * iteratedDerivWithin 3 u (Icc 0 1) a - p₁ a * iteratedDerivWithin 2 u (Icc 0 1) a +
          p₂ a * derivWithin u (Icc 0 1) a - p₃ a * u a) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hsub : [[a, b]] ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2
  have hibp : ∀ (k : ℕ), k < 4 → ∀ {q q' : ℝ → ℝ}, (∀ s, HasDerivAt q (q' s) s) →
      IntervalIntegrable q' volume a b →
      ∫ s in a..b, q s * iteratedDerivWithin (k + 1) u (Icc 0 1) s =
        q b * iteratedDerivWithin k u (Icc 0 1) b - q a * iteratedDerivWithin k u (Icc 0 1) a -
          ∫ s in a..b, q' s * iteratedDerivWithin k u (Icc 0 1) s := fun k hk _ _ hq hq' ↦
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun s _ ↦ (hq s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hdw := ((hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hud s
          (hsub hs)).hasDerivWithinAt).mono hsub
        rwa [← iteratedDerivWithin_succ] at hdw)
      hq' (((hu.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.succ_le_of_lt hk)
        hud).mono hsub).intervalIntegrable)
  have hp_int : ∀ {q q' : ℝ → ℝ}, (∀ s, HasDerivAt q (q' s) s) → IntervalIntegrable q volume a b :=
    fun hq ↦ (continuous_iff_continuousAt.mpr fun s ↦ (hq s).continuousAt).intervalIntegrable a b
  have h1 := hibp 3 (by norm_num) hp₀ (hp_int hp₁)
  have h2 := hibp 2 (by norm_num) hp₁ (hp_int hp₂)
  have h3 := hibp 1 (by norm_num) hp₂ (hp_int hp₃)
  have h4 := hibp 0 (by norm_num) hp₃ intervalIntegrable_const
  norm_num only at h1 h2 h3 h4
  simp only [zero_mul, intervalIntegral.integral_zero, sub_zero,
    iteratedDerivWithin_zero, iteratedDerivWithin_one] at h1 h2 h3 h4
  linarith

private lemma integral_split_kernel_ibp {u K p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffOn ℝ 4 u (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1) (hK : Continuous K)
    (hKL : ∀ s ∈ Icc (0 : ℝ) t, K s = p₀ s) (hKR : ∀ s ∈ Icc t (1 : ℝ), K s = q₀ s)
    (hp₀ : ∀ s, HasDerivAt p₀ (p₁ s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₂ s) s)
    (hp₂ : ∀ s, HasDerivAt p₂ (p₃ s) s) (hp₃ : ∀ s, HasDerivAt p₃ 0 s)
    (hq₀ : ∀ s, HasDerivAt q₀ (q₁ s) s) (hq₁ : ∀ s, HasDerivAt q₁ (q₂ s) s)
    (hq₂ : ∀ s, HasDerivAt q₂ (q₃ s) s) (hq₃ : ∀ s, HasDerivAt q₃ 0 s) :
    ∫ s in (0 : ℝ)..1, K s * iteratedDerivWithin 4 u (Icc 0 1) s =
      ((p₀ t - q₀ t) * iteratedDerivWithin 3 u (Icc 0 1) t -
          (p₁ t - q₁ t) * iteratedDerivWithin 2 u (Icc 0 1) t +
          (p₂ t - q₂ t) * derivWithin u (Icc 0 1) t - (p₃ t - q₃ t) * u t) -
        (p₀ 0 * iteratedDerivWithin 3 u (Icc 0 1) 0 - p₁ 0 * iteratedDerivWithin 2 u (Icc 0 1) 0 +
          p₂ 0 * derivWithin u (Icc 0 1) 0 - p₃ 0 * u 0) +
        (q₀ 1 * iteratedDerivWithin 3 u (Icc 0 1) 1 - q₁ 1 * iteratedDerivWithin 2 u (Icc 0 1) 1 +
          q₂ 1 * derivWithin u (Icc 0 1) 1 - q₃ 1 * u 1) := by
  have hu4 := hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
  have hsplit : ∫ s in (0 : ℝ)..1, K s * iteratedDerivWithin 4 u (Icc 0 1) s =
      (∫ s in (0 : ℝ)..t, K s * iteratedDerivWithin 4 u (Icc 0 1) s) +
        ∫ s in t..1, K s * iteratedDerivWithin 4 u (Icc 0 1) s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((hK.continuousOn.mul hu4).mono
        (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
      (((hK.continuousOn.mul hu4).mono
        (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable)).symm
  rw [hsplit,
    intervalIntegral.integral_congr (f := fun s ↦ K s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (g := fun s ↦ p₀ s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (fun s hs ↦ by dsimp only; rw [hKL s (uIcc_of_le ht.1 ▸ hs)]),
    intervalIntegral.integral_congr (f := fun s ↦ K s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (g := fun s ↦ q₀ s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (fun s hs ↦ by dsimp only; rw [hKR s (uIcc_of_le ht.2 ▸ hs)]),
    integral_poly_mul_iteratedDerivWithin_four hu (left_mem_Icc.mpr (zero_le_one (α := ℝ))) ht
      ht.1 hp₀ hp₁ hp₂ hp₃,
    integral_poly_mul_iteratedDerivWithin_four hu ht (right_mem_Icc.mpr (zero_le_one (α := ℝ)))
      ht.2 hq₀ hq₁ hq₂ hq₃]
  ring

/-- Four-fold integration by parts representation for `u` on `[0, 1]`. -/
theorem eqOn_clampedBeamOp0_of_contDiffOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Icc 0 1)) :
    EqOn u (fun t ↦ clampedBeamBoundaryPoly (u 0) (u 1)
      (derivWithin u (Icc 0 1) 0) (derivWithin u (Icc 0 1) 1) t +
      clampedBeamOp0 (iteratedDerivWithin 4 u (Icc 0 1)) t) (Icc 0 1) := fun t ht ↦ by
  have hibp := integral_split_kernel_ibp hu ht (continuous_clampedBeamGreen0_right t)
    (fun _ hs ↦ clampedBeamGreen0_of_le hs.2) (fun _ hs ↦ clampedBeamGreen0_of_ge hs.1)
    (fun s ↦ (g0L_deriv t s).1) (fun s ↦ (g0L_deriv t s).2.1)
    (fun s ↦ (g0L_deriv t s).2.2.1) (fun s ↦ (g0L_deriv t s).2.2.2)
    (fun s ↦ (g0R_deriv t s).1) (fun s ↦ (g0R_deriv t s).2.1)
    (fun s ↦ (g0R_deriv t s).2.2.1) (fun s ↦ (g0R_deriv t s).2.2.2)
  dsimp only
  rw [clampedBeamOp0_apply, hibp, clampedBeamBoundaryPoly_def]
  dsimp only [g0L, g0L', g0L'', g0L''', g0R, g0R', g0R'', g0R''']
  ring

/-- Four-fold integration by parts representation for `derivWithin u (Icc 0 1)` on `[0, 1]`. -/
theorem eqOn_clampedBeamOp1_of_contDiffOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Icc 0 1)) :
    EqOn (derivWithin u (Icc 0 1))
      (fun t ↦ derivWithin (clampedBeamBoundaryPoly (u 0) (u 1)
          (derivWithin u (Icc 0 1) 0) (derivWithin u (Icc 0 1) 1)) (Icc 0 1) t +
        clampedBeamOp1 (iteratedDerivWithin 4 u (Icc 0 1)) t) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hφ := hu.continuousOn_iteratedDerivWithin le_rfl hud
  intro t ht
  let g := clampedBeamBoundaryPoly (u 0) (u 1)
    (derivWithin u (Icc 0 1) 0) (derivWithin u (Icc 0 1) 1)
  have hg : HasDerivWithinAt g (derivWithin g (Icc 0 1) t) (Icc 0 1) t := by
    rw [derivWithin_clampedBeamBoundaryPoly _ _ _ _ ht]
    exact (hasDerivAt_clampedBeamBoundaryPoly _ _ _ _ t).hasDerivWithinAt
  have hop := hasDerivWithinAt_clampedBeamOp0 hφ ht
  rw [derivWithin_congr (eqOn_clampedBeamOp0_of_contDiffOn hu)
    (eqOn_clampedBeamOp0_of_contDiffOn hu ht)]
  exact (hg.add hop).derivWithin (hud t ht)

/-- Four-fold integration by parts representation for `iteratedDerivWithin 2 u (Icc 0 1)` on
`[0, 1]`. -/
theorem eqOn_clampedBeamOp2_of_contDiffOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Icc 0 1)) :
    EqOn (iteratedDerivWithin 2 u (Icc 0 1))
      (fun t ↦ iteratedDerivWithin 2 (clampedBeamBoundaryPoly (u 0) (u 1)
          (derivWithin u (Icc 0 1) 0) (derivWithin u (Icc 0 1) 1)) (Icc 0 1) t +
        clampedBeamOp2 (iteratedDerivWithin 4 u (Icc 0 1)) t) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hφ := hu.continuousOn_iteratedDerivWithin le_rfl hud
  intro t ht
  let a := u 0; let b := u 1
  let c := derivWithin u (Icc 0 1) 0; let d := derivWithin u (Icc 0 1) 1
  let g := clampedBeamBoundaryPoly a b c d
  have hg1 : EqOn (derivWithin g (Icc 0 1)) (deriv g) (Icc 0 1) := fun s hs ↦ by
    rw [derivWithin_clampedBeamBoundaryPoly _ _ _ _ hs, deriv_clampedBeamBoundaryPoly]
  have hg2 : HasDerivWithinAt (fun s ↦ derivWithin g (Icc 0 1) s)
      (iteratedDerivWithin 2 g (Icc 0 1) t) (Icc 0 1) t := by
    have hd : HasDerivAt (deriv g) (iteratedDerivWithin 2 g (Icc 0 1) t) t := by
      rw [iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ ht]
      exact hasDerivAt_poly4 c (2 * (3 * (b - a) - 2 * c - d))
        (3 * (2 * (a - b) + c + d)) 0 0 t
        (fun s ↦ by rw [deriv_clampedBeamBoundaryPoly]; ring) (by ring)
    exact hd.hasDerivWithinAt.congr_of_mem (fun s hs ↦ hg1 hs) ht
  have hop := hasDerivWithinAt_clampedBeamOp1 hφ ht
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (eqOn_clampedBeamOp1_of_contDiffOn hu)
      (eqOn_clampedBeamOp1_of_contDiffOn hu ht)]
  exact (hg2.add hop).derivWithin (hud t ht)

/-- Four-fold integration by parts representation for `iteratedDerivWithin 3 u (Icc 0 1)` on
`[0, 1]`. -/
theorem eqOn_clampedBeamOp3_of_contDiffOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Icc 0 1)) :
    EqOn (iteratedDerivWithin 3 u (Icc 0 1))
      (fun t ↦ iteratedDerivWithin 3 (clampedBeamBoundaryPoly (u 0) (u 1)
          (derivWithin u (Icc 0 1) 0) (derivWithin u (Icc 0 1) 1)) (Icc 0 1) t +
        clampedBeamOp3 (iteratedDerivWithin 4 u (Icc 0 1)) t) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hφ := hu.continuousOn_iteratedDerivWithin le_rfl hud
  intro t ht
  let a := u 0; let b := u 1
  let c := derivWithin u (Icc 0 1) 0; let d := derivWithin u (Icc 0 1) 1
  let g := clampedBeamBoundaryPoly a b c d
  have hg2 : EqOn (iteratedDerivWithin 2 g (Icc 0 1)) (iteratedDeriv 2 g) (Icc 0 1) :=
    fun s hs ↦ by
      rw [iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ hs,
        iteratedDeriv_two_clampedBeamBoundaryPoly]
  have hg3 : HasDerivWithinAt (fun s ↦ iteratedDerivWithin 2 g (Icc 0 1) s)
      (iteratedDerivWithin 3 g (Icc 0 1) t) (Icc 0 1) t := by
    have hd : HasDerivAt (iteratedDeriv 2 g) (iteratedDerivWithin 3 g (Icc 0 1) t) t := by
      rw [iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _ ht]
      exact hasDerivAt_poly4 (2 * (3 * (b - a) - 2 * c - d))
        (6 * (2 * (a - b) + c + d)) 0 0 0 t
        (fun s ↦ by rw [iteratedDeriv_two_clampedBeamBoundaryPoly]; ring) (by ring)
    exact hd.hasDerivWithinAt.congr_of_mem (fun s hs ↦ hg2 hs) ht
  have hop := hasDerivWithinAt_clampedBeamOp2 hφ ht
  rw [iteratedDerivWithin_succ,
    derivWithin_congr (eqOn_clampedBeamOp2_of_contDiffOn hu)
      (eqOn_clampedBeamOp2_of_contDiffOn hu ht)]
  exact (hg3.add hop).derivWithin (hud t ht)

/-- Classical solution predicate for the fourth-order clamped-beam BVP on `[0, 1]` with boundary
data `(a, b, c, d)`. -/
def IsClampedBeamBVPSol (a b c d : ℝ) (φ u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = a ∧ u 1 = b ∧
    derivWithin u (Icc 0 1) 0 = c ∧ derivWithin u (Icc 0 1) 1 = d ∧
    EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Icc 0 1)

/-- Definitional formula for `ODE.IsClampedBeamBVPSol`. -/
theorem isClampedBeamBVPSol_def (a b c d : ℝ) (φ u : ℝ → ℝ) :
    IsClampedBeamBVPSol a b c d φ u =
      (ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = a ∧ u 1 = b ∧
        derivWithin u (Icc 0 1) 0 = c ∧ derivWithin u (Icc 0 1) 1 = d ∧
        EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Icc 0 1)) := rfl

@[simp, grind =] theorem isClampedBeamBVPSol_iff (a b c d : ℝ) (φ u : ℝ → ℝ) :
    IsClampedBeamBVPSol a b c d φ u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = a ∧ u 1 = b ∧
        derivWithin u (Icc 0 1) 0 = c ∧ derivWithin u (Icc 0 1) 1 = d ∧
        EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Icc 0 1) := Iff.rfl

/-- `clampedBeamBoundaryPoly a b c d + clampedBeamOp0 φ` solves the fourth-order clamped-beam BVP
for every continuous `φ` on `[0, 1]`. -/
theorem isClampedBeamBVPSol_hermite_add_op (a b c d : ℝ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    IsClampedBeamBVPSol a b c d φ
      (fun t ↦ clampedBeamBoundaryPoly a b c d t + clampedBeamOp0 φ t) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  let g := clampedBeamBoundaryPoly a b c d
  let v := clampedBeamOp0 φ
  have hg_cd : ContDiffOn ℝ 4 g (Icc 0 1) := contDiffOn_clampedBeamBoundaryPoly a b c d 4
  have hv_cd : ContDiffOn ℝ 4 v (Icc 0 1) := contDiffOn_four_clampedBeamOp0 hφ
  have hd_eq : EqOn (derivWithin (fun t ↦ g t + v t) (Icc 0 1))
      (fun t ↦ derivWithin g (Icc 0 1) t + clampedBeamOp1 φ t) (Icc 0 1) := fun t ht ↦
    (((hasDerivAt_clampedBeamBoundaryPoly a b c d t).hasDerivWithinAt.congr_deriv
      (by rw [derivWithin_clampedBeamBoundaryPoly _ _ _ _ ht])).add
      (hasDerivWithinAt_clampedBeamOp0 hφ ht)).derivWithin (hud t ht)
  have h4_eq : EqOn (iteratedDerivWithin 4 (fun t ↦ g t + v t) (Icc 0 1)) φ (Icc 0 1) := by
    intro t ht
    have hsum := iteratedDerivWithin_add (𝕜 := ℝ) (x := t) (n := 4)
      ht hud (hg_cd.contDiffWithinAt ht) (hv_cd.contDiffWithinAt ht)
    rw [Pi.add_def] at hsum
    rw [hsum, iteratedDerivWithin_four_clampedBeamBoundaryPoly a b c d ht, zero_add,
      iteratedDerivWithin_four_clampedBeamOp0 hφ ht]
  refine ⟨hg_cd.add hv_cd, by simp, by simp, ?_, ?_, h4_eq⟩
  · rw [hd_eq (left_mem_Icc.mpr zero_le_one)]; simp [g]
  · rw [hd_eq (right_mem_Icc.mpr zero_le_one)]; simp [g]

/-- Complete existence and uniqueness characterization for `ODE.IsClampedBeamBVPSol` on `[0, 1]`.
-/
theorem isClampedBeamBVPSol_iff_eqOn {a b c d : ℝ} {φ u : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    IsClampedBeamBVPSol a b c d φ u ↔
      EqOn u (fun t ↦ clampedBeamBoundaryPoly a b c d t + clampedBeamOp0 φ t) (Icc 0 1) := by
  constructor
  · rintro ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ t ht
    have h0 := eqOn_clampedBeamOp0_of_contDiffOn hu_cd ht
    dsimp only at h0 ⊢
    rw [hu0, hu1, hud0, hud1, clampedBeamOp0_congr_Icc hu4 t] at h0
    exact h0
  · intro hEq
    have hsol := isClampedBeamBVPSol_hermite_add_op a b c d hφ
    refine ⟨hsol.1.congr hEq, hEq (left_mem_Icc.mpr zero_le_one) ▸ hsol.2.1,
      hEq (right_mem_Icc.mpr zero_le_one) ▸ hsol.2.2.1, ?_, ?_, fun t ht ↦ ?_⟩
    · rw [derivWithin_congr hEq (hEq (left_mem_Icc.mpr zero_le_one))]; exact hsol.2.2.2.1
    · rw [derivWithin_congr hEq (hEq (right_mem_Icc.mpr zero_le_one))]; exact hsol.2.2.2.2.1
    · rw [iteratedDerivWithin_congr hEq ht]; exact hsol.2.2.2.2.2 ht

/-- Equivalence between `ODE.IsClampedBeamBVPSol a b c d φ u` and the interior
ordinary-derivative equation `∀ t ∈ Ioo 0 1, iteratedDeriv 4 u t = φ t` for continuous `φ`
on `[0, 1]`. -/
theorem isClampedBeamBVPSol_iff_iteratedDeriv {a b c d : ℝ} {φ u : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    IsClampedBeamBVPSol a b c d φ u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = a ∧ u 1 = b ∧
        derivWithin u (Icc 0 1) 0 = c ∧ derivWithin u (Icc 0 1) 1 = d ∧
        ∀ t ∈ Ioo 0 1, iteratedDeriv 4 u t = φ t := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  refine ⟨fun ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ ↦
      ⟨hu_cd, hu0, hu1, hud0, hud1, fun t ht ↦ ?_⟩,
    fun ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ ↦ ⟨hu_cd, hu0, hu1, hud0, hud1, ?_⟩⟩
  · rw [← iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt (Icc_mem_nhds ht.1 ht.2))
      (Ioo_subset_Icc_self ht)]
    exact hu4 (Ioo_subset_Icc_self ht)
  · have hIoo : EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Ioo 0 1) := fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt (Icc_mem_nhds ht.1 ht.2))
        (Ioo_subset_Icc_self ht)]
      exact hu4 t ht
    exact hIoo.of_subset_closure (hu_cd.continuousOn_iteratedDerivWithin le_rfl hud) hφ
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])

/-- First derivative formula on `[0, 1]` for any `ODE.IsClampedBeamBVPSol`. -/
theorem eqOn_deriv_of_isClampedBeamBVPSol {a b c d : ℝ} {φ u : ℝ → ℝ}
    (hsol : IsClampedBeamBVPSol a b c d φ u) :
    EqOn (derivWithin u (Icc 0 1))
      (fun t ↦ derivWithin (clampedBeamBoundaryPoly a b c d) (Icc 0 1) t +
        clampedBeamOp1 φ t) (Icc 0 1) := fun t ht ↦ by
  obtain ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ := hsol
  have h1 := eqOn_clampedBeamOp1_of_contDiffOn hu_cd ht
  dsimp only at h1 ⊢
  rwa [hu0, hu1, hud0, hud1, clampedBeamOp1_congr_Icc hu4 t] at h1

/-- Second derivative formula on `[0, 1]` for any `ODE.IsClampedBeamBVPSol`. -/
theorem eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol {a b c d : ℝ} {φ u : ℝ → ℝ}
    (hsol : IsClampedBeamBVPSol a b c d φ u) :
    EqOn (iteratedDerivWithin 2 u (Icc 0 1))
      (fun t ↦ iteratedDerivWithin 2 (clampedBeamBoundaryPoly a b c d) (Icc 0 1) t +
        clampedBeamOp2 φ t) (Icc 0 1) := fun t ht ↦ by
  obtain ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ := hsol
  have h2 := eqOn_clampedBeamOp2_of_contDiffOn hu_cd ht
  dsimp only at h2 ⊢
  rwa [hu0, hu1, hud0, hud1, clampedBeamOp2_congr_Icc hu4 t] at h2

/-- Third derivative formula on `[0, 1]` for any `ODE.IsClampedBeamBVPSol`. -/
theorem eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol {a b c d : ℝ} {φ u : ℝ → ℝ}
    (hsol : IsClampedBeamBVPSol a b c d φ u) :
    EqOn (iteratedDerivWithin 3 u (Icc 0 1))
      (fun t ↦ iteratedDerivWithin 3 (clampedBeamBoundaryPoly a b c d) (Icc 0 1) t +
        clampedBeamOp3 φ t) (Icc 0 1) := fun t ht ↦ by
  obtain ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ := hsol
  have h3 := eqOn_clampedBeamOp3_of_contDiffOn hu_cd ht
  dsimp only at h3 ⊢
  rwa [hu0, hu1, hud0, hud1, clampedBeamOp3_congr_Icc hu4 t] at h3

end BVPEquivalence

/-! ### 5. Polynomial, Trigonometric, and Boundary-Necessity Witnesses -/

section Witnesses

/-- Constant forcing witness for `ODE.clampedBeamOp0`:
`clampedBeamOp0 1 t = t ^ 2 * (1 - t) ^ 2 / 24` on `[0, 1]`. -/
theorem clampedBeamOp0_const_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp0 (fun _ ↦ 1) t = t ^ 2 * (1 - t) ^ 2 / 24 := by
  simpa only [clampedBeamOp0_apply, mul_one] using integral_clampedBeamGreen0_eq ht

/-- Constant forcing witness for `ODE.clampedBeamOp1`:
`clampedBeamOp1 1 t = t * (1 - t) * (1 - 2 * t) / 12` on `[0, 1]`. -/
theorem clampedBeamOp1_const_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp1 (fun _ ↦ 1) t = t * (1 - t) * (1 - 2 * t) / 12 := by
  have hEq : EqOn (clampedBeamOp0 (fun _ ↦ 1)) (fun x ↦ x ^ 2 * (1 - x) ^ 2 / 24) (Icc 0 1) :=
    fun _ hx ↦ clampedBeamOp0_const_one hx
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2 / 24)
      (t * (1 - t) * (1 - 2 * t) / 12) t :=
    hasDerivAt_poly4 0 0 (1 / 24) (-(1 / 12)) (1 / 24) t (fun _ ↦ by ring) (by ring)
  have hd_w : HasDerivWithinAt (clampedBeamOp0 (fun _ ↦ 1))
      (t * (1 - t) * (1 - 2 * t) / 12) (Icc 0 1) t :=
    hd.hasDerivWithinAt.congr_of_mem (fun x hx ↦ hEq hx) ht
  rw [← (hasDerivWithinAt_clampedBeamOp0 continuousOn_const ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht),
    hd_w.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]

/-- Constant forcing witness for `ODE.clampedBeamOp2`:
`clampedBeamOp2 1 t = (1 - 6 * t + 6 * t ^ 2) / 12` on `[0, 1]`. -/
theorem clampedBeamOp2_const_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp2 (fun _ ↦ 1) t = (1 - 6 * t + 6 * t ^ 2) / 12 := by
  have hEq : EqOn (clampedBeamOp1 (fun _ ↦ 1))
      (fun x ↦ x * (1 - x) * (1 - 2 * x) / 12) (Icc 0 1) :=
    fun _ hx ↦ clampedBeamOp1_const_one hx
  have hd : HasDerivAt (fun x : ℝ ↦ x * (1 - x) * (1 - 2 * x) / 12)
      ((1 - 6 * t + 6 * t ^ 2) / 12) t :=
    hasDerivAt_poly4 0 (1 / 12) (-(1 / 4)) (1 / 6) 0 t (fun _ ↦ by ring) (by ring)
  have hd_w : HasDerivWithinAt (clampedBeamOp1 (fun _ ↦ 1))
      ((1 - 6 * t + 6 * t ^ 2) / 12) (Icc 0 1) t :=
    hd.hasDerivWithinAt.congr_of_mem (fun x hx ↦ hEq hx) ht
  rw [← (hasDerivWithinAt_clampedBeamOp1 continuousOn_const ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht),
    hd_w.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]

/-- Constant forcing witness for `ODE.clampedBeamOp3`:
`clampedBeamOp3 1 t = t - 1 / 2` on `[0, 1]`. -/
theorem clampedBeamOp3_const_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp3 (fun _ ↦ 1) t = t - 1 / 2 := by
  have hEq : EqOn (clampedBeamOp2 (fun _ ↦ 1))
      (fun x ↦ (1 - 6 * x + 6 * x ^ 2) / 12) (Icc 0 1) :=
    fun _ hx ↦ clampedBeamOp2_const_one hx
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - 6 * x + 6 * x ^ 2) / 12) (t - 1 / 2) t :=
    hasDerivAt_poly4 (1 / 12) (-(1 / 2)) (1 / 2) 0 0 t (fun _ ↦ by ring) (by ring)
  have hd_w : HasDerivWithinAt (clampedBeamOp2 (fun _ ↦ 1)) (t - 1 / 2) (Icc 0 1) t :=
    hd.hasDerivWithinAt.congr_of_mem (fun x hx ↦ hEq hx) ht
  rw [← (hasDerivWithinAt_clampedBeamOp2 continuousOn_const ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht),
    hd_w.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]

private lemma hasDerivAt_sin_two_pi_mul (t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (2 * Real.pi * x))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) t :=
    hasDerivAt_poly4 0 (2 * Real.pi) 0 0 0 t (fun _ ↦ by ring) (by ring)
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin

private lemma hasDerivAt_cos_two_pi_mul (t : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (2 * Real.pi * x))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) t :=
    hasDerivAt_poly4 0 (2 * Real.pi) 0 0 0 t (fun _ ↦ by ring) (by ring)
  simpa only [Function.comp_def, mul_comm, mul_neg] using
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin

private lemma cos_two_pi_sol :
    let v : ℝ → ℝ := fun t ↦ (Real.cos (2 * Real.pi * t) - 1) / (16 * Real.pi ^ 4)
    IsClampedBeamBVPSol 0 0 0 0 (fun s ↦ Real.cos (2 * Real.pi * s)) v ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin v (Icc 0 1) t = -(Real.sin (2 * Real.pi * t) / (8 * Real.pi ^ 3))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        iteratedDerivWithin 2 v (Icc 0 1) t =
          -(Real.cos (2 * Real.pi * t) / (4 * Real.pi ^ 2))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        iteratedDerivWithin 3 v (Icc 0 1) t = Real.sin (2 * Real.pi * t) / (2 * Real.pi)) := by
  let v : ℝ → ℝ := fun t ↦ (Real.cos (2 * Real.pi * t) - 1) / (16 * Real.pi ^ 4)
  have hv_cd : ContDiff ℝ 4 v := by fun_prop
  have hpi := Real.pi_ne_zero
  have hv1_hat : ∀ t, HasDerivAt v (-(Real.sin (2 * Real.pi * t) / (8 * Real.pi ^ 3))) t :=
    fun t ↦ ((hasDerivAt_cos_two_pi_mul t).sub_const 1).div_const (16 * Real.pi ^ 4) |>.congr_deriv
      (by field_simp; ring)
  have hv2 : ∀ t, iteratedDeriv 2 v t = -(Real.cos (2 * Real.pi * t) / (4 * Real.pi ^ 2)) :=
    fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ (hv1_hat s).deriv]
      exact (((hasDerivAt_sin_two_pi_mul t).div_const (8 * Real.pi ^ 3)).neg |>.congr_deriv
        (by field_simp; ring)).deriv
  have hv3 : ∀ t, iteratedDeriv 3 v t = Real.sin (2 * Real.pi * t) / (2 * Real.pi) := fun t ↦ by
    rw [iteratedDeriv_succ, funext hv2]
    exact (((hasDerivAt_cos_two_pi_mul t).div_const (4 * Real.pi ^ 2)).neg |>.congr_deriv
      (by field_simp; ring)).deriv
  have hv4 : ∀ t, iteratedDeriv 4 v t = Real.cos (2 * Real.pi * t) := fun t ↦ by
    rw [iteratedDeriv_succ, funext hv3]
    exact ((hasDerivAt_sin_two_pi_mul t).div_const (2 * Real.pi) |>.congr_deriv
      (by field_simp)).deriv
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hv1_w : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin v (Icc 0 1) t = -(Real.sin (2 * Real.pi * t) / (8 * Real.pi ^ 3)) := fun t ht ↦
    (hv1_hat t).hasDerivWithinAt.derivWithin (hud t ht)
  have hv2_w : ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 v (Icc 0 1) t = -(Real.cos (2 * Real.pi * t) / (4 * Real.pi ^ 2)) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hv_cd.contDiffAt.of_le (by norm_num)) ht, hv2 t]
  have hv3_w : ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 3 v (Icc 0 1) t = Real.sin (2 * Real.pi * t) / (2 * Real.pi) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hv_cd.contDiffAt.of_le (by norm_num)) ht, hv3 t]
  have hsol : IsClampedBeamBVPSol 0 0 0 0 (fun s ↦ Real.cos (2 * Real.pi * s)) v :=
    ⟨hv_cd.contDiffOn, by simp [v], by simp [v],
      by simp [hv1_w 0 (left_mem_Icc.mpr zero_le_one)],
      by simp [hv1_w 1 (right_mem_Icc.mpr zero_le_one)],
      fun t ht ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv hud hv_cd.contDiffAt ht, hv4 t]⟩
  exact ⟨hsol, hv1_w, hv2_w, hv3_w⟩

/-- Trigonometric witness for `ODE.clampedBeamOp0`:
`clampedBeamOp0 (cos (2 * π ·)) t = (cos (2 * π * t) - 1) / (16 * π ^ 4)` on `[0, 1]`. -/
theorem clampedBeamOp0_cos_two_pi {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp0 (fun s ↦ Real.cos (2 * Real.pi * s)) t =
      (Real.cos (2 * Real.pi * t) - 1) / (16 * Real.pi ^ 4) := by
  obtain ⟨hsol, _, _, _⟩ := cos_two_pi_sol
  have hEq := (isClampedBeamBVPSol_iff_eqOn (by fun_prop)).mp hsol ht
  simpa [clampedBeamBoundaryPoly] using hEq.symm

/-- Trigonometric witness for `ODE.clampedBeamOp1`:
`clampedBeamOp1 (cos (2 * π ·)) t = -(sin (2 * π * t) / (8 * π ^ 3))` on `[0, 1]`. -/
theorem clampedBeamOp1_cos_two_pi {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp1 (fun s ↦ Real.cos (2 * Real.pi * s)) t =
      -(Real.sin (2 * Real.pi * t) / (8 * Real.pi ^ 3)) := by
  obtain ⟨hsol, hv1, _, _⟩ := cos_two_pi_sol
  have h1 := eqOn_deriv_of_isClampedBeamBVPSol hsol ht
  dsimp only at h1
  rw [hv1 t ht, derivWithin_clampedBeamBoundaryPoly _ _ _ _ ht] at h1
  linarith

/-- Trigonometric witness for `ODE.clampedBeamOp2`:
`clampedBeamOp2 (cos (2 * π ·)) t = -(cos (2 * π * t) / (4 * π ^ 2))` on `[0, 1]`. -/
theorem clampedBeamOp2_cos_two_pi {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp2 (fun s ↦ Real.cos (2 * Real.pi * s)) t =
      -(Real.cos (2 * Real.pi * t) / (4 * Real.pi ^ 2)) := by
  obtain ⟨hsol, _, hv2, _⟩ := cos_two_pi_sol
  have h2 := eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol hsol ht
  dsimp only at h2
  rw [hv2 t ht, iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ ht] at h2
  linarith

/-- Trigonometric witness for `ODE.clampedBeamOp3`:
`clampedBeamOp3 (cos (2 * π ·)) t = sin (2 * π * t) / (2 * π)` on `[0, 1]`. -/
theorem clampedBeamOp3_cos_two_pi {t : ℝ} (ht : t ∈ Icc 0 1) :
    clampedBeamOp3 (fun s ↦ Real.cos (2 * Real.pi * s)) t =
      Real.sin (2 * Real.pi * t) / (2 * Real.pi) := by
  obtain ⟨hsol, _, _, hv3⟩ := cos_two_pi_sol
  have h3 := eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol hsol ht
  dsimp only at h3
  rw [hv3 t ht, iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _ ht] at h3
  linarith

/-- Negative boundary-condition witness: `u(t) = t * (1 - t)` satisfies `u ∈ C⁴([0, 1])`,
`u⁽⁴⁾ = 0` on `[0, 1]`, and `u(0) = u(1) = 0`, yet `u(1 / 2) ≠ 0` because
`u'(0) = 1 ≠ 0` and `u'(1) = -1 ≠ 0` (matching the Hermite cubic for `(0, 0, 1, -1)`). -/
theorem clampedBeamBVP_quad_boundary_necessity :
    let u : ℝ → ℝ := fun t ↦ t * (1 - t)
    ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      EqOn (iteratedDerivWithin 4 u (Icc 0 1)) 0 (Icc 0 1) ∧
      derivWithin u (Icc 0 1) 0 = 1 ∧ derivWithin u (Icc 0 1) 1 = -1 ∧
      EqOn u (clampedBeamBoundaryPoly 0 0 1 (-1)) (Icc 0 1) ∧
      u (1 / 2) ≠ clampedBeamOp0 0 (1 / 2) ∧ ¬ IsClampedBeamBVPSol 0 0 0 0 0 u := by
  let u : ℝ → ℝ := fun t ↦ t * (1 - t)
  have hu_cd : ContDiff ℝ 4 u := by fun_prop
  have hu1_hat : ∀ t, HasDerivAt u (1 - 2 * t) t := fun t ↦
    hasDerivAt_poly4 0 1 (-1) 0 0 t (fun _ ↦ by dsimp only [u]; ring) (by ring)
  have hu2 : ∀ t, iteratedDeriv 2 u t = -2 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ (hu1_hat s).deriv]
    exact (hasDerivAt_poly4 1 (-2) 0 0 0 t (fun _ ↦ by ring) (by ring)).deriv
  have hu4 : ∀ t, iteratedDeriv 4 u t = 0 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext hu2,
      show (deriv fun _ : ℝ ↦ (-2 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
      deriv_const]
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hu1_w : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t = 1 - 2 * t := fun t ht ↦
    (hu1_hat t).hasDerivWithinAt.derivWithin (hud t ht)
  refine ⟨hu_cd.contDiffOn, by norm_num [u], by norm_num [u],
    fun t ht ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv hud hu_cd.contDiffAt ht, hu4 t]; rfl,
    by rw [hu1_w 0 (left_mem_Icc.mpr zero_le_one)]; norm_num,
    by rw [hu1_w 1 (right_mem_Icc.mpr zero_le_one)]; norm_num,
    fun t _ ↦ by dsimp only [u]; rw [clampedBeamBoundaryPoly_def]; ring,
    by norm_num [u], fun hsol ↦ ?_⟩
  have h10 := (isClampedBeamBVPSol_iff 0 0 0 0 0 u).mp hsol |>.2.2.2.1
  linarith [hu1_w 0 (left_mem_Icc.mpr zero_le_one)]

end Witnesses

end ODE
