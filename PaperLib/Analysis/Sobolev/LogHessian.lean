module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# One-Dimensional Cieślak--Fuest--Hajduk--Sierżęga Logarithmic Hessian Inequality

This module establishes the one-dimensional Cieślak--Fuest--Hajduk--Sierżęga (CFHS) logarithmic
Hessian identity and inequality for positive functions `ψ` satisfying homogeneous Neumann boundary
conditions on a bounded interval `(a, b)`, both in the classical `C²([a, b])` setting and in the
Sobolev space `W^{2,2}(a, b)`, together with the companion `L²` gradient interpolation bound and
nontrivial positive and sharpness witnesses on `(0, 1)`.

## Main declarations

* `MeasureTheory.logHessian_algebraic_identity`, `MeasureTheory.logHessian_flux_deriv_eq`:
  pointwise algebraic identity relating `(√ψ)''^2`, `ψ (log ψ)'^4`, `ψ (log ψ)''^2`, and the
  derivative of the boundary flux `ψ (log ψ)'^3`.
* `MeasureTheory.iteratedDeriv_two_sqrt_of_contDiffAt`,
  `MeasureTheory.iteratedDeriv_two_log_of_contDiffAt`,
  `MeasureTheory.hasDerivAt_mul_deriv_log_cube`,
  `MeasureTheory.iteratedDerivWithin_two_sqrt_Icc`,
  `MeasureTheory.iteratedDerivWithin_two_log_Icc`,
  `MeasureTheory.hasDerivWithinAt_mul_derivWithin_log_cube`:
  pointwise differential formulas on open neighborhoods and closed intervals.
* `MeasureTheory.logHessian_identity_within_Icc`, `MeasureTheory.logHessian_identity_Icc`,
  `MeasureTheory.logHessian_sharp_ineq_Icc`, `MeasureTheory.logHessian_cfhs_ineq_Icc`,
  `MeasureTheory.sq_integral_deriv_sqrt_sq_le_Icc`: classical `C²([a, b])` CFHS identity,
  sharp `1 / 4` inequality, `13 / 8` CFHS inequality, and `L²` gradient bound under Neumann
  boundary conditions.
* `MeasureTheory.logHessian_identity_of_open`, `MeasureTheory.logHessian_sharp_ineq_of_open`,
  `MeasureTheory.logHessian_cfhs_ineq_of_open`,
  `MeasureTheory.sq_integral_deriv_sqrt_sq_le_of_open`:
  convenience corollaries on an open set `s ⊇ [a, b]`.
* `TauCeti.Wkp.exists_two_sqrt_of_wkp`, `TauCeti.Wkp.exists_two_log_of_wkp`: `W^{2,2}(a, b)`
  closure under `√·` and `log` for positive Sobolev functions.
* `TauCeti.Wkp.logHessian_identity_wkp`, `TauCeti.Wkp.logHessian_sharp_ineq_wkp`,
  `TauCeti.Wkp.logHessian_cfhs_ineq_wkp`, `TauCeti.Wkp.sq_integral_gradient_sqrt_le_wkp`:
  Sobolev `W^{2,2}(a, b)` CFHS identity, inequalities, and gradient bound.
* `MeasureTheory.logHessian_cos_witness`, `TauCeti.Wkp.exists_two_cos_Ioo_logHessian_witness`,
  `MeasureTheory.logHessian_exp_counterexample`: nontrivial positive witness `2 + cos (π x)` and
  Neumann boundary-condition sharpness counterexample `exp x` on `(0, 1)`.

## References

* Piotr Michał Bies, Tomasz Cieślak, *Global-in-time regular unique solutions with positive
  temperature to the 1d thermoelasticity*, arXiv:2303.12522 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace MeasureTheory

open TauCeti

/-! ### Section 1: Pointwise Algebraic Identity and Differential Formulas -/

section Pointwise

/-- **Pointwise algebraic CFHS identity.** For `y > 0` and any `y₁, y₂ : ℝ`, setting
`φ₁ = y₁ / y`, `φ₂ = y₂ / y - φ₁ ^ 2`, `w₂ = y₂ / (2 * √y) - y₁ ^ 2 / (4 * y * √y)`, and
`d_flux = 3 * y₂ * φ₁ ^ 2 - 2 * y * φ₁ ^ 4`, one has
`w₂ ^ 2 + (1 / 48) * y * φ₁ ^ 4 = (1 / 4) * y * φ₂ ^ 2 + (1 / 12) * d_flux`. -/
theorem logHessian_algebraic_identity {y : ℝ} (hy : 0 < y) (y₁ y₂ : ℝ) :
    (y₂ / (2 * Real.sqrt y) - y₁ ^ 2 / (4 * y * Real.sqrt y)) ^ 2 +
      (1 / 48 : ℝ) * y * (y₁ / y) ^ 4 =
    (1 / 4 : ℝ) * y * (y₂ / y - (y₁ / y) ^ 2) ^ 2 +
      (1 / 12 : ℝ) * (3 * y₂ * (y₁ / y) ^ 2 - 2 * y * (y₁ / y) ^ 4) := by
  have hy0 : y ≠ 0 := hy.ne'
  have hs0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hs2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  field_simp
  rw [show Real.sqrt y ^ 2 = y from hs2]
  ring

/-- Algebraic rewrite of the derivative of `y * (y₁ / y) ^ 3` in terms of `(y, y₁, y₂)`. -/
theorem logHessian_flux_deriv_eq {y : ℝ} (hy : y ≠ 0) (y₁ y₂ : ℝ) :
    y₁ * (y₁ / y) ^ 3 + 3 * y * (y₁ / y) ^ 2 * (y₂ / y - (y₁ / y) ^ 2) =
      3 * y₂ * (y₁ / y) ^ 2 - 2 * y * (y₁ / y) ^ 4 := by
  field_simp
  ring

/-- Second derivative of `t ↦ √(ψ t)` at a point `x` where `ψ` is `C²` and positive. -/
theorem iteratedDeriv_two_sqrt_of_contDiffAt {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hpos : 0 < ψ x) :
    iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x =
      iteratedDeriv 2 ψ x / (2 * Real.sqrt (ψ x)) -
        deriv ψ x ^ 2 / (4 * ψ x * Real.sqrt (ψ x)) := by
  have hev_diff : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 ψ t := hψ.eventually (by simp)
  have hev_pos : ∀ᶠ t in 𝓝 x, 0 < ψ t := hψ.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
  have hderiv_ev : deriv (fun t ↦ Real.sqrt (ψ t)) =ᶠ[𝓝 x]
      fun t ↦ deriv ψ t / (2 * Real.sqrt (ψ t)) := by
    filter_upwards [hev_diff, hev_pos] with t ht htp
    exact deriv_sqrt (ht.differentiableAt (by norm_num)) htp.ne'
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hψ'_diff : DifferentiableAt ℝ (deriv ψ) x :=
    (hψ.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (ψ t)) (deriv ψ x / Real.sqrt (ψ x)) x := by
    have h1 := (hψ_diff.hasDerivAt.sqrt hpos.ne').const_mul 2
    convert h1 using 1
    field_simp
  have hq : HasDerivAt (fun t ↦ deriv ψ t / (2 * Real.sqrt (ψ t)))
      ((deriv (deriv ψ) x * (2 * Real.sqrt (ψ x)) -
        deriv ψ x * (deriv ψ x / Real.sqrt (ψ x))) / (2 * Real.sqrt (ψ x)) ^ 2) x :=
    hψ'_diff.hasDerivAt.div hden (mul_pos two_pos (Real.sqrt_pos.mpr hpos)).ne'
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hq.deriv,
    ← iteratedDeriv_one (f := ψ), ← iteratedDeriv_succ]
  have hs0 : Real.sqrt (ψ x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : Real.sqrt (ψ x) ^ 2 = ψ x := Real.sq_sqrt hpos.le
  field_simp
  rw [hs2]
  ring

/-- Second derivative of `t ↦ log (ψ t)` at a point `x` where `ψ` is `C²` and positive. -/
theorem iteratedDeriv_two_log_of_contDiffAt {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hpos : 0 < ψ x) :
    iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x =
      iteratedDeriv 2 ψ x / ψ x - (deriv ψ x / ψ x) ^ 2 := by
  have hev_diff : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 ψ t := hψ.eventually (by simp)
  have hev_pos : ∀ᶠ t in 𝓝 x, 0 < ψ t := hψ.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
  have hderiv_ev : deriv (fun t ↦ Real.log (ψ t)) =ᶠ[𝓝 x] fun t ↦ deriv ψ t / ψ t := by
    filter_upwards [hev_diff, hev_pos] with t ht htp
    exact deriv.log (ht.differentiableAt (by norm_num)) htp.ne'
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hψ'_diff : DifferentiableAt ℝ (deriv ψ) x :=
    (hψ.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hq : HasDerivAt (fun t ↦ deriv ψ t / ψ t)
      ((deriv (deriv ψ) x * ψ x - deriv ψ x * deriv ψ x) / ψ x ^ 2) x :=
    hψ'_diff.hasDerivAt.div hψ_diff.hasDerivAt hpos.ne'
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hq.deriv,
    ← iteratedDeriv_one (f := ψ), ← iteratedDeriv_succ]
  have h0 : ψ x ≠ 0 := hpos.ne'
  field_simp

/-- Pointwise derivative of the flux `t ↦ ψ t * deriv (fun s ↦ log (ψ s)) t ^ 3` at a `C²`
positive point `x`. -/
theorem hasDerivAt_mul_deriv_log_cube {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hpos : 0 < ψ x) :
    HasDerivAt (fun t ↦ ψ t * deriv (fun s ↦ Real.log (ψ s)) t ^ 3)
      (3 * iteratedDeriv 2 ψ x * deriv (fun s ↦ Real.log (ψ s)) x ^ 2 -
        2 * ψ x * deriv (fun s ↦ Real.log (ψ s)) x ^ 4) x := by
  have hlog : ContDiffAt ℝ 2 (fun t ↦ Real.log (ψ t)) x := hψ.log hpos.ne'
  have hφ₁_diff : DifferentiableAt ℝ (deriv fun s ↦ Real.log (ψ s)) x :=
    (hlog.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hd1 : deriv (fun s ↦ Real.log (ψ s)) x = deriv ψ x / ψ x :=
    deriv.log hψ_diff hpos.ne'
  have hd2 : deriv (deriv fun s ↦ Real.log (ψ s)) x =
      iteratedDeriv 2 ψ x / ψ x - (deriv ψ x / ψ x) ^ 2 := by
    rw [← iteratedDeriv_one (f := fun s ↦ Real.log (ψ s)), ← iteratedDeriv_succ]
    exact iteratedDeriv_two_log_of_contDiffAt hψ hpos
  exact (hψ_diff.hasDerivAt.fun_mul (hφ₁_diff.hasDerivAt.fun_pow 3)).congr_deriv (by
    simp only [Nat.add_one_sub_one, hd1, hd2]
    rw [← logHessian_flux_deriv_eq hpos.ne' (deriv ψ x) (iteratedDeriv 2 ψ x)]
    ring)

private lemma hasDerivWithinAt_derivWithin_Icc {a b x : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (derivWithin f (Icc a b)) (iteratedDerivWithin 2 f (Icc a b) x)
      (Icc a b) x := by
  have hdiff1 : DifferentiableWithinAt ℝ (iteratedDerivWithin 1 f (Icc a b)) (Icc a b) x :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) < 2)
      (uniqueDiffOn_Icc hab) x hx
  rw [iteratedDerivWithin_one] at hdiff1
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact hdiff1.hasDerivWithinAt

/-- Second derivative within `[a, b]` of `t ↦ √(ψ t)` for `ψ ∈ C²([a, b])` positive on
`[a, b]`. -/
theorem iteratedDerivWithin_two_sqrt_Icc {a b x : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < ψ t) (hx : x ∈ Icc a b) :
    iteratedDerivWithin 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b) x =
      iteratedDerivWithin 2 ψ (Icc a b) x / (2 * Real.sqrt (ψ x)) -
        derivWithin ψ (Icc a b) x ^ 2 / (4 * ψ x * Real.sqrt (ψ x)) := by
  have hu := uniqueDiffOn_Icc hab
  have hψ_diff : DifferentiableOn ℝ ψ (Icc a b) := hψ.differentiableOn (by norm_num)
  have hsqrt_eq : EqOn (derivWithin (fun t ↦ Real.sqrt (ψ t)) (Icc a b))
      (fun t ↦ derivWithin ψ (Icc a b) t / (2 * Real.sqrt (ψ t))) (Icc a b) := fun t ht ↦
    derivWithin_sqrt (hψ_diff t ht) (hpos t ht).ne' (hu t ht)
  have hψ1 := hasDerivWithinAt_derivWithin_Icc hab hψ hx
  have hden : HasDerivWithinAt (fun t ↦ 2 * Real.sqrt (ψ t))
      (derivWithin ψ (Icc a b) x / Real.sqrt (ψ x)) (Icc a b) x := by
    have h1 := ((hψ_diff x hx).hasDerivWithinAt.sqrt (hpos x hx).ne').const_mul 2
    convert h1 using 1
    field_simp
  have hq : HasDerivWithinAt (fun t ↦ derivWithin ψ (Icc a b) t / (2 * Real.sqrt (ψ t)))
      ((iteratedDerivWithin 2 ψ (Icc a b) x * (2 * Real.sqrt (ψ x)) -
        derivWithin ψ (Icc a b) x * (derivWithin ψ (Icc a b) x / Real.sqrt (ψ x))) /
        (2 * Real.sqrt (ψ x)) ^ 2) (Icc a b) x :=
    hψ1.div hden (mul_pos two_pos (Real.sqrt_pos.mpr (hpos x hx))).ne'
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr hsqrt_eq (hsqrt_eq hx), hq.derivWithin (hu x hx)]
  have hs0 : Real.sqrt (ψ x) ≠ 0 := (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hs2 : Real.sqrt (ψ x) ^ 2 = ψ x := Real.sq_sqrt (hpos x hx).le
  have hy0 : ψ x ≠ 0 := (hpos x hx).ne'
  field_simp
  rw [hs2]
  ring

/-- Second derivative within `[a, b]` of `t ↦ log (ψ t)` for `ψ ∈ C²([a, b])` positive on
`[a, b]`. -/
theorem iteratedDerivWithin_two_log_Icc {a b x : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < ψ t) (hx : x ∈ Icc a b) :
    iteratedDerivWithin 2 (fun t ↦ Real.log (ψ t)) (Icc a b) x =
      iteratedDerivWithin 2 ψ (Icc a b) x / ψ x -
        (derivWithin ψ (Icc a b) x / ψ x) ^ 2 := by
  have hu := uniqueDiffOn_Icc hab
  have hψ_diff : DifferentiableOn ℝ ψ (Icc a b) := hψ.differentiableOn (by norm_num)
  have hlog_eq : EqOn (derivWithin (fun t ↦ Real.log (ψ t)) (Icc a b))
      (fun t ↦ derivWithin ψ (Icc a b) t / ψ t) (Icc a b) := fun t ht ↦
    derivWithin.log (hψ_diff t ht) (hpos t ht).ne' (hu t ht)
  have hψ1 := hasDerivWithinAt_derivWithin_Icc hab hψ hx
  have hq : HasDerivWithinAt (fun t ↦ derivWithin ψ (Icc a b) t / ψ t)
      ((iteratedDerivWithin 2 ψ (Icc a b) x * ψ x -
        derivWithin ψ (Icc a b) x * derivWithin ψ (Icc a b) x) / ψ x ^ 2) (Icc a b) x :=
    hψ1.div (hψ_diff x hx).hasDerivWithinAt (hpos x hx).ne'
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr hlog_eq (hlog_eq hx), hq.derivWithin (hu x hx)]
  have hy0 : ψ x ≠ 0 := (hpos x hx).ne'
  field_simp

/-- Pointwise derivative within `[a, b]` of the flux
`t ↦ ψ t * derivWithin (fun s ↦ log (ψ s)) (Icc a b) t ^ 3` for `ψ ∈ C²([a, b])` positive on
`[a, b]`. -/
theorem hasDerivWithinAt_mul_derivWithin_log_cube {a b x : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < ψ t) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t ↦ ψ t * derivWithin (fun s ↦ Real.log (ψ s)) (Icc a b) t ^ 3)
      (3 * iteratedDerivWithin 2 ψ (Icc a b) x *
          derivWithin (fun s ↦ Real.log (ψ s)) (Icc a b) x ^ 2 -
        2 * ψ x * derivWithin (fun s ↦ Real.log (ψ s)) (Icc a b) x ^ 4) (Icc a b) x := by
  have hu := uniqueDiffOn_Icc hab
  have hψ_diff : DifferentiableOn ℝ ψ (Icc a b) := hψ.differentiableOn (by norm_num)
  have hlog : ContDiffOn ℝ 2 (fun t ↦ Real.log (ψ t)) (Icc a b) :=
    hψ.log fun t ht ↦ (hpos t ht).ne'
  have hφ₁ := hasDerivWithinAt_derivWithin_Icc hab hlog hx
  have hd1 : derivWithin (fun s ↦ Real.log (ψ s)) (Icc a b) x =
      derivWithin ψ (Icc a b) x / ψ x :=
    derivWithin.log (hψ_diff x hx) (hpos x hx).ne' (hu x hx)
  have hd2 := iteratedDerivWithin_two_log_Icc hab hψ hpos hx
  exact ((hψ_diff x hx).hasDerivWithinAt.fun_mul (hφ₁.fun_pow 3)).congr_deriv (by
    simp only [Nat.add_one_sub_one, hd1, hd2]
    rw [← logHessian_flux_deriv_eq (hpos x hx).ne'
      (derivWithin ψ (Icc a b) x) (iteratedDerivWithin 2 ψ (Icc a b) x)]
    ring)

end Pointwise

/-! ### Section 2: Classical `C²([a, b])` Theorem with Neumann Boundary Conditions -/

section Classical

private lemma derivWithin_Icc_eq_deriv {a b x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Ioo a b) :
    derivWithin f (Icc a b) x = deriv f x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {a b x : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Ioo a b) :
    iteratedDerivWithin 2 f (Icc a b) x = iteratedDeriv 2 f x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hf x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2))
    (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ioo a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne b] with x hxb hxI
  rw [uIoc_of_le hab] at hxI
  exact hfg ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩

/-- **Exact `C²([a, b])` CFHS logarithmic Hessian identity (within-interval derivatives).**
For `a < b`, `ψ ∈ C²([a, b])` strictly positive on `[a, b]` with homogeneous Neumann boundary
conditions `derivWithin ψ (Icc a b) a = 0` and `derivWithin ψ (Icc a b) b = 0`:
`∫ (√ψ)''^2 + (1/48) ∫ ψ (log ψ)'^4 = (1/4) ∫ ψ (log ψ)''^2`. -/
theorem logHessian_identity_within_Icc {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < ψ x)
    (ha : derivWithin ψ (Icc a b) a = 0) (hb : derivWithin ψ (Icc a b) b = 0) :
    (∫ x in a..b, iteratedDerivWithin 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b) x ^ 2) +
      (1 / 48 : ℝ) *
        ∫ x in a..b, ψ x * derivWithin (fun t ↦ Real.log (ψ t)) (Icc a b) x ^ 4 =
      (1 / 4 : ℝ) *
        ∫ x in a..b, ψ x * iteratedDerivWithin 2 (fun t ↦ Real.log (ψ t)) (Icc a b) x ^ 2 := by
  have hu := uniqueDiffOn_Icc hab
  have hsqrt : ContDiffOn ℝ 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b) :=
    hψ.sqrt fun t ht ↦ (hpos t ht).ne'
  have hlog : ContDiffOn ℝ 2 (fun t ↦ Real.log (ψ t)) (Icc a b) :=
    hψ.log fun t ht ↦ (hpos t ht).ne'
  have hψ_cont : ContinuousOn ψ (Icc a b) := hψ.continuousOn
  have hψ₂_cont : ContinuousOn (iteratedDerivWithin 2 ψ (Icc a b)) (Icc a b) :=
    hψ.continuousOn_iteratedDerivWithin le_rfl hu
  have hw₂_cont : ContinuousOn
      (iteratedDerivWithin 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b)) (Icc a b) :=
    hsqrt.continuousOn_iteratedDerivWithin le_rfl hu
  have hφ₁_cont : ContinuousOn (derivWithin (fun t ↦ Real.log (ψ t)) (Icc a b)) (Icc a b) :=
    hlog.continuousOn_derivWithin hu (by norm_num)
  have hφ₂_cont : ContinuousOn
      (iteratedDerivWithin 2 (fun t ↦ Real.log (ψ t)) (Icc a b)) (Icc a b) :=
    hlog.continuousOn_iteratedDerivWithin le_rfl hu
  set w₂ : ℝ → ℝ := iteratedDerivWithin 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b)
  set φ₁ : ℝ → ℝ := derivWithin (fun t ↦ Real.log (ψ t)) (Icc a b)
  set φ₂ : ℝ → ℝ := iteratedDerivWithin 2 (fun t ↦ Real.log (ψ t)) (Icc a b)
  set ψ₂ : ℝ → ℝ := iteratedDerivWithin 2 ψ (Icc a b)
  set dflux : ℝ → ℝ := fun x ↦ 3 * ψ₂ x * φ₁ x ^ 2 - 2 * ψ x * φ₁ x ^ 4
  have hdflux_cont : ContinuousOn dflux (Icc a b) :=
    ((continuousOn_const.mul hψ₂_cont).mul (hφ₁_cont.pow 2)).sub
      ((continuousOn_const.mul hψ_cont).mul (hφ₁_cont.pow 4))
  have hdflux_int : IntervalIntegrable dflux volume a b :=
    hdflux_cont.intervalIntegrable_of_Icc hab.le
  have hflux_int_zero : ∫ x in a..b, dflux x = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hψ_cont.mul (hφ₁_cont.pow 3))
      (fun x hx ↦ (hasDerivWithinAt_mul_derivWithin_log_cube hab hψ hpos
        (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      hdflux_int
    have hφa : φ₁ a = 0 := by
      dsimp only [φ₁]
      rw [derivWithin.log (hψ.differentiableOn (by norm_num) a (left_mem_Icc.mpr hab.le))
        (hpos a (left_mem_Icc.mpr hab.le)).ne' (hu a (left_mem_Icc.mpr hab.le)), ha, zero_div]
    have hφb : φ₁ b = 0 := by
      dsimp only [φ₁]
      rw [derivWithin.log (hψ.differentiableOn (by norm_num) b (right_mem_Icc.mpr hab.le))
        (hpos b (right_mem_Icc.mpr hab.le)).ne' (hu b (right_mem_Icc.mpr hab.le)), hb, zero_div]
    rw [hftc]
    simp only [Pi.mul_apply, Pi.pow_apply, hφa, hφb]
    ring
  have hpt : EqOn (fun x ↦ w₂ x ^ 2 + (1 / 48 : ℝ) * (ψ x * φ₁ x ^ 4))
      (fun x ↦ (1 / 4 : ℝ) * (ψ x * φ₂ x ^ 2) + (1 / 12 : ℝ) * dflux x) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    have hφ₁x : φ₁ x = derivWithin ψ (Icc a b) x / ψ x := by
      dsimp only [φ₁]
      exact derivWithin.log (hψ.differentiableOn (by norm_num) x hx) (hpos x hx).ne' (hu x hx)
    have hφ₂x : φ₂ x = ψ₂ x / ψ x - (derivWithin ψ (Icc a b) x / ψ x) ^ 2 :=
      iteratedDerivWithin_two_log_Icc hab hψ hpos hx
    have hw₂x : w₂ x = ψ₂ x / (2 * Real.sqrt (ψ x)) -
        derivWithin ψ (Icc a b) x ^ 2 / (4 * ψ x * Real.sqrt (ψ x)) :=
      iteratedDerivWithin_two_sqrt_Icc hab hψ hpos hx
    have hid := logHessian_algebraic_identity (hpos x hx) (derivWithin ψ (Icc a b) x) (ψ₂ x)
    dsimp only [dflux]
    rw [hw₂x, hφ₁x, hφ₂x]
    simp only [mul_assoc] at hid ⊢
    rw [hid]
  have hw₂_sq_int : IntervalIntegrable (fun x ↦ w₂ x ^ 2) volume a b :=
    (hw₂_cont.pow 2).intervalIntegrable_of_Icc hab.le
  have hquart_int : IntervalIntegrable (fun x ↦ ψ x * φ₁ x ^ 4) volume a b :=
    (hψ_cont.mul (hφ₁_cont.pow 4)).intervalIntegrable_of_Icc hab.le
  have hhess_int : IntervalIntegrable (fun x ↦ ψ x * φ₂ x ^ 2) volume a b :=
    (hψ_cont.mul (hφ₂_cont.pow 2)).intervalIntegrable_of_Icc hab.le
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hpt
  rw [intervalIntegral.integral_add hw₂_sq_int (hquart_int.const_mul (1 / 48 : ℝ)),
    intervalIntegral.integral_add (hhess_int.const_mul (1 / 4 : ℝ))
      (hdflux_int.const_mul (1 / 12 : ℝ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hflux_int_zero, mul_zero, add_zero] at hint_eq
  exact hint_eq

/-- **Exact `C²([a, b])` CFHS logarithmic Hessian identity (`iteratedDeriv 2` / `deriv` form).**
Under `a < b`, `ψ ∈ C²([a, b])` positive on `[a, b]`, and Neumann boundary conditions
`derivWithin ψ (Icc a b) a = 0` and `derivWithin ψ (Icc a b) b = 0`:
`∫ (√ψ)''^2 + (1/48) ∫ ψ (log ψ)'^4 = (1/4) ∫ ψ (log ψ)''^2`. -/
theorem logHessian_identity_Icc {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < ψ x)
    (ha : derivWithin ψ (Icc a b) a = 0) (hb : derivWithin ψ (Icc a b) b = 0) :
    (∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2) +
      (1 / 48 : ℝ) * ∫ x in a..b, ψ x * deriv (fun t ↦ Real.log (ψ t)) x ^ 4 =
      (1 / 4 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
  have hsqrt : ContDiffOn ℝ 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b) :=
    hψ.sqrt fun t ht ↦ (hpos t ht).ne'
  have hlog : ContDiffOn ℝ 2 (fun t ↦ Real.log (ψ t)) (Icc a b) :=
    hψ.log fun t ht ↦ (hpos t ht).ne'
  have h1 : ∫ x in a..b, iteratedDerivWithin 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b) x ^ 2 =
      ∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 :=
    intervalIntegral_congr_Ioo hab.le fun x hx ↦ by
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hsqrt hx]
  have h2 : ∫ x in a..b, ψ x * derivWithin (fun t ↦ Real.log (ψ t)) (Icc a b) x ^ 4 =
      ∫ x in a..b, ψ x * deriv (fun t ↦ Real.log (ψ t)) x ^ 4 :=
    intervalIntegral_congr_Ioo hab.le fun x hx ↦ by
      rw [derivWithin_Icc_eq_deriv hx]
  have h3 : ∫ x in a..b, ψ x * iteratedDerivWithin 2 (fun t ↦ Real.log (ψ t)) (Icc a b) x ^ 2 =
      ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 :=
    intervalIntegral_congr_Ioo hab.le fun x hx ↦ by
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hlog hx]
  rw [← h1, ← h2, ← h3]
  exact logHessian_identity_within_Icc hab hψ hpos ha hb

/-- **Sharp `1 / 4` logarithmic Hessian inequality for `C²([a, b])` functions (Neumann BC).** -/
theorem logHessian_sharp_ineq_Icc {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < ψ x)
    (ha : derivWithin ψ (Icc a b) a = 0) (hb : derivWithin ψ (Icc a b) b = 0) :
    ∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 ≤
      (1 / 4 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
  have hid := logHessian_identity_Icc hab hψ hpos ha hb
  have hnn : 0 ≤ ∫ x in a..b, ψ x * deriv (fun t ↦ Real.log (ψ t)) x ^ 4 :=
    intervalIntegral.integral_nonneg hab.le fun x hx ↦
      mul_nonneg (hpos x hx).le (pow_nonneg (sq_nonneg _) 2 |>.trans_eq (by ring))
  linarith

/-- **`13 / 8` CFHS logarithmic Hessian inequality for `C²([a, b])` functions (Neumann BC).** -/
theorem logHessian_cfhs_ineq_Icc {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < ψ x)
    (ha : derivWithin ψ (Icc a b) a = 0) (hb : derivWithin ψ (Icc a b) b = 0) :
    ∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 ≤
      (13 / 8 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
  have hsharp := logHessian_sharp_ineq_Icc hab hψ hpos ha hb
  have hnn : 0 ≤ ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x hx ↦ mul_nonneg (hpos x hx).le (sq_nonneg _)
  linarith

/-- **Companion `L²` gradient bound for `w = √ψ` (`C²([a, b])`, Neumann BC):**
`(∫ x in a..b, deriv (√ψ) x ^ 2) ^ 2 ≤ (∫ x in a..b, ψ x) * ∫ x in a..b, (√ψ)'' x ^ 2`. -/
theorem sq_integral_deriv_sqrt_sq_le_Icc {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < ψ x)
    (ha : derivWithin ψ (Icc a b) a = 0) (hb : derivWithin ψ (Icc a b) b = 0) :
    (∫ x in a..b, deriv (fun t ↦ Real.sqrt (ψ t)) x ^ 2) ^ 2 ≤
      (∫ x in a..b, ψ x) *
        ∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 := by
  have hu := uniqueDiffOn_Icc hab
  have hsqrt : ContDiffOn ℝ 2 (fun t ↦ Real.sqrt (ψ t)) (Icc a b) :=
    hψ.sqrt fun t ht ↦ (hpos t ht).ne'
  set w : ℝ → ℝ := fun t ↦ Real.sqrt (ψ t)
  set w₁ : ℝ → ℝ := derivWithin w (Icc a b)
  set w₂ : ℝ → ℝ := iteratedDerivWithin 2 w (Icc a b)
  have hw_cont : ContinuousOn w (Icc a b) := hsqrt.continuousOn
  have hw₁_cont : ContinuousOn w₁ (Icc a b) := hsqrt.continuousOn_derivWithin hu (by norm_num)
  have hw₂_cont : ContinuousOn w₂ (Icc a b) := hsqrt.continuousOn_iteratedDerivWithin le_rfl hu
  have hw_der : ∀ x ∈ [[a, b]], HasDerivWithinAt w (w₁ x) [[a, b]] x := fun x hx ↦ by
    rw [uIcc_of_le hab.le] at hx ⊢
    exact (hsqrt.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hw₁_der : ∀ x ∈ [[a, b]], HasDerivWithinAt w₁ (w₂ x) [[a, b]] x := fun x hx ↦ by
    rw [uIcc_of_le hab.le] at hx ⊢
    exact hasDerivWithinAt_derivWithin_Icc hab hsqrt hx
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hw_der hw₁_der (hw₁_cont.intervalIntegrable_of_Icc hab.le)
    (hw₂_cont.intervalIntegrable_of_Icc hab.le)
  have hwa : w₁ a = 0 := by
    rw [show w₁ a = derivWithin ψ (Icc a b) a / (2 * Real.sqrt (ψ a)) from
      derivWithin_sqrt (hψ.differentiableOn (by norm_num) a (left_mem_Icc.mpr hab.le))
        (hpos a (left_mem_Icc.mpr hab.le)).ne' (hu a (left_mem_Icc.mpr hab.le)), ha, zero_div]
  have hwb : w₁ b = 0 := by
    rw [show w₁ b = derivWithin ψ (Icc a b) b / (2 * Real.sqrt (ψ b)) from
      derivWithin_sqrt (hψ.differentiableOn (by norm_num) b (right_mem_Icc.mpr hab.le))
        (hpos b (right_mem_Icc.mpr hab.le)).ne' (hu b (right_mem_Icc.mpr hab.le)), hb, zero_div]
  have hibp_eq : ∫ x in a..b, w₁ x ^ 2 = -∫ x in a..b, w x * w₂ x := by
    have hmul : (fun x ↦ w₁ x * w₁ x) = fun x ↦ w₁ x ^ 2 := by ext x; ring
    rw [hibp, hwa, hwb, hmul]
    ring
  have hw_memLp : MemLp w 2 (volume.restrict (Ioo a b)) :=
    hw_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hw₂_memLp : MemLp w₂ 2 (volume.restrict (Ioo a b)) :=
    hw₂_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hw_memLp hw₂_memLp
  have h_eq1 : ∫ x in a..b, deriv w x ^ 2 = ∫ x in a..b, w₁ x ^ 2 :=
    (intervalIntegral_congr_Ioo hab.le fun x hx ↦ by
      dsimp only [w₁]; rw [derivWithin_Icc_eq_deriv hx]).symm
  have h_eq2 : ∫ x in a..b, w x * w₂ x = ∫ x in Ioo a b, w x * w₂ x := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have h_eq3 : ∫ x in a..b, ψ x = ∫ x in Ioo a b, w x ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    exact (Real.sq_sqrt (hpos x (Ioo_subset_Icc_self hx)).le).symm
  have h_eq4 : ∫ x in a..b, iteratedDeriv 2 w x ^ 2 = ∫ x in Ioo a b, w₂ x ^ 2 := by
    have h4 : ∫ x in a..b, w₂ x ^ 2 = ∫ x in a..b, iteratedDeriv 2 w x ^ 2 :=
      intervalIntegral_congr_Ioo hab.le fun x hx ↦ by
        dsimp only [w₂]; rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hsqrt hx]
    rw [← h4, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  rw [h_eq1, hibp_eq, neg_sq, h_eq2, h_eq3, h_eq4]
  exact hcs

private lemma derivWithin_Icc_endpoints_of_open {a b : ℝ} (hab : a < b) {s : Set ℝ}
    (hs : IsOpen s) (hsub : Icc a b ⊆ s) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ s)
    (ha : deriv ψ a = 0) (hb : deriv ψ b = 0) :
    derivWithin ψ (Icc a b) a = 0 ∧ derivWithin ψ (Icc a b) b = 0 := by
  have hu := uniqueDiffOn_Icc hab
  have ha_diff : DifferentiableAt ℝ ψ a :=
    ((hψ a (hsub (left_mem_Icc.mpr hab.le))).contDiffAt
      (hs.mem_nhds (hsub (left_mem_Icc.mpr hab.le)))).differentiableAt (by norm_num)
  have hb_diff : DifferentiableAt ℝ ψ b :=
    ((hψ b (hsub (right_mem_Icc.mpr hab.le))).contDiffAt
      (hs.mem_nhds (hsub (right_mem_Icc.mpr hab.le)))).differentiableAt (by norm_num)
  exact ⟨(ha_diff.hasDerivAt.hasDerivWithinAt.derivWithin
      (hu a (left_mem_Icc.mpr hab.le))).trans ha,
    (hb_diff.hasDerivAt.hasDerivWithinAt.derivWithin
      (hu b (right_mem_Icc.mpr hab.le))).trans hb⟩

/-- **Open-neighborhood `C²` CFHS logarithmic Hessian identity.** Convenience corollary when `ψ` is
`C²` on an open set `s ⊇ [a, b]` with `deriv ψ a = 0` and `deriv ψ b = 0`. -/
theorem logHessian_identity_of_open {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : IsOpen s)
    (hsub : Icc a b ⊆ s) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ s)
    (hpos : ∀ x ∈ Icc a b, 0 < ψ x) (ha : deriv ψ a = 0) (hb : deriv ψ b = 0) :
    (∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2) +
      (1 / 48 : ℝ) * ∫ x in a..b, ψ x * deriv (fun t ↦ Real.log (ψ t)) x ^ 4 =
      (1 / 4 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
  obtain ⟨ha', hb'⟩ := derivWithin_Icc_endpoints_of_open hab hs hsub hψ ha hb
  exact logHessian_identity_Icc hab (hψ.mono hsub) hpos ha' hb'

/-- **Open-neighborhood sharp `1 / 4` logarithmic Hessian inequality.** -/
theorem logHessian_sharp_ineq_of_open {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : IsOpen s)
    (hsub : Icc a b ⊆ s) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ s)
    (hpos : ∀ x ∈ Icc a b, 0 < ψ x) (ha : deriv ψ a = 0) (hb : deriv ψ b = 0) :
    ∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 ≤
      (1 / 4 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
  obtain ⟨ha', hb'⟩ := derivWithin_Icc_endpoints_of_open hab hs hsub hψ ha hb
  exact logHessian_sharp_ineq_Icc hab (hψ.mono hsub) hpos ha' hb'

/-- **Open-neighborhood `13 / 8` CFHS logarithmic Hessian inequality.** -/
theorem logHessian_cfhs_ineq_of_open {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : IsOpen s)
    (hsub : Icc a b ⊆ s) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ s)
    (hpos : ∀ x ∈ Icc a b, 0 < ψ x) (ha : deriv ψ a = 0) (hb : deriv ψ b = 0) :
    ∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 ≤
      (13 / 8 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
  obtain ⟨ha', hb'⟩ := derivWithin_Icc_endpoints_of_open hab hs hsub hψ ha hb
  exact logHessian_cfhs_ineq_Icc hab (hψ.mono hsub) hpos ha' hb'

/-- **Open-neighborhood `L²` gradient bound for `w = √ψ`.** -/
theorem sq_integral_deriv_sqrt_sq_le_of_open {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : IsOpen s)
    (hsub : Icc a b ⊆ s) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ s)
    (hpos : ∀ x ∈ Icc a b, 0 < ψ x) (ha : deriv ψ a = 0) (hb : deriv ψ b = 0) :
    (∫ x in a..b, deriv (fun t ↦ Real.sqrt (ψ t)) x ^ 2) ^ 2 ≤
      (∫ x in a..b, ψ x) *
        ∫ x in a..b, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 := by
  obtain ⟨ha', hb'⟩ := derivWithin_Icc_endpoints_of_open hab hs hsub hψ ha hb
  exact sq_integral_deriv_sqrt_sq_le_Icc hab (hψ.mono hsub) hpos ha' hb'

end Classical

end MeasureTheory

/-! ### Section 3: Sobolev `W^{2,2}(a, b)` Theory -/

namespace TauCeti.Wkp

open TauCeti

section SobolevW22

private lemma hasWeakLineDerivOn_of_ac_of_ae_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hf_ac : AbsolutelyContinuousOnInterval f a b)
    (hf_der : ∀ᵐ t ∂volume, t ∈ Ioo a b → HasDerivAt f (f' t) t) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1 := by
  refine hf_ac.hasWeakLineDerivOn.congr_ae_deriv ?_
  change (∀ᵐ t ∂volume.restrict (Ioo a b), deriv f t = f' t)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf_der] with t ht hmem
  exact (ht hmem).deriv

private lemma memLp_two_of_continuousOn_Icc {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) :
    MemLp φ 2 (volume.restrict (Ioo a b)) :=
  hφ.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2

private lemma memLp_two_mul_continuousOn_Icc {a b : ℝ} {φ u : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hu : MemLp u 2 (volume.restrict (Ioo a b))) :
    MemLp (fun x ↦ φ x * u x) 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hmeas : AEStronglyMeasurable (fun x ↦ φ x * u x) (volume.restrict (Ioo a b)) :=
    ((hφ.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self).mul
      hu.aestronglyMeasurable
  refine (hu.const_mul M).of_le hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  calc ‖φ x * u x‖ = ‖φ x‖ * ‖u x‖ := norm_mul _ _
    _ ≤ M * ‖u x‖ := mul_le_mul_of_nonneg_right (hM x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
    _ ≤ |M| * ‖u x‖ := mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
    _ = ‖M * u x‖ := by simp only [norm_mul, Real.norm_eq_abs]

private lemma memLp_two_iteratedGradient_one {a b : ℝ}
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    MemLp (fun x ↦ Wkp.iteratedGradient 1 u x 1) 2 (volume.restrict (Ioo a b)) :=
  (Lp.memLp (W1p.gradient (Wkp.derivW1pL a b 2 u))).ae_eq (Wkp.gradient_derivW1pL_ae u)

private lemma ae_hasDerivAt_wkp_deriv_rep {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ∀ᵐ x ∂volume, x ∈ Ioo a b →
      HasDerivAt (fun t ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le t))
        (Wkp.iteratedGradient 1 ψ x 1) x := by
  have hder := W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 ψ)
  have hgrad : ∀ᵐ x ∂volume, x ∈ Ioo a b →
      (W1p.gradient (Wkp.derivW1pL a b 2 ψ) : ℝ → ℝ) x = Wkp.iteratedGradient 1 ψ x 1 :=
    (ae_restrict_iff' measurableSet_Ioo).1 (Wkp.gradient_derivW1pL_ae ψ)
  filter_upwards [hder, hgrad] with x hx1 hx2 hmem
  have hxIoc : x ∈ uIoc a b := uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem
  rw [← hx2 hmem]
  simpa only [Wkp.derivIntervalRepresentativeL_def hab ψ] using hx1 hxIoc

private lemma wkp_deriv_rep_ac {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    AbsolutelyContinuousOnInterval
      (fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)) a b := by
  have heq : (fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)) =
      fun x ↦ W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 ψ)
        (projIcc a b hab.le x) := by
    ext x
    rw [Wkp.derivIntervalRepresentativeL_def]
  rw [heq]
  exact W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 ψ)

private lemma wkp_rep_hasDerivAt {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt
      (fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le t))
      (Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)) x := by
  simpa only [projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)] using
    Wkp.hasDerivAt_intervalRepresentativeL hab ψ hx

private lemma wkp_rep_continuous {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    Continuous (fun x ↦
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)) :=
  (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)).continuous.comp continuous_projIcc

private lemma wkp_deriv_rep_continuous {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    Continuous (fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)) :=
  (Wkp.derivIntervalRepresentativeL hab ψ).continuous.comp continuous_projIcc

/-- **Closure of `W^{2,2}(a, b)` under `√·`.** Given `ψ ∈ W^{2,2}(a, b)` whose continuous
representative `F` is strictly positive on `[a, b]`, there exists `w ∈ W^{2,2}(a, b)` whose value,
first weak derivative, and second weak derivative agree almost everywhere on `(a, b)` with
`√F`, `G / (2 √F)`, and `ψ'' / (2 √F) - G ^ 2 / (4 F √F)`. -/
theorem exists_two_sqrt_of_wkp {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 w =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
          (projIcc a b hab.le x))) ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) /
          (2 * Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
            (projIcc a b hab.le x)))) ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Wkp.iteratedGradient 1 ψ x 1 /
          (2 * Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
            (projIcc a b hab.le x))) -
          Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) ^ 2 /
            (4 * W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
              (projIcc a b hab.le x) *
              Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
                (projIcc a b hab.le x)))) := by
  let f : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)
  let g : ℝ → ℝ := fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)
  let h : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 ψ x 1
  let w₀ : ℝ → ℝ := fun x ↦ Real.sqrt (f x)
  let w₁ : ℝ → ℝ := fun x ↦ g x / (2 * Real.sqrt (f x))
  let w₂ : ℝ → ℝ := fun x ↦ h x / (2 * Real.sqrt (f x)) - g x ^ 2 / (4 * f x * Real.sqrt (f x))
  have hf_pos : ∀ x, 0 < f x := fun x ↦ hpos (projIcc a b hab.le x)
  have hf_ac : AbsolutelyContinuousOnInterval f a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ a b :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt hf_ac (φ := Real.sqrt)
      fun _ ⟨t, _, hft⟩ ↦ hft ▸ Real.contDiffAt_sqrt (hf_pos t).ne'
  have hw₁_ac : AbsolutelyContinuousOnInterval w₁ a b :=
    AbsolutelyContinuousOnInterval.fun_div (wkp_deriv_rep_ac hab ψ)
      (AbsolutelyContinuousOnInterval.const_mul 2 hw₀_ac)
      fun t _ ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (hf_pos t))).ne'
  have hf_der : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := fun x hx ↦ wkp_rep_hasDerivAt hab ψ hx
  have hw₀_der : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt w₀ (w₁ x) x :=
    Eventually.of_forall fun x hx ↦ (hf_der x hx).sqrt (hf_pos x).ne'
  have hw₁_der : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt w₁ (w₂ x) x := by
    filter_upwards [ae_hasDerivAt_wkp_deriv_rep hab ψ] with x hgx hx
    have hfx := hf_der x hx
    have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (f t)) (g x / Real.sqrt (f x)) x := by
      convert (hfx.sqrt (hf_pos x).ne').const_mul 2 using 1
      field_simp
    have hq := (hgx hx).div hden (mul_pos two_pos (Real.sqrt_pos.mpr (hf_pos x))).ne'
    convert hq using 1
    have hs0 : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.mpr (hf_pos x)).ne'
    have hs2 : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt (hf_pos x).le
    have hy0 : f x ≠ 0 := (hf_pos x).ne'
    dsimp only [w₂]
    field_simp
    rw [hs2]
    ring
  have hw₀_memLp : MemLp w₀ 2 (volume.restrict (Ioo a b)) :=
    memLp_two_of_continuousOn_Icc ((wkp_rep_continuous hab ψ).sqrt.continuousOn)
  have hw₁_memLp : MemLp w₁ 2 (volume.restrict (Ioo a b)) :=
    memLp_two_of_continuousOn_Icc (((wkp_deriv_rep_continuous hab ψ).div
      (continuous_const.mul (wkp_rep_continuous hab ψ).sqrt) fun x ↦
        (mul_pos two_pos (Real.sqrt_pos.mpr (hf_pos x))).ne').continuousOn)
  have hw₂_memLp : MemLp w₂ 2 (volume.restrict (Ioo a b)) := by
    have hinv_cont : ContinuousOn (fun x ↦ (2 * Real.sqrt (f x))⁻¹) (Icc a b) :=
      ((continuous_const.mul (wkp_rep_continuous hab ψ).sqrt).inv₀ fun x ↦
        (mul_pos two_pos (Real.sqrt_pos.mpr (hf_pos x))).ne').continuousOn
    have hterm1 : MemLp (fun x ↦ h x / (2 * Real.sqrt (f x))) 2 (volume.restrict (Ioo a b)) := by
      have hm := memLp_two_mul_continuousOn_Icc hinv_cont (memLp_two_iteratedGradient_one ψ)
      simpa only [div_eq_mul_inv, mul_comm] using hm
    have hterm2 : MemLp (fun x ↦ g x ^ 2 / (4 * f x * Real.sqrt (f x))) 2
        (volume.restrict (Ioo a b)) :=
      memLp_two_of_continuousOn_Icc ((((wkp_deriv_rep_continuous hab ψ).pow 2).div
        ((continuous_const.mul (wkp_rep_continuous hab ψ)).mul
          (wkp_rep_continuous hab ψ).sqrt) fun x ↦
          mul_ne_zero (mul_ne_zero (by norm_num) (hf_pos x).ne')
            (Real.sqrt_pos.mpr (hf_pos x)).ne').continuousOn)
    exact hterm1.sub hterm2
  exact Wkp.exists_two_of_hasWeakLineDerivOn hw₀_memLp hw₁_memLp hw₂_memLp
    (hasWeakLineDerivOn_of_ac_of_ae_hasDerivAt hw₀_ac hw₀_der)
    (hasWeakLineDerivOn_of_ac_of_ae_hasDerivAt hw₁_ac hw₁_der)

/-- **Closure of `W^{2,2}(a, b)` under `log`.** Given `ψ ∈ W^{2,2}(a, b)` whose continuous
representative `F` is strictly positive on `[a, b]`, there exists `φ ∈ W^{2,2}(a, b)` whose value,
first weak derivative, and second weak derivative agree almost everywhere on `(a, b)` with
`log F`, `G / F`, and `ψ'' / F - (G / F) ^ 2`. -/
theorem exists_two_log_of_wkp {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x) :
    ∃ φ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 φ =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Real.log (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
          (projIcc a b hab.le x))) ∧
      (W1p.gradient (Wkp.lowerOrder 1 φ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) /
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)) ∧
      (fun x ↦ Wkp.iteratedGradient 1 φ x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Wkp.iteratedGradient 1 ψ x 1 /
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) -
          (Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) /
            W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
              (projIcc a b hab.le x)) ^ 2) := by
  let f : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)
  let g : ℝ → ℝ := fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)
  let h : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 ψ x 1
  let φ₀ : ℝ → ℝ := fun x ↦ Real.log (f x)
  let φ₁ : ℝ → ℝ := fun x ↦ g x / f x
  let φ₂ : ℝ → ℝ := fun x ↦ h x / f x - (g x / f x) ^ 2
  have hf_pos : ∀ x, 0 < f x := fun x ↦ hpos (projIcc a b hab.le x)
  have hf_ac : AbsolutelyContinuousOnInterval f a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
  have hφ₀_ac : AbsolutelyContinuousOnInterval φ₀ a b :=
    AbsolutelyContinuousOnInterval.log hf_ac fun t _ ↦ (hf_pos t).ne'
  have hφ₁_ac : AbsolutelyContinuousOnInterval φ₁ a b :=
    AbsolutelyContinuousOnInterval.div (wkp_deriv_rep_ac hab ψ) hf_ac fun t _ ↦ (hf_pos t).ne'
  have hf_der : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := fun x hx ↦ wkp_rep_hasDerivAt hab ψ hx
  have hφ₀_der : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt φ₀ (φ₁ x) x :=
    Eventually.of_forall fun x hx ↦ (hf_der x hx).log (hf_pos x).ne'
  have hφ₁_der : ∀ᵐ x ∂volume, x ∈ Ioo a b → HasDerivAt φ₁ (φ₂ x) x := by
    filter_upwards [ae_hasDerivAt_wkp_deriv_rep hab ψ] with x hgx hx
    have hfx := hf_der x hx
    have hq := (hgx hx).div hfx (hf_pos x).ne'
    convert hq using 1
    have hy0 : f x ≠ 0 := (hf_pos x).ne'
    dsimp only [g, h, φ₂]
    field_simp
  have hφ₀_memLp : MemLp φ₀ 2 (volume.restrict (Ioo a b)) :=
    memLp_two_of_continuousOn_Icc
      (((wkp_rep_continuous hab ψ).log fun x ↦ (hf_pos x).ne').continuousOn)
  have hφ₁_memLp : MemLp φ₁ 2 (volume.restrict (Ioo a b)) :=
    memLp_two_of_continuousOn_Icc
      (((wkp_deriv_rep_continuous hab ψ).div (wkp_rep_continuous hab ψ)
        fun x ↦ (hf_pos x).ne').continuousOn)
  have hφ₂_memLp : MemLp φ₂ 2 (volume.restrict (Ioo a b)) := by
    have hinv_cont : ContinuousOn (fun x ↦ (f x)⁻¹) (Icc a b) :=
      ((wkp_rep_continuous hab ψ).inv₀ fun x ↦ (hf_pos x).ne').continuousOn
    have hterm1 : MemLp (fun x ↦ h x / f x) 2 (volume.restrict (Ioo a b)) := by
      have hm := memLp_two_mul_continuousOn_Icc hinv_cont (memLp_two_iteratedGradient_one ψ)
      simpa only [div_eq_mul_inv, mul_comm] using hm
    have hterm2 : MemLp (fun x ↦ (g x / f x) ^ 2) 2 (volume.restrict (Ioo a b)) :=
      memLp_two_of_continuousOn_Icc
        ((((wkp_deriv_rep_continuous hab ψ).div (wkp_rep_continuous hab ψ)
          fun x ↦ (hf_pos x).ne').pow 2).continuousOn)
    exact hterm1.sub hterm2
  exact Wkp.exists_two_of_hasWeakLineDerivOn hφ₀_memLp hφ₁_memLp hφ₂_memLp
    (hasWeakLineDerivOn_of_ac_of_ae_hasDerivAt hφ₀_ac hφ₀_der)
    (hasWeakLineDerivOn_of_ac_of_ae_hasDerivAt hφ₁_ac hφ₁_der)

private lemma wkp_sqrt_derivs_ae {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)
    {w_wkp : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw : Wkp.value 2 w_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x)))) :
    (W1p.gradient (Wkp.lowerOrder 1 w_wkp) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) /
        (2 * Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
          (projIcc a b hab.le x)))) ∧
    (fun x ↦ Wkp.iteratedGradient 1 w_wkp x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Wkp.iteratedGradient 1 ψ x 1 /
        (2 * Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
          (projIcc a b hab.le x))) -
        Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) ^ 2 /
          (4 * W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) *
            Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
              (projIcc a b hab.le x)))) := by
  obtain ⟨w₀, hw₀, hw₁, hw₂⟩ := Wkp.exists_two_sqrt_of_wkp hab ψ hpos
  have heq : w_wkp = w₀ := Wkp.ext 2 (Lp.ext (hw.trans hw₀.symm))
  rw [heq]
  exact ⟨hw₁, hw₂⟩

private lemma wkp_log_derivs_ae {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)
    {phi_wkp : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hphi : Wkp.value 2 phi_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.log (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x)))) :
    (W1p.gradient (Wkp.lowerOrder 1 phi_wkp) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) /
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)) ∧
    (fun x ↦ Wkp.iteratedGradient 1 phi_wkp x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Wkp.iteratedGradient 1 ψ x 1 /
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) -
        (Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) /
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
            (projIcc a b hab.le x)) ^ 2) := by
  obtain ⟨φ₀, hφ₀, hφ₁, hφ₂⟩ := Wkp.exists_two_log_of_wkp hab ψ hpos
  have heq : phi_wkp = φ₀ := Wkp.ext 2 (Lp.ext (hphi.trans hφ₀.symm))
  rw [heq]
  exact ⟨hφ₁, hφ₂⟩

/-- **Exact `W^{2,2}(a, b)` CFHS logarithmic Hessian identity (Neumann BC).** -/
theorem logHessian_identity_wkp {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)
    (ha : Wkp.derivIntervalRepresentativeL hab ψ ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab ψ ⟨b, right_mem_Icc.mpr hab.le⟩ = 0)
    {w_wkp phi_wkp : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw : Wkp.value 2 w_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x))))
    (hphi : Wkp.value 2 phi_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.log (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x)))) :
    (∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2) +
      (1 / 48 : ℝ) *
        ∫ x in Ioo a b, Wkp.value 2 ψ x * (W1p.gradient (Wkp.lowerOrder 1 phi_wkp) x) ^ 4 =
      (1 / 4 : ℝ) *
        ∫ x in Ioo a b, Wkp.value 2 ψ x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 := by
  let f : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)
  let g : ℝ → ℝ := fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)
  let h : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 ψ x 1
  let w₂ : ℝ → ℝ := fun x ↦ h x / (2 * Real.sqrt (f x)) - g x ^ 2 / (4 * f x * Real.sqrt (f x))
  let φ₁ : ℝ → ℝ := fun x ↦ g x / f x
  let φ₂ : ℝ → ℝ := fun x ↦ h x / f x - (g x / f x) ^ 2
  let dflux : ℝ → ℝ := fun x ↦ 3 * h x * φ₁ x ^ 2 - 2 * f x * φ₁ x ^ 4
  have hf_pos : ∀ x, 0 < f x := fun x ↦ hpos (projIcc a b hab.le x)
  have hflux_ac : AbsolutelyContinuousOnInterval (fun x ↦ g x ^ 3 / f x ^ 2) a b := by
    have hf_ac : AbsolutelyContinuousOnInterval f a b :=
      W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
    have hg_ac : AbsolutelyContinuousOnInterval g a b := wkp_deriv_rep_ac hab ψ
    have hg2 : AbsolutelyContinuousOnInterval (fun x ↦ g x ^ 2) a b := by
      simpa only [sq] using AbsolutelyContinuousOnInterval.fun_mul hg_ac hg_ac
    have hg3 : AbsolutelyContinuousOnInterval (fun x ↦ g x ^ 3) a b := by
      simpa only [pow_succ] using AbsolutelyContinuousOnInterval.fun_mul hg2 hg_ac
    have hf2 : AbsolutelyContinuousOnInterval (fun x ↦ f x ^ 2) a b := by
      simpa only [sq] using AbsolutelyContinuousOnInterval.fun_mul hf_ac hf_ac
    exact AbsolutelyContinuousOnInterval.fun_div hg3 hf2 fun t _ ↦ pow_ne_zero 2 (hf_pos t).ne'
  have hflux_der : ∀ᵐ x ∂volume, x ∈ uIoc a b →
      HasDerivAt (fun t ↦ g t ^ 3 / f t ^ 2) (dflux x) x := by
    have hgx := W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 ψ)
    have hgrad := (ae_restrict_iff' measurableSet_Ioo).1 (Wkp.gradient_derivW1pL_ae ψ)
    filter_upwards [hgx, hgrad, volume.ae_ne b] with x hgx' hgrad' hxb hx
    rw [uIoc_of_le hab.le] at hx
    have hxIoo : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    have hfx : HasDerivAt f (g x) x := wkp_rep_hasDerivAt hab ψ hxIoo
    have hgx_d : HasDerivAt g (h x) x := by
      rw [show h x = W1p.gradient (Wkp.derivW1pL a b 2 ψ) x from (hgrad' hxIoo).symm]
      simpa only [g, Wkp.derivIntervalRepresentativeL_def hab ψ] using
        hgx' (uIoc_of_le hab.le ▸ hx)
    have hq := (hgx_d.pow 3).div (hfx.pow 2) (pow_ne_zero 2 (hf_pos x).ne')
    convert hq using 1
    have hy0 : f x ≠ 0 := (hf_pos x).ne'
    simp only [Pi.pow_apply, Nat.add_one_sub_one, dflux, φ₁]
    field_simp
    ring
  have hflux_int_zero : ∫ x in Ioo a b, dflux x = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt hflux_ac hflux_der]
    have hga : g a = 0 := by
      simpa only [g, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using ha
    have hgb : g b = 0 := by
      simpa only [g, projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)] using hb
    rw [hga, hgb]
    ring
  obtain ⟨_, hw₂_ae⟩ := wkp_sqrt_derivs_ae hab ψ hpos hw
  obtain ⟨hφ₁_ae, hφ₂_ae⟩ := wkp_log_derivs_ae hab ψ hpos hphi
  have hψ_ae : Wkp.value 2 ψ =ᵐ[volume.restrict (Ioo a b)] f := by
    rw [← Wkp.value_lowerOrder_one ψ]
    exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
  have hw₂_memLp : MemLp w₂ 2 (volume.restrict (Ioo a b)) :=
    (memLp_two_iteratedGradient_one w_wkp).ae_eq hw₂_ae
  have hφ₂_memLp : MemLp φ₂ 2 (volume.restrict (Ioo a b)) :=
    (memLp_two_iteratedGradient_one phi_wkp).ae_eq hφ₂_ae
  have hw₂_sq_int : Integrable (fun x ↦ w₂ x ^ 2) (volume.restrict (Ioo a b)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hw₂_memLp.aestronglyMeasurable).mp hw₂_memLp
  have hquart_int : Integrable (fun x ↦ f x * φ₁ x ^ 4) (volume.restrict (Ioo a b)) := by
    have hcont : Continuous (fun x ↦ f x * φ₁ x ^ 4) :=
      (wkp_rep_continuous hab ψ).mul
        (((wkp_deriv_rep_continuous hab ψ).div (wkp_rep_continuous hab ψ)
          fun x ↦ (hf_pos x).ne').pow 4)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hhess_int : Integrable (fun x ↦ f x * φ₂ x ^ 2) (volume.restrict (Ioo a b)) := by
    have hmul := hφ₂_memLp.integrable_mul
      (memLp_two_mul_continuousOn_Icc (wkp_rep_continuous hab ψ).continuousOn hφ₂_memLp)
    refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    ring
  have hdflux_int : Integrable dflux (volume.restrict (Ioo a b)) := by
    change IntegrableOn dflux (Ioo a b) volume
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hflux_ac.intervalIntegrable_of_ae_hasDerivAt hflux_der)
  have hpt : (fun x ↦ w₂ x ^ 2 + (1 / 48 : ℝ) * (f x * φ₁ x ^ 4)) =
      (fun x ↦ (1 / 4 : ℝ) * (f x * φ₂ x ^ 2) + (1 / 12 : ℝ) * dflux x) := by
    ext x
    have hid := logHessian_algebraic_identity (hf_pos x) (g x) (h x)
    dsimp only [w₂, φ₁, φ₂, dflux]
    simp only [mul_assoc] at hid ⊢
    exact hid
  have hint_main : (∫ x in Ioo a b, w₂ x ^ 2) + (1 / 48 : ℝ) * ∫ x in Ioo a b, f x * φ₁ x ^ 4 =
      (1 / 4 : ℝ) * ∫ x in Ioo a b, f x * φ₂ x ^ 2 := by
    have heq := congrArg (fun fn : ℝ → ℝ ↦ ∫ x in Ioo a b, fn x) hpt
    rw [integral_add hw₂_sq_int (hquart_int.const_mul (1 / 48 : ℝ)),
      integral_add (hhess_int.const_mul (1 / 4 : ℝ)) (hdflux_int.const_mul (1 / 12 : ℝ)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hflux_int_zero, mul_zero, add_zero] at heq
    exact heq
  have hi1 : ∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 = ∫ x in Ioo a b, w₂ x ^ 2 :=
    MeasureTheory.integral_congr_ae (hw₂_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hi2 : ∫ x in Ioo a b, Wkp.value 2 ψ x * (W1p.gradient (Wkp.lowerOrder 1 phi_wkp) x) ^ 4 =
      ∫ x in Ioo a b, f x * φ₁ x ^ 4 :=
    MeasureTheory.integral_congr_ae
      ((hψ_ae.and hφ₁_ae).mono fun x ⟨h1, h2⟩ ↦ by dsimp only at h1 h2 ⊢; rw [h1, h2])
  have hi3 : ∫ x in Ioo a b, Wkp.value 2 ψ x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 =
      ∫ x in Ioo a b, f x * φ₂ x ^ 2 :=
    MeasureTheory.integral_congr_ae
      ((hψ_ae.and hφ₂_ae).mono fun x ⟨h1, h2⟩ ↦ by dsimp only at h1 h2 ⊢; rw [h1, h2])
  rw [hi1, hi2, hi3]
  exact hint_main

/-- **Sharp `1 / 4` logarithmic Hessian inequality in `W^{2,2}(a, b)` (Neumann BC).** -/
theorem logHessian_sharp_ineq_wkp {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)
    (ha : Wkp.derivIntervalRepresentativeL hab ψ ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab ψ ⟨b, right_mem_Icc.mpr hab.le⟩ = 0)
    {w_wkp phi_wkp : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw : Wkp.value 2 w_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x))))
    (hphi : Wkp.value 2 phi_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.log (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x)))) :
    ∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 ≤
      (1 / 4 : ℝ) *
        ∫ x in Ioo a b, Wkp.value 2 ψ x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 := by
  have hid := Wkp.logHessian_identity_wkp hab ψ hpos ha hb hw hphi
  have hψ_ae : Wkp.value 2 ψ =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) := by
    rw [← Wkp.value_lowerOrder_one ψ]
    exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
  have hnn : 0 ≤ ∫ x in Ioo a b,
      Wkp.value 2 ψ x * (W1p.gradient (Wkp.lowerOrder 1 phi_wkp) x) ^ 4 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hψ_ae] with x hx
    rw [hx]
    exact mul_nonneg (hpos (projIcc a b hab.le x)).le (by positivity)
  linarith

/-- **`13 / 8` CFHS logarithmic Hessian inequality in `W^{2,2}(a, b)` (Neumann BC).** -/
theorem logHessian_cfhs_ineq_wkp {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)
    (ha : Wkp.derivIntervalRepresentativeL hab ψ ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab ψ ⟨b, right_mem_Icc.mpr hab.le⟩ = 0)
    {w_wkp phi_wkp : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw : Wkp.value 2 w_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x))))
    (hphi : Wkp.value 2 phi_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.log (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x)))) :
    ∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 ≤
      (13 / 8 : ℝ) *
        ∫ x in Ioo a b, Wkp.value 2 ψ x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 := by
  have hsharp := Wkp.logHessian_sharp_ineq_wkp hab ψ hpos ha hb hw hphi
  have hψ_ae : Wkp.value 2 ψ =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) := by
    rw [← Wkp.value_lowerOrder_one ψ]
    exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
  have hnn : 0 ≤ ∫ x in Ioo a b, Wkp.value 2 ψ x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hψ_ae] with x hx
    rw [hx]
    exact mul_nonneg (hpos (projIcc a b hab.le x)).le (sq_nonneg _)
  linarith

/-- **Quadratic `L²` gradient bound for `w = √ψ` in `W^{2,2}(a, b)` (Neumann BC):**
`(∫ x in Ioo a b, (W1p.gradient (Wkp.lowerOrder 1 w_wkp) x) ^ 2) ^ 2 ≤
  (∫ x in Ioo a b, Wkp.value 2 ψ x) * ∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2`. -/
theorem sq_integral_gradient_sqrt_le_wkp {a b : ℝ} (hab : a < b)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b,
      0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)
    (ha : Wkp.derivIntervalRepresentativeL hab ψ ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab ψ ⟨b, right_mem_Icc.mpr hab.le⟩ = 0)
    {w_wkp : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw : Wkp.value 2 w_wkp =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
        (projIcc a b hab.le x)))) :
    (∫ x in Ioo a b, (W1p.gradient (Wkp.lowerOrder 1 w_wkp) x) ^ 2) ^ 2 ≤
      (∫ x in Ioo a b, Wkp.value 2 ψ x) *
        ∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 := by
  obtain ⟨hw₁_ae, _⟩ := wkp_sqrt_derivs_ae hab ψ hpos hw
  let f : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)
  let u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 w_wkp
  let v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 w_wkp
  have hv_rep : W1p.intervalRepresentativeL hab v =
      ⟨fun x : Icc a b ↦ Wkp.derivIntervalRepresentativeL hab ψ x /
          (2 * Real.sqrt (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)),
        ((Wkp.derivIntervalRepresentativeL hab ψ).continuous.div
          (continuous_const.mul
            ((W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)).continuous.sqrt))
          fun x ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (hpos x))).ne')⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff]
    rw [show W1p.value v = W1p.gradient u from Wkp.value_derivW1pL w_wkp]
    exact hw₁_ae
  have htrace_a : (W1p.intervalTraceL hab v).1 = 0 := by
    rw [W1p.intervalTraceL_apply, hv_rep]
    change Wkp.derivIntervalRepresentativeL hab ψ ⟨a, left_mem_Icc.mpr hab.le⟩ / _ = 0
    rw [ha, zero_div]
  have htrace_b : (W1p.intervalTraceL hab v).2 = 0 := by
    rw [W1p.intervalTraceL_apply, hv_rep]
    change Wkp.derivIntervalRepresentativeL hab ψ ⟨b, right_mem_Icc.mpr hab.le⟩ / _ = 0
    rw [hb, zero_div]
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab u v
  rw [htrace_a, htrace_b, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hu_ae : (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)) =ᵐ[
      volume.restrict (Ioo a b)] Wkp.value 2 w_wkp := by
    rw [← Wkp.value_lowerOrder_one w_wkp]
    exact (W1p.value_ae_eq_intervalRepresentativeL hab u).symm
  have hv_ae : (fun t ↦ W1p.intervalRepresentativeL hab v (projIcc a b hab.le t)) =ᵐ[
      volume.restrict (Ioo a b)] (W1p.gradient u : ℝ → ℝ) := by
    rw [← Wkp.value_derivW1pL w_wkp]
    exact (W1p.value_ae_eq_intervalRepresentativeL hab v).symm
  have hgv_ae : (W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ Wkp.iteratedGradient 1 w_wkp t 1 := Wkp.gradient_derivW1pL_ae w_wkp
  have hL : ∫ t in a..b, W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
      W1p.gradient v t =
      ∫ t in Ioo a b, Wkp.value 2 w_wkp t * Wkp.iteratedGradient 1 w_wkp t 1 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae
      ((hu_ae.and hgv_ae).mono fun t ⟨h1, h2⟩ ↦ by dsimp only at h1 h2 ⊢; rw [h1, h2])
  have hR : ∫ t in a..b, W1p.gradient u t *
      W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) =
      ∫ t in Ioo a b, (W1p.gradient u t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae
      (hv_ae.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht, sq])
  rw [hL, hR] at hibp
  have hw_memLp : MemLp (Wkp.value 2 w_wkp) 2 (volume.restrict (Ioo a b)) := by
    rw [← Wkp.value_lowerOrder_one w_wkp]
    exact Lp.memLp (W1p.value u)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    hw_memLp (memLp_two_iteratedGradient_one w_wkp)
  have hψ_ae : Wkp.value 2 ψ =ᵐ[volume.restrict (Ioo a b)] f := by
    rw [← Wkp.value_lowerOrder_one ψ]
    exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
  have hw_sq_ae : (fun x ↦ Wkp.value 2 w_wkp x ^ 2) =ᵐ[volume.restrict (Ioo a b)]
      Wkp.value 2 ψ := by
    filter_upwards [hw, hψ_ae] with x hx1 hx2
    rw [hx1, hx2]
    exact Real.sq_sqrt (hpos (projIcc a b hab.le x)).le
  have hibp_neg : ∫ t in Ioo a b, (W1p.gradient u t) ^ 2 =
      -∫ t in Ioo a b, Wkp.value 2 w_wkp t * Wkp.iteratedGradient 1 w_wkp t 1 := by
    linarith [hibp]
  change (∫ x in Ioo a b, (W1p.gradient u x) ^ 2) ^ 2 ≤ _
  calc (∫ x in Ioo a b, (W1p.gradient u x) ^ 2) ^ 2
      = (-∫ x in Ioo a b, Wkp.value 2 w_wkp x * Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 := by
        rw [hibp_neg]
    _ = (∫ x in Ioo a b, Wkp.value 2 w_wkp x * Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 := by ring
    _ ≤ (∫ x in Ioo a b, Wkp.value 2 w_wkp x ^ 2) *
          ∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 := hcs
    _ = (∫ x in Ioo a b, Wkp.value 2 ψ x) *
          ∫ x in Ioo a b, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 := by
        rw [MeasureTheory.integral_congr_ae hw_sq_ae]

end SobolevW22

end TauCeti.Wkp

/-! ### Section 4: Nontrivial Witnesses and Sharpness Counterexample on `(0, 1)` -/

section Witnesses

namespace MeasureTheory

open TauCeti

private lemma integral_pos_of_continuousOn_nonneg_of_pos_at {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Ioo a b) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x) (hf_pos : 0 < f c) :
    0 < ∫ x in a..b, f x := by
  have hmem : {x | x ∈ Ioo a b ∧ 0 < f x} ∈ 𝓝 c := by
    have h1 : Ioo a b ∈ 𝓝 c := Ioo_mem_nhds hc.1 hc.2
    have h2 : {x | 0 < f x} ∈ 𝓝 c :=
      (hf_cont.continuousAt (Icc_mem_nhds hc.1 hc.2)).eventually (isOpen_Ioi.mem_nhds hf_pos)
    exact Filter.inter_mem h1 h2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem
  have hball_sub : Metric.ball c r ⊆ Function.support f ∩ Ioc a b := fun x hx ↦
    ⟨Function.mem_support.mpr (hr_sub hx).2.ne', Ioo_subset_Ioc_self (hr_sub hx).1⟩
  have hvol_pos : 0 < volume (Function.support f ∩ Ioc a b) :=
    (Metric.measure_ball_pos volume c hr_pos).trans_le (measure_mono hball_sub)
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ι a b)] f := by
    rw [EventuallyLE, uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx ↦ hf_nn x (Ioc_subset_Icc_self hx)
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn_ae
    (hf_cont.intervalIntegrable_of_Icc hab.le)).mpr ⟨hab, hvol_pos⟩

/-- **Nontrivial positive classical witness on `(0, 1)`:**
`ψ(x) = 2 + cos (π x)` is `C²`, strictly positive on `[0, 1]`, satisfies homogeneous Neumann
boundary conditions `ψ'(0) = ψ'(1) = 0`, and has strictly positive `√ψ` Hessian integral,
logarithmic quartic integral, and logarithmic Hessian integral. -/
theorem logHessian_cos_witness :
    let ψ : ℝ → ℝ := fun x ↦ 2 + Real.cos (Real.pi * x)
    ContDiff ℝ 2 ψ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < ψ x) ∧
      deriv ψ 0 = 0 ∧ deriv ψ 1 = 0 ∧
      0 < ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 ∧
      0 < ∫ x in (0 : ℝ)..1, ψ x * deriv (fun t ↦ Real.log (ψ t)) x ^ 4 ∧
      0 < ∫ x in (0 : ℝ)..1, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 ∧
      (∫ x in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2) +
        (1 / 48 : ℝ) * ∫ x in (0 : ℝ)..1, ψ x * deriv (fun t ↦ Real.log (ψ t)) x ^ 4 =
        (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..1, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
  let ψ : ℝ → ℝ := fun x ↦ 2 + Real.cos (Real.pi * x)
  have hψ_smooth : ContDiff ℝ 2 ψ :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hψ_pos : ∀ x, 0 < ψ x := fun x ↦ by
    dsimp only [ψ]
    linarith [Real.neg_one_le_cos (Real.pi * x)]
  have hψ_der : ∀ x, deriv ψ x = -Real.pi * Real.sin (Real.pi * x) := fun x ↦ by
    have hd : HasDerivAt ψ (-Real.pi * Real.sin (Real.pi * x)) x := by
      have h1 := ((hasDerivAt_id' x).const_mul Real.pi).cos.const_add 2
      convert h1 using 1
      ring
    exact hd.deriv
  have hψ_der2 : ∀ x, iteratedDeriv 2 ψ x = -(Real.pi ^ 2) * Real.cos (Real.pi * x) := fun x ↦ by
    have hd : HasDerivAt (deriv ψ) (-(Real.pi ^ 2) * Real.cos (Real.pi * x)) x := by
      have h1 := (((hasDerivAt_id' x).const_mul Real.pi).sin).const_mul (-Real.pi)
      have hfun : deriv ψ = fun t ↦ -Real.pi * Real.sin (Real.pi * t) := funext hψ_der
      rw [hfun]
      convert h1 using 1
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd.deriv
  have ha : deriv ψ 0 = 0 := by rw [hψ_der]; simp
  have hb : deriv ψ 1 = 0 := by rw [hψ_der]; simp
  have hsqrt_smooth : ContDiff ℝ 2 (fun t ↦ Real.sqrt (ψ t)) :=
    hψ_smooth.sqrt fun x ↦ (hψ_pos x).ne'
  have hlog_smooth : ContDiff ℝ 2 (fun t ↦ Real.log (ψ t)) :=
    hψ_smooth.log fun x ↦ (hψ_pos x).ne'
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hψ_half : ψ (1 / 2) = 2 := by
    dsimp only [ψ]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  have hψ'_half : deriv ψ (1 / 2) = -Real.pi := by
    rw [hψ_der, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  have hψ''_half : iteratedDeriv 2 ψ (1 / 2) = 0 := by
    rw [hψ_der2, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  have hpos_sqrt : 0 < ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 := by
    refine integral_pos_of_continuousOn_nonneg_of_pos_at zero_lt_one hmid
      ((hsqrt_smooth.continuous_iteratedDeriv 2 (by norm_num)).pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ?_
    rw [iteratedDeriv_two_sqrt_of_contDiffAt hψ_smooth.contDiffAt (hψ_pos _),
      hψ_half, hψ'_half, hψ''_half]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    simp only [zero_div, zero_sub, neg_sq]
    positivity
  have hpos_quart : 0 < ∫ x in (0 : ℝ)..1, ψ x * deriv (fun t ↦ Real.log (ψ t)) x ^ 4 := by
    refine integral_pos_of_continuousOn_nonneg_of_pos_at zero_lt_one hmid
      (hψ_smooth.continuous.mul ((hlog_smooth.continuous_deriv (by norm_num)).pow 4)).continuousOn
      (fun x _ ↦ mul_nonneg (hψ_pos x).le (by positivity)) ?_
    rw [deriv.log (hψ_smooth.differentiable (by norm_num) _) (hψ_pos _).ne', hψ_half, hψ'_half]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [show 2 * (-Real.pi / 2) ^ 4 = Real.pi ^ 4 / 8 by ring]
    positivity
  have hpos_hess : 0 < ∫ x in (0 : ℝ)..1, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
    refine integral_pos_of_continuousOn_nonneg_of_pos_at zero_lt_one hmid
      (hψ_smooth.continuous.mul
        ((hlog_smooth.continuous_iteratedDeriv 2 (by norm_num)).pow 2)).continuousOn
      (fun x _ ↦ mul_nonneg (hψ_pos x).le (sq_nonneg _)) ?_
    rw [iteratedDeriv_two_log_of_contDiffAt hψ_smooth.contDiffAt (hψ_pos _),
      hψ_half, hψ'_half, hψ''_half]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [show 2 * (0 / 2 - (-Real.pi / 2) ^ 2) ^ 2 = Real.pi ^ 4 / 8 by ring]
    positivity
  exact ⟨hψ_smooth, fun x _ ↦ hψ_pos x, ha, hb, hpos_sqrt, hpos_quart, hpos_hess,
    logHessian_identity_of_open zero_lt_one isOpen_univ (subset_univ _) hψ_smooth.contDiffOn
      (fun x _ ↦ hψ_pos x) ha hb⟩

end MeasureTheory

namespace TauCeti.Wkp

open TauCeti

/-- **Nontrivial positive `W^{2,2}(0, 1)` witness:**
`ψ(x) = 2 + cos (π x)` defines an element `ψ_wkp ∈ W^{2,2}(0, 1)` satisfying positivity and
homogeneous Neumann boundary conditions, together with `w_wkp, phi_wkp ∈ W^{2,2}(0, 1)` attaining
strictly positive LHS and RHS in the Sobolev CFHS identity. -/
theorem exists_two_cos_Ioo_logHessian_witness :
    ∃ (ψ_wkp w_wkp phi_wkp : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2),
      (∀ x : Icc (0 : ℝ) 1,
        0 < W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 ψ_wkp) x) ∧
      Wkp.derivIntervalRepresentativeL zero_lt_one ψ_wkp ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL zero_lt_one ψ_wkp ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      0 < ∫ x in Ioo (0 : ℝ) 1, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 ∧
      0 < ∫ x in Ioo (0 : ℝ) 1,
        Wkp.value 2 ψ_wkp x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 ∧
      (∫ x in Ioo (0 : ℝ) 1, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2) +
        (1 / 48 : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
          Wkp.value 2 ψ_wkp x * (W1p.gradient (Wkp.lowerOrder 1 phi_wkp) x) ^ 4 =
        (1 / 4 : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
          Wkp.value 2 ψ_wkp x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 := by
  let ψ : ℝ → ℝ := fun x ↦ 2 + Real.cos (Real.pi * x)
  obtain ⟨hψ_smooth, hψ_pos, ha, hb, hpos_sqrt, _, hpos_hess, _⟩ := logHessian_cos_witness
  have h0 : MemLp ψ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_two_of_continuousOn_Icc hψ_smooth.continuous.continuousOn
  have h1 : MemLp (deriv ψ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_two_of_continuousOn_Icc
      (hψ_smooth.continuous_deriv (by norm_num)).continuousOn
  have h2 : MemLp (iteratedDeriv 2 ψ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_two_of_continuousOn_Icc
      (hψ_smooth.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
  obtain ⟨ψ_wkp, hψ0, hψ1, hψ2⟩ :=
    Wkp.exists_two_of_contDiffOn (a := 0) (b := 1) (p := 2) hψ_smooth.contDiffOn h0 h1 h2
  have hF_rep' : W1p.intervalRepresentativeL zero_lt_one (Wkp.firstOrder 1 ψ_wkp) =
      ⟨_, hψ_smooth.continuous.continuousOn.domRestrict⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, Wkp.value_firstOrder]
    filter_upwards [hψ0, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, ContinuousMap.coe_mk, Set.domRestrict_apply,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
  have hF_rep : W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 ψ_wkp) =
      ⟨_, hψ_smooth.continuous.continuousOn.domRestrict⟩ :=
    (congrArg (W1p.intervalRepresentativeL zero_lt_one)
      (Wkp.firstOrder_one ψ_wkp).symm).trans hF_rep'
  have hG_rep : Wkp.derivIntervalRepresentativeL zero_lt_one ψ_wkp =
      ⟨_, (hψ_smooth.continuous_deriv (by norm_num)).continuousOn.domRestrict⟩ := by
    rw [Wkp.derivIntervalRepresentativeL_def, W1p.intervalRepresentativeL_eq_iff,
      Wkp.value_derivW1pL]
    filter_upwards [hψ1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, ContinuousMap.coe_mk, Set.domRestrict_apply,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
  have hpos_rep : ∀ x : Icc (0 : ℝ) 1,
      0 < W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 ψ_wkp) x := fun x ↦ by
    rw [hF_rep]
    exact hψ_pos x.val x.property
  have ha_rep : Wkp.derivIntervalRepresentativeL zero_lt_one ψ_wkp
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [hG_rep]
    exact ha
  have hb_rep : Wkp.derivIntervalRepresentativeL zero_lt_one ψ_wkp
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [hG_rep]
    exact hb
  obtain ⟨w_wkp, hw0, _, hw2⟩ := Wkp.exists_two_sqrt_of_wkp zero_lt_one ψ_wkp hpos_rep
  obtain ⟨phi_wkp, hφ0, _, hφ2⟩ := Wkp.exists_two_log_of_wkp zero_lt_one ψ_wkp hpos_rep
  have hsqrt_ae : (fun x ↦ Wkp.iteratedGradient 1 w_wkp x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) := by
    filter_upwards [hw2, hψ2, ae_restrict_mem measurableSet_Ioo] with x hxw hxψ hxI
    have hFa : W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 ψ_wkp)
        (projIcc 0 1 zero_le_one x) = ψ x := by
      rw [hF_rep, ContinuousMap.coe_mk, Set.domRestrict_apply,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
    have hGa : Wkp.derivIntervalRepresentativeL zero_lt_one ψ_wkp
        (projIcc 0 1 zero_le_one x) = deriv ψ x := by
      rw [hG_rep, ContinuousMap.coe_mk, Set.domRestrict_apply,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
    rw [hxw, hFa, hGa, hxψ]
    exact (iteratedDeriv_two_sqrt_of_contDiffAt hψ_smooth.contDiffAt
      (hψ_pos x (Ioo_subset_Icc_self hxI))).symm
  have hlog_ae : (fun x ↦ Wkp.iteratedGradient 1 phi_wkp x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) := by
    filter_upwards [hφ2, hψ2, ae_restrict_mem measurableSet_Ioo] with x hxφ hxψ hxI
    have hFa : W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 ψ_wkp)
        (projIcc 0 1 zero_le_one x) = ψ x := by
      rw [hF_rep, ContinuousMap.coe_mk, Set.domRestrict_apply,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
    have hGa : Wkp.derivIntervalRepresentativeL zero_lt_one ψ_wkp
        (projIcc 0 1 zero_le_one x) = deriv ψ x := by
      rw [hG_rep, ContinuousMap.coe_mk, Set.domRestrict_apply,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
    rw [hxφ, hFa, hGa, hxψ]
    exact (iteratedDeriv_two_log_of_contDiffAt hψ_smooth.contDiffAt
      (hψ_pos x (Ioo_subset_Icc_self hxI))).symm
  have hw_pos : 0 < ∫ x in Ioo (0 : ℝ) 1, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 := by
    have heq : ∫ x in Ioo (0 : ℝ) 1, (Wkp.iteratedGradient 1 w_wkp x 1) ^ 2 =
        ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ Real.sqrt (ψ t)) x ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.integral_congr_ae (hsqrt_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)
    dsimp only [ψ] at heq
    rw [heq]
    exact hpos_sqrt
  have hφ_pos : 0 < ∫ x in Ioo (0 : ℝ) 1,
      Wkp.value 2 ψ_wkp x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 := by
    have heq : ∫ x in Ioo (0 : ℝ) 1,
          Wkp.value 2 ψ_wkp x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 =
        ∫ x in (0 : ℝ)..1, ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ((hψ0.and hlog_ae).mono fun x ⟨h1, h2⟩ ↦ ?_)
      change Wkp.value 2 ψ_wkp x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2 =
        ψ x * iteratedDeriv 2 (fun t ↦ Real.log (ψ t)) x ^ 2
      dsimp only at h2
      rw [h1, h2]
    dsimp only [ψ] at heq
    rw [heq]
    exact hpos_hess
  exact ⟨ψ_wkp, w_wkp, phi_wkp, hpos_rep, ha_rep, hb_rep, hw_pos, hφ_pos,
    Wkp.logHessian_identity_wkp zero_lt_one ψ_wkp hpos_rep ha_rep hb_rep hw0 hφ0⟩

end TauCeti.Wkp

namespace MeasureTheory

/-- **Sharpness counterexample (necessity of Neumann boundary conditions):**
`ψ(x) = exp x` on `[0, 1]` is `C²` and strictly positive, has vanishing logarithmic Hessian
`∫ (exp x) (log (exp x))''^2 = 0`, yet `∫ (√(exp x))''^2 > 0`, violating both the `1 / 4` and
`13 / 8` CFHS inequalities when Neumann boundary conditions fail. -/
theorem logHessian_exp_counterexample :
    ContDiff ℝ 2 Real.exp ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < Real.exp x) ∧
      derivWithin Real.exp (Icc (0 : ℝ) 1) 0 ≠ 0 ∧
      derivWithin Real.exp (Icc (0 : ℝ) 1) 1 ≠ 0 ∧
      ∫ x in (0 : ℝ)..1, Real.exp x * iteratedDeriv 2 (fun t ↦ Real.log (Real.exp t)) x ^ 2 = 0 ∧
      0 < ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ Real.sqrt (Real.exp t)) x ^ 2 ∧
      ¬ (∫ x in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ Real.sqrt (Real.exp t)) x ^ 2 ≤
          (1 / 4 : ℝ) *
            ∫ x in (0 : ℝ)..1,
              Real.exp x * iteratedDeriv 2 (fun t ↦ Real.log (Real.exp t)) x ^ 2) ∧
      ¬ (∫ x in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ Real.sqrt (Real.exp t)) x ^ 2 ≤
          (13 / 8 : ℝ) *
            ∫ x in (0 : ℝ)..1,
              Real.exp x * iteratedDeriv 2 (fun t ↦ Real.log (Real.exp t)) x ^ 2) := by
  have hu := uniqueDiffOn_Icc zero_lt_one
  have hda : derivWithin Real.exp (Icc (0 : ℝ) 1) 0 = 1 := by
    rw [(Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin (hu 0 (left_mem_Icc.mpr zero_le_one)),
      Real.exp_zero]
  have hdb : derivWithin Real.exp (Icc (0 : ℝ) 1) 1 = Real.exp 1 := by
    rw [(Real.hasDerivAt_exp 1).hasDerivWithinAt.derivWithin (hu 1 (right_mem_Icc.mpr zero_le_one))]
  have hrhs : ∫ x in (0 : ℝ)..1,
      Real.exp x * iteratedDeriv 2 (fun t ↦ Real.log (Real.exp t)) x ^ 2 = 0 := by
    have hlog : (fun t ↦ Real.log (Real.exp t)) = id := funext Real.log_exp
    have hid1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun t ↦ (hasDerivAt_id t).deriv
    have hid2 : iteratedDeriv 2 (id : ℝ → ℝ) = 0 := by
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_one, hid1, deriv_const']
      rfl
    simp only [hlog, hid2, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, intervalIntegral.integral_zero]
  have hsqrt_eq : (fun t ↦ Real.sqrt (Real.exp t)) = fun t ↦ Real.exp (t / 2) := by
    ext t
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hlhs_val : ∀ x, iteratedDeriv 2 (fun t ↦ Real.sqrt (Real.exp t)) x =
      (1 / 4 : ℝ) * Real.exp (x / 2) := fun x ↦ by
    rw [hsqrt_eq]
    have hd1 : deriv (fun t ↦ Real.exp (t / 2)) = fun t ↦ (1 / 2 : ℝ) * Real.exp (t / 2) := by
      ext t
      have h1 := ((hasDerivAt_id' t).div_const 2).exp
      convert h1.deriv using 1
      ring
    have hd2 : deriv (fun t ↦ (1 / 2 : ℝ) * Real.exp (t / 2)) x =
        (1 / 4 : ℝ) * Real.exp (x / 2) := by
      have h1 := (((hasDerivAt_id' x).div_const 2).exp).const_mul (1 / 2 : ℝ)
      convert h1.deriv using 1
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  have hlhs_pos : 0 < ∫ x in (0 : ℝ)..1,
      iteratedDeriv 2 (fun t ↦ Real.sqrt (Real.exp t)) x ^ 2 := by
    simp_rw [hlhs_val]
    refine intervalIntegral.intervalIntegral_pos_of_pos ?_ (fun x ↦ by positivity) zero_lt_one
    exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).pow
      2).intervalIntegrable 0 1)
  refine ⟨Real.contDiff_exp, fun x _ ↦ Real.exp_pos x, ?_, ?_, hrhs, hlhs_pos, ?_, ?_⟩
  · rw [hda]; norm_num
  · rw [hdb]; exact (Real.exp_pos 1).ne'
  · rw [hrhs, mul_zero]; exact hlhs_pos.not_ge
  · rw [hrhs, mul_zero]; exact hlhs_pos.not_ge

end MeasureTheory

end Witnesses

end
