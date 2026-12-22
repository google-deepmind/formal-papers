/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.IntegratingFactor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Damped Second-Order Carathéodory ODEs, Fundamental Function, and Variation of Parameters

Global Carathéodory theory, Cauchy well-posedness, the Liouville–Abel–Wronskian formula, the
two-parameter fundamental function `X(t, s)`, and Cramer variation of parameters for the damped
second-order linear ordinary differential equation
`x''(t) + a(t) * x'(t) + b(t) * x(t) = f(t)` with locally integrable coefficients
`a, b : ℝ → ℝ`.

## Main declarations

* `ODE.IsSecondOrderDampedMildSol`, `ODE.isSecondOrderDampedMildSol_def`,
  `ODE.isSecondOrderDampedMildSol_iff`: global `C¹` mild-solution predicate with accessors,
  `C²`/AC regularity criteria (`ODE.isSecondOrderDampedMildSol_of_ac_deriv`,
  `ODE.isSecondOrderDampedMildSol_of_contDiff_two`), and linear/a.e.-congruence closure
  (`ODE.isSecondOrderDampedMildSol_zero`, `ODE.isSecondOrderDampedMildSol_one`, `.add`, `.smul`,
  `.sub`, `.add_hom`, `.smul_hom`, `.sub_hom`, `.congr_coeffs`).
* `ODE.eq_zero_of_isSecondOrderDampedMildSol_eq_zero_at`,
  `ODE.eq_of_isSecondOrderDampedMildSol_eq_at`: global uniqueness from Cauchy data via planar
  `L¹`-Carathéodory reduction.
* `ODE.secondOrderWronskian`, `ODE.secondOrderWronskian_zero`, `ODE.secondOrderWronskian_eq_exp`,
  `ODE.secondOrderWronskian_pos`, `ODE.secondOrderWronskian_ne_zero`,
  `ODE.secondOrderWronskian_eq_scalarWronskian`: canonical Wronskian of the origin-anchored
  fundamental pair and its Abel–Liouville exponential formula.
* `ODE.secondOrderCauchySol`, `ODE.isSecondOrderDampedMildSol_secondOrderCauchySol`,
  `ODE.secondOrderCauchySol_self`, `ODE.deriv_secondOrderCauchySol_self`,
  `ODE.eq_secondOrderCauchySol`, `ODE.secondOrderCauchySol_add`, `ODE.secondOrderCauchySol_smul`,
  `ODE.secondOrderCauchySol_eq_linear_comb`: global homogeneous Cauchy solution operator and
  linearity in initial data.
* `ODE.secondOrderFundamentalFun`, `ODE.secondOrderFundamentalFun_eq_secondOrderCauchySol`,
  `ODE.secondOrderFundamentalFun_self`,
  `ODE.isSecondOrderDampedMildSol_secondOrderFundamentalFun`,
  `ODE.hasDerivAt_secondOrderFundamentalFun_fst_self`,
  `ODE.deriv_secondOrderFundamentalFun_fst_self`, `ODE.secondOrderFundamentalFun_eq_exp_mul`,
  `ODE.continuous_secondOrderFundamentalFun`, `ODE.secondOrderFundamentalFun_continuous_fst`,
  `ODE.secondOrderFundamentalFun_continuous_snd`,
  `ODE.secondOrderFundamentalFun_absolutelyContinuousOnInterval_snd`,
  `ODE.secondOrderFundamentalFun_intervalIntegrable_snd`: two-parameter fundamental function
  `X(t, s)` and its continuity and absolute-continuity properties.
* `ODE.eq_intervalIntegral_secondOrderFundamentalFun_of_ac`,
  `ODE.eq_intervalIntegral_secondOrderFundamentalFun`,
  `ODE.eq_intervalIntegral_secondOrderFundamentalFun_of_isSecondOrderDampedMildSol`: Cramer
  variation-of-parameters representation formulas on compact intervals.

## References

* Leonid Berezansky, Elena Braverman, *Exponential stability for a system of second and first
  order delay differential equations*, arXiv:2206.05792 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace ODE

/-! ### 1. Mild-Solution Predicate, Accessors, and Algebraic Closure -/

section Predicate

/-- Global mild solution on `ℝ` of `x''(t) + a(t) * x'(t) + b(t) * x(t) = f(t)`. -/
@[expose] def IsSecondOrderDampedMildSol (a b f y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 y ∧ LocallyIntegrable (fun t ↦ -a t * deriv y t - b t * y t + f t) volume ∧
    ∀ t : ℝ, deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, (-a s * deriv y s - b s * y s + f s)

/-- Definitional formula for `ODE.IsSecondOrderDampedMildSol`. -/
theorem isSecondOrderDampedMildSol_def (a b f y : ℝ → ℝ) :
    IsSecondOrderDampedMildSol a b f y = (ContDiff ℝ 1 y ∧
      LocallyIntegrable (fun t ↦ -a t * deriv y t - b t * y t + f t) volume ∧
      ∀ t : ℝ, deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, (-a s * deriv y s - b s * y s + f s)) :=
  rfl

/-- Characterization of `ODE.IsSecondOrderDampedMildSol`. -/
@[simp] theorem isSecondOrderDampedMildSol_iff (a b f y : ℝ → ℝ) :
    IsSecondOrderDampedMildSol a b f y ↔ ContDiff ℝ 1 y ∧
      LocallyIntegrable (fun t ↦ -a t * deriv y t - b t * y t + f t) volume ∧
      ∀ t : ℝ, deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, (-a s * deriv y s - b s * y s + f s) :=
  Iff.rfl

section Accessors
variable {a b f y : ℝ → ℝ}

/-- A damped mild solution belongs to `C¹(ℝ)`. -/
theorem IsSecondOrderDampedMildSol.contDiff (hy : IsSecondOrderDampedMildSol a b f y) :
    ContDiff ℝ 1 y := hy.1

/-- A damped mild solution is continuous on `ℝ`. -/
theorem IsSecondOrderDampedMildSol.continuous (hy : IsSecondOrderDampedMildSol a b f y) :
    Continuous y := hy.1.continuous

/-- The derivative `deriv y` of a damped mild solution is continuous on `ℝ`. -/
theorem IsSecondOrderDampedMildSol.continuous_deriv (hy : IsSecondOrderDampedMildSol a b f y) :
    Continuous (deriv y) := hy.1.continuous_deriv le_rfl

/-- Pointwise differentiability of a damped mild solution. -/
theorem IsSecondOrderDampedMildSol.hasDerivAt (hy : IsSecondOrderDampedMildSol a b f y) (t : ℝ) :
    HasDerivAt y (deriv y t) t := (hy.1.differentiable one_ne_zero t).hasDerivAt

/-- Local integrability of `-a * y' - b * y + f`. -/
theorem IsSecondOrderDampedMildSol.locallyIntegrable_rhs
    (hy : IsSecondOrderDampedMildSol a b f y) :
    LocallyIntegrable (fun t ↦ -a t * deriv y t - b t * y t + f t) volume := hy.2.1

/-- Interval integrability of `-a * y' - b * y + f` on `c..d`. -/
theorem IsSecondOrderDampedMildSol.intervalIntegrable_rhs
    (hy : IsSecondOrderDampedMildSol a b f y) (c d : ℝ) :
    IntervalIntegrable (fun t ↦ -a t * deriv y t - b t * y t + f t) volume c d :=
  (hy.locallyIntegrable_rhs.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- Origin-anchored integral formula for `deriv y`. -/
theorem IsSecondOrderDampedMildSol.deriv_eq_add_intervalIntegral
    (hy : IsSecondOrderDampedMildSol a b f y) (t : ℝ) :
    deriv y t = deriv y 0 + ∫ s in (0 : ℝ)..t, (-a s * deriv y s - b s * y s + f s) := hy.2.2 t

/-- Increment identity for `deriv y` between endpoints `c, d : ℝ`. -/
theorem IsSecondOrderDampedMildSol.deriv_sub_eq_intervalIntegral
    (hy : IsSecondOrderDampedMildSol a b f y) (c d : ℝ) :
    deriv y d - deriv y c = ∫ s in c..d, (-a s * deriv y s - b s * y s + f s) := by
  rw [hy.deriv_eq_add_intervalIntegral d, hy.deriv_eq_add_intervalIntegral c]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hy.intervalIntegrable_rhs 0 c) (hy.intervalIntegrable_rhs c d)]

/-- Base-point shifted mild integral formula for `deriv y`. -/
theorem IsSecondOrderDampedMildSol.deriv_eq_add_intervalIntegral_at
    (hy : IsSecondOrderDampedMildSol a b f y) (t₀ t : ℝ) :
    deriv y t = deriv y t₀ + ∫ s in t₀..t, (-a s * deriv y s - b s * y s + f s) := by
  linarith [hy.deriv_sub_eq_intervalIntegral t₀ t]

/-- Absolute continuity of `deriv y` on every compact interval `[c, d]`. -/
theorem IsSecondOrderDampedMildSol.absolutelyContinuousOnInterval_deriv
    (hy : IsSecondOrderDampedMildSol a b f y) {c d : ℝ} (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (deriv y) c d :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hcd
    (hy.locallyIntegrable_rhs.integrableOn_isCompact isCompact_Icc)).2 fun t _ ↦
      hy.deriv_eq_add_intervalIntegral_at c t).1

/-- Almost everywhere on `ℝ`, `deriv y` has derivative `-a t * deriv y t - b t * y t + f t`. -/
theorem IsSecondOrderDampedMildSol.ae_hasDerivAt_deriv (hy : IsSecondOrderDampedMildSol a b f y) :
    ∀ᵐ t ∂volume, HasDerivAt (deriv y) (-a t * deriv y t - b t * y t + f t) t := by
  have hn : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) →
      HasDerivAt (deriv y) (-a t * deriv y t - b t * y t + f t) t := fun n ↦
    (ae_restrict_iff' measurableSet_Icc).mp
      ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (by linarith : -(n : ℝ) - 1 ≤ (n : ℝ) + 1)
        (hy.locallyIntegrable_rhs.integrableOn_isCompact isCompact_Icc)).2 fun t _ ↦
          hy.deriv_eq_add_intervalIntegral_at (-(n : ℝ) - 1) t).2
  filter_upwards [ae_all_iff.2 hn] with t ht
  obtain ⟨n, hn_gt⟩ := exists_nat_gt |t|; have := abs_lt.1 hn_gt
  exact ht n ⟨by linarith, by linarith⟩

/-- Almost everywhere on `ℝ`, `deriv (deriv y) t = -a t * deriv y t - b t * y t + f t`. -/
theorem IsSecondOrderDampedMildSol.ae_deriv_deriv_eq (hy : IsSecondOrderDampedMildSol a b f y) :
    ∀ᵐ t ∂volume, deriv (deriv y) t = -a t * deriv y t - b t * y t + f t :=
  hy.ae_hasDerivAt_deriv.mono fun _ h ↦ h.deriv

/-- Almost-everywhere congruence of coefficients and forcing preserves mild solutions. -/
theorem IsSecondOrderDampedMildSol.congr_coeffs {a₁ a₂ b₁ b₂ f₁ f₂ y : ℝ → ℝ}
    (ha : a₁ =ᵐ[volume] a₂) (hb : b₁ =ᵐ[volume] b₂) (hf : f₁ =ᵐ[volume] f₂)
    (hy : IsSecondOrderDampedMildSol a₁ b₁ f₁ y) : IsSecondOrderDampedMildSol a₂ b₂ f₂ y := by
  have hrhs : (fun t ↦ -a₁ t * deriv y t - b₁ t * y t + f₁ t) =ᵐ[volume]
      fun t ↦ -a₂ t * deriv y t - b₂ t * y t + f₂ t := by
    filter_upwards [ha, hb, hf] with t hta htb htf; rw [hta, htb, htf]
  refine ⟨hy.contDiff, hy.locallyIntegrable_rhs.congr hrhs, fun t ↦ ?_⟩
  rw [hy.deriv_eq_add_intervalIntegral t]
  exact congrArg (deriv y 0 + ·) (intervalIntegral.integral_congr_ae (hrhs.mono fun _ hx _ ↦ hx))

end Accessors

/-- The zero function is a homogeneous mild solution. -/
theorem isSecondOrderDampedMildSol_zero (a b : ℝ → ℝ) : IsSecondOrderDampedMildSol a b 0 0 :=
  ⟨contDiff_zero_fun, by simpa using (locallyIntegrable_zero :
    LocallyIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume), by simp⟩

/-- Sum of two damped mild solutions solves the sum forcing `f₁ + f₂`. -/
theorem IsSecondOrderDampedMildSol.add {a b f₁ f₂ y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsSecondOrderDampedMildSol a b f₁ y₁) (hy₂ : IsSecondOrderDampedMildSol a b f₂ y₂) :
    IsSecondOrderDampedMildSol a b (f₁ + f₂) (y₁ + y₂) := by
  have hd : ∀ x, deriv (y₁ + y₂) x = deriv y₁ x + deriv y₂ x := fun x ↦
    deriv_add (hy₁.hasDerivAt x).differentiableAt (hy₂.hasDerivAt x).differentiableAt
  have hrhs : (fun t ↦ -a t * deriv (y₁ + y₂) t - b t * (y₁ + y₂) t + (f₁ + f₂) t) =
      (fun t ↦ -a t * deriv y₁ t - b t * y₁ t + f₁ t) +
        fun t ↦ -a t * deriv y₂ t - b t * y₂ t + f₂ t := by
    ext t; simp only [Pi.add_apply, hd t]; ring
  refine ⟨hy₁.contDiff.add hy₂.contDiff,
    hrhs ▸ hy₁.locallyIntegrable_rhs.add hy₂.locallyIntegrable_rhs, fun t ↦ ?_⟩
  have hint : (∫ s in (0 : ℝ)..t, (-a s * deriv (y₁ + y₂) s - b s * (y₁ + y₂) s +
        (f₁ + f₂) s)) = (∫ s in (0 : ℝ)..t, (-a s * deriv y₁ s - b s * y₁ s + f₁ s)) +
      ∫ s in (0 : ℝ)..t, (-a s * deriv y₂ s - b s * y₂ s + f₂ s) := by
    rw [← intervalIntegral.integral_add (hy₁.intervalIntegrable_rhs 0 t)
      (hy₂.intervalIntegrable_rhs 0 t)]
    exact intervalIntegral.integral_congr fun s _ ↦ congrFun hrhs s
  rw [hd t, hd 0, hy₁.deriv_eq_add_intervalIntegral t, hy₂.deriv_eq_add_intervalIntegral t, hint]
  ring

/-- Scalar multiple of a damped mild solution. -/
theorem IsSecondOrderDampedMildSol.smul {a b f y : ℝ → ℝ} (c : ℝ)
    (hy : IsSecondOrderDampedMildSol a b f y) :
    IsSecondOrderDampedMildSol a b (c • f) (c • y) := by
  have hd : ∀ x, deriv (c • y) x = c * deriv y x := fun x ↦
    deriv_const_smul c (hy.hasDerivAt x).differentiableAt
  have hrhs : (fun t ↦ -a t * deriv (c • y) t - b t * (c • y) t + (c • f) t) =
      c • fun t ↦ -a t * deriv y t - b t * y t + f t := by
    ext t; simp only [Pi.smul_apply, smul_eq_mul, hd t]; ring
  refine ⟨hy.contDiff.const_smul c, hrhs ▸ hy.locallyIntegrable_rhs.smul c, fun t ↦ ?_⟩
  have hint : (∫ s in (0 : ℝ)..t, (-a s * deriv (c • y) s - b s * (c • y) s + (c • f) s)) =
      c * ∫ s in (0 : ℝ)..t, (-a s * deriv y s - b s * y s + f s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ congrFun hrhs s
  rw [hd t, hd 0, hy.deriv_eq_add_intervalIntegral t, hint]; ring

/-- Difference of two damped mild solutions. -/
theorem IsSecondOrderDampedMildSol.sub {a b f₁ f₂ y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsSecondOrderDampedMildSol a b f₁ y₁) (hy₂ : IsSecondOrderDampedMildSol a b f₂ y₂) :
    IsSecondOrderDampedMildSol a b (f₁ - f₂) (y₁ - y₂) := by
  rw [show y₁ - y₂ = y₁ + (-1 : ℝ) • y₂ from by ext x; simp [sub_eq_add_neg],
    show f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ from by ext x; simp [sub_eq_add_neg]]
  exact hy₁.add (hy₂.smul (-1))

/-- Sum of two homogeneous mild solutions (`f = 0`). -/
theorem IsSecondOrderDampedMildSol.add_hom {a b y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsSecondOrderDampedMildSol a b 0 y₁) (hy₂ : IsSecondOrderDampedMildSol a b 0 y₂) :
    IsSecondOrderDampedMildSol a b 0 (y₁ + y₂) := by simpa only [add_zero] using hy₁.add hy₂

/-- Scalar multiple of a homogeneous mild solution (`f = 0`). -/
theorem IsSecondOrderDampedMildSol.smul_hom {a b y : ℝ → ℝ} (c : ℝ)
    (hy : IsSecondOrderDampedMildSol a b 0 y) :
    IsSecondOrderDampedMildSol a b 0 (c • y) := by simpa only [smul_zero] using hy.smul c

/-- Difference of two homogeneous mild solutions (`f = 0`). -/
theorem IsSecondOrderDampedMildSol.sub_hom {a b y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsSecondOrderDampedMildSol a b 0 y₁) (hy₂ : IsSecondOrderDampedMildSol a b 0 y₂) :
    IsSecondOrderDampedMildSol a b 0 (y₁ - y₂) := by simpa only [sub_zero] using hy₁.sub hy₂

/-- The constant function `1` is a damped mild solution with forcing `b`. -/
theorem isSecondOrderDampedMildSol_one (a b : ℝ → ℝ) :
    IsSecondOrderDampedMildSol a b b (fun _ ↦ (1 : ℝ)) :=
  ⟨contDiff_const,
    by simpa only [deriv_const, mul_zero, zero_sub, mul_one, neg_add_cancel] using
      (locallyIntegrable_zero : LocallyIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume),
    fun _ ↦ by simp⟩

/-- A `C¹` function whose derivative is locally absolutely continuous and satisfies the damped
second-order ODE almost everywhere is a global mild solution. -/
theorem isSecondOrderDampedMildSol_of_ac_deriv {a b f y : ℝ → ℝ} (hc1 : ContDiff ℝ 1 y)
    (hloc : LocallyIntegrable (fun t ↦ -a t * deriv y t - b t * y t + f t) volume)
    (hac : ∀ c d : ℝ, c ≤ d → AbsolutelyContinuousOnInterval (deriv y) c d)
    (hderiv : ∀ᵐ t ∂volume, HasDerivAt (deriv y) (-a t * deriv y t - b t * y t + f t) t) :
    IsSecondOrderDampedMildSol a b f y := by
  refine ⟨hc1, hloc, fun t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · linarith [(hac 0 t ht).integral_eq_sub_of_ae_hasDerivAt (hderiv.mono fun _ h _ ↦ h)]
  · have hftc := (hac t 0 ht).integral_eq_sub_of_ae_hasDerivAt (hderiv.mono fun _ h _ ↦ h)
    rw [intervalIntegral.integral_symm 0 t] at hftc; linarith

private lemma ac_of_contDiff_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (c d : ℝ) :
    AbsolutelyContinuousOnInterval f c d :=
  ((hf.contDiffOn : ContDiffOn ℝ 1 f (uIcc c d)).exists_lipschitzOnWith
    one_ne_zero (convex_uIcc c d) isCompact_uIcc).choose_spec.absolutelyContinuousOnInterval

/-- A `C²` function satisfying the damped second-order ODE everywhere is a global mild solution.
-/
theorem isSecondOrderDampedMildSol_of_contDiff_two {a b f y : ℝ → ℝ} (hc2 : ContDiff ℝ 2 y)
    (hloc : LocallyIntegrable (fun t ↦ -a t * deriv y t - b t * y t + f t) volume)
    (hode : ∀ t : ℝ, HasDerivAt (deriv y) (-a t * deriv y t - b t * y t + f t) t) :
    IsSecondOrderDampedMildSol a b f y :=
  isSecondOrderDampedMildSol_of_ac_deriv (hc2.of_le (by norm_num)) hloc
    (fun c d _ ↦ ac_of_contDiff_Icc (contDiff_succ_iff_deriv.mp hc2).2.2 c d)
    (Eventually.of_forall hode)

end Predicate

/-! ### 2. Private Helpers for Regularity and Integrating Factors -/

section Helpers

private lemma intervalIntegral_prodMk {f g : ℝ → ℝ} {c d : ℝ}
    (hf : IntervalIntegrable f volume c d) (hg : IntervalIntegrable g volume c d) :
    ∫ s in c..d, (f s, g s) = (∫ s in c..d, f s, ∫ s in c..d, g s) := by
  have hfg : IntervalIntegrable (fun s ↦ (f s, g s)) volume c d :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  ext
  · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ s in c..d, (f s, g s)) = ∫ s in c..d, f s
    rw [← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hfg]; rfl
  · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ s in c..d, (f s, g s)) = ∫ s in c..d, g s
    rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hfg]; rfl

private lemma loc_ii {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (c d : ℝ) :
    IntervalIntegrable f volume c d :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma integral_shift_split {a : ℝ → ℝ} (ha : LocallyIntegrable a volume) (t₀ c r : ℝ) :
    ∫ ξ in t₀..r, a ξ = (∫ ξ in t₀..c, a ξ) + ∫ ξ in c..r, a ξ :=
  (intervalIntegral.integral_add_adjacent_intervals (loc_ii ha t₀ c) (loc_ii ha c r)).symm

private lemma ae_hasDerivAt_exp_integral {a : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (c d t₀ : ℝ) (hcd : c ≤ d) : ∀ᵐ s ∂volume.restrict (Icc c d),
      HasDerivAt (fun r ↦ Real.exp (∫ ξ in t₀..r, a ξ))
        (a s * Real.exp (∫ ξ in t₀..s, a ξ)) s := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(loc_ii ha c d).ae_hasDerivAt_integral] with s hs hmem
  exact (((hs (uIcc_of_le hcd ▸ hmem) c left_mem_uIcc).const_add
    (∫ ξ in t₀..c, a ξ)).congr_of_eventuallyEq
      (Eventually.of_forall (integral_shift_split ha t₀ c))).exp.congr_deriv (by ring)

private lemma ac_exp_integral {a : ℝ → ℝ} (ha : LocallyIntegrable a volume) (t₀ c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (∫ ξ in t₀..r, a ξ)) c d :=
  (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
    ((loc_ii ha c d).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
    fun r _ ↦ (integral_shift_split ha t₀ c r).symm).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt

private lemma continuous_of_continuousOn_symm_Icc {f : ℝ → ℝ}
    (hf : ∀ N : ℕ, ContinuousOn f (Icc (-(N : ℝ)) N)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t ↦
    have hle : |t| < ((Nat.ceil |t| + 2 : ℕ) : ℝ) :=
      (Nat.le_ceil |t|).trans_lt (by push_cast; linarith)
    (hf (Nat.ceil |t| + 2)).continuousAt (Icc_mem_nhds (abs_lt.mp hle).1 (abs_lt.mp hle).2)

private lemma continuous_exp_integral {a : ℝ → ℝ} (ha : LocallyIntegrable a volume) :
    Continuous (fun s : ℝ ↦ Real.exp (∫ ξ in (0 : ℝ)..s, a ξ)) :=
  continuous_of_continuousOn_symm_Icc fun N ↦ uIcc_of_le
    ((neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) N)).trans (Nat.cast_nonneg N)) ▸
    (ac_exp_integral ha 0 (-(N : ℝ)) N).continuousOn

private lemma mem_Icc_ceil_add_one (t : ℝ) :
    t ∈ Icc (-((Nat.ceil |t| + 1 : ℕ) : ℝ)) (Nat.ceil |t| + 1 : ℕ) := by
  have := abs_le.mp
    ((Nat.le_ceil |t|).trans (by linarith : (Nat.ceil |t| : ℝ) ≤ Nat.ceil |t| + 1))
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma uIcc_subset_symm_Icc {N : ℕ} {t : ℝ} (ht : t ∈ Icc (-(N : ℝ)) N) :
    uIcc (0 : ℝ) t ⊆ Icc (-(N : ℝ)) N :=
  uIcc_subset_Icc ⟨neg_nonpos.mpr (Nat.cast_nonneg N), Nat.cast_nonneg N⟩ ht

private lemma integral_eq_sub_of_ac_Icc {f f' : ℝ → ℝ} {s r T : ℝ}
    (hsr : s ≤ r) (hrT : r ≤ T) (hsT : s ≤ T) (hf_ac : AbsolutelyContinuousOnInterval f s T)
    (hf' : ∀ᵐ ξ ∂volume.restrict (Icc s T), HasDerivAt f (f' ξ) ξ) :
    ∫ ξ in s..r, f' ξ = f r - f s := by
  refine (hf_ac.mono (by rw [uIcc_of_le hsr, uIcc_of_le hsT]; exact Icc_subset_Icc_right hrT)
    ).integral_eq_sub_of_ae_hasDerivAt ?_
  rw [uIoc_of_le hsr]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf'] with ξ hξ hmem
  exact hξ ((Icc_subset_Icc_right hrT) (Ioc_subset_Icc_self hmem))

end Helpers

/-! ### 3. Planar Carathéodory Reduction and Global Well-Posedness -/

section PlanarCaratheodory

private abbrev dampedVecField (a b : ℝ → ℝ) : ℝ → (ℝ × ℝ) → (ℝ × ℝ) :=
  fun t z ↦ (z.2, -a t * z.2 - b t * z.1)

private def dampedOp (a b : ℝ → ℝ) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-a t) • ContinuousLinearMap.snd ℝ ℝ ℝ + (-b t) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma dampedOp_apply (a b : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    dampedOp a b t z = (z.2, -a t * z.2 - b t * z.1) := by
  simp only [dampedOp, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]; ring_nf

private lemma dampedOp_continuous : Continuous (fun p : ℝ × ℝ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
      (-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  let pL := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ) ℝ
  have heq : (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ + (-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
      fun p : ℝ × ℝ ↦ pL (ContinuousLinearMap.snd ℝ ℝ ℝ,
        (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ + (-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
  rw [heq]; exact pL.continuous.comp (continuous_const.prodMk
    (((continuous_fst.neg).smul continuous_const).add
      ((continuous_snd.neg).smul continuous_const)))

private lemma norm_dampedOp_le (a b : ℝ → ℝ) (t : ℝ) : ‖dampedOp a b t‖ ≤ 1 + |a t| + |b t| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [dampedOp_apply]; refine max_le ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg z)
    (by linarith [abs_nonneg (a t), abs_nonneg (b t)]))) ?_
  calc ‖-a t * z.2 - b t * z.1‖ ≤ |a t| * ‖z.2‖ + |b t| * ‖z.1‖ := by
        simpa only [Real.norm_eq_abs, abs_mul, abs_neg] using norm_sub_le (-a t * z.2) (b t * z.1)
    _ ≤ (1 + |a t| + |b t|) * ‖z‖ := by
        nlinarith [norm_snd_le z, norm_fst_le z, abs_nonneg (a t),
          abs_nonneg (b t), norm_nonneg z]

private lemma isCaratheodoryLipschitzOn_damped {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (c d : ℝ) (hcd : c ≤ d) :
    IsCaratheodoryLipschitzOn (dampedVecField a b) c d (fun t ↦ 1 + |a t| + |b t|) := by
  have haI := ha.integrableOn_isCompact (isCompact_Icc : IsCompact (Icc c d))
  have hbI := hb.integrableOn_isCompact (isCompact_Icc : IsCompact (Icc c d))
  have hnorm_int : IntegrableOn (fun t ↦ 1 + |a t| + |b t|) (Icc c d) :=
    ((integrableOn_const (measure_Icc_lt_top.ne)).add haI.norm).add hbI.norm
  have hOp : AEStronglyMeasurable (dampedOp a b) (volume.restrict (Icc c d)) :=
    dampedOp_continuous.comp_aestronglyMeasurable
      (haI.aestronglyMeasurable.prodMk hbI.aestronglyMeasurable)
  have hOp_norm : IntegrableOn (fun t ↦ ‖dampedOp a b t‖) (Icc c d) := hnorm_int.mono' hOp.norm
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_dampedOp_le a b t)
  refine ⟨hcd, hnorm_int, Eventually.of_forall fun _ ↦ by positivity, fun z ↦ ?_,
    (show (fun t ↦ dampedVecField a b t 0) = fun _ : ℝ ↦ (0 : ℝ × ℝ) by ext <;> simp) ▸
      integrableOn_zero, Eventually.of_forall fun t z w ↦ ?_⟩
  · have hlin := isCaratheodoryLipschitzOn_linear (g := fun _ : ℝ ↦ (0 : ℝ × ℝ))
      hcd hOp hOp_norm integrableOn_zero
    rw [show (fun t ↦ dampedVecField a b t z) = fun t ↦ dampedOp a b t z + 0 from
      funext fun _ ↦ by ext <;> simp [dampedOp_apply]]
    exact hlin.aestronglyMeasurable z
  · rw [show dampedVecField a b t z - dampedVecField a b t w = dampedOp a b t (z - w) from by
      ext <;> simp [dampedOp_apply]; ring]
    exact ((dampedOp a b t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_dampedOp_le a b t) (norm_nonneg _))

private lemma eqOn_damped_Icc {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) {c d t₀ : ℝ} (ht₀ : t₀ ∈ Icc c d) {z₀ : ℝ × ℝ}
    {w z : ℝ → ℝ × ℝ} (hw_cont : ContinuousOn w (Icc c d))
    (hz_cont : ContinuousOn z (Icc c d))
    (hw_eq : ∀ r ∈ Icc c d, w r = z₀ + ∫ s in t₀..r, dampedVecField a b s (w s))
    (hz_eq : ∀ r ∈ Icc c d, z r = z₀ + ∫ s in t₀..r, dampedVecField a b s (z s)) :
    EqOn w z (Icc c d) := by
  intro t ht; rcases le_total t t₀ with hle | hge
  · have hcar := isCaratheodoryLipschitzOn_damped ha hb c t₀ ht₀.1
    have mk_b : ∀ u : ℝ → ℝ × ℝ, (∀ r ∈ Icc c d, u r = z₀ + ∫ s in t₀..r,
        dampedVecField a b s (u s)) → ∀ r ∈ Icc c t₀,
        u r = z₀ - ∫ s in r..t₀, dampedVecField a b s (u s) := fun u hu r hr ↦ by
      rw [hu r ⟨hr.1, hr.2.trans ht₀.2⟩, intervalIntegral.integral_symm, sub_eq_add_neg]
    exact ((hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral
      (hw_cont.mono (Icc_subset_Icc_right ht₀.2)) (mk_b w hw_eq)) ⟨ht.1, hle⟩).trans
      ((hcar.eqOn_backwardSol_of_eq_sub_intervalIntegral
        (hz_cont.mono (Icc_subset_Icc_right ht₀.2)) (mk_b z hz_eq)) ⟨ht.1, hle⟩).symm
  · have hcar := isCaratheodoryLipschitzOn_damped ha hb t₀ d ht₀.2
    exact ((hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
      (hw_cont.mono (Icc_subset_Icc_left ht₀.1)) (fun r hr ↦ hw_eq r ⟨ht₀.1.trans hr.1, hr.2⟩))
      ⟨hge, ht.2⟩).trans ((hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
        (hz_cont.mono (Icc_subset_Icc_left ht₀.1)) (fun r hr ↦ hz_eq r ⟨ht₀.1.trans hr.1, hr.2⟩))
      ⟨hge, ht.2⟩).symm

private lemma cutoff_damped_props {a b : ℝ → ℝ} {y₀ y₁ : ℝ} {N : ℕ} {z₀ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn z₀ (Icc (-(N : ℝ)) N)) (heq : ∀ t ∈ Icc (-(N : ℝ)) N,
      z₀ t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, dampedVecField a b s (z₀ s)) :
    let z : ℝ → ℝ × ℝ := fun t ↦ if t ∈ Icc (-(N : ℝ)) N then z₀ t else 0
    ContinuousOn z (Icc (-(N : ℝ)) N) ∧ (∀ t ∉ Icc (-(N : ℝ)) N, z t = 0) ∧
      ∀ t ∈ Icc (-(N : ℝ)) N,
        z t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, dampedVecField a b s (z s) := by
  classical
  intro z
  refine ⟨hcont.congr fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    fun _ ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht, fun t ht ↦ ?_⟩
  have hcongr : ∫ s in (0 : ℝ)..t, dampedVecField a b s (z s) =
      ∫ s in (0 : ℝ)..t, dampedVecField a b s (z₀ s) := intervalIntegral.integral_congr
    fun s hs ↦ by
      have hm := uIcc_subset_symm_Icc ht hs; dsimp only [z]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  dsimp only [z]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, heq t ht, hcongr]

private lemma exists_unique_Icc_dampedMildSol_glue {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) (N : ℕ) :
    ∃! z : ℝ → ℝ × ℝ, ContinuousOn z (Icc (-(N : ℝ)) N) ∧ (∀ t ∉ Icc (-(N : ℝ)) N, z t = 0) ∧
      ∀ t ∈ Icc (-(N : ℝ)) N, z t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, dampedVecField a b s (z s) := by
  classical
  have hN0 : -(N : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg N)
  have h0N : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let carFwd := isCaratheodoryLipschitzOn_damped ha hb 0 N h0N
  let carBwd := isCaratheodoryLipschitzOn_damped ha hb (-(N : ℝ)) 0 hN0
  let z₀ : ℝ → ℝ × ℝ := fun t ↦
    if t ≤ 0 then carBwd.backwardSol (y₀, y₁) t else carFwd.forwardSol (y₀, y₁) t
  have hz₀_cont : ContinuousOn z₀ (Icc (-(N : ℝ)) N) := by
    rw [show Icc (-(N : ℝ)) N = Icc (-(N : ℝ)) 0 ∪ Icc 0 N from by
      ext t; simp only [mem_Icc, mem_union]
      exact ⟨fun h ↦ (le_total t 0).imp (fun ht ↦ ⟨h.1, ht⟩) (fun ht ↦ ⟨ht, h.2⟩),
        fun h ↦ h.elim (fun x ↦ ⟨x.1, x.2.trans h0N⟩) (fun x ↦ ⟨hN0.trans x.1, x.2⟩)⟩,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨(carBwd.continuousOn_backwardSol (y₀, y₁)).congr fun _ ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h,
      (carFwd.continuousOn_forwardSol (y₀, y₁)).congr fun t ht ↦ ?_⟩
    rcases ht.1.eq_or_lt with rfl | hpos
    · change (if (0 : ℝ) ≤ 0 then _ else _) = _; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact (carBwd.backwardSol_terminal (y₀, y₁)).trans (carFwd.forwardSol_initial (y₀, y₁)).symm
    · exact ite_eq_right_iff.mpr fun h ↦ absurd hpos (not_lt.mpr h)
  have hz₀_eq : ∀ t ∈ Icc (-(N : ℝ)) N,
      z₀ t = (y₀, y₁) + ∫ s in (0 : ℝ)..t, dampedVecField a b s (z₀ s) := fun t ht ↦ by
    rcases le_or_gt t 0 with hle | hgt
    · have hcongr : ∫ s in t..0, dampedVecField a b s (carBwd.backwardSol (y₀, y₁) s) =
          ∫ s in t..0, dampedVecField a b s (z₀ s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hle] at hs; dsimp only [z₀]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
      dsimp only [z₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
        carBwd.backwardSol_eq_sub_intervalIntegral (y₀, y₁) t ⟨ht.1, hle⟩,
        hcongr, intervalIntegral.integral_symm, sub_neg_eq_add]
    · have hcongr : ∫ s in (0 : ℝ)..t, dampedVecField a b s (carFwd.forwardSol (y₀, y₁) s) =
          ∫ s in (0 : ℝ)..t, dampedVecField a b s (z₀ s) :=
        intervalIntegral.integral_congr_ae <| by
          filter_upwards with s hs; rw [uIoc_of_le hgt.le] at hs; dsimp only [z₀]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h)]
      dsimp only [z₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h),
        carFwd.forwardSol_eq_add_intervalIntegral (y₀, y₁) t ⟨hgt.le, ht.2⟩, hcongr]
  have hp := cutoff_damped_props hz₀_cont hz₀_eq
  refine ⟨_, hp, fun w ⟨hw_cont, hw_out, hw_eq⟩ ↦ funext fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (-(N : ℝ)) N
  · exact eqOn_damped_Icc ha hb ⟨hN0, h0N⟩ hw_cont hp.1 hw_eq hp.2.2 ht
  · exact (hw_out t ht).trans (hp.2.1 t ht).symm

private noncomputable def localMildZ {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) (N : ℕ) : ℝ → ℝ × ℝ :=
  Classical.choose (exists_unique_Icc_dampedMildSol_glue ha hb y₀ y₁ N).exists

private lemma localMildZ_spec {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) (N : ℕ) :
    ContinuousOn (localMildZ ha hb y₀ y₁ N) (Icc (-(N : ℝ)) N) ∧
    (∀ t ∉ Icc (-(N : ℝ)) N, localMildZ ha hb y₀ y₁ N t = 0) ∧
    ∀ t ∈ Icc (-(N : ℝ)) N, localMildZ ha hb y₀ y₁ N t =
      (y₀, y₁) + ∫ s in (0 : ℝ)..t, dampedVecField a b s (localMildZ ha hb y₀ y₁ N s) :=
  Classical.choose_spec (exists_unique_Icc_dampedMildSol_glue ha hb y₀ y₁ N).exists

private lemma localMildZ_agree {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) {M N : ℕ} (hMN : M ≤ N) {t : ℝ}
    (ht : t ∈ Icc (-(M : ℝ)) M) : localMildZ ha hb y₀ y₁ M t = localMildZ ha hb y₀ y₁ N t := by
  classical
  have hsub : Icc (-(M : ℝ)) M ⊆ Icc (-(N : ℝ)) N :=
    Icc_subset_Icc (neg_le_neg (Nat.cast_le (α := ℝ).mpr hMN)) (Nat.cast_le.mpr hMN)
  have hN := localMildZ_spec ha hb y₀ y₁ N
  have hp := cutoff_damped_props (hN.1.mono hsub) (fun r hr ↦ hN.2.2 r (hsub hr))
  rw [congrFun ((exists_unique_Icc_dampedMildSol_glue ha hb y₀ y₁ M).unique
    (localMildZ_spec ha hb y₀ y₁ M) hp) t]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma localMildZ_integral_prod {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (-(N : ℝ)) N) :
    ∫ s in (0 : ℝ)..t, dampedVecField a b s (localMildZ ha hb y₀ y₁ N s) =
      (∫ s in (0 : ℝ)..t, (localMildZ ha hb y₀ y₁ N s).2,
        ∫ s in (0 : ℝ)..t,
          (-a s * (localMildZ ha hb y₀ y₁ N s).2 - b s * (localMildZ ha hb y₀ y₁ N s).1)) := by
  have hN := localMildZ_spec ha hb y₀ y₁ N; have hsub := uIcc_subset_symm_Icc ht
  exact intervalIntegral_prodMk
    (((continuous_snd.comp_continuousOn hN.1).mono hsub).integrableOn_compact
      isCompact_uIcc |>.intervalIntegrable)
    ((((ha.integrableOn_isCompact isCompact_Icc).neg.mul_continuousOn
      (continuous_snd.comp_continuousOn hN.1) isCompact_Icc).sub
      ((hb.integrableOn_isCompact isCompact_Icc).mul_continuousOn
        (continuous_fst.comp_continuousOn hN.1) isCompact_Icc)).mono_set hsub).intervalIntegrable

private noncomputable def dampedOriginSol (a b : ℝ → ℝ) (y₀ y₁ t : ℝ) : ℝ := by
  classical
  exact if h : LocallyIntegrable a volume ∧ LocallyIntegrable b volume then
    (localMildZ h.1 h.2 y₀ y₁ (Nat.ceil |t| + 1) t).1 else 0

private lemma localMildZ_ceil_agree {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (-(N : ℝ)) N) :
    localMildZ ha hb y₀ y₁ (Nat.ceil |t| + 1) t = localMildZ ha hb y₀ y₁ N t :=
  (localMildZ_agree ha hb y₀ y₁ (le_max_right N (Nat.ceil |t| + 1))
      (mem_Icc_ceil_add_one t)).trans
    (localMildZ_agree ha hb y₀ y₁ (le_max_left N (Nat.ceil |t| + 1)) ht).symm

private lemma dampedOriginSol_eq_localMildZ_fst {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (-(N : ℝ)) N) :
    dampedOriginSol a b y₀ y₁ t = (localMildZ ha hb y₀ y₁ N t).1 := by
  have hdef : dampedOriginSol a b y₀ y₁ t = (localMildZ ha hb y₀ y₁ (Nat.ceil |t| + 1) t).1 := by
    classical
    simp only [dampedOriginSol, ha, hb, and_self, ↓reduceDIte]
  rw [hdef]; exact congrArg Prod.fst (localMildZ_ceil_agree ha hb y₀ y₁ ht)

private lemma dampedOriginSol_spec {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) :
    IsSecondOrderDampedMildSol a b 0 (dampedOriginSol a b y₀ y₁) ∧
      dampedOriginSol a b y₀ y₁ 0 = y₀ ∧ deriv (dampedOriginSol a b y₀ y₁) 0 = y₁ := by
  let y := dampedOriginSol a b y₀ y₁
  let v : ℝ → ℝ := fun t ↦ (localMildZ ha hb y₀ y₁ (Nat.ceil |t| + 1) t).2
  have hv_eq : ∀ {N : ℕ} {t : ℝ}, t ∈ Icc (-(N : ℝ)) N →
      v t = (localMildZ ha hb y₀ y₁ N t).2 :=
    fun ht ↦ congrArg Prod.snd (localMildZ_ceil_agree ha hb y₀ y₁ ht)
  have hy_cont : Continuous y := continuous_of_continuousOn_symm_Icc fun N ↦
    (continuous_fst.comp_continuousOn (localMildZ_spec ha hb y₀ y₁ N).1).congr
      fun _ hs ↦ dampedOriginSol_eq_localMildZ_fst ha hb y₀ y₁ hs
  have hv_cont : Continuous v := continuous_of_continuousOn_symm_Icc fun N ↦
    (continuous_snd.comp_continuousOn (localMildZ_spec ha hb y₀ y₁ N).1).congr fun _ hs ↦ hv_eq hs
  have hy_int : ∀ t : ℝ, y t = y₀ + ∫ s in (0 : ℝ)..t, v s := fun t ↦ by
    let N := Nat.ceil |t| + 1; have ht := mem_Icc_ceil_add_one t
    have h1 := congrArg Prod.fst ((localMildZ_spec ha hb y₀ y₁ N).2.2 t ht)
    have hcongr : ∫ s in (0 : ℝ)..t, v s = ∫ s in (0 : ℝ)..t, (localMildZ ha hb y₀ y₁ N s).2 :=
      intervalIntegral.integral_congr fun s hs ↦ hv_eq (uIcc_subset_symm_Icc ht hs)
    dsimp only [y]; rw [dampedOriginSol_eq_localMildZ_fst ha hb y₀ y₁ ht, h1, hcongr]
    exact congrArg (y₀ + ·) (congrArg Prod.fst (localMildZ_integral_prod ha hb y₀ y₁ N ht))
  have hv_int : ∀ t : ℝ, v t = y₁ + ∫ s in (0 : ℝ)..t, (-a s * v s - b s * y s) := fun t ↦ by
    let N := Nat.ceil |t| + 1; have ht := mem_Icc_ceil_add_one t
    have h2 := congrArg Prod.snd ((localMildZ_spec ha hb y₀ y₁ N).2.2 t ht)
    have hcongr : ∫ s in (0 : ℝ)..t, (-a s * v s - b s * y s) = ∫ s in (0 : ℝ)..t,
        (-a s * (localMildZ ha hb y₀ y₁ N s).2 - b s * (localMildZ ha hb y₀ y₁ N s).1) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hm := uIcc_subset_symm_Icc ht hs
        dsimp only [y]; rw [hv_eq hm, dampedOriginSol_eq_localMildZ_fst ha hb y₀ y₁ hm]
    rw [hv_eq ht, h2, hcongr]
    exact congrArg (y₁ + ·) (congrArg Prod.snd (localMildZ_integral_prod ha hb y₀ y₁ N ht))
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (v t) t := fun t ↦
    ((intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      hv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hv_cont.continuousAt).const_add
        y₀).congr_of_eventuallyEq (Eventually.of_forall hy_int)
  have heq : deriv (dampedOriginSol a b y₀ y₁) = v := funext fun t ↦ (hy_deriv t).deriv
  have hloc : LocallyIntegrable (fun t ↦ -a t * v t - b t * y t) volume :=
    ((ha.neg.mul_continuous hv_cont).sub (hb.mul_continuous hy_cont)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.neg_apply, neg_mul])
  refine ⟨⟨contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hy_deriv t).differentiableAt, heq ▸ hv_cont⟩,
      by simpa only [Pi.zero_apply, add_zero, ← heq] using hloc, fun t ↦ ?_⟩,
    by simpa using hy_int 0, ?_⟩
  · simp only [Pi.zero_apply, add_zero]
    rw [heq, hv_int t, hv_int 0, intervalIntegral.integral_same]; ring
  · rw [heq, hv_int 0, intervalIntegral.integral_same, add_zero]

private lemma isSecondOrderDampedMildSol_dampedOriginSol {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) :
    IsSecondOrderDampedMildSol a b 0 (dampedOriginSol a b y₀ y₁) :=
  (dampedOriginSol_spec ha hb y₀ y₁).1

private lemma dampedOriginSol_zero {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) : dampedOriginSol a b y₀ y₁ 0 = y₀ :=
  (dampedOriginSol_spec ha hb y₀ y₁).2.1

private lemma deriv_dampedOriginSol_zero {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ : ℝ) :
    deriv (dampedOriginSol a b y₀ y₁) 0 = y₁ := (dampedOriginSol_spec ha hb y₀ y₁).2.2

private lemma eqOn_zero_of_isSecondOrderDampedMildSol_Icc {a b y : ℝ → ℝ} {c d t₀ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (hy : IsSecondOrderDampedMildSol a b 0 y) (ht₀ : t₀ ∈ Icc c d)
    (h0 : y t₀ = 0) (h1 : deriv y t₀ = 0) : EqOn y 0 (Icc c d) := by
  let z : ℝ → ℝ × ℝ := fun t ↦ (y t, deriv y t)
  have hz_eq : ∀ t : ℝ, z t = 0 + ∫ s in t₀..t, dampedVecField a b s (z s) := fun t ↦ by
    have hi1 : IntervalIntegrable (deriv y) volume t₀ t :=
      hy.continuous_deriv.intervalIntegrable t₀ t
    have hi2 : IntervalIntegrable (fun s ↦ -a s * deriv y s - b s * y s) volume t₀ t := by
      simpa only [Pi.zero_apply, add_zero] using hy.intervalIntegrable_rhs t₀ t
    have hp := intervalIntegral_prodMk hi1 hi2; ext
    · change y t = 0 + (∫ s in t₀..t, (deriv y s, -a s * deriv y s - b s * y s)).1
      rw [hp]; linarith [h0, intervalIntegral.integral_deriv_eq_sub
        (fun s _ ↦ (hy.hasDerivAt s).differentiableAt) hi1]
    · change deriv y t = 0 + (∫ s in t₀..t, (deriv y s, -a s * deriv y s - b s * y s)).2
      rw [hp, zero_add]; dsimp only
      linarith [h1, show deriv y t = deriv y t₀ + ∫ s in t₀..t, (-a s * deriv y s - b s * y s) by
        simpa only [Pi.zero_apply, add_zero] using hy.deriv_eq_add_intervalIntegral_at t₀ t]
  intro t ht
  exact congrArg Prod.fst (eqOn_damped_Icc ha hb ht₀
    (hy.continuous.prodMk hy.continuous_deriv).continuousOn continuousOn_const
    (fun r _ ↦ hz_eq r) (fun r _ ↦ by
      rw [show (fun s ↦ dampedVecField a b s (0 : ℝ × ℝ)) = fun _ ↦ (0 : ℝ × ℝ) from
        funext fun _ ↦ by ext <;> simp, intervalIntegral.integral_zero, add_zero]) ht)

/-- **Global uniqueness of vanishing homogeneous damped mild solutions** with `y(t₀) = 0` and
`y'(t₀) = 0`. -/
theorem eq_zero_of_isSecondOrderDampedMildSol_eq_zero_at {a b y : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (hy : IsSecondOrderDampedMildSol a b 0 y) (t₀ : ℝ) (h0 : y t₀ = 0) (h1 : deriv y t₀ = 0)
    (t : ℝ) : y t = 0 :=
  eqOn_zero_of_isSecondOrderDampedMildSol_Icc ha hb hy
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ h0 h1 ⟨min_le_right t₀ t, le_max_right t₀ t⟩

/-- **Global uniqueness of damped mild solutions** from Cauchy data `(y(t₀), y'(t₀))`. -/
theorem eq_of_isSecondOrderDampedMildSol_eq_at {a b f u v : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (hu : IsSecondOrderDampedMildSol a b f u) (hv : IsSecondOrderDampedMildSol a b f v)
    (t₀ : ℝ) (h0 : u t₀ = v t₀) (h1 : deriv u t₀ = deriv v t₀) (t : ℝ) : u t = v t := by
  have huv : IsSecondOrderDampedMildSol a b 0 (u - v) := by simpa only [sub_self] using hu.sub hv
  have hd : deriv (u - v) t₀ = 0 := by
    rw [((hu.hasDerivAt t₀).sub (hv.hasDerivAt t₀)).deriv, h1, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_isSecondOrderDampedMildSol_eq_zero_at ha hb huv t₀
    (by simp [h0]) hd t)

end PlanarCaratheodory

/-! ### 4. Wronskian, Global Cauchy Solution, and Fundamental Function -/

section WronskianAndCauchySol

/-- Canonical Wronskian `W(s) = u₁(s) u₂'(s) - u₁'(s) u₂(s)` of the origin-anchored fundamental
pair `(u₁, u₂)` for `x'' + a x' + b x = 0`. -/
def secondOrderWronskian (a b : ℝ → ℝ) (s : ℝ) : ℝ :=
  TauCeti.scalarWronskian (dampedOriginSol a b 1 0) (deriv (dampedOriginSol a b 1 0))
    (dampedOriginSol a b 0 1) (deriv (dampedOriginSol a b 0 1)) s

private lemma secondOrderWronskian_apply_eq (a b : ℝ → ℝ) (s : ℝ) :
    secondOrderWronskian a b s =
      dampedOriginSol a b 1 0 s * deriv (dampedOriginSol a b 0 1) s -
        deriv (dampedOriginSol a b 1 0) s * dampedOriginSol a b 0 1 s := by
  simp [secondOrderWronskian, TauCeti.scalarWronskian_apply]

/-- At `s = 0`, `ODE.secondOrderWronskian a b 0 = 1` whenever `a, b ∈ L¹_{loc}(ℝ)`. -/
@[simp] theorem secondOrderWronskian_zero {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) : secondOrderWronskian a b 0 = 1 := by
  rw [secondOrderWronskian_apply_eq, dampedOriginSol_zero ha hb, dampedOriginSol_zero ha hb,
    deriv_dampedOriginSol_zero ha hb, deriv_dampedOriginSol_zero ha hb]; norm_num

/-- **Abel–Liouville exponential formula**:
`secondOrderWronskian a b s = Real.exp (-∫ ξ in (0 : ℝ)..s, a ξ)`. -/
theorem secondOrderWronskian_eq_exp {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (s : ℝ) :
    secondOrderWronskian a b s = Real.exp (-∫ ξ in (0 : ℝ)..s, a ξ) := by
  let u₁ := dampedOriginSol a b 1 0; let u₂ := dampedOriginSol a b 0 1
  have hu₁ := isSecondOrderDampedMildSol_dampedOriginSol ha hb 1 0
  have hu₂ := isSecondOrderDampedMildSol_dampedOriginSol ha hb 0 1
  let W : ℝ → ℝ := secondOrderWronskian a b
  have hW_fun : W = fun r ↦ u₁ r * deriv u₂ r - deriv u₁ r * u₂ r :=
    funext fun r ↦ secondOrderWronskian_apply_eq a b r
  have ac_d := fun {y} (hy : IsSecondOrderDampedMildSol a b 0 y) ↦
    (le_total 0 s).elim hy.absolutelyContinuousOnInterval_deriv
      fun h ↦ (hy.absolutelyContinuousOnInterval_deriv h).symm
  have hW_ac : AbsolutelyContinuousOnInterval W 0 s := by
    rw [hW_fun]
    exact ((ac_of_contDiff_Icc hu₁.contDiff 0 s).mul (ac_d hu₂)).sub
      ((ac_d hu₁).mul (ac_of_contDiff_Icc hu₂.contDiff 0 s))
  have hW_deriv : ∀ᵐ r ∂volume, HasDerivAt W (-a r * W r) r := by
    filter_upwards [hu₁.ae_hasDerivAt_deriv, hu₂.ae_hasDerivAt_deriv] with r h1 h2
    have hdu₁' : HasDerivAt (deriv u₁) (-a r * deriv u₁ r - b r * u₁ r) r := by
      simpa only [Pi.zero_apply, add_zero] using h1
    have hdu₂' : HasDerivAt (deriv u₂) (-a r * deriv u₂ r - b r * u₂ r) r := by
      simpa only [Pi.zero_apply, add_zero] using h2
    rw [hW_fun]
    exact (((hu₁.hasDerivAt r).mul hdu₂').sub
      (hdu₁'.mul (hu₂.hasDerivAt r))).congr_deriv (by ring)
  have hW_int : ∀ r ∈ uIcc (0 : ℝ) s,
      W r = 1 + ∫ ξ in (0 : ℝ)..r, ((-a) ξ * W ξ + (0 : ℝ → ℝ) ξ) := fun r hr ↦ by
    have hftc := (hW_ac.mono (uIcc_subset_uIcc_left hr)).integral_eq_sub_of_ae_hasDerivAt
      (hW_deriv.mono fun _ h _ ↦ h)
    have hcongr : ∫ ξ in (0 : ℝ)..r, ((-a) ξ * W ξ + (0 : ℝ → ℝ) ξ) =
        ∫ ξ in (0 : ℝ)..r, (-a ξ * W ξ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by simp [Pi.neg_apply]
    rw [hcongr, hftc, show W 0 = 1 from secondOrderWronskian_zero ha hb]; ring
  have ha_i : IntervalIntegrable (-a) volume 0 s := (loc_ii ha 0 s).neg
  have hres := eq_forwardIntegratingFactor_of_integralEq_uIcc ha_i IntervalIntegrable.zero
    (ha_i.mul_continuousOn hW_ac.continuousOn) hW_int s right_mem_uIcc
  rwa [forwardIntegratingFactor_hom, one_mul, Pi.neg_def, intervalIntegral.integral_neg] at hres

/-- Strict positivity of `ODE.secondOrderWronskian a b s` when `a, b ∈ L¹_{loc}(ℝ)`. -/
theorem secondOrderWronskian_pos {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (s : ℝ) : 0 < secondOrderWronskian a b s := by
  rw [secondOrderWronskian_eq_exp ha hb]; exact Real.exp_pos _

/-- Nonvanishing of `ODE.secondOrderWronskian a b s` when `a, b ∈ L¹_{loc}(ℝ)`. -/
theorem secondOrderWronskian_ne_zero {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (s : ℝ) : secondOrderWronskian a b s ≠ 0 :=
  (secondOrderWronskian_pos ha hb s).ne'

/-- Global Cauchy solution `secondOrderCauchySol a b y₀ y₁ t₀ t` of `x'' + a x' + b x = 0` with
Cauchy data `x(t₀) = y₀`, `x'(t₀) = y₁`. -/
def secondOrderCauchySol (a b : ℝ → ℝ) (y₀ y₁ t₀ t : ℝ) : ℝ :=
  ((y₀ * deriv (dampedOriginSol a b 0 1) t₀ - y₁ * dampedOriginSol a b 0 1 t₀) *
      dampedOriginSol a b 1 0 t +
    (dampedOriginSol a b 1 0 t₀ * y₁ - deriv (dampedOriginSol a b 1 0) t₀ * y₀) *
      dampedOriginSol a b 0 1 t) / secondOrderWronskian a b t₀

private lemma secondOrderCauchySol_eq_comb (a b : ℝ → ℝ) (y₀ y₁ t₀ : ℝ) :
    secondOrderCauchySol a b y₀ y₁ t₀ =
      ((y₀ * deriv (dampedOriginSol a b 0 1) t₀ - y₁ * dampedOriginSol a b 0 1 t₀) /
          secondOrderWronskian a b t₀) • dampedOriginSol a b 1 0 +
        ((dampedOriginSol a b 1 0 t₀ * y₁ - deriv (dampedOriginSol a b 1 0) t₀ * y₀) /
          secondOrderWronskian a b t₀) • dampedOriginSol a b 0 1 := by
  ext t; simp only [secondOrderCauchySol, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `ODE.secondOrderCauchySol a b y₀ y₁ t₀` is a global homogeneous damped mild solution. -/
theorem isSecondOrderDampedMildSol_secondOrderCauchySol {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (y₀ y₁ t₀ : ℝ) :
    IsSecondOrderDampedMildSol a b 0 (secondOrderCauchySol a b y₀ y₁ t₀) := by
  rw [secondOrderCauchySol_eq_comb]
  exact ((isSecondOrderDampedMildSol_dampedOriginSol ha hb 1 0).smul_hom _).add_hom
    ((isSecondOrderDampedMildSol_dampedOriginSol ha hb 0 1).smul_hom _)

/-- Initial value `secondOrderCauchySol a b y₀ y₁ t₀ t₀ = y₀`. -/
@[simp] theorem secondOrderCauchySol_self {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ t₀ : ℝ) :
    secondOrderCauchySol a b y₀ y₁ t₀ t₀ = y₀ := by
  rw [secondOrderCauchySol, show _ * dampedOriginSol a b 1 0 t₀ + _ * dampedOriginSol a b 0 1 t₀ =
      y₀ * secondOrderWronskian a b t₀ from by rw [secondOrderWronskian_apply_eq]; ring,
    mul_div_cancel_right₀ _ (secondOrderWronskian_ne_zero ha hb t₀)]

/-- Initial derivative `deriv (secondOrderCauchySol a b y₀ y₁ t₀) t₀ = y₁`. -/
@[simp] theorem deriv_secondOrderCauchySol_self {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (y₀ y₁ t₀ : ℝ) :
    deriv (secondOrderCauchySol a b y₀ y₁ t₀) t₀ = y₁ := by
  have hd : HasDerivAt (secondOrderCauchySol a b y₀ y₁ t₀)
      (((y₀ * deriv (dampedOriginSol a b 0 1) t₀ - y₁ * dampedOriginSol a b 0 1 t₀) /
          secondOrderWronskian a b t₀) * deriv (dampedOriginSol a b 1 0) t₀ +
        ((dampedOriginSol a b 1 0 t₀ * y₁ - deriv (dampedOriginSol a b 1 0) t₀ * y₀) /
          secondOrderWronskian a b t₀) * deriv (dampedOriginSol a b 0 1) t₀) t₀ := by
    rw [secondOrderCauchySol_eq_comb]
    exact (((isSecondOrderDampedMildSol_dampedOriginSol ha hb 1 0).hasDerivAt t₀).const_mul
      _).add (((isSecondOrderDampedMildSol_dampedOriginSol ha hb 0 1).hasDerivAt t₀).const_mul _)
  rw [hd.deriv, show _ * deriv (dampedOriginSol a b 1 0) t₀ +
      _ * deriv (dampedOriginSol a b 0 1) t₀ =
      y₁ * secondOrderWronskian a b t₀ / secondOrderWronskian a b t₀ from by
    rw [secondOrderWronskian_apply_eq]; ring,
    mul_div_cancel_right₀ _ (secondOrderWronskian_ne_zero ha hb t₀)]

/-- Identification of any homogeneous mild solution with `ODE.secondOrderCauchySol`. -/
theorem eq_secondOrderCauchySol {a b y : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (hy : IsSecondOrderDampedMildSol a b 0 y) (t₀ t : ℝ) :
    y t = secondOrderCauchySol a b (y t₀) (deriv y t₀) t₀ t :=
  eq_of_isSecondOrderDampedMildSol_eq_at ha hb hy
    (isSecondOrderDampedMildSol_secondOrderCauchySol ha hb (y t₀) (deriv y t₀) t₀) t₀
    (by simp [ha, hb]) (by simp [ha, hb]) t

/-- Additivity of `ODE.secondOrderCauchySol` in the initial Cauchy data `(y₀, y₁)`. -/
theorem secondOrderCauchySol_add (a b : ℝ → ℝ) (y₀ z₀ y₁ z₁ t₀ t : ℝ) :
    secondOrderCauchySol a b (y₀ + z₀) (y₁ + z₁) t₀ t =
      secondOrderCauchySol a b y₀ y₁ t₀ t + secondOrderCauchySol a b z₀ z₁ t₀ t := by
  simp only [secondOrderCauchySol]; ring

/-- Homogeneity of `ODE.secondOrderCauchySol` in the initial Cauchy data `(y₀, y₁)`. -/
theorem secondOrderCauchySol_smul (a b : ℝ → ℝ) (c y₀ y₁ t₀ t : ℝ) :
    secondOrderCauchySol a b (c * y₀) (c * y₁) t₀ t =
      c * secondOrderCauchySol a b y₀ y₁ t₀ t := by simp only [secondOrderCauchySol]; ring

/-- Decomposition `secondOrderCauchySol a b y₀ y₁ t₀ t = y₀ * sol(1, 0) + y₁ * sol(0, 1)`. -/
theorem secondOrderCauchySol_eq_linear_comb (a b : ℝ → ℝ) (y₀ y₁ t₀ t : ℝ) :
    secondOrderCauchySol a b y₀ y₁ t₀ t =
      y₀ * secondOrderCauchySol a b 1 0 t₀ t + y₁ * secondOrderCauchySol a b 0 1 t₀ t := by
  simp only [secondOrderCauchySol]; ring

private lemma secondOrderCauchySol_origin_basis {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) :
    secondOrderCauchySol a b 1 0 0 = dampedOriginSol a b 1 0 ∧
      secondOrderCauchySol a b 0 1 0 = dampedOriginSol a b 0 1 :=
  ⟨funext fun _ ↦ by simp [secondOrderCauchySol, secondOrderWronskian_zero ha hb,
      dampedOriginSol_zero ha hb, deriv_dampedOriginSol_zero ha hb],
    funext fun _ ↦ by simp [secondOrderCauchySol, secondOrderWronskian_zero ha hb,
      dampedOriginSol_zero ha hb, deriv_dampedOriginSol_zero ha hb]⟩

/-- Expression of `ODE.secondOrderWronskian` as `TauCeti.scalarWronskian` of the origin-anchored
Cauchy basis `secondOrderCauchySol a b 1 0 0` and `secondOrderCauchySol a b 0 1 0`. -/
theorem secondOrderWronskian_eq_scalarWronskian {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (s : ℝ) :
    secondOrderWronskian a b s = TauCeti.scalarWronskian (secondOrderCauchySol a b 1 0 0)
      (deriv (secondOrderCauchySol a b 1 0 0)) (secondOrderCauchySol a b 0 1 0)
      (deriv (secondOrderCauchySol a b 0 1 0)) s := by
  rw [(secondOrderCauchySol_origin_basis ha hb).1, (secondOrderCauchySol_origin_basis ha hb).2,
    secondOrderWronskian]

/-- **Two-parameter fundamental function** `X(t, s)` for `x'' + a(t) x' + b(t) x = 0`,
satisfying `X(s, s) = 0` and `∂_t X(t, s)|_{t=s} = 1`. -/
def secondOrderFundamentalFun (a b : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (dampedOriginSol a b 1 0 s * dampedOriginSol a b 0 1 t -
    dampedOriginSol a b 0 1 s * dampedOriginSol a b 1 0 t) / secondOrderWronskian a b s

/-- Identification `secondOrderFundamentalFun a b t s = secondOrderCauchySol a b 0 1 s t`. -/
theorem secondOrderFundamentalFun_eq_secondOrderCauchySol (a b : ℝ → ℝ) (t s : ℝ) :
    secondOrderFundamentalFun a b t s = secondOrderCauchySol a b 0 1 s t := by
  simp only [secondOrderFundamentalFun, secondOrderCauchySol]; ring

private lemma secondOrderFundamentalFun_fst_eq (a b : ℝ → ℝ) (s : ℝ) :
    (fun t ↦ secondOrderFundamentalFun a b t s) = secondOrderCauchySol a b 0 1 s :=
  funext fun t ↦ secondOrderFundamentalFun_eq_secondOrderCauchySol a b t s

private lemma secondOrderFundamentalFun_eq_dampedOrigin {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (t s : ℝ) :
    secondOrderFundamentalFun a b t s =
      (dampedOriginSol a b 1 0 s * dampedOriginSol a b 0 1 t -
        dampedOriginSol a b 0 1 s * dampedOriginSol a b 1 0 t) *
        Real.exp (∫ ξ in (0 : ℝ)..s, a ξ) := by
  rw [secondOrderFundamentalFun, secondOrderWronskian_eq_exp ha hb, div_eq_mul_inv,
    ← Real.exp_neg, neg_neg]

/-- Vanishing on the diagonal `secondOrderFundamentalFun a b s s = 0`. -/
@[simp] theorem secondOrderFundamentalFun_self (a b : ℝ → ℝ) (s : ℝ) :
    secondOrderFundamentalFun a b s s = 0 := by
  rw [secondOrderFundamentalFun, mul_comm (dampedOriginSol a b 0 1 s), sub_self, zero_div]

/-- For fixed `s`, `t ↦ secondOrderFundamentalFun a b t s` is a homogeneous mild solution. -/
theorem isSecondOrderDampedMildSol_secondOrderFundamentalFun {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (s : ℝ) :
    IsSecondOrderDampedMildSol a b 0 (fun t ↦ secondOrderFundamentalFun a b t s) :=
  secondOrderFundamentalFun_fst_eq a b s ▸
    isSecondOrderDampedMildSol_secondOrderCauchySol ha hb 0 1 s

/-- At `t = s`, `t ↦ secondOrderFundamentalFun a b t s` has derivative `1`. -/
theorem hasDerivAt_secondOrderFundamentalFun_fst_self {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (s : ℝ) :
    HasDerivAt (fun t ↦ secondOrderFundamentalFun a b t s) 1 s := by
  have hd := (isSecondOrderDampedMildSol_secondOrderCauchySol ha hb 0 1 s).hasDerivAt s
  rw [deriv_secondOrderCauchySol_self ha hb] at hd
  exact secondOrderFundamentalFun_fst_eq a b s ▸ hd

/-- Derivative evaluation `deriv (fun t ↦ secondOrderFundamentalFun a b t s) s = 1`. -/
@[simp] theorem deriv_secondOrderFundamentalFun_fst_self {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (s : ℝ) :
    deriv (fun t ↦ secondOrderFundamentalFun a b t s) s = 1 :=
  (hasDerivAt_secondOrderFundamentalFun_fst_self ha hb s).deriv

/-- Factored exponential representation of `ODE.secondOrderFundamentalFun`. -/
theorem secondOrderFundamentalFun_eq_exp_mul {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (t s : ℝ) :
    secondOrderFundamentalFun a b t s =
      (secondOrderCauchySol a b 1 0 0 s * secondOrderCauchySol a b 0 1 0 t -
        secondOrderCauchySol a b 0 1 0 s * secondOrderCauchySol a b 1 0 0 t) *
        Real.exp (∫ ξ in (0 : ℝ)..s, a ξ) := by
  rw [(secondOrderCauchySol_origin_basis ha hb).1, (secondOrderCauchySol_origin_basis ha hb).2]
  exact secondOrderFundamentalFun_eq_dampedOrigin ha hb t s

/-- Joint continuity of `(t, s) ↦ secondOrderFundamentalFun a b t s` on `ℝ × ℝ`. -/
theorem continuous_secondOrderFundamentalFun {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) :
    Continuous (fun p : ℝ × ℝ ↦ secondOrderFundamentalFun a b p.1 p.2) := by
  have h1 := (isSecondOrderDampedMildSol_dampedOriginSol ha hb 1 0).continuous
  have h2 := (isSecondOrderDampedMildSol_dampedOriginSol ha hb 0 1).continuous
  rw [show (fun p : ℝ × ℝ ↦ secondOrderFundamentalFun a b p.1 p.2) = fun p : ℝ × ℝ ↦
      (dampedOriginSol a b 1 0 p.2 * dampedOriginSol a b 0 1 p.1 -
        dampedOriginSol a b 0 1 p.2 * dampedOriginSol a b 1 0 p.1) *
        Real.exp (∫ ξ in (0 : ℝ)..p.2, a ξ) from
    funext fun p ↦ secondOrderFundamentalFun_eq_dampedOrigin ha hb p.1 p.2]
  exact (((h1.comp continuous_snd).mul (h2.comp continuous_fst)).sub
    ((h2.comp continuous_snd).mul (h1.comp continuous_fst))).mul
    ((continuous_exp_integral ha).comp continuous_snd)

/-- Continuity of `t ↦ secondOrderFundamentalFun a b t s`. -/
theorem secondOrderFundamentalFun_continuous_fst {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (s : ℝ) :
    Continuous (fun t ↦ secondOrderFundamentalFun a b t s) :=
  (isSecondOrderDampedMildSol_secondOrderFundamentalFun ha hb s).continuous

/-- Continuity of `s ↦ secondOrderFundamentalFun a b t s`. -/
theorem secondOrderFundamentalFun_continuous_snd {a b : ℝ → ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (t : ℝ) :
    Continuous (fun s ↦ secondOrderFundamentalFun a b t s) := by
  have h1 := (isSecondOrderDampedMildSol_dampedOriginSol ha hb 1 0).continuous
  have h2 := (isSecondOrderDampedMildSol_dampedOriginSol ha hb 0 1).continuous
  rw [show (fun s ↦ secondOrderFundamentalFun a b t s) = fun s ↦
      (dampedOriginSol a b 1 0 s * dampedOriginSol a b 0 1 t -
        dampedOriginSol a b 0 1 s * dampedOriginSol a b 1 0 t) *
        Real.exp (∫ ξ in (0 : ℝ)..s, a ξ) from
    funext fun s ↦ secondOrderFundamentalFun_eq_dampedOrigin ha hb t s]
  exact ((h1.mul continuous_const).sub (h2.mul continuous_const)).mul (continuous_exp_integral ha)

/-- Absolute continuity of `s ↦ secondOrderFundamentalFun a b t s` on compact intervals. -/
theorem secondOrderFundamentalFun_absolutelyContinuousOnInterval_snd {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (t c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun s ↦ secondOrderFundamentalFun a b t s) c d := by
  have h1 :=
    ac_of_contDiff_Icc (isSecondOrderDampedMildSol_dampedOriginSol ha hb 1 0).contDiff c d
  have h2 :=
    ac_of_contDiff_Icc (isSecondOrderDampedMildSol_dampedOriginSol ha hb 0 1).contDiff c d
  rw [show (fun s ↦ secondOrderFundamentalFun a b t s) = fun s ↦
      (dampedOriginSol a b 0 1 t • dampedOriginSol a b 1 0 s -
        dampedOriginSol a b 1 0 t • dampedOriginSol a b 0 1 s) *
        Real.exp (∫ ξ in (0 : ℝ)..s, a ξ) from funext fun s ↦ by
    rw [secondOrderFundamentalFun_eq_dampedOrigin ha hb t s]; simp only [smul_eq_mul]; ring]
  exact ((h1.const_smul (dampedOriginSol a b 0 1 t)).sub
    (h2.const_smul (dampedOriginSol a b 1 0 t))).mul (ac_exp_integral ha 0 c d)

/-- Interval integrability of `s ↦ secondOrderFundamentalFun a b t s` on `c..d`. -/
theorem secondOrderFundamentalFun_intervalIntegrable_snd {a b : ℝ → ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (t c d : ℝ) :
    IntervalIntegrable (fun s ↦ secondOrderFundamentalFun a b t s) volume c d :=
  (secondOrderFundamentalFun_continuous_snd ha hb t).intervalIntegrable c d

end WronskianAndCauchySol

/-! ### 5. Cramer Variation-of-Parameters Representation -/

section VariationOfParameters

private lemma variation_coeff_integral {a b f y v u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (ha : LocallyIntegrable a volume) (hab : t₀ ≤ t₁) (hy₀ : y t₀ = 0) (hv₀ : v t₀ = 0)
    (hy_ac : AbsolutelyContinuousOnInterval y t₀ t₁)
    (hy_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), HasDerivAt y (v s) s)
    (hv_ac : AbsolutelyContinuousOnInterval v t₀ t₁)
    (hode : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), HasDerivAt v (-a s * v s - b s * y s + f s) s)
    (hu : IsSecondOrderDampedMildSol a b 0 u) (ht : t ∈ Icc t₀ t₁) :
    (y t * deriv u t - v t * u t) * Real.exp (∫ ξ in (0 : ℝ)..t, a ξ) =
      ∫ s in t₀..t, (-u s * Real.exp (∫ ξ in (0 : ℝ)..s, a ξ) * f s) := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ ξ in (0 : ℝ)..s, a ξ)
  have hc_ac : AbsolutelyContinuousOnInterval (fun s ↦ (y s * deriv u s - v s * u s) * E s)
      t₀ t₁ := ((hy_ac.mul (hu.absolutelyContinuousOnInterval_deriv hab)).sub
    (hv_ac.mul (ac_of_contDiff_Icc hu.contDiff t₀ t₁))).mul (ac_exp_integral ha 0 t₀ t₁)
  have hc_d : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt (fun s ↦ (y s * deriv u s - v s * u s) * E s) (-u s * E s * f s) s := by
    filter_upwards [hy_deriv, hode, ae_restrict_of_ae (μ := volume) hu.ae_hasDerivAt_deriv,
      ae_hasDerivAt_exp_integral ha t₀ t₁ 0 hab] with s hys hvs hdus hEs
    refine (((hys.mul (by simpa only [Pi.zero_apply, add_zero] using hdus)).sub
      (hvs.mul (hu.hasDerivAt s))).mul hEs).congr_deriv ?_
    dsimp only [E, Pi.sub_apply, Pi.mul_apply]; ring
  have hftc := integral_eq_sub_of_ac_Icc ht.1 ht.2 hab hc_ac hc_d
  rw [hy₀, hv₀] at hftc; simp only [zero_mul, sub_self, sub_zero] at hftc; exact hftc.symm

/-- **Cramer variation-of-parameters representation (AC form)** on `[t₀, t₁]`. -/
theorem eq_intervalIntegral_secondOrderFundamentalFun_of_ac {a b f y v : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hab : t₀ ≤ t₁)
    (hy₀ : y t₀ = 0) (hv₀ : v t₀ = 0) (hy_ac : AbsolutelyContinuousOnInterval y t₀ t₁)
    (hy_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), HasDerivAt y (v s) s)
    (hv_ac : AbsolutelyContinuousOnInterval v t₀ t₁) (hf_int : IntegrableOn f (Icc t₀ t₁))
    (hode : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), HasDerivAt v (-a s * v s - b s * y s + f s) s) :
    ∀ t ∈ Icc t₀ t₁, y t = ∫ s in t₀..t, secondOrderFundamentalFun a b t s * f s := by
  let u₁ := dampedOriginSol a b 1 0; let u₂ := dampedOriginSol a b 0 1
  have hu₁ := isSecondOrderDampedMildSol_dampedOriginSol ha hb 1 0
  have hu₂ := isSecondOrderDampedMildSol_dampedOriginSol ha hb 0 1
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ ξ in (0 : ℝ)..s, a ξ)
  have hg₁ : Continuous (fun s ↦ -u₂ s * E s) :=
    (continuous_neg.comp hu₂.continuous).mul (continuous_exp_integral ha)
  have hg₂ : Continuous (fun s ↦ u₁ s * E s) := hu₁.continuous.mul (continuous_exp_integral ha)
  intro t ht
  have hc₁ := variation_coeff_integral ha hab hy₀ hv₀ hy_ac hy_deriv hv_ac hode hu₂ ht
  have hc₂ : (u₁ t * v t - deriv u₁ t * y t) * E t = ∫ s in t₀..t, (u₁ s * E s * f s) := by
    rw [show (u₁ t * v t - deriv u₁ t * y t) * E t = -((y t * deriv u₁ t - v t * u₁ t) * E t) by
        ring, variation_coeff_integral ha hab hy₀ hv₀ hy_ac hy_deriv hv_ac hode hu₁ ht,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [E]; ring
  have hW_E : secondOrderWronskian a b t * E t = 1 := by
    rw [secondOrderWronskian_eq_exp ha hb t]; simp only [E, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
  have hy_comb : y t = (y t * deriv u₂ t - v t * u₂ t) * E t * u₁ t +
      (u₁ t * v t - deriv u₁ t * y t) * E t * u₂ t := by
    have halg : (y t * deriv u₂ t - v t * u₂ t) * E t * u₁ t +
        (u₁ t * v t - deriv u₁ t * y t) * E t * u₂ t =
        y t * (secondOrderWronskian a b t * E t) := by
      rw [secondOrderWronskian_apply_eq]; ring
    rw [halg, hW_E, mul_one]
  have hf_ii : IntervalIntegrable f volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right ht.2))
  rw [hy_comb, hc₁, hc₂, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
      ((hf_ii.continuousOn_mul hg₁.continuousOn).mul_const (u₁ t))
      ((hf_ii.continuousOn_mul hg₂.continuousOn).mul_const (u₂ t))]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [secondOrderFundamentalFun_eq_dampedOrigin ha hb t s]; dsimp only [E, u₁, u₂]; ring

/-- **Cramer variation-of-parameters representation** on `[t₀, t₁]`. -/
theorem eq_intervalIntegral_secondOrderFundamentalFun {a b f y v : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume) (hab : t₀ ≤ t₁)
    (hy₀ : y t₀ = 0) (hv₀ : v t₀ = 0)
    (hy_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (v t) (Icc t₀ t₁) t)
    (hv_ac : AbsolutelyContinuousOnInterval v t₀ t₁) (hf_int : IntegrableOn f (Icc t₀ t₁))
    (hode : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), HasDerivAt v (-a s * v s - b s * y s + f s) s) :
    ∀ t ∈ Icc t₀ t₁, y t = ∫ s in t₀..t, secondOrderFundamentalFun a b t s * f s := by
  have hv_int : IntegrableOn v (Icc t₀ t₁) :=
    (uIcc_of_le hab ▸ hv_ac.continuousOn).integrableOn_Icc
  have hy_ac_ae := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := y) hab hv_int).2 fun t ht ↦ by
      have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs ↦ ((hy_deriv s (hsub hs)).mono hsub).continuousWithinAt)
        (fun s hs ↦ (hy_deriv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hv_int.mono_set hsub))]
  exact eq_intervalIntegral_secondOrderFundamentalFun_of_ac ha hb hab hy₀ hv₀
    hy_ac_ae.1 hy_ac_ae.2 hv_ac hf_int hode

/-- **Variation-of-parameters representation** for global damped mild solutions vanishing with
zero derivative at `t₀`. -/
theorem eq_intervalIntegral_secondOrderFundamentalFun_of_isSecondOrderDampedMildSol
    {a b f y : ℝ → ℝ} {t₀ t : ℝ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume) (hy : IsSecondOrderDampedMildSol a b f y)
    (hy₀ : y t₀ = 0) (hdy₀ : deriv y t₀ = 0) (ht : t₀ ≤ t) :
    y t = ∫ s in t₀..t, secondOrderFundamentalFun a b t s * f s := by
  have hf_loc : LocallyIntegrable f volume :=
    (show f = (fun s ↦ -a s * deriv y s - b s * y s + f s) +
        fun s ↦ a s * deriv y s + b s * y s from by ext s; simp only [Pi.add_apply]; ring) ▸
      hy.locallyIntegrable_rhs.add
        ((ha.mul_continuous hy.continuous_deriv).add (hb.mul_continuous hy.continuous))
  exact eq_intervalIntegral_secondOrderFundamentalFun_of_ac ha hb ht hy₀ hdy₀
    (ac_of_contDiff_Icc hy.contDiff t₀ t) (Eventually.of_forall fun s ↦ hy.hasDerivAt s)
    (hy.absolutelyContinuousOnInterval_deriv ht) (hf_loc.integrableOn_isCompact isCompact_Icc)
    (ae_restrict_of_ae hy.ae_hasDerivAt_deriv) t (right_mem_Icc.mpr ht)

end VariationOfParameters

end ODE

end
