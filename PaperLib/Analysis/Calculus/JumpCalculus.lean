/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Convex.Recession.Constant

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Piecewise-$C^1$ Moving-Curve Jump Calculus, Dipoles, and Recession Slopes

This module develops one-dimensional jump and midpoint-average algebra, differentiation and
integration by parts along moving discontinuity curves with Dirac weights and dipole terms,
smooth compactly supported bump and dipole test-function separation on open intervals, finite
asymptotic recession slopes for convex, concave, and differentiable functions, and mollifier
Dirac-concentration limits.

## Main declarations

* `jumpVal`, `avgVal`, `jumpVal_mul`, `jumpVal_sq`: jump `[g] = gR - gL` and midpoint average
  `(gL + gR) / 2` algebra, including the Rankine–Hugoniot product jump identity.
* `heavisideStep`, `piecewiseCurveFun`, `intervalIntegral_piecewiseCurveFun_eq`,
  `integral_piecewiseCurveFun_mul_eq_of_support_subset`: Heaviside step `1_{[0, ∞)}` and piecewise
  trace across a moving curve `x = X(t)`.
* `hasDerivAt_piecewisePairing_add_dirac`, `integral_time_piecewisePairing_add_dirac_eq`,
  `integral_space_piecewise_mul_deriv_eq`: bivariate piecewise-$C^1$ moving-curve Leibniz
  differentiation and space-time integration by parts via `MovingBoundaryLeibniz`.
* `exists_contDiff_tsupport_subset_Ioo_zero_deriv_ge`,
  `exists_contDiff_tsupport_subset_Ioo_one_deriv_zero`, `dipole_eq_zero_of_bound`,
  `abs_le_of_dipole_dirac_bound`, `dipole_and_dirac_eq_zero_of_eq_zero`: smooth compactly
  supported bump and dipole test-function separation on `(a, b)`.
* `ConcaveOn.secant_anti`, `tendsto_div_atTop_of_convexOn_bddAbove`,
  `tendsto_div_atTop_of_convexOn`, `tendsto_div_atTop_of_concaveOn_bddBelow`,
  `tendsto_div_atTop_of_concaveOn`, `tendsto_div_atTop_of_hasDerivAt_tendsto`,
  `tendsto_div_atTop_of_concaveOn_hasDerivAt_bddBelow`: secant-slope monotonicity and finite
  asymptotic recession slopes `lim_{u → +∞} f(u) / u`, bridged to `TauCeti.recessionConstant`.
* `tendsto_integral_mollifier_recession`, `tendsto_integral_mollifier_recession_continuous`:
  mollifier Dirac concentration limit for nonnegative normalized compactly supported continuous
  kernels as `ε → 0⁺`.
* `exists_jumpVal_mul_ne_zero`, `hasDerivAt_piecewisePairing_add_dirac_witness`,
  `not_dipole_bound_witness`, `tendsto_div_atTop_concave_witness`,
  `not_exists_tendsto_div_atTop_sq`, `tendsto_integral_mollifier_recession_bump_witness`:
  `[Nontrivial]` non-vacuity and sharpness witnesses.

## References

* Mobolaji Williams, *Large W limit of the knapsack problem*, arXiv:2107.14080 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Pointwise

/-! ### 1. Jump and Midpoint-Average Algebra, Heaviside Step, and Piecewise Curves -/

section JumpAverageAlgebra

/-- Jump `gR - gL` across a discontinuity from left trace `gL` to right trace `gR`. -/
def jumpVal {E : Type*} [Sub E] (gL gR : E) : E := gR - gL

theorem jumpVal_def {E : Type*} [Sub E] (gL gR : E) : jumpVal gL gR = gR - gL := rfl

@[simp, grind =]
theorem jumpVal_self {E : Type*} [AddGroup E] (g : E) : jumpVal g g = 0 := sub_self g

theorem jumpVal_swap {E : Type*} [AddCommGroup E] (gL gR : E) :
    jumpVal gR gL = -jumpVal gL gR := (neg_sub gR gL).symm

@[simp]
theorem jumpVal_neg {E : Type*} [AddCommGroup E] (gL gR : E) :
    jumpVal (-gL) (-gR) = -jumpVal gL gR := by rw [jumpVal_def, jumpVal_def]; abel

theorem jumpVal_add {E : Type*} [AddCommGroup E] (g₁L g₁R g₂L g₂R : E) :
    jumpVal (g₁L + g₂L) (g₁R + g₂R) = jumpVal g₁L g₁R + jumpVal g₂L g₂R := by
  rw [jumpVal_def, jumpVal_def, jumpVal_def]; abel

theorem jumpVal_sub {E : Type*} [AddCommGroup E] (g₁L g₁R g₂L g₂R : E) :
    jumpVal (g₁L - g₂L) (g₁R - g₂R) = jumpVal g₁L g₁R - jumpVal g₂L g₂R := by
  rw [jumpVal_def, jumpVal_def, jumpVal_def]; abel

@[simp]
theorem jumpVal_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (c : R) (gL gR : E) :
    jumpVal (c • gL) (c • gR) = c • jumpVal gL gR := (smul_sub c gR gL).symm

theorem jumpVal_const_add {E : Type*} [AddCommGroup E] (c gL gR : E) :
    jumpVal (c + gL) (c + gR) = jumpVal gL gR := add_sub_add_left_eq_sub gR gL c

@[simp]
theorem jumpVal_eq_zero_iff {E : Type*} [AddGroup E] {gL gR : E} :
    jumpVal gL gR = 0 ↔ gL = gR := by rw [jumpVal_def, sub_eq_zero, eq_comm]

theorem _root_.LinearMap.map_jumpVal {R E F : Type*} [Ring R] [AddCommGroup E] [AddCommGroup F]
    [Module R E] [Module R F] (L : E →ₗ[R] F) (gL gR : E) :
    L (jumpVal gL gR) = jumpVal (L gL) (L gR) := map_sub L gR gL

/-- Midpoint average `(2 : ℝ)⁻¹ • (gL + gR)` across a discontinuity. -/
def avgVal {E : Type*} [Add E] [SMul ℝ E] (gL gR : E) : E := (2 : ℝ)⁻¹ • (gL + gR)

theorem avgVal_def {E : Type*} [Add E] [SMul ℝ E] (gL gR : E) :
    avgVal gL gR = (2 : ℝ)⁻¹ • (gL + gR) := rfl

theorem avgVal_comm {E : Type*} [AddCommMonoid E] [SMul ℝ E] (gL gR : E) :
    avgVal gL gR = avgVal gR gL := by rw [avgVal_def, avgVal_def, add_comm]

@[simp, grind =]
theorem avgVal_self {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E) :
    avgVal g g = g := by rw [avgVal_def, ← two_smul ℝ g, smul_smul]; norm_num

@[simp]
theorem avgVal_neg {E : Type*} [AddCommGroup E] [Module ℝ E] (gL gR : E) :
    avgVal (-gL) (-gR) = -avgVal gL gR := by rw [avgVal_def, avgVal_def, ← neg_add, smul_neg]

theorem avgVal_add {E : Type*} [AddCommGroup E] [Module ℝ E] (g₁L g₁R g₂L g₂R : E) :
    avgVal (g₁L + g₂L) (g₁R + g₂R) = avgVal g₁L g₁R + avgVal g₂L g₂R := by
  rw [avgVal_def, avgVal_def, avgVal_def, ← smul_add, add_add_add_comm]

theorem avgVal_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (g₁L g₁R g₂L g₂R : E) :
    avgVal (g₁L - g₂L) (g₁R - g₂R) = avgVal g₁L g₁R - avgVal g₂L g₂R := by
  rw [avgVal_def, avgVal_def, avgVal_def, ← smul_sub, add_sub_add_comm]

@[simp]
theorem avgVal_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : ℝ) (gL gR : E) :
    avgVal (c • gL) (c • gR) = c • avgVal gL gR := by
  rw [avgVal_def, avgVal_def, ← smul_add, smul_comm]

theorem avgVal_real (gL gR : ℝ) : avgVal gL gR = (gL + gR) / 2 := by
  rw [avgVal_def, smul_eq_mul, div_eq_inv_mul]

/-- **Rankine–Hugoniot product jump identity** in any real associative algebra `A`:
`[g₁ g₂] = \overline{g}₁ [g₂] + [g₁] \overline{g}₂`. -/
theorem jumpVal_mul {A : Type*} [Ring A] [Algebra ℝ A] (g₁L g₁R g₂L g₂R : A) :
    jumpVal (g₁L * g₂L) (g₁R * g₂R) =
      avgVal g₁L g₁R * jumpVal g₂L g₂R + jumpVal g₁L g₁R * avgVal g₂L g₂R := by
  rw [jumpVal_def, jumpVal_def, jumpVal_def, avgVal_def, avgVal_def,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
  have halg : (g₁L + g₁R) * (g₂R - g₂L) + (g₁R - g₁L) * (g₂L + g₂R) =
      (2 : ℝ) • (g₁R * g₂R - g₁L * g₂L) := by
    rw [two_smul]; simp only [mul_sub, sub_mul, add_mul, mul_add]; abel
  rw [halg, smul_smul]; norm_num

/-- **Quadratic jump identity** in a commutative real algebra: `[g²] = 2 * \overline{g} * [g]`. -/
theorem jumpVal_sq {A : Type*} [CommRing A] [Algebra ℝ A] (gL gR : A) :
    jumpVal (gL ^ 2) (gR ^ 2) = 2 * (avgVal gL gR * jumpVal gL gR) := by
  rw [sq, sq, jumpVal_mul, mul_comm (jumpVal gL gR) (avgVal gL gR), ← two_mul]

/-- Right-continuous Heaviside step function `1_{[0, ∞)} : ℝ → ℝ`. -/
def heavisideStep (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem heavisideStep_def (x : ℝ) : heavisideStep x = if 0 ≤ x then 1 else 0 := rfl

theorem heavisideStep_eq_indicator : heavisideStep = Set.indicator (Ici (0 : ℝ)) 1 := rfl

@[simp, grind =]
theorem heavisideStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideStep x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem heavisideStep_of_neg {x : ℝ} (hx : x < 0) : heavisideStep x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

theorem heavisideStep_nonneg (x : ℝ) : 0 ≤ heavisideStep x := by
  rw [heavisideStep_def]; split_ifs <;> norm_num

theorem heavisideStep_le_one (x : ℝ) : heavisideStep x ≤ 1 := by
  rw [heavisideStep_def]; split_ifs <;> norm_num

theorem measurable_heavisideStep : Measurable heavisideStep :=
  measurable_one.indicator measurableSet_Ici

theorem heavisideStep_add_heavisideStep_neg_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    heavisideStep x + heavisideStep (-x) = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [heavisideStep_of_neg h, heavisideStep_of_nonneg (neg_nonneg.mpr h.le), zero_add]
  · rw [heavisideStep_of_nonneg h.le, heavisideStep_of_neg (neg_neg_of_pos h), add_zero]

/-- Piecewise trace across a moving curve `x = X(t)`: `gL t x` for `x < X t`, `gR t x` for
`X t ≤ x`. -/
def piecewiseCurveFun {E : Type*} (X : ℝ → ℝ) (gL gR : ℝ → ℝ → E) (t x : ℝ) : E :=
  if x < X t then gL t x else gR t x

theorem piecewiseCurveFun_def {E : Type*} (X : ℝ → ℝ) (gL gR : ℝ → ℝ → E) (t x : ℝ) :
    piecewiseCurveFun X gL gR t x = if x < X t then gL t x else gR t x := rfl

@[simp, grind =]
theorem piecewiseCurveFun_of_lt {E : Type*} {X : ℝ → ℝ} {gL gR : ℝ → ℝ → E} {t x : ℝ}
    (hx : x < X t) : piecewiseCurveFun X gL gR t x = gL t x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem piecewiseCurveFun_of_le {E : Type*} {X : ℝ → ℝ} {gL gR : ℝ → ℝ → E} {t x : ℝ}
    (hx : X t ≤ x) : piecewiseCurveFun X gL gR t x = gR t x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Pointwise representation of `piecewiseCurveFun` via `heavisideStep`. -/
theorem piecewiseCurveFun_eq_heavisideStep {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℝ → ℝ) (gL gR : ℝ → ℝ → E) (t x : ℝ) :
    piecewiseCurveFun X gL gR t x =
      (1 - heavisideStep (x - X t)) • gL t x + heavisideStep (x - X t) • gR t x := by
  by_cases hx : x < X t
  · rw [piecewiseCurveFun_of_lt hx, heavisideStep_of_neg (sub_neg.mpr hx), sub_zero, one_smul,
      zero_smul, add_zero]
  · rw [piecewiseCurveFun_of_le (not_lt.mp hx), heavisideStep_of_nonneg (sub_nonneg.mpr
      (not_lt.mp hx)), sub_self, zero_smul, one_smul, zero_add]

/-- Interval integral of `piecewiseCurveFun` over `A..B` splits at `X t ∈ [A, B]`. -/
theorem intervalIntegral_piecewiseCurveFun_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → ℝ} {gL gR : ℝ → ℝ → E} {A B t : ℝ} (hX : X t ∈ Icc A B)
    (hgL : IntervalIntegrable (gL t) volume A (X t))
    (hgR : IntervalIntegrable (gR t) volume (X t) B) :
    ∫ x in A..B, piecewiseCurveFun X gL gR t x =
      (∫ x in A..(X t), gL t x) + ∫ x in (X t)..B, gR t x := by
  have heqL : ∀ᵐ x ∂volume, x ∈ Ioc A (X t) → piecewiseCurveFun X gL gR t x = gL t x :=
    (ae_iff.mpr (by simp [measure_singleton])).mono fun _ hx hmem ↦
      piecewiseCurveFun_of_lt (hmem.2.lt_of_ne hx)
  have heqR : (Ioc (X t) B).EqOn (piecewiseCurveFun X gL gR t) (gR t) :=
    fun _ hx ↦ piecewiseCurveFun_of_le hx.1.le
  have hintL : IntervalIntegrable (piecewiseCurveFun X gL gR t) volume A (X t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.1).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.1).mp hgL).congr_fun_ae
        ((ae_restrict_iff' measurableSet_Ioc).mpr (heqL.mono fun _ h hx ↦ (h hx).symm)))
  have hintR : IntervalIntegrable (piecewiseCurveFun X gL gR t) volume (X t) B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.2).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.2).mp hgR).congr_fun
        heqR.symm measurableSet_Ioc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR,
    intervalIntegral.integral_of_le hX.1, intervalIntegral.integral_of_le hX.1,
    intervalIntegral.integral_of_le hX.2, intervalIntegral.integral_of_le hX.2,
    setIntegral_congr_ae measurableSet_Ioc heqL, setIntegral_congr_fun measurableSet_Ioc heqR]

/-- On `ℝ`, integrating `piecewiseCurveFun X gL gR t x * φ x` for `φ` supported in `[A, B]`
splits into moving-boundary integrals on `A..(X t)` and `(X t)..B`. -/
theorem integral_piecewiseCurveFun_mul_eq_of_support_subset {X : ℝ → ℝ} {gL gR : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ} {A B t : ℝ} (hX : X t ∈ Icc A B) (hφ : ∀ x, x ∉ Icc A B → φ x = 0)
    (hgL : IntervalIntegrable (fun x ↦ gL t x * φ x) volume A (X t))
    (hgR : IntervalIntegrable (fun x ↦ gR t x * φ x) volume (X t) B) :
    ∫ x, piecewiseCurveFun X gL gR t x * φ x =
      (∫ x in A..(X t), gL t x * φ x) + ∫ x in (X t)..B, gR t x * φ x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc A B)
      (fun x hx ↦ by rw [hφ x hx, mul_zero]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hX.1.trans hX.2)]
  have hmul : (fun x ↦ piecewiseCurveFun X gL gR t x * φ x) =
      piecewiseCurveFun X (fun τ y ↦ gL τ y * φ y) (fun τ y ↦ gR τ y * φ y) t := by
    ext x
    by_cases hx : x < X t
    · simp [hx]
    · simp [not_lt.mp hx]
  rw [hmul]
  exact intervalIntegral_piecewiseCurveFun_eq hX hgL hgR

end JumpAverageAlgebra

/-! ### 2. Bivariate Piecewise-$C^1$ Moving-Curve Integration by Parts & Dirac Derivative -/

section MovingCurveJumpIBP

private lemma continuousOn_swap_mul {g φ : ℝ → ℝ → ℝ} {A B t₁ t₂ a b : ℝ}
    (hsub : Icc a b ⊆ Icc t₁ t₂) (hg : ContinuousOn (Function.uncurry g) (Icc t₁ t₂ ×ˢ Icc A B))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc t₁ t₂ ×ˢ Icc A B)) :
    ContinuousOn (Function.uncurry (fun x t ↦ g t x * φ t x)) (Icc A B ×ˢ Icc a b) :=
  (hg.mul hφ).comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hsub hp.2, hp.1⟩

private lemma continuousOn_swap_mul_add_mul {g gt φ φt : ℝ → ℝ → ℝ} {A B t₁ t₂ a b : ℝ}
    (hsub : Icc a b ⊆ Icc t₁ t₂) (hg : ContinuousOn (Function.uncurry g) (Icc t₁ t₂ ×ˢ Icc A B))
    (hgt : ContinuousOn (Function.uncurry gt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc t₁ t₂ ×ˢ Icc A B))
    (hφt : ContinuousOn (Function.uncurry φt) (Icc t₁ t₂ ×ˢ Icc A B)) :
    ContinuousOn (Function.uncurry (fun x t ↦ gt t x * φ t x + g t x * φt t x))
      (Icc A B ×ˢ Icc a b) :=
  (continuousOn_swap_mul hsub hgt hφ).add (continuousOn_swap_mul hsub hg hφt)

/-- **Piecewise-$C^1$ moving-curve pairing differentiation with Dirac term**: differentiates
`t ↦ (∫ x in A..(X t), gL t x * φ t x) + (∫ x in (X t)..B, gR t x * φ t x) + w t * φ t (X t)`
at `t₀ ∈ (t₁, t₂)` via `MovingBoundaryLeibniz`, yielding interior derivatives, boundary jump
`(-X'(t₀) * [g](t₀)) * φ(t₀, X(t₀))`, weight derivative `w'(t₀) * φ(t₀, X(t₀))`, and dipole
`w(t₀) * ∂ₜ φ(t₀, X(t₀)) + w(t₀) * X'(t₀) * ∂ₓ φ(t₀, X(t₀))`. -/
theorem hasDerivAt_piecewisePairing_add_dirac
    {gL gLt gR gRt φ φt φx : ℝ → ℝ → ℝ} {X w : ℝ → ℝ} {A B t₁ t₂ t₀ X' w' : ℝ}
    (ht₀ : t₀ ∈ Ioo t₁ t₂)
    (hgL : ContinuousOn (Function.uncurry gL) (Icc t₁ t₂ ×ˢ Icc A B))
    (hgLt : ContinuousOn (Function.uncurry gLt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hgR : ContinuousOn (Function.uncurry gR) (Icc t₁ t₂ ×ˢ Icc A B))
    (hgRt : ContinuousOn (Function.uncurry gRt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hdgL : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ gL τ x) (gLt t x) t)
    (hdgR : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ gR τ x) (gRt t x) t)
    (hφ : ContinuousOn (Function.uncurry φ) (Icc t₁ t₂ ×ˢ Icc A B))
    (hφt : ContinuousOn (Function.uncurry φt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, X t₀))
    (hφt_at : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ φ τ x) (φt t x) t)
    (hφx_at : HasDerivAt (fun x ↦ φ t₀ x) (φx t₀ (X t₀)) (X t₀))
    (hX_mem : ∀ᶠ t in 𝓝 t₀, X t ∈ Icc A B) (hX : HasDerivAt X X' t₀) (hw : HasDerivAt w w' t₀) :
    HasDerivAt
      (fun t ↦ (∫ x in A..(X t), gL t x * φ t x) +
        (∫ x in (X t)..B, gR t x * φ t x) + w t * φ t (X t))
      ((∫ x in A..(X t₀), (gLt t₀ x * φ t₀ x + gL t₀ x * φt t₀ x)) +
        (∫ x in (X t₀)..B, (gRt t₀ x * φ t₀ x + gR t₀ x * φt t₀ x)) +
        (-X' * jumpVal (gL t₀ (X t₀)) (gR t₀ (X t₀))) * φ t₀ (X t₀) + w' * φ t₀ (X t₀) +
        (w t₀ * φt t₀ (X t₀) + w t₀ * X' * φx t₀ (X t₀))) t₀ := by
  set δ : ℝ := min (t₀ - t₁) (t₂ - t₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc t₁ t₂ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (t₀ - t₁) (t₂ - t₀)],
      by linarith [ht.2, min_le_right (t₀ - t₁) (t₂ - t₀)]⟩
  have hXt₀ : X t₀ ∈ Icc A B := hX_mem.self_of_nhds
  have hL := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ
    (continuousOn_swap_mul hsub hgL hφ) (continuousOn_swap_mul_add_mul hsub hgL hgLt hφ hφt)
    (fun x hx t ht ↦ (hdgL t (hsub ht) x hx).mul (hφt_at t (hsub ht) x hx))
    ⟨le_rfl, hXt₀.1.trans hXt₀.2⟩ hX_mem hX
  have hR := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn hδ
    (continuousOn_swap_mul hsub hgR hφ) (continuousOn_swap_mul_add_mul hsub hgR hgRt hφ hφt)
    (fun x hx t ht ↦ (hdgR t (hsub ht) x hx).mul (hφt_at t (hsub ht) x hx))
    ⟨hXt₀.1.trans hXt₀.2, le_rfl⟩ hX_mem hX
  have hφ_swap : DifferentiableAt ℝ (Function.uncurry (fun x t ↦ φ t x)) (X t₀, t₀) := by
    change DifferentiableAt ℝ (Function.uncurry φ ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (X t₀, t₀)
    exact hφ_diff.comp (X t₀, t₀) (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).differentiableAt
  have hφ_comp := hasDerivAt_comp_moving_interface hφ_swap hφx_at
    (hφt_at t₀ (Ioo_subset_Icc_self ht₀) (X t₀) hXt₀) hX
  refine ((hL.add hR).add (hw.mul hφ_comp)).congr_deriv ?_
  rw [jumpVal_def]; ring

private lemma piecewisePairing_eq_zero_of_eq_zero {gL gR : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {X w A B t : ℝ}
    (hA : A ∈ Icc A B) (hB : B ∈ Icc A B) (hX : X ∈ Icc A B) (hφ : ∀ x ∈ Icc A B, φ x = 0) :
    (∫ x in A..X, gL t x * φ x) + (∫ x in X..B, gR t x * φ x) + w * φ X = 0 := by
  have hL : ∫ x in A..X, gL t x * φ x = ∫ _ in A..X, (0 : ℝ) :=
    intervalIntegral.integral_congr fun x hx ↦ by rw [hφ x (uIcc_subset_Icc hA hX hx), mul_zero]
  have hR : ∫ x in X..B, gR t x * φ x = ∫ _ in X..B, (0 : ℝ) :=
    intervalIntegral.integral_congr fun x hx ↦ by rw [hφ x (uIcc_subset_Icc hX hB hx), mul_zero]
  rw [hL, hR, hφ X hX]; simp

/-- **Space-time moving-curve FTC integration by parts**: if `φ` vanishes at `t₁` and `t₂` on
`[A, B]`, integrating the moving-curve pairing derivative over `[t₁, t₂]` yields `0`. -/
theorem integral_time_piecewisePairing_add_dirac_eq
    {gL gLt gR gRt φ φt φx : ℝ → ℝ → ℝ} {X X' w w' : ℝ → ℝ} {A B t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hgL : ContinuousOn (Function.uncurry gL) (Icc t₁ t₂ ×ˢ Icc A B))
    (hgLt : ContinuousOn (Function.uncurry gLt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hgR : ContinuousOn (Function.uncurry gR) (Icc t₁ t₂ ×ˢ Icc A B))
    (hgRt : ContinuousOn (Function.uncurry gRt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hdgL : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ gL τ x) (gLt t x) t)
    (hdgR : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ gR τ x) (gRt t x) t)
    (hφ : ContinuousOn (Function.uncurry φ) (Icc t₁ t₂ ×ˢ Icc A B))
    (hφt : ContinuousOn (Function.uncurry φt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hφ_diff : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (Function.uncurry φ) (t, X t))
    (hφt_at : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ φ τ x) (φt t x) t)
    (hφx_at : ∀ t ∈ Ioo t₁ t₂, HasDerivAt (fun x ↦ φ t x) (φx t (X t)) (X t))
    (hφx_cont : ContinuousOn (fun t ↦ φx t (X t)) (Icc t₁ t₂))
    (hφ_t₁ : ∀ x ∈ Icc A B, φ t₁ x = 0) (hφ_t₂ : ∀ x ∈ Icc A B, φ t₂ x = 0)
    (hX_mem : MapsTo X (Icc t₁ t₂) (Icc A B)) (hX_cont : ContinuousOn X (Icc t₁ t₂))
    (hX' : ContinuousOn X' (Icc t₁ t₂)) (hdX : ∀ t ∈ Ioo t₁ t₂, HasDerivAt X (X' t) t)
    (hw_cont : ContinuousOn w (Icc t₁ t₂)) (hw' : ContinuousOn w' (Icc t₁ t₂))
    (hdw : ∀ t ∈ Ioo t₁ t₂, HasDerivAt w (w' t) t) :
    ∫ t in t₁..t₂,
      ((∫ x in A..(X t), (gLt t x * φ t x + gL t x * φt t x)) +
        (∫ x in (X t)..B, (gRt t x * φ t x + gR t x * φt t x)) +
        (-X' t * jumpVal (gL t (X t)) (gR t (X t))) * φ t (X t) + w' t * φ t (X t) +
        (w t * φt t (X t) + w t * X' t * φx t (X t))) = 0 := by
  have ht₁ : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht₁₂⟩
  have ht₂ : t₂ ∈ Icc t₁ t₂ := ⟨ht₁₂, le_rfl⟩
  have hA : A ∈ Icc A B := ⟨le_rfl, (hX_mem ht₁).1.trans (hX_mem ht₁).2⟩
  have hB : B ∈ Icc A B := ⟨(hX_mem ht₁).1.trans (hX_mem ht₁).2, le_rfl⟩
  have htr : ContinuousOn (fun t ↦ (t, X t)) (Icc t₁ t₂) := continuousOn_id.prodMk hX_cont
  have hmaps : MapsTo (fun t ↦ (t, X t)) (Icc t₁ t₂) (Icc t₁ t₂ ×ˢ Icc A B) :=
    fun _ ht ↦ ⟨ht, hX_mem ht⟩
  have hφ_tr := hφ.comp htr hmaps
  have hP_cont : ContinuousOn (fun t ↦ (∫ x in A..(X t), gL t x * φ t x) +
      (∫ x in (X t)..B, gR t x * φ t x) + w t * φ t (X t)) (Icc t₁ t₂) :=
    ((intervalIntegral.continuousOn_integral_of_continuousOn
      (continuousOn_swap_mul Subset.rfl hgL hφ) continuousOn_const hX_cont
      (fun _ _ ↦ hA) hX_mem).add
      (intervalIntegral.continuousOn_integral_of_continuousOn
        (continuousOn_swap_mul Subset.rfl hgR hφ) hX_cont continuousOn_const
        hX_mem (fun _ _ ↦ hB))).add (hw_cont.mul hφ_tr)
  have hP'_cont : ContinuousOn (fun t ↦
      (∫ x in A..(X t), (gLt t x * φ t x + gL t x * φt t x)) +
        (∫ x in (X t)..B, (gRt t x * φ t x + gR t x * φt t x)) +
        (-X' t * jumpVal (gL t (X t)) (gR t (X t))) * φ t (X t) + w' t * φ t (X t) +
        (w t * φt t (X t) + w t * X' t * φx t (X t))) (Icc t₁ t₂) := by
    have hI1 := intervalIntegral.continuousOn_integral_of_continuousOn
      (continuousOn_swap_mul_add_mul Subset.rfl hgL hgLt hφ hφt)
      continuousOn_const hX_cont (fun _ _ ↦ hA) hX_mem
    have hI2 := intervalIntegral.continuousOn_integral_of_continuousOn
      (continuousOn_swap_mul_add_mul Subset.rfl hgR hgRt hφ hφt)
      hX_cont continuousOn_const hX_mem (fun _ _ ↦ hB)
    have hj : ContinuousOn (fun t ↦ jumpVal (gL t (X t)) (gR t (X t))) (Icc t₁ t₂) := by
      simp_rw [jumpVal_def]; exact (hgR.comp htr hmaps).sub (hgL.comp htr hmaps)
    exact (((hI1.add hI2).add ((hX'.neg.mul hj).mul hφ_tr)).add (hw'.mul hφ_tr)).add
      ((hw_cont.mul (hφt.comp htr hmaps)).add ((hw_cont.mul hX').mul hφx_cont))
  have hderiv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt
      (fun τ ↦ (∫ x in A..(X τ), gL τ x * φ τ x) +
        (∫ x in (X τ)..B, gR τ x * φ τ x) + w τ * φ τ (X τ)) _ t := fun t ht ↦
    hasDerivAt_piecewisePairing_add_dirac ht hgL hgLt hgR hgRt hdgL hdgR hφ hφt (hφ_diff t ht)
      hφt_at (hφx_at t ht)
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ h ↦ hX_mem (Ioo_subset_Icc_self h))
      (hdX t ht) (hdw t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hP_cont hderiv
    (hP'_cont.intervalIntegrable_of_Icc ht₁₂),
    piecewisePairing_eq_zero_of_eq_zero hA hB (hX_mem ht₁) hφ_t₁,
    piecewisePairing_eq_zero_of_eq_zero hA hB (hX_mem ht₂) hφ_t₂, sub_self]

/-- **Spatial piecewise-$C^1$ integration by parts across a jump point `x₀ ∈ [A, B]`**. -/
theorem integral_space_piecewise_mul_deriv_eq
    {gL gLx gR gRx φ φx : ℝ → ℝ} {A B x₀ : ℝ} (hx₀ : x₀ ∈ Icc A B)
    (hgL : ContinuousOn gL (Icc A x₀)) (hgLx : ContinuousOn gLx (Icc A x₀))
    (hdgL : ∀ x ∈ Ioo A x₀, HasDerivAt gL (gLx x) x)
    (hgR : ContinuousOn gR (Icc x₀ B)) (hgRx : ContinuousOn gRx (Icc x₀ B))
    (hdgR : ∀ x ∈ Ioo x₀ B, HasDerivAt gR (gRx x) x)
    (hφ : ContinuousOn φ (Icc A B)) (hφx : ContinuousOn φx (Icc A B))
    (hdφ : ∀ x ∈ Ioo A B, HasDerivAt φ (φx x) x) :
    (∫ x in A..x₀, gL x * φx x) + (∫ x in x₀..B, gR x * φx x) =
      gR B * φ B - gL A * φ A - jumpVal (gL x₀) (gR x₀) * φ x₀ -
        ((∫ x in A..x₀, gLx x * φ x) + (∫ x in x₀..B, gRx x * φ x)) := by
  have hL := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (uIcc_of_le hx₀.1 ▸ hgL) (uIcc_of_le hx₀.1 ▸ (hφ.mono (Icc_subset_Icc_right hx₀.2)))
    (by simpa only [min_eq_left hx₀.1, max_eq_right hx₀.1] using hdgL)
    (by simpa only [min_eq_left hx₀.1, max_eq_right hx₀.1] using fun x hx ↦
      hdφ x (Ioo_subset_Ioo_right hx₀.2 hx))
    (hgLx.intervalIntegrable_of_Icc hx₀.1)
    ((hφx.mono (Icc_subset_Icc_right hx₀.2)).intervalIntegrable_of_Icc hx₀.1)
  have hR := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (uIcc_of_le hx₀.2 ▸ hgR) (uIcc_of_le hx₀.2 ▸ (hφ.mono (Icc_subset_Icc_left hx₀.1)))
    (by simpa only [min_eq_left hx₀.2, max_eq_right hx₀.2] using hdgR)
    (by simpa only [min_eq_left hx₀.2, max_eq_right hx₀.2] using fun x hx ↦
      hdφ x (Ioo_subset_Ioo_left hx₀.1 hx))
    (hgRx.intervalIntegrable_of_Icc hx₀.2)
    ((hφx.mono (Icc_subset_Icc_left hx₀.1)).intervalIntegrable_of_Icc hx₀.2)
  rw [hL, hR, jumpVal_def]; ring

end MovingCurveJumpIBP

/-! ### 3. Smooth Bump & Dipole Test-Function Separation on Open Intervals -/

section DipoleSeparation

private lemma closedBall_subset_Ioo {a b x₀ r : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hr : r ≤ min (x₀ - a) (b - x₀) / 2) : closedBall x₀ r ⊆ Ioo a b := fun x hx ↦ by
  rw [mem_closedBall, Real.dist_eq] at hx
  have hpos := lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)
  have hlt : |x - x₀| < min (x₀ - a) (b - x₀) := by linarith
  exact ⟨by linarith [(abs_lt.mp (hlt.trans_le (min_le_left _ _))).1],
    by linarith [(abs_lt.mp (hlt.trans_le (min_le_right _ _))).2]⟩

/-- **Smooth dipole test function on `(a, b)`**: for any `x₀ ∈ (a, b)` and `M : ℝ`, there exists
`φ ∈ C_c^\infty(a, b)` with `‖φ x‖ ≤ 1`, `φ x₀ = 0`, and `M ≤ deriv φ x₀`. -/
theorem exists_contDiff_tsupport_subset_Ioo_zero_deriv_ge {a b x₀ M : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b ∧
      (∀ x, ‖φ x‖ ≤ 1) ∧ φ x₀ = 0 ∧ M ≤ deriv φ x₀ := by
  set K : ℝ := |M| + 1
  have hK : 0 < K := by positivity
  set r : ℝ := min (min (x₀ - a) (b - x₀) / 2) (1 / K)
  have hr : 0 < r := lt_min (half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)))
    (one_div_pos.mpr hK)
  let β : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let φ : ℝ → ℝ := fun x ↦ (β : ℝ → ℝ) x * (K * (x - x₀))
  have hφ_sub : tsupport φ ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans (β.tsupport_eq ▸ closedBall_subset_Ioo hx₀ (min_le_left _ _))
  have hφ_norm : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
    by_cases hx : r ≤ dist x x₀
    · simp [φ, β.zero_of_le_dist hx]
    · have hdxK : |x - x₀| ≤ 1 / K :=
        (by simpa [Real.dist_eq] using not_le.mp hx : |x - x₀| < r).le.trans (min_le_right _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg β.nonneg, abs_of_pos hK]
      calc (β : ℝ → ℝ) x * (K * |x - x₀|) ≤ 1 * (K * (1 / K)) :=
            mul_le_mul β.le_one (mul_le_mul_of_nonneg_left hdxK hK.le) (by positivity) zero_le_one
        _ = 1 := by field_simp [hK.ne']
  have hφ_deriv : HasDerivAt φ K x₀ :=
    (by simpa using ((hasDerivAt_id' x₀).sub_const x₀).const_mul K :
      HasDerivAt (fun x ↦ K * (x - x₀)) K x₀).congr_of_eventuallyEq
      (β.eventuallyEq_one.mono fun x hx ↦ by simp [φ, hx])
  refine ⟨φ, β.contDiff.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)),
    β.hasCompactSupport.mul_right, hφ_sub, hφ_norm, by simp [φ], ?_⟩
  rw [hφ_deriv.deriv]; exact (le_abs_self M).trans (by linarith)

/-- **Smooth flat-top bump function on `(a, b)`**: for any `x₀ ∈ (a, b)`, there exists
`φ ∈ C_c^\infty(a, b)` with `0 ≤ φ ≤ 1`, `φ x₀ = 1`, and `deriv φ x₀ = 0`. -/
theorem exists_contDiff_tsupport_subset_Ioo_one_deriv_zero {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ φ x₀ = 1 ∧ deriv φ x₀ = 0 := by
  set r : ℝ := min (x₀ - a) (b - x₀) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
  let β : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨β, β.contDiff, β.hasCompactSupport, β.tsupport_eq ▸ closedBall_subset_Ioo hx₀ le_rfl,
    fun x ↦ ⟨β.nonneg, β.le_one⟩, β.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le),
    ((hasDerivAt_const x₀ (1 : ℝ)).congr_of_eventuallyEq β.eventuallyEq_one).deriv⟩

/-- **Dipole vanishing criterion**: if `|c * deriv φ x₀ + d * φ x₀| ≤ C` on all
`φ ∈ C_c^\infty(a, b)` with `‖φ‖_∞ ≤ 1`, then `c = 0`. -/
theorem dipole_eq_zero_of_bound {a b x₀ c d C : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hbound : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → (∀ x, ‖φ x‖ ≤ 1) → |c * deriv φ x₀ + d * φ x₀| ≤ C) :
    c = 0 := by
  by_contra hc
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨φ, hφ_c, hφ_s, hφ_sub, hφ_norm, hφ_x₀, hφ_d⟩ :=
    exists_contDiff_tsupport_subset_Ioo_zero_deriv_ge (M := (|C| + 1) / |c|) hx₀
  have hb := hbound φ hφ_c hφ_s hφ_sub hφ_norm
  rw [hφ_x₀, mul_zero, add_zero, abs_mul] at hb
  have hmul : |C| + 1 ≤ |c| * |deriv φ x₀| := by
    calc |C| + 1 = |c| * ((|C| + 1) / |c|) := by field_simp [hc_pos.ne']
      _ ≤ |c| * |deriv φ x₀| := mul_le_mul_of_nonneg_left (hφ_d.trans (le_abs_self _)) hc_pos.le
  linarith [le_abs_self C]

/-- **Dirac bound extraction**: under `|c * deriv φ x₀ + d * φ x₀| ≤ C` on `C_c^\infty(a, b)`
tests with `‖φ‖_∞ ≤ 1`, we have `|d| ≤ C`. -/
theorem abs_le_of_dipole_dirac_bound {a b x₀ c d C : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hbound : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → (∀ x, ‖φ x‖ ≤ 1) → |c * deriv φ x₀ + d * φ x₀| ≤ C) :
    |d| ≤ C := by
  obtain ⟨φ, hφ_c, hφ_s, hφ_sub, hφ_rng, hφ_x₀, hφ_d⟩ :=
    exists_contDiff_tsupport_subset_Ioo_one_deriv_zero hx₀
  have hφ_norm : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_rng x).1]; exact (hφ_rng x).2
  simpa [hφ_x₀, hφ_d] using hbound φ hφ_c hφ_s hφ_sub hφ_norm

/-- **Simultaneous dipole-Dirac separation**: if `c * deriv φ x₀ + d * φ x₀ = 0` for all
`φ ∈ C_c^\infty(a, b)`, then `c = 0` and `d = 0`. -/
theorem dipole_and_dirac_eq_zero_of_eq_zero {a b x₀ c d : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → c * deriv φ x₀ + d * φ x₀ = 0) :
    c = 0 ∧ d = 0 := by
  have hb : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → (∀ x, ‖φ x‖ ≤ 1) → |c * deriv φ x₀ + d * φ x₀| ≤ 0 :=
    fun φ hc hs hsub _ ↦ by rw [hzero φ hc hs hsub, abs_zero]
  exact ⟨dipole_eq_zero_of_bound hx₀ hb, abs_nonpos_iff.mp (abs_le_of_dipole_dirac_bound hx₀ hb)⟩

end DipoleSeparation

/-! ### 4. Convex/Concave Recession Slopes and Mollifier Concentration Limits -/

section RecessionSlopes

/-- **Concave secant slope antitonicity**: for `f : 𝕜 → 𝕜` concave on `s`, `(f b - f a) / (b - a)`
is antitone in `b ∈ s \ {a}`. -/
theorem _root_.ConcaveOn.secant_anti {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {s : Set 𝕜} {f : 𝕜 → 𝕜} (hf : ConcaveOn 𝕜 s f) {a x y : 𝕜}
    (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≤ y) :
    (f y - f a) / (y - a) ≤ (f x - f a) / (x - a) := by
  have h := hf.neg.secant_mono ha hx hy hxa hya hxy
  simp only [Pi.neg_apply] at h; linear_combination h

private lemma tendsto_atTop_sInf_of_antitoneOn {g : ℝ → ℝ} {u₀ : ℝ}
    (hanti : AntitoneOn g (Ioi u₀)) (hbdd : BddBelow (g '' Ioi u₀)) :
    Tendsto g atTop (𝓝 (sInf (g '' Ioi u₀))) := by
  set S : Set ℝ := g '' Ioi u₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (⟨_, ⟨u₀ + 1, by simp, rfl⟩⟩ : S.Nonempty) (lt_add_of_pos_right (sInf S) hε)
  refine ⟨u₁, fun u hu ↦ ?_⟩
  have hu_gt : u₀ < u := lt_of_lt_of_le hu₁ hu
  have h1 : sInf S ≤ g u := csInf_le hbdd ⟨u, hu_gt, rfl⟩
  have h2 : g u ≤ g u₁ := hanti hu₁ hu_gt hu
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_div_atTop_of_secant_tendsto {f : ℝ → ℝ} {u₀ L : ℝ}
    (hsec : Tendsto (fun u ↦ (f u - f u₀) / (u - u₀)) atTop (𝓝 L)) :
    Tendsto (fun u ↦ f u / u) atTop (𝓝 L) := by
  have hfac : Tendsto (fun u : ℝ ↦ (u - u₀) / u) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun u : ℝ ↦ 1 - u₀ / u) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by field_simp [hu.ne'])
  have hconst : Tendsto (fun u : ℝ ↦ f u₀ / u) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hprod : Tendsto (fun u ↦ f u / u) atTop (𝓝 (1 * L + 0)) := by
    refine ((hfac.mul hsec).add hconst).congr' ?_
    filter_upwards [eventually_gt_atTop (max u₀ 0)] with u hu
    have hu0 : u ≠ 0 := (lt_of_le_of_lt (le_max_right _ _) hu).ne'
    have huu₀ : u - u₀ ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_left _ _) hu).ne'
    field_simp [hu0, huu₀]; ring
  simpa using hprod

/-- **Finite convex recession slope limit** (bounded secant slopes above). -/
theorem tendsto_div_atTop_of_convexOn_bddAbove {f : ℝ → ℝ} {u₀ : ℝ}
    (hf : ConvexOn ℝ (Ici u₀) f)
    (hbdd : BddAbove ((fun u ↦ (f u - f u₀) / (u - u₀)) '' Ioi u₀)) :
    let L := sSup ((fun u ↦ (f u - f u₀) / (u - u₀)) '' Ioi u₀)
    Tendsto (fun u ↦ f u / u) atTop (𝓝 L) ∧ TauCeti.recessionConstant f = (L : EReal) := by
  intro L
  have hanti : AntitoneOn (fun u ↦ -((f u - f u₀) / (u - u₀))) (Ioi u₀) := fun x hx y hy hxy ↦
    neg_le_neg (hf.secant_mono self_mem_Ici hx.le hy.le hx.ne' hy.ne' hxy)
  have hbdd' : BddBelow ((fun u ↦ -((f u - f u₀) / (u - u₀))) '' Ioi u₀) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨-M, by rintro _ ⟨u, hu, rfl⟩; exact neg_le_neg (hM ⟨u, hu, rfl⟩)⟩
  have hneg := (tendsto_atTop_sInf_of_antitoneOn hanti hbdd').neg
  have hset : (fun u ↦ -((f u - f u₀) / (u - u₀))) '' Ioi u₀ =
      -((fun u ↦ (f u - f u₀) / (u - u₀)) '' Ioi u₀) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by simp⟩
    · rintro ⟨u, hu, hx⟩; exact ⟨u, hu, by linarith⟩
  have hinf : -sInf ((fun u ↦ -((f u - f u₀) / (u - u₀))) '' Ioi u₀) = L := by
    rw [hset, Real.sInf_neg, neg_neg]
  rw [hinf] at hneg
  have hlim := tendsto_div_atTop_of_secant_tendsto (by simpa using hneg)
  exact ⟨hlim, TauCeti.recessionConstant_eq_of_tendsto (EReal.tendsto_coe.mpr hlim)⟩

/-- **Finite convex recession slope limit** under an affine upper bound `f(u) ≤ C * u + D`. -/
theorem tendsto_div_atTop_of_convexOn {f : ℝ → ℝ} {u₀ : ℝ}
    (hf : ConvexOn ℝ (Ici u₀) f) (hbound : ∃ C D : ℝ, ∀ u ∈ Ici u₀, f u ≤ C * u + D) :
    ∃ L : ℝ, Tendsto (fun u ↦ f u / u) atTop (𝓝 L) ∧ TauCeti.recessionConstant f = (L : EReal) := by
  obtain ⟨C, D, hCD⟩ := hbound
  have hbdd : BddAbove ((fun u ↦ (f u - f u₀) / (u - u₀)) '' Ioi u₀) := by
    refine ⟨max ((f (u₀ + 1) - f u₀) / ((u₀ + 1) - u₀)) (C + max (C * u₀ + D - f u₀) 0), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u (u₀ + 1) with hle | hlt
    · exact (hf.secant_mono self_mem_Ici (mem_Ici.mpr hu.le) (mem_Ici.mpr (by linarith))
        hu.ne' (by linarith) hle).trans (le_max_left _ _)
    · have hu_pos : 0 < u - u₀ := by linarith
      have hfu := hCD u hu.le
      have hdiv : (f u - f u₀) / (u - u₀) ≤ C + max (C * u₀ + D - f u₀) 0 / (u - u₀) := by
        rw [div_le_iff₀ hu_pos, add_mul, div_mul_cancel₀ _ hu_pos.ne']
        linarith [le_max_left (C * u₀ + D - f u₀) 0]
      exact (hdiv.trans (add_le_add_right
        (div_le_self (le_max_right _ _) (by linarith)) C)).trans (le_max_right _ _)
  exact ⟨_, tendsto_div_atTop_of_convexOn_bddAbove hf hbdd⟩

/-- **Finite concave recession slope limit** (bounded secant slopes below). -/
theorem tendsto_div_atTop_of_concaveOn_bddBelow {f : ℝ → ℝ} {u₀ : ℝ}
    (hf : ConcaveOn ℝ (Ici u₀) f)
    (hbdd : BddBelow ((fun u ↦ (f u - f u₀) / (u - u₀)) '' Ioi u₀)) :
    let L := sInf ((fun u ↦ (f u - f u₀) / (u - u₀)) '' Ioi u₀)
    Tendsto (fun u ↦ f u / u) atTop (𝓝 L) ∧ TauCeti.recessionConstant f = (L : EReal) := by
  intro L
  have hlim := tendsto_div_atTop_of_secant_tendsto <| tendsto_atTop_sInf_of_antitoneOn
    (fun x hx y hy hxy ↦ hf.secant_anti self_mem_Ici hx.le hy.le hx.ne' hy.ne' hxy) hbdd
  exact ⟨hlim, TauCeti.recessionConstant_eq_of_tendsto (EReal.tendsto_coe.mpr hlim)⟩

/-- **Finite concave recession slope limit** under an affine lower bound `C * u + D ≤ f(u)`. -/
theorem tendsto_div_atTop_of_concaveOn {f : ℝ → ℝ} {u₀ : ℝ}
    (hf : ConcaveOn ℝ (Ici u₀) f) (hbound : ∃ C D : ℝ, ∀ u ∈ Ici u₀, C * u + D ≤ f u) :
    ∃ L : ℝ, Tendsto (fun u ↦ f u / u) atTop (𝓝 L) ∧ TauCeti.recessionConstant f = (L : EReal) := by
  obtain ⟨C, D, hCD⟩ := hbound
  obtain ⟨L, hlim, _⟩ := tendsto_div_atTop_of_convexOn hf.neg
    ⟨-C, -D, fun u hu ↦ by simp only [Pi.neg_apply]; linarith [hCD u hu]⟩
  have hlim' : Tendsto (fun u ↦ f u / u) atTop (𝓝 (-L)) := by simpa [neg_div] using hlim.neg
  exact ⟨-L, hlim', TauCeti.recessionConstant_eq_of_tendsto (EReal.tendsto_coe.mpr hlim')⟩

/-- **Asymptotic slope equals limiting derivative**: if `f` is continuous on `[u₀, ∞)` and
`f'(u) → L` as `u → +∞`, then `f(u) / u → L` and `TauCeti.recessionConstant f = L`. -/
theorem tendsto_div_atTop_of_hasDerivAt_tendsto {f f' : ℝ → ℝ} {u₀ L : ℝ}
    (hf_cont : ContinuousOn f (Ici u₀)) (hf_deriv : ∀ u ∈ Ioi u₀, HasDerivAt f (f' u) u)
    (hlim : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun u ↦ f u / u) atTop (𝓝 L) ∧ TauCeti.recessionConstant f = (L : EReal) := by
  have hdiv : Tendsto (fun u ↦ f u / u) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    set R : ℝ := max (max (u₀ + 1) 1) R₀
    have hRu₀ : u₀ < R := lt_of_lt_of_le (by linarith [le_max_left (u₀ + 1) 1]) (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith [le_max_right (u₀ + 1) 1]) (le_max_left _ _)
    set M : ℝ := |f R - L * R| + 1
    refine ⟨max (R + 1) (2 * M / ε), fun u hu ↦ ?_⟩
    have huR : R < u := lt_of_lt_of_le (by linarith [le_max_left (R + 1) (2 * M / ε)]) hu
    have hu_pos : 0 < u := hR_pos.trans huR
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' huR
      (hf_cont.mono fun _ hx ↦ hRu₀.le.trans hx.1) fun t ht ↦ hf_deriv t (hRu₀.trans ht.1)
    have hfc_dist : |f' c - L| < ε / 2 := by
      simpa [Real.dist_eq] using hR₀ c ((le_max_right _ _).trans hc.1.le)
    have hur_pos : 0 < u - R := sub_pos.mpr huR
    have heq : f u / u - L = (f' c - L) * ((u - R) / u) + (f R - L * R) / u := by
      have hfu : f u - f R = f' c * (u - R) := by rw [hslope, div_mul_cancel₀ _ hur_pos.ne']
      calc f u / u - L = ((f u - f R) - L * (u - R) + (f R - L * R)) / u := by
            field_simp [hu_pos.ne']; ring
        _ = (f' c - L) * ((u - R) / u) + (f R - L * R) / u := by rw [hfu]; field_simp [hu_pos.ne']
    have h1 : |(f' c - L) * ((u - R) / u)| < ε / 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hur_pos.le hu_pos.le)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_one hu_pos).mpr (by linarith))).trans_lt hfc_dist
    have h2 : |(f R - L * R) / u| < ε / 2 := by
      rw [abs_div, abs_of_pos hu_pos]
      calc |f R - L * R| / u < M / u := div_lt_div_of_pos_right (by linarith) hu_pos
        _ ≤ M / (2 * M / ε) := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_trans (le_max_right _ _) hu)
        _ = ε / 2 := by field_simp [show M ≠ 0 by positivity, hε.ne']
    rw [Real.dist_eq, heq]; exact (abs_add_le _ _).trans_lt (by linarith)
  exact ⟨hdiv, TauCeti.recessionConstant_eq_of_tendsto (EReal.tendsto_coe.mpr hdiv)⟩

/-- **Concave differentiable recession slope bridge**: if `f` is concave on `[u₀, ∞)` and
`C ≤ f' u` on `(u₀, ∞)`, then `f'` converges to some `L : ℝ` and `f(u) / u → L`. -/
theorem tendsto_div_atTop_of_concaveOn_hasDerivAt_bddBelow {f f' : ℝ → ℝ} {u₀ C : ℝ}
    (hf : ConcaveOn ℝ (Ici u₀) f) (hf_cont : ContinuousOn f (Ici u₀))
    (hf_deriv : ∀ u ∈ Ioi u₀, HasDerivAt f (f' u) u) (hf'_bdd : ∀ u ∈ Ioi u₀, C ≤ f' u) :
    ∃ L : ℝ, Tendsto f' atTop (𝓝 L) ∧ Tendsto (fun u ↦ f u / u) atTop (𝓝 L) := by
  have hanti : AntitoneOn f' (Ioi u₀) := fun x hx y hy hxy ↦ by
    have h1 := (hf.subset Ioi_subset_Ici_self (convex_Ioi u₀)).antitoneOn_deriv
      fun z hz ↦ (hf_deriv z hz).differentiableAt
    simpa only [(hf_deriv x hx).deriv, (hf_deriv y hy).deriv] using h1 hx hy hxy
  have hf'_lim := tendsto_atTop_sInf_of_antitoneOn hanti
    ⟨C, by rintro _ ⟨u, hu, rfl⟩; exact hf'_bdd u hu⟩
  exact ⟨_, hf'_lim, (tendsto_div_atTop_of_hasDerivAt_tendsto hf_cont hf_deriv hf'_lim).1⟩

end RecessionSlopes

section MollifierConcentration

private lemma linear_growth_of_tendsto_div_atTop {f : ℝ → ℝ} {a L : ℝ}
    (hf_cont : ContinuousOn f (Ici a)) (hf_lim : Tendsto (fun u ↦ f u / u) atTop (𝓝 L)) :
    ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ u, a ≤ u → |f u| ≤ Mf + (|L| + 1) * |u| := by
  obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.mp hf_lim 1 one_pos
  set U₁ : ℝ := max (max a 1) U₀
  have hU₁_pos : 0 < U₁ := lt_of_lt_of_le (by linarith [le_max_right a 1]) (le_max_left _ _)
  obtain ⟨uₘ, _, huₘ⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, le_rfl, (le_max_left _ _).trans (le_max_left _ _)⟩
    (continuous_abs.comp_continuousOn (hf_cont.mono Icc_subset_Ici_self))
  refine ⟨|f uₘ|, abs_nonneg _, fun u hu ↦ ?_⟩
  rcases le_or_gt u U₁ with hle | hlt
  · exact (isMaxOn_iff.mp huₘ u ⟨hu, hle⟩).trans (le_add_of_nonneg_right (by positivity))
  · have hu_pos : 0 < u := hU₁_pos.trans hlt
    have hdist : |f u / u - L| < 1 := by
      simpa [Real.dist_eq] using hU₀ u ((le_max_right _ _).trans hlt.le)
    have hdiv : |f u| / u ≤ |L| + 1 := by
      have h1 : |f u / u| ≤ |L| + 1 := by
        linarith [(abs_sub_abs_le_abs_sub (f u / u) L).trans_lt hdist]
      rwa [abs_div, abs_of_pos hu_pos] at h1
    have hmul : |f u| ≤ (|L| + 1) * u := (div_le_iff₀ hu_pos).mp hdiv
    rw [abs_of_pos hu_pos]; linarith [abs_nonneg (f uₘ)]

private lemma mollifier_change_of_variables (f u₀ g ρ : ℝ → ℝ) (x₀ w ε : ℝ) (hε : 0 < ε) :
    ∫ x, (f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) - f (u₀ x)) * g x =
      ∫ y, ε * (f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) - f (u₀ (x₀ + ε * y))) * g (x₀ + ε * y) := by
  have hshift := (integral_add_left_eq_self (μ := volume) (fun x ↦
    (f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) - f (u₀ x)) * g x) x₀).symm
  simp_rw [add_sub_cancel_left] at hshift
  have hcomp := Measure.integral_comp_mul_left (fun u ↦
    (f (u₀ (x₀ + u) + ε⁻¹ * w * ρ (ε⁻¹ * u)) - f (u₀ (x₀ + u))) * g (x₀ + u)) ε
  rw [abs_inv, abs_of_pos hε, smul_eq_mul] at hcomp
  have hsimp : ∫ y, ε * (f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) - f (u₀ (x₀ + ε * y))) *
      g (x₀ + ε * y) = ε * ∫ y, (f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ (ε⁻¹ * (ε * y))) -
      f (u₀ (x₀ + ε * y))) * g (x₀ + ε * y) := by
    rw [← integral_const_mul]; congr 1; ext y; rw [inv_mul_cancel_left₀ hε.ne']; ring
  rw [hshift, hsimp, hcomp, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

/-- **Mollifier Dirac concentration limit**: for `f`
continuous on `[a, ∞)` with finite recession slope `L = lim_{u → +∞} f(u) / u`, continuous `u₀`
with `a ≤ u₀` near `x₀`, continuous `g` with `(f ∘ u₀) * g` integrable, normalized compactly
supported nonnegative continuous `ρ`, and `w ≥ 0`,
`∫ x, f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) * g x → (∫ x, f (u₀ x) * g x) + w * L * g x₀`. -/
theorem tendsto_integral_mollifier_recession
    {f u₀ g ρ : ℝ → ℝ} {a x₀ w L : ℝ}
    (hf_cont : ContinuousOn f (Ici a)) (hf_lim : Tendsto (fun u ↦ f u / u) atTop (𝓝 L))
    (hu₀_cont : Continuous u₀) (hu₀_mem : ∀ᶠ x in 𝓝 x₀, a ≤ u₀ x)
    (hg_cont : Continuous g) (hint : Integrable (fun x ↦ f (u₀ x) * g x) volume)
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_int : ∫ y, ρ y = 1) (hw : 0 ≤ w) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x, f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) * g x)
      (𝓝[>] 0) (𝓝 ((∫ x, f (u₀ x) * g x) + w * L * g x₀)) := by
  obtain ⟨Rρ, hRρ_pos, hRρ_sub⟩ : ∃ Rρ : ℝ, 0 < Rρ ∧ tsupport ρ ⊆ Icc (-Rρ) Rρ := by
    obtain ⟨C, hC⟩ := hρ_supp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ?_⟩
    have hb := abs_le.mp (by simpa [Real.dist_eq] using mem_closedBall.mp (hC hy))
    exact ⟨by linarith [le_max_left C 1], by linarith [le_max_left C 1]⟩
  have hρ_zero : ∀ y ∉ Icc (-Rρ) Rρ, ρ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRρ_sub h)
  obtain ⟨y₀, _, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, neg_nonpos.mpr hRρ_pos.le, hRρ_pos.le⟩ hρ_cont.continuousOn
  have hρ_le : ∀ y, ρ y ≤ ρ y₀ := fun y ↦ by
    by_cases hy : y ∈ Icc (-Rρ) Rρ
    · exact isMaxOn_iff.mp hy₀_max y hy
    · rw [hρ_zero y hy]; exact hρ_nonneg y₀
  obtain ⟨δ₀, hδ₀_pos, hδ₀_mem⟩ := Metric.eventually_nhds_iff.mp hu₀_mem
  have hsub₀ : closedBall x₀ (δ₀ / 2) ⊆ {x | a ≤ u₀ x} := fun x hx ↦
    hδ₀_mem (lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith))
  have hne : (closedBall x₀ (δ₀ / 2)).Nonempty := ⟨x₀, mem_closedBall_self (by positivity)⟩
  obtain ⟨x₁, _, hx₁⟩ := (isCompact_closedBall x₀ (δ₀ / 2)).exists_isMaxOn hne
    (continuous_abs.comp hu₀_cont).continuousOn
  obtain ⟨x₂, _, hx₂⟩ := (isCompact_closedBall x₀ (δ₀ / 2)).exists_isMaxOn hne
    (continuous_abs.comp_continuousOn (hf_cont.comp hu₀_cont.continuousOn hsub₀))
  obtain ⟨x₃, _, hx₃⟩ := (isCompact_closedBall x₀ (δ₀ / 2)).exists_isMaxOn hne
    (continuous_abs.comp hg_cont).continuousOn
  set Mu : ℝ := |u₀ x₁|; set M₁ : ℝ := |f (u₀ x₂)|; set Mg : ℝ := |g x₃|
  obtain ⟨Mf, hMf, hf_growth⟩ := linear_growth_of_tendsto_div_atTop hf_cont hf_lim
  let F : ℝ → ℝ → ℝ := fun ε y ↦
    ε * (f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) - f (u₀ (x₀ + ε * y))) * g (x₀ + ε * y)
  let ε₀ : ℝ := min 1 (δ₀ / (2 * Rρ))
  have hε₀ : 0 < ε₀ := lt_min one_pos (div_pos hδ₀_pos (by positivity))
  have hball : ∀ ε ∈ Ioo 0 ε₀, ∀ y ∈ Icc (-Rρ) Rρ, x₀ + ε * y ∈ closedBall x₀ (δ₀ / 2) :=
    fun ε hε y hy ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
        abs_of_pos hε.1]
      calc ε * |y| ≤ (δ₀ / (2 * Rρ)) * Rρ :=
            mul_le_mul (hε.2.le.trans (min_le_right _ _)) (abs_le.mpr hy) (abs_nonneg y)
              (by positivity)
        _ = δ₀ / 2 := by field_simp [hRρ_pos.ne']
  set Bconst : ℝ := (Mf + (|L| + 1) * Mu + M₁ + w * (|L| + 1) * ρ y₀) * Mg
  let bound : ℝ → ℝ := (Icc (-Rρ) Rρ).indicator fun _ ↦ Bconst
  have hF_meas : ∀ᶠ ε in 𝓝[>] 0, AEStronglyMeasurable (F ε) volume := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hu_sub : ∀ y ∈ Icc (-Rρ) Rρ, a ≤ u₀ (x₀ + ε * y) := fun y hy ↦ hsub₀ (hball ε hε y hy)
    have haff : Continuous (fun y : ℝ ↦ x₀ + ε * y) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h1 := hf_cont.comp ((hu₀_cont.comp haff).add
      (continuous_const.mul hρ_cont)).continuousOn fun y hy ↦ (hu_sub y hy).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.1.le) hw) (hρ_nonneg y)))
    have hcont : ContinuousOn (F ε) (Icc (-Rρ) Rρ) :=
      (continuousOn_const.mul (h1.sub (hf_cont.comp (hu₀_cont.comp haff).continuousOn hu_sub))).mul
        (hg_cont.comp haff).continuousOn
    have hF_ind : F ε = (Icc (-Rρ) Rρ).indicator (F ε) := by
      ext y
      by_cases hy : y ∈ Icc (-Rρ) Rρ
      · simp [hy]
      · simp [F, hy, hρ_zero y hy]
    rw [hF_ind, aestronglyMeasurable_indicator_iff measurableSet_Icc]
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hF_bound : ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ y ∂volume, ‖F ε y‖ ≤ bound y := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ Icc (-Rρ) Rρ
    · simp only [bound, indicator_of_mem hy]
      have hx := hball ε hε y hy
      have hz_abs : |u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y| ≤ Mu + ε⁻¹ * w * ρ y₀ := by
        calc |u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y| ≤ |u₀ (x₀ + ε * y)| + |ε⁻¹ * w * ρ y| :=
              abs_add_le _ _
          _ ≤ Mu + ε⁻¹ * w * ρ y₀ := by
              gcongr
              · exact isMaxOn_iff.mp hx₁ _ hx
              · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε.1), abs_of_nonneg hw,
                  abs_of_nonneg (hρ_nonneg y)]
                exact mul_le_mul_of_nonneg_left (hρ_le y) (mul_nonneg (inv_nonneg.mpr hε.1.le) hw)
      have hfz : |f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y)| ≤ Mf + (|L| + 1) * (Mu + ε⁻¹ * w * ρ y₀) :=
        (hf_growth _ ((hsub₀ hx).trans (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.1.le) hw) (hρ_nonneg y))))).trans (by gcongr)
      have hnonneg : 0 ≤ Mf + (|L| + 1) * Mu + M₁ := by positivity
      have hdiff : ε * |f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) - f (u₀ (x₀ + ε * y))| ≤
          Mf + (|L| + 1) * Mu + M₁ + w * (|L| + 1) * ρ y₀ := by
        calc ε * |f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) - f (u₀ (x₀ + ε * y))|
            ≤ ε * (Mf + (|L| + 1) * (Mu + ε⁻¹ * w * ρ y₀) + M₁) :=
              mul_le_mul_of_nonneg_left ((abs_sub_le _ 0 _).trans (by
                rw [sub_zero, zero_sub, abs_neg]
                exact add_le_add hfz (isMaxOn_iff.mp hx₂ _ hx))) hε.1.le
          _ = ε * (Mf + (|L| + 1) * Mu + M₁) + w * (|L| + 1) * ρ y₀ := by
              field_simp [hε.1.ne']; ring
          _ ≤ 1 * (Mf + (|L| + 1) * Mu + M₁) + w * (|L| + 1) * ρ y₀ :=
              add_le_add_left (mul_le_mul_of_nonneg_right (hε.2.le.trans (min_le_left _ _))
                hnonneg) _
          _ = _ := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε.1]
      exact mul_le_mul hdiff (isMaxOn_iff.mp hx₃ _ hx) (abs_nonneg _)
        (add_nonneg hnonneg (mul_nonneg (mul_nonneg hw (by positivity)) (hρ_nonneg y₀)))
    · simp [F, bound, hy, hρ_zero y hy]
  have hF_lim : ∀ᵐ y ∂volume, Tendsto (fun ε ↦ F ε y) (𝓝[>] 0) (𝓝 (w * L * g x₀ * ρ y)) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hid_t : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
    have hshift : Tendsto (fun ε : ℝ ↦ x₀ + ε * y) (𝓝[>] 0) (𝓝 x₀) := by
      simpa using (tendsto_const_nhds (x := x₀)).add (hid_t.mul (tendsto_const_nhds (x := y)))
    rcases eq_or_lt_of_le (mul_nonneg hw (hρ_nonneg y)) with hwρ0 | hwρ_pos
    · have hwρ0' : w * ρ y = 0 := hwρ0.symm
      rw [show w * L * g x₀ * ρ y = 0 by calc w * L * g x₀ * ρ y = L * g x₀ * (w * ρ y) := by ring
        _ = 0 := by rw [hwρ0', mul_zero]]
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ by
        simp [F, mul_assoc, hwρ0'])
    · have hu₀_lim : Tendsto (fun ε : ℝ ↦ u₀ (x₀ + ε * y)) (𝓝[>] 0) (𝓝 (u₀ x₀)) :=
        hu₀_cont.continuousAt.tendsto.comp hshift
      have harg_tend : Tendsto (fun ε : ℝ ↦ u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) (𝓝[>] 0) atTop := by
        refine tendsto_atTop_mono' _ ((hu₀_lim.eventually (le_mem_nhds (sub_one_lt _))).mono
          fun ε hε ↦ by dsimp only; rw [mul_assoc]; linarith)
          (tendsto_atTop_add_const_left _ (u₀ x₀ - 1)
            (Tendsto.atTop_mul_const hwρ_pos tendsto_inv_nhdsGT_zero))
      have hscale : Tendsto (fun ε : ℝ ↦ ε * (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y))
          (𝓝[>] 0) (𝓝 (w * ρ y)) :=
        (by simpa using (hid_t.mul hu₀_lim).add_const (w * ρ y) :
          Tendsto (fun ε : ℝ ↦ ε * u₀ (x₀ + ε * y) + w * ρ y) (𝓝[>] 0) (𝓝 (w * ρ y))).congr'
          (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by field_simp [hε.ne'])
      have hf_scaled : Tendsto (fun ε : ℝ ↦ ε * f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y))
          (𝓝[>] 0) (𝓝 (L * (w * ρ y))) := by
        refine ((hf_lim.comp harg_tend).mul hscale).congr' ?_
        filter_upwards [harg_tend.eventually_gt_atTop 0] with ε hz_pos
        dsimp only [Function.comp_apply]
        have hz : u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y ≠ 0 := hz_pos.ne'
        calc f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) / (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) *
              (ε * (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y))
            = ε * (f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) / (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) *
                (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y)) := by ring
          _ = ε * f (u₀ (x₀ + ε * y) + ε⁻¹ * w * ρ y) := by rw [div_mul_cancel₀ _ hz]
      have hf_u₀ : Tendsto (fun ε : ℝ ↦ ε * f (u₀ (x₀ + ε * y))) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa using hid_t.mul (tendsto_const_nhds (x := M₁)))
        filter_upwards [self_mem_nhdsWithin,
          hshift.eventually (closedBall_mem_nhds x₀ (half_pos hδ₀_pos))] with ε (hε : 0 < ε) hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hx₂ _ hx) hε.le
      have hg_lim : Tendsto (fun ε ↦ g (x₀ + ε * y)) (𝓝[>] 0) (𝓝 (g x₀)) :=
        hg_cont.continuousAt.tendsto.comp hshift
      have htot : Tendsto (fun ε ↦ F ε y) (𝓝[>] 0) (𝓝 ((L * (w * ρ y) - 0) * g x₀)) :=
        ((hf_scaled.sub hf_u₀).mul hg_lim).congr fun ε ↦ by dsimp only [F]; ring
      rwa [show (L * (w * ρ y) - 0) * g x₀ = w * L * g x₀ * ρ y by ring] at htot
  have hdiff_tend : Tendsto
      (fun ε : ℝ ↦ ∫ x, (f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) - f (u₀ x)) * g x)
      (𝓝[>] 0) (𝓝 (w * L * g x₀)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
      ((integrableOn_const (C := Bconst) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc) hF_lim
    rw [show ∫ y, w * L * g x₀ * ρ y = w * L * g x₀ by rw [integral_const_mul, hρ_int, mul_one]]
      at hdom
    exact hdom.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      (mollifier_change_of_variables f u₀ g ρ x₀ w ε hε).symm)
  refine (hdiff_tend.const_add (∫ x, f (u₀ x) * g x)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hdiff_int : Integrable
      (fun x ↦ (f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) - f (u₀ x)) * g x) volume := by
    let K : Set ℝ := closedBall x₀ (ε * Rρ)
    have hK_sub : K ⊆ closedBall x₀ (δ₀ / 2) := fun x hx ↦ by
      rw [mem_closedBall] at hx ⊢
      calc dist x x₀ ≤ ε * Rρ := hx
        _ ≤ (δ₀ / (2 * Rρ)) * Rρ := mul_le_mul_of_nonneg_right (hε.2.le.trans (min_le_right _ _))
            hRρ_pos.le
        _ = δ₀ / 2 := by field_simp [hRρ_pos.ne']
    have hρ_comp : Continuous (fun x : ℝ ↦ ρ (ε⁻¹ * (x - x₀))) :=
      hρ_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have h1 := hf_cont.comp (hu₀_cont.add (continuous_const.mul hρ_comp)).continuousOn
      fun x hx ↦ (hsub₀ (hK_sub hx)).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.1.le) hw) (hρ_nonneg _)))
    have hcont := (h1.sub (hf_cont.comp hu₀_cont.continuousOn fun x hx ↦
      hsub₀ (hK_sub hx))).mul hg_cont.continuousOn
    rw [show (fun x ↦ (f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) - f (u₀ x)) * g x) =
        K.indicator (fun x ↦ (f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) - f (u₀ x)) * g x) by
      ext x; by_cases hx : x ∈ K
      · simp [hx]
      · rw [indicator_of_notMem hx]
        have hx_out : ε⁻¹ * (x - x₀) ∉ Icc (-Rρ) Rρ := fun hm ↦ hx <| by
          rw [mem_closedBall, Real.dist_eq]
          have h1' : |ε⁻¹ * (x - x₀)| ≤ Rρ := abs_le.mpr hm
          rw [abs_mul, abs_of_pos (inv_pos.mpr hε.1)] at h1'
          exact (inv_mul_le_iff₀ hε.1).mp h1'
        simp [hρ_zero _ hx_out]]
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  rw [← integral_add hint hdiff_int]; congr 1; ext x; ring

/-- Global-continuity specialization of `tendsto_integral_mollifier_recession` for
`HasCompactSupport g`. -/
theorem tendsto_integral_mollifier_recession_continuous
    {f u₀ g ρ : ℝ → ℝ} {x₀ w L : ℝ} (hf_cont : Continuous f)
    (hf_lim : Tendsto (fun u ↦ f u / u) atTop (𝓝 L)) (hu₀_cont : Continuous u₀)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hρ_cont : Continuous ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_int : ∫ y, ρ y = 1)
    (hw : 0 ≤ w) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x, f (u₀ x + ε⁻¹ * w * ρ (ε⁻¹ * (x - x₀))) * g x)
      (𝓝[>] 0) (𝓝 ((∫ x, f (u₀ x) * g x) + w * L * g x₀)) :=
  tendsto_integral_mollifier_recession (a := u₀ x₀ - 1) hf_cont.continuousOn hf_lim hu₀_cont
    ((hu₀_cont.continuousAt.tendsto).eventually (le_mem_nhds (sub_one_lt _))) hg_cont
    (((hf_cont.comp hu₀_cont).mul hg_cont).integrable_of_hasCompactSupport hg_supp.mul_left)
    hρ_cont hρ_supp hρ_nonneg hρ_int hw

end MollifierConcentration

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `jumpVal_mul` in any nontrivial associative real algebra `A`. -/
theorem exists_jumpVal_mul_ne_zero (A : Type*) [Ring A] [Algebra ℝ A] [Nontrivial A] :
    ∃ g₁L g₁R g₂L g₂R : A,
      jumpVal g₁L g₁R ≠ 0 ∧ jumpVal g₂L g₂R ≠ 0 ∧
        jumpVal (g₁L * g₂L) (g₁R * g₂R) =
          avgVal g₁L g₁R * jumpVal g₂L g₂R + jumpVal g₁L g₁R * avgVal g₂L g₂R :=
  ⟨0, 1, 0, 1, by simp, by simp, jumpVal_mul 0 1 0 1⟩

/-- Non-vacuity witness for `hasDerivAt_piecewisePairing_add_dirac` with `X' = 1`, `[g] = 1`,
`w(1) = 1`, `w'(1) = 1`, `∂ₜ φ = 1`, and `∂ₓ φ = 1`. -/
theorem hasDerivAt_piecewisePairing_add_dirac_witness :
    HasDerivAt
      (fun t : ℝ ↦ (∫ x in (0 : ℝ)..t, x * (t * x)) +
        (∫ x in t..(2 : ℝ), (x + 1) * (t * x)) + t * (t * t))
      ((∫ x in (0 : ℝ)..(1 : ℝ), (0 * (1 * x) + x * x)) +
        (∫ x in (1 : ℝ)..(2 : ℝ), (0 * (1 * x) + (x + 1) * x)) +
        (-1 * jumpVal (1 : ℝ) (1 + 1)) * (1 * 1) + 1 * (1 * 1) + (1 * 1 + 1 * 1 * 1)) 1 :=
  hasDerivAt_piecewisePairing_add_dirac
    (gL := fun _ x ↦ x) (gLt := fun _ _ ↦ 0) (gR := fun _ x ↦ x + 1) (gRt := fun _ _ ↦ 0)
    (φ := fun t x ↦ t * x) (φt := fun _ x ↦ x) (φx := fun t _ ↦ t)
    (X := fun t ↦ t) (w := fun t ↦ t) (A := 0) (B := 2) (t₁ := 0) (t₂ := 2) (t₀ := 1)
    (X' := 1) (w' := 1) ⟨zero_lt_one, one_lt_two⟩ continuousOn_snd continuousOn_const
    (continuousOn_snd.add continuousOn_const) continuousOn_const
    (fun _ _ _ _ ↦ hasDerivAt_const _ _) (fun _ _ _ _ ↦ hasDerivAt_const _ _)
    (continuousOn_fst.mul continuousOn_snd) continuousOn_snd
    (differentiableAt_fst.mul differentiableAt_snd)
    (fun t _ x _ ↦ by simpa using (hasDerivAt_id' t).mul_const x)
    (by simpa using (hasDerivAt_id' (1 : ℝ)).const_mul (1 : ℝ))
    (Icc_mem_nhds zero_lt_one one_lt_two) (hasDerivAt_id' 1) (hasDerivAt_id' 1)

/-- Sharpness witness for `dipole_eq_zero_of_bound` on any nonempty `(a, b)`. -/
theorem not_dipole_bound_witness {a b : ℝ} (hab : a < b) :
    ∃ x₀ ∈ Ioo a b, ¬ ∃ C : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → (∀ x, ‖φ x‖ ≤ 1) → |(1 : ℝ) * deriv φ x₀ + (1 : ℝ) * φ x₀| ≤ C := by
  refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨C, hC⟩
  exact one_ne_zero (dipole_eq_zero_of_bound ⟨by linarith, by linarith⟩ hC)

/-- Concave recession witness: `f(u) = u - (u + 1)⁻¹` has recession slope `1` on `[0, ∞)`. -/
theorem tendsto_div_atTop_concave_witness :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u - (u + 1)⁻¹) ∧
      Tendsto (fun u : ℝ ↦ (u - (u + 1)⁻¹) / u) atTop (𝓝 (1 : ℝ)) := by
  have hf_cont : ContinuousOn (fun u : ℝ ↦ u - (u + 1)⁻¹) (Ici (0 : ℝ)) :=
    continuousOn_id.sub (continuousOn_inv₀.comp (continuousOn_id.add continuousOn_const)
      fun u hu ↦ ne_of_gt (by linarith [mem_Ici.mp hu]))
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ u - (u + 1)⁻¹) (1 + ((u + 1) ^ 2)⁻¹) u := fun u hu ↦ by
    have hinv : HasDerivAt (fun x : ℝ ↦ (x + 1)⁻¹) (-((u + 1) ^ 2)⁻¹) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_inv (ne_of_gt (by linarith [mem_Ioi.mp hu]))).comp u
          ((hasDerivAt_id' u).add_const 1)
    simpa [sub_neg_eq_add] using (hasDerivAt_id' u).fun_sub hinv
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u - (u + 1)⁻¹) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hf_cont ?_ fun x hx y hy hxy ↦ ?_
    · exact fun u hu ↦
        (hf_deriv u (by simpa [interior_Ici] using hu)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at hx hy
      rw [(hf_deriv x hx).deriv, (hf_deriv y hy).deriv]; gcongr
  have hf'_lim : Tendsto (fun u : ℝ ↦ 1 + ((u + 1) ^ 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_id)))
  exact ⟨hconc, (tendsto_div_atTop_of_hasDerivAt_tendsto hf_cont hf_deriv hf'_lim).1⟩

/-- Sharpness counterexample: `u ↦ u ^ 2` is convex on `[0, ∞)` with no finite slope limit. -/
theorem not_exists_tendsto_div_atTop_sq :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ 2) ∧
      ¬ ∃ L : ℝ, Tendsto (fun u : ℝ ↦ u ^ 2 / u) atTop (𝓝 L) := by
  refine ⟨convexOn_pow 2, ?_⟩
  rintro ⟨L, hL⟩
  have hid : Tendsto (fun u : ℝ ↦ u) atTop (𝓝 L) :=
    hL.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by field_simp [hu.ne'])
  exact not_tendsto_atTop_of_tendsto_nhds hid tendsto_id

/-- Concrete mollifier witness using a normalized `ContDiffBump 0` and `f(u) = u - (u + 1)⁻¹`. -/
theorem tendsto_integral_mollifier_recession_bump_witness
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (x₀ : ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∫ y, ρ y = 1) ∧
      Tendsto
        (fun ε : ℝ ↦ ∫ x, (fun u : ℝ ↦ u - (u + 1)⁻¹) (ε⁻¹ * ρ (ε⁻¹ * (x - x₀))) * g x)
        (𝓝[>] 0) (𝓝 ((∫ x, (-1 : ℝ) * g x) + g x₀)) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, β.nonneg_normed,
    β.integral_normed, ?_⟩
  simpa using tendsto_integral_mollifier_recession
    (f := fun u : ℝ ↦ u - (u + 1)⁻¹) (u₀ := fun _ ↦ 0) (g := g) (ρ := β.normed volume)
    (a := 0) (x₀ := x₀) (w := 1) (L := 1)
    (continuousOn_id.sub (continuousOn_inv₀.comp (continuousOn_id.add continuousOn_const)
      fun u hu ↦ ne_of_gt (by linarith [mem_Ici.mp hu])))
    tendsto_div_atTop_concave_witness.2 continuous_const (Eventually.of_forall fun _ ↦ le_rfl)
    hg_cont (by simpa using hg_cont.neg.integrable_of_hasCompactSupport hg_supp.neg)
    β.continuous_normed β.hasCompactSupport_normed β.nonneg_normed β.integral_normed zero_le_one

end Witnesses

end
end
