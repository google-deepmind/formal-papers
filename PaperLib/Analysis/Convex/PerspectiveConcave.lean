/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Hessian

/-!
# Concave Perspectives, Shannon Rate–Power Functions, and Exponential Rate Barriers

Building on `PaperLib.Analysis.Convex.PerspectiveRecession` (`TauCeti.realPerspective`,
`TauCeti.convexOn_realPerspective`) and `TauCeti.Analysis.Convex.Hessian`
(`TauCeti.convexOn_of_hasFDerivAt_gradient`), this module develops concave perspective theory and
two canonical convex-analytic models from information theory:

1. **Concave perspectives and closed-quadrant extensions**: open-cone concavity of
   `TauCeti.realPerspective f` (`Convex.concaveOn_realPerspective`), nonnegativity on the cone,
   and closed-quadrant extension `Convex.concaveOn_realPerspective_nonneg_of_monotone` to
   `Ici 0 ×ˢ Ici 0` when `f : ℝ → ℝ` is concave and nondecreasing on `Ici 0` (together with
   `Convex.monotoneOn_Ici_of_concaveOn_of_nonneg` and
   `Convex.concaveOn_realPerspective_nonneg_of_nonneg` when `0 ≤ f` on `Ici 0`).
2. **Shannon–Hartley rate–power perspective**: `Convex.shannonRatePerspective a b (x, y) =
   a * x * Real.logb 2 (1 + b * y / x)`, its perspective representation, nonnegativity, joint
   concavity on `Ici 0 ×ˢ Ici 0`, coordinate concavity and monotonicity, explicit first derivatives
   and Fréchet derivative on `0 < x`, `0 ≤ y`, `0 ≤ b`, and its explicit `2 × 2` Hessian
   `Convex.shannonRateHessian` with symmetry, vanishing determinant for `x ≠ 0`, rank-one
   factorization, negative semidefiniteness (`(-shannonRateHessian a b x y).PosSemidef`), strict
   diagonal negativity, and a second-order concavity proof via
   `TauCeti.convexOn_of_hasFDerivAt_gradient`.
3. **Exponential rate–cost barrier**: `Convex.expRateBarrier c α D₀ d D =
   c / (2 ^ (α * (D - D₀)) - 1) + d`, its exact first and second derivatives on `Ioi D₀`,
   (strict) antitonicity, and (strict) convexity.
4. **Concrete non-vacuity and sharpness witnesses**: exact values and Hessian witness for
   `shannonRatePerspective 1 1`, non-concavity of `shannonRatePerspective 1 1` on `x < 0`,
   strict convexity of `expRateBarrier 1 1 0 0` on `Ioi 0`, non-convexity of
   `expRateBarrier (-1) 1 0 0` on `Ioi 0`, and non-convexity of `expRateBarrier 1 1 0 0` on
   `Iio 0`.

## Main declarations

* Concave perspective & extension: `Convex.realPerspective_neg`,
  `Convex.realPerspective_nonneg`, `Convex.concaveOn_realPerspective`,
  `Convex.concaveOn_realPerspective_nonneg_of_monotone`,
  `Convex.monotoneOn_Ici_of_concaveOn_of_nonneg`,
  `Convex.concaveOn_realPerspective_nonneg_of_nonneg`.
* Shannon–Hartley rate–power perspective: `Convex.shannonRatePerspective`,
  `Convex.shannonRatePerspective_def`, `Convex.shannonRatePerspective_apply`,
  `Convex.shannonRatePerspective_zero_fst`, `Convex.shannonRatePerspective_zero_snd`,
  `Convex.shannonRatePerspective_nonneg`, `Convex.shannonRatePerspective_eq_realPerspective`,
  `Convex.monotoneOn_shannonRatePerspective_snd`, `Convex.concaveOn_shannonRatePerspective`,
  `Convex.concaveOn_shannonRatePerspective_fst`, `Convex.concaveOn_shannonRatePerspective_snd`.
* Shannon–Hartley gradient & `2 × 2` Hessian: `Convex.shannonRateHessian`,
  `Convex.shannonRateHessian_def`, `Convex.isSymm_shannonRateHessian`,
  `Convex.det_shannonRateHessian`, `Convex.dotProduct_shannonRateHessian_mulVec`,
  `Convex.posSemidef_neg_shannonRateHessian`, `Convex.shannonRateHessian_zero_zero_neg`,
  `Convex.shannonRateHessian_one_one_neg`, `Convex.shannonRateHessian_diag_neg`,
  `Convex.hasFDerivAt_shannonRatePerspective`, `Convex.hasDerivAt_shannonRatePerspective_fst`,
  `Convex.hasDerivAt_shannonRatePerspective_snd`,
  `Convex.hasDerivAt_deriv_shannonRatePerspective_fst_fst`,
  `Convex.hasDerivAt_deriv_shannonRatePerspective_fst_snd`,
  `Convex.hasDerivAt_deriv_shannonRatePerspective_snd_fst`,
  `Convex.hasDerivAt_deriv_shannonRatePerspective_snd_snd`,
  `Convex.concaveOn_shannonRatePerspective_Ioi_of_hessian`.
* Exponential rate–cost barrier: `Convex.expRateBarrier`, `Convex.expRateBarrier_def`,
  `Convex.expRateBarrier_apply`, `Convex.expRateBarrier_gt`, `Convex.expRateBarrier_ge`,
  `Convex.hasDerivAt_expRateBarrier`, `Convex.hasDerivAt_deriv_expRateBarrier`,
  `Convex.deriv_expRateBarrier_neg`, `Convex.deriv_expRateBarrier_nonpos`,
  `Convex.deriv2_expRateBarrier_pos`, `Convex.deriv2_expRateBarrier_nonneg`,
  `Convex.antitoneOn_expRateBarrier`, `Convex.strictAntiOn_expRateBarrier`,
  `Convex.convexOn_expRateBarrier`, `Convex.strictConvexOn_expRateBarrier`.
* Witnesses: `Convex.shannonRatePerspective_one_one_one_one`,
  `Convex.shannonRatePerspective_one_one_one_three`,
  `Convex.shannonRatePerspective_witness_hessian`,
  `Convex.not_concaveOn_shannonRatePerspective_Iio`,
  `Convex.not_concaveOn_shannonRatePerspective_fst_Iio`, `Convex.expRateBarrier_unit_evals`,
  `Convex.strictConvexOn_expRateBarrier_unit`, `Convex.not_convexOn_expRateBarrier_neg_one`,
  `Convex.not_convexOn_expRateBarrier_Iio`.

## References

* Xinran Fang, Wei Feng, Yanmin Wang, Yunfei Chen, Baoquan Ren, et al., *Joint Task
  Orchestration and Resource Optimization for SC3 Closed Loop in 6G Networks*, arXiv:2603.23217
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set TauCeti Topology
open scoped Gradient Matrix RealInnerProductSpace

namespace Convex

/-! ### Concave perspectives and closed-quadrant extensions -/

section ConcavePerspective

/-- Negating a real-valued function negates its `realPerspective`. -/
theorem realPerspective_neg {E : Type*} [SMul ℝ E] (f : E → ℝ) (p : E × ℝ) :
    realPerspective (-f) p = -realPerspective f p := by
  by_cases hp : 0 < p.2
  · rw [realPerspective_of_pos (-f) hp, realPerspective_of_pos f hp, Pi.neg_apply, mul_neg]
  · have hp' : p.2 ≤ 0 := not_lt.1 hp
    rw [realPerspective_of_nonpos (-f) hp', realPerspective_of_nonpos f hp', neg_zero]

/-- If `f` is nonnegative on `S` and `p.2⁻¹ • p.1 ∈ S` whenever `0 < p.2`, then
`0 ≤ realPerspective f p`. -/
theorem realPerspective_nonneg {E : Type*} [SMul ℝ E] {S : Set E} {f : E → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) {p : E × ℝ} (hp : 0 < p.2 → p.2⁻¹ • p.1 ∈ S) :
    0 ≤ realPerspective f p := by
  by_cases hpos : 0 < p.2
  · rw [realPerspective_of_pos f hpos]
    exact mul_nonneg hpos.le (hf _ (hp hpos))
  · rw [realPerspective_of_nonpos f (not_lt.1 hpos)]

/-- **Open-cone concavity of the real perspective.** If `f : E → ℝ` is concave on a convex set
`S`, then `realPerspective f` is concave on the open cone
`{p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S}`. -/
theorem concaveOn_realPerspective {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    {f : E → ℝ} (hf : ConcaveOn ℝ S f) :
    ConcaveOn ℝ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} (realPerspective f) := by
  have hconv := convexOn_realPerspective hf.neg
  have hcongr : ConcaveOn ℝ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} (-realPerspective (-f)) :=
    hconv.neg
  refine hcongr.congr fun p _ ↦ ?_
  simp [realPerspective_neg]

private lemma concaveOn_realPerspective_boundary_step {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    {x₁ t₁ x₂ a b : ℝ} (hx₁ : 0 ≤ x₁) (ht₁ : 0 < t₁) (hx₂ : 0 ≤ x₂) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    a * realPerspective f (x₁, t₁) + b * realPerspective f (x₂, 0) ≤
      realPerspective f (a * x₁ + b * x₂, a * t₁ + b * 0) := by
  rw [realPerspective_zero_right, mul_zero, add_zero, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hat : 0 < a * t₁ := mul_pos ha_pos ht₁
    rw [realPerspective_of_pos f ht₁, realPerspective_of_pos f hat]
    simp only [smul_eq_mul]
    have hmem₁ : t₁⁻¹ * x₁ ∈ Ici (0 : ℝ) := mul_nonneg (inv_pos.2 ht₁).le hx₁
    have hmem₂ : (a * t₁)⁻¹ * (a * x₁ + b * x₂) ∈ Ici (0 : ℝ) :=
      mul_nonneg (inv_pos.2 hat).le (add_nonneg (mul_nonneg ha_pos.le hx₁) (mul_nonneg hb hx₂))
    have hle : t₁⁻¹ * x₁ ≤ (a * t₁)⁻¹ * (a * x₁ + b * x₂) := by
      rw [← sub_nonneg]
      have hdiff : (a * t₁)⁻¹ * (a * x₁ + b * x₂) - t₁⁻¹ * x₁ = (b * x₂) / (a * t₁) := by
        field_simp [ha_pos.ne', ht₁.ne']
        ring
      rw [hdiff]
      exact div_nonneg (mul_nonneg hb hx₂) hat.le
    calc
      a * (t₁ * f (t₁⁻¹ * x₁)) = (a * t₁) * f (t₁⁻¹ * x₁) := by ring
      _ ≤ (a * t₁) * f ((a * t₁)⁻¹ * (a * x₁ + b * x₂)) :=
        mul_le_mul_of_nonneg_left (hf_mono hmem₁ hmem₂ hle) hat.le

/-- **Closed-quadrant extension of a concave monotone perspective.** If `f : ℝ → ℝ` is concave and
nondecreasing on `Ici 0`, then `(x, t) ↦ realPerspective f (x, t)` is concave on the closed
nonnegative quadrant `Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)`. -/
theorem concaveOn_realPerspective_nonneg_of_monotone {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hf_mono : MonotoneOn f (Ici 0)) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (fun p : ℝ × ℝ ↦ realPerspective f p) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun ⟨x₁, t₁⟩ hp₁ ⟨x₂, t₂⟩ hp₂ a b ha hb hab ↦ ?_⟩
  rcases hp₁ with ⟨hx₁, ht₁⟩
  rcases hp₂ with ⟨hx₂, ht₂⟩
  change 0 ≤ x₁ at hx₁
  change 0 ≤ t₁ at ht₁
  change 0 ≤ x₂ at hx₂
  change 0 ≤ t₂ at ht₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos <;> rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · simp
  · rw [add_comm (a * x₁), add_comm (a * 0), add_comm (a * realPerspective f (x₁, 0))]
    exact concaveOn_realPerspective_boundary_step hf_mono hx₂ ht₂_pos hx₁ hb ha
  · exact concaveOn_realPerspective_boundary_step hf_mono hx₁ ht₁_pos hx₂ ha hb
  · have hopen := concaveOn_realPerspective hf
    have h₁ : (x₁, t₁) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici (0 : ℝ)} :=
      ⟨ht₁_pos, mul_nonneg (inv_pos.2 ht₁_pos).le hx₁⟩
    have h₂ : (x₂, t₂) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici (0 : ℝ)} :=
      ⟨ht₂_pos, mul_nonneg (inv_pos.2 ht₂_pos).le hx₂⟩
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hopen.2 h₁ h₂ ha hb hab

/-- Any concave function on `[0, ∞)` that is nonnegative on `[0, ∞)` is necessarily nondecreasing
on `[0, ∞)`. -/
theorem monotoneOn_Ici_of_concaveOn_of_nonneg {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hf_nonneg : ∀ r ∈ Ici 0, 0 ≤ f r) : MonotoneOn f (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · rfl
  · by_contra hlt
    push Not at hlt
    set δ : ℝ := f x - f y
    have hδ : 0 < δ := sub_pos.2 hlt
    set z : ℝ := max (y + 1) (x + ((y - x) * f x + 1) / δ)
    have hyz : y < z := lt_of_lt_of_le (lt_add_one y) (le_max_left _ _)
    have hxz : x < z := hxy_lt.trans hyz
    have hz_mem : z ∈ Ici (0 : ℝ) := le_trans hy hyz.le
    have hzx_pos : 0 < z - x := sub_pos.2 hxz
    have hzy_pos : 0 < z - y := sub_pos.2 hyz
    have hyx_pos : 0 < y - x := sub_pos.2 hxy_lt
    have hcomb : ((z - y) / (z - x)) * x + ((y - x) / (z - x)) * z = y := by
      field_simp [hzx_pos.ne']
      ring
    have hineq := hf.2 hx hz_mem (div_nonneg hzy_pos.le hzx_pos.le)
      (div_nonneg hyx_pos.le hzx_pos.le) (by rw [← add_div]; field_simp [hzx_pos.ne']; ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb] at hineq
    have hmul := mul_le_mul_of_nonneg_right hineq hzx_pos.le
    have hmul' : (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
      convert hmul using 1 <;> field_simp [hzx_pos.ne']
    have hz_ge : x + ((y - x) * f x + 1) / δ ≤ z := le_max_right _ _
    have hbound : (y - x) * f x + 1 ≤ (z - x) * δ := by
      have h1 : ((y - x) * f x + 1) / δ ≤ z - x := by linarith
      exact (mul_le_mul_of_nonneg_right h1 hδ.le).trans_eq' (by field_simp [hδ.ne'])
    have hfz_neg : (y - x) * f z < 0 := by
      have hrewrite : (z - x) * f y - (z - y) * f x = (y - x) * f x - (z - x) * δ := by
        simp only [δ]; ring
      linarith
    have hfz_nonneg : 0 ≤ (y - x) * f z := mul_nonneg hyx_pos.le (hf_nonneg z hz_mem)
    linarith

/-- Closed-quadrant concavity of `realPerspective f` when `f : ℝ → ℝ` is concave and nonnegative on
`Ici 0`. -/
theorem concaveOn_realPerspective_nonneg_of_nonneg {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hf_nonneg : ∀ r ∈ Ici 0, 0 ≤ f r) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (fun p : ℝ × ℝ ↦ realPerspective f p) :=
  concaveOn_realPerspective_nonneg_of_monotone hf
    (monotoneOn_Ici_of_concaveOn_of_nonneg hf hf_nonneg)

end ConcavePerspective

/-! ### Shannon–Hartley rate–power perspective -/

section ShannonRatePerspective

/-- The *Shannon–Hartley rate–power perspective* `p ↦ a * p.1 * Real.logb 2 (1 + b * p.2 / p.1)`
for bandwidth `p.1` and power `p.2`. When `p.1 = 0`, it vanishes under division-by-zero
totalization. -/
def shannonRatePerspective (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  a * p.1 * Real.logb 2 (1 + b * p.2 / p.1)

/-- Definitional unfolding of `Convex.shannonRatePerspective`. -/
theorem shannonRatePerspective_def (a b : ℝ) (p : ℝ × ℝ) :
    shannonRatePerspective a b p = a * p.1 * Real.logb 2 (1 + b * p.2 / p.1) :=
  rfl

/-- Evaluation formula for `Convex.shannonRatePerspective`. -/
@[simp, grind =]
theorem shannonRatePerspective_apply (a b : ℝ) (p : ℝ × ℝ) :
    shannonRatePerspective a b p = a * p.1 * Real.logb 2 (1 + b * p.2 / p.1) :=
  rfl

/-- At `x = 0`, `Convex.shannonRatePerspective` vanishes. -/
theorem shannonRatePerspective_zero_fst (a b y : ℝ) : shannonRatePerspective a b (0, y) = 0 := by
  simp

/-- At `y = 0`, `Convex.shannonRatePerspective` vanishes. -/
theorem shannonRatePerspective_zero_snd (a b x : ℝ) : shannonRatePerspective a b (x, 0) = 0 := by
  simp

/-- Nonnegativity of `Convex.shannonRatePerspective` on the closed nonnegative quadrant when
`0 ≤ a` and `0 ≤ b`. -/
theorem shannonRatePerspective_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℝ × ℝ}
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) : 0 ≤ shannonRatePerspective a b p := by
  rw [shannonRatePerspective_apply]
  have hlog : 0 ≤ Real.logb 2 (1 + b * p.2 / p.1) :=
    Real.logb_nonneg one_lt_two (by linarith [div_nonneg (mul_nonneg hb hp₂) hp₁])
  exact mul_nonneg (mul_nonneg ha hp₁) hlog

/-- For `0 ≤ p.1`, `shannonRatePerspective a b p` coincides with
`a * realPerspective (fun r ↦ Real.logb 2 (1 + b * r)) (p.2, p.1)`. -/
theorem shannonRatePerspective_eq_realPerspective (a b : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    shannonRatePerspective a b p =
      a * realPerspective (fun r ↦ Real.logb 2 (1 + b * r)) (p.2, p.1) := by
  rcases eq_or_lt_of_le hp with hp0 | hp_pos
  · rw [shannonRatePerspective_apply, ← hp0, mul_zero, zero_mul, realPerspective_zero_right,
      mul_zero]
  · rw [shannonRatePerspective_apply, realPerspective_of_pos _ hp_pos]
    simp only [smul_eq_mul, inv_mul_eq_div]
    rw [← mul_div_assoc]
    ring

/-- For fixed `0 ≤ a`, `0 ≤ b`, and `0 ≤ x`, `y ↦ shannonRatePerspective a b (x, y)` is
nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_shannonRatePerspective_snd {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    MonotoneOn (fun y ↦ shannonRatePerspective a b (x, y)) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · dsimp only
    rw [shannonRatePerspective_apply, shannonRatePerspective_apply]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hx_pos.le)
    refine Real.logb_le_logb_of_le one_lt_two ?_ ?_
    · linarith [div_nonneg (mul_nonneg hb hy₁) hx_pos.le]
    · gcongr

private lemma concaveOn_logb_one_add_mul {b : ℝ} (hb : 0 ≤ b) :
    ConcaveOn ℝ (Ici 0) (fun r : ℝ ↦ Real.logb 2 (1 + b * r)) := by
  refine ⟨convex_Ici 0, fun r₁ hr₁ r₂ hr₂ u v hu hv huv ↦ ?_⟩
  change 0 ≤ r₁ at hr₁
  change 0 ≤ r₂ at hr₂
  have h1 : 0 < 1 + b * r₁ := by linarith [mul_nonneg hb hr₁]
  have h2 : 0 < 1 + b * r₂ := by linarith [mul_nonneg hb hr₂]
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 h1 h2 hu hv huv
  simp only [smul_eq_mul, Real.logb] at hconc ⊢
  have hcomb : u * (1 + b * r₁) + v * (1 + b * r₂) = 1 + b * (u * r₁ + v * r₂) := by
    calc
      u * (1 + b * r₁) + v * (1 + b * r₂) = (u + v) + b * (u * r₁ + v * r₂) := by ring
      _ = 1 + b * (u * r₁ + v * r₂) := by rw [huv]
  rw [hcomb] at hconc
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.2 (Real.log_pos one_lt_two).le
  calc
    u * (Real.log (1 + b * r₁) / Real.log 2) + v * (Real.log (1 + b * r₂) / Real.log 2)
        = (Real.log 2)⁻¹ * (u * Real.log (1 + b * r₁) + v * Real.log (1 + b * r₂)) := by ring
    _ ≤ (Real.log 2)⁻¹ * Real.log (1 + b * (u * r₁ + v * r₂)) :=
      mul_le_mul_of_nonneg_left hconc hlog2
    _ = Real.log (1 + b * (u * r₁ + v * r₂)) / Real.log 2 := by ring

private lemma monotoneOn_logb_one_add_mul {b : ℝ} (hb : 0 ≤ b) :
    MonotoneOn (fun r : ℝ ↦ Real.logb 2 (1 + b * r)) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  change 0 ≤ r₁ at hr₁
  refine Real.logb_le_logb_of_le one_lt_two (by linarith [mul_nonneg hb hr₁]) ?_
  gcongr

/-- **Joint concavity of the Shannon–Hartley rate–power perspective** on the closed nonnegative
quadrant `Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)` whenever `0 ≤ a` and `0 ≤ b`. -/
theorem concaveOn_shannonRatePerspective {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (shannonRatePerspective a b) := by
  have hpersp := concaveOn_realPerspective_nonneg_of_monotone (concaveOn_logb_one_add_mul hb)
    (monotoneOn_logb_one_add_mul hb)
  let swapL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.prod (LinearMap.snd ℝ ℝ ℝ)
    (LinearMap.fst ℝ ℝ ℝ)
  have hswap := hpersp.comp_linearMap swapL
  have hsub : Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ⊆ swapL ⁻¹' (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    intro p hp
    exact ⟨hp.2, hp.1⟩
  have hscaled : ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ a * realPerspective (fun r ↦ Real.logb 2 (1 + b * r)) (p.2, p.1)) :=
    (hswap.subset hsub ((convex_Ici 0).prod (convex_Ici 0))).smul ha
  refine hscaled.congr fun p hp ↦ ?_
  exact (shannonRatePerspective_eq_realPerspective a b hp.1).symm

/-- Concavity of `x ↦ shannonRatePerspective a b (x, y)` on `[0, ∞)` for fixed `0 ≤ a`, `0 ≤ b`,
and `0 ≤ y`. -/
theorem concaveOn_shannonRatePerspective_fst {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun x ↦ shannonRatePerspective a b (x, y)) := by
  have hjoint := concaveOn_shannonRatePerspective ha hb
  refine ⟨convex_Ici 0, fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ ?_⟩
  have hcomb : (u • x₁ + v • x₂, y) = u • (x₁, y) + v • (x₂, y) := by
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc
        y = (u + v) * y := by rw [huv, one_mul]
        _ = u * y + v * y := by ring
  simpa only [hcomb] using hjoint.2 ⟨hx₁, mem_Ici.2 hy⟩ ⟨hx₂, mem_Ici.2 hy⟩ hu hv huv

/-- Concavity of `y ↦ shannonRatePerspective a b (x, y)` on `[0, ∞)` for fixed `0 ≤ a`, `0 ≤ b`,
and `0 ≤ x`. -/
theorem concaveOn_shannonRatePerspective_snd {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun y ↦ shannonRatePerspective a b (x, y)) := by
  have hjoint := concaveOn_shannonRatePerspective ha hb
  refine ⟨convex_Ici 0, fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩
  have hcomb : (x, u • y₁ + v • y₂) = u • (x, y₁) + v • (x, y₂) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc
        x = (u + v) * x := by rw [huv, one_mul]
        _ = u * x + v * x := by ring
    · simp
  simpa only [hcomb] using hjoint.2 ⟨mem_Ici.2 hx, hy₁⟩ ⟨mem_Ici.2 hx, hy₂⟩ hu hv huv

end ShannonRatePerspective

/-! ### Explicit gradient and 2×2 Hessian of the Shannon–Hartley perspective -/

section ShannonHessian

/-- The `2 × 2` Hessian matrix of `shannonRatePerspective a b` at `(x, y)`. -/
def shannonRateHessian (a b x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(a * b ^ 2 * y ^ 2 / (x * (b * y + x) ^ 2 * Real.log 2)),
      a * b ^ 2 * y / ((b * y + x) ^ 2 * Real.log 2);
     a * b ^ 2 * y / ((b * y + x) ^ 2 * Real.log 2),
      -(a * b ^ 2 * x / ((b * y + x) ^ 2 * Real.log 2))]

/-- Definitional unfolding of `Convex.shannonRateHessian`. -/
theorem shannonRateHessian_def (a b x y : ℝ) :
    shannonRateHessian a b x y =
      !![-(a * b ^ 2 * y ^ 2 / (x * (b * y + x) ^ 2 * Real.log 2)),
          a * b ^ 2 * y / ((b * y + x) ^ 2 * Real.log 2);
         a * b ^ 2 * y / ((b * y + x) ^ 2 * Real.log 2),
          -(a * b ^ 2 * x / ((b * y + x) ^ 2 * Real.log 2))] :=
  rfl

@[simp, grind =]
theorem shannonRateHessian_zero_zero (a b x y : ℝ) :
    shannonRateHessian a b x y 0 0 =
      -(a * b ^ 2 * y ^ 2 / (x * (b * y + x) ^ 2 * Real.log 2)) :=
  rfl

@[simp, grind =]
theorem shannonRateHessian_zero_one (a b x y : ℝ) :
    shannonRateHessian a b x y 0 1 = a * b ^ 2 * y / ((b * y + x) ^ 2 * Real.log 2) :=
  rfl

@[simp, grind =]
theorem shannonRateHessian_one_zero (a b x y : ℝ) :
    shannonRateHessian a b x y 1 0 = a * b ^ 2 * y / ((b * y + x) ^ 2 * Real.log 2) :=
  rfl

@[simp, grind =]
theorem shannonRateHessian_one_one (a b x y : ℝ) :
    shannonRateHessian a b x y 1 1 = -(a * b ^ 2 * x / ((b * y + x) ^ 2 * Real.log 2)) :=
  rfl

/-- Symmetry of `Convex.shannonRateHessian`. -/
theorem isSymm_shannonRateHessian (a b x y : ℝ) : (shannonRateHessian a b x y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Hermitian property of the real symmetric matrix `Convex.shannonRateHessian`. -/
theorem isHermitian_shannonRateHessian (a b x y : ℝ) :
    (shannonRateHessian a b x y).IsHermitian :=
  isSymm_shannonRateHessian a b x y

/-- Whenever `x ≠ 0`, `Convex.shannonRateHessian a b x y` is singular with determinant `0`. -/
theorem det_shannonRateHessian (a b : ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (shannonRateHessian a b x y).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [shannonRateHessian_zero_zero, shannonRateHessian_one_one, shannonRateHessian_zero_one,
    shannonRateHessian_one_zero]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  by_cases hsum : b * y + x = 0
  · simp [hsum]
  · field_simp [hx, hsum, hlog]
    ring

/-- Rank-one quadratic form factorization for `Convex.shannonRateHessian` whenever `x ≠ 0`. -/
theorem dotProduct_shannonRateHessian_mulVec (a b : ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ)
    (v : Fin 2 → ℝ) :
    v ⬝ᵥ (shannonRateHessian a b x y *ᵥ v) =
      -(a * b ^ 2 / (x * (b * y + x) ^ 2 * Real.log 2)) * (y * v 0 - x * v 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, shannonRateHessian_zero_zero,
    shannonRateHessian_zero_one, shannonRateHessian_one_zero, shannonRateHessian_one_one]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  by_cases hsum : b * y + x = 0
  · simp [hsum]
  · field_simp [hx, hsum, hlog]
    ring

/-- Negative semidefiniteness of `-shannonRateHessian a b x y` whenever `0 ≤ a`, `0 ≤ b`, and
`0 < x`. -/
theorem posSemidef_neg_shannonRateHessian {a b x : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hx : 0 < x)
    (y : ℝ) : (-shannonRateHessian a b x y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_shannonRateHessian a b x y).neg
    fun v ↦ ?_
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
    dotProduct_shannonRateHessian_mulVec a b hx.ne' y v, neg_mul, neg_neg]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact mul_nonneg (div_nonneg (mul_nonneg ha (sq_nonneg b))
    (mul_nonneg (mul_nonneg hx.le (sq_nonneg (b * y + x))) hlog.le)) (sq_nonneg (y * v 0 - x * v 1))

/-- Strict negativity of the `(0, 0)` Hessian entry when `0 < a`, `0 < b`, `0 < x`, and `0 < y`. -/
theorem shannonRateHessian_zero_zero_neg {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) : shannonRateHessian a b x y 0 0 < 0 := by
  rw [shannonRateHessian_zero_zero, neg_lt_zero]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : 0 < b * y + x := add_pos_of_nonneg_of_pos (mul_nonneg hb.le hy.le) hx
  positivity

/-- Strict negativity of the `(1, 1)` Hessian entry when `0 < a`, `0 < b`, `0 < x`, and `0 ≤ y`. -/
theorem shannonRateHessian_one_one_neg {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 ≤ y) : shannonRateHessian a b x y 1 1 < 0 := by
  rw [shannonRateHessian_one_one, neg_lt_zero]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : 0 < b * y + x := add_pos_of_nonneg_of_pos (mul_nonneg hb.le hy) hx
  positivity

/-- Strict negativity of both diagonal entries of `shannonRateHessian a b x y` when `0 < a`,
`0 < b`, `0 < x`, and `0 < y`. -/
theorem shannonRateHessian_diag_neg {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) :
    shannonRateHessian a b x y 0 0 < 0 ∧ shannonRateHessian a b x y 1 1 < 0 :=
  ⟨shannonRateHessian_zero_zero_neg ha hb hx hy, shannonRateHessian_one_one_neg ha hb hx hy.le⟩

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x := by
    convert (hasDerivAt_inv hgx).comp_hasFDerivAt x hg using 1
    ext v
    simp
  convert hf.fun_mul hinv using 1
  · ext y; simp [div_eq_mul_inv]
  · ext v; simp [div_eq_mul_inv]; ring

private lemma hasFDerivAt_shannonRatePerspective_of_ne (a b : ℝ) {p : ℝ × ℝ} (hp₁ : p.1 ≠ 0)
    (hsum : b * p.2 + p.1 ≠ 0) :
    HasFDerivAt (shannonRatePerspective a b)
      ((a * Real.logb 2 (1 + b * p.2 / p.1) - a * b * p.2 / ((b * p.2 + p.1) * Real.log 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a * b * p.1 / ((b * p.2 + p.1) * Real.log 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + b * q.2 / q.1)
      ((-(b * p.2 / p.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (b / p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hnum := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul b
    have hden := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    refine ((hasFDerivAt_fun_div hnum hden hp₁).const_add 1).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hp₁]
    ring
  have harg_ne : 1 + b * p.2 / p.1 ≠ 0 := by
    rw [show 1 + b * p.2 / p.1 = (b * p.2 + p.1) / p.1 by field_simp [hp₁]; ring]
    exact div_ne_zero hsum hp₁
  have hlog : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log (1 + b * q.2 / q.1))
      ((1 + b * p.2 / p.1)⁻¹ •
        ((-(b * p.2 / p.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (b / p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hdiv.log harg_ne
  have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fun_mul hlog
  have htot := (hprod.const_mul a).mul_const (Real.log 2)⁻¹
  have hfun : (fun q : ℝ × ℝ ↦ a * (q.1 * Real.log (1 + b * q.2 / q.1)) * (Real.log 2)⁻¹) =
      shannonRatePerspective a b := by
    ext q
    simp only [shannonRatePerspective_apply, Real.logb, div_eq_mul_inv]
    ring
  rw [hfun] at htot
  refine htot.congr_fderiv ?_
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [show 1 + b * p.2 / p.1 = (b * p.2 + p.1) / p.1 by field_simp [hp₁]; ring]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Real.logb]
  field_simp [hp₁, hsum, hlog2]
  ring

/-- **Fréchet differentiability of `shannonRatePerspective a b`** at any point `p` with `0 < p.1`
and `0 ≤ p.2` when `0 ≤ b`. -/
theorem hasFDerivAt_shannonRatePerspective (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {p : ℝ × ℝ}
    (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) :
    HasFDerivAt (shannonRatePerspective a b)
      ((a * Real.logb 2 (1 + b * p.2 / p.1) - a * b * p.2 / ((b * p.2 + p.1) * Real.log 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a * b * p.1 / ((b * p.2 + p.1) * Real.log 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_shannonRatePerspective_of_ne a b hp₁.ne'
    (add_pos_of_nonneg_of_pos (mul_nonneg hb hp₂) hp₁).ne'

private lemma hasDerivAt_shannonRatePerspective_fst_of_ne (a b : ℝ) {x y : ℝ} (hx : x ≠ 0)
    (hsum : b * y + x ≠ 0) :
    HasDerivAt (fun x' ↦ shannonRatePerspective a b (x', y))
      (a * Real.logb 2 (1 + b * y / x) - a * b * y / ((b * y + x) * Real.log 2)) x := by
  have hline : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hcomp :=
    (hasFDerivAt_shannonRatePerspective_of_ne a b (p := (x, y)) hx hsum).comp_hasDerivAt x hline
  change HasDerivAt (fun x' ↦ shannonRatePerspective a b (x', y)) _ x at hcomp
  refine hcomp.congr_deriv ?_
  simp

private lemma hasDerivAt_shannonRatePerspective_snd_of_ne (a b : ℝ) {x y : ℝ} (hx : x ≠ 0)
    (hsum : b * y + x ≠ 0) :
    HasDerivAt (fun y' ↦ shannonRatePerspective a b (x, y'))
      (a * b * x / ((b * y + x) * Real.log 2)) y := by
  have hline : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hcomp :=
    (hasFDerivAt_shannonRatePerspective_of_ne a b (p := (x, y)) hx hsum).comp_hasDerivAt y hline
  change HasDerivAt (fun y' ↦ shannonRatePerspective a b (x, y')) _ y at hcomp
  refine hcomp.congr_deriv ?_
  simp

/-- **First partial derivative of `shannonRatePerspective a b` with respect to `x`** at `0 < x`,
`0 ≤ y`, and `0 ≤ b`. -/
theorem hasDerivAt_shannonRatePerspective_fst (a : ℝ) {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 < x)
    (hy : 0 ≤ y) :
    HasDerivAt (fun x' ↦ shannonRatePerspective a b (x', y))
      (a * Real.logb 2 (1 + b * y / x) - a * b * y / ((b * y + x) * Real.log 2)) x :=
  hasDerivAt_shannonRatePerspective_fst_of_ne a b hx.ne'
    (add_pos_of_nonneg_of_pos (mul_nonneg hb hy) hx).ne'

/-- **First partial derivative of `shannonRatePerspective a b` with respect to `y`** at `0 < x`,
`0 ≤ y`, and `0 ≤ b`. -/
theorem hasDerivAt_shannonRatePerspective_snd (a : ℝ) {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 < x)
    (hy : 0 ≤ y) :
    HasDerivAt (fun y' ↦ shannonRatePerspective a b (x, y'))
      (a * b * x / ((b * y + x) * Real.log 2)) y :=
  hasDerivAt_shannonRatePerspective_snd_of_ne a b hx.ne'
    (add_pos_of_nonneg_of_pos (mul_nonneg hb hy) hx).ne'

private lemma hasDerivAt_shannonRateDerivFst_fst (a b : ℝ) {x y : ℝ} (hx : x ≠ 0)
    (hsum : b * y + x ≠ 0) :
    HasDerivAt
      (fun x' ↦ a * Real.logb 2 (1 + b * y / x') - a * b * y / ((b * y + x') * Real.log 2))
      (shannonRateHessian a b x y 0 0) x := by
  have harg : HasDerivAt (fun x' ↦ 1 + b * y / x') (-(b * y / x ^ 2)) x := by
    have hq : HasDerivAt (fun x' ↦ 1 + b * y / x') _ x :=
      ((hasDerivAt_const x (b * y)).fun_div (hasDerivAt_id x) hx).const_add 1
    refine hq.congr_deriv ?_
    simp only [id_eq]
    ring
  have harg_ne : 1 + b * y / x ≠ 0 := by
    rw [show 1 + b * y / x = (b * y + x) / x by field_simp [hx]; ring]
    exact div_ne_zero hsum hx
  have hlog : HasDerivAt (fun x' ↦ a * Real.logb 2 (1 + b * y / x'))
      (a * (-(b * y / x ^ 2) / (1 + b * y / x)) / Real.log 2) x := by
    simp only [Real.logb]
    convert ((harg.log harg_ne).div_const (Real.log 2)).const_mul a using 1
    ring
  have hden : HasDerivAt (fun x' ↦ (b * y + x') * Real.log 2) (Real.log 2) x := by
    have h1 := ((hasDerivAt_id x).const_add (b * y)).mul_const (Real.log 2)
    simpa using h1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hfrac : HasDerivAt (fun x' ↦ a * b * y / ((b * y + x') * Real.log 2))
      (-(a * b * y * Real.log 2) / ((b * y + x) * Real.log 2) ^ 2) x := by
    convert (hasDerivAt_const x (a * b * y)).fun_div hden (mul_ne_zero hsum hlog2) using 1
    ring
  convert hlog.sub hfrac using 1
  rw [shannonRateHessian_zero_zero,
    show 1 + b * y / x = (b * y + x) / x by field_simp [hx]; ring]
  field_simp [hx, hsum, hlog2]
  ring

private lemma hasDerivAt_shannonRateDerivFst_snd (a b : ℝ) {x y : ℝ} (hx : x ≠ 0)
    (hsum : b * y + x ≠ 0) :
    HasDerivAt
      (fun y' ↦ a * Real.logb 2 (1 + b * y' / x) - a * b * y' / ((b * y' + x) * Real.log 2))
      (shannonRateHessian a b x y 0 1) y := by
  have harg : HasDerivAt (fun y' ↦ 1 + b * y' / x) (b / x) y := by
    have h1 := (((hasDerivAt_id y).const_mul b).div_const x).const_add 1
    simpa using h1
  have harg_ne : 1 + b * y / x ≠ 0 := by
    rw [show 1 + b * y / x = (b * y + x) / x by field_simp [hx]; ring]
    exact div_ne_zero hsum hx
  have hlog : HasDerivAt (fun y' ↦ a * Real.logb 2 (1 + b * y' / x))
      (a * ((b / x) / (1 + b * y / x)) / Real.log 2) y := by
    simp only [Real.logb]
    convert ((harg.log harg_ne).div_const (Real.log 2)).const_mul a using 1
    ring
  have hnum : HasDerivAt (fun y' ↦ a * b * y') (a * b) y := by
    simpa using (hasDerivAt_id y).const_mul (a * b)
  have hden : HasDerivAt (fun y' ↦ (b * y' + x) * Real.log 2) (b * Real.log 2) y := by
    have h1 := (((hasDerivAt_id y).const_mul b).add_const x).mul_const (Real.log 2)
    simpa using h1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hfrac := hnum.fun_div hden (mul_ne_zero hsum hlog2)
  convert hlog.sub hfrac using 1
  rw [shannonRateHessian_zero_one,
    show 1 + b * y / x = (b * y + x) / x by field_simp [hx]; ring]
  field_simp [hx, hsum, hlog2]
  ring

private lemma hasDerivAt_shannonRateDerivSnd_fst (a b : ℝ) {x y : ℝ} (hsum : b * y + x ≠ 0) :
    HasDerivAt (fun x' ↦ a * b * x' / ((b * y + x') * Real.log 2))
      (shannonRateHessian a b x y 1 0) x := by
  have hnum : HasDerivAt (fun x' ↦ a * b * x') (a * b) x := by
    simpa using (hasDerivAt_id x).const_mul (a * b)
  have hden : HasDerivAt (fun x' ↦ (b * y + x') * Real.log 2) (Real.log 2) x := by
    have h1 := ((hasDerivAt_id x).const_add (b * y)).mul_const (Real.log 2)
    simpa using h1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert hnum.fun_div hden (mul_ne_zero hsum hlog2) using 1
  rw [shannonRateHessian_one_zero]
  field_simp [hsum, hlog2]
  ring

private lemma hasDerivAt_shannonRateDerivSnd_snd (a b : ℝ) {x y : ℝ} (hsum : b * y + x ≠ 0) :
    HasDerivAt (fun y' ↦ a * b * x / ((b * y' + x) * Real.log 2))
      (shannonRateHessian a b x y 1 1) y := by
  have hden : HasDerivAt (fun y' ↦ (b * y' + x) * Real.log 2) (b * Real.log 2) y := by
    have h1 := (((hasDerivAt_id y).const_mul b).add_const x).mul_const (Real.log 2)
    simpa using h1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert (hasDerivAt_const y (a * b * x)).fun_div hden (mul_ne_zero hsum hlog2) using 1
  rw [shannonRateHessian_one_one]
  field_simp [hsum, hlog2]
  ring

/-- Second partial derivative `∂₁² shannonRatePerspective` at `0 < x`, `0 ≤ y`, `0 ≤ b`. -/
theorem hasDerivAt_deriv_shannonRatePerspective_fst_fst (a : ℝ) {b x y : ℝ} (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun x' ↦ deriv (fun u ↦ shannonRatePerspective a b (u, y)) x')
      (shannonRateHessian a b x y 0 0) x := by
  have hsum : 0 < b * y + x := add_pos_of_nonneg_of_pos (mul_nonneg hb hy) hx
  have hnhds : ∀ᶠ x' in 𝓝 x, x' ≠ 0 ∧ b * y + x' ≠ 0 :=
    (isOpen_ne.eventually_mem hx.ne').and
      (((continuous_const.add continuous_id).isOpen_preimage _ isOpen_ne).eventually_mem hsum.ne')
  have heq : (fun x' ↦ deriv (fun u ↦ shannonRatePerspective a b (u, y)) x') =ᶠ[𝓝 x]
      (fun x' ↦ a * Real.logb 2 (1 + b * y / x') - a * b * y / ((b * y + x') * Real.log 2)) :=
    hnhds.mono fun x' ⟨hx', hs'⟩ ↦ (hasDerivAt_shannonRatePerspective_fst_of_ne a b hx' hs').deriv
  exact (hasDerivAt_shannonRateDerivFst_fst a b hx.ne' hsum.ne').congr_of_eventuallyEq heq

/-- Mixed second partial derivative `∂₂ ∂₁ shannonRatePerspective` at `0 < x`, `0 ≤ y`, `0 ≤ b`. -/
theorem hasDerivAt_deriv_shannonRatePerspective_fst_snd (a : ℝ) {b x y : ℝ} (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun y' ↦ deriv (fun u ↦ shannonRatePerspective a b (u, y')) x)
      (shannonRateHessian a b x y 0 1) y := by
  have hsum : 0 < b * y + x := add_pos_of_nonneg_of_pos (mul_nonneg hb hy) hx
  have hnhds : ∀ᶠ y' in 𝓝 y, b * y' + x ≠ 0 :=
    (((continuous_const.mul continuous_id).add continuous_const).isOpen_preimage _
      isOpen_ne).eventually_mem hsum.ne'
  have heq : (fun y' ↦ deriv (fun u ↦ shannonRatePerspective a b (u, y')) x) =ᶠ[𝓝 y]
      (fun y' ↦ a * Real.logb 2 (1 + b * y' / x) - a * b * y' / ((b * y' + x) * Real.log 2)) :=
    hnhds.mono fun y' hs' ↦ (hasDerivAt_shannonRatePerspective_fst_of_ne a b hx.ne' hs').deriv
  exact (hasDerivAt_shannonRateDerivFst_snd a b hx.ne' hsum.ne').congr_of_eventuallyEq heq

/-- Mixed second partial derivative `∂₁ ∂₂ shannonRatePerspective` at `0 < x`, `0 ≤ y`, `0 ≤ b`. -/
theorem hasDerivAt_deriv_shannonRatePerspective_snd_fst (a : ℝ) {b x y : ℝ} (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun x' ↦ deriv (fun v ↦ shannonRatePerspective a b (x', v)) y)
      (shannonRateHessian a b x y 1 0) x := by
  have hsum : 0 < b * y + x := add_pos_of_nonneg_of_pos (mul_nonneg hb hy) hx
  have hnhds : ∀ᶠ x' in 𝓝 x, x' ≠ 0 ∧ b * y + x' ≠ 0 :=
    (isOpen_ne.eventually_mem hx.ne').and
      (((continuous_const.add continuous_id).isOpen_preimage _ isOpen_ne).eventually_mem hsum.ne')
  have heq : (fun x' ↦ deriv (fun v ↦ shannonRatePerspective a b (x', v)) y) =ᶠ[𝓝 x]
      (fun x' ↦ a * b * x' / ((b * y + x') * Real.log 2)) :=
    hnhds.mono fun x' ⟨hx', hs'⟩ ↦ (hasDerivAt_shannonRatePerspective_snd_of_ne a b hx' hs').deriv
  exact (hasDerivAt_shannonRateDerivSnd_fst a b hsum.ne').congr_of_eventuallyEq heq

/-- Second partial derivative `∂₂² shannonRatePerspective` at `0 < x`, `0 ≤ y`, `0 ≤ b`. -/
theorem hasDerivAt_deriv_shannonRatePerspective_snd_snd (a : ℝ) {b x y : ℝ} (hb : 0 ≤ b)
    (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun y' ↦ deriv (fun v ↦ shannonRatePerspective a b (x, v)) y')
      (shannonRateHessian a b x y 1 1) y := by
  have hsum : 0 < b * y + x := add_pos_of_nonneg_of_pos (mul_nonneg hb hy) hx
  have hnhds : ∀ᶠ y' in 𝓝 y, b * y' + x ≠ 0 :=
    (((continuous_const.mul continuous_id).add continuous_const).isOpen_preimage _
      isOpen_ne).eventually_mem hsum.ne'
  have heq : (fun y' ↦ deriv (fun v ↦ shannonRatePerspective a b (x, v)) y') =ᶠ[𝓝 y]
      (fun y' ↦ a * b * x / ((b * y' + x) * Real.log 2)) :=
    hnhds.mono fun y' hs' ↦ (hasDerivAt_shannonRatePerspective_snd_of_ne a b hx.ne' hs').deriv
  exact (hasDerivAt_shannonRateDerivSnd_snd a b hsum.ne').congr_of_eventuallyEq heq

/-- **Second-order Hessian verification of concavity on the open quadrant** `Ioi 0 ×ˢ Ioi 0`:
proved directly from `posSemidef_neg_shannonRateHessian` via
`TauCeti.convexOn_of_hasFDerivAt_gradient` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem concaveOn_shannonRatePerspective_Ioi_of_hessian {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (shannonRatePerspective a b) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let p₀ : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := (2 : ENNReal)) (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := (2 : ENNReal)) (fun _ : Fin 2 ↦ ℝ) 1
  have hp_eval : ∀ (v : E) (i : Fin 2),
      PiLp.proj (𝕜 := ℝ) (p := (2 : ENNReal)) (fun _ : Fin 2 ↦ ℝ) i v = v.ofLp i :=
    fun _ _ ↦ rfl
  let toPairCLM : E →L[ℝ] ℝ × ℝ := p₀.prod p₁
  let F : E → ℝ := fun u ↦ -shannonRatePerspective a b (toPairCLM u)
  let s : Set E := {u : E | 0 < u 0 ∧ 0 < u 1}
  have hs_conv : Convex ℝ s :=
    ((convex_Ioi (0 : ℝ)).linear_preimage p₀.toLinearMap).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage p₁.toLinearMap)
  have hs_open : IsOpen s :=
    (isOpen_Ioi.preimage p₀.continuous).inter (isOpen_Ioi.preimage p₁.continuous)
  let g₁ : ℝ × ℝ → ℝ := fun p ↦
    -(a * Real.logb 2 (1 + b * p.2 / p.1) - a * b * p.2 / ((b * p.2 + p.1) * Real.log 2))
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ -(a * b * p.1 / ((b * p.2 + p.1) * Real.log 2))
  let phi : E → Fin 2 → ℝ := fun w i ↦ if i = 0 then g₁ (w 0, w 1) else g₂ (w 0, w 1)
  have hF_diff : ∀ u ∈ s, DifferentiableAt ℝ F u := fun u hu ↦ by
    have hfd := hasFDerivAt_shannonRatePerspective a hb (p := (u 0, u 1)) hu.1 hu.2.le
    exact (hfd.comp u toPairCLM.hasFDerivAt).neg.differentiableAt
  have hgrad_eq : ∀ u ∈ s, ∇ F u = WithLp.toLp 2 (phi u) := fun u hu ↦ by
    have hfd := ((hasFDerivAt_shannonRatePerspective a hb (p := (u 0, u 1)) hu.1 hu.2.le).comp u
      toPairCLM.hasFDerivAt).neg
    have hgrad : HasGradientAt F (WithLp.toLp 2 (phi u)) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [phi, neg_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', toPairCLM,
        ContinuousLinearMap.prod_apply, p₀, p₁, hp_eval, Fin.isValue, ↓reduceIte, one_ne_zero,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, g₁, g₂]
      ring
    exact hgrad.gradient
  let H : E → E →L[ℝ] E := fun u ↦
    (Matrix.toEuclideanLin (-shannonRateHessian a b (u 0) (u 1))).toContinuousLinearMap
  have hH_ofLp : ∀ (u v : E),
      (H u v).ofLp = (-shannonRateHessian a b (u 0) (u 1)) *ᵥ v.ofLp := fun _ _ ↦ rfl
  have hg₁_fderiv : ∀ u ∈ s, HasFDerivAt (fun w : E ↦ g₁ (toPairCLM w))
      ((-shannonRateHessian a b (u 0) (u 1) 0 0) • p₀ +
        (-shannonRateHessian a b (u 0) (u 1) 0 1) • p₁) u := fun u hu ↦ by
    have hsum : 0 < b * u 1 + u 0 := add_pos_of_nonneg_of_pos (mul_nonneg hb hu.2.le) hu.1
    have harg : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + b * q.2 / q.1)
        ((-(b * u 1 / u 0 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (b / u 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u 0, u 1) := by
      have hnum := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1))).const_mul b
      have hden := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1))
      refine ((hasFDerivAt_fun_div hnum hden hu.1.ne').const_add 1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hu.1.ne']
      ring
    have harg_ne : 1 + b * u 1 / u 0 ≠ 0 := by
      rw [show 1 + b * u 1 / u 0 = (b * u 1 + u 0) / u 0 by field_simp [hu.1.ne']; ring]
      exact div_ne_zero hsum.ne' hu.1.ne'
    have hlog := ((harg.log harg_ne).mul_const (Real.log 2)⁻¹).const_mul a
    have hnum_p :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1))).const_mul (a * b)
    have hden_p := (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1))).const_mul
      b).fun_add (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1)))).mul_const
      (Real.log 2)
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hfrac := hasFDerivAt_fun_div hnum_p hden_p (mul_ne_zero hsum.ne' hlog2)
    have hpair := (HasFDerivAt.sub hlog hfrac).neg
    have hfun : -((fun y : ℝ × ℝ ↦ a * (Real.log (1 + b * y.2 / y.1) * (Real.log 2)⁻¹)) -
        fun y : ℝ × ℝ ↦ a * b * y.2 / ((b * y.2 + y.1) * Real.log 2)) = g₁ := by
      ext q
      simp only [Pi.neg_apply, Pi.sub_apply, g₁, Real.logb, div_eq_mul_inv]
    rw [hfun] at hpair
    have hcomp : HasFDerivAt (g₁ ∘ toPairCLM) _ u :=
      HasFDerivAt.comp u hpair toPairCLM.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
      toPairCLM, p₀, p₁, hp_eval, smul_eq_mul, shannonRateHessian_zero_zero,
      shannonRateHessian_zero_one]
    rw [show 1 + b * u.ofLp 1 / u.ofLp 0 = (b * u.ofLp 1 + u.ofLp 0) / u.ofLp 0 by
      field_simp [hu.1.ne']; ring]
    field_simp [hu.1.ne', hsum.ne', hlog2]
    ring
  have hg₂_fderiv : ∀ u ∈ s, HasFDerivAt (fun w : E ↦ g₂ (toPairCLM w))
      ((-shannonRateHessian a b (u 0) (u 1) 1 0) • p₀ +
        (-shannonRateHessian a b (u 0) (u 1) 1 1) • p₁) u := fun u hu ↦ by
    have hsum : 0 < b * u 1 + u 0 := add_pos_of_nonneg_of_pos (mul_nonneg hb hu.2.le) hu.1
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hnum_p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1))).const_mul (a * b)
    have hden_p := (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1))).const_mul
      b).fun_add (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u 0, u 1)))).mul_const
      (Real.log 2)
    have hpair := (hasFDerivAt_fun_div hnum_p hden_p (mul_ne_zero hsum.ne' hlog2)).neg
    have hcomp : HasFDerivAt (g₂ ∘ toPairCLM) _ u :=
      HasFDerivAt.comp u hpair toPairCLM.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
      toPairCLM, p₀, p₁, hp_eval, smul_eq_mul, shannonRateHessian_one_zero,
      shannonRateHessian_one_one]
    field_simp [hsum.ne', hlog2]
    ring
  have hH : ∀ u ∈ s, HasFDerivAt (∇ F) (H u) u := fun u hu ↦ by
    have hev : ∇ F =ᶠ[𝓝 u] fun w : E ↦ WithLp.toLp 2 (phi w) :=
      (hs_open.eventually_mem hu).mono fun w hw ↦ hgrad_eq w hw
    have hpi : HasFDerivAt phi
        (ContinuousLinearMap.pi fun i ↦ if i = 0 then
          (-shannonRateHessian a b (u 0) (u 1) 0 0) • p₀ +
            (-shannonRateHessian a b (u 0) (u 1) 0 1) • p₁
        else
          (-shannonRateHessian a b (u 0) (u 1) 1 0) • p₀ +
            (-shannonRateHessian a b (u 0) (u 1) 1 1) • p₁) u := by
      refine hasFDerivAt_pi.2 fun i ↦ ?_
      fin_cases i
      · exact hg₁_fderiv u hu
      · exact hg₂_fderiv u hu
    have hclm :=
      (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (p := (2 : ENNReal)) (phi u)).comp u hpi
    have hcle_clm_ofLp : ∀ (f : Fin 2 → ℝ) (i : Fin 2),
        (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm :
          (Fin 2 → ℝ) →L[ℝ] E) f).ofLp i = f i :=
      fun _ _ ↦ rfl
    refine (hclm.congr_of_eventuallyEq hev).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    ext i
    rw [ContinuousLinearMap.comp_apply, hcle_clm_ofLp, hH_ofLp]
    fin_cases i
    · rw [Fin.zero_eta]
      simp only [ContinuousLinearMap.pi_apply, ↓reduceIte, add_apply, smul_apply, p₀, p₁, hp_eval,
        smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply]
    · rw [Fin.mk_one]
      simp only [ContinuousLinearMap.pi_apply, one_ne_zero, ↓reduceIte, add_apply, smul_apply, p₀,
        p₁, hp_eval, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply]
  have hpos : ∀ u ∈ s, ∀ v : E, 0 ≤ inner ℝ (H u v) v := fun u hu v ↦ by
    have hpsd := posSemidef_neg_shannonRateHessian ha hb hu.1 (u 1)
    have hdot := hpsd.dotProduct_mulVec_nonneg (WithLp.ofLp v)
    rw [star_trivial] at hdot
    rw [PiLp.inner_apply, Fin.sum_univ_two, hH_ofLp]
    simp only [RCLike.inner_apply, conj_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hdot ⊢
    linarith
  have hconv := TauCeti.convexOn_of_hasFDerivAt_gradient hs_conv hs_open hF_diff hH hpos
  let toFin2L : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }
  let fromPairL : (ℝ × ℝ) →ₗ[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp toFin2L
  have hcomp := hconv.comp_linearMap fromPairL
  have hsub : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ fromPairL ⁻¹' s := fun p hp ↦ ⟨hp.1, hp.2⟩
  have hconc : ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (-(F ∘ fromPairL)) :=
    (hcomp.subset hsub ((convex_Ioi 0).prod (convex_Ioi 0))).neg
  refine hconc.congr fun p _ ↦ ?_
  simp [F, toPairCLM, fromPairL, toFin2L, p₀, p₁, hp_eval]

end ShannonHessian

/-! ### Exponential rate–cost barrier -/

section ExpRateBarrier

/-- The *exponential rate–cost barrier* `D ↦ c / (2 ^ (α * (D - D₀)) - 1) + d`. -/
def expRateBarrier (c α D₀ d D : ℝ) : ℝ :=
  c / ((2 : ℝ) ^ (α * (D - D₀)) - 1) + d

/-- Definitional unfolding of `Convex.expRateBarrier`. -/
theorem expRateBarrier_def (c α D₀ d D : ℝ) :
    expRateBarrier c α D₀ d D = c / ((2 : ℝ) ^ (α * (D - D₀)) - 1) + d :=
  rfl

/-- Evaluation formula for `Convex.expRateBarrier`. -/
@[simp, grind =]
theorem expRateBarrier_apply (c α D₀ d D : ℝ) :
    expRateBarrier c α D₀ d D = c / ((2 : ℝ) ^ (α * (D - D₀)) - 1) + d :=
  rfl

/-- On `Ioi D₀` with `0 < α` and `0 < c`, `expRateBarrier c α D₀ d D` strictly exceeds `d`. -/
theorem expRateBarrier_gt {c α D₀ : ℝ} (d : ℝ) (hc : 0 < c) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) : d < expRateBarrier c α D₀ d D := by
  have hexp : (1 : ℝ) < (2 : ℝ) ^ (α * (D - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD))
  rw [expRateBarrier_apply]
  linarith [div_pos hc (sub_pos.2 hexp)]

/-- On `Ioi D₀` with `0 < α` and `0 ≤ c`, `d ≤ expRateBarrier c α D₀ d D`. -/
theorem expRateBarrier_ge {c α D₀ : ℝ} (d : ℝ) (hc : 0 ≤ c) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) : d ≤ expRateBarrier c α D₀ d D := by
  have hexp : (1 : ℝ) < (2 : ℝ) ^ (α * (D - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD))
  rw [expRateBarrier_apply]
  linarith [div_nonneg hc (sub_pos.2 hexp).le]

/-- **First derivative of `expRateBarrier`** at any `D ∈ Ioi D₀` when `0 < α`. -/
theorem hasDerivAt_expRateBarrier (c : ℝ) {α D₀ : ℝ} (d : ℝ) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) :
    HasDerivAt (expRateBarrier c α D₀ d)
      (-c * α * Real.log 2 * (2 : ℝ) ^ (α * (D - D₀)) /
        ((2 : ℝ) ^ (α * (D - D₀)) - 1) ^ 2) D := by
  have hexp_gt : (1 : ℝ) < (2 : ℝ) ^ (α * (D - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD))
  have hden_ne : (2 : ℝ) ^ (α * (D - D₀)) - 1 ≠ 0 := (sub_pos.2 hexp_gt).ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ α * (x - D₀)) α D := by
    simpa using ((hasDerivAt_id D).sub_const D₀).const_mul α
  have hpow : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (α * (x - D₀)))
      ((2 : ℝ) ^ (α * (D - D₀)) * Real.log 2 * α) D := by
    convert hlin.const_rpow zero_lt_two using 1
    ring
  have hsub : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (α * (x - D₀)) - 1)
      ((2 : ℝ) ^ (α * (D - D₀)) * Real.log 2 * α) D :=
    hpow.sub_const 1
  have hdiv := ((hasDerivAt_const D c).fun_div hsub hden_ne).add_const d
  have hfun : (fun x : ℝ ↦ c / ((2 : ℝ) ^ (α * (x - D₀)) - 1) + d) = expRateBarrier c α D₀ d :=
    rfl
  rw [hfun] at hdiv
  convert hdiv using 1
  ring

/-- **Second derivative of `expRateBarrier`** at any `D ∈ Ioi D₀` when `0 < α`. -/
theorem hasDerivAt_deriv_expRateBarrier (c : ℝ) {α D₀ : ℝ} (d : ℝ) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) :
    HasDerivAt (deriv (expRateBarrier c α D₀ d))
      (c * α ^ 2 * (Real.log 2) ^ 2 * (2 : ℝ) ^ (α * (D - D₀)) *
        ((2 : ℝ) ^ (α * (D - D₀)) + 1) / ((2 : ℝ) ^ (α * (D - D₀)) - 1) ^ 3) D := by
  have heq : deriv (expRateBarrier c α D₀ d) =ᶠ[𝓝 D] fun x : ℝ ↦
      -c * α * Real.log 2 * (2 : ℝ) ^ (α * (x - D₀)) / ((2 : ℝ) ^ (α * (x - D₀)) - 1) ^ 2 :=
    (isOpen_Ioi.eventually_mem hD).mono fun x hx ↦ (hasDerivAt_expRateBarrier c d hα hx).deriv
  have hexp_gt : (1 : ℝ) < (2 : ℝ) ^ (α * (D - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD))
  have hden_ne : (2 : ℝ) ^ (α * (D - D₀)) - 1 ≠ 0 := (sub_pos.2 hexp_gt).ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ α * (x - D₀)) α D := by
    simpa using ((hasDerivAt_id D).sub_const D₀).const_mul α
  have hpow : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (α * (x - D₀)))
      ((2 : ℝ) ^ (α * (D - D₀)) * Real.log 2 * α) D := by
    convert hlin.const_rpow zero_lt_two using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ ↦ -c * α * Real.log 2 * (2 : ℝ) ^ (α * (x - D₀)))
      (-c * α * Real.log 2 * ((2 : ℝ) ^ (α * (D - D₀)) * Real.log 2 * α)) D :=
    hpow.const_mul (-c * α * Real.log 2)
  have hden : HasDerivAt (fun x : ℝ ↦ ((2 : ℝ) ^ (α * (x - D₀)) - 1) ^ 2)
      (2 * ((2 : ℝ) ^ (α * (D - D₀)) - 1) ^ (2 - 1) *
        ((2 : ℝ) ^ (α * (D - D₀)) * Real.log 2 * α)) D :=
    (hpow.sub_const 1).pow 2
  have hquot := hnum.fun_div hden (pow_ne_zero 2 hden_ne)
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hden_ne]
  ring

/-- Negativity of `deriv (expRateBarrier c α D₀ d)` on `Ioi D₀` when `0 < c` and `0 < α`. -/
theorem deriv_expRateBarrier_neg {c α D₀ : ℝ} (d : ℝ) (hc : 0 < c) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) : deriv (expRateBarrier c α D₀ d) D < 0 := by
  rw [(hasDerivAt_expRateBarrier c d hα hD).deriv]
  have hexp_gt : (1 : ℝ) < (2 : ℝ) ^ (α * (D - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD))
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_pos : 0 < (2 : ℝ) ^ (α * (D - D₀)) := Real.rpow_pos_of_pos zero_lt_two _
  have hden_pos : 0 < ((2 : ℝ) ^ (α * (D - D₀)) - 1) ^ 2 := sq_pos_of_pos (sub_pos.2 hexp_gt)
  have hnum_neg : -c * α * Real.log 2 * (2 : ℝ) ^ (α * (D - D₀)) < 0 := by
    have hpos : 0 < c * α * Real.log 2 * (2 : ℝ) ^ (α * (D - D₀)) := by positivity
    linarith
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- Nonpositivity of `deriv (expRateBarrier c α D₀ d)` on `Ioi D₀` when `0 ≤ c` and `0 < α`. -/
theorem deriv_expRateBarrier_nonpos {c α D₀ : ℝ} (d : ℝ) (hc : 0 ≤ c) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) : deriv (expRateBarrier c α D₀ d) D ≤ 0 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [(hasDerivAt_expRateBarrier 0 d hα hD).deriv]; simp
  · exact (deriv_expRateBarrier_neg d hc_pos hα hD).le

/-- Positivity of `deriv^[2] (expRateBarrier c α D₀ d)` on `Ioi D₀` when `0 < c` and `0 < α`. -/
theorem deriv2_expRateBarrier_pos {c α D₀ : ℝ} (d : ℝ) (hc : 0 < c) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) : 0 < deriv^[2] (expRateBarrier c α D₀ d) D := by
  change 0 < deriv (deriv (expRateBarrier c α D₀ d)) D
  rw [(hasDerivAt_deriv_expRateBarrier c d hα hD).deriv]
  have hexp_gt : (1 : ℝ) < (2 : ℝ) ^ (α * (D - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD))
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_pos : 0 < (2 : ℝ) ^ (α * (D - D₀)) := Real.rpow_pos_of_pos zero_lt_two _
  have hden_pos : 0 < ((2 : ℝ) ^ (α * (D - D₀)) - 1) ^ 3 := pow_pos (sub_pos.2 hexp_gt) 3
  positivity

/-- Nonnegativity of `deriv^[2] (expRateBarrier c α D₀ d)` on `Ioi D₀` when `0 ≤ c` and `0 < α`. -/
theorem deriv2_expRateBarrier_nonneg {c α D₀ : ℝ} (d : ℝ) (hc : 0 ≤ c) (hα : 0 < α) {D : ℝ}
    (hD : D ∈ Ioi D₀) : 0 ≤ deriv^[2] (expRateBarrier c α D₀ d) D := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · change 0 ≤ deriv (deriv (expRateBarrier 0 α D₀ d)) D
    rw [(hasDerivAt_deriv_expRateBarrier 0 d hα hD).deriv]; simp
  · exact (deriv2_expRateBarrier_pos d hc_pos hα hD).le

/-- **Antitonicity of `expRateBarrier`** on `Ioi D₀` when `0 ≤ c` and `0 < α`. -/
theorem antitoneOn_expRateBarrier {c α D₀ : ℝ} (d : ℝ) (hc : 0 ≤ c) (hα : 0 < α) :
    AntitoneOn (expRateBarrier c α D₀ d) (Ioi D₀) := by
  intro D₁ hD₁ D₂ hD₂ hle
  simp only [expRateBarrier_apply]
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (α * (D₁ - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD₁))
  have h2 : (2 : ℝ) ^ (α * (D₁ - D₀)) ≤ (2 : ℝ) ^ (α * (D₂ - D₀)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  have hden : 0 < (2 : ℝ) ^ (α * (D₁ - D₀)) - 1 := sub_pos.2 h1
  have hdiv : c / ((2 : ℝ) ^ (α * (D₂ - D₀)) - 1) ≤ c / ((2 : ℝ) ^ (α * (D₁ - D₀)) - 1) :=
    div_le_div_of_nonneg_left hc hden (sub_le_sub_right h2 1)
  linarith

/-- **Strict antitonicity of `expRateBarrier`** on `Ioi D₀` when `0 < c` and `0 < α`. -/
theorem strictAntiOn_expRateBarrier {c α D₀ : ℝ} (d : ℝ) (hc : 0 < c) (hα : 0 < α) :
    StrictAntiOn (expRateBarrier c α D₀ d) (Ioi D₀) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  simp only [expRateBarrier_apply]
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (α * (D₁ - D₀)) :=
    Real.one_lt_rpow one_lt_two (mul_pos hα (sub_pos.2 hD₁))
  have h2 : (2 : ℝ) ^ (α * (D₁ - D₀)) < (2 : ℝ) ^ (α * (D₂ - D₀)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by gcongr)
  have hden : 0 < (2 : ℝ) ^ (α * (D₁ - D₀)) - 1 := sub_pos.2 h1
  have hdiv : c / ((2 : ℝ) ^ (α * (D₂ - D₀)) - 1) < c / ((2 : ℝ) ^ (α * (D₁ - D₀)) - 1) :=
    div_lt_div_of_pos_left hc hden (sub_lt_sub_right h2 1)
  linarith

/-- **Convexity of `expRateBarrier`** on `Ioi D₀` when `0 ≤ c` and `0 < α`. -/
theorem convexOn_expRateBarrier {c α D₀ : ℝ} (d : ℝ) (hc : 0 ≤ c) (hα : 0 < α) :
    ConvexOn ℝ (Ioi D₀) (expRateBarrier c α D₀ d) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioi D₀) ?_ ?_ fun D hD ↦
    deriv2_expRateBarrier_nonneg d hc hα hD
  · exact fun D hD ↦ (hasDerivAt_expRateBarrier c d hα hD).differentiableAt.differentiableWithinAt
  · exact fun D hD ↦
      (hasDerivAt_deriv_expRateBarrier c d hα hD).differentiableAt.differentiableWithinAt

/-- **Strict convexity of `expRateBarrier`** on `Ioi D₀` when `0 < c` and `0 < α`. -/
theorem strictConvexOn_expRateBarrier {c α D₀ : ℝ} (d : ℝ) (hc : 0 < c) (hα : 0 < α) :
    StrictConvexOn ℝ (Ioi D₀) (expRateBarrier c α D₀ d) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi D₀) ?_ fun D hD ↦
    deriv2_expRateBarrier_pos d hc hα hD
  exact fun D hD ↦ (hasDerivAt_expRateBarrier c d hα hD).continuousAt.continuousWithinAt

end ExpRateBarrier

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation `shannonRatePerspective 1 1 (1, 1) = 1`. -/
theorem shannonRatePerspective_one_one_one_one : shannonRatePerspective 1 1 (1, 1) = 1 := by
  simp only [shannonRatePerspective_apply, one_mul, div_one]
  norm_num [Real.logb_self_eq_one one_lt_two]

/-- Concrete evaluation `shannonRatePerspective 1 1 (1, 3) = 2`. -/
theorem shannonRatePerspective_one_one_one_three : shannonRatePerspective 1 1 (1, 3) = 2 := by
  simp only [shannonRatePerspective_apply, one_mul, div_one]
  rw [show (1 : ℝ) + 3 = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    Real.logb_rpow zero_lt_two (by norm_num)]

/-- Concrete non-vacuity witness for `shannonRateHessian` at `(1, 1, 1, 1)`: negated Hessian is
positive semidefinite, determinant vanishes, and both diagonal entries are strictly negative. -/
theorem shannonRatePerspective_witness_hessian :
    (-shannonRateHessian 1 1 1 1).PosSemidef ∧
      (shannonRateHessian 1 1 1 1).det = 0 ∧
      shannonRateHessian 1 1 1 1 0 0 < 0 ∧
      shannonRateHessian 1 1 1 1 1 1 < 0 :=
  ⟨posSemidef_neg_shannonRateHessian zero_le_one zero_le_one zero_lt_one 1,
    det_shannonRateHessian 1 1 one_ne_zero 1,
    shannonRateHessian_zero_zero_neg zero_lt_one zero_lt_one zero_lt_one zero_lt_one,
    shannonRateHessian_one_one_neg zero_lt_one zero_lt_one zero_lt_one zero_le_one⟩

/-- Sharpness of `0 ≤ x`: `shannonRatePerspective 1 1` fails to be concave on
`Iio (0 : ℝ) ×ˢ Ici (0 : ℝ)` (even inside the region `1 + y / x > 0` where `x < -1`). -/
theorem not_concaveOn_shannonRatePerspective_Iio :
    ¬ ConcaveOn ℝ (Iio (0 : ℝ) ×ˢ Ici (0 : ℝ)) (shannonRatePerspective 1 1) := by
  intro hconc
  have h1 : ((-2 : ℝ), (1 : ℝ)) ∈ Iio (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨by norm_num, by norm_num⟩
  have h2 : ((-8 / 7 : ℝ), (1 : ℝ)) ∈ Iio (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hineq := hconc.right h1 h2 (by norm_num : (0 : ℝ) ≤ 2 / 9) (by norm_num : (0 : ℝ) ≤ 7 / 9)
    (by norm_num)
  have hcomb : (2 / 9 : ℝ) • ((-2 : ℝ), (1 : ℝ)) + (7 / 9 : ℝ) • ((-8 / 7 : ℝ), (1 : ℝ)) =
      ((-4 / 3 : ℝ), (1 : ℝ)) := by
    ext <;> norm_num
  rw [hcomb] at hineq
  have hv1 : shannonRatePerspective 1 1 ((-2 : ℝ), (1 : ℝ)) = 2 := by
    rw [shannonRatePerspective_apply]
    have hlog : Real.logb 2 (1 + 1 * 1 / (-2)) = -1 := by
      rw [show (1 : ℝ) + 1 * 1 / (-2) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        Real.logb_rpow zero_lt_two (by norm_num)]
    rw [hlog]; norm_num
  have hv2 : shannonRatePerspective 1 1 ((-8 / 7 : ℝ), (1 : ℝ)) = 24 / 7 := by
    rw [shannonRatePerspective_apply]
    have hlog : Real.logb 2 (1 + 1 * 1 / (-8 / 7)) = -3 := by
      rw [show (1 : ℝ) + 1 * 1 / (-8 / 7) = (2 : ℝ) ^ (-3 : ℝ) by norm_num,
        Real.logb_rpow zero_lt_two (by norm_num)]
    rw [hlog]; norm_num
  have hvm : shannonRatePerspective 1 1 ((-4 / 3 : ℝ), (1 : ℝ)) = 8 / 3 := by
    rw [shannonRatePerspective_apply]
    have hlog : Real.logb 2 (1 + 1 * 1 / (-4 / 3)) = -2 := by
      rw [show (1 : ℝ) + 1 * 1 / (-4 / 3) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        Real.logb_rpow zero_lt_two (by norm_num)]
    rw [hlog]; norm_num
  simp only [smul_eq_mul] at hineq
  rw [hv1, hv2, hvm] at hineq
  norm_num at hineq

/-- Sharpness of `0 ≤ x` in the first coordinate slice: `x ↦ shannonRatePerspective 1 1 (x, 1)`
fails to be concave on `Iio 0`. -/
theorem not_concaveOn_shannonRatePerspective_fst_Iio :
    ¬ ConcaveOn ℝ (Iio (0 : ℝ)) (fun x ↦ shannonRatePerspective 1 1 (x, 1)) := by
  intro hconc
  have hineq := hconc.right (by norm_num : (-2 : ℝ) ∈ Iio 0) (by norm_num : (-8 / 7 : ℝ) ∈ Iio 0)
    (by norm_num : (0 : ℝ) ≤ 2 / 9) (by norm_num : (0 : ℝ) ≤ 7 / 9) (by norm_num)
  have hcomb : (2 / 9 : ℝ) • (-2 : ℝ) + (7 / 9 : ℝ) • (-8 / 7 : ℝ) = -4 / 3 := by norm_num
  rw [hcomb] at hineq
  have hv1 : shannonRatePerspective 1 1 (-2, 1) = 2 := by
    rw [shannonRatePerspective_apply,
      show (1 : ℝ) + 1 * 1 / (-2) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two (by norm_num)]
    norm_num
  have hv2 : shannonRatePerspective 1 1 (-8 / 7, 1) = 24 / 7 := by
    rw [shannonRatePerspective_apply,
      show (1 : ℝ) + 1 * 1 / (-8 / 7) = (2 : ℝ) ^ (-3 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two (by norm_num)]
    norm_num
  have hvm : shannonRatePerspective 1 1 (-4 / 3, 1) = 8 / 3 := by
    rw [shannonRatePerspective_apply,
      show (1 : ℝ) + 1 * 1 / (-4 / 3) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two (by norm_num)]
    norm_num
  simp only [smul_eq_mul] at hineq
  rw [hv1, hv2, hvm] at hineq
  norm_num at hineq

/-- Exact values of the unit exponential rate–cost barrier `expRateBarrier 1 1 0 0` at `1, 2, 3`. -/
theorem expRateBarrier_unit_evals :
    expRateBarrier 1 1 0 0 1 = 1 ∧
      expRateBarrier 1 1 0 0 2 = 1 / 3 ∧
      expRateBarrier 1 1 0 0 3 = 1 / 7 := by
  simp only [expRateBarrier_apply, sub_zero, one_mul, add_zero]
  norm_num

/-- Strict convexity witness for `expRateBarrier 1 1 0 0` on `Ioi 0`. -/
theorem strictConvexOn_expRateBarrier_unit :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (expRateBarrier 1 1 0 0) :=
  strictConvexOn_expRateBarrier 0 zero_lt_one zero_lt_one

/-- Sharpness of `0 ≤ c`: for `c = -1`, `expRateBarrier (-1) 1 0 0` fails to be convex on
`Ioi 0`. -/
theorem not_convexOn_expRateBarrier_neg_one :
    ¬ ConvexOn ℝ (Ioi (0 : ℝ)) (expRateBarrier (-1) 1 0 0) := by
  intro hconv
  have hineq := hconv.right (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (3 : ℝ) ∈ Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 := by norm_num
  rw [hcomb] at hineq
  simp only [expRateBarrier_apply, sub_zero, one_mul, add_zero, smul_eq_mul] at hineq
  norm_num at hineq

/-- Sharpness of `D ∈ Ioi D₀`: for `c = 1`, `expRateBarrier 1 1 0 0` fails to be convex on
`Iio 0`. -/
theorem not_convexOn_expRateBarrier_Iio :
    ¬ ConvexOn ℝ (Iio (0 : ℝ)) (expRateBarrier 1 1 0 0) := by
  intro hconv
  have hineq := hconv.right (by norm_num : (-3 : ℝ) ∈ Iio 0) (by norm_num : (-1 : ℝ) ∈ Iio 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (-3 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ) = -2 := by norm_num
  rw [hcomb] at hineq
  simp only [expRateBarrier_apply, sub_zero, one_mul, add_zero, smul_eq_mul] at hineq
  rw [show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num,
    show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num,
    show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num] at hineq
  norm_num at hineq

end Witnesses

end Convex
end
end
