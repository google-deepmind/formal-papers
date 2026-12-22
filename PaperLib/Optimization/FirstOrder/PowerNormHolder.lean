/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.HolderSmoothness

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hölder Gradient Continuity of Power-of-Norm Potentials

Coordinate-free Fréchet calculus, sharp global Hölder gradient smoothness, fractional power-norm
Taylor expansions, Young-coupled norm-addition bounds, finite-sum power inequalities, and
sharpness witnesses for the Euclidean power-of-norm potential `x ↦ ‖x‖ ^ α` on real inner product
spaces `E`:

- **Power-of-norm potential and Riesz gradient** (`Optimization.normPower`,
  `Optimization.normPowerGrad`): algebraic identities at `0`, negation, real scalar multiplication,
  quadratic specialization at `α = 2`, gradient norm `‖normPowerGrad α x‖ = α * ‖x‖ ^ (α - 1)`,
  and Euler radial pairing `⟪normPowerGrad α x, x⟫_ℝ = α * ‖x‖ ^ α` for `1 < α`.
- **Global Fréchet differentiability** (`Optimization.hasFDerivAt_normPower`,
  `Optimization.differentiable_normPower`, `Optimization.fderiv_normPower`): for every `1 < α`,
  `normPower α` is Fréchet differentiable at every `x : E` (including the origin `x = 0`) with
  Riesz gradient `normPowerGrad α x = (α * ‖x‖ ^ (α - 2)) • x`.
- **Sharp global Hölder gradient continuity**: for `1 < α ≤ 2` and all `x, y : E`,
  `‖normPowerGrad α x - normPowerGrad α y‖ ≤ 2 ^ (2 - α) * α * ‖x - y‖ ^ (α - 1)`
  (`Optimization.norm_normPowerGrad_sub_le`), established on arbitrary real inner product spaces by
  an elementary coordinate-free concavity argument on unit-sphere inner products, yielding
  `Optimization.hasHolderGradOn_normPower` and `Optimization.hasHolderCurvatureOn_normPower` on
  `Set.univ`.
- **Fractional Taylor expansions, Young coupling, and finite-sum convexity**: the two-sided
  expansion `|‖u + v‖ ^ α - ‖u‖ ^ α - α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ| ≤ 2 ^ (2 - α) * ‖v‖ ^ α`
  (`Optimization.abs_norm_add_rpow_sub_le`), linearized upper bound
  (`Optimization.norm_add_rpow_le_linear_add`), parameterized Young-coupled norm-addition bound
  (`Optimization.norm_add_rpow_le_young`), and Jensen finite-sum inequality
  `‖∑ i ∈ s, w i‖ ^ α ≤ (s.card : ℝ) ^ (α - 1) * ∑ i ∈ s, ‖w i‖ ^ α` for `1 ≤ α`
  (`Optimization.norm_sum_rpow_le`).
- **Sharpness and optimality witnesses**: exact antipodal equality on the unit sphere
  (`Optimization.norm_normPowerGrad_sub_neg_self`), optimality of the Hölder constant
  `2 ^ (2 - α) * α` on nontrivial spaces (`Optimization.not_hasHolderGradOn_normPower_of_lt`,
  `Optimization.exists_not_hasHolderGradOn_normPower_of_lt`), and failure of global Hölder
  gradient continuity whenever `2 < α` (`Optimization.not_hasHolderGradOn_normPower_of_two_lt`).

## Main declarations

- **Potential & Riesz gradient**: `Optimization.normPower`, `Optimization.normPower_def`,
  `Optimization.normPower_apply`, `Optimization.normPower_zero`, `Optimization.normPower_neg`,
  `Optimization.normPower_smul`, `Optimization.normPower_nonneg`, `Optimization.normPower_two`,
  `Optimization.normPowerGrad`, `Optimization.normPowerGrad_def`,
  `Optimization.normPowerGrad_apply`, `Optimization.normPowerGrad_zero`,
  `Optimization.normPowerGrad_neg`, `Optimization.normPowerGrad_smul`,
  `Optimization.normPowerGrad_smul_of_nonneg`, `Optimization.normPowerGrad_two`,
  `Optimization.norm_normPowerGrad`, `Optimization.inner_normPowerGrad_self`.
- **Global Fréchet calculus**: `Optimization.hasFDerivAt_normPower`,
  `Optimization.differentiable_normPower`, `Optimization.fderiv_normPower`.
- **Sharp Hölder gradient continuity & curvature**: `Optimization.norm_normPowerGrad_sub_le`,
  `Optimization.hasHolderGradOn_normPower`, `Optimization.hasHolderCurvatureOn_normPower`.
- **Power-norm expansions & finite-sum bounds**: `Optimization.abs_norm_add_rpow_sub_le`,
  `Optimization.norm_add_rpow_le_linear_add`, `Optimization.norm_add_rpow_le_young`,
  `Optimization.norm_sum_rpow_le`, `Optimization.norm_add_rpow_le_two_rpow_mul`.
- **Sharpness witnesses**: `Optimization.norm_normPowerGrad_sub_neg_self`,
  `Optimization.not_hasHolderGradOn_normPower_of_lt`,
  `Optimization.exists_not_hasHolderGradOn_normPower_of_lt`,
  `Optimization.not_hasHolderGradOn_normPower_of_two_lt`.

## References

* Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang Deng, *Complexity of normalized stochastic
  first-order methods with momentum under heavy-tailed noise*, arXiv:2506.11214 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Power-of-norm potential and Riesz gradient -/

section PowerNormPotential

variable {E : Type*} [NormedAddCommGroup E]

/-- The power-of-norm potential `x ↦ ‖x‖ ^ α` on a normed additive commutative group `E`. -/
def normPower (α : ℝ) (x : E) : ℝ :=
  ‖x‖ ^ α

/-- Unapplied definitional formula for `Optimization.normPower`. -/
theorem normPower_def (α : ℝ) :
    normPower (E := E) α = fun x ↦ ‖x‖ ^ α := by rfl

@[simp, grind =]
theorem normPower_apply (α : ℝ) (x : E) :
    normPower α x = ‖x‖ ^ α := by rfl

/-- When `0 < α`, `normPower α` vanishes at the origin. -/
theorem normPower_zero {α : ℝ} (hα : 0 < α) :
    normPower α (0 : E) = 0 := by
  rw [normPower_apply, norm_zero, Real.zero_rpow hα.ne']

/-- `normPower α` is even with respect to negation. -/
theorem normPower_neg (α : ℝ) (x : E) :
    normPower α (-x) = normPower α x := by
  rw [normPower_apply, normPower_apply, norm_neg]

/-- `normPower α x` is nonnegative for all `α : ℝ` and `x : E`. -/
theorem normPower_nonneg (α : ℝ) (x : E) :
    0 ≤ normPower α x := by
  rw [normPower_apply]
  exact Real.rpow_nonneg (norm_nonneg x) α

/-- At `α = 2`, `normPower 2 x` coincides with the squared norm `‖x‖ ^ 2`. -/
theorem normPower_two (x : E) :
    normPower 2 x = ‖x‖ ^ 2 := by
  rw [normPower_apply, Real.rpow_two]

end PowerNormPotential

section PowerNormGradDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive homogeneity of degree `α` under scalar multiplication:
`normPower α (c • x) = |c| ^ α * normPower α x`. -/
theorem normPower_smul (α c : ℝ) (x : E) :
    normPower α (c • x) = |c| ^ α * normPower α x := by
  rw [normPower_apply, normPower_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg x)]

/-- The Riesz gradient `(α * ‖x‖ ^ (α - 2)) • x` of `Optimization.normPower α` on a real inner
product space `E`, vanishing at `x = 0`. -/
def normPowerGrad (α : ℝ) (x : E) : E :=
  (α * ‖x‖ ^ (α - 2)) • x

/-- Unapplied definitional formula for `Optimization.normPowerGrad`. -/
theorem normPowerGrad_def (α : ℝ) :
    normPowerGrad (E := E) α = fun x ↦ (α * ‖x‖ ^ (α - 2)) • x := by rfl

@[simp, grind =]
theorem normPowerGrad_apply (α : ℝ) (x : E) :
    normPowerGrad α x = (α * ‖x‖ ^ (α - 2)) • x := by rfl

/-- `normPowerGrad α` vanishes unconditionally at the origin. -/
@[grind =]
theorem normPowerGrad_zero (α : ℝ) :
    normPowerGrad α (0 : E) = 0 := by
  rw [normPowerGrad_apply, smul_zero]

/-- `normPowerGrad α` is odd with respect to negation. -/
theorem normPowerGrad_neg (α : ℝ) (x : E) :
    normPowerGrad α (-x) = -normPowerGrad α x := by
  rw [normPowerGrad_apply, normPowerGrad_apply, norm_neg, smul_neg]

/-- Signed homogeneity of `normPowerGrad α` under real scalar multiplication. -/
theorem normPowerGrad_smul (α c : ℝ) (x : E) :
    normPowerGrad α (c • x) = (|c| ^ (α - 2) * c) • normPowerGrad α x := by
  rw [normPowerGrad_apply, normPowerGrad_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg x), smul_smul, smul_smul]
  congr 1
  ring

/-- Nonnegative-scalar homogeneity of `normPowerGrad α` of degree `α - 1` when `1 < α`. -/
theorem normPowerGrad_smul_of_nonneg {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c) (x : E) :
    normPowerGrad α (c • x) = c ^ (α - 1) • normPowerGrad α x := by
  rw [normPowerGrad_smul, abs_of_nonneg hc]
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [mul_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
  · congr 1
    calc
      c ^ (α - 2) * c = c ^ (α - 2) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = c ^ (α - 1) := by rw [← Real.rpow_add hc_pos]; congr 1; ring

/-- At `α = 2`, `normPowerGrad 2 x` reduces to `(2 : ℝ) • x`. -/
theorem normPowerGrad_two (x : E) :
    normPowerGrad 2 x = (2 : ℝ) • x := by
  rw [normPowerGrad_apply]
  norm_num

/-- For `1 < α`, the norm of `normPowerGrad α x` equals `α * ‖x‖ ^ (α - 1)` for every `x : E`
(including `x = 0`). -/
theorem norm_normPowerGrad {α : ℝ} (hα : 1 < α) (x : E) :
    ‖normPowerGrad α x‖ = α * ‖x‖ ^ (α - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [normPowerGrad_zero, norm_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0), mul_zero]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hα_pos : 0 < α := by linarith
    rw [normPowerGrad_apply, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hα_pos.le (Real.rpow_nonneg hxn.le _)), mul_assoc]
    congr 1
    calc
      ‖x‖ ^ (α - 2) * ‖x‖ = ‖x‖ ^ (α - 2) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ (α - 1) := by rw [← Real.rpow_add hxn]; congr 1; ring

/-- Euler radial identity `⟪normPowerGrad α x, x⟫_ℝ = α * ‖x‖ ^ α` for `1 < α` and all `x : E`. -/
theorem inner_normPowerGrad_self {α : ℝ} (hα : 1 < α) (x : E) :
    ⟪normPowerGrad α x, x⟫_ℝ = α * ‖x‖ ^ α := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [normPowerGrad_zero, inner_zero_left, norm_zero, Real.zero_rpow (by linarith : α ≠ 0),
      mul_zero]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [normPowerGrad_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_add hxn]
    congr 1
    ring

end PowerNormGradDefs

/-! ### Global Fréchet differentiability -/

section FrechetCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global Fréchet differentiability of `normPower α` for `1 < α`: at every `x : E` (including
`x = 0`), `normPower α` has Fréchet derivative `innerSL ℝ (normPowerGrad α x)`. -/
theorem hasFDerivAt_normPower {α : ℝ} (hα : 1 < α) (x : E) :
    HasFDerivAt (normPower (E := E) α) (innerSL ℝ (normPowerGrad α x)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [normPowerGrad_zero, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hfun : (fun h : E ↦ normPower α ((0 : E) + h) - normPower α (0 : E) -
        (0 : E →L[ℝ] ℝ) h) = fun h : E ↦ ‖h‖ ^ α := by
      ext h
      rw [zero_add, zero_apply, sub_zero, normPower_zero (by linarith), sub_zero, normPower_apply]
    rw [hfun, Asymptotics.isLittleO_iff]
    intro c hc
    have hα1 : 0 < α - 1 := by linarith
    set δ : ℝ := c ^ (1 / (α - 1))
    have hδ : 0 < δ := Real.rpow_pos_of_pos hc _
    filter_upwards [ball_mem_nhds (0 : E) hδ] with h hh
    rw [mem_ball_zero_iff] at hh
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [Real.zero_rpow (by linarith : α ≠ 0)]
    · have hhn : 0 < ‖h‖ := norm_pos_iff.2 hh0
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hhn.le _)]
      have hsplit : ‖h‖ ^ α = ‖h‖ ^ (α - 1) * ‖h‖ := by
        rw [← Real.rpow_add_one hhn.ne', sub_add_cancel]
      have hpow : ‖h‖ ^ (α - 1) ≤ c :=
        (Real.rpow_lt_rpow hhn.le hh hα1).le.trans_eq <| by
          dsimp only [δ]
          rw [← Real.rpow_mul hc.le, one_div_mul_cancel hα1.ne', Real.rpow_one]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hpow hhn.le
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hx2 : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hxn).ne'
    have houter : HasDerivAt (fun s : ℝ ↦ s ^ (α / 2))
        ((α / 2) * (‖x‖ ^ 2) ^ (α / 2 - 1)) (‖x‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hx2)
    have hinner : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hcomp := houter.comp_hasFDerivAt x hinner
    have heq : ((fun s : ℝ ↦ s ^ (α / 2)) ∘ fun y : E ↦ ‖y‖ ^ 2) = normPower (E := E) α := by
      ext y
      simp only [Function.comp_apply, normPower_apply, ← Real.rpow_two,
        ← Real.rpow_mul (norm_nonneg y)]
      congr 1
      ring
    rw [heq] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    have hrpow : (‖x‖ ^ 2) ^ (α / 2 - 1) = ‖x‖ ^ (α - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hxn.le]
      congr 1
      ring
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
      normPowerGrad_apply, real_inner_smul_left, hrpow]
    ring

/-- For `1 < α`, `normPower α` is globally Fréchet differentiable over `ℝ` on `E`. -/
theorem differentiable_normPower {α : ℝ} (hα : 1 < α) :
    Differentiable ℝ (normPower (E := E) α) :=
  fun x ↦ (hasFDerivAt_normPower hα x).differentiableAt

/-- Explicit formula for the Fréchet derivative `fderiv ℝ (normPower α) x` when `1 < α`. -/
theorem fderiv_normPower {α : ℝ} (hα : 1 < α) (x : E) :
    fderiv ℝ (normPower (E := E) α) x = innerSL ℝ (normPowerGrad α x) :=
  (hasFDerivAt_normPower hα x).fderiv

end FrechetCalculus

/-! ### Sharp global Hölder gradient continuity and curvature -/

section HolderContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma concaveOn_rpow_Ici {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ p) := by
  rcases hp₁.eq_or_lt with rfl | hplt
  · have hid : (fun z : ℝ ↦ z ^ (1 : ℝ)) = id := funext Real.rpow_one
    rw [hid]
    exact concaveOn_id (convex_Ici 0)
  · exact (Real.strictConcaveOn_rpow hp₀ hplt).concaveOn

private lemma rpow_sq_eq_sq_rpow {a p : ℝ} (ha : 0 ≤ a) :
    (a ^ p) ^ 2 = (a ^ 2) ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_two]

private lemma scalar_unit_sphere_rpow_ineq {p r t : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    1 - 2 * r ^ p * t + (r ^ p) ^ 2 ≤ (2 ^ (1 - p)) ^ 2 * (1 - 2 * r * t + r ^ 2) ^ p := by
  have hconc := concaveOn_rpow_Ici hp₀ hp₁
  have h2ge1 : (1 : ℝ) ≤ 2 ^ (1 - p) := Real.one_le_rpow one_le_two (by linarith)
  have hrp_le_one : r ^ p ≤ 1 :=
    (Real.rpow_le_rpow hr₀.le hr₁ hp₀.le).trans_eq (Real.one_rpow p)
  have hr_le_rp : r ≤ r ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ hp₁
  have h1mr_le : 1 - r ≤ (1 - r) ^ p := by
    rcases (sub_nonneg.2 hr₁).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hp₀.ne']
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos (by linarith : 1 - r ≤ 1) hp₁
  have hend₁ : 1 - r ^ p ≤ 2 ^ (1 - p) * (1 - r) ^ p := by
    calc
      1 - r ^ p ≤ 1 - r := by linarith
      _ ≤ (1 - r) ^ p := h1mr_le
      _ ≤ 2 ^ (1 - p) * (1 - r) ^ p :=
        le_mul_of_one_le_left (Real.rpow_nonneg (sub_nonneg.2 hr₁) p) h2ge1
  have hend₁_sq : (1 - r ^ p) ^ 2 ≤ (2 ^ (1 - p)) ^ 2 * ((1 - r) ^ 2) ^ p := by
    have hsq : (1 - r ^ p) ^ 2 ≤ (2 ^ (1 - p) * (1 - r) ^ p) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hrp_le_one) hend₁ 2
    rwa [mul_pow, rpow_sq_eq_sq_rpow (sub_nonneg.2 hr₁)] at hsq
  have hmid := hconc.2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hr₀.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hmid
  have hdiv_rpow : (1 / 2 * 1 + 1 / 2 * r) ^ p = (1 + r) ^ p / 2 ^ p := by
    rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * r = (1 + r) / 2 by ring,
      Real.div_rpow (by linarith) zero_le_two p]
  rw [hdiv_rpow] at hmid
  have hend₂ : 1 + r ^ p ≤ 2 ^ (1 - p) * (1 + r) ^ p := by
    have h2pow : (2 : ℝ) / 2 ^ p = 2 ^ (1 - p) := by
      rw [Real.rpow_sub zero_lt_two 1 p, Real.rpow_one]
    have hmul2 : 1 + r ^ p ≤ 2 * ((1 + r) ^ p / 2 ^ p) := by linarith
    calc
      1 + r ^ p ≤ 2 * ((1 + r) ^ p / 2 ^ p) := hmul2
      _ = (2 / 2 ^ p) * (1 + r) ^ p := by ring
      _ = 2 ^ (1 - p) * (1 + r) ^ p := by rw [h2pow]
  have hend₂_sq : (1 + r ^ p) ^ 2 ≤ (2 ^ (1 - p)) ^ 2 * ((1 + r) ^ 2) ^ p := by
    have hsq : (1 + r ^ p) ^ 2 ≤ (2 ^ (1 - p) * (1 + r) ^ p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hend₂ 2
    rwa [mul_pow, rpow_sq_eq_sq_rpow (a := 1 + r) (by linarith)] at hsq
  set a : ℝ := (1 + t) / 2
  set b : ℝ := (1 - t) / 2
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hcomb := hconc.2 (mem_Ici.2 (sq_nonneg (1 - r))) (mem_Ici.2 (sq_nonneg (1 + r))) ha hb hab
  simp only [smul_eq_mul] at hcomb
  have hquad_r : a * (1 - r) ^ 2 + b * (1 + r) ^ 2 = 1 - 2 * r * t + r ^ 2 := by
    dsimp only [a, b]; ring
  have hquad_rp : a * (1 - r ^ p) ^ 2 + b * (1 + r ^ p) ^ 2 = 1 - 2 * r ^ p * t + (r ^ p) ^ 2 := by
    dsimp only [a, b]; ring
  rw [hquad_r] at hcomb
  calc
    1 - 2 * r ^ p * t + (r ^ p) ^ 2
        = a * (1 - r ^ p) ^ 2 + b * (1 + r ^ p) ^ 2 := hquad_rp.symm
    _ ≤ a * ((2 ^ (1 - p)) ^ 2 * ((1 - r) ^ 2) ^ p) +
          b * ((2 ^ (1 - p)) ^ 2 * ((1 + r) ^ 2) ^ p) :=
        add_le_add (mul_le_mul_of_nonneg_left hend₁_sq ha) (mul_le_mul_of_nonneg_left hend₂_sq hb)
    _ = (2 ^ (1 - p)) ^ 2 * (a * ((1 - r) ^ 2) ^ p + b * ((1 + r) ^ 2) ^ p) := by ring
    _ ≤ (2 ^ (1 - p)) ^ 2 * (1 - 2 * r * t + r ^ 2) ^ p :=
        mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)

private lemma norm_sub_smul_sq_of_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (s : ℝ) :
    ‖u - s • v‖ ^ 2 = 1 - 2 * s * ⟪u, v⟫_ℝ + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
  ring

private lemma norm_rpow_sub_one_smul_sub_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (x y : E) :
    ‖(‖x‖ ^ (p - 1)) • x - (‖y‖ ^ (p - 1)) • y‖ ≤ 2 ^ (1 - p) * ‖x - y‖ ^ p := by
  wlog hyx : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact this y x (le_of_not_ge hyx)
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [smul_zero, sub_zero, sub_zero]
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [smul_zero, norm_zero, Real.zero_rpow hp₀.ne', mul_zero]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hnorm : ‖(‖x‖ ^ (p - 1)) • x‖ = ‖x‖ ^ p := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hxn.le _),
          ← Real.rpow_add_one hxn.ne', sub_add_cancel]
      rw [hnorm]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hxn.le p)
        (Real.one_le_rpow one_le_two (by linarith))
  · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hxn : 0 < ‖x‖ := hyn.trans_le hyx
    set u : E := ‖x‖⁻¹ • x
    set v : E := ‖y‖⁻¹ • y
    set r : ℝ := ‖y‖ / ‖x‖
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hyn.le), inv_mul_cancel₀ hyn.ne']
    have hr₀ : 0 < r := div_pos hyn hxn
    have hr₁ : r ≤ 1 := (div_le_one hxn).2 hyx
    have hx_eq : (‖x‖ ^ (p - 1)) • x = (‖x‖ ^ p) • u := by
      dsimp only [u]
      rw [smul_smul, Real.rpow_sub_one hxn.ne' p, div_eq_mul_inv]
    have hy_eq : (‖y‖ ^ (p - 1)) • y = (‖x‖ ^ p) • ((r ^ p) • v) := by
      dsimp only [v, r]
      rw [smul_smul, smul_smul, Real.div_rpow hyn.le hxn.le p,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hxn p).ne', Real.rpow_sub_one hyn.ne' p,
        div_eq_mul_inv]
    have hsub_eq : x - y = ‖x‖ • (u - r • v) := by
      dsimp only [u, v, r]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ hxn.ne', mul_inv_cancel₀ hyn.ne', one_smul]
    have hlhs : ‖(‖x‖ ^ (p - 1)) • x - (‖y‖ ^ (p - 1)) • y‖ = ‖x‖ ^ p * ‖u - (r ^ p) • v‖ := by
      rw [hx_eq, hy_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hxn.le p)]
    have hrhs : 2 ^ (1 - p) * ‖x - y‖ ^ p = ‖x‖ ^ p * (2 ^ (1 - p) * ‖u - r • v‖ ^ p) := by
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg hxn.le,
        Real.mul_rpow hxn.le (norm_nonneg (u - r • v))]
      ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hxn.le p)
    have hcs : |⟪u, v⟫_ℝ| ≤ 1 := by simpa only [hu, hv, mul_one] using abs_real_inner_le_norm u v
    obtain ⟨ht₁, ht₂⟩ := abs_le.1 hcs
    have hsq_ineq := scalar_unit_sphere_rpow_ineq hp₀ hp₁ hr₀ hr₁ ht₁ ht₂
    rw [← norm_sub_smul_sq_of_unit hu hv (r ^ p), ← norm_sub_smul_sq_of_unit hu hv r,
      ← rpow_sq_eq_sq_rpow (norm_nonneg (u - r • v)), ← mul_pow] at hsq_ineq
    have hrhs_nn : 0 ≤ 2 ^ (1 - p) * ‖u - r • v‖ ^ p :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (norm_nonneg _) _)
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 hsq_ineq

/-- Sharp global `(α - 1)`-Hölder continuity of `normPowerGrad α` on a real inner product space:
for `1 < α ≤ 2` and all `x, y : E`,
`‖normPowerGrad α x - normPowerGrad α y‖ ≤ 2 ^ (2 - α) * α * ‖x - y‖ ^ (α - 1)`. -/
theorem norm_normPowerGrad_sub_le {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (x y : E) :
    ‖normPowerGrad α x - normPowerGrad α y‖ ≤ 2 ^ (2 - α) * α * ‖x - y‖ ^ (α - 1) := by
  have hα_pos : 0 < α := by linarith
  have hp₀ : 0 < α - 1 := by linarith
  have hp₁ : α - 1 ≤ 1 := by linarith
  have hfactor : normPowerGrad α x - normPowerGrad α y =
      α • ((‖x‖ ^ ((α - 1) - 1)) • x - (‖y‖ ^ ((α - 1) - 1)) • y) := by
    rw [normPowerGrad_apply, normPowerGrad_apply, smul_sub, smul_smul, smul_smul,
      show (α - 1) - 1 = α - 2 by ring]
  rw [hfactor, norm_smul, Real.norm_of_nonneg hα_pos.le]
  have hmain := mul_le_mul_of_nonneg_left (norm_rpow_sub_one_smul_sub_le hp₀ hp₁ x y) hα_pos.le
  rwa [show 1 - (α - 1) = 2 - α by ring,
    show α * (2 ^ (2 - α) * ‖x - y‖ ^ (α - 1)) = 2 ^ (2 - α) * α * ‖x - y‖ ^ (α - 1) by ring]
    at hmain

/-- For `1 < α ≤ 2`, `(normPower α, normPowerGrad α)` satisfies global `(α - 1)`-Hölder gradient
continuity on `Set.univ` with constant `2 ^ (2 - α) * α`. -/
theorem hasHolderGradOn_normPower {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    HasHolderGradOn (α - 1) (2 ^ (2 - α) * α) (normPower (E := E) α) (normPowerGrad α)
      Set.univ :=
  ⟨by linarith, by linarith, mul_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith),
    fun x _ ↦ hasFDerivAt_normPower hα₁ x, fun x _ y _ ↦ norm_normPowerGrad_sub_le hα₁ hα₂ y x⟩

/-- For `1 < α ≤ 2`, `(normPower α, normPowerGrad α)` satisfies the global `(α - 1)`-Hölder
curvature condition on `Set.univ` with constant `2 ^ (2 - α) * α`. -/
theorem hasHolderCurvatureOn_normPower {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    HasHolderCurvatureOn (α - 1) (2 ^ (2 - α) * α) (normPower (E := E) α) (normPowerGrad α)
      Set.univ :=
  (hasHolderGradOn_normPower hα₁ hα₂).hasHolderCurvatureOn convex_univ

end HolderContinuity

/-! ### Power-norm expansions, Young coupling, and finite-sum convexity -/

section PowerNormExpansions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-sided first-order fractional expansion of `‖u + v‖ ^ α` for `1 < α ≤ 2`:
`|‖u + v‖ ^ α - ‖u‖ ^ α - α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ| ≤ 2 ^ (2 - α) * ‖v‖ ^ α`. -/
theorem abs_norm_add_rpow_sub_le {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (u v : E) :
    |‖u + v‖ ^ α - ‖u‖ ^ α - α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ| ≤ 2 ^ (2 - α) * ‖v‖ ^ α := by
  have hsand := (hasHolderGradOn_normPower (E := E) hα₁ hα₂).abs_sub_sub_inner_le convex_univ
    (mem_univ u) (mem_univ (u + v))
  have hα_ne : α ≠ 0 := by linarith
  simpa only [normPower_apply, normPowerGrad_apply, add_sub_cancel_left, real_inner_smul_left,
    show 1 + (α - 1) = α by ring, mul_div_cancel_right₀ (2 ^ (2 - α)) hα_ne, sub_add_cancel_left,
    norm_neg] using hsand

/-- Linearized upper bound `‖u + v‖ ^ α ≤ ‖u‖ ^ α + α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ + 2 * ‖v‖ ^ α`
for `1 < α ≤ 2` and all `u, v : E`. -/
theorem norm_add_rpow_le_linear_add {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (u v : E) :
    ‖u + v‖ ^ α ≤ ‖u‖ ^ α + α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ + 2 * ‖v‖ ^ α := by
  have hup := (abs_le.1 (abs_norm_add_rpow_sub_le hα₁ hα₂ u v)).2
  have h2le : (2 : ℝ) ^ (2 - α) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 - α ≤ 1)
  have hv_le : (2 : ℝ) ^ (2 - α) * ‖v‖ ^ α ≤ 2 * ‖v‖ ^ α :=
    mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (norm_nonneg v) α)
  linarith

private lemma holderConjugate_div_sub_one {α : ℝ} (hα : 1 < α) :
    Real.HolderConjugate (α / (α - 1)) α := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  refine ⟨?_, div_pos hα_pos hα1_pos, hα_pos⟩
  rw [inv_div]
  field_simp [hα_pos.ne']
  ring

private lemma mul_rpow_sub_one_le_young {α c x y : ℝ} (hα : 1 < α) (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α * x ^ (α - 1) * y ≤ c * x ^ α + (α - 1) ^ (α - 1) * c ^ (1 - α) * y ^ α := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  set p : ℝ := α / (α - 1)
  set s : ℝ := (α - 1) / α
  set A : ℝ := (p * c) ^ s
  set B : ℝ := α ^ (1 / α) * (α - 1) ^ s * c ^ (-s)
  have hp_pos : 0 < p := div_pos hα_pos hα1_pos
  have hpc_pos : 0 < p * c := mul_pos hp_pos hc
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hpc_pos.le s
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hα1_pos.le _))
      (Real.rpow_nonneg hc.le _)
  set a : ℝ := A * x ^ (α - 1)
  set b : ℝ := B * y
  have ha : 0 ≤ a := mul_nonneg hA_nn (Real.rpow_nonneg hx _)
  have hb : 0 ≤ b := mul_nonneg hB_nn hy
  have hAB : A * B = α := by
    have hAsplit : A = α ^ s * (α - 1) ^ (-s) * c ^ s := by
      dsimp only [A, p]
      rw [Real.mul_rpow (div_nonneg hα_pos.le hα1_pos.le) hc.le,
        Real.div_rpow hα_pos.le hα1_pos.le s, div_eq_mul_inv, ← Real.rpow_neg hα1_pos.le]
    have hα_prod : α ^ s * α ^ (1 / α) = α := by
      rw [← Real.rpow_add hα_pos,
        show s + 1 / α = 1 by dsimp only [s]; field_simp [hα_pos.ne']; ring, Real.rpow_one]
    have hα1_prod : (α - 1) ^ (-s) * (α - 1) ^ s = 1 := by
      rw [← Real.rpow_add hα1_pos, neg_add_cancel, Real.rpow_zero]
    have hc_prod : c ^ s * c ^ (-s) = 1 := by
      rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
    calc
      A * B = (α ^ s * α ^ (1 / α)) * ((α - 1) ^ (-s) * (α - 1) ^ s) * (c ^ s * c ^ (-s)) := by
        rw [hAsplit]; dsimp only [B]; ring
      _ = α := by rw [hα_prod, hα1_prod, hc_prod]; ring
  have hab : a * b = α * x ^ (α - 1) * y := by
    dsimp only [a, b]
    calc
      A * x ^ (α - 1) * (B * y) = (A * B) * x ^ (α - 1) * y := by ring
      _ = α * x ^ (α - 1) * y := by rw [hAB]
  have hap : a ^ (α / (α - 1)) / (α / (α - 1)) = c * x ^ α := by
    change a ^ p / p = c * x ^ α
    have hAp : A ^ p = p * c := by
      dsimp only [A]
      rw [← Real.rpow_mul hpc_pos.le,
        show s * p = 1 by dsimp only [s, p]; field_simp [hα_pos.ne', hα1_pos.ne'], Real.rpow_one]
    have hxp : (x ^ (α - 1)) ^ p = x ^ α := by
      rw [← Real.rpow_mul hx,
        show (α - 1) * p = α by dsimp only [p]; field_simp [hα1_pos.ne']]
    dsimp only [a]
    rw [Real.mul_rpow hA_nn (Real.rpow_nonneg hx _), hAp, hxp, mul_assoc,
      mul_div_cancel_left₀ _ hp_pos.ne']
  have hbq : b ^ α / α = (α - 1) ^ (α - 1) * c ^ (1 - α) * y ^ α := by
    have hBq : B ^ α = α * ((α - 1) ^ (α - 1) * c ^ (1 - α)) := by
      dsimp only [B]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hα1_pos.le _))
          (Real.rpow_nonneg hc.le _),
        Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hα1_pos.le _),
        ← Real.rpow_mul hα_pos.le, ← Real.rpow_mul hα1_pos.le, ← Real.rpow_mul hc.le,
        one_div_mul_cancel hα_pos.ne', Real.rpow_one,
        show s * α = α - 1 by dsimp only [s]; field_simp [hα_pos.ne'],
        show -s * α = 1 - α by dsimp only [s]; field_simp [hα_pos.ne']; ring, mul_assoc]
    dsimp only [b]
    rw [Real.mul_rpow hB_nn hy, hBq, mul_assoc, mul_div_cancel_left₀ _ hα_pos.ne', mul_assoc]
  have hyoung := Real.young_inequality_of_nonneg ha hb (holderConjugate_div_sub_one hα)
  linarith

/-- Parameterized Young-coupled power-norm inequality: for `1 < α ≤ 2`, `0 < c`, and `u, v : E`,
`‖u + v‖ ^ α ≤ (1 + c) * ‖u‖ ^ α + (2 + (α - 1) ^ (α - 1) * c ^ (1 - α)) * ‖v‖ ^ α`. -/
theorem norm_add_rpow_le_young {α c : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hc : 0 < c) (u v : E) :
    ‖u + v‖ ^ α ≤ (1 + c) * ‖u‖ ^ α + (2 + (α - 1) ^ (α - 1) * c ^ (1 - α)) * ‖v‖ ^ α := by
  have hlin := norm_add_rpow_le_linear_add hα₁ hα₂ u v
  have hinner_le : α * ‖u‖ ^ (α - 2) * ⟪u, v⟫_ℝ ≤ α * ‖u‖ ^ (α - 1) * ‖v‖ := by
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [inner_zero_left, mul_zero, norm_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0),
        mul_zero, zero_mul]
    · have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have hα_pos : 0 < α := by linarith
      have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm u v)
        (mul_nonneg hα_pos.le (Real.rpow_nonneg hun.le (α - 2)))
      have hprod : α * ‖u‖ ^ (α - 2) * (‖u‖ * ‖v‖) = α * ‖u‖ ^ (α - 1) * ‖v‖ := by
        calc
          α * ‖u‖ ^ (α - 2) * (‖u‖ * ‖v‖) = α * (‖u‖ ^ (α - 2) * ‖u‖) * ‖v‖ := by ring
          _ = α * ‖u‖ ^ (α - 1) * ‖v‖ := by
            rw [← Real.rpow_add_one hun.ne', show α - 2 + 1 = α - 1 by ring]
      exact hcs.trans_eq hprod
  have hyoung := mul_rpow_sub_one_le_young hα₁ hc (norm_nonneg u) (norm_nonneg v)
  linarith

end PowerNormExpansions

section FiniteSumConvexity

variable {E : Type*} [NormedAddCommGroup E]

/-- Finite-sum Jensen power-norm inequality: for any finite index set `s : Finset ι`, family
`w : ι → E`, and exponent `1 ≤ α`,
`‖∑ i ∈ s, w i‖ ^ α ≤ (s.card : ℝ) ^ (α - 1) * ∑ i ∈ s, ‖w i‖ ^ α`. -/
theorem norm_sum_rpow_le {ι : Type*} (s : Finset ι) (w : ι → E) {α : ℝ} (hα : 1 ≤ α) :
    ‖∑ i ∈ s, w i‖ ^ α ≤ (s.card : ℝ) ^ (α - 1) * ∑ i ∈ s, ‖w i‖ ^ α := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty, norm_zero, Real.zero_rpow (by linarith : α ≠ 0), mul_zero, le_rfl]
  · set N : ℝ := (s.card : ℝ)
    have hN : 0 < N := Nat.cast_pos.2 hs.card_pos
    have htri : ‖∑ i ∈ s, w i‖ ^ α ≤ (∑ i ∈ s, ‖w i‖) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le s w) (by linarith)
    have hjensen := (convexOn_rpow hα).map_sum_le (t := s) (w := fun _ ↦ N⁻¹)
      (p := fun i ↦ ‖w i‖) (fun _ _ ↦ inv_nonneg.2 hN.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN.ne'])
      (fun i _ ↦ mem_Ici.2 (norm_nonneg (w i)))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    rw [Real.mul_rpow (inv_nonneg.2 hN.le) (Finset.sum_nonneg fun i _ ↦ norm_nonneg (w i)),
      Real.inv_rpow hN.le] at hjensen
    have hNα : 0 < N ^ α := Real.rpow_pos_of_pos hN α
    have hmul := mul_le_mul_of_nonneg_left hjensen hNα.le
    rw [← mul_assoc, mul_inv_cancel₀ hNα.ne', one_mul, ← mul_assoc] at hmul
    have hNpow : N ^ α * N⁻¹ = N ^ (α - 1) := by
      rw [← Real.rpow_neg_one N, ← Real.rpow_add hN, sub_eq_add_neg]
    rw [hNpow] at hmul
    exact htri.trans hmul

/-- Binary convex power-norm inequality: for `1 ≤ α` and `u, v : E`,
`‖u + v‖ ^ α ≤ 2 ^ (α - 1) * (‖u‖ ^ α + ‖v‖ ^ α)`. -/
theorem norm_add_rpow_le_two_rpow_mul {α : ℝ} (hα : 1 ≤ α) (u v : E) :
    ‖u + v‖ ^ α ≤ 2 ^ (α - 1) * (‖u‖ ^ α + ‖v‖ ^ α) := by
  have hsum := norm_sum_rpow_le (Finset.univ : Finset (Fin 2)) (![u, v]) hα
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat] using hsum

end FiniteSumConvexity

/-! ### Sharpness and optimality witnesses -/

section SharpnessWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_unit_vec_normPower [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']

/-- Exact antipodal attainment of the Hölder constant `2 ^ (2 - α) * α` on the unit sphere: for
every `0 < α` and unit vector `e : E` (`‖e‖ = 1`),
`‖normPowerGrad α e - normPowerGrad α (-e)‖ = 2 ^ (2 - α) * α * ‖e - (-e)‖ ^ (α - 1)`. -/
theorem norm_normPowerGrad_sub_neg_self {α : ℝ} (hα : 0 < α) {e : E} (he : ‖e‖ = 1) :
    ‖normPowerGrad α e - normPowerGrad α (-e)‖ =
      2 ^ (2 - α) * α * ‖e - (-e)‖ ^ (α - 1) := by
  have hgrad_e : normPowerGrad α e = α • e := by
    rw [normPowerGrad_apply, he, Real.one_rpow, mul_one]
  have hlhs : ‖normPowerGrad α e - normPowerGrad α (-e)‖ = 2 * α := by
    rw [normPowerGrad_neg, sub_neg_eq_add, hgrad_e, ← add_smul, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ α + α)]
    ring
  have he_diff : ‖e - (-e)‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ e, norm_smul, he, mul_one, Real.norm_of_nonneg zero_le_two]
  have hrhs : 2 ^ (2 - α) * α * ‖e - (-e)‖ ^ (α - 1) = 2 * α := by
    rw [he_diff]
    calc
      (2 : ℝ) ^ (2 - α) * α * (2 : ℝ) ^ (α - 1)
          = ((2 : ℝ) ^ (2 - α) * (2 : ℝ) ^ (α - 1)) * α := by ring
      _ = (2 : ℝ) ^ ((2 - α) + (α - 1)) * α := by rw [← Real.rpow_add zero_lt_two]
      _ = 2 * α := by rw [show (2 - α) + (α - 1) = (1 : ℝ) by ring, Real.rpow_one]
  rw [hlhs, hrhs]

/-- Optimality of the Hölder constant `2 ^ (2 - α) * α`: on any nontrivial real inner product
space `E`, if `0 < α` and `M < 2 ^ (2 - α) * α`, then `(normPower α, normPowerGrad α)` fails
`HasHolderGradOn (α - 1) M` on `Set.univ`. -/
theorem not_hasHolderGradOn_normPower_of_lt [Nontrivial E] {α M : ℝ} (hα : 0 < α)
    (hM : M < 2 ^ (2 - α) * α) :
    ¬ HasHolderGradOn (α - 1) M (normPower (E := E) α) (normPowerGrad α) Set.univ := by
  intro h
  obtain ⟨e, he⟩ := exists_unit_vec_normPower (E := E)
  have hle := h.norm_sub_le (mem_univ (-e)) (mem_univ e)
  rw [norm_normPowerGrad_sub_neg_self hα he] at hle
  have he_pos : 0 < ‖e - (-e)‖ ^ (α - 1) := by
    rw [sub_neg_eq_add, ← two_smul ℝ e, norm_smul, he, mul_one, Real.norm_of_nonneg zero_le_two]
    exact Real.rpow_pos_of_pos zero_lt_two (α - 1)
  have hstrict : M * ‖e - (-e)‖ ^ (α - 1) < 2 ^ (2 - α) * α * ‖e - (-e)‖ ^ (α - 1) :=
    mul_lt_mul_of_pos_right hM he_pos
  linarith

/-- Non-vacuity and sharpness witness on any nontrivial real inner product space `E`: for every
`1 < α ≤ 2` and `M < 2 ^ (2 - α) * α`, there exists a pair `(f, g)` satisfying
`HasHolderGradOn (α - 1) (2 ^ (2 - α) * α) f g Set.univ` that fails
`HasHolderGradOn (α - 1) M f g Set.univ`. -/
theorem exists_not_hasHolderGradOn_normPower_of_lt [Nontrivial E] {α M : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hM : M < 2 ^ (2 - α) * α) :
    ∃ (f : E → ℝ) (g : E → E),
      HasHolderGradOn (α - 1) (2 ^ (2 - α) * α) f g Set.univ ∧
      ¬ HasHolderGradOn (α - 1) M f g Set.univ :=
  ⟨normPower α, normPowerGrad α, hasHolderGradOn_normPower hα₁ hα₂,
    not_hasHolderGradOn_normPower_of_lt (by linarith) hM⟩

/-- Sharpness of the upper exponent threshold `α ≤ 2`: on any nontrivial real inner product space
`E`, when `2 < α`, `(normPower α, normPowerGrad α)` fails `HasHolderGradOn ν M` on `Set.univ` for
every exponent `ν` and constant `M`. -/
theorem not_hasHolderGradOn_normPower_of_two_lt [Nontrivial E] {α ν M : ℝ} (hα : 2 < α) :
    ¬ HasHolderGradOn ν M (normPower (E := E) α) (normPowerGrad α) Set.univ := by
  intro h
  obtain ⟨e, he⟩ := exists_unit_vec_normPower (E := E)
  have hν_le : ν ≤ 1 := h.nu_le_one
  have hM_nn : 0 ≤ M := h.nonneg
  have hα_pos : 0 < α := by linarith
  have hs_pos : 0 < α - 1 - ν := by linarith
  set B : ℝ := M / α + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set r : ℝ := B ^ (1 / (α - 1 - ν))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hB_pos _
  have hle := h.norm_sub_le (mem_univ (0 : E)) (mem_univ (r • e))
  rw [normPowerGrad_zero, sub_zero, sub_zero, norm_normPowerGrad (by linarith : 1 < α), norm_smul,
    Real.norm_of_nonneg hr_pos.le, he, mul_one] at hle
  have hsplit : r ^ (α - 1) = r ^ (α - 1 - ν) * r ^ ν := by
    rw [← Real.rpow_add hr_pos]
    congr 1
    ring
  have hrB : r ^ (α - 1 - ν) = B := by
    dsimp only [r]
    rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one]
  rw [hsplit, hrB] at hle
  have hrν_pos : 0 < r ^ ν := Real.rpow_pos_of_pos hr_pos ν
  have hB_le : α * B ≤ M := le_of_mul_le_mul_right (by linarith) hrν_pos
  have hαB : α * B = M + α := by dsimp only [B]; field_simp [hα_pos.ne']
  linarith

end SharpnessWitnesses

end Optimization

end
