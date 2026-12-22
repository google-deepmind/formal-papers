/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.BigOperators

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Alpha-Fair Utility Functions and Variational Optimality

Foundational theory of the $\alpha$-fair utility family
$\psi_\alpha : \mathbb{R} \to [-\infty, \infty)$ and the separable network/resource allocation
objective $\Psi_\alpha(x) = \sum_{k \in K} \psi_\alpha(x_k)$ for $\alpha \ge 0$:

1. **Definitions and evaluation API (`alphaUtilityReal`, `alphaUtility`, `alphaFairnessObj`)**:
   $\psi_\alpha(x) = \ln x$ for $\alpha = 1$, $\psi_\alpha(x) = x^{1-\alpha}/(1-\alpha)$ for
   $\alpha \neq 1$ on $x > 0$, extended by $0$ at $x = 0$ for $\alpha < 1$ and $-\infty$ elsewhere
   (never attaining $+\infty$).
2. **Differentiability, concavity, tangent bounds, and upper semicontinuity**: exact derivative
   $\psi_\alpha'(x) = x^{-\alpha}$ (`hasDerivAt_alphaUtilityReal`), concavity on $(0, \infty)$
   (`concaveOn_Ioi_alphaUtilityReal`) and $[0, \infty)$ for $0 \le \alpha < 1$
   (`concaveOn_Ici_alphaUtilityReal`), strict concavity for $\alpha > 0$
   (`strictConcaveOn_Ioi_alphaUtilityReal`), real/extended-real tangent bounds
   (`alphaUtilityReal_sub_le`, `alphaUtility_sub_le`), and upper semicontinuity of both
   `alphaUtility` and `alphaFairnessObj` (`upperSemicontinuous_alphaUtility`,
   `upperSemicontinuous_alphaFairnessObj`).
3. **First-order variational optimality, interior positivity, and uniqueness**: equivalence
   between maximizing `alphaFairnessObj α` over a convex nonnegative set $S$ and the variational
   inequality $\sum_{k \in K} (x_k - x_k^\star)/(x_k^\star)^\alpha \le 0$
   (`forall_sum_sub_div_rpow_le_of_isMaxOn`, `isMaxOn_alphaFairnessObj_of_forall_sum_le`),
   automatic positivity of maximizers when $\alpha > 0$ and $S$ meets $(0, \infty)^K$
   (`pos_of_isMaxOn_alphaFairnessObj`), and uniqueness of maximizers
   (`eq_of_isMaxOn_alphaFairnessObj`).
4. **Two-coordinate witnesses and sharpness**: explicit positive, negative, and
   boundary-sharpness witnesses on `Fin 2 → ℝ` (`budgetSimplexTwo`).

## Main declarations

- `Optimization.alphaUtilityReal`, `Optimization.alphaUtility`, `Optimization.alphaFairnessObj`.
- `Optimization.hasDerivAt_alphaUtilityReal`, `Optimization.strictConcaveOn_Ioi_alphaUtilityReal`,
  `Optimization.concaveOn_Ioi_alphaUtilityReal`, `Optimization.concaveOn_Ici_alphaUtilityReal`,
  `Optimization.alphaUtilityReal_sub_le`, `Optimization.alphaUtility_sub_le`,
  `Optimization.upperSemicontinuous_alphaUtility`,
  `Optimization.upperSemicontinuous_alphaFairnessObj`,
  `Optimization.exists_isMaxOn_alphaFairnessObj`.
- `Optimization.forall_sum_sub_div_rpow_le_of_isMaxOn`,
  `Optimization.isMaxOn_alphaFairnessObj_of_forall_sum_le`,
  `Optimization.isMaxOn_alphaFairnessObj_iff_forall_sum_le`,
  `Optimization.pos_of_isMaxOn_alphaFairnessObj`,
  `Optimization.eq_of_isMaxOn_alphaFairnessObj`,
  `Optimization.isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le`.
- `Optimization.budgetSimplexTwo`, `Optimization.isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec`,
  `Optimization.eq_oneVec_of_isMaxOn_budgetSimplexTwo`,
  `Optimization.not_isMaxOn_alphaFairnessObj_budgetSimplexTwo_threeHalves`,
  `Optimization.exists_ne_isMaxOn_alphaFairnessObj_zero_budgetSimplexTwo`,
  `Optimization.exists_isMaxOn_alphaFairnessObj_half_not_pos`.

## References

* Yue Yu, Zhenyu Gao, Sarah H. Q. Li, Qinshuang Wei, John-Paul Clarke, et al., *Alpha-Fair
  Routing in Urban Air Mobility with Risk-Aware Constraints*, arXiv:2310.00135 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### Alpha-utility functions and separable objective -/

section AlphaUtilityDefs

/-- Real-valued branch of the $\alpha$-fair utility function: `Real.log x` for `α = 1`, and
`x ^ (1 - α) / (1 - α)` for `α ≠ 1`. Intended for `x > 0` (and `x ≥ 0` when `α < 1`). -/
noncomputable def alphaUtilityReal (α x : ℝ) : ℝ :=
  if α = 1 then Real.log x else x ^ (1 - α) / (1 - α)

/-- Definitional unfolding of `alphaUtilityReal`. -/
theorem alphaUtilityReal_def (α x : ℝ) :
    alphaUtilityReal α x = if α = 1 then Real.log x else x ^ (1 - α) / (1 - α) := rfl

/-- Evaluation of `alphaUtilityReal` at `α = 1`. -/
@[simp, grind =]
theorem alphaUtilityReal_one (x : ℝ) : alphaUtilityReal 1 x = Real.log x := by
  simp [alphaUtilityReal_def]

/-- Evaluation of `alphaUtilityReal` when `α ≠ 1`. -/
@[simp, grind =]
theorem alphaUtilityReal_ne_one {α : ℝ} (hα : α ≠ 1) (x : ℝ) :
    alphaUtilityReal α x = x ^ (1 - α) / (1 - α) := by
  simp [alphaUtilityReal_def, hα]

/-- Evaluation of `alphaUtilityReal` at `x = 0` when `α < 1`. -/
theorem alphaUtilityReal_zero_of_lt_one {α : ℝ} (hα : α < 1) :
    alphaUtilityReal α 0 = 0 := by
  rw [alphaUtilityReal_ne_one hα.ne, Real.zero_rpow (sub_ne_zero.2 hα.ne'), zero_div]

/-- Evaluation of `alphaUtilityReal` at `α = 0`. -/
@[grind =]
theorem alphaUtilityReal_zero_param (x : ℝ) : alphaUtilityReal 0 x = x := by
  rw [alphaUtilityReal_ne_one zero_ne_one, sub_zero, Real.rpow_one, div_one]

/-- Extended-real $\alpha$-fair utility function $\psi_\alpha : \mathbb{R} \to [-\infty, \infty)$:
equals `(alphaUtilityReal α x : EReal)` on `(0, ∞)`, `0` at `x = 0` when `α < 1`, and `⊥`
elsewhere. -/
noncomputable def alphaUtility (α x : ℝ) : EReal :=
  if 0 < x then (alphaUtilityReal α x : EReal)
  else if x = 0 ∧ α < 1 then 0
  else ⊥

/-- Definitional unfolding of `alphaUtility`. -/
theorem alphaUtility_def (α x : ℝ) :
    alphaUtility α x =
      if 0 < x then (alphaUtilityReal α x : EReal)
      else if x = 0 ∧ α < 1 then 0
      else ⊥ := rfl

/-- Evaluation of `alphaUtility` on `x > 0`. -/
@[simp, grind =]
theorem alphaUtility_of_pos {α x : ℝ} (hx : 0 < x) :
    alphaUtility α x = (alphaUtilityReal α x : EReal) := by
  simp [alphaUtility_def, hx]

/-- Evaluation of `alphaUtility 1 x` on `x > 0`. (`@[simp]` omitted for `simpNF` compatibility
with `alphaUtility_of_pos`.) -/
@[grind =]
theorem alphaUtility_one_of_pos {x : ℝ} (hx : 0 < x) :
    alphaUtility 1 x = (Real.log x : EReal) := by
  simp [hx]

/-- Evaluation of `alphaUtility α x` for `α ≠ 1` and `x > 0`. (`@[simp]` omitted for `simpNF`
compatibility with `alphaUtility_of_pos`.) -/
@[grind =]
theorem alphaUtility_ne_one_of_pos {α x : ℝ} (hα : α ≠ 1) (hx : 0 < x) :
    alphaUtility α x = ((x ^ (1 - α) / (1 - α) : ℝ) : EReal) := by
  simp [hx, hα]

/-- Evaluation of `alphaUtility` at `x = 0` when `α < 1`. -/
@[simp, grind =]
theorem alphaUtility_zero_of_lt_one {α : ℝ} (hα : α < 1) :
    alphaUtility α 0 = 0 := by
  simp [alphaUtility_def, hα]

/-- Evaluation of `alphaUtility` at `x = 0` when `1 ≤ α`. -/
@[simp, grind =]
theorem alphaUtility_zero_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    alphaUtility α 0 = ⊥ := by
  simp [alphaUtility_def, hα.not_gt]

/-- Evaluation of `alphaUtility` on `x < 0`. -/
@[simp, grind =]
theorem alphaUtility_of_neg {α x : ℝ} (hx : x < 0) :
    alphaUtility α x = ⊥ := by
  simp [alphaUtility_def, hx.not_gt, hx.ne]

/-- For `0 ≤ x` and `α < 1`, `alphaUtility α x` coincides with `(alphaUtilityReal α x : EReal)`. -/
theorem alphaUtility_of_nonneg_of_lt_one {α x : ℝ} (hx : 0 ≤ x) (hα : α < 1) :
    alphaUtility α x = (alphaUtilityReal α x : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [alphaUtility_zero_of_lt_one hα, alphaUtilityReal_zero_of_lt_one hα, EReal.coe_zero]
  · exact alphaUtility_of_pos hpos

/-- `alphaUtility α x` never takes the value `⊤`. -/
@[simp]
theorem alphaUtility_ne_top (α x : ℝ) : alphaUtility α x ≠ ⊤ := by
  rw [alphaUtility_def]
  split_ifs <;> simp

/-- `alphaUtility α x ≠ ⊥` if and only if `0 < x` or `x = 0 ∧ α < 1`. -/
@[simp, grind =]
theorem alphaUtility_ne_bot_iff {α x : ℝ} :
    alphaUtility α x ≠ ⊥ ↔ 0 < x ∨ (x = 0 ∧ α < 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.not_gt, hx.ne]
  · by_cases hα : α < 1
    · simp [hα]
    · simp [hα, not_lt.1 hα]
  · simp [hx]

/-- Real value of `alphaUtility α x` when `0 < x`. -/
theorem alphaUtility_toReal_of_pos {α x : ℝ} (hx : 0 < x) :
    (alphaUtility α x).toReal = alphaUtilityReal α x := by
  rw [alphaUtility_of_pos hx, EReal.toReal_coe]

/-- Separable $\alpha$-fairness objective $\Psi_\alpha(x) = \sum_{k : \kappa} \psi_\alpha(x_k)$
on a finite index type `κ`. -/
noncomputable def alphaFairnessObj {κ : Type*} [Fintype κ] (α : ℝ) (x : κ → ℝ) : EReal :=
  ∑ k : κ, alphaUtility α (x k)

/-- Definitional unfolding of `alphaFairnessObj`. -/
theorem alphaFairnessObj_def {κ : Type*} [Fintype κ] (α : ℝ) (x : κ → ℝ) :
    alphaFairnessObj α x = ∑ k : κ, alphaUtility α (x k) := rfl

/-- `alphaFairnessObj α x` never takes the value `⊤`. -/
@[simp]
theorem alphaFairnessObj_ne_top {κ : Type*} [Fintype κ] (α : ℝ) (x : κ → ℝ) :
    alphaFairnessObj α x ≠ ⊤ := by
  classical
  rw [alphaFairnessObj_def]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (alphaUtility_ne_top α (x a)) ih

/-- `alphaFairnessObj α x ≠ ⊥` if and only if every coordinate has `alphaUtility α (x k) ≠ ⊥`. -/
@[simp, grind =]
theorem alphaFairnessObj_ne_bot_iff {κ : Type*} [Fintype κ] {α : ℝ} {x : κ → ℝ} :
    alphaFairnessObj α x ≠ ⊥ ↔ ∀ k : κ, alphaUtility α (x k) ≠ ⊥ := by
  classical
  rw [alphaFairnessObj_def]
  have hfin : ∀ s : Finset κ, (∑ k ∈ s, alphaUtility α (x k)) ≠ ⊥ ↔
      ∀ k ∈ s, alphaUtility α (x k) ≠ ⊥ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, EReal.add_ne_bot_iff, ih]
      exact ⟨fun ⟨ha', hs'⟩ k hk ↦ (Finset.mem_insert.1 hk).elim (fun h ↦ h ▸ ha') (hs' k),
        fun h ↦ ⟨h a (Finset.mem_insert_self a s), fun k hk ↦ h k (Finset.mem_insert_of_mem hk)⟩⟩
  simpa using hfin Finset.univ

/-- Reduction of `alphaFairnessObj α x` to a coerced real sum when every `x k > 0`. -/
theorem alphaFairnessObj_eq_coe_sum_of_pos {κ : Type*} [Fintype κ] (α : ℝ) {x : κ → ℝ}
    (hx : ∀ k, 0 < x k) :
    alphaFairnessObj α x = ((∑ k : κ, alphaUtilityReal α (x k) : ℝ) : EReal) := by
  rw [alphaFairnessObj_def, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ alphaUtility_of_pos (hx k)

/-- Reduction of `alphaFairnessObj α x` to a coerced real sum when `α < 1` and `∀ k, 0 ≤ x k`. -/
theorem alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one {κ : Type*} [Fintype κ] {α : ℝ}
    (hα : α < 1) {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    alphaFairnessObj α x = ((∑ k : κ, alphaUtilityReal α (x k) : ℝ) : EReal) := by
  rw [alphaFairnessObj_def, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ alphaUtility_of_nonneg_of_lt_one (hx k) hα

/-- At `α = 0` and nonnegative `x`, `alphaFairnessObj 0 x` equals `((∑ k, x k : ℝ) : EReal)`. -/
theorem alphaFairnessObj_zero_eq_coe_sum {κ : Type*} [Fintype κ] {x : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k) :
    alphaFairnessObj 0 x = ((∑ k : κ, x k : ℝ) : EReal) := by
  rw [alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one zero_lt_one hx]
  simp

end AlphaUtilityDefs

/-! ### Differentiability, concavity, and tangent upper bounds -/

section AlphaUtilityConcavity

/-- Exact derivative of `alphaUtilityReal α` at every `x > 0`:
`HasDerivAt (alphaUtilityReal α) (x ^ (-α)) x`. -/
theorem hasDerivAt_alphaUtilityReal (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (alphaUtilityReal α) (x ^ (-α)) x := by
  by_cases hα : α = 1
  · subst hα
    have hfun : alphaUtilityReal 1 = Real.log := funext alphaUtilityReal_one
    rw [hfun, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hx.ne'
  · have hfun : alphaUtilityReal α = fun y ↦ y ^ (1 - α) / (1 - α) :=
      funext (alphaUtilityReal_ne_one hα)
    rw [hfun]
    have h1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := 1 - α) (Or.inl hx.ne')).div_const (1 - α)
    have hval : (1 - α) * x ^ ((1 - α) - 1) / (1 - α) = x ^ (-α) := by
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp]
      field_simp [h1]
    rwa [hval] at hd

/-- For `0 < α < 1`, `alphaUtilityReal α` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_Ici_alphaUtilityReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (alphaUtilityReal α) := by
  have hsc := Real.strictConcaveOn_rpow (p := 1 - α) (by linarith) (by linarith)
  have hc_pos : 0 < (1 - α)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := mul_lt_mul_of_pos_left (hsc.2 hx hy hxy ha hb hab) hc_pos
  simp only [smul_eq_mul, alphaUtilityReal_ne_one hα1.ne]
  calc
    a * (x ^ (1 - α) / (1 - α)) + b * (y ^ (1 - α) / (1 - α))
        = (1 - α)⁻¹ * (a * x ^ (1 - α) + b * y ^ (1 - α)) := by ring
    _ < (1 - α)⁻¹ * (a * x + b * y) ^ (1 - α) := hlt
    _ = (a * x + b * y) ^ (1 - α) / (1 - α) := by ring

/-- For `α > 0`, `alphaUtilityReal α` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_Ioi_alphaUtilityReal {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (Set.Ioi 0) (alphaUtilityReal α) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact (strictConcaveOn_Ici_alphaUtilityReal hα hlt).subset Set.Ioi_subset_Ici_self
      (convex_Ioi 0)
  · exact strictConcaveOn_log_Ioi.congr fun x _ ↦ (alphaUtilityReal_one x).symm
  · have hcont : ContinuousOn (alphaUtilityReal α) (Set.Ioi 0) := fun x hx ↦
      (hasDerivAt_alphaUtilityReal α hx).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn (deriv (alphaUtilityReal α)) (interior (Set.Ioi 0)) := by
      rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(hasDerivAt_alphaUtilityReal α hx).deriv, (hasDerivAt_alphaUtilityReal α hy).deriv,
        Real.rpow_neg (le_of_lt hx), Real.rpow_neg (le_of_lt hy)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx α) (Real.rpow_lt_rpow hx.le hxy hα)
    exact hanti.strictConcaveOn_of_deriv (convex_Ioi 0) hcont

/-- For `0 ≤ α < 1`, `alphaUtilityReal α` is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_alphaUtilityReal {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ConcaveOn ℝ (Set.Ici 0) (alphaUtilityReal α) := by
  have hc := (Real.concaveOn_rpow (p := 1 - α) (by linarith) (by linarith)).smul
    (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 1 - α))
  refine hc.congr fun x _ ↦ ?_
  simp only [smul_eq_mul, alphaUtilityReal_ne_one hα1.ne]
  ring

/-- For `α ≥ 0`, `alphaUtilityReal α` is concave on `(0, ∞)`. -/
theorem concaveOn_Ioi_alphaUtilityReal {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Set.Ioi 0) (alphaUtilityReal α) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exact (concaveOn_Ici_alphaUtilityReal le_rfl zero_lt_one).subset Set.Ioi_subset_Ici_self
      (convex_Ioi 0)
  · exact (strictConcaveOn_Ioi_alphaUtilityReal hpos).concaveOn

private lemma sub_le_mul_of_concaveOn_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hf' : HasDerivAt f f' x) :
    f y - f x ≤ f' * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hf.slope_le_of_hasDerivAt hx hy hxy hf'
    rw [slope_def_field] at hslope
    exact (div_le_iff₀ (sub_pos.2 hxy)).1 hslope
  · simp
  · have hslope := hf.le_slope_of_hasDerivAt hy hx hyx hf'
    rw [slope_def_field] at hslope
    have hmul := (le_div_iff₀ (sub_pos.2 hyx)).1 hslope
    linarith

private lemma sub_lt_mul_of_strictConcaveOn_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hf : StrictConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hf' : HasDerivAt f f' x) :
    f y - f x < f' * (y - x) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hslope := hf.slope_lt_of_hasDerivAt hx hy hlt hf'
    rw [slope_def_field] at hslope
    exact (div_lt_iff₀ (sub_pos.2 hlt)).1 hslope
  · have hslope := hf.lt_slope_of_hasDerivAt hy hx hgt hf'
    rw [slope_def_field] at hslope
    have hmul := (lt_div_iff₀ (sub_pos.2 hgt)).1 hslope
    linarith

/-- Real tangent upper bound: for `α ≥ 0` and `x, y > 0`,
`alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α`. -/
theorem alphaUtilityReal_sub_le {α x y : ℝ} (hα : 0 ≤ α) (hx : 0 < x) (hy : 0 < y) :
    alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α := by
  have htan := sub_le_mul_of_concaveOn_hasDerivAt (concaveOn_Ioi_alphaUtilityReal hα)
    hx hy (hasDerivAt_alphaUtilityReal α hx)
  rwa [Real.rpow_neg hx.le, inv_mul_eq_div] at htan

/-- Strict real tangent upper bound: for `α > 0`, `x, y > 0`, and `x ≠ y`,
`alphaUtilityReal α y - alphaUtilityReal α x < (y - x) / x ^ α`. -/
theorem alphaUtilityReal_sub_lt {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    alphaUtilityReal α y - alphaUtilityReal α x < (y - x) / x ^ α := by
  have htan := sub_lt_mul_of_strictConcaveOn_hasDerivAt (strictConcaveOn_Ioi_alphaUtilityReal hα)
    hx hy hxy (hasDerivAt_alphaUtilityReal α hx)
  rwa [Real.rpow_neg hx.le, inv_mul_eq_div] at htan

/-- Real tangent upper bound extending to `y = 0` when `0 ≤ α < 1`: for `x > 0` and `y ≥ 0`,
`alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α`. -/
theorem alphaUtilityReal_sub_le_of_nonneg {α x y : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : 0 < x) (hy : 0 ≤ y) :
    alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α := by
  have htan := sub_le_mul_of_concaveOn_hasDerivAt (concaveOn_Ici_alphaUtilityReal hα0 hα1)
    hx.le hy (hasDerivAt_alphaUtilityReal α hx)
  rwa [Real.rpow_neg hx.le, inv_mul_eq_div] at htan

/-- Extended-real tangent upper bound: for `α ≥ 0`, `x` satisfying either `α = 0 ∧ 0 ≤ x` or
`0 < x`, and any `y : ℝ`,
`alphaUtility α y - alphaUtility α x ≤ (((y - x) / x ^ α : ℝ) : EReal)`. -/
theorem alphaUtility_sub_le {α x : ℝ} (hα : 0 ≤ α) (hx : α = 0 ∧ 0 ≤ x ∨ 0 < x) (y : ℝ) :
    alphaUtility α y - alphaUtility α x ≤ (((y - x) / x ^ α : ℝ) : EReal) := by
  rcases hx with ⟨rfl, hx0⟩ | hx_pos
  · rw [alphaUtility_of_nonneg_of_lt_one hx0 zero_lt_one, alphaUtilityReal_zero_param,
      Real.rpow_zero, div_one]
    rcases lt_or_ge y 0 with hy | hy
    · simp [hy]
    · rw [alphaUtility_of_nonneg_of_lt_one hy zero_lt_one, alphaUtilityReal_zero_param,
        ← EReal.coe_sub]
  · rw [alphaUtility_of_pos hx_pos]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [hy]
    · by_cases hα1 : α < 1
      · conv_lhs =>
          rw [alphaUtility_zero_of_lt_one hα1, ← EReal.coe_zero,
            ← alphaUtilityReal_zero_of_lt_one hα1]
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact alphaUtilityReal_sub_le_of_nonneg hα hα1 hx_pos le_rfl
      · rw [alphaUtility_zero_of_one_le (not_lt.1 hα1), EReal.bot_sub]
        exact bot_le
    · rw [alphaUtility_of_pos hy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact alphaUtilityReal_sub_le hα hx_pos hy

/-- Additive form of the extended-real tangent upper bound: for `α ≥ 0`, `x` satisfying
`α = 0 ∧ 0 ≤ x ∨ 0 < x`, and any `y : ℝ`,
`alphaUtility α y ≤ alphaUtility α x + (((y - x) / x ^ α : ℝ) : EReal)`. -/
theorem alphaUtility_le_add_tangent {α x : ℝ} (hα : 0 ≤ α) (hx : α = 0 ∧ 0 ≤ x ∨ 0 < x) (y : ℝ) :
    alphaUtility α y ≤ alphaUtility α x + (((y - x) / x ^ α : ℝ) : EReal) := by
  have hx_fin : alphaUtility α x ≠ ⊥ ∧ alphaUtility α x ≠ ⊤ := by
    refine ⟨?_, alphaUtility_ne_top α x⟩
    rcases hx with ⟨rfl, hx0⟩ | hx_pos
    · rw [alphaUtility_of_nonneg_of_lt_one hx0 zero_lt_one]
      exact EReal.coe_ne_bot _
    · rw [alphaUtility_of_pos hx_pos]
      exact EReal.coe_ne_bot _
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (.inl hx_fin.1) (.inl hx_fin.2)).1 (alphaUtility_sub_le hα hx y)

/-- The extended-real $\alpha$-utility `alphaUtility α` is upper semicontinuous on `ℝ` for every
`α : ℝ`. -/
theorem upperSemicontinuous_alphaUtility (α : ℝ) : UpperSemicontinuous (alphaUtility α) := by
  intro x b hxb
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
    rwa [alphaUtility_of_neg hz, ← alphaUtility_of_neg hx]
  · rcases eq_top_or_lt_top b with rfl | hb_top
    · exact Eventually.of_forall fun z ↦ lt_of_le_of_ne le_top (alphaUtility_ne_top α z)
    · by_cases hb_bot : b = ⊥
      · subst hb_bot; exact False.elim (not_lt_bot hxb)
      · lift b to ℝ using ⟨hb_top.ne, hb_bot⟩
        by_cases hα : α < 1
        · rw [alphaUtility_zero_of_lt_one hα] at hxb
          let g : ℝ → ℝ := fun z ↦ (max z 0) ^ (1 - α) / (1 - α)
          have hg_cont : Continuous g := (Continuous.rpow_const
            (continuous_id.max continuous_const) fun _ ↦ Or.inr (sub_pos.2 hα).le).div_const _
          have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow (sub_ne_zero.2 hα.ne')]
          filter_upwards [hg_cont.continuousAt.eventually_lt continuousAt_const
            (lt_of_eq_of_lt hg0 (EReal.coe_pos.1 hxb))] with z hz
          rcases lt_trichotomy z 0 with hz' | rfl | hz'
          · rw [alphaUtility_of_neg hz']; exact EReal.bot_lt_coe b
          · rw [alphaUtility_zero_of_lt_one hα]; exact hxb
          · rw [alphaUtility_ne_one_of_pos hα.ne hz', gt_iff_lt, EReal.coe_lt_coe_iff]
            simpa [g, max_eq_left hz'.le] using hz
        · have hα1 : 1 ≤ α := not_lt.1 hα
          have hbot_np : ∀ {z : ℝ}, z ≤ 0 → alphaUtility α z < (b : EReal) :=
            fun {z} hz0 ↦ hz0.eq_or_lt.elim
              (fun h ↦ by rw [h, alphaUtility_zero_of_one_le hα1]; exact EReal.bot_lt_coe b)
              (fun h ↦ by rw [alphaUtility_of_neg h]; exact EReal.bot_lt_coe b)
          rcases eq_or_lt_of_le hα1 with rfl | h1α
          · filter_upwards [isOpen_Iio.mem_nhds (Real.exp_pos b)] with z hz
            rcases le_or_gt z 0 with hz0 | hz0
            · exact hbot_np hz0
            · rw [alphaUtility_one_of_pos hz0, gt_iff_lt, EReal.coe_lt_coe_iff]
              exact (Real.log_lt_iff_lt_exp hz0).2 hz
          · let B : ℝ := max (b * (1 - α)) 0 + 1
            have hB_pos : 0 < B := by positivity
            filter_upwards [isOpen_Iio.mem_nhds
              (Real.rpow_pos_of_pos (inv_pos.2 hB_pos) _ : 0 < (B⁻¹) ^ ((α - 1)⁻¹))] with z hz
            rcases le_or_gt z 0 with hz0 | hz0
            · exact hbot_np hz0
            · rw [alphaUtility_ne_one_of_pos h1α.ne' hz0, gt_iff_lt, EReal.coe_lt_coe_iff]
              have hexp_pos : 0 < α - 1 := sub_pos.2 h1α
              have hpow_lt : z ^ (α - 1) < B⁻¹ := (Real.rpow_lt_rpow hz0.le hz hexp_pos).trans_eq
                (by rw [← Real.rpow_mul (inv_pos.2 hB_pos).le, inv_mul_cancel₀ hexp_pos.ne',
                  Real.rpow_one])
              have hinv_gt : B < (z ^ (α - 1))⁻¹ := by
                have h := inv_strictAnti₀ (Real.rpow_pos_of_pos hz0 _) hpow_lt
                rwa [inv_inv] at h
              have hgt_mul : b * (1 - α) < z ^ (1 - α) := by
                rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg hz0.le]
                linarith [le_max_left (b * (1 - α)) 0]
              have hdiv := div_lt_div_of_neg_of_lt (sub_neg.2 h1α) hgt_mul
              rwa [(by field_simp [(sub_neg.2 h1α).ne] : b * (1 - α) / (1 - α) = b)] at hdiv
  · exact ((continuous_coe_real_ereal.continuousAt.comp
      (hasDerivAt_alphaUtilityReal α hx).continuousAt).congr
      (Eventually.mono (isOpen_Ioi.mem_nhds hx) fun z hz ↦
        (alphaUtility_of_pos hz).symm)).upperSemicontinuousAt b hxb

/-- The separable $\alpha$-fairness objective `alphaFairnessObj α` is upper semicontinuous on
`κ → ℝ` for every `α : ℝ`. -/
theorem upperSemicontinuous_alphaFairnessObj {κ : Type*} [Fintype κ] (α : ℝ) :
    UpperSemicontinuous (alphaFairnessObj α : (κ → ℝ) → EReal) := by
  classical
  have hsum : ∀ s : Finset κ,
      (∀ x : κ → ℝ, (∑ k ∈ s, alphaUtility α (x k)) ≠ ⊤) ∧
      UpperSemicontinuous (fun x : κ → ℝ ↦ ∑ k ∈ s, alphaUtility α (x k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ by simp, by simpa using upperSemicontinuous_const⟩
    | @insert a s ha ih =>
      refine ⟨fun x ↦ ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact EReal.add_ne_top (alphaUtility_ne_top α (x a)) (ih.1 x)
      · have hterm : UpperSemicontinuous (fun x : κ → ℝ ↦ alphaUtility α (x a)) :=
          (upperSemicontinuous_alphaUtility α).comp (continuous_apply a)
        simpa only [Finset.sum_insert ha] using hterm.add' ih.2 fun x ↦
          EReal.continuousAt_add (Or.inl (alphaUtility_ne_top α (x a))) (Or.inr (ih.1 x))
  exact (by ext x; exact alphaFairnessObj_def α x :
    (alphaFairnessObj α : (κ → ℝ) → EReal) =
      fun x ↦ ∑ k ∈ Finset.univ, alphaUtility α (x k)) ▸ (hsum Finset.univ).2

/-- Existence of a maximizer of `alphaFairnessObj α` on any nonempty compact subset of `κ → ℝ`.
-/
theorem exists_isMaxOn_alphaFairnessObj {κ : Type*} [Fintype κ] (α : ℝ)
    {S : Set (κ → ℝ)} (hne : S.Nonempty) (hcomp : IsCompact S) :
    ∃ xStar ∈ S, ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar :=
  ((upperSemicontinuous_alphaFairnessObj α).upperSemicontinuousOn S).exists_isMaxOn hne hcomp

end AlphaUtilityConcavity

/-! ### Variational optimality, automatic positivity, and uniqueness -/

section AlphaFairnessOptimality

/-- **First-order $\alpha$-fairness variational necessity**: if $x^\star \in S$ maximizes
`alphaFairnessObj α` over a convex set $S \subseteq \mathbb{R}_{\ge 0}^\kappa$ and either
`α = 0` or every coordinate $x_k^\star > 0$, then
$\sum_{k \in \kappa} (x_k - x_k^\star) / (x_k^\star)^\alpha \le 0$ for all $x \in S$. -/
theorem forall_sum_sub_div_rpow_le_of_isMaxOn {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 ≤ α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) (hpos : α = 0 ∨ ∀ k, 0 < xStar k)
    (hmax : ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) :
    ∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0 := by
  intro x hx
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hle := hmax x hx
    rw [alphaFairnessObj_zero_eq_coe_sum (hS_nonneg x hx),
      alphaFairnessObj_zero_eq_coe_sum (hS_nonneg xStar hxStar), EReal.coe_le_coe_iff] at hle
    have hsum : ∑ k : κ, (x k - xStar k) / (xStar k) ^ (0 : ℝ) =
        ∑ k : κ, x k - ∑ k : κ, xStar k := by
      simp [Real.rpow_zero, Finset.sum_sub_distrib]
    linarith
  · have hxStar_pos : ∀ k, 0 < xStar k := hpos.resolve_left hα_pos.ne'
    let g : ℝ → ℝ := fun t ↦ ∑ k : κ, alphaUtilityReal α ((1 - t) * xStar k + t * x k)
    have hle_zero : ∀ t ∈ Ioo (0 : ℝ) 1, g t ≤ g 0 := fun t ht ↦ by
      have hz_mem : (1 - t) • xStar + t • x ∈ S :=
        hS hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hz_pos : ∀ k, 0 < ((1 - t) • xStar + t • x) k := fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 < (1 - t) * xStar k := mul_pos (sub_pos.2 ht.2) (hxStar_pos k)
        have h2 : 0 ≤ t * x k := mul_nonneg ht.1.le (hS_nonneg x hx k)
        linarith
      have hobj := hmax _ hz_mem
      rw [alphaFairnessObj_eq_coe_sum_of_pos α hz_pos,
        alphaFairnessObj_eq_coe_sum_of_pos α hxStar_pos, EReal.coe_le_coe_iff] at hobj
      simpa [g] using hobj
    have hg_deriv : HasDerivAt g (∑ k : κ, (x k - xStar k) / (xStar k) ^ α) 0 := by
      have hterm : ∀ k ∈ (Finset.univ : Finset κ),
          HasDerivAt (fun t ↦ alphaUtilityReal α ((1 - t) * xStar k + t * x k))
            ((x k - xStar k) / (xStar k) ^ α) 0 := fun k _ ↦ by
        have hline : HasDerivAt (fun t : ℝ ↦ (1 - t) * xStar k + t * x k)
            (x k - xStar k) 0 := by
          have hlin : (fun t : ℝ ↦ (1 - t) * xStar k + t * x k) =
              fun t ↦ xStar k + t * (x k - xStar k) := by
            ext t; ring
          rw [hlin]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x k - xStar k)).const_add (xStar k)
        have hval0 : (1 - (0 : ℝ)) * xStar k + (0 : ℝ) * x k = xStar k := by ring
        have houter : HasDerivAt (alphaUtilityReal α) ((xStar k) ^ (-α))
            ((1 - (0 : ℝ)) * xStar k + (0 : ℝ) * x k) := by
          rw [hval0]
          exact hasDerivAt_alphaUtilityReal α (hxStar_pos k)
        have hcomp := houter.comp 0 hline
        have hmul_eq : (xStar k) ^ (-α) * (x k - xStar k) = (x k - xStar k) / (xStar k) ^ α := by
          rw [Real.rpow_neg (hxStar_pos k).le, inv_mul_eq_div]
        rwa [hmul_eq] at hcomp
      simpa [g] using HasDerivAt.fun_sum hterm
    have hslope_lim : Tendsto (slope g 0) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ k : κ, (x k - xStar k) / (xStar k) ^ α)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg_deriv.hasDerivWithinAt
    refine le_of_tendsto hslope_lim ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle_zero t ht)) ht.1.le

/-- **Variational sufficiency**: if `xStar ∈ S`, `α = 0 ∨ ∀ k, 0 < xStar k`, and
`∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0` for all `x ∈ S`, then `xStar` maximizes
`alphaFairnessObj α` over `S`. -/
theorem isMaxOn_alphaFairnessObj_of_forall_sum_le {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 ≤ α) {S : Set (κ → ℝ)} (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) (hpos : α = 0 ∨ ∀ k, 0 < xStar k)
    (hvar : ∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0) :
    ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar := by
  intro x hx
  have hterm : ∀ k : κ, alphaUtility α (x k) ≤
      alphaUtility α (xStar k) + (((x k - xStar k) / (xStar k) ^ α : ℝ) : EReal) := fun k ↦ by
    have hxk : α = 0 ∧ 0 ≤ xStar k ∨ 0 < xStar k := by
      rcases hpos with rfl | hpos_k
      · exact Or.inl ⟨rfl, hS_nonneg xStar hxStar k⟩
      · exact Or.inr (hpos_k k)
    exact alphaUtility_le_add_tangent hα hxk (x k)
  calc
    alphaFairnessObj α x
        = ∑ k : κ, alphaUtility α (x k) := rfl
    _ ≤ ∑ k : κ, (alphaUtility α (xStar k) + (((x k - xStar k) / (xStar k) ^ α : ℝ) : EReal)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : κ, alphaUtility α (xStar k)) +
          ∑ k : κ, (((x k - xStar k) / (xStar k) ^ α : ℝ) : EReal) := Finset.sum_add_distrib
    _ = alphaFairnessObj α xStar +
          ((∑ k : κ, (x k - xStar k) / (xStar k) ^ α : ℝ) : EReal) := by
        rw [alphaFairnessObj_def, EReal.coe_finsetSum]
    _ ≤ alphaFairnessObj α xStar + (0 : EReal) :=
        add_le_add le_rfl (EReal.coe_le_coe_iff.2 (hvar x hx))
    _ = alphaFairnessObj α xStar := add_zero _

/-- **Variational characterization**: for a convex set `S ⊆ ℝ_{≥ 0}^κ` and `xStar ∈ S` with
`α = 0 ∨ ∀ k, 0 < xStar k`, `xStar` maximizes `alphaFairnessObj α` on `S` if and only if
`∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0`. -/
theorem isMaxOn_alphaFairnessObj_iff_forall_sum_le {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 ≤ α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) (hpos : α = 0 ∨ ∀ k, 0 < xStar k) :
    (∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) ↔
      (∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0) :=
  ⟨forall_sum_sub_div_rpow_le_of_isMaxOn hα hS hS_nonneg hxStar hpos,
    isMaxOn_alphaFairnessObj_of_forall_sum_le hα hS_nonneg hxStar hpos⟩

/-- **Automatic interior positivity**: if `0 < α`, `S` is convex with nonnegative coordinates and
contains at least one strictly positive point `x₀ ∈ S`, then every maximizer `xStar ∈ S` of
`alphaFairnessObj α` on `S` has strictly positive coordinates everywhere. -/
theorem pos_of_isMaxOn_alphaFairnessObj {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 < α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    (hx₀ : ∃ x₀ ∈ S, ∀ k, 0 < x₀ k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S)
    (hmax : ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) :
    ∀ k, 0 < xStar k := by
  classical
  rcases hx₀ with ⟨x₀, hx₀_mem, hx₀_pos⟩
  rcases le_or_gt 1 α with hα1 | hα1
  · have hbot_x₀ : alphaFairnessObj α x₀ ≠ ⊥ := by
      rw [alphaFairnessObj_ne_bot_iff]
      intro k
      rw [alphaUtility_of_pos (hx₀_pos k)]
      exact EReal.coe_ne_bot _
    have hbot_star : alphaFairnessObj α xStar ≠ ⊥ := by
      intro hbot
      have hle := hmax x₀ hx₀_mem
      rw [hbot] at hle
      exact hbot_x₀ (le_bot_iff.1 hle)
    intro k
    have hk_ne_bot := alphaFairnessObj_ne_bot_iff.1 hbot_star k
    rcases eq_or_lt_of_le (hS_nonneg xStar hxStar k) with hk0 | hk_pos
    · rw [← hk0, alphaUtility_zero_of_one_le hα1] at hk_ne_bot
      exact False.elim (hk_ne_bot rfl)
    · exact hk_pos
  · by_contra hnot
    push Not at hnot
    obtain ⟨j, hj_le⟩ := hnot
    have hj0 : xStar j = 0 := le_antisymm hj_le (hS_nonneg xStar hxStar j)
    let c : ℝ := (x₀ j) ^ (1 - α) / (1 - α)
    let B : ℝ := ∑ k ∈ Finset.univ.erase j,
      (alphaUtilityReal α (x₀ k) - alphaUtilityReal α (xStar k))
    have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos (hx₀_pos j) _) (by linarith)
    let M : ℝ := |B| + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min 1 ((c / M) ^ (1 / α))
    have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hc_pos hM_pos) _)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let z : κ → ℝ := (1 - t) • xStar + t • x₀
    have hz_mem : z ∈ S := hS hxStar hx₀_mem (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
    have hobj_le : alphaFairnessObj α z ≤ alphaFairnessObj α xStar := hmax z hz_mem
    rw [alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one hα1 (hS_nonneg z hz_mem),
      alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one hα1 (hS_nonneg xStar hxStar),
      EReal.coe_le_coe_iff] at hobj_le
    have hdiff_nonpos : ∑ k : κ, (alphaUtilityReal α (z k) - alphaUtilityReal α (xStar k)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hj_term : alphaUtilityReal α (z j) - alphaUtilityReal α (xStar j) = c * t ^ (1 - α) := by
      have hzj : z j = t * x₀ j := by
        simp [z, hj0]
      rw [hj0, alphaUtilityReal_zero_of_lt_one hα1, sub_zero, hzj, alphaUtilityReal_ne_one hα1.ne,
        Real.mul_rpow ht_pos.le (hx₀_pos j).le]
      dsimp [c]
      ring
    have hconc := concaveOn_Ici_alphaUtilityReal hα.le hα1
    have hother_term : ∀ k : κ,
        t * (alphaUtilityReal α (x₀ k) - alphaUtilityReal α (xStar k)) ≤
          alphaUtilityReal α (z k) - alphaUtilityReal α (xStar k) := fun k ↦ by
      have hk := hconc.2 (hS_nonneg xStar hxStar k) (hS_nonneg x₀ hx₀_mem k)
        (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hk
      have hzk : z k = (1 - t) * xStar k + t * x₀ k := by simp [z]
      rw [hzk]
      linarith
    have hsum_lower : c * t ^ (1 - α) + t * B ≤
        ∑ k : κ, (alphaUtilityReal α (z k) - alphaUtilityReal α (xStar k)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj_term]
      refine add_le_add le_rfl ?_
      have hB : t * B = ∑ k ∈ Finset.univ.erase j,
          t * (alphaUtilityReal α (x₀ k) - alphaUtilityReal α (xStar k)) := by
        simp only [B, Finset.mul_sum]
      rw [hB]
      exact Finset.sum_le_sum fun k _ ↦ hother_term k
    have hpow_le : t ^ α ≤ c / M := by
      calc
        t ^ α ≤ ((c / M) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hα.le
        _ = (c / M) ^ ((1 / α) * α) := (Real.rpow_mul (div_pos hc_pos hM_pos).le _ _).symm
        _ = c / M := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
    have hM_le : M ≤ c * t ^ (-α) := by
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos α)]
      have hmul := mul_le_mul_of_nonneg_left hpow_le hM_pos.le
      have hcancel : M * (c / M) = c := by field_simp [hM_pos.ne']
      linarith
    have hnegB_lt : -B < M := by
      have hle : -B ≤ |B| := neg_le_abs B
      linarith
    have ht_pow_eq : t ^ (1 - α) = t * t ^ (-α) := by
      conv_rhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
    have hpos_sum : 0 < c * t ^ (1 - α) + t * B := by
      rw [ht_pow_eq, show c * (t * t ^ (-α)) + t * B = t * (c * t ^ (-α) + B) by ring]
      exact mul_pos ht_pos (by linarith)
    linarith

/-- **Uniqueness of $\alpha$-fair maximizers**: if `0 < α`, `S` is convex with nonnegative
coordinates and contains a strictly positive point, then any two maximizers `x, y ∈ S` of
`alphaFairnessObj α` over `S` are equal. -/
theorem eq_of_isMaxOn_alphaFairnessObj {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 < α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    (hx₀ : ∃ x₀ ∈ S, ∀ k, 0 < x₀ k)
    {x y : κ → ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxmax : ∀ z ∈ S, alphaFairnessObj α z ≤ alphaFairnessObj α x)
    (hymax : ∀ z ∈ S, alphaFairnessObj α z ≤ alphaFairnessObj α y) :
    x = y := by
  by_contra hne
  have hx_pos := pos_of_isMaxOn_alphaFairnessObj hα hS hS_nonneg hx₀ hx hxmax
  have hy_pos := pos_of_isMaxOn_alphaFairnessObj hα hS hS_nonneg hx₀ hy hymax
  have hne_coord : ∃ j : κ, x j ≠ y j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hne_coord
  let m : κ → ℝ := ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
  have hm_mem : m ∈ S := hS hx hy (by norm_num) (by norm_num) (by norm_num)
  have hm_pos : ∀ k, 0 < m k := fun k ↦ by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hx_pos k, hy_pos k]
  have hobj_eq : alphaFairnessObj α x = alphaFairnessObj α y :=
    le_antisymm (hymax x hx) (hxmax y hy)
  rw [alphaFairnessObj_eq_coe_sum_of_pos α hx_pos,
    alphaFairnessObj_eq_coe_sum_of_pos α hy_pos, EReal.coe_eq_coe_iff] at hobj_eq
  have hsc := strictConcaveOn_Ioi_alphaUtilityReal hα
  have hle_k : ∀ k ∈ (Finset.univ : Finset κ),
      (1 / 2 : ℝ) * alphaUtilityReal α (x k) + (1 / 2 : ℝ) * alphaUtilityReal α (y k) ≤
        alphaUtilityReal α (m k) := fun k _ ↦ by
    have hk := hsc.concaveOn.2 (hx_pos k) (hy_pos k)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [m, smul_eq_mul] using hk
  have hlt_j : (1 / 2 : ℝ) * alphaUtilityReal α (x j) + (1 / 2 : ℝ) * alphaUtilityReal α (y j) <
      alphaUtilityReal α (m j) := by
    have hkj := hsc.2 (hx_pos j) (hy_pos j) hj
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa [m, smul_eq_mul] using hkj
  have hsum_lt := Finset.sum_lt_sum hle_k ⟨j, Finset.mem_univ j, hlt_j⟩
  have hlhs : ∑ k : κ, ((1 / 2 : ℝ) * alphaUtilityReal α (x k) +
      (1 / 2 : ℝ) * alphaUtilityReal α (y k)) = ∑ k : κ, alphaUtilityReal α (x k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hobj_eq]
    ring
  rw [hlhs] at hsum_lt
  have hmax_m := hxmax m hm_mem
  rw [alphaFairnessObj_eq_coe_sum_of_pos α hm_pos,
    alphaFairnessObj_eq_coe_sum_of_pos α hx_pos, EReal.coe_le_coe_iff] at hmax_m
  linarith

/-- Combined variational characterization for `0 < α` under strictly positive feasibility:
`xStar ∈ S` maximizes `alphaFairnessObj α` on `S` if and only if every coordinate of `xStar` is
strictly positive and `∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0`. -/
theorem isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 < α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    (hx₀ : ∃ x₀ ∈ S, ∀ k, 0 < x₀ k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) :
    (∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) ↔
      (∀ k, 0 < xStar k) ∧ (∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0) :=
  ⟨fun hmax ↦
    have hpos := pos_of_isMaxOn_alphaFairnessObj hα hS hS_nonneg hx₀ hxStar hmax
    ⟨hpos, forall_sum_sub_div_rpow_le_of_isMaxOn hα.le hS hS_nonneg hxStar (Or.inr hpos) hmax⟩,
   fun ⟨hpos, hvar⟩ ↦
    isMaxOn_alphaFairnessObj_of_forall_sum_le hα.le hS_nonneg hxStar (Or.inr hpos) hvar⟩

end AlphaFairnessOptimality

/-! ### Explicit two-coordinate witnesses and sharpness -/

section Witnesses

/-- Two-coordinate nonnegative budget simplex
`{x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}`. -/
def budgetSimplexTwo : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}

/-- Definitional unfolding of `budgetSimplexTwo`. -/
theorem budgetSimplexTwo_def :
    budgetSimplexTwo = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2} := rfl

/-- Membership characterization for `budgetSimplexTwo`. -/
@[simp, grind =]
theorem mem_budgetSimplexTwo_iff {x : Fin 2 → ℝ} :
    x ∈ budgetSimplexTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := Iff.rfl

/-- `budgetSimplexTwo` is convex. -/
theorem convex_budgetSimplexTwo : Convex ℝ budgetSimplexTwo := by
  intro x hx y hy a b ha hb hab
  rw [mem_budgetSimplexTwo_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma budgetSimplexTwo_nonneg {x : Fin 2 → ℝ} (hx : x ∈ budgetSimplexTwo) :
    ∀ k : Fin 2, 0 ≤ x k := by
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1

private lemma oneVec_mem_budgetSimplexTwo : ![(1 : ℝ), 1] ∈ budgetSimplexTwo := by
  rw [mem_budgetSimplexTwo_iff]
  norm_num

private lemma threeHalves_mem_budgetSimplexTwo : ![(3 / 2 : ℝ), 1 / 2] ∈ budgetSimplexTwo := by
  rw [mem_budgetSimplexTwo_iff]
  norm_num

/-- **Positive two-coordinate witness**: for every `α ≥ 0`, `![(1 : ℝ), 1]` satisfies the
first-order variational inequality and maximizes `alphaFairnessObj α` on `budgetSimplexTwo`. -/
theorem isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec {α : ℝ} (hα : 0 ≤ α) :
    (∀ x ∈ budgetSimplexTwo, ∑ k : Fin 2, (x k - ![(1 : ℝ), 1] k) / (![(1 : ℝ), 1] k) ^ α ≤ 0) ∧
      (∀ x ∈ budgetSimplexTwo, alphaFairnessObj α x ≤ alphaFairnessObj α ![(1 : ℝ), 1]) := by
  have hvar : ∀ x ∈ budgetSimplexTwo,
      ∑ k : Fin 2, (x k - ![(1 : ℝ), 1] k) / (![(1 : ℝ), 1] k) ^ α ≤ 0 := fun x hx ↦ by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, div_one]
    linarith [hx.2.2]
  exact ⟨hvar, isMaxOn_alphaFairnessObj_of_forall_sum_le hα
    (fun x hx ↦ budgetSimplexTwo_nonneg hx) oneVec_mem_budgetSimplexTwo
    (Or.inr fun k ↦ by fin_cases k <;> norm_num) hvar⟩

/-- **Uniqueness witness on `Fin 2`**: for every `α > 0` (in particular `α = 1`), any maximizer
`x ∈ budgetSimplexTwo` of `alphaFairnessObj α` equals `![(1 : ℝ), 1]`. -/
theorem eq_oneVec_of_isMaxOn_budgetSimplexTwo {α : ℝ} (hα : 0 < α) {x : Fin 2 → ℝ}
    (hx : x ∈ budgetSimplexTwo)
    (hmax : ∀ z ∈ budgetSimplexTwo, alphaFairnessObj α z ≤ alphaFairnessObj α x) :
    x = ![(1 : ℝ), 1] :=
  eq_of_isMaxOn_alphaFairnessObj hα convex_budgetSimplexTwo
    (fun z hz ↦ budgetSimplexTwo_nonneg hz)
    ⟨![(1 : ℝ), 1], oneVec_mem_budgetSimplexTwo, fun k ↦ by fin_cases k <;> norm_num⟩
    hx oneVec_mem_budgetSimplexTwo hmax
    (isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec hα.le).2

/-- **Negative two-coordinate witness**: at `α = 1`, `![(3 / 2 : ℝ), 1 / 2]` belongs to
`budgetSimplexTwo`, has strictly smaller objective than `![(1 : ℝ), 1]`, and fails both the
first-order variational condition and maximality for `alphaFairnessObj 1`. -/
theorem not_isMaxOn_alphaFairnessObj_budgetSimplexTwo_threeHalves :
    ![(3 / 2 : ℝ), 1 / 2] ∈ budgetSimplexTwo ∧
      alphaFairnessObj 1 ![(3 / 2 : ℝ), 1 / 2] < alphaFairnessObj 1 ![(1 : ℝ), 1] ∧
      ¬ (∀ x ∈ budgetSimplexTwo,
        ∑ k : Fin 2, (x k - ![(3 / 2 : ℝ), 1 / 2] k) / (![(3 / 2 : ℝ), 1 / 2] k) ^ (1 : ℝ) ≤ 0) ∧
      ¬ (∀ x ∈ budgetSimplexTwo,
        alphaFairnessObj 1 x ≤ alphaFairnessObj 1 ![(3 / 2 : ℝ), 1 / 2]) := by
  refine ⟨threeHalves_mem_budgetSimplexTwo, ?_, ?_, ?_⟩
  · have hpos1 : ∀ k : Fin 2, 0 < ![(1 : ℝ), 1] k := fun k ↦ by fin_cases k <;> norm_num
    have hpos2 : ∀ k : Fin 2, 0 < ![(3 / 2 : ℝ), 1 / 2] k := fun k ↦ by fin_cases k <;> norm_num
    rw [alphaFairnessObj_eq_coe_sum_of_pos 1 hpos2, alphaFairnessObj_eq_coe_sum_of_pos 1 hpos1,
      EReal.coe_lt_coe_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, alphaUtilityReal_one, Real.log_one,
      add_zero]
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_neg (by norm_num) (by norm_num)
  · intro hvar
    have h1 := hvar ![(1 : ℝ), 1] oneVec_mem_budgetSimplexTwo
    rw [Fin.sum_univ_two] at h1
    norm_num at h1
  · intro hmax
    have heq := eq_oneVec_of_isMaxOn_budgetSimplexTwo zero_lt_one
      threeHalves_mem_budgetSimplexTwo hmax
    have h0 := congr_fun heq 0
    norm_num at h0

/-- **Sharpness of `0 < α` in `eq_of_isMaxOn_alphaFairnessObj`**: at `α = 0`, both `![(1 : ℝ), 1]`
and `![(3 / 2 : ℝ), 1 / 2]` maximize `alphaFairnessObj 0` on `budgetSimplexTwo` yet are distinct. -/
theorem exists_ne_isMaxOn_alphaFairnessObj_zero_budgetSimplexTwo :
    ∃ x y : Fin 2 → ℝ, x ∈ budgetSimplexTwo ∧ y ∈ budgetSimplexTwo ∧ x ≠ y ∧
      (∀ z ∈ budgetSimplexTwo, alphaFairnessObj 0 z ≤ alphaFairnessObj 0 x) ∧
      (∀ z ∈ budgetSimplexTwo, alphaFairnessObj 0 z ≤ alphaFairnessObj 0 y) := by
  refine ⟨![(1 : ℝ), 1], ![(3 / 2 : ℝ), 1 / 2], oneVec_mem_budgetSimplexTwo,
    threeHalves_mem_budgetSimplexTwo, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · exact (isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec le_rfl).2
  · intro z hz
    rw [alphaFairnessObj_zero_eq_coe_sum (budgetSimplexTwo_nonneg hz),
      alphaFairnessObj_zero_eq_coe_sum (budgetSimplexTwo_nonneg threeHalves_mem_budgetSimplexTwo),
      EReal.coe_le_coe_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hz.2.2]

/-- **Sharpness of strictly positive feasibility in `pos_of_isMaxOn_alphaFairnessObj`**: on the
convex boundary segment `{x : Fin 2 → ℝ | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}`, the allocation
`![(0 : ℝ), 1]` maximizes `alphaFairnessObj (1 / 2)` yet vanishes in coordinate `0`. -/
theorem exists_isMaxOn_alphaFairnessObj_half_not_pos :
    let S₀ : Set (Fin 2 → ℝ) := {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    Convex ℝ S₀ ∧ (∀ x ∈ S₀, ∀ k, 0 ≤ x k) ∧
      ![(0 : ℝ), 1] ∈ S₀ ∧
      (∀ x ∈ S₀, alphaFairnessObj (1 / 2) x ≤ alphaFairnessObj (1 / 2) ![(0 : ℝ), 1]) ∧
      ¬ (∀ k, 0 < ![(0 : ℝ), 1] k) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      by nlinarith [hx.2.2, hy.2.2]⟩
  · intro x hx k
    fin_cases k
    · exact le_of_eq hx.1.symm
    · exact hx.2.1
  · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro x hx
    have hx_nonneg : ∀ k : Fin 2, 0 ≤ x k := fun k ↦ by
      fin_cases k
      · exact le_of_eq hx.1.symm
      · exact hx.2.1
    have h01_nonneg : ∀ k : Fin 2, 0 ≤ ![(0 : ℝ), 1] k := fun k ↦ by
      fin_cases k <;> norm_num
    rw [alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one (by norm_num) hx_nonneg,
      alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one (by norm_num) h01_nonneg,
      EReal.coe_le_coe_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx.1]
    rw [alphaUtilityReal_zero_of_lt_one (by norm_num),
      alphaUtilityReal_ne_one (by norm_num), alphaUtilityReal_ne_one (by norm_num),
      Real.one_rpow, zero_add, zero_add]
    have hle1 : (x 1) ^ (1 - (1 / 2 : ℝ)) ≤ (1 : ℝ) :=
      Real.rpow_le_one hx.2.1 hx.2.2 (by norm_num)
    exact div_le_div_of_nonneg_right hle1 (by norm_num)
  · intro hpos
    have h0 := hpos 0
    norm_num at h0

end Witnesses

end Optimization
