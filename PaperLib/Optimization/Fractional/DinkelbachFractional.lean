/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Optimization.NonlinearProgramming.Dinkelbach

/-!
# Nonlinear Fractional Programming, Dinkelbach Transform, and Surrogate Bounds

Reusable optimization infrastructure for single-ratio nonlinear fractional programming,
Dinkelbach's parametric subtractive transform, majorization-minimization (inner-surrogate)
Dinkelbach iteration, and elementary convex, exponential, and trigonometric quadratic surrogate
inequalities:

1. **Nonlinear fractional programming and Dinkelbach's subtractive transform**:
   `PaperLib.Optimization.Dinkelbach.fractionalRatio`,
   `PaperLib.Optimization.Dinkelbach.dinkelbachGap` (factored onto
   `Optimization.dinkelbachObj`), and `PaperLib.Optimization.Dinkelbach.dinkelbachValue` (factored
   via negation onto `-Optimization.dinkelbachVal (-num) den S (-α)`), together with
   sign-equivalence characterizations under positive denominators
   (`dinkelbachGap_nonneg_iff_ratio_ge`, `dinkelbachGap_pos_iff_ratio_gt`,
   `dinkelbachGap_le_zero_iff_ratio_le`), Dinkelbach's global maximizer equivalence
   (`isMaxOn_fractionalRatio_iff_dinkelbachGap`), zero optimal gap at a maximizer
   (`dinkelbachValue_eq_zero_of_isMaxOn`), sublevel equivalence
   (`dinkelbachValue_nonpos_iff_ratio_le`), and antitonicity in the parameter `α` under
   nonnegative denominators (`dinkelbachValue_antitone`).
2. **Inner-surrogate / majorization-minimization Dinkelbach iteration**:
   for any feasible sequence `x : ℕ → X` and minorizing surrogate sequence `g : ℕ → X → ℝ`
   satisfying tangency at `x k` and one-step surrogate ascent `g k (x k) ≤ g k (x (k + 1))`,
   nonnegativity of the Dinkelbach step (`dinkelbach_surrogate_step_nonneg`), monotonicity of the
   ratio sequence (`dinkelbach_surrogate_monotone`), strict ratio improvement under strict
   surrogate ascent (`dinkelbach_surrogate_strict_of_lt`), convergence to a limit `L ≤ U`
   (`dinkelbach_surrogate_tendsto`), and `ε`-termination
   (`dinkelbach_surrogate_finite_termination`).
3. **Reusable convexity and Taylor surrogate inequalities**:
   arithmetic-geometric quadratic decouplings (`bilinear_le_half_weighted_sq`,
   `bilinear_eq_half_weighted_sq_self`), joint convexity of nonnegative weighted sum-of-squares
   (`convexOn_weighted_sq_sum`), tangent minorization of `γ ↦ (2 : ℝ) ^ γ`
   (`two_rpow_tangent_le`), and two-sided quadratic Taylor bounds for `Real.cos`
   (`cos_quadratic_lower_bound`, `cos_quadratic_upper_bound`).
4. **Sharpness counterexamples and private concrete domain witnesses**:
   sharpness counterexamples demonstrating failure of the ratio-gap equivalence when denominator
   positivity is violated (`dinkelbachGap_nonneg_iff_sharpness_neg_den`,
   `dinkelbachGap_nonneg_iff_sharpness_zero_den`), alongside private exact fractional maximization
   and Dinkelbach surrogate iteration witnesses for `(x + 1) / (x ^ 2 + 1)` on
   `Set.Icc (0 : ℝ) 2` attaining `(√2 + 1) / 2` at `√2 - 1`.

## Main declarations

* `PaperLib.Optimization.Dinkelbach.fractionalRatio`,
  `PaperLib.Optimization.Dinkelbach.fractionalRatio_def`,
  `PaperLib.Optimization.Dinkelbach.fractionalRatio_apply`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_def`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_apply`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_def`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_empty`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_singleton`.
* `PaperLib.Optimization.Dinkelbach.dinkelbachGap_nonneg_iff_ratio_ge`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_pos_iff_ratio_gt`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_le_zero_iff_ratio_le`,
  `PaperLib.Optimization.Dinkelbach.isMaxOn_fractionalRatio_iff_dinkelbachGap`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_eq_zero_of_isMaxOn`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_nonpos_iff_ratio_le`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachValue_antitone`.
* `PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_step_nonneg`,
  `PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_monotone`,
  `PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_strict_of_lt`,
  `PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_tendsto`,
  `PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_tendsto_of_bddAbove`,
  `PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_finite_termination`,
  `PaperLib.Optimization.Dinkelbach.dinkelbach_surrogate_finite_termination_of_le`.
* `PaperLib.Optimization.Dinkelbach.bilinear_le_half_weighted_sq`,
  `PaperLib.Optimization.Dinkelbach.bilinear_eq_half_weighted_sq_self`,
  `PaperLib.Optimization.Dinkelbach.convexOn_weighted_sq_sum`,
  `PaperLib.Optimization.Dinkelbach.two_rpow_tangent_le`,
  `PaperLib.Optimization.Dinkelbach.cos_quadratic_lower_bound`,
  `PaperLib.Optimization.Dinkelbach.cos_quadratic_upper_bound`.
* `PaperLib.Optimization.Dinkelbach.dinkelbachGap_nonneg_iff_sharpness_neg_den`,
  `PaperLib.Optimization.Dinkelbach.dinkelbachGap_nonneg_iff_sharpness_zero_den`.

## References

* Zheng Shi, Huan Zhang, Shenke Zhong, Guanghua Yang, Xinrong Ye, et al., *On the Performance of
  Variable-Rate HARQ-IR over Beckmann Fading Channels*, arXiv:2209.12976 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization.Dinkelbach

/-! ### Section 1: Fractional Ratio and Dinkelbach Subtractive Transform -/

section Transform

variable {X : Type*}

/-- Fractional objective ratio `num x / den x` at a point `x : X`. -/
@[expose] noncomputable def fractionalRatio (num den : X → ℝ) (x : X) : ℝ :=
  num x / den x

/-- Definitional unfolding of `PaperLib.Optimization.Dinkelbach.fractionalRatio`. -/
theorem fractionalRatio_def (num den : X → ℝ) (x : X) :
    fractionalRatio num den x = num x / den x :=
  rfl

/-- Evaluation of `PaperLib.Optimization.Dinkelbach.fractionalRatio`. -/
@[simp, grind =]
theorem fractionalRatio_apply (num den : X → ℝ) (x : X) :
    fractionalRatio num den x = num x / den x :=
  rfl

/-- Dinkelbach parametric subtractive gap `num x - α * den x` at parameter `α : ℝ`, factored onto
`Optimization.dinkelbachObj`. -/
noncomputable def dinkelbachGap (num den : X → ℝ) (α : ℝ) (x : X) : ℝ :=
  _root_.Optimization.dinkelbachObj num den α x

/-- Definitional unfolding of `PaperLib.Optimization.Dinkelbach.dinkelbachGap`. -/
theorem dinkelbachGap_def (num den : X → ℝ) (α : ℝ) (x : X) :
    dinkelbachGap num den α x = num x - α * den x :=
  _root_.Optimization.dinkelbachObj_apply num den α x

/-- Evaluation of `PaperLib.Optimization.Dinkelbach.dinkelbachGap`. -/
@[simp, grind =]
theorem dinkelbachGap_apply (num den : X → ℝ) (α : ℝ) (x : X) :
    dinkelbachGap num den α x = num x - α * den x :=
  _root_.Optimization.dinkelbachObj_apply num den α x

/-- Dinkelbach parametric optimal value `F(α) = sSup ((fun x ↦ num x - α * den x) '' S)` on a
feasible set `S : Set X`, factored onto `Optimization.dinkelbachVal`. -/
noncomputable def dinkelbachValue (num den : X → ℝ) (S : Set X) (α : ℝ) : ℝ :=
  -_root_.Optimization.dinkelbachVal (-num) den S (-α)

/-- Definitional unfolding of `PaperLib.Optimization.Dinkelbach.dinkelbachValue`. -/
theorem dinkelbachValue_def (num den : X → ℝ) (S : Set X) (α : ℝ) :
    dinkelbachValue num den S α = sSup ((fun x ↦ num x - α * den x) '' S) := by
  rw [dinkelbachValue, _root_.Optimization.dinkelbachVal_def, ← Real.sSup_neg]
  congr 1; ext y
  simp only [Set.mem_neg, Set.mem_image, _root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩

private lemma dinkelbachObj_neg_eq (num den : X → ℝ) (α : ℝ) (x : X) :
    -_root_.Optimization.dinkelbachObj (-num) den (-α) x = dinkelbachGap num den α x := by
  rw [dinkelbachGap_apply, _root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]; ring

private lemma image_dinkelbachObj_neg_eq (num den : X → ℝ) (S : Set X) (α : ℝ) :
    _root_.Optimization.dinkelbachObj (-num) den (-α) '' S =
      Neg.neg '' ((fun x ↦ num x - α * den x) '' S) := by
  ext y; simp only [Set.mem_image, _root_.Optimization.dinkelbachObj_apply, Pi.neg_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨num x - α * den x, ⟨x, hx, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by ring⟩

/-- Dinkelbach value over the empty feasible set vanishes in `ℝ`. -/
@[simp, grind =]
theorem dinkelbachValue_empty (num den : X → ℝ) (α : ℝ) :
    dinkelbachValue num den ∅ α = 0 := by
  rw [dinkelbachValue, _root_.Optimization.dinkelbachVal_empty, neg_zero]

/-- Dinkelbach value over a singleton `{x}` evaluates to `num x - α * den x`. -/
@[simp, grind =]
theorem dinkelbachValue_singleton (num den : X → ℝ) (x : X) (α : ℝ) :
    dinkelbachValue num den {x} α = num x - α * den x := by
  rw [dinkelbachValue, _root_.Optimization.dinkelbachVal_singleton, Pi.neg_apply]; ring

/-- Evaluation of `dinkelbachGap` at parameter `α = 0`. -/
theorem dinkelbachGap_zero (num den : X → ℝ) (x : X) :
    dinkelbachGap num den 0 x = num x := by
  simp

/-- At any point `x` with `den x ≠ 0`, the Dinkelbach gap evaluated at `fractionalRatio num den x`
vanishes identically. -/
theorem dinkelbachGap_self {num den : X → ℝ} {x : X} (hx : den x ≠ 0) :
    dinkelbachGap num den (fractionalRatio num den x) x = 0 :=
  _root_.Optimization.dinkelbachObj_div_self num hx

/-- Sign equivalence for nonnegativity: when `0 < den x`, `0 ≤ num x - α * den x` if and only if
`α ≤ num x / den x`. -/
theorem dinkelbachGap_nonneg_iff_ratio_ge {num den : X → ℝ} {α : ℝ} {x : X}
    (hx : 0 < den x) :
    0 ≤ dinkelbachGap num den α x ↔ α ≤ fractionalRatio num den x :=
  _root_.Optimization.dinkelbachObj_nonneg_iff hx

/-- Sign equivalence for strict positivity: when `0 < den x`, `0 < num x - α * den x` if and only
if `α < num x / den x`. -/
theorem dinkelbachGap_pos_iff_ratio_gt {num den : X → ℝ} {α : ℝ} {x : X}
    (hx : 0 < den x) :
    0 < dinkelbachGap num den α x ↔ α < fractionalRatio num den x :=
  _root_.Optimization.dinkelbachObj_pos_iff hx

/-- Sign equivalence for nonpositivity: when `0 < den x`, `num x - α * den x ≤ 0` if and only if
`num x / den x ≤ α`. -/
theorem dinkelbachGap_le_zero_iff_ratio_le {num den : X → ℝ} {α : ℝ} {x : X}
    (hx : 0 < den x) :
    dinkelbachGap num den α x ≤ 0 ↔ fractionalRatio num den x ≤ α :=
  _root_.Optimization.dinkelbachObj_nonpos_iff hx

/-- Sign equivalence for strict negativity: when `0 < den x`, `num x - α * den x < 0` if and only
if `num x / den x < α`. -/
theorem dinkelbachGap_lt_zero_iff_ratio_lt {num den : X → ℝ} {α : ℝ} {x : X}
    (hx : 0 < den x) :
    dinkelbachGap num den α x < 0 ↔ fractionalRatio num den x < α :=
  _root_.Optimization.dinkelbachObj_neg_iff hx

/-- Sign equivalence for vanishing: when `0 < den x`, `num x - α * den x = 0` if and only if
`num x / den x = α`. -/
theorem dinkelbachGap_eq_zero_iff_ratio_eq {num den : X → ℝ} {α : ℝ} {x : X}
    (hx : 0 < den x) :
    dinkelbachGap num den α x = 0 ↔ fractionalRatio num den x = α :=
  _root_.Optimization.dinkelbachObj_eq_zero_iff hx

/-- **Dinkelbach's fundamental equivalence**: when `den` is strictly positive on `S`, a point
`xStar ∈ S` maximizes the fractional ratio `num x / den x` on `S` if and only if `xStar` maximizes
the subtractive gap `num x - αStar * den x` on `S` at `αStar = fractionalRatio num den xStar`. -/
theorem isMaxOn_fractionalRatio_iff_dinkelbachGap {num den : X → ℝ} {S : Set X} {xStar : X}
    (hxStar : xStar ∈ S) (hden : ∀ x ∈ S, 0 < den x) :
    IsMaxOn (fractionalRatio num den) S xStar ↔
      IsMaxOn (dinkelbachGap num den (fractionalRatio num den xStar)) S xStar := by
  have heq := _root_.Optimization.isMinOn_div_iff_isMinOn_dinkelbachObj (f := -num) hden hxStar
  have h1 : IsMaxOn (fractionalRatio num den) S xStar ↔
      IsMinOn (fun x ↦ (-num) x / den x) S xStar := by
    simp only [isMaxOn_iff, isMinOn_iff, fractionalRatio_apply, Pi.neg_apply, neg_div,
      neg_le_neg_iff]
  have h2 : IsMinOn
      (_root_.Optimization.dinkelbachObj (-num) den ((-num) xStar / den xStar)) S xStar ↔
      IsMaxOn (dinkelbachGap num den (fractionalRatio num den xStar)) S xStar := by
    rw [show (-num) xStar / den xStar = -fractionalRatio num den xStar by simp [neg_div]]
    simp only [isMinOn_iff, isMaxOn_iff, ← dinkelbachObj_neg_eq, neg_le_neg_iff]
  exact h1.trans (heq.trans h2)

/-- At any global maximizer `xStar ∈ S` of `fractionalRatio num den` (with `0 < den` on `S`), the
Dinkelbach optimal value function vanishes at `αStar = fractionalRatio num den xStar`. -/
theorem dinkelbachValue_eq_zero_of_isMaxOn {num den : X → ℝ} {S : Set X} {xStar : X}
    (hxStar : xStar ∈ S) (hden : ∀ x ∈ S, 0 < den x)
    (hmax : IsMaxOn (fractionalRatio num den) S xStar) :
    dinkelbachValue num den S (fractionalRatio num den xStar) = 0 := by
  have hgap : IsMaxOn (dinkelbachGap num den (fractionalRatio num den xStar)) S xStar :=
    (isMaxOn_fractionalRatio_iff_dinkelbachGap hxStar hden).mp hmax
  have hmin : IsMinOn (_root_.Optimization.dinkelbachObj (-num) den
      (-fractionalRatio num den xStar)) S xStar := by
    rw [isMinOn_iff]; intro x hx
    rw [← neg_le_neg_iff, dinkelbachObj_neg_eq, dinkelbachObj_neg_eq]
    exact hgap hx
  rw [dinkelbachValue, _root_.Optimization.IsMinOn.dinkelbachVal_eq hxStar hmin,
    dinkelbachObj_neg_eq, dinkelbachGap_self (hden xStar hxStar).ne']

/-- **Dinkelbach sublevel characterization**: when `S` is nonempty, `den` is strictly positive on
`S`, and `(fun x ↦ num x - α * den x) '' S` is bounded above, `dinkelbachValue num den S α ≤ 0` if
and only if `α` upper-bounds `fractionalRatio num den` across `S`. -/
theorem dinkelbachValue_nonpos_iff_ratio_le {num den : X → ℝ} {S : Set X} {α : ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove ((fun x ↦ num x - α * den x) '' S))
    (hden : ∀ x ∈ S, 0 < den x) :
    dinkelbachValue num den S α ≤ 0 ↔ ∀ x ∈ S, fractionalRatio num den x ≤ α := by
  have hbdd_neg : BddBelow (_root_.Optimization.dinkelbachObj (-num) den (-α) '' S) := by
    rw [image_dinkelbachObj_neg_eq]
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hB hy)⟩
  rw [dinkelbachValue, neg_nonpos, _root_.Optimization.le_dinkelbachVal_iff hS hbdd_neg]
  exact forall₂_congr fun x hx ↦ by
    simp only [_root_.Optimization.dinkelbachObj_nonneg_iff (hden x hx), Pi.neg_apply, neg_div,
      neg_le_neg_iff, fractionalRatio_apply]

/-- Strict positivity of `dinkelbachValue` whenever some feasible point achieves ratio strictly
greater than `α`. -/
theorem dinkelbachValue_pos_of_lt_ratio {num den : X → ℝ} {S : Set X} {α : ℝ}
    (hbdd : BddAbove ((fun x ↦ num x - α * den x) '' S))
    {x : X} (hx : x ∈ S) (hden : 0 < den x) (hlt : α < fractionalRatio num den x) :
    0 < dinkelbachValue num den S α := by
  have hbdd_neg : BddBelow (_root_.Optimization.dinkelbachObj (-num) den (-α) '' S) := by
    rw [image_dinkelbachObj_neg_eq]
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hB hy)⟩
  have hlt' : _root_.Optimization.dinkelbachObj (-num) den (-α) x < 0 :=
    (_root_.Optimization.dinkelbachObj_neg_iff hden).mpr (by simpa [neg_div] using neg_lt_neg hlt)
  rw [dinkelbachValue, neg_pos]
  exact (_root_.Optimization.dinkelbachVal_le_of_mem hbdd_neg hx).trans_lt hlt'

/-- **Antitonicity of the Dinkelbach value function**: when `S` is nonempty and `0 ≤ den x` for
all `x ∈ S`, `α₁ ≤ α₂` implies `dinkelbachValue num den S α₂ ≤ dinkelbachValue num den S α₁`. -/
theorem dinkelbachValue_antitone {num den : X → ℝ} {S : Set X} {α₁ α₂ : ℝ}
    (hS : S.Nonempty) (hden : ∀ x ∈ S, 0 ≤ den x)
    (hbdd₁ : BddAbove ((fun x ↦ num x - α₁ * den x) '' S))
    (hα : α₁ ≤ α₂) :
    dinkelbachValue num den S α₂ ≤ dinkelbachValue num den S α₁ := by
  have hbdd_neg : BddBelow (_root_.Optimization.dinkelbachObj (-num) den (-α₁) '' S) := by
    rw [image_dinkelbachObj_neg_eq]
    obtain ⟨B, hB⟩ := hbdd₁
    exact ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hB hy)⟩
  rw [dinkelbachValue, dinkelbachValue, neg_le_neg_iff]
  exact _root_.Optimization.dinkelbachVal_le_of_le hS hden hbdd_neg (neg_le_neg hα)

end Transform

/-! ### Section 2: Inner-Surrogate / Majorization-Minimization Dinkelbach Iteration -/

section SurrogateIteration

variable {X : Type*}

/-- **Nonnegativity of the Dinkelbach gap at each surrogate ascent step**: if `g k` minorizes
`dinkelbachGap num den (fractionalRatio num den (x k))` on `S`, touches it at `x k`, and
satisfies `g k (x k) ≤ g k (x (k + 1))`, then the resulting Dinkelbach gap at `x (k + 1)` is
nonnegative. -/
theorem dinkelbach_surrogate_step_nonneg {S : Set X} {num den : X → ℝ}
    (hden : ∀ y ∈ S, 0 < den y) {x : ℕ → X} (hx : ∀ k, x k ∈ S)
    {g : ℕ → X → ℝ}
    (hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (x k)) y)
    (htouch : ∀ k,
      g k (x k) = dinkelbachGap num den (fractionalRatio num den (x k)) (x k))
    (hstep : ∀ k, g k (x k) ≤ g k (x (k + 1))) (k : ℕ) :
    0 ≤ dinkelbachGap num den (fractionalRatio num den (x k)) (x (k + 1)) := by
  have hself : dinkelbachGap num den (fractionalRatio num den (x k)) (x k) = 0 :=
    dinkelbachGap_self (hden (x k) (hx k)).ne'
  calc
    0 = dinkelbachGap num den (fractionalRatio num den (x k)) (x k) := hself.symm
    _ = g k (x k) := (htouch k).symm
    _ ≤ g k (x (k + 1)) := hstep k
    _ ≤ dinkelbachGap num den (fractionalRatio num den (x k)) (x (k + 1)) :=
          hminor k (x (k + 1)) (hx (k + 1))

/-- **Monotonicity of inner-surrogate Dinkelbach iteration**: the sequence of objective ratios
`k ↦ fractionalRatio num den (x k)` is monotone nondecreasing. -/
theorem dinkelbach_surrogate_monotone {S : Set X} {num den : X → ℝ}
    (hden : ∀ y ∈ S, 0 < den y) {x : ℕ → X} (hx : ∀ k, x k ∈ S)
    {g : ℕ → X → ℝ}
    (hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (x k)) y)
    (htouch : ∀ k,
      g k (x k) = dinkelbachGap num den (fractionalRatio num den (x k)) (x k))
    (hstep : ∀ k, g k (x k) ≤ g k (x (k + 1))) :
    Monotone (fun k ↦ fractionalRatio num den (x k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  exact (dinkelbachGap_nonneg_iff_ratio_ge (hden (x (k + 1)) (hx (k + 1)))).mp
    (dinkelbach_surrogate_step_nonneg hden hx hminor htouch hstep k)

/-- **Strict improvement under strict surrogate ascent**: if `g k (x k) < g k (x (k + 1))`, then
the fractional objective strictly increases at step `k`. -/
theorem dinkelbach_surrogate_strict_of_lt {S : Set X} {num den : X → ℝ}
    (hden : ∀ y ∈ S, 0 < den y) {x : ℕ → X} (hx : ∀ k, x k ∈ S)
    {g : ℕ → X → ℝ}
    (hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (x k)) y)
    (htouch : ∀ k,
      g k (x k) = dinkelbachGap num den (fractionalRatio num den (x k)) (x k))
    {k : ℕ} (hlt : g k (x k) < g k (x (k + 1))) :
    fractionalRatio num den (x k) < fractionalRatio num den (x (k + 1)) := by
  have hself : dinkelbachGap num den (fractionalRatio num den (x k)) (x k) = 0 :=
    dinkelbachGap_self (hden (x k) (hx k)).ne'
  have hpos : 0 < dinkelbachGap num den (fractionalRatio num den (x k)) (x (k + 1)) := by
    calc
      0 = dinkelbachGap num den (fractionalRatio num den (x k)) (x k) := hself.symm
      _ = g k (x k) := (htouch k).symm
      _ < g k (x (k + 1)) := hlt
      _ ≤ dinkelbachGap num den (fractionalRatio num den (x k)) (x (k + 1)) :=
            hminor k (x (k + 1)) (hx (k + 1))
  exact (dinkelbachGap_pos_iff_ratio_gt (hden (x (k + 1)) (hx (k + 1)))).mp hpos

/-- **Convergence of bounded inner-surrogate Dinkelbach iteration**: whenever `U` upper-bounds
`fractionalRatio num den` across `S`, the iterate ratios converge to a limit `L ≤ U`. -/
theorem dinkelbach_surrogate_tendsto {S : Set X} {num den : X → ℝ}
    (hden : ∀ y ∈ S, 0 < den y) {x : ℕ → X} (hx : ∀ k, x k ∈ S)
    {g : ℕ → X → ℝ}
    (hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (x k)) y)
    (htouch : ∀ k,
      g k (x k) = dinkelbachGap num den (fractionalRatio num den (x k)) (x k))
    (hstep : ∀ k, g k (x k) ≤ g k (x (k + 1)))
    {U : ℝ} (hU : ∀ y ∈ S, fractionalRatio num den y ≤ U) :
    ∃ L ≤ U, Tendsto (fun k ↦ fractionalRatio num den (x k)) atTop (𝓝 L) := by
  have hmono := dinkelbach_surrogate_monotone hden hx hminor htouch hstep
  have hbdd : BddAbove (Set.range fun k ↦ fractionalRatio num den (x k)) :=
    ⟨U, Set.forall_mem_range.mpr fun k ↦ hU (x k) (hx k)⟩
  exact ⟨⨆ k, fractionalRatio num den (x k),
    ciSup_le fun k ↦ hU (x k) (hx k),
    tendsto_atTop_ciSup hmono hbdd⟩

/-- **Convergence of ratio-bounded inner-surrogate Dinkelbach iteration**: whenever
`fractionalRatio num den '' S` is bounded above, the iterate ratios converge to a finite limit. -/
theorem dinkelbach_surrogate_tendsto_of_bddAbove {S : Set X} {num den : X → ℝ}
    (hden : ∀ y ∈ S, 0 < den y) {x : ℕ → X} (hx : ∀ k, x k ∈ S)
    {g : ℕ → X → ℝ}
    (hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (x k)) y)
    (htouch : ∀ k,
      g k (x k) = dinkelbachGap num den (fractionalRatio num den (x k)) (x k))
    (hstep : ∀ k, g k (x k) ≤ g k (x (k + 1)))
    (hbdd : BddAbove (fractionalRatio num den '' S)) :
    ∃ L, Tendsto (fun k ↦ fractionalRatio num den (x k)) atTop (𝓝 L) := by
  obtain ⟨U, hU⟩ := hbdd
  obtain ⟨L, _, hL⟩ :=
    dinkelbach_surrogate_tendsto hden hx hminor htouch hstep (fun y hy ↦ hU ⟨y, hy, rfl⟩)
  exact ⟨L, hL⟩

/-- **Finite `ε`-termination of bounded inner-surrogate Dinkelbach iteration**: when the feasible
ratios are bounded above on `S`, for every `ε > 0` there exists `N` such that consecutive ratio
improvements are strictly below `ε` for all `k ≥ N`. -/
theorem dinkelbach_surrogate_finite_termination {S : Set X} {num den : X → ℝ}
    (hden : ∀ y ∈ S, 0 < den y) {x : ℕ → X} (hx : ∀ k, x k ∈ S)
    {g : ℕ → X → ℝ}
    (hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (x k)) y)
    (htouch : ∀ k,
      g k (x k) = dinkelbachGap num den (fractionalRatio num den (x k)) (x k))
    (hstep : ∀ k, g k (x k) ≤ g k (x (k + 1)))
    (hbdd : BddAbove (fractionalRatio num den '' S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N,
      fractionalRatio num den (x (k + 1)) - fractionalRatio num den (x k) < ε := by
  obtain ⟨L, hL⟩ := dinkelbach_surrogate_tendsto_of_bddAbove hden hx hminor htouch hstep hbdd
  have hshift : Tendsto (fun k ↦ fractionalRatio num den (x (k + 1))) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL
  have hdiff :
      Tendsto (fun k ↦ fractionalRatio num den (x (k + 1)) - fractionalRatio num den (x k))
        atTop (𝓝 0) := by
    simpa using hshift.sub hL
  rw [Metric.tendsto_atTop] at hdiff
  obtain ⟨N, hN⟩ := hdiff ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdist := hN k hk
  rw [Real.dist_eq, sub_zero] at hdist
  exact (le_abs_self _).trans_lt hdist

/-- **Finite `ε`-termination under an explicit ratio upper bound**: whenever `U` upper-bounds
`fractionalRatio num den` on `S`, consecutive ratio improvements fall below `ε > 0` eventually. -/
theorem dinkelbach_surrogate_finite_termination_of_le {S : Set X} {num den : X → ℝ}
    (hden : ∀ y ∈ S, 0 < den y) {x : ℕ → X} (hx : ∀ k, x k ∈ S)
    {g : ℕ → X → ℝ}
    (hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (x k)) y)
    (htouch : ∀ k,
      g k (x k) = dinkelbachGap num den (fractionalRatio num den (x k)) (x k))
    (hstep : ∀ k, g k (x k) ≤ g k (x (k + 1)))
    {U : ℝ} (hU : ∀ y ∈ S, fractionalRatio num den y ≤ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N,
      fractionalRatio num den (x (k + 1)) - fractionalRatio num den (x k) < ε :=
  dinkelbach_surrogate_finite_termination hden hx hminor htouch hstep
    ⟨U, Set.forall_mem_image.mpr hU⟩ hε

end SurrogateIteration

/-! ### Section 3: Reusable Convexity and Exponential/Trigonometric Surrogates -/

section SurrogateBounds

/-- **Weighted Young / AM-GM quadratic decoupler**: for `0 < δ₀` and `0 < γ₀`,
`δ * γ ≤ (1 / 2) * ((γ₀ / δ₀) * δ ^ 2 + (δ₀ / γ₀) * γ ^ 2)`. -/
theorem bilinear_le_half_weighted_sq {δ γ δ₀ γ₀ : ℝ} (hδ₀ : 0 < δ₀) (hγ₀ : 0 < γ₀) :
    δ * γ ≤ (1 / 2) * ((γ₀ / δ₀) * δ ^ 2 + (δ₀ / γ₀) * γ ^ 2) := by
  have hsq : 0 ≤ (γ₀ * δ - δ₀ * γ) ^ 2 / (2 * δ₀ * γ₀) := by positivity
  have hid :
      (1 / 2) * ((γ₀ / δ₀) * δ ^ 2 + (δ₀ / γ₀) * γ ^ 2) - δ * γ =
        (γ₀ * δ - δ₀ * γ) ^ 2 / (2 * δ₀ * γ₀) := by
    field_simp [hδ₀.ne', hγ₀.ne']
    ring
  linarith

/-- Exact tangency of the weighted quadratic decoupler at `(δ₀, γ₀)`. -/
theorem bilinear_eq_half_weighted_sq_self {δ₀ γ₀ : ℝ} (hδ₀ : 0 < δ₀) (hγ₀ : 0 < γ₀) :
    δ₀ * γ₀ = (1 / 2) * ((γ₀ / δ₀) * δ₀ ^ 2 + (δ₀ / γ₀) * γ₀ ^ 2) := by
  field_simp [hδ₀.ne', hγ₀.ne']
  ring

private lemma sq_convex_comb_le {x y u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (u * x + v * y) ^ 2 ≤ u * x ^ 2 + v * y ^ 2 := by
  have hdiff : u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2 = u * v * (x - y) ^ 2 := by
    calc
      u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2
          = u * (1 - u) * x ^ 2 + v * (1 - v) * y ^ 2 - 2 * u * v * x * y := by ring
      _ = u * v * x ^ 2 + v * u * y ^ 2 - 2 * u * v * x * y := by
            rw [show 1 - u = v by linarith, show 1 - v = u by linarith]
      _ = u * v * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ u * v * (x - y) ^ 2 := by positivity
  linarith

/-- Joint convexity of `(x, y) ↦ a * x ^ 2 + b * y ^ 2` on `ℝ × ℝ` whenever `0 ≤ a` and `0 ≤ b`. -/
theorem convexOn_weighted_sq_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ a * p.1 ^ 2 + b * p.2 ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ u v hu hv huv ↦ ?_⟩
  change a * (u * p.1 + v * q.1) ^ 2 + b * (u * p.2 + v * q.2) ^ 2 ≤
    u * (a * p.1 ^ 2 + b * p.2 ^ 2) + v * (a * q.1 ^ 2 + b * q.2 ^ 2)
  have h1 : a * (u * p.1 + v * q.1) ^ 2 ≤ a * (u * p.1 ^ 2 + v * q.1 ^ 2) :=
    mul_le_mul_of_nonneg_left (sq_convex_comb_le hu hv huv) ha
  have h2 : b * (u * p.2 + v * q.2) ^ 2 ≤ b * (u * p.2 ^ 2 + v * q.2 ^ 2) :=
    mul_le_mul_of_nonneg_left (sq_convex_comb_le hu hv huv) hb
  linarith

/-- **First-order convex tangent minorant for base-2 exponential**: for all `γ, γ₀ : ℝ`,
`(2 : ℝ) ^ γ₀ + (2 : ℝ) ^ γ₀ * (γ - γ₀) * Real.log 2 ≤ (2 : ℝ) ^ γ`. -/
theorem two_rpow_tangent_le (γ γ₀ : ℝ) :
    (2 : ℝ) ^ γ₀ + (2 : ℝ) ^ γ₀ * (γ - γ₀) * Real.log 2 ≤ (2 : ℝ) ^ γ := by
  have hexp : Real.log 2 * (γ - γ₀) + 1 ≤ Real.exp (Real.log 2 * (γ - γ₀)) :=
    Real.add_one_le_exp (Real.log 2 * (γ - γ₀))
  have hbase : 0 ≤ (2 : ℝ) ^ γ₀ := Real.rpow_nonneg (by norm_num) γ₀
  have hmul :
      (2 : ℝ) ^ γ₀ * (Real.log 2 * (γ - γ₀) + 1) ≤
        (2 : ℝ) ^ γ₀ * Real.exp (Real.log 2 * (γ - γ₀)) :=
    mul_le_mul_of_nonneg_left hexp hbase
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hrhs : (2 : ℝ) ^ γ₀ * Real.exp (Real.log 2 * (γ - γ₀)) = (2 : ℝ) ^ γ := by
    rw [Real.rpow_def_of_pos h2pos γ₀, ← Real.exp_add,
      show Real.log 2 * γ₀ + Real.log 2 * (γ - γ₀) = Real.log 2 * γ by ring,
      ← Real.rpow_def_of_pos h2pos γ]
  linarith

private lemma nonneg_of_second_deriv_nonneg {φ φ' φ'' : ℝ → ℝ}
    (h0 : φ 0 = 0) (h'0 : φ' 0 = 0)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (h'' : ∀ t, 0 ≤ φ'' t) (t : ℝ) : 0 ≤ φ t := by
  have hmono : Monotone φ' :=
    monotone_of_deriv_nonneg (fun s ↦ (hφ' s).differentiableAt) fun s ↦ by
      rw [(hφ' s).deriv]
      exact h'' s
  rcases le_total 0 t with ht | ht
  · rcases eq_or_lt_of_le ht with rfl | hlt
    · exact h0.ge
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
        (fun s _ ↦ (hφ s).continuousAt.continuousWithinAt) fun s _ ↦ hφ s
      rw [h0, sub_zero, sub_zero, eq_div_iff hlt.ne'] at hslope
      have hc_nonneg : 0 ≤ φ' c := h'0 ▸ hmono hc.1.le
      nlinarith
  · rcases eq_or_lt_of_le ht with rfl | hlt
    · exact h0.ge
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
        (fun s _ ↦ (hφ s).continuousAt.continuousWithinAt) fun s _ ↦ hφ s
      rw [h0, zero_sub, zero_sub, eq_div_iff (neg_ne_zero.mpr hlt.ne)] at hslope
      have hc_nonpos : φ' c ≤ 0 := h'0 ▸ hmono hc.2.le
      nlinarith

/-- **Quadratic Taylor lower bound for cosine**: for all `u, u₀ : ℝ`,
`Real.cos u₀ - Real.sin u₀ * (u - u₀) - (1 / 2) * (u - u₀) ^ 2 ≤ Real.cos u`. -/
theorem cos_quadratic_lower_bound (u u₀ : ℝ) :
    Real.cos u₀ - Real.sin u₀ * (u - u₀) - (1 / 2) * (u - u₀) ^ 2 ≤ Real.cos u := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos (u₀ + t) - Real.cos u₀ + Real.sin u₀ * t + (1 / 2) * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦ -Real.sin (u₀ + t) + Real.sin u₀ + t
  let φ'' : ℝ → ℝ := fun t ↦ 1 - Real.cos (u₀ + t)
  have h0 : φ 0 = 0 := by simp [φ]
  have h'0 : φ' 0 = 0 := by simp [φ']
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    convert ((((Real.hasDerivAt_cos (u₀ + t)).comp t ((hasDerivAt_id t).const_add u₀)).sub
      (hasDerivAt_const t (Real.cos u₀))).add
      ((hasDerivAt_id t).const_mul (Real.sin u₀))).add
      (((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ)) using 1
    · ext s
      simp [φ]
    · dsimp only [φ']
      norm_num
      ring
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    convert (((Real.hasDerivAt_sin (u₀ + t)).comp t ((hasDerivAt_id t).const_add u₀)).neg.add
      (hasDerivAt_const t (Real.sin u₀))).add (hasDerivAt_id t) using 1
    · ext s
      simp [φ']
    · dsimp only [φ'']
      ring
  have h'' : ∀ t, 0 ≤ φ'' t := fun t ↦ sub_nonneg.mpr (Real.cos_le_one (u₀ + t))
  have hnonneg := nonneg_of_second_deriv_nonneg h0 h'0 hφ hφ' h'' (u - u₀)
  dsimp only [φ] at hnonneg
  rw [add_sub_cancel] at hnonneg
  linarith

/-- **Quadratic Taylor upper bound for cosine**: for all `u, u₀ : ℝ`,
`Real.cos u ≤ Real.cos u₀ - Real.sin u₀ * (u - u₀) + (1 / 2) * (u - u₀) ^ 2`. -/
theorem cos_quadratic_upper_bound (u u₀ : ℝ) :
    Real.cos u ≤ Real.cos u₀ - Real.sin u₀ * (u - u₀) + (1 / 2) * (u - u₀) ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos u₀ - Real.sin u₀ * t + (1 / 2) * t ^ 2 - Real.cos (u₀ + t)
  let φ' : ℝ → ℝ := fun t ↦ -Real.sin u₀ + t + Real.sin (u₀ + t)
  let φ'' : ℝ → ℝ := fun t ↦ 1 + Real.cos (u₀ + t)
  have h0 : φ 0 = 0 := by simp [φ]
  have h'0 : φ' 0 = 0 := by simp [φ']
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    convert (((hasDerivAt_const t (Real.cos u₀)).sub
      ((hasDerivAt_id t).const_mul (Real.sin u₀))).add
      (((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ))).sub
      ((Real.hasDerivAt_cos (u₀ + t)).comp t ((hasDerivAt_id t).const_add u₀)) using 1
    · ext s
      simp [φ]
    · dsimp only [φ']
      norm_num
      ring
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    convert ((hasDerivAt_const t (-Real.sin u₀)).add (hasDerivAt_id t)).add
      ((Real.hasDerivAt_sin (u₀ + t)).comp t ((hasDerivAt_id t).const_add u₀)) using 1
    · ext s
      simp [φ']
    · dsimp only [φ'']
      ring
  have h'' : ∀ t, 0 ≤ φ'' t := fun t ↦ by linarith [Real.neg_one_le_cos (u₀ + t)]
  have hnonneg := nonneg_of_second_deriv_nonneg h0 h'0 hφ hφ' h'' (u - u₀)
  dsimp only [φ] at hnonneg
  rw [add_sub_cancel] at hnonneg
  linarith

end SurrogateBounds

/-! ### Section 4: Concrete Domain Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma witness_gap_factor (y : ℝ) :
    (y + 1) - ((Real.sqrt 2 + 1) / 2) * (y ^ 2 + 1) =
      -((Real.sqrt 2 + 1) / 2) * (y - (Real.sqrt 2 - 1)) ^ 2 := by
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsqrt_sq]
  ring

private noncomputable def witnessIter : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 / (2 * fractionalRatio (fun x : ℝ ↦ x + 1) (fun x : ℝ ↦ x ^ 2 + 1) (witnessIter k))

private lemma witnessIter_bounds (k : ℕ) :
    witnessIter k ∈ Set.Icc (0 : ℝ) 2 ∧
      1 ≤ fractionalRatio (fun x : ℝ ↦ x + 1) (fun x : ℝ ↦ x ^ 2 + 1) (witnessIter k) ∧
      fractionalRatio (fun x : ℝ ↦ x + 1) (fun x : ℝ ↦ x ^ 2 + 1) (witnessIter k) ≤
        (Real.sqrt 2 + 1) / 2 := by
  let num : ℝ → ℝ := fun x ↦ x + 1
  let den : ℝ → ℝ := fun x ↦ x ^ 2 + 1
  have hupper : ∀ y : ℝ, fractionalRatio num den y ≤ (Real.sqrt 2 + 1) / 2 := by
    intro y
    have hden_pos : 0 < den y := by positivity
    rw [← dinkelbachGap_le_zero_iff_ratio_le hden_pos, dinkelbachGap_def]
    dsimp only [num, den]
    rw [witness_gap_factor y]
    have hcoef : 0 < (Real.sqrt 2 + 1) / 2 := by positivity
    nlinarith [sq_nonneg (y - (Real.sqrt 2 - 1))]
  induction k with
  | zero =>
    have h0 : witnessIter 0 = 0 := rfl
    have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
    refine ⟨h0 ▸ hmem, ?_, hupper _⟩
    simp [witnessIter]
  | succ k ih =>
    rcases ih with ⟨_, hq_ge, _⟩
    have hq_pos : 0 < fractionalRatio num den (witnessIter k) := by linarith
    have hx_mem : witnessIter (k + 1) ∈ Set.Icc (0 : ℝ) 2 := by
      change 1 / (2 * fractionalRatio num den (witnessIter k)) ∈ Set.Icc (0 : ℝ) 2
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine ⟨hx_mem, ?_, hupper _⟩
    have hden_pos : 0 < den (witnessIter (k + 1)) := by positivity
    rw [← dinkelbachGap_nonneg_iff_ratio_ge hden_pos, dinkelbachGap_def]
    change (1 / (2 * fractionalRatio num den (witnessIter k)) + 1) -
      1 * ((1 / (2 * fractionalRatio num den (witnessIter k))) ^ 2 + 1) ≥ 0
    have hle_one : 1 / (2 * fractionalRatio num den (witnessIter k)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hpos_x : 0 < 1 / (2 * fractionalRatio num den (witnessIter k)) := by positivity
    nlinarith

/-- **Concrete rational fractional maximization witness**: maximizing `(x + 1) / (x ^ 2 + 1)` over
`S = Set.Icc (0 : ℝ) 2` attains its global maximum `(Real.sqrt 2 + 1) / 2` at
`xStar = Real.sqrt 2 - 1`, where `dinkelbachValue` vanishes. -/
private theorem rational_fractional_max_witness :
    let S : Set ℝ := Set.Icc 0 2
    let num : ℝ → ℝ := fun x ↦ x + 1
    let den : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let xStar : ℝ := Real.sqrt 2 - 1
    xStar ∈ S ∧
      (∀ x ∈ S, 0 < den x) ∧
      fractionalRatio num den xStar = (Real.sqrt 2 + 1) / 2 ∧
      IsMaxOn (dinkelbachGap num den ((Real.sqrt 2 + 1) / 2)) S xStar ∧
      IsMaxOn (fractionalRatio num den) S xStar ∧
      dinkelbachValue num den S ((Real.sqrt 2 + 1) / 2) = 0 := by
  intro S num den xStar
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hxStar_mem : xStar ∈ S := ⟨by linarith, by linarith⟩
  have hden_pos : ∀ x ∈ S, 0 < den x := fun x _ ↦ by positivity
  have hid : ∀ x : ℝ,
      dinkelbachGap num den ((Real.sqrt 2 + 1) / 2) x =
        -((Real.sqrt 2 + 1) / 2) * (x - xStar) ^ 2 :=
    fun x ↦ witness_gap_factor x
  have hself : dinkelbachGap num den ((Real.sqrt 2 + 1) / 2) xStar = 0 := by
    rw [hid xStar, sub_self, sq, mul_zero, mul_zero]
  have hratio : fractionalRatio num den xStar = (Real.sqrt 2 + 1) / 2 :=
    (dinkelbachGap_eq_zero_iff_ratio_eq (hden_pos xStar hxStar_mem)).mp hself
  have hmax_gap : IsMaxOn (dinkelbachGap num den ((Real.sqrt 2 + 1) / 2)) S xStar := by
    intro x _
    change dinkelbachGap num den ((Real.sqrt 2 + 1) / 2) x ≤
      dinkelbachGap num den ((Real.sqrt 2 + 1) / 2) xStar
    rw [hid x, hself]
    have hcoef : 0 < (Real.sqrt 2 + 1) / 2 := by positivity
    nlinarith [sq_nonneg (x - xStar)]
  have hmax_ratio : IsMaxOn (fractionalRatio num den) S xStar := by
    rw [isMaxOn_fractionalRatio_iff_dinkelbachGap hxStar_mem hden_pos, hratio]
    exact hmax_gap
  have hval : dinkelbachValue num den S ((Real.sqrt 2 + 1) / 2) = 0 := by
    rw [← hratio]
    exact dinkelbachValue_eq_zero_of_isMaxOn hxStar_mem hden_pos hmax_ratio
  exact ⟨hxStar_mem, hden_pos, hratio, hmax_gap, hmax_ratio, hval⟩

/-- **Concrete Dinkelbach surrogate iteration witness**: on `S = Set.Icc (0 : ℝ) 2` for
`(x + 1) / (x ^ 2 + 1)`, there exists a feasible sequence `x : ℕ → ℝ` (namely the exact Dinkelbach
recursion starting at `x 0 = 0`) whose ratio sequence is monotone nondecreasing, strictly increases
from `1` to `6 / 5` on the first step, and converges to a limit `L ≤ (Real.sqrt 2 + 1) / 2`. -/
private theorem rational_fractional_surrogate_witness :
    let S : Set ℝ := Set.Icc 0 2
    let num : ℝ → ℝ := fun x ↦ x + 1
    let den : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    ∃ x : ℕ → ℝ,
      (∀ k, x k ∈ S) ∧
      Monotone (fun k ↦ fractionalRatio num den (x k)) ∧
      fractionalRatio num den (x 0) < fractionalRatio num den (x 1) ∧
      ∃ L ≤ (Real.sqrt 2 + 1) / 2,
        Tendsto (fun k ↦ fractionalRatio num den (x k)) atTop (𝓝 L) := by
  intro S num den
  let g : ℕ → ℝ → ℝ := fun k y ↦ dinkelbachGap num den (fractionalRatio num den (witnessIter k)) y
  have hden : ∀ y ∈ S, 0 < den y := fun y _ ↦ by positivity
  have hx : ∀ k, witnessIter k ∈ S := fun k ↦ (witnessIter_bounds k).1
  have hminor : ∀ k, ∀ y ∈ S,
      g k y ≤ dinkelbachGap num den (fractionalRatio num den (witnessIter k)) y :=
    fun _ _ _ ↦ le_rfl
  have htouch : ∀ k,
      g k (witnessIter k) =
        dinkelbachGap num den (fractionalRatio num den (witnessIter k)) (witnessIter k) :=
    fun _ ↦ rfl
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hstep : ∀ k, g k (witnessIter k) ≤ g k (witnessIter (k + 1)) := by
    intro k
    have hself : g k (witnessIter k) = 0 :=
      dinkelbachGap_self (hden (witnessIter k) (hx k)).ne'
    rw [hself]
    set q := fractionalRatio num den (witnessIter k)
    have hq_ge : 1 ≤ q := (witnessIter_bounds k).2.1
    have hq_le : q ≤ (Real.sqrt 2 + 1) / 2 := (witnessIter_bounds k).2.2
    have hq_pos : 0 < q := by linarith
    have hquad : (2 * q - 1) ^ 2 ≤ 2 := by
      have hlo : -Real.sqrt 2 ≤ 2 * q - 1 := by
        have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        linarith
      have hhi : 2 * q - 1 ≤ Real.sqrt 2 := by linarith
      have habs : |2 * q - 1| ≤ Real.sqrt 2 := abs_le.mpr ⟨hlo, hhi⟩
      calc
        (2 * q - 1) ^ 2 = |2 * q - 1| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt 2 ^ 2 := by gcongr
        _ = 2 := hsqrt_sq
    have hgap_eq : g k (witnessIter (k + 1)) = (2 - (2 * q - 1) ^ 2) / (4 * q) := by
      dsimp only [g, dinkelbachGap, num, den]
      change (1 / (2 * q) + 1) - q * ((1 / (2 * q)) ^ 2 + 1) = (2 - (2 * q - 1) ^ 2) / (4 * q)
      field_simp [hq_pos.ne']
      ring
    rw [hgap_eq]
    exact div_nonneg (sub_nonneg.mpr hquad) (by positivity)
  have hmono := dinkelbach_surrogate_monotone hden hx hminor htouch hstep
  have hlt01 :
      fractionalRatio num den (witnessIter 0) < fractionalRatio num den (witnessIter 1) := by
    have h0 : fractionalRatio num den (witnessIter 0) = 1 := by
      simp only [fractionalRatio_apply, witnessIter]
      dsimp only [num, den]
      norm_num
    have h1 : fractionalRatio num den (witnessIter 1) = 6 / 5 := by
      simp only [fractionalRatio_apply, witnessIter]
      dsimp only [num, den]
      norm_num
    linarith
  have hupper : ∀ y ∈ S, fractionalRatio num den y ≤ (Real.sqrt 2 + 1) / 2 := by
    intro y hy
    rw [← dinkelbachGap_le_zero_iff_ratio_le (hden y hy), dinkelbachGap_def]
    dsimp only [num, den]
    rw [witness_gap_factor y]
    have hcoef : 0 < (Real.sqrt 2 + 1) / 2 := by positivity
    nlinarith [sq_nonneg (y - (Real.sqrt 2 - 1))]
  have htend := dinkelbach_surrogate_tendsto hden hx hminor htouch hstep hupper
  exact ⟨witnessIter, hx, hmono, hlt01, htend⟩

/-- **Sharpness counterexample (negative denominator)**: positivity of `den x` is essential for
`dinkelbachGap_nonneg_iff_ratio_ge`; for `num ≡ 1`, `den ≡ -1`, and `α = 0`, the gap is
`1 ≥ 0` whereas the fractional ratio is `-1 < 0`. -/
theorem dinkelbachGap_nonneg_iff_sharpness_neg_den :
    ∃ (num den : ℝ → ℝ) (α x : ℝ),
      den x < 0 ∧
      0 ≤ dinkelbachGap num den α x ∧
      ¬ (α ≤ fractionalRatio num den x) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ -1, 0, 0, by norm_num, ?_, ?_⟩
  · simp
  · simp

/-- **Sharpness counterexample (zero denominator)**: positivity of `den x` is also needed to
exclude `den x = 0`; for `num ≡ -1`, `den ≡ 0`, and `α = 0`, `0 ≤ fractionalRatio num den x`
(by real division totalization) while `dinkelbachGap num den 0 x = -1 < 0`. -/
theorem dinkelbachGap_nonneg_iff_sharpness_zero_den :
    ∃ (num den : ℝ → ℝ) (α x : ℝ),
      den x = 0 ∧
      α ≤ fractionalRatio num den x ∧
      ¬ (0 ≤ dinkelbachGap num den α x) := by
  refine ⟨fun _ ↦ -1, fun _ ↦ 0, 0, 0, rfl, ?_, ?_⟩
  · simp
  · simp

end Witnesses

end PaperLib.Optimization.Dinkelbach
