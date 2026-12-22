/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Transformed-$\ell_1$ and Complementary Transformed-$\ell_1$ Sparsity Regularizers

This module develops the scalar Transformed-$\ell_1$ ($\mathrm{TL}_1$) penalty, the scalar
Complementary Transformed-$\ell_1$ ($\mathrm{CTL}_1$) penalty, and the blockwise
$\mathrm{CTL}_1$ regularizer on finite products of seminormed spaces:

1. **Scalar $\mathrm{TL}_1$ penalty (`PaperLib.Real.transformedL1`)**:
   $\rho_a(x) = |x| / (a + |x|)$ for shape parameter $a \ge 0$, with range $[0, 1)$, symmetry,
   monotonicity in $|x|$, and right-hand limit $\rho_a(x) \to \mathbf{1}_{x \ne 0}$ as
   $a \to 0^+$.
2. **Scalar $\mathrm{CTL}_1$ penalty (`PaperLib.Real.compTransformedL1`)**:
   $1 - |x| / (a + |x|) = a / (a + |x|)$, with positivity, unit maximum at $0$, monotonicity in
   $|x|$ and $a$, $O(a / |x|)$ tail decay as $|x| \to \infty$, right-hand limit $\mathbf{1}_{x = 0}$
   as $a \to 0^+$, derivative $-a / (a + x)^2$ on $(0, \infty)$, strict convexity on $[0, \infty)$,
   and explicit refutation of all three norm axioms (`PaperLib.Real.compTransformedL1_not_norm`).
3. **Blockwise $\mathrm{CTL}_1$ regularizer (`PaperLib.Optimization.blockCompTransformedL1`)**:
   $\sum_{i} \mathrm{CTL}_1(a, \|w_i\|)$ across finitely many seminormed blocks, with range bounds
   $[0, |\iota|]$, exact zero-block counting lower bounds, uniform active-block upper bounds, the
   active-block collapse inequality
   (`PaperLib.Optimization.blockCompTransformedL1_lt_of_active_blocks`), and the $a \to 0^+$
   zero-block counting limit.

## Main declarations

* **Scalar $\mathrm{TL}_1$**: `PaperLib.Real.transformedL1`, `PaperLib.Real.transformedL1_def`,
  `PaperLib.Real.transformedL1_zero`, `PaperLib.Real.transformedL1_neg`,
  `PaperLib.Real.transformedL1_nonneg`, `PaperLib.Real.transformedL1_pos`,
  `PaperLib.Real.transformedL1_lt_one`, `PaperLib.Real.transformedL1_le_one`,
  `PaperLib.Real.transformedL1_lt_of_abs_lt`, `PaperLib.Real.transformedL1_le_of_abs_le`,
  `PaperLib.Real.tendsto_transformedL1_zero_right`.
* **Scalar $\mathrm{CTL}_1$**: `PaperLib.Real.compTransformedL1`,
  `PaperLib.Real.compTransformedL1_def`,
  `PaperLib.Real.compTransformedL1_eq_one_sub_transformedL1`,
  `PaperLib.Real.transformedL1_add_compTransformedL1`,
  `PaperLib.Real.compTransformedL1_eq_div`, `PaperLib.Real.compTransformedL1_neg`,
  `PaperLib.Real.compTransformedL1_zero`, `PaperLib.Real.compTransformedL1_pos`,
  `PaperLib.Real.compTransformedL1_nonneg`, `PaperLib.Real.compTransformedL1_le_one`,
  `PaperLib.Real.compTransformedL1_eq_one_iff`, `PaperLib.Real.compTransformedL1_self`,
  `PaperLib.Real.compTransformedL1_lt_of_abs_lt`, `PaperLib.Real.compTransformedL1_le_of_abs_le`,
  `PaperLib.Real.compTransformedL1_lt_of_lt_param`,
  `PaperLib.Real.compTransformedL1_le_of_le_param`,
  `PaperLib.Real.compTransformedL1_le_div_abs`, `PaperLib.Real.tendsto_compTransformedL1_atTop`,
  `PaperLib.Real.tendsto_compTransformedL1_atBot`,
  `PaperLib.Real.tendsto_compTransformedL1_zero_right`,
  `PaperLib.Real.hasDerivAt_compTransformedL1_of_pos`,
  `PaperLib.Real.hasDerivAt_transformedL1_of_pos`,
  `PaperLib.Real.strictConvexOn_compTransformedL1_Ici`,
  `PaperLib.Real.strictConcaveOn_transformedL1_Ici`, `PaperLib.Real.compTransformedL1_not_norm`.
* **Blockwise $\mathrm{CTL}_1$**: `PaperLib.Optimization.blockCompTransformedL1`,
  `PaperLib.Optimization.blockCompTransformedL1_def`,
  `PaperLib.Optimization.blockCompTransformedL1_eq_sum_div`,
  `PaperLib.Optimization.blockCompTransformedL1_neg`,
  `PaperLib.Optimization.blockCompTransformedL1_nonneg`,
  `PaperLib.Optimization.blockCompTransformedL1_le_card`,
  `PaperLib.Optimization.blockCompTransformedL1_le_of_le_param`,
  `PaperLib.Optimization.card_zero_blocks_le_blockCompTransformedL1`,
  `PaperLib.Optimization.one_le_blockCompTransformedL1_of_exists_zero`,
  `PaperLib.Optimization.blockCompTransformedL1_le_of_forall_le_norm`,
  `PaperLib.Optimization.blockCompTransformedL1_lt_of_active_blocks`,
  `PaperLib.Optimization.tendsto_blockCompTransformedL1_zero_right`.

## References

* S. Zhang and J. Xin, *Minimization of transformed L1 penalty: theory, difference of convex
  function algorithm, and robust application in compressed sensing*, Mathematical Programming 169
  (2018), 307–336, DOI `10.1007/s10107-018-1236-x`.
* S. Zhang and J. Xin, *Minimization of transformed l1 penalty: Closed form representation and
  iterative thresholding algorithms*, Communications in Mathematical Sciences 15 (2017), 511–537,
  DOI `10.4310/cms.2017.v15.n2.a9`.
* J. Lv and Y. Fan, *A unified approach to model selection and sparse recovery using regularized
  least squares*, The Annals of Statistics 37 (2009), 3498–3528, DOI `10.1214/09-aos683`.
* E. J. Candès, M. B. Wakin, and S. P. Boyd, *Enhancing Sparsity by Reweighted $\ell_1$
  Minimization*, Journal of Fourier Analysis and Applications 14 (2008), 877–905,
  DOI `10.1007/s00041-008-9045-x`.
* Zhijian Li, Jack Xin, *Channel Pruning In Quantization-aware Training: An Adaptive
  Projection-gradient Descent-shrinkage-splitting Method*, arXiv:2204.04375 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Real

/-! ### Scalar Transformed-$\ell_1$ penalty -/

/-- Unnormalized scalar Transformed-$\ell_1$ ($\mathrm{TL}_1$) sparsity penalty
`x ↦ |x| / (a + |x|)` with shape parameter `a : ℝ`. -/
noncomputable def transformedL1 (a x : ℝ) : ℝ := |x| / (a + |x|)

/-- Defining formula for `PaperLib.Real.transformedL1`. -/
lemma transformedL1_def (a x : ℝ) : transformedL1 a x = |x| / (a + |x|) := by rfl

/-- The scalar $\mathrm{TL}_1$ penalty vanishes at `0`. -/
@[simp, grind =]
lemma transformedL1_zero (a : ℝ) : transformedL1 a 0 = 0 := by
  simp [transformedL1]

/-- The scalar $\mathrm{TL}_1$ penalty is even. -/
@[simp, grind =]
lemma transformedL1_neg (a x : ℝ) : transformedL1 a (-x) = transformedL1 a x := by
  simp [transformedL1]

/-- Nonnegativity of `PaperLib.Real.transformedL1` for `0 ≤ a`. -/
theorem transformedL1_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ transformedL1 a x := by
  rw [transformedL1_def]
  exact div_nonneg (abs_nonneg x) (add_nonneg ha (abs_nonneg x))

/-- Strict positivity of `PaperLib.Real.transformedL1` for `0 ≤ a` and `x ≠ 0`. -/
theorem transformedL1_pos {a x : ℝ} (ha : 0 ≤ a) (hx : x ≠ 0) : 0 < transformedL1 a x := by
  rw [transformedL1_def]
  have habs : 0 < |x| := abs_pos.mpr hx
  exact div_pos habs (add_pos_of_nonneg_of_pos ha habs)

/-- Strict upper bound `PaperLib.Real.transformedL1 a x < 1` for `0 < a`. -/
theorem transformedL1_lt_one {a : ℝ} (ha : 0 < a) (x : ℝ) : transformedL1 a x < 1 := by
  rw [transformedL1_def, div_lt_one (add_pos_of_pos_of_nonneg ha (abs_nonneg x))]
  linarith

/-- Upper bound `PaperLib.Real.transformedL1 a x ≤ 1` for `0 ≤ a`. -/
theorem transformedL1_le_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : transformedL1 a x ≤ 1 := by
  rw [transformedL1_def]
  rcases eq_or_lt_of_le (add_nonneg ha (abs_nonneg x)) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    linarith

/-- Strict monotonicity of `PaperLib.Real.transformedL1 a` in `|x|` for `0 < a`. -/
theorem transformedL1_lt_of_abs_lt {a x y : ℝ} (ha : 0 < a) (hxy : |x| < |y|) :
    transformedL1 a x < transformedL1 a y := by
  rw [transformedL1_def, transformedL1_def]
  have h1 : 0 < a + |x| := add_pos_of_pos_of_nonneg ha (abs_nonneg x)
  have h2 : 0 < a + |y| := add_pos_of_pos_of_nonneg ha (abs_nonneg y)
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Monotonicity of `PaperLib.Real.transformedL1 a` in `|x|` for `0 ≤ a`. -/
theorem transformedL1_le_of_abs_le {a x y : ℝ} (ha : 0 ≤ a) (hxy : |x| ≤ |y|) :
    transformedL1 a x ≤ transformedL1 a y := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [transformedL1_def, zero_add]
    rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hx_pos
    · rw [← hx0, zero_div]
      exact div_nonneg (abs_nonneg y) (abs_nonneg y)
    · have hy_pos : 0 < |y| := lt_of_lt_of_le hx_pos hxy
      rw [div_self hx_pos.ne', div_self hy_pos.ne']
  · rcases hxy.eq_or_lt with h_eq | h_lt
    · simp [transformedL1_def, h_eq]
    · exact (transformedL1_lt_of_abs_lt ha_pos h_lt).le

/-- As `a → 0⁺`, `PaperLib.Real.transformedL1 a x` converges to the $\ell_0$ indicator
`if x = 0 then 0 else 1`. -/
theorem tendsto_transformedL1_zero_right (x : ℝ) :
    Filter.Tendsto (fun a ↦ transformedL1 a x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if x = 0 then 0 else 1)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [transformedL1_zero, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [hx, ↓reduceIte, transformedL1_def]
    have hne : (0 : ℝ) + |x| ≠ 0 := by simpa using abs_ne_zero.mpr hx
    have hcont : Filter.Tendsto (fun a : ℝ ↦ |x| / (a + |x|)) (nhds 0)
        (nhds (|x| / (0 + |x|))) :=
      tendsto_const_nhds.div (tendsto_id.add tendsto_const_nhds) hne
    have hval : |x| / ((0 : ℝ) + |x|) = 1 := by
      rw [zero_add, div_self (abs_ne_zero.mpr hx)]
    rw [hval] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds

/-! ### Scalar Complementary Transformed-$\ell_1$ penalty -/

/-- Scalar Complementary Transformed-$\ell_1$ ($\mathrm{CTL}_1$) regularizer
`x ↦ 1 - |x| / (a + |x|)` with shape parameter `a : ℝ`. -/
noncomputable def compTransformedL1 (a x : ℝ) : ℝ := 1 - |x| / (a + |x|)

/-- Defining formula for `PaperLib.Real.compTransformedL1`. -/
lemma compTransformedL1_def (a x : ℝ) :
    compTransformedL1 a x = 1 - |x| / (a + |x|) := by rfl

/-- Relation between `PaperLib.Real.compTransformedL1` and `PaperLib.Real.transformedL1`. -/
theorem compTransformedL1_eq_one_sub_transformedL1 (a x : ℝ) :
    compTransformedL1 a x = 1 - transformedL1 a x := by rfl

/-- Partition of unity between `PaperLib.Real.transformedL1` and
`PaperLib.Real.compTransformedL1`. -/
theorem transformedL1_add_compTransformedL1 (a x : ℝ) :
    transformedL1 a x + compTransformedL1 a x = 1 := by
  rw [transformedL1_def, compTransformedL1_def]
  ring

/-- Rational quotient form `compTransformedL1 a x = a / (a + |x|)` when `a + |x| ≠ 0`. -/
theorem compTransformedL1_eq_div {a x : ℝ} (h : a + |x| ≠ 0) :
    compTransformedL1 a x = a / (a + |x|) := by
  rw [compTransformedL1_def, one_sub_div h, add_sub_cancel_right]

/-- The scalar $\mathrm{CTL}_1$ penalty is even. -/
@[simp, grind =]
lemma compTransformedL1_neg (a x : ℝ) :
    compTransformedL1 a (-x) = compTransformedL1 a x := by
  simp [compTransformedL1]

/-- The scalar $\mathrm{CTL}_1$ penalty equals `1` at `0`. -/
@[simp, grind =]
lemma compTransformedL1_zero (a : ℝ) : compTransformedL1 a 0 = 1 := by
  simp [compTransformedL1]

/-- Strict positivity of `PaperLib.Real.compTransformedL1` for `0 < a`. -/
theorem compTransformedL1_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < compTransformedL1 a x := by
  have hden : 0 < a + |x| := add_pos_of_pos_of_nonneg ha (abs_nonneg x)
  rw [compTransformedL1_eq_div hden.ne']
  exact div_pos ha hden

/-- Nonnegativity of `PaperLib.Real.compTransformedL1` for `0 ≤ a`. -/
theorem compTransformedL1_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ compTransformedL1 a x := by
  rw [compTransformedL1_eq_one_sub_transformedL1, sub_nonneg]
  exact transformedL1_le_one ha x

/-- Unit upper bound `PaperLib.Real.compTransformedL1 a x ≤ 1` for `0 ≤ a`. -/
theorem compTransformedL1_le_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    compTransformedL1 a x ≤ 1 := by
  rw [compTransformedL1_eq_one_sub_transformedL1]
  exact sub_le_self 1 (transformedL1_nonneg ha x)

/-- Characterization of the unit maximum `PaperLib.Real.compTransformedL1 a x = 1` for `0 < a`. -/
theorem compTransformedL1_eq_one_iff {a : ℝ} (ha : 0 < a) (x : ℝ) :
    compTransformedL1 a x = 1 ↔ x = 0 := by
  have hden : a + |x| ≠ 0 := (add_pos_of_pos_of_nonneg ha (abs_nonneg x)).ne'
  rw [compTransformedL1_def, sub_eq_self, div_eq_zero_iff]
  simp [hden]

/-- Half-value identity `PaperLib.Real.compTransformedL1 a a = 1 / 2` for `0 < a`. -/
theorem compTransformedL1_self {a : ℝ} (ha : 0 < a) :
    compTransformedL1 a a = 1 / 2 := by
  have hden : a + |a| ≠ 0 := by positivity
  rw [compTransformedL1_eq_div hden, abs_of_pos ha]
  field_simp
  ring

/-- Strict antitonicity of `PaperLib.Real.compTransformedL1 a` in `|x|` for `0 < a`. -/
theorem compTransformedL1_lt_of_abs_lt {a x y : ℝ} (ha : 0 < a) (hxy : |x| < |y|) :
    compTransformedL1 a y < compTransformedL1 a x := by
  rw [compTransformedL1_eq_one_sub_transformedL1, compTransformedL1_eq_one_sub_transformedL1]
  linarith [transformedL1_lt_of_abs_lt ha hxy]

/-- Antitonicity of `PaperLib.Real.compTransformedL1 a` in `|x|` for `0 ≤ a`. -/
theorem compTransformedL1_le_of_abs_le {a x y : ℝ} (ha : 0 ≤ a) (hxy : |x| ≤ |y|) :
    compTransformedL1 a y ≤ compTransformedL1 a x := by
  rw [compTransformedL1_eq_one_sub_transformedL1, compTransformedL1_eq_one_sub_transformedL1]
  linarith [transformedL1_le_of_abs_le ha hxy]

/-- Strict monotonicity of `PaperLib.Real.compTransformedL1` in the parameter `a` for `x ≠ 0`. -/
theorem compTransformedL1_lt_of_lt_param {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hx : x ≠ 0) : compTransformedL1 a₁ x < compTransformedL1 a₂ x := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have h1 : 0 < a₁ + |x| := add_pos ha₁ habs
  have h2 : a₁ + |x| < a₂ + |x| := by linarith
  rw [compTransformedL1_def, compTransformedL1_def]
  have hdiv : |x| / (a₂ + |x|) < |x| / (a₁ + |x|) :=
    div_lt_div_of_pos_left habs h1 h2
  linarith

/-- Monotonicity of `PaperLib.Real.compTransformedL1` in the parameter `a` for
`0 ≤ a₁ ≤ a₂`. -/
theorem compTransformedL1_le_of_le_param {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (x : ℝ) :
    compTransformedL1 a₁ x ≤ compTransformedL1 a₂ x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have habs : 0 < |x| := abs_pos.mpr hx
    have h1 : 0 < a₁ + |x| := add_pos_of_nonneg_of_pos ha₁ habs
    have h2 : a₁ + |x| ≤ a₂ + |x| := by linarith
    rw [compTransformedL1_def, compTransformedL1_def]
    have hdiv : |x| / (a₂ + |x|) ≤ |x| / (a₁ + |x|) :=
      div_le_div_of_nonneg_left habs.le h1 h2
    linarith

/-- Tail decay bound `PaperLib.Real.compTransformedL1 a x ≤ a / |x|` for `0 ≤ a` and `x ≠ 0`. -/
theorem compTransformedL1_le_div_abs {a x : ℝ} (ha : 0 ≤ a) (hx : x ≠ 0) :
    compTransformedL1 a x ≤ a / |x| := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hden : 0 < a + |x| := add_pos_of_nonneg_of_pos ha habs
  rw [compTransformedL1_eq_div hden.ne']
  exact div_le_div_of_nonneg_left ha habs (le_add_of_nonneg_left ha)

/-- Asymptotic decay `PaperLib.Real.compTransformedL1 a x → 0` as `x → +∞`. -/
theorem tendsto_compTransformedL1_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (compTransformedL1 a) Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ a / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
  · exact Eventually.of_forall fun x ↦ compTransformedL1_nonneg ha.le x
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    calc compTransformedL1 a x
        ≤ a / |x| := compTransformedL1_le_div_abs ha.le hx.ne'
      _ = a / x := by rw [abs_of_pos hx]

/-- Asymptotic decay `PaperLib.Real.compTransformedL1 a x → 0` as `x → -∞`. -/
theorem tendsto_compTransformedL1_atBot {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (compTransformedL1 a) Filter.atBot (nhds 0) := by
  have hcomp : (compTransformedL1 a ∘ Neg.neg) = compTransformedL1 a := by
    ext x
    exact compTransformedL1_neg a x
  rw [← hcomp]
  exact (tendsto_compTransformedL1_atTop ha).comp tendsto_neg_atBot_atTop

/-- As `a → 0⁺`, `PaperLib.Real.compTransformedL1 a x` converges to the zero-indicator
`if x = 0 then 1 else 0`. -/
theorem tendsto_compTransformedL1_zero_right (x : ℝ) :
    Filter.Tendsto (fun a ↦ compTransformedL1 a x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if x = 0 then 1 else 0)) := by
  have hsub : Filter.Tendsto (fun a ↦ 1 - transformedL1 a x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - if x = 0 then 0 else 1)) :=
    tendsto_const_nhds.sub (tendsto_transformedL1_zero_right x)
  have hlim : (1 : ℝ) - (if x = 0 then 0 else 1) = if x = 0 then 1 else 0 := by
    split_ifs <;> ring
  simpa only [compTransformedL1_eq_one_sub_transformedL1, hlim] using hsub

/-- Derivative of `PaperLib.Real.compTransformedL1 a` on `(0, ∞)`. -/
theorem hasDerivAt_compTransformedL1_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (compTransformedL1 a) (-a / (a + x) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a + y) 1 x := (hasDerivAt_id x).const_add a
  have hne : a + x ≠ 0 := by positivity
  have hinv : HasDerivAt (fun y : ℝ ↦ (a + y)⁻¹) (-1 / (a + x) ^ 2) x := hlin.inv hne
  have hmul : HasDerivAt (fun y : ℝ ↦ a * (a + y)⁻¹) (-a / (a + x) ^ 2) x := by
    convert hinv.const_mul a using 1
    ring
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hy_pos : 0 < y := hy
  have hy_den : a + |y| ≠ 0 := by positivity
  rw [compTransformedL1_eq_div hy_den, abs_of_pos hy_pos, div_eq_mul_inv]

/-- Derivative of `PaperLib.Real.transformedL1 a` on `(0, ∞)`. -/
theorem hasDerivAt_transformedL1_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (transformedL1 a) (a / (a + x) ^ 2) x := by
  have h : HasDerivAt (fun y ↦ 1 - compTransformedL1 a y) (a / (a + x) ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_compTransformedL1_of_pos ha hx) using 1
    ring
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp
  linarith [transformedL1_add_compTransformedL1 a y]

/-- Strict convexity of `PaperLib.Real.compTransformedL1 a` on `[0, ∞)` for `0 < a`. -/
theorem strictConvexOn_compTransformedL1_Ici {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Ici 0) (compTransformedL1 a) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  simp only [smul_eq_mul]
  have hcomb0 : 0 ≤ t₁ * x + t₂ * y := by positivity
  have hu : 0 < a + x := by linarith
  have hv : 0 < a + y := by linarith
  have huv_den : 0 < a + (t₁ * x + t₂ * y) := by linarith
  have hu_abs : a + |x| ≠ 0 := by positivity
  have hv_abs : a + |y| ≠ 0 := by positivity
  have huv_abs : a + |t₁ * x + t₂ * y| ≠ 0 := by positivity
  rw [compTransformedL1_eq_div hu_abs, compTransformedL1_eq_div hv_abs,
    compTransformedL1_eq_div huv_abs, abs_of_nonneg hx0, abs_of_nonneg hy0, abs_of_nonneg hcomb0]
  rw [← sub_pos]
  have ht2 : t₂ = 1 - t₁ := by linarith
  have h_id : t₁ * (a / (a + x)) + t₂ * (a / (a + y)) - a / (a + (t₁ * x + t₂ * y)) =
      a * (t₁ * t₂ * (x - y) ^ 2) / ((a + x) * (a + y) * (a + (t₁ * x + t₂ * y))) := by
    rw [ht2]
    have hden_comb : a + (t₁ * x + (1 - t₁) * y) ≠ 0 := by
      have : a + (t₁ * x + (1 - t₁) * y) = a + (t₁ * x + t₂ * y) := by rw [ht2]
      linarith
    field_simp
    ring
  rw [h_id]
  have hxy_sq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  positivity

/-- Strict concavity of `PaperLib.Real.transformedL1 a` on `[0, ∞)` for `0 < a`. -/
theorem strictConcaveOn_transformedL1_Ici {a : ℝ} (ha : 0 < a) :
    StrictConcaveOn ℝ (Set.Ici 0) (transformedL1 a) := by
  convert (strictConvexOn_compTransformedL1_Ici ha).neg.add_const (1 : ℝ) using 1
  ext x
  dsimp
  linarith [transformedL1_add_compTransformedL1 a x]

/-- `PaperLib.Real.compTransformedL1 a` violates all three norm axioms for every `0 < a`:
nonzero at `0`, failure of positive homogeneity, and failure of subadditivity. -/
theorem compTransformedL1_not_norm {a : ℝ} (ha : 0 < a) :
    compTransformedL1 a 0 ≠ 0 ∧
      (∃ c x : ℝ, compTransformedL1 a (c * x) ≠ |c| * compTransformedL1 a x) ∧
      (∃ x y : ℝ, compTransformedL1 a x + compTransformedL1 a y < compTransformedL1 a (x + y)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [compTransformedL1_zero]
    exact one_ne_zero
  · refine ⟨2, 1, ?_⟩
    have h2 : compTransformedL1 a (2 * 1) = a / (a + 2) := by
      have hden : a + |(2 : ℝ) * 1| ≠ 0 := by positivity
      rw [compTransformedL1_eq_div hden]
      norm_num
    have h1 : compTransformedL1 a 1 = a / (a + 1) := by
      have hden : a + |(1 : ℝ)| ≠ 0 := by positivity
      rw [compTransformedL1_eq_div hden]
      norm_num
    rw [h2, h1]
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    rw [habs2]
    intro heq
    have hden1 : a + 1 ≠ 0 := by positivity
    have hden2 : a + 2 ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_div_iff hden2 hden1] at heq
    nlinarith
  · refine ⟨2 * a, -(2 * a), ?_⟩
    have hsum : 2 * a + -(2 * a) = 0 := by ring
    rw [hsum, compTransformedL1_zero, compTransformedL1_neg]
    have hden : a + |2 * a| ≠ 0 := by positivity
    rw [compTransformedL1_eq_div hden, abs_of_pos (by positivity)]
    have hval : a / (a + 2 * a) = 1 / 3 := by
      field_simp
      ring
    rw [hval]
    norm_num

end PaperLib.Real

namespace PaperLib.Optimization

/-! ### Blockwise Complementary Transformed-$\ell_1$ regularizer -/

section Block

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- Blockwise Complementary Transformed-$\ell_1$ ($\mathrm{CTL}_1$) regularizer on a finite
product of seminormed spaces: `∑ i : ι, PaperLib.Real.compTransformedL1 a ‖w i‖`. -/
noncomputable def blockCompTransformedL1 (a : ℝ) (w : ∀ i, E i) : ℝ :=
  ∑ i : ι, Real.compTransformedL1 a ‖w i‖

/-- Defining formula for `PaperLib.Optimization.blockCompTransformedL1`. -/
lemma blockCompTransformedL1_def (a : ℝ) (w : ∀ i, E i) :
    blockCompTransformedL1 a w = ∑ i : ι, Real.compTransformedL1 a ‖w i‖ := by rfl

/-- Quotient sum representation of `PaperLib.Optimization.blockCompTransformedL1` for `0 < a`. -/
theorem blockCompTransformedL1_eq_sum_div {a : ℝ} (ha : 0 < a) (w : ∀ i, E i) :
    blockCompTransformedL1 a w = ∑ i : ι, a / (a + ‖w i‖) := by
  rw [blockCompTransformedL1_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : a + |‖w i‖| ≠ 0 := by positivity
  rw [Real.compTransformedL1_eq_div hden, abs_norm]

/-- Symmetry of `PaperLib.Optimization.blockCompTransformedL1` under negation. -/
@[simp, grind =]
lemma blockCompTransformedL1_neg (a : ℝ) (w : ∀ i, E i) :
    blockCompTransformedL1 a (-w) = blockCompTransformedL1 a w := by
  simp [blockCompTransformedL1_def]

/-- Nonnegativity of `PaperLib.Optimization.blockCompTransformedL1` for `0 ≤ a`. -/
theorem blockCompTransformedL1_nonneg {a : ℝ} (ha : 0 ≤ a) (w : ∀ i, E i) :
    0 ≤ blockCompTransformedL1 a w := by
  rw [blockCompTransformedL1_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.compTransformedL1_nonneg ha ‖w i‖

/-- Upper bound `blockCompTransformedL1 a w ≤ Fintype.card ι` for `0 ≤ a`. -/
theorem blockCompTransformedL1_le_card {a : ℝ} (ha : 0 ≤ a) (w : ∀ i, E i) :
    blockCompTransformedL1 a w ≤ (Fintype.card ι : ℝ) := by
  rw [blockCompTransformedL1_def]
  have hle : ∑ i : ι, Real.compTransformedL1 a ‖w i‖ ≤ ∑ _i : ι, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ Real.compTransformedL1_le_one ha ‖w i‖
  simpa using hle

/-- Monotonicity of `PaperLib.Optimization.blockCompTransformedL1` in the shape parameter `a`. -/
theorem blockCompTransformedL1_le_of_le_param {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (w : ∀ i, E i) : blockCompTransformedL1 a₁ w ≤ blockCompTransformedL1 a₂ w := by
  rw [blockCompTransformedL1_def, blockCompTransformedL1_def]
  exact Finset.sum_le_sum fun i _ ↦ Real.compTransformedL1_le_of_le_param ha₁ ha ‖w i‖

/-- The number of zero-norm blocks is a lower bound for
`PaperLib.Optimization.blockCompTransformedL1`. -/
theorem card_zero_blocks_le_blockCompTransformedL1 {a : ℝ} (ha : 0 < a) (w : ∀ i, E i) :
    ((Finset.univ.filter fun i ↦ ‖w i‖ = 0).card : ℝ) ≤ blockCompTransformedL1 a w := by
  rw [blockCompTransformedL1_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ‖w i‖ = 0)
      (fun i ↦ Real.compTransformedL1 a ‖w i‖)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ‖w i‖ = 0), Real.compTransformedL1 a ‖w i‖ =
      ((Finset.univ.filter fun i ↦ ‖w i‖ = 0).card : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ ‖w i‖ = 0),
        Real.compTransformedL1 a ‖w i‖ =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ ‖w i‖ = 0), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      rw [hi.2, Real.compTransformedL1_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ ‖w i‖ = 0),
      Real.compTransformedL1 a ‖w i‖ :=
    Finset.sum_nonneg fun i _ ↦ Real.compTransformedL1_nonneg ha.le ‖w i‖
  linarith

/-- Any configuration with at least one zero block has `1 ≤ blockCompTransformedL1 a w`. -/
theorem one_le_blockCompTransformedL1_of_exists_zero {a : ℝ} (ha : 0 < a) (w : ∀ i, E i)
    (h0 : ∃ i, ‖w i‖ = 0) : 1 ≤ blockCompTransformedL1 a w := by
  obtain ⟨i, hi⟩ := h0
  have hmem : i ∈ Finset.univ.filter (fun j ↦ ‖w j‖ = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter fun j ↦ ‖w j‖ = 0).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩
  exact hcard.trans (card_zero_blocks_le_blockCompTransformedL1 ha w)

/-- Uniform upper bound on `PaperLib.Optimization.blockCompTransformedL1` when every block has norm
at least `M ≥ 0`. -/
theorem blockCompTransformedL1_le_of_forall_le_norm {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (w : ∀ i, E i) (hw : ∀ i, M ≤ ‖w i‖) :
    blockCompTransformedL1 a w ≤ (Fintype.card ι : ℝ) * (a / (a + M)) := by
  rw [blockCompTransformedL1_def]
  have hden : a + |M| ≠ 0 := by positivity
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      Real.compTransformedL1 a ‖w i‖ ≤ a / (a + M) := by
    intro i _
    have habs : |M| ≤ |‖w i‖| := by
      rw [abs_of_nonneg hM, abs_norm]
      exact hw i
    calc Real.compTransformedL1 a ‖w i‖
        ≤ Real.compTransformedL1 a M := Real.compTransformedL1_le_of_abs_le ha.le habs
      _ = a / (a + M) := by rw [Real.compTransformedL1_eq_div hden, abs_of_nonneg hM]
  have hsum : ∑ i : ι, Real.compTransformedL1 a ‖w i‖ ≤ ∑ _i : ι, (a / (a + M)) :=
    Finset.sum_le_sum hterm
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

/-- Active-block collapse phenomenon: if `w₁` has at least one zero block while `w₂` has all
blocks bounded below by `M > 0`, then for `Fintype.card ι * (a / (a + M)) < 1`, the dense
vector `w₂` has strictly smaller `blockCompTransformedL1` penalty than the sparse vector `w₁`. -/
theorem blockCompTransformedL1_lt_of_active_blocks {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (w₁ w₂ : ∀ i, E i) (hzero : ∃ i, ‖w₁ i‖ = 0) (hactive : ∀ i, M ≤ ‖w₂ i‖)
    (hparam : (Fintype.card ι : ℝ) * (a / (a + M)) < 1) :
    blockCompTransformedL1 a w₂ < blockCompTransformedL1 a w₁ := by
  calc blockCompTransformedL1 a w₂
      ≤ (Fintype.card ι : ℝ) * (a / (a + M)) :=
        blockCompTransformedL1_le_of_forall_le_norm ha hM.le w₂ hactive
    _ < 1 := hparam
    _ ≤ blockCompTransformedL1 a w₁ :=
        one_le_blockCompTransformedL1_of_exists_zero ha w₁ hzero

/-- As `a → 0⁺`, `PaperLib.Optimization.blockCompTransformedL1 a w` converges to the exact number
of zero-norm blocks. -/
theorem tendsto_blockCompTransformedL1_zero_right (w : ∀ i, E i) :
    Filter.Tendsto (fun a ↦ blockCompTransformedL1 a w) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Finset.univ.filter fun i ↦ ‖w i‖ = 0).card : ℝ)) := by
  have hsum : Filter.Tendsto (fun a ↦ ∑ i : ι, Real.compTransformedL1 a ‖w i‖)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : ι, (if ‖w i‖ = 0 then (1 : ℝ) else 0))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ Real.tendsto_compTransformedL1_zero_right ‖w i‖
  have hcard : (∑ i : ι, (if ‖w i‖ = 0 then (1 : ℝ) else 0)) =
      ((Finset.univ.filter fun i ↦ ‖w i‖ = 0).card : ℝ) := by
    simp [Finset.sum_boole]
  simpa only [blockCompTransformedL1_def, hcard] using hsum

end Block

end PaperLib.Optimization
