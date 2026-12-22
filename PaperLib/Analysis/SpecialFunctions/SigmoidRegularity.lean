module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Regularity, Lipschitz Bounds, and Half-Line Convexity of the Logistic Sigmoid

This module develops quantitative first- and second-order regularity bounds and half-line strict
convexity/concavity properties for `Real.sigmoid`:

1. **First-derivative bound and global Lipschitz constant**:
   `Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 4`, giving `LipschitzWith (1 / 4) Real.sigmoid`.
2. **Second-derivative formula and global Lipschitz derivative**:
   `HasDerivAt (deriv Real.sigmoid) (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)) x` with
   uniform bound `≤ 1 / 4`, giving `LipschitzWith (1 / 4) (deriv Real.sigmoid)`.
3. **Half-line strict convexity/concavity and strict tangent lower bound**:
   `StrictConvexOn ℝ (Set.Iic 0) Real.sigmoid`, `StrictConcaveOn ℝ (Set.Ici 0) Real.sigmoid`, and
   the strict tangent-line inequality on `(-∞, 0]`.

## Main declarations

- `Real.sigmoid_mul_one_sub_le`
- `Real.abs_deriv_sigmoid_le`
- `Real.lipschitzWith_sigmoid`
- `Real.hasDerivAt_deriv_sigmoid`
- `Real.deriv_deriv_sigmoid`
- `Real.abs_secondDeriv_sigmoid_le`
- `Real.lipschitzWith_deriv_sigmoid`
- `Real.strictMonoOn_Iic_zero_deriv_sigmoid`
- `Real.strictAntiOn_Ici_zero_deriv_sigmoid`
- `Real.strictConvexOn_Iic_zero_sigmoid`
- `Real.strictConcaveOn_Ici_zero_sigmoid`
- `Real.sigmoid_tangent_lt_of_nonpos`

## References

* Biqian Feng, Chenyuan Feng, Daquan Feng, Yongpeng Wu, Xiang-Gen Xia, *Proactive Content
  Caching Scheme in Urban Vehicular Networks*, arXiv:2305.07584 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Real

open Set
open scoped NNReal

/-- Uniform upper bound `1 / 4` on the first derivative `sigmoid x * (1 - sigmoid x)` of the
logistic sigmoid function. -/
theorem sigmoid_mul_one_sub_le (x : ℝ) : sigmoid x * (1 - sigmoid x) ≤ 1 / 4 := by
  have hsq : 0 ≤ (sigmoid x - 1 / 2) ^ 2 := sq_nonneg _
  linarith

/-- Uniform bound `|deriv Real.sigmoid x| ≤ 1 / 4` for all `x : ℝ`. -/
theorem abs_deriv_sigmoid_le (x : ℝ) : |deriv sigmoid x| ≤ 1 / 4 := by
  rw [deriv_sigmoid]
  have hpos : 0 ≤ sigmoid x * (1 - sigmoid x) :=
    mul_nonneg (sigmoid_nonneg x) (sub_nonneg.mpr (sigmoid_le_one x))
  rw [abs_of_nonneg hpos]
  exact sigmoid_mul_one_sub_le x

/-- The logistic sigmoid `Real.sigmoid` is globally `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  simpa using abs_deriv_sigmoid_le x

/-- Exact second derivative of `Real.sigmoid` at every `x : ℝ`:
`HasDerivAt (deriv Real.sigmoid) (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)) x`. -/
theorem hasDerivAt_deriv_sigmoid (x : ℝ) :
    HasDerivAt (deriv sigmoid) (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)) x := by
  have h1 : HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := hasDerivAt_sigmoid x
  have h2 : HasDerivAt (fun t ↦ 1 - sigmoid t) (-(sigmoid x * (1 - sigmoid x))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h1 |>.congr_deriv (by ring)
  have hmul := h1.mul h2
  rw [deriv_sigmoid]
  refine hmul.congr_deriv ?_
  ring

/-- Formula for `deriv (deriv Real.sigmoid)` on `ℝ`. -/
theorem deriv_deriv_sigmoid :
    deriv (deriv sigmoid) = fun x ↦ sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x) :=
  funext fun x ↦ (hasDerivAt_deriv_sigmoid x).deriv

/-- Uniform bound `|sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)| ≤ 1 / 4` on the second
derivative of `Real.sigmoid`. -/
theorem abs_secondDeriv_sigmoid_le (x : ℝ) :
    |sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)| ≤ 1 / 4 := by
  have hs0 : 0 ≤ sigmoid x := sigmoid_nonneg x
  have hs1 : sigmoid x ≤ 1 := sigmoid_le_one x
  have h1 : |sigmoid x * (1 - sigmoid x)| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1))]
    exact sigmoid_mul_one_sub_le x
  have h2 : |1 - 2 * sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)|
      = |sigmoid x * (1 - sigmoid x)| * |1 - 2 * sigmoid x| := abs_mul _ _
    _ ≤ (1 / 4) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 1 / 4 := mul_one _

/-- The first derivative `deriv Real.sigmoid` is globally `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) (deriv sigmoid) := by
  have hdiff : Differentiable ℝ (deriv sigmoid) :=
    fun x ↦ (hasDerivAt_deriv_sigmoid x).differentiableAt
  refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_deriv_sigmoid x).deriv]
  simpa using abs_secondDeriv_sigmoid_le x

/-- On `(-∞, 0]`, the derivative `deriv Real.sigmoid` is strictly increasing. -/
theorem strictMonoOn_Iic_zero_deriv_sigmoid : StrictMonoOn (deriv sigmoid) (Iic 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) ?_ fun x hx ↦ ?_
  · exact lipschitzWith_deriv_sigmoid.continuous.continuousOn
  · rw [interior_Iic] at hx
    rw [(hasDerivAt_deriv_sigmoid x).deriv]
    have hs_pos : 0 < sigmoid x := sigmoid_pos x
    have hs_lt_one : sigmoid x < 1 := sigmoid_lt_one x
    have hs_lt_half : sigmoid x < 1 / 2 := by
      simpa only [sigmoid_zero, inv_eq_one_div] using sigmoid_lt hx
    have h1 : 0 < 1 - sigmoid x := sub_pos.mpr hs_lt_one
    have h2 : 0 < 1 - 2 * sigmoid x := by linarith
    positivity

/-- On `[0, ∞)`, the derivative `deriv Real.sigmoid` is strictly decreasing. -/
theorem strictAntiOn_Ici_zero_deriv_sigmoid : StrictAntiOn (deriv sigmoid) (Ici 0) := by
  intro x hx y hy hxy
  have hneg : -y ∈ Iic (0 : ℝ) := neg_nonpos.mpr hy
  have hneg' : -x ∈ Iic (0 : ℝ) := neg_nonpos.mpr hx
  have hsym (t : ℝ) : deriv sigmoid (-t) = deriv sigmoid t := by
    simp only [deriv_sigmoid, sigmoid_neg]
    ring
  rw [← hsym y, ← hsym x]
  exact strictMonoOn_Iic_zero_deriv_sigmoid hneg hneg' (neg_lt_neg hxy)

/-- The logistic sigmoid `Real.sigmoid` is strictly convex on `(-∞, 0]`. -/
theorem strictConvexOn_Iic_zero_sigmoid : StrictConvexOn ℝ (Iic 0) sigmoid :=
  (strictMonoOn_Iic_zero_deriv_sigmoid.mono interior_subset).strictConvexOn_of_deriv
    (convex_Iic 0) continuous_sigmoid.continuousOn

/-- The logistic sigmoid `Real.sigmoid` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_Ici_zero_sigmoid : StrictConcaveOn ℝ (Ici 0) sigmoid :=
  (strictAntiOn_Ici_zero_deriv_sigmoid.mono interior_subset).strictConcaveOn_of_deriv
    (convex_Ici 0) continuous_sigmoid.continuousOn

/-- Strict tangent lower bound on `(-∞, 0]`: for distinct `x, y ≤ 0`, the tangent line at `x`
lies strictly below `Real.sigmoid y`. -/
theorem sigmoid_tangent_lt_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (hxy : x ≠ y) :
    sigmoid x + deriv sigmoid x * (y - x) < sigmoid y := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope sigmoid hlt
      continuous_sigmoid.continuousOn differentiable_sigmoid.differentiableOn
    have hmono : deriv sigmoid x < deriv sigmoid c :=
      strictMonoOn_Iic_zero_deriv_sigmoid hx (hc.2.le.trans hy) hc.1
    rw [hmv, lt_div_iff₀ (sub_pos.mpr hlt)] at hmono
    linarith
  · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope sigmoid hgt
      continuous_sigmoid.continuousOn differentiable_sigmoid.differentiableOn
    have hmono : deriv sigmoid c < deriv sigmoid x :=
      strictMonoOn_Iic_zero_deriv_sigmoid (hc.2.le.trans hx) hx hc.2
    rw [hmv, div_lt_iff₀ (sub_pos.mpr hgt)] at hmono
    linarith

end Real
