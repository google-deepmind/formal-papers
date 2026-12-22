module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Real Inverse Hyperbolic Cotangent

This module defines the real inverse hyperbolic cotangent
`Real.arcoth x = 2⁻¹ * Real.log ((x + 1) / (x - 1))` on `|x| > 1` (taking the totalized value `0`
at `x ∈ {-1, 0, 1}`), connects it to `Real.artanh` via the reciprocal identity
`arcoth x = artanh x⁻¹` on `|x| > 1`, and establishes mutual inversion with `Real.coth`, odd
symmetry, sign and strict antitonicity on `(1, ∞)` and `(-∞, -1)`, ray bijections onto `(0, ∞)`
and `(-∞, 0)`, continuity, and differentiation with derivative `(1 - x ^ 2)⁻¹`.

## Main declarations

* `Real.arcoth`, `Real.arcoth_def`: real inverse hyperbolic cotangent
  `2⁻¹ * log ((x + 1) / (x - 1))`.
* `Real.arcoth_zero`, `Real.arcoth_one`, `Real.arcoth_neg_one`, `Real.arcoth_neg`: boundary/origin
  totalized values and unconditional odd parity on `ℝ`.
* `Real.arcoth_eq_artanh_inv`, `Real.coth_arcoth`, `Real.arcoth_coth`: reciprocal bridge to
  `Real.artanh` on `|x| > 1` and mutual inversion with `Real.coth`.
* `Real.arcoth_pos`, `Real.arcoth_neg_of_lt_neg_one`, `Real.strictAntiOn_arcoth_Ioi`,
  `Real.strictAntiOn_arcoth_Iio`, `Real.bijOn_arcoth_Ioi`, `Real.bijOn_arcoth_Iio`: sign bounds,
  strict antitonicity, and bijections `(1, ∞) → (0, ∞)` and `(-∞, -1) → (-∞, 0)`.
* `Real.continuousAt_arcoth`, `Real.hasDerivAt_arcoth`, `Real.differentiableAt_arcoth`,
  `Real.deriv_arcoth`, `HasDerivAt.arcoth`: continuity and calculus on `|x| > 1`.

## References

* Quinn T. Kolt, Steven J. Kilner, David L. Farnsworth, *A table of Legendre-transformation
  pairs with methodologies for construction, authentication, and approximation of pairs*,
  arXiv:2208.05043 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Topology

namespace Real

/-! ### Definition, parity, and reciprocal `artanh` bridge -/

/-- The real inverse hyperbolic cotangent $\mathrm{arcoth}\,x = \frac{1}{2}\ln\frac{x+1}{x-1}$
for $|x| > 1$, taking the totalized value `0` at `x ∈ {-1, 0, 1}`. -/
def arcoth (x : ℝ) : ℝ :=
  2⁻¹ * log ((x + 1) / (x - 1))

/-- Definitional unfolding of `Real.arcoth`. -/
theorem arcoth_def (x : ℝ) : arcoth x = 2⁻¹ * log ((x + 1) / (x - 1)) := by
  rfl

/-- At `0`, the totalized real inverse hyperbolic cotangent equals `0`. -/
@[simp, grind =]
theorem arcoth_zero : arcoth 0 = 0 := by
  have h : ((0 : ℝ) + 1) / (0 - 1) = -1 := by norm_num
  rw [arcoth_def, h, log_neg_eq_log, log_one, mul_zero]

/-- At `1`, the totalized real inverse hyperbolic cotangent equals `0`. -/
@[simp, grind =]
theorem arcoth_one : arcoth 1 = 0 := by
  rw [arcoth_def, sub_self, div_zero, log_zero, mul_zero]

/-- At `-1`, the totalized real inverse hyperbolic cotangent equals `0`. -/
@[grind =]
theorem arcoth_neg_one : arcoth (-1) = 0 := by
  rw [arcoth_def, neg_add_cancel, zero_div, log_zero, mul_zero]

/-- Odd parity of `Real.arcoth` on all of `ℝ`: `arcoth (-x) = -arcoth x`. -/
@[simp, grind =]
theorem arcoth_neg (x : ℝ) : arcoth (-x) = -arcoth x := by
  have h : (-x + 1) / (-x - 1) = ((x + 1) / (x - 1))⁻¹ := by
    rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, neg_div_neg_eq, inv_div]
  rw [arcoth_def, arcoth_def, h, log_inv, mul_neg]

private lemma ne_zero_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : x ≠ 0 := by
  rintro rfl
  norm_num at hx

private lemma inv_mem_Ioo_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : x⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, abs_inv]
  exact inv_lt_one_of_one_lt₀ hx

/-- Reciprocal identity relating `Real.arcoth` and `Real.artanh` on `|x| > 1`:
`arcoth x = artanh x⁻¹`. (Note that on `0 < |x| < 1`, `artanh x⁻¹ = 0` via the totalized square
root in `Real.artanh`, whereas `arcoth x ≠ 0` via `Real.log`.) -/
theorem arcoth_eq_artanh_inv {x : ℝ} (hx : 1 < |x|) : arcoth x = artanh x⁻¹ := by
  have hx0 : x ≠ 0 := ne_zero_of_one_lt_abs hx
  have hinv : x⁻¹ ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (inv_mem_Ioo_of_one_lt_abs hx)
  rw [arcoth_def, artanh_eq_half_log hinv, one_div]
  congr 2
  have h1 : 1 + x⁻¹ = (x + 1) * x⁻¹ := by
    rw [add_mul, one_mul, mul_inv_cancel₀ hx0, add_comm]
  have h2 : 1 - x⁻¹ = (x - 1) * x⁻¹ := by
    rw [sub_mul, one_mul, mul_inv_cancel₀ hx0]
  rw [h1, h2, mul_div_mul_right _ _ (inv_ne_zero hx0)]

/-! ### Mutual inversion with `Real.coth`, sign, monotonicity, and bijections -/

/-- Right-inverse identity: `coth (arcoth x) = x` for every `x : ℝ` with `1 < |x|`. -/
theorem coth_arcoth {x : ℝ} (hx : 1 < |x|) : coth (arcoth x) = x := by
  rw [arcoth_eq_artanh_inv hx, coth_eq_inv_tanh, tanh_artanh (inv_mem_Ioo_of_one_lt_abs hx),
    inv_inv]

/-- Left-inverse identity: `arcoth (coth x) = x` for every nonzero `x : ℝ`. -/
theorem arcoth_coth {x : ℝ} (hx : x ≠ 0) : arcoth (coth x) = x := by
  have hc : 1 < |coth x| := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [abs_of_neg (coth_neg_of_neg hlt)]
      linarith [coth_lt_neg_one hlt]
    · rw [abs_of_pos (coth_pos_of_pos hgt)]
      exact coth_gt_one hgt
  rw [arcoth_eq_artanh_inv hc, coth_eq_inv_tanh, inv_inv, artanh_tanh]

/-- Strict positivity `0 < arcoth x` for `1 < x`. -/
theorem arcoth_pos {x : ℝ} (hx : 1 < x) : 0 < arcoth x := by
  have habs : 1 < |x| := hx.trans_le (le_abs_self x)
  rw [arcoth_eq_artanh_inv habs]
  exact artanh_pos ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩

/-- Strict negativity `arcoth x < 0` for `x < -1`. -/
theorem arcoth_neg_of_lt_neg_one {x : ℝ} (hx : x < -1) : arcoth x < 0 := by
  have hpos : 0 < arcoth (-x) := arcoth_pos (by linarith)
  rwa [arcoth_neg, Left.neg_pos_iff] at hpos

/-- `Real.arcoth` is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_arcoth_Ioi : StrictAntiOn arcoth (Ioi 1) := by
  intro x hx y hy hxy
  have hx' : 1 < |x| := (mem_Ioi.mp hx).trans_le (le_abs_self x)
  have hy' : 1 < |y| := (mem_Ioi.mp hy).trans_le (le_abs_self y)
  rw [arcoth_eq_artanh_inv hx', arcoth_eq_artanh_inv hy']
  exact strictMonoOn_artanh (inv_mem_Ioo_of_one_lt_abs hy') (inv_mem_Ioo_of_one_lt_abs hx')
    (inv_strictAnti₀ (zero_lt_one.trans hx) hxy)

/-- `Real.arcoth` is strictly decreasing on `(-∞, -1)`. -/
theorem strictAntiOn_arcoth_Iio : StrictAntiOn arcoth (Iio (-1)) := by
  intro x hx y hy hxy
  have h := strictAntiOn_arcoth_Ioi (show 1 < -y by linarith [mem_Iio.mp hy])
    (show 1 < -x by linarith [mem_Iio.mp hx]) (neg_lt_neg hxy)
  rw [arcoth_neg, arcoth_neg] at h
  linarith

/-- `Real.arcoth` maps `(1, ∞)` bijectively onto `(0, ∞)` with inverse `Real.coth`. -/
theorem bijOn_arcoth_Ioi : BijOn arcoth (Ioi 1) (Ioi 0) :=
  InvOn.bijOn
    ⟨fun _ hx ↦ coth_arcoth ((mem_Ioi.mp hx).trans_le (le_abs_self _)),
      fun _ hy ↦ arcoth_coth (mem_Ioi.mp hy).ne'⟩
    (fun _ hx ↦ arcoth_pos hx)
    (fun _ hy ↦ coth_gt_one hy)

/-- `Real.arcoth` maps `(-∞, -1)` bijectively onto `(-∞, 0)` with inverse `Real.coth`. -/
theorem bijOn_arcoth_Iio : BijOn arcoth (Iio (-1)) (Iio 0) :=
  InvOn.bijOn
    ⟨fun x hx ↦ coth_arcoth (by
        rw [abs_of_neg (lt_trans hx (by norm_num))]
        linarith [mem_Iio.mp hx]),
      fun _ hy ↦ arcoth_coth (mem_Iio.mp hy).ne⟩
    (fun _ hx ↦ arcoth_neg_of_lt_neg_one hx)
    (fun _ hy ↦ coth_lt_neg_one hy)

/-! ### Continuity and differentiation on `|x| > 1` -/

/-- Derivative of `Real.arcoth` at any `x : ℝ` with `1 < |x|`:
`HasDerivAt arcoth (1 - x ^ 2)⁻¹ x`. -/
theorem hasDerivAt_arcoth {x : ℝ} (hx : 1 < |x|) : HasDerivAt arcoth (1 - x ^ 2)⁻¹ x := by
  have hx0 : x ≠ 0 := ne_zero_of_one_lt_abs hx
  have hopen : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
  have hdiv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-1 / x ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx0).congr_deriv (by ring)
  have hmem : 1 / x ∈ Ioo (-1 : ℝ) 1 := by
    rw [one_div]
    exact inv_mem_Ioo_of_one_lt_abs hx
  have hcomp : HasDerivAt (fun y : ℝ ↦ artanh (1 / y))
      ((1 - (1 / x) ^ 2)⁻¹ * (-1 / x ^ 2)) x :=
    hdiv.artanh hmem
  have hval : (1 - (1 / x) ^ 2)⁻¹ * (-1 / x ^ 2) = (1 - x ^ 2)⁻¹ := by
    rw [neg_div, one_div, one_div, ← inv_neg, ← mul_inv]
    congr 1
    have hsq : x⁻¹ ^ 2 * x ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
    linear_combination hsq
  rw [hval] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hx] with y hy
  rw [one_div, ← arcoth_eq_artanh_inv hy]

/-- `Real.arcoth` is differentiable at every `x : ℝ` with `1 < |x|`. -/
theorem differentiableAt_arcoth {x : ℝ} (hx : 1 < |x|) : DifferentiableAt ℝ arcoth x :=
  (hasDerivAt_arcoth hx).differentiableAt

/-- `Real.arcoth` is continuous at every `x : ℝ` with `1 < |x|`. -/
theorem continuousAt_arcoth {x : ℝ} (hx : 1 < |x|) : ContinuousAt arcoth x :=
  (hasDerivAt_arcoth hx).continuousAt

/-- Explicit `deriv` formula `deriv arcoth x = (1 - x ^ 2)⁻¹` for `1 < |x|`. -/
theorem deriv_arcoth {x : ℝ} (hx : 1 < |x|) : deriv arcoth x = (1 - x ^ 2)⁻¹ :=
  (hasDerivAt_arcoth hx).deriv

end Real

/-- Chain rule for `Real.arcoth`: composing with a differentiable function taking a value of
magnitude strictly greater than `1` multiplies the derivative by `(1 - f x ^ 2)⁻¹`. -/
theorem HasDerivAt.arcoth {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : 1 < |f x|) :
    HasDerivAt (fun y ↦ Real.arcoth (f y)) ((1 - f x ^ 2)⁻¹ * f') x :=
  (Real.hasDerivAt_arcoth hx).comp x hf
