module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Basic

/-!
# Generalized Tangent Function

Foundational analytic theory of the two-parameter generalized tangent function
$\tan_{p,q}(x) := \sin_{p,q}(x) / \cos_{p,q}(x)$ for parameters $p, q > 0$, including parity,
Euclidean and hyperbolic specializations, positivity, continuity, derivative, and strict
monotonicity on the open half-period $\{x \in \mathbb{R} : |x| < \pi_{p,q} / 2\}$.

## Main declarations

* `GeneralizedTrig.tanPQ`, `GeneralizedTrig.tanPQ_def`, `GeneralizedTrig.tanPQ_zero`,
  `GeneralizedTrig.tanPQ_neg`, `GeneralizedTrig.tanPQ_two_two`, `GeneralizedTrig.tanPQ_one_two`:
  definition, parity, and classical specializations.
* `GeneralizedTrig.tanPQ_nonneg_of_mem_halfPeriod`, `GeneralizedTrig.tanPQ_pos_of_mem_halfPeriod`,
  `GeneralizedTrig.continuousOn_tanPQ_abs_lt`, `GeneralizedTrig.hasDerivAt_tanPQ_of_abs_lt`,
  `GeneralizedTrig.hasDerivAt_tanPQ`, `GeneralizedTrig.strictMonoOn_tanPQ_halfPeriod`,
  `GeneralizedTrig.strictMonoOn_tanPQ_abs_lt`: positivity, continuity, differentiability, and
  strict monotonicity on the open half-period.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Real Set TauCeti.Manifold

namespace GeneralizedTrig

/-- Two-parameter generalized tangent function $\tan_{p,q}(x) := \sin_{p,q}(x) / \cos_{p,q}(x)$. -/
def tanPQ (p q x : ℝ) : ℝ := sinPQ p q x / cosPQ p q x

/-- Definitional unfolding of `GeneralizedTrig.tanPQ`. -/
theorem tanPQ_def (p q x : ℝ) : tanPQ p q x = sinPQ p q x / cosPQ p q x := by rw [tanPQ]

/-- Origin value `tanPQ p q 0 = 0` for `0 < p` and `0 < q`. -/
@[simp]
theorem tanPQ_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : tanPQ p q 0 = 0 := by
  rw [tanPQ_def, sinPQ_zero hp hq, zero_div]

/-- Oddness `tanPQ p q (-x) = -tanPQ p q x` for `0 < p` and `0 < q`. -/
theorem tanPQ_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    tanPQ p q (-x) = -tanPQ p q x := by
  rw [tanPQ_def, tanPQ_def, sinPQ_neg hp hq, cosPQ_neg hp hq, neg_div]

/-- Euclidean specialization `tanPQ 2 2 x = Real.tan x`. -/
@[simp]
theorem tanPQ_two_two (x : ℝ) : tanPQ 2 2 x = Real.tan x := by
  rw [tanPQ_def, sinPQ_two_two, cosPQ_two_two, tan_eq_sin_div_cos]

/-- Hyperbolic specialization `tanPQ 1 2 x = Real.sinh x * Real.cosh x`. -/
theorem tanPQ_one_two (x : ℝ) : tanPQ 1 2 x = Real.sinh x * Real.cosh x := by
  rw [tanPQ_def, sinPQ_one_two, cosPQ_one_two, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne']

/-- Nonnegativity `0 ≤ tanPQ p q x` on `[0, \pi_{p,q}/2)` for `0 < p` and `0 < q`. -/
theorem tanPQ_nonneg_of_mem_halfPeriod {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) : 0 ≤ tanPQ p q x := by
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_nonneg hx0]
  rw [tanPQ_def]
  exact div_nonneg (sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx0 hx).1
    (cosPQ_pos_of_abs_lt hp hq hx_abs).le

/-- Strict positivity `0 < tanPQ p q x` on `(0, \pi_{p,q}/2)` for `0 < p` and `0 < q`. -/
theorem tanPQ_pos_of_mem_halfPeriod {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 < x) (hx : (x : EReal) < piPQ p q / 2) : 0 < tanPQ p q x := by
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_pos hx0]
  rw [tanPQ_def]
  exact div_pos (sinPQ_pos_of_mem_halfPeriod hp hq hx0 hx) (cosPQ_pos_of_abs_lt hp hq hx_abs)

/-- Continuity of `tanPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for `0 < p`,
`0 < q`. -/
theorem continuousOn_tanPQ_abs_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (tanPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} :=
  ((continuousOn_sinPQ_abs_lt hp hq).div (continuousOn_cosPQ_abs_lt hp hq)
    fun _ hx ↦ (cosPQ_pos_of_abs_lt hp hq hx).ne').congr fun _ _ ↦ (tanPQ_def p q _).symm

/-- Derivative of `tanPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for `0 < p`
and `1 < q`. -/
theorem hasDerivAt_tanPQ_of_abs_lt {p q x : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hx : ((|x| : ℝ) : EReal) < piPQ p q / 2) :
    HasDerivAt (tanPQ p q)
      (1 + (q / p) * |sinPQ p q x| ^ q / cosPQ p q x ^ p) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hcos_pos : 0 < cosPQ p q x := cosPQ_pos_of_abs_lt hp hq0 hx
  have hsin := hasDerivAt_sinPQ_of_abs_lt hp hq0 hx
  have hcos := hasDerivAt_cosPQ_of_abs_lt hp hq hx
  rw [show tanPQ p q = fun t ↦ sinPQ p q t / cosPQ p q t from funext (tanPQ_def p q)]
  refine (hsin.div hcos hcos_pos.ne').congr_deriv ?_
  have hc_pow : cosPQ p q x ^ (2 - p) / cosPQ p q x ^ 2 = (cosPQ p q x ^ p)⁻¹ := by
    rw [← rpow_natCast (cosPQ p q x) 2, ← rpow_sub hcos_pos,
      show 2 - p - ((2 : ℕ) : ℝ) = -p by norm_num, rpow_neg hcos_pos.le]
  calc (cosPQ p q x * cosPQ p q x -
        sinPQ p q x * (-(q / p) * cosPQ p q x ^ (2 - p) * signedPower q (sinPQ p q x))) /
        cosPQ p q x ^ 2
      = cosPQ p q x ^ 2 / cosPQ p q x ^ 2 +
          (q / p) * (signedPower q (sinPQ p q x) * sinPQ p q x) *
            (cosPQ p q x ^ (2 - p) / cosPQ p q x ^ 2) := by ring
    _ = 1 + (q / p) * |sinPQ p q x| ^ q / cosPQ p q x ^ p := by
        rw [div_self (pow_ne_zero 2 hcos_pos.ne'), signedPower_mul_self hq, hc_pow]; ring

/-- Derivative of `tanPQ p q` on `[0, \pi_{p,q}/2)` for `0 < p` and `1 < q`. -/
theorem hasDerivAt_tanPQ {p q x : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hx0 : 0 ≤ x) (hx : (x : EReal) < piPQ p q / 2) :
    HasDerivAt (tanPQ p q) (1 + (q / p) * sinPQ p q x ^ q / cosPQ p q x ^ p) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_nonneg hx0]
  have hs0 : 0 ≤ sinPQ p q x := (sinPQ_mem_Ico_of_mem_halfPeriod hp hq0 hx0 hx).1
  simpa [abs_of_nonneg hs0] using hasDerivAt_tanPQ_of_abs_lt hp hq hx_abs

/-- Strict monotonicity of `tanPQ p q` on `{x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ p q / 2}` for
`0 < p` and `0 < q`. -/
theorem strictMonoOn_tanPQ_halfPeriod {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (tanPQ p q) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ p q / 2} := by
  intro x hx y hy hxy
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy_abs : ((|y| : ℝ) : EReal) < piPQ p q / 2 := by rw [abs_of_nonneg hy.1]; exact hy.2
  have hsx : 0 ≤ sinPQ p q x := (sinPQ_mem_Ico_of_mem_halfPeriod hp hq hx.1 hx.2).1
  have hsin_lt : sinPQ p q x < sinPQ p q y :=
    strictMonoOn_sinPQ_halfPeriod hp hq hx_abs hy_abs hxy
  have hcx : 0 < cosPQ p q x := cosPQ_pos_of_abs_lt hp hq hx_abs
  have hcy : 0 < cosPQ p q y := cosPQ_pos_of_abs_lt hp hq hy_abs
  have hpyth_x := cosPQ_rpow_add_sinPQ_rpow hp hq hx.1 hx.2
  have hpyth_y := cosPQ_rpow_add_sinPQ_rpow hp hq hy.1 hy.2
  have hcp_lt : cosPQ p q y ^ p < cosPQ p q x ^ p := by linarith [rpow_lt_rpow hsx hsin_lt hq]
  have hc_lt : cosPQ p q y < cosPQ p q x := by
    by_contra hle; push Not at hle
    exact hcp_lt.not_ge (rpow_le_rpow hcx.le hle hp.le)
  rw [tanPQ_def, tanPQ_def]
  calc sinPQ p q x / cosPQ p q x
      ≤ sinPQ p q x / cosPQ p q y := by
        rcases eq_or_lt_of_le hsx with h0 | hpos
        · rw [← h0, zero_div, zero_div]
        · exact (div_lt_div_iff_of_pos_left hpos hcx hcy).mpr hc_lt |>.le
    _ < sinPQ p q y / cosPQ p q y := div_lt_div_of_pos_right hsin_lt hcy

/-- Strict monotonicity of `tanPQ p q` on `{x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2}` for
`0 < p` and `0 < q`. -/
theorem strictMonoOn_tanPQ_abs_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (tanPQ p q) {x : ℝ | ((|x| : ℝ) : EReal) < piPQ p q / 2} := by
  intro x hx y hy hxy
  have hx' : ((|x| : ℝ) : EReal) < piPQ p q / 2 := hx
  have hy' : ((|y| : ℝ) : EReal) < piPQ p q / 2 := hy
  rcases le_or_gt 0 x with hx0 | hx0
  · have hy0 : 0 ≤ y := hx0.trans hxy.le
    rw [abs_of_nonneg hx0] at hx'
    rw [abs_of_nonneg hy0] at hy'
    exact strictMonoOn_tanPQ_halfPeriod hp hq ⟨hx0, hx'⟩ ⟨hy0, hy'⟩ hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · have hnx0 : 0 ≤ -x := (neg_pos.mpr hx0).le
      have hny0 : 0 ≤ -y := neg_nonneg.mpr hy0
      rw [abs_of_neg hx0] at hx'
      rw [abs_of_nonpos hy0] at hy'
      have hlt := strictMonoOn_tanPQ_halfPeriod hp hq ⟨hny0, hy'⟩ ⟨hnx0, hx'⟩ (neg_lt_neg hxy)
      rw [tanPQ_neg hp hq y, tanPQ_neg hp hq x] at hlt
      linarith
    · rw [abs_of_neg hx0] at hx'
      rw [abs_of_nonneg hy0.le] at hy'
      have hneg : tanPQ p q x < 0 := by
        have hpos := tanPQ_pos_of_mem_halfPeriod hp hq (neg_pos.mpr hx0) hx'
        rw [← neg_neg x, tanPQ_neg hp hq (-x)]
        linarith
      exact hneg.trans (tanPQ_pos_of_mem_halfPeriod hp hq hy0 hy')

end GeneralizedTrig

end
