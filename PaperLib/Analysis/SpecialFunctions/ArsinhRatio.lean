module

public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Inverse Hyperbolic Sine Ratio Functions and Hyperbolic Comparison

This module develops the reusable analytical theory of the inverse hyperbolic sine ratio
$q(x) = x / \mathrm{arsinh}(x)$ (`Real.arsinhRatio`, extended by $1$ at $0$), the iterated ratio
$p(x) = x / \mathrm{arsinh}(q(x))$ (`Real.iterArsinhRatio`, $0$ at $0$), and their difference
$r(x) = p(x) - q(x)$ (`Real.iterArsinhRatioSub`, $-1$ at $0$), together with the hyperbolic
comparison inequality $\sinh t \ge t \sinh((2/\pi) t)$ for $t \ge 0$.

These functions govern the optimal mesh-size and truncation-number balancing in double-exponential
Sinc approximation and double-exponential quadrature rules.

## Main declarations

* `Real.arsinhRatio`, `Real.arsinhRatio_def`, `Real.arsinhRatio_zero`,
  `Real.arsinhRatio_of_ne_zero`, `Real.arsinhRatio_neg`, `Real.arsinhRatio_sinh`:
  definition, origin value, even parity, and hyperbolic sine parametrization
  `arsinhRatio (sinh t) = sinh t / t`.
* `Real.one_lt_arsinhRatio_of_pos`, `Real.one_le_arsinhRatio`, `Real.arsinhRatio_pos_of_nonneg`,
  `Real.arsinhRatio_lt_self`: strict lower bound `1 < arsinhRatio x` on `(0, ∞)`, global bound
  `1 ≤ arsinhRatio x`, positivity on `[0, ∞)`, and `arsinhRatio x < x` for `sinh 1 < x`.
* `Real.continuous_arsinhRatio`, `Real.continuousOn_arsinhRatio_Ici`,
  `Real.strictMonoOn_arsinhRatio_Ici`, `Real.monotoneOn_arsinhRatio_Ici`: continuity on `ℝ` and
  `[0, ∞)`, and strict monotonicity of `arsinhRatio` on `[0, ∞)`.
* `Real.iterArsinhRatio`, `Real.iterArsinhRatio_def`, `Real.iterArsinhRatio_zero`,
  `Real.iterArsinhRatio_of_ne_zero`, `Real.iterArsinhRatio_eq_div`, `Real.iterArsinhRatio_neg`,
  `Real.iterArsinhRatio_pos`, `Real.continuous_iterArsinhRatio`,
  `Real.continuousOn_iterArsinhRatio_Ici`: definition, odd parity, positivity, and continuity of
  `p(x) = x / arsinh (q x)`.
* `Real.iterArsinhRatioSub`, `Real.iterArsinhRatioSub_def`, `Real.iterArsinhRatioSub_zero`,
  `Real.continuous_iterArsinhRatioSub`, `Real.continuousOn_iterArsinhRatioSub_Ici`: definition,
  origin value `-1`, and continuity of `r(x) = p(x) - q(x)`.
* `Real.strictMonoOn_iterArsinhRatioSub_Ici`, `Real.monotoneOn_iterArsinhRatioSub_Ici`,
  `Real.strictMonoOn_iterArsinhRatio_Ici`, `Real.monotoneOn_iterArsinhRatio_Ici`: strict
  monotonicity of `r` and `p` on `[0, ∞)`.
* `Real.mul_sinh_two_div_pi_le_sinh`, `Real.div_arsinh_arsinhRatio_le_pi_div_two`: hyperbolic
  comparison `t * sinh ((2 / π) * t) ≤ sinh t` for `t ≥ 0` and its arsinh-ratio corollary
  `arsinh y / arsinh (arsinhRatio y) ≤ π / 2` for `y > 0`.
* `Real.arsinh_sub_log_two_mul_nonneg`, `Real.arsinh_sub_log_two_mul_le`,
  `Real.tendsto_arsinh_sub_log_two_mul`, `Real.tendsto_arsinh_div_log_two_mul`: quantitative
  comparison `0 ≤ arsinh x - log (2 * x) ≤ 1 / (4 * x ^ 2)` for `0 < x` and asymptotic
  equivalence `arsinh x ~ log (2 * x)` as `x → ∞`.
* `Real.one_lt_arsinhRatio_one`, `Real.neg_one_lt_iterArsinhRatioSub_one`,
  `Real.sinh_neg_one_lt_neg_one_mul_sinh`: non-tautology and sign-hypothesis sharpness witnesses.

## References

* Tomoaki Okayama, Shota Ogawa, *Improvement of selection formulas of mesh size and truncation
  numbers for the DE-Sinc approximation and its theoretical error bound*, arXiv:2303.08334
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Primary arsinh ratio $q(x) = x / \mathrm{arsinh}(x)$ -/

/-- The inverse hyperbolic sine ratio $q(x) = x / \mathrm{arsinh}(x)$ for $x \ne 0$, extended
continuously by $1$ at $x = 0$. -/
noncomputable def arsinhRatio (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / arsinh x

/-- Definitional unfolding of `Real.arsinhRatio`. -/
theorem arsinhRatio_def (x : ℝ) :
    arsinhRatio x = if x = 0 then 1 else x / arsinh x :=
  rfl

/-- Origin value `arsinhRatio 0 = 1`. -/
@[simp, grind =]
theorem arsinhRatio_zero : arsinhRatio 0 = 1 := by
  simp [arsinhRatio_def]

/-- Away from `0`, `arsinhRatio x = x / arsinh x`. -/
theorem arsinhRatio_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    arsinhRatio x = x / arsinh x := by
  simp [arsinhRatio_def, hx]

/-- Even parity `arsinhRatio (-x) = arsinhRatio x`. -/
@[simp, grind =]
theorem arsinhRatio_neg (x : ℝ) : arsinhRatio (-x) = arsinhRatio x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [arsinhRatio_of_ne_zero (neg_ne_zero.mpr hx), arsinhRatio_of_ne_zero hx, arsinh_neg,
      neg_div_neg_eq]

/-- Hyperbolic sine parametrization `arsinhRatio (sinh t) = sinh t / t` for `t ≠ 0`. -/
theorem arsinhRatio_sinh {t : ℝ} (ht : t ≠ 0) : arsinhRatio (sinh t) = sinh t / t := by
  rw [arsinhRatio_of_ne_zero (sinh_ne_zero.mpr ht), arsinh_sinh]

/-- Strict lower bound `1 < arsinhRatio x` for `x > 0`. -/
theorem one_lt_arsinhRatio_of_pos {x : ℝ} (hx : 0 < x) : 1 < arsinhRatio x := by
  rw [arsinhRatio_of_ne_zero hx.ne']
  have harsinh_pos : 0 < arsinh x := arsinh_pos_iff.mpr hx
  rw [one_lt_div harsinh_pos]
  calc
    arsinh x < sinh (arsinh x) := self_lt_sinh_iff.mpr harsinh_pos
    _ = x := sinh_arsinh x

/-- Global lower bound `1 ≤ arsinhRatio x` on `ℝ`. -/
theorem one_le_arsinhRatio (x : ℝ) : 1 ≤ arsinhRatio x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [← arsinhRatio_neg]; exact (one_lt_arsinhRatio_of_pos (neg_pos.mpr hx)).le
  · simp
  · exact (one_lt_arsinhRatio_of_pos hx).le

/-- Positivity `0 < arsinhRatio x` for `x ≥ 0`. -/
theorem arsinhRatio_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < arsinhRatio x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · exact lt_trans zero_lt_one (one_lt_arsinhRatio_of_pos hx_pos)

/-- Upper comparison `arsinhRatio x < x` whenever `sinh 1 < x`. -/
theorem arsinhRatio_lt_self {x : ℝ} (hx : sinh 1 < x) : arsinhRatio x < x := by
  have hx_pos : 0 < x := lt_trans (sinh_pos_iff.mpr zero_lt_one) hx
  have h_one_lt : 1 < arsinh x := by simpa [arsinh_sinh] using arsinh_lt_arsinh.mpr hx
  rw [arsinhRatio_of_ne_zero hx_pos.ne']
  exact div_lt_self hx_pos h_one_lt

private noncomputable def sinhDiv (t : ℝ) : ℝ := sinh t / t

private lemma one_lt_sinhDiv {t : ℝ} (ht : 0 < t) : 1 < sinhDiv t := by
  rw [sinhDiv, one_lt_div ht]; exact self_lt_sinh_iff.mpr ht

private lemma hasDerivAt_sinhDiv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt sinhDiv ((t * cosh t - sinh t) / t ^ 2) t := by
  change HasDerivAt (fun u ↦ sinh u / u) ((t * cosh t - sinh t) / t ^ 2) t
  convert (hasDerivAt_sinh t).div (hasDerivAt_id' t) ht using 1; ring

private lemma tanh_lt_self_of_pos {t : ℝ} (ht : 0 < t) : tanh t < t := by
  let f : ℝ → ℝ := fun x ↦ x - tanh x
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f x := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hdx : HasDerivAt f (1 - 1 / cosh x ^ 2) x := (hasDerivAt_id' x).sub (hasDerivAt_tanh x)
    rw [hdx.deriv, show 1 - 1 / cosh x ^ 2 = tanh x ^ 2 by linarith [one_sub_tanh_sq x]]
    exact sq_pos_of_pos (by simpa [tanh_zero] using tanh_strictMono hx)
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_id.sub continuous_tanh).continuousOn hderiv
  simpa [f, tanh_zero] using hmono (Set.mem_Ici.mpr le_rfl) ht.le ht

private lemma self_sub_tanh_le_cube_div_three {t : ℝ} (ht : 0 ≤ t) : t - tanh t ≤ t ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - (x - tanh x)
  have hcont : ContinuousOn f (Set.Ici 0) :=
    (((continuous_pow 3).div_const 3).sub (continuous_id.sub continuous_tanh)).continuousOn
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (x ^ 2 - (1 - 1 / cosh x ^ 2)) (interior (Set.Ici (0 : ℝ))) x := by
    intro x _
    have hdx : HasDerivAt f (x ^ 2 - (1 - 1 / cosh x ^ 2)) x := by
      convert ((hasDerivAt_pow 3 x).div_const 3).sub
        ((hasDerivAt_id' x).sub (hasDerivAt_tanh x)) using 1; ring
    exact hdx.hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ x ^ 2 - (1 - 1 / cosh x ^ 2) := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [show x ^ 2 - (1 - 1 / cosh x ^ 2) = (x - tanh x) * (x + tanh x) by
      linarith [one_sub_tanh_sq x]]
    exact mul_nonneg (sub_nonneg.mpr (tanh_lt_self_of_pos hx).le)
      (add_nonneg hx.le (tanh_nonneg_iff.mpr hx.le))
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
    (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [f] at hle; linarith [tanh_zero]

private lemma strictMonoOn_sinhDiv_Ioi : StrictMonoOn sinhDiv (Set.Ioi 0) := by
  have hcont : ContinuousOn sinhDiv (Set.Ioi 0) := fun t ht ↦
    (continuous_sinh.continuousAt.div continuous_id.continuousAt ht.ne').continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun t ht ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ht
  rw [(hasDerivAt_sinhDiv ht.ne').deriv]
  have hcosh_pos : 0 < cosh t := cosh_pos t
  have hnum : t * cosh t - sinh t = cosh t * (t - tanh t) := by
    rw [tanh_eq_sinh_div_cosh]; field_simp [hcosh_pos.ne']
  rw [hnum]
  exact div_pos (mul_pos hcosh_pos (sub_pos.mpr (tanh_lt_self_of_pos ht))) (sq_pos_of_pos ht)

/-- Continuity of `Real.arsinhRatio` on all of `ℝ`. -/
theorem continuous_arsinhRatio : Continuous arsinhRatio := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have harsinh_ne : Tendsto arsinh (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [arsinh_zero] using
          (continuous_arsinh.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz; simpa [arsinh_eq_zero_iff] using hz
    have hslope : Tendsto sinhDiv (𝓝[≠] 0) (𝓝 1) := by
      have hs := (hasDerivAt_sinh 0).tendsto_slope
      have hfun : slope sinh 0 = sinhDiv := by ext t; simp [slope_def_field, sinhDiv]
      rwa [hfun, cosh_zero] at hs
    have hlim : Tendsto arsinhRatio (𝓝[≠] 0) (𝓝 1) := by
      refine (hslope.comp harsinh_ne).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Function.comp_apply, sinhDiv, sinh_arsinh, ← arsinhRatio_of_ne_zero hz]
    have hcw : ContinuousWithinAt arsinhRatio {0}ᶜ 0 := by
      rw [ContinuousWithinAt, arsinhRatio_zero]; exact hlim
    exact continuousWithinAt_compl_self.mp hcw
  · have heq : arsinhRatio =ᶠ[𝓝 x] fun z ↦ z / arsinh z := by
      filter_upwards [eventually_ne_nhds hx] with z hz; exact arsinhRatio_of_ne_zero hz
    exact (continuous_id.continuousAt.div continuous_arsinh.continuousAt
      (arsinh_eq_zero_iff.not.mpr hx)).congr_of_eventuallyEq heq

/-- Continuity of `Real.arsinhRatio` on `[0, ∞)`. -/
theorem continuousOn_arsinhRatio_Ici : ContinuousOn arsinhRatio (Set.Ici 0) :=
  continuous_arsinhRatio.continuousOn

/-- Strict monotonicity of `Real.arsinhRatio` on `[0, ∞)`. -/
theorem strictMonoOn_arsinhRatio_Ici : StrictMonoOn arsinhRatio (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · simpa [arsinhRatio_zero] using one_lt_arsinhRatio_of_pos hxy
  · have hy_pos : 0 < y := hx_pos.trans hxy
    have hrewrite : ∀ z : ℝ, 0 < z → arsinhRatio z = sinhDiv (arsinh z) := fun z hz ↦ by
      rw [arsinhRatio_of_ne_zero hz.ne', sinhDiv, sinh_arsinh]
    rw [hrewrite x hx_pos, hrewrite y hy_pos]
    exact strictMonoOn_sinhDiv_Ioi (arsinh_pos_iff.mpr hx_pos) (arsinh_pos_iff.mpr hy_pos)
      (arsinh_lt_arsinh.mpr hxy)

/-- Monotonicity of `Real.arsinhRatio` on `[0, ∞)`. -/
theorem monotoneOn_arsinhRatio_Ici : MonotoneOn arsinhRatio (Set.Ici 0) :=
  strictMonoOn_arsinhRatio_Ici.monotoneOn

/-! ### Iterated arsinh ratio $p(x)$ and difference $r(x) = p(x) - q(x)$ -/

/-- The iterated inverse hyperbolic sine ratio $p(x) = x / \mathrm{arsinh}(q(x))$ for $x \ne 0$,
extended continuously by $0$ at $x = 0$. -/
noncomputable def iterArsinhRatio (x : ℝ) : ℝ :=
  if x = 0 then 0 else x / arsinh (arsinhRatio x)

/-- Definitional unfolding of `Real.iterArsinhRatio`. -/
theorem iterArsinhRatio_def (x : ℝ) :
    iterArsinhRatio x = if x = 0 then 0 else x / arsinh (arsinhRatio x) :=
  rfl

/-- Origin value `iterArsinhRatio 0 = 0`. -/
@[simp, grind =]
theorem iterArsinhRatio_zero : iterArsinhRatio 0 = 0 := by
  simp [iterArsinhRatio_def]

/-- Away from `0`, `iterArsinhRatio x = x / arsinh (arsinhRatio x)`. -/
theorem iterArsinhRatio_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    iterArsinhRatio x = x / arsinh (arsinhRatio x) := by
  simp [iterArsinhRatio_def, hx]

/-- Global quotient identity `iterArsinhRatio x = x / arsinh (arsinhRatio x)` valid at `0` as
well. -/
theorem iterArsinhRatio_eq_div (x : ℝ) : iterArsinhRatio x = x / arsinh (arsinhRatio x) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact iterArsinhRatio_of_ne_zero hx

/-- Odd parity `iterArsinhRatio (-x) = -iterArsinhRatio x`. -/
@[simp, grind =]
theorem iterArsinhRatio_neg (x : ℝ) : iterArsinhRatio (-x) = -iterArsinhRatio x := by
  rw [iterArsinhRatio_eq_div, iterArsinhRatio_eq_div, arsinhRatio_neg, neg_div]

private lemma arsinh_arsinhRatio_pos (x : ℝ) : 0 < arsinh (arsinhRatio x) :=
  arsinh_pos_iff.mpr (lt_of_lt_of_le zero_lt_one (one_le_arsinhRatio x))

/-- Strict positivity `0 < iterArsinhRatio x` for `x > 0`. -/
theorem iterArsinhRatio_pos {x : ℝ} (hx : 0 < x) : 0 < iterArsinhRatio x := by
  rw [iterArsinhRatio_of_ne_zero hx.ne']; exact div_pos hx (arsinh_arsinhRatio_pos x)

/-- Continuity of `Real.iterArsinhRatio` on `ℝ`. -/
theorem continuous_iterArsinhRatio : Continuous iterArsinhRatio := by
  rw [show iterArsinhRatio = fun x ↦ x / arsinh (arsinhRatio x) from funext iterArsinhRatio_eq_div]
  exact continuous_id.div (continuous_arsinh.comp continuous_arsinhRatio)
    fun x ↦ (arsinh_arsinhRatio_pos x).ne'

/-- Continuity of `Real.iterArsinhRatio` on `[0, ∞)`. -/
theorem continuousOn_iterArsinhRatio_Ici : ContinuousOn iterArsinhRatio (Set.Ici 0) :=
  continuous_iterArsinhRatio.continuousOn

/-- The difference $r(x) = p(x) - q(x)$ between the iterated and primary arsinh ratios. -/
noncomputable def iterArsinhRatioSub (x : ℝ) : ℝ :=
  iterArsinhRatio x - arsinhRatio x

/-- Definitional unfolding of `Real.iterArsinhRatioSub`. -/
theorem iterArsinhRatioSub_def (x : ℝ) :
    iterArsinhRatioSub x = iterArsinhRatio x - arsinhRatio x :=
  rfl

/-- Origin value `iterArsinhRatioSub 0 = -1`. -/
@[simp, grind =]
theorem iterArsinhRatioSub_zero : iterArsinhRatioSub 0 = -1 := by
  simp [iterArsinhRatioSub_def]

/-- Continuity of `Real.iterArsinhRatioSub` on `ℝ`. -/
theorem continuous_iterArsinhRatioSub : Continuous iterArsinhRatioSub :=
  continuous_iterArsinhRatio.sub continuous_arsinhRatio

/-- Continuity of `Real.iterArsinhRatioSub` on `[0, ∞)`. -/
theorem continuousOn_iterArsinhRatioSub_Ici : ContinuousOn iterArsinhRatioSub (Set.Ici 0) :=
  continuous_iterArsinhRatioSub.continuousOn

private lemma tanh_gt_of_exp_gt (a r : ℝ)
    (hexp : (1 + r) / (1 - r) < exp (2 * a)) (hr : r < 1) : r < tanh a := by
  rw [tanh_eq, lt_div_iff₀ (add_pos (exp_pos a) (exp_pos (-a)))]
  have h2a : exp (a + a) = exp (2 * a) := by congr 1; ring
  have h0 : exp (-a + a) = 1 := by simp
  have hmul : (exp a - exp (-a)) * exp a = exp (2 * a) - 1 := by
    rw [sub_mul, ← exp_add, ← exp_add, h2a, h0]
  have hadd : (exp a + exp (-a)) * exp a = exp (2 * a) + 1 := by
    rw [add_mul, ← exp_add, ← exp_add, h2a, h0]
  have h1 : 1 + r < exp (2 * a) * (1 - r) := (div_lt_iff₀ (sub_pos.mpr hr)).mp hexp
  have hlt : r * (exp a + exp (-a)) * exp a < (exp a - exp (-a)) * exp a := by
    rw [hmul, mul_assoc, hadd]; linarith
  exact lt_of_mul_lt_mul_right hlt (exp_pos a).le

private lemma sinh_bounds_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    (6 : ℝ) / 7 * exp u < 2 * sinh u ∧ 2 * sinh u < exp u := by
  have hexp1 : (2.71 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have hexp2 : (7 : ℝ) < exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    linarith [show (2.71 : ℝ) * 2.71 < exp 1 * exp 1 by gcongr]
  have hexp2_inv : exp (-2) < 1 / 7 := by
    rw [exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hexp2
  have hexp_neg : exp (-2 * u) < 1 / 7 :=
    lt_of_le_of_lt (exp_le_exp.mpr (by linarith)) hexp2_inv
  have hmul : exp u * exp (-2 * u) = exp (-u) := by rw [← exp_add]; ring_nf
  have h1 : 2 * sinh u = exp u * (1 - exp (-2 * u)) := by
    calc 2 * sinh u = exp u - exp (-u) := by rw [sinh_eq]; ring
      _ = exp u * (1 - exp (-2 * u)) := by rw [mul_sub, mul_one, hmul]
  refine ⟨?_, by rw [sinh_eq]; linarith [exp_pos (-u)]⟩
  rw [h1, mul_comm (exp u)]; exact mul_lt_mul_of_pos_right (by linarith) (exp_pos u)

private lemma iter_deriv_factor_lt_one_small {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - tanh t / t) *
        (arsinh (sinhDiv t) / t + tanh (arsinh (sinhDiv t)) / arsinh (sinhDiv t)) < 1 := by
  set s : ℝ := arsinh (sinhDiv t)
  have hs_pos : 0 < s := arsinh_pos_iff.mpr (lt_trans zero_lt_one (one_lt_sinhDiv ht0))
  have hs_le_one : s ≤ 1 := by
    have hq : sinhDiv t ≤ sinh 1 := by
      have h1 : sinhDiv 1 = sinh 1 := by simp [sinhDiv]
      rw [← h1]; exact strictMonoOn_sinhDiv_Ioi.monotoneOn ht0 zero_lt_one ht1
    simpa [s, arsinh_sinh] using arsinh_le_arsinh.mpr hq
  have h1_pos : 0 < 1 - tanh t / t := sub_pos.mpr ((div_lt_one ht0).mpr (tanh_lt_self_of_pos ht0))
  have h1_le : 1 - tanh t / t ≤ t ^ 2 / 3 := by
    rw [show 1 - tanh t / t = (t - tanh t) / t by field_simp, div_le_iff₀ ht0]
    linarith [self_sub_tanh_le_cube_div_three ht0.le, show t ^ 3 / 3 = t ^ 2 / 3 * t by ring]
  have h2_lt : s / t + tanh s / s < 1 / t + 1 := by
    have hst : s / t ≤ 1 / t := div_le_div_of_nonneg_right hs_le_one ht0.le
    have htanh : tanh s / s < 1 := (div_lt_one hs_pos).mpr (tanh_lt_self_of_pos hs_pos)
    linarith
  have hprod : (1 - tanh t / t) * (s / t + tanh s / s) < (t + t ^ 2) / 3 := by
    rw [show (t + t ^ 2) / 3 = t ^ 2 / 3 * (1 / t + 1) by field_simp]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h2_lt h1_pos)
      (mul_le_mul_of_nonneg_right h1_le (by positivity))
  have hsq : t ^ 2 ≤ t := by rw [sq]; simpa using mul_le_mul_of_nonneg_left ht1 ht0.le
  linarith

private lemma iter_deriv_factor_lt_one_mid {t : ℝ} (ht1 : 1 ≤ t) (ht32 : t ≤ 3 / 2) :
    (1 - tanh t / t) *
        (arsinh (sinhDiv t) / t + tanh (arsinh (sinhDiv t)) / arsinh (sinhDiv t)) < 1 := by
  set s : ℝ := arsinh (sinhDiv t)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hs_pos : 0 < s := arsinh_pos_iff.mpr (lt_trans zero_lt_one (one_lt_sinhDiv ht0))
  have hs_le_t : s ≤ t := by
    have hq : sinhDiv t ≤ sinh t := div_le_self (sinh_nonneg_iff.mpr ht0.le) ht1
    simpa [s, arsinh_sinh] using arsinh_le_arsinh.mpr hq
  have htanh_gt : 3 / 4 < tanh t := by
    have hexp1 : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
    have hexp2 : (7 : ℝ) < exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      linarith [show (2.7 : ℝ) * 2.7 < exp 1 * exp 1 by gcongr]
    exact lt_of_lt_of_le (tanh_gt_of_exp_gt 1 (3 / 4) (by linarith) (by norm_num))
      (tanh_strictMono.monotone ht1)
  have h1_pos : 0 < 1 - tanh t / t := sub_pos.mpr ((div_lt_one ht0).mpr (tanh_lt_self_of_pos ht0))
  have h1_lt : 1 - tanh t / t < 1 / 2 := by
    have hdiv : 1 / 2 < tanh t / t := (lt_div_iff₀ ht0).mpr (by linarith); linarith
  have h2_pos : 0 < s / t + tanh s / s :=
    add_pos (div_pos hs_pos ht0)
      (div_pos (by simpa [tanh_zero] using tanh_strictMono hs_pos) hs_pos)
  have h2_lt : s / t + tanh s / s < 2 := by
    have hst : s / t ≤ 1 := (div_le_one ht0).mpr hs_le_t
    have htanh : tanh s / s < 1 := (div_lt_one hs_pos).mpr (tanh_lt_self_of_pos hs_pos)
    linarith
  calc (1 - tanh t / t) * (s / t + tanh s / s)
      < (1 / 2) * (s / t + tanh s / s) := mul_lt_mul_of_pos_right h1_lt h2_pos
    _ < 1 := by linarith

private lemma iter_deriv_factor_lt_one_large_poly {t L : ℝ} (ht : 3 / 2 ≤ t)
    (hL0 : 2 / 5 < L) (hL1 : L < t / 3 + 1 / 5) :
    0 < t ^ 2 * (t - L - 1 / 5) - (t - 9 / 10) * ((t - L) ^ 2 + t - 1 / 25) := by
  let P : ℝ → ℝ → ℝ := fun t L ↦
    t ^ 2 * (t - L - 1 / 5) - (t - 9 / 10) * ((t - L) ^ 2 + t - 1 / 25)
  change 0 < P t L
  set L₀ : ℝ := 2 / 5; set L₁ : ℝ := t / 3 + 1 / 5; set x : ℝ := t - 3 / 2
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  have hdiff : 0 < L₁ - L₀ := by dsimp [L₀, L₁]; linarith
  have hP0 : 0 < P t L₀ := by
    rw [show P t L₀ = 423 / 1000 + 9 / 25 * x + 1 / 10 * x ^ 2 by dsimp [P, L₀, x]; ring]
    positivity
  have hP1 : 0 < P t L₁ := by
    rw [show P t L₁ = 2 / 9 * x ^ 3 + 4 / 15 * (x - 3 / 40) ^ 2 + 177 / 2000 by
      dsimp [P, L₁, x]; ring]
    positivity
  have hcomb : (L₁ - L₀) * P t L = (L₁ - L) * P t L₀ + (L - L₀) * P t L₁ +
      (L₁ - L₀) * (t - 9 / 10) * (L - L₀) * (L₁ - L) := by dsimp [P]; ring
  have hmul : 0 < (L₁ - L₀) * P t L := by
    rw [hcomb]
    have ht910 : 0 ≤ t - 9 / 10 := by linarith
    have hLL0 : 0 < L - L₀ := sub_pos.mpr hL0
    have hL1L : 0 < L₁ - L := sub_pos.mpr hL1
    positivity
  exact pos_of_mul_pos_right hmul hdiff.le

private lemma iter_deriv_factor_lt_one_large {t : ℝ} (ht : 3 / 2 ≤ t) :
    (1 - tanh t / t) *
        (arsinh (sinhDiv t) / t + tanh (arsinh (sinhDiv t)) / arsinh (sinhDiv t)) < 1 := by
  set s : ℝ := arsinh (sinhDiv t)
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hs_ge_one : 1 ≤ s := by
    have hq : sinh 1 ≤ sinhDiv t := by
      have h1 : sinhDiv 1 = sinh 1 := by simp [sinhDiv]
      rw [← h1]; exact strictMonoOn_sinhDiv_Ioi.monotoneOn zero_lt_one ht0 ht1
    simpa [s, arsinh_sinh] using arsinh_le_arsinh.mpr hq
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge_one
  have hL0 : 2 / 5 < log t := by
    have hlog32 : 2 / 5 < log (3 / 2) := by
      rw [log_div (by norm_num) (by norm_num)]; linarith [log_three_gt_d9, log_two_lt_d9]
    exact lt_of_lt_of_le hlog32 (log_le_log (by norm_num) ht)
  have hL1 : log t < t / 3 + 1 / 5 := by
    have hsub := log_le_sub_one_of_pos (div_pos ht0 (by norm_num : (0 : ℝ) < 3))
    rw [log_div ht0.ne' (by norm_num)] at hsub; linarith [log_three_lt_d9]
  have hs_bounds : t - log t - 1 / 5 < s ∧ s < t - log t + 1 / 5 := by
    have hst := sinh_bounds_of_one_le ht1; have hss := sinh_bounds_of_one_le hs_ge_one
    have h2q : 2 * sinh s = 2 * sinh t / t := by rw [sinh_arsinh, sinhDiv]; ring
    have hexp_15 : (6 : ℝ) / 5 < exp (1 / 5) := by
      have h := add_one_lt_exp (show (1 : ℝ) / 5 ≠ 0 by norm_num); linarith
    have hexp_neg15 : exp (-1 / 5) < 6 / 7 := by
      rw [show (-1 : ℝ) / 5 = -(1 / 5) by ring, exp_neg]
      linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 6 / 5) hexp_15]
    have hpow_eq : ∀ a : ℝ, exp a * (exp t / t) = exp (t - log t + a) := fun a ↦ by
      rw [← exp_log ht0, ← exp_sub, ← exp_add]; simp [exp_log ht0]; ring_nf
    have hexp_u : exp s < exp (t - log t + 1 / 5) := by
      calc exp s < (7 / 6) * (2 * sinh s) := by linarith [hss.1]
        _ = (7 / 6) * (2 * sinh t / t) := by rw [h2q]
        _ < (7 / 6) * (exp t / t) :=
            mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hst.2 ht0) (by norm_num)
        _ < exp (1 / 5) * (exp t / t) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos (exp_pos t) ht0)
        _ = exp (t - log t + 1 / 5) := hpow_eq (1 / 5)
    have hexp_l : exp (t - log t - 1 / 5) < exp s := by
      calc exp (t - log t - 1 / 5) = exp (-1 / 5) * (exp t / t) := by
            rw [show t - log t - 1 / 5 = t - log t + (-1 / 5) by ring, ← hpow_eq (-1 / 5)]
        _ < (6 / 7) * (exp t / t) :=
            mul_lt_mul_of_pos_right hexp_neg15 (div_pos (exp_pos t) ht0)
        _ = ((6 / 7) * exp t) / t := by ring
        _ < (2 * sinh t) / t := div_lt_div_of_pos_right hst.1 ht0
        _ = 2 * sinh s := by rw [h2q]
        _ < exp s := hss.2
    exact ⟨exp_lt_exp.mp hexp_l, exp_lt_exp.mp hexp_u⟩
  set u : ℝ := t - log t
  have hu_pos : 0 < u - 1 / 5 := by dsimp [u]; linarith
  have hu_add : 0 < u + 1 / 5 := by linarith
  have h1_pos : 0 < 1 - tanh t / t := sub_pos.mpr ((div_lt_one ht0).mpr (tanh_lt_self_of_pos ht0))
  have h1_lt : 1 - tanh t / t < 1 - 9 / (10 * t) := by
    have hexp1 : (2.71 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
    have hexp3 : (19 : ℝ) < exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
      linarith [show (2.71 : ℝ) * 2.71 * 2.71 < exp 1 * exp 1 * exp 1 by gcongr]
    have htanh := lt_of_lt_of_le
      (tanh_gt_of_exp_gt (3 / 2) (9 / 10) (by linarith) (by norm_num))
      (tanh_strictMono.monotone ht)
    have hdiv : 9 / (10 * t) < tanh t / t := by
      rw [show (9 : ℝ) / (10 * t) = (9 / 10) / t by ring]; exact div_lt_div_of_pos_right htanh ht0
    linarith
  have h2_lt : s / t + tanh s / s < (u + 1 / 5) / t + 1 / (u - 1 / 5) := by
    have ha : s / t < (u + 1 / 5) / t := div_lt_div_of_pos_right hs_bounds.2 ht0
    have hb : tanh s / s < 1 / (u - 1 / 5) := lt_trans
      (div_lt_div_of_pos_right (tanh_lt_one s) hs_pos) (one_div_lt_one_div_of_lt hu_pos hs_bounds.1)
    linarith
  have hrhs_pos : 0 < (u + 1 / 5) / t + 1 / (u - 1 / 5) := by positivity
  have hprod := lt_trans (mul_lt_mul_of_pos_left h2_lt h1_pos)
    (mul_lt_mul_of_pos_right h1_lt hrhs_pos)
  have hA : 1 - 9 / (10 * t) = (t - 9 / 10) / t := by
    rw [one_sub_div (by positivity : 10 * t ≠ 0)]; ring
  have hB : (u + 1 / 5) / t + 1 / (u - 1 / 5) = (u ^ 2 + t - 1 / 25) / (t * (u - 1 / 5)) := by
    rw [div_add_div _ _ ht0.ne' hu_pos.ne']; ring
  have hrhs_lt : (1 - 9 / (10 * t)) * ((u + 1 / 5) / t + 1 / (u - 1 / 5)) < 1 := by
    rw [hA, hB, div_mul_div_comm, show t * (t * (u - 1 / 5)) = t ^ 2 * (u - 1 / 5) by ring,
      div_lt_one (mul_pos (sq_pos_of_pos ht0) hu_pos)]
    linarith [iter_deriv_factor_lt_one_large_poly ht hL0 hL1]
  exact lt_trans hprod hrhs_lt

private lemma iter_deriv_factor_lt_one {t : ℝ} (ht : 0 < t) :
    (1 - tanh t / t) *
        (arsinh (sinhDiv t) / t + tanh (arsinh (sinhDiv t)) / arsinh (sinhDiv t)) < 1 := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact iter_deriv_factor_lt_one_small ht ht1
  · rcases le_or_gt t (3 / 2) with ht32 | ht32
    · exact iter_deriv_factor_lt_one_mid ht1.le ht32
    · exact iter_deriv_factor_lt_one_large ht32.le

private lemma hasDerivAt_iterR {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ sinh u / arsinh (sinhDiv u) - sinhDiv u)
      ((cosh t / arsinh (sinhDiv t)) *
        (1 - (1 - tanh t / t) *
          (arsinh (sinhDiv t) / t + tanh (arsinh (sinhDiv t)) / arsinh (sinhDiv t)))) t := by
  have hQ : HasDerivAt sinhDiv ((t * cosh t - sinh t) / t ^ 2) t := hasDerivAt_sinhDiv ht.ne'
  have hs_pos : 0 < arsinh (sinhDiv t) :=
    arsinh_pos_iff.mpr (lt_trans zero_lt_one (one_lt_sinhDiv ht))
  have hs : HasDerivAt (fun u ↦ arsinh (sinhDiv u))
      ((t * cosh t - sinh t) / (t ^ 2 * cosh (arsinh (sinhDiv t)))) t := by
    have h1 := hQ.arsinh; simp only [smul_eq_mul] at h1
    rw [← cosh_arsinh (sinhDiv t)] at h1; convert h1 using 1; ring
  convert ((hasDerivAt_sinh t).div hs hs_pos.ne').sub hQ using 1
  have hcosh_t : cosh t ≠ 0 := (cosh_pos t).ne'
  have hcosh_s : cosh (arsinh (sinhDiv t)) ≠ 0 := (cosh_pos _).ne'
  have hsinh_s : sinh (arsinh (sinhDiv t)) = sinh t / t := by rw [sinh_arsinh, sinhDiv]
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, hsinh_s]
  field_simp [ht.ne', hs_pos.ne', hcosh_t, hcosh_s]; ring

private lemma strictMonoOn_iterR_Ioi :
    StrictMonoOn (fun u ↦ sinh u / arsinh (sinhDiv u) - sinhDiv u) (Set.Ioi 0) := by
  let R : ℝ → ℝ := fun u ↦ sinh u / arsinh (sinhDiv u) - sinhDiv u
  have hcont : ContinuousOn R (Set.Ioi 0) := fun t ht ↦ by
    rw [mem_Ioi] at ht
    have hs_pos : 0 < arsinh (sinhDiv t) :=
      arsinh_pos_iff.mpr (lt_trans zero_lt_one (one_lt_sinhDiv ht))
    have hQ : ContinuousAt sinhDiv t :=
      continuous_sinh.continuousAt.div continuous_id.continuousAt ht.ne'
    exact ((continuous_sinh.continuousAt.div (continuous_arsinh.continuousAt.comp hQ)
      hs_pos.ne').sub hQ).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun t ht ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ht; rw [(hasDerivAt_iterR ht).deriv]
  have hs_pos : 0 < arsinh (sinhDiv t) :=
    arsinh_pos_iff.mpr (lt_trans zero_lt_one (one_lt_sinhDiv ht))
  exact mul_pos (div_pos (cosh_pos t) hs_pos) (sub_pos.mpr (iter_deriv_factor_lt_one ht))

/-- Strict monotonicity of `Real.iterArsinhRatioSub` on `[0, ∞)`. -/
theorem strictMonoOn_iterArsinhRatioSub_Ici : StrictMonoOn iterArsinhRatioSub (Set.Ici 0) := by
  have hIoi : StrictMonoOn iterArsinhRatioSub (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hrewrite : ∀ z : ℝ, 0 < z → iterArsinhRatioSub z =
        sinh (arsinh z) / arsinh (sinhDiv (arsinh z)) - sinhDiv (arsinh z) := fun z hz ↦ by
      simp only [iterArsinhRatioSub_def, iterArsinhRatio_of_ne_zero hz.ne',
        arsinhRatio_of_ne_zero hz.ne', sinhDiv, sinh_arsinh]
    rw [hrewrite x hx, hrewrite y hy]
    exact strictMonoOn_iterR_Ioi (arsinh_pos_iff.mpr hx) (arsinh_pos_iff.mpr hy)
      (arsinh_lt_arsinh.mpr hxy)
  intro x hx y hy hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hy2_pos : 0 < y / 2 := half_pos hxy
    have hle : iterArsinhRatioSub 0 ≤ iterArsinhRatioSub (y / 2) := by
      have htend : Tendsto iterArsinhRatioSub (𝓝[>] 0) (𝓝 (iterArsinhRatioSub 0)) :=
        continuous_iterArsinhRatioSub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hy2_pos] with z hz; exact (hIoi hz.1 hy2_pos hz.2).le
    exact lt_of_le_of_lt hle (hIoi hy2_pos (hx.trans_lt hxy) (half_lt_self hxy))
  · exact hIoi hx_pos (hx_pos.trans hxy) hxy

/-- Monotonicity of `Real.iterArsinhRatioSub` on `[0, ∞)`. -/
theorem monotoneOn_iterArsinhRatioSub_Ici : MonotoneOn iterArsinhRatioSub (Set.Ici 0) :=
  strictMonoOn_iterArsinhRatioSub_Ici.monotoneOn

/-- Strict monotonicity of `Real.iterArsinhRatio` on `[0, ∞)`. -/
theorem strictMonoOn_iterArsinhRatio_Ici : StrictMonoOn iterArsinhRatio (Set.Ici 0) := by
  intro x hx y hy hxy
  have heq : ∀ z : ℝ, iterArsinhRatio z = iterArsinhRatioSub z + arsinhRatio z := fun z ↦ by
    rw [iterArsinhRatioSub_def]; ring
  rw [heq x, heq y]
  exact add_lt_add (strictMonoOn_iterArsinhRatioSub_Ici hx hy hxy)
    (strictMonoOn_arsinhRatio_Ici hx hy hxy)

/-- Monotonicity of `Real.iterArsinhRatio` on `[0, ∞)`. -/
theorem monotoneOn_iterArsinhRatio_Ici : MonotoneOn iterArsinhRatio (Set.Ici 0) :=
  strictMonoOn_iterArsinhRatio_Ici.monotoneOn

/-! ### Hyperbolic comparison $\sinh t \ge t \sinh((2/\pi) t)$ -/

private lemma sinh_sub_mul_sinh_eq (t : ℝ) :
    sinh t - t * sinh (2 / π * t) =
      (exp ((1 - 2 / π) * t) - t) * sinh (2 / π * t) +
        exp (-(2 / π) * t) * sinh ((1 - 2 / π) * t) := by
  have hexp_pos : exp t = exp (2 / π * t) * exp ((1 - 2 / π) * t) := by
    rw [← exp_add]; congr 1; ring
  have hexp_neg : exp (-t) = exp (-(2 / π * t)) * exp (-((1 - 2 / π) * t)) := by
    rw [← exp_add]; congr 1; ring
  rw [sinh_eq, sinh_eq, sinh_eq, hexp_pos, hexp_neg, show -(2 / π) * t = -(2 / π * t) by ring]; ring

private lemma one_sub_two_div_pi_pos : 0 < 1 - 2 / π := by
  rw [sub_pos, div_lt_one pi_pos]; linarith [pi_gt_three]

private lemma g_pi_log_two_bounds :
    0 < exp ((1 - 2 / π) * (π * log 2)) - π * log 2 ∧
      (1 - 2 / π) * exp ((1 - 2 / π) * (π * log 2)) ≤ 1 := by
  have heq : exp ((1 - 2 / π) * (π * log 2)) = 2 * exp ((π - 3) * log 2) := by
    rw [show (1 - 2 / π) * (π * log 2) = log 2 + (π - 3) * log 2 by
      field_simp [pi_ne_zero]; ring, exp_add, exp_log (by norm_num)]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4; have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hlog_lo : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hlog_hi : log 2 < (0.6931471808 : ℝ) := log_two_lt_d9
  have hmul_lo : (0.1415 : ℝ) * 0.693147 < (π - 3) * log 2 := by gcongr <;> linarith
  have hmul_hi : (π - 3) * log 2 < (0.1416 : ℝ) * 0.693148 := by gcongr <;> linarith
  have hpi_log_hi : π * log 2 < (3.1416 : ℝ) * 0.6931471808 :=
    mul_lt_mul'' hpi_hi hlog_hi pi_pos.le (log_nonneg (by norm_num))
  rw [heq]
  refine ⟨by linarith [add_one_le_exp ((π - 3) * log 2)], ?_⟩
  have h1 : 1 - (π - 3) * log 2 ≤ exp (-((π - 3) * log 2)) := by
    linarith [add_one_le_exp (-((π - 3) * log 2))]
  have hmul : exp ((π - 3) * log 2) * (1 - (π - 3) * log 2) ≤ 1 := by
    calc exp ((π - 3) * log 2) * (1 - (π - 3) * log 2)
        ≤ exp ((π - 3) * log 2) * exp (-((π - 3) * log 2)) :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have h910 : (9 : ℝ) / 10 * exp ((π - 3) * log 2) ≤
      exp ((π - 3) * log 2) * (1 - (π - 3) * log 2) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hprod : (1 - 2 / π) * 20 / 9 ≤ 1 := by
    rw [one_sub_div pi_ne_zero, div_mul_eq_mul_div, div_div, div_le_one (by positivity)]; linarith
  calc (1 - 2 / π) * (2 * exp ((π - 3) * log 2))
      ≤ (1 - 2 / π) * (2 * (10 / 9)) :=
        mul_le_mul_of_nonneg_left (by linarith) one_sub_two_div_pi_pos.le
    _ ≤ 1 := by linarith

private lemma g_pi_log_three_bounds :
    0 < exp ((1 - 2 / π) * (π * log 3)) - π * log 3 ∧
      1 ≤ (1 - 2 / π) * exp ((1 - 2 / π) * (π * log 3)) := by
  have heq : exp ((1 - 2 / π) * (π * log 3)) = 3 * exp ((π - 3) * log 3) := by
    rw [show (1 - 2 / π) * (π * log 3) = log 3 + (π - 3) * log 3 by
      field_simp [pi_ne_zero]; ring, exp_add, exp_log (by norm_num)]
  have hexp : 1 + (π - 3) * log 3 ≤ exp ((π - 3) * log 3) := by
    linarith [add_one_le_exp ((π - 3) * log 3)]
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4; have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hlog_lo : (1.0986122885 : ℝ) < log 3 := log_three_gt_d9
  have hlog_hi : log 3 < (1.0986122888 : ℝ) := log_three_lt_d9
  have hmul_lo : (0.1415 : ℝ) * 1.098612 < (π - 3) * log 3 := by gcongr <;> linarith
  have hpi_log_hi : π * log 3 < (3.1416 : ℝ) * 1.0986122888 :=
    mul_lt_mul'' hpi_hi hlog_hi pi_pos.le (log_nonneg (by norm_num))
  rw [heq]; refine ⟨by linarith, ?_⟩
  rw [one_sub_div pi_ne_zero, div_mul_eq_mul_div, one_le_div pi_pos]
  have h1 : (1.1415 : ℝ) * (3 * (1 + 0.1415 * 1.098612)) ≤
      (π - 2) * (3 * (1 + (π - 3) * log 3)) := by gcongr <;> linarith
  have h2 : (π - 2) * (3 * (1 + (π - 3) * log 3)) ≤ (π - 2) * (3 * exp ((π - 3) * log 3)) := by
    gcongr; linarith
  linarith

private lemma h_antitoneOn_Ici_pi_log_two :
    AntitoneOn (fun t ↦ exp (-(2 / π) * t) * sinh ((1 - 2 / π) * t)) (Set.Ici (π * log 2)) := by
  let a : ℝ := (4 - π) / π
  let h : ℝ → ℝ := fun t ↦ (exp (-a * t) - exp (-t)) / 2
  have heq : (fun t ↦ exp (-(2 / π) * t) * sinh ((1 - 2 / π) * t)) = h := by
    ext t
    have h1 : exp (-(2 / π) * t) * exp ((1 - 2 / π) * t) = exp (-a * t) := by
      rw [← exp_add]; congr 1; dsimp [a]; field_simp [pi_ne_zero]; ring
    have h2 : exp (-(2 / π) * t) * exp (-((1 - 2 / π) * t)) = exp (-t) := by
      rw [← exp_add]; congr 1; field_simp [pi_ne_zero]; ring
    rw [sinh_eq]; dsimp [h]; linear_combination (1 / 2) * h1 - (1 / 2) * h2
  rw [heq]
  have hderiv : ∀ t ∈ interior (Set.Ici (π * log 2)),
      HasDerivWithinAt h ((exp (-t) - a * exp (-a * t)) / 2)
        (interior (Set.Ici (π * log 2))) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).const_mul (-a)).exp
    have h2 := ((hasDerivAt_id' t).const_mul (-1 : ℝ)).exp
    have hsub : HasDerivAt h ((exp (-a * t) * (-a * 1) - exp (-1 * t) * (-1 * 1)) / 2) t :=
      ((h1.sub h2).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp [h]; simp)
    exact (hsub.congr_deriv (by simp only [neg_one_mul]; ring)).hasDerivWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ici (π * log 2)), (exp (-t) - a * exp (-a * t)) / 2 ≤ 0 := by
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have hexp_base : exp (2 * (1 - 2 / π) * (π * log 2)) = 4 * exp (2 * (π - 3) * log 2) := by
      rw [show 2 * (1 - 2 / π) * (π * log 2) = log 4 + 2 * (π - 3) * log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; field_simp [pi_ne_zero]; ring,
        exp_add, exp_log (by norm_num)]
    have hexp_2dt : 4 * (1 + 2 * (π - 3) * log 2) ≤ exp (2 * (1 - 2 / π) * t) := by
      have hle := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le
        (mul_nonneg zero_le_two one_sub_two_div_pi_pos.le))
      linarith [hexp_base, add_one_le_exp (2 * (π - 3) * log 2)]
    have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4; have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
    have hlog_lo : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
    have hu : (0.1415 : ℝ) * 0.693 < (π - 3) * log 2 := by gcongr <;> linarith
    have hexp_num : (4.784 : ℝ) < exp (2 * (1 - 2 / π) * t) := by linarith
    have h4lt : π < exp (2 * (1 - 2 / π) * t) * (4 - π) :=
      lt_of_le_of_lt (by linarith) (mul_lt_mul_of_pos_right hexp_num (by linarith))
    have hgt : 1 ≤ a * exp (2 * (1 - 2 / π) * t) := by
      dsimp [a]; rw [div_mul_eq_mul_div, one_le_div pi_pos]; linarith
    have hmul : exp (-t) * exp (2 * (1 - 2 / π) * t) = exp (-a * t) := by
      rw [← exp_add]; congr 1; dsimp [a]; field_simp [pi_ne_zero]; ring
    have hle : exp (-t) ≤ a * exp (-a * t) := by
      calc exp (-t) = exp (-t) * 1 := (mul_one _).symm
        _ ≤ exp (-t) * (a * exp (2 * (1 - 2 / π) * t)) :=
            mul_le_mul_of_nonneg_left hgt (exp_pos (-t)).le
        _ = a * exp (-a * t) := by rw [← hmul]; ring
    linarith
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (by dsimp [h]; fun_prop) hderiv hnonpos

private lemma exp_mul_sub_ge (d t t₀ : ℝ) :
    exp (d * t₀) + d * exp (d * t₀) * (t - t₀) ≤ exp (d * t) := by
  have hlin := mul_le_mul_of_nonneg_left (add_one_le_exp (d * (t - t₀))) (exp_pos (d * t₀)).le
  have hexp : exp (d * t₀) * exp (d * (t - t₀)) = exp (d * t) := by
    rw [← exp_add]; congr 1; ring
  rw [hexp, mul_add, mul_one] at hlin
  linarith [show exp (d * t₀) * (d * (t - t₀)) = d * exp (d * t₀) * (t - t₀) by ring]

private lemma hh_pi_log_three_lb :
    (0.1739 : ℝ) < exp (-(2 / π) * (π * log 3)) * sinh ((1 - 2 / π) * (π * log 3)) := by
  have hexp_neg : exp (-(2 / π) * (π * log 3)) = 1 / 9 := by
    rw [show -(2 / π) * (π * log 3) = -(log 9) by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; field_simp [pi_ne_zero]; ring,
      exp_neg, exp_log (by norm_num)]
    norm_num
  have hexp3 : exp ((1 - 2 / π) * (π * log 3)) = 3 * exp ((π - 3) * log 3) := by
    rw [show (1 - 2 / π) * (π * log 3) = log 3 + (π - 3) * log 3 by
      field_simp [pi_ne_zero]; ring, exp_add, exp_log (by norm_num)]
  have hsinh_eq : sinh ((1 - 2 / π) * (π * log 3)) =
      (3 * exp ((π - 3) * log 3) - (1 / 3) * exp (-((π - 3) * log 3))) / 2 := by
    rw [sinh_eq, exp_neg, hexp3, mul_inv, ← exp_neg]; ring
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hlog_lo : (1.0986122885 : ℝ) < log 3 := log_three_gt_d9
  have hmul_lo : (0.1415 : ℝ) * 1.0986 < (π - 3) * log 3 := by gcongr <;> linarith
  have h1 : 1 + (π - 3) * log 3 ≤ exp ((π - 3) * log 3) := by
    linarith [add_one_le_exp ((π - 3) * log 3)]
  have h2 : exp (-((π - 3) * log 3)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [hexp_neg, hsinh_eq]; linarith

private lemma mid_interval_pos {t : ℝ} (ht1 : π * log 2 ≤ t) (ht2 : t ≤ π * log 3) :
    0 < (exp ((1 - 2 / π) * t) - t) * sinh (2 / π * t) +
      exp (-(2 / π) * t) * sinh ((1 - 2 / π) * t) := by
  set d : ℝ := 1 - 2 / π
  have hd_pos : 0 < d := one_sub_two_div_pi_pos
  have hc_pos : 0 < 2 / π := div_pos zero_lt_two pi_pos
  set γ : ℝ := d⁻¹ * log d⁻¹; set gγ : ℝ := d⁻¹ * (1 - log d⁻¹)
  have hg_ge : gγ ≤ exp (d * t) - t := by
    have hexp_γ : exp (d * γ) = d⁻¹ := by
      rw [show d * γ = log d⁻¹ by dsimp [γ]; field_simp [hd_pos.ne'], exp_log (inv_pos.mpr hd_pos)]
    have hlin := exp_mul_sub_ge d t γ
    rw [hexp_γ, show d * d⁻¹ * (t - γ) = t - γ by field_simp [hd_pos.ne']] at hlin
    have hsimp : d⁻¹ - γ = gγ := by dsimp [gγ, γ]; ring
    linarith
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4; have hpi_hi : π < (3.1416 : ℝ) := pi_lt_d4
  have hd_eq : d = (π - 2) / π := by dsimp [d]; rw [one_sub_div pi_ne_zero]
  have hinv_ub : d⁻¹ < 2.7521 := by rw [hd_eq, inv_div, div_lt_iff₀ (by linarith)]; linarith
  have hinv_gt_e : exp 1 < d⁻¹ := by
    have he : exp 1 < (2.72 : ℝ) := lt_trans exp_one_lt_d9 (by norm_num)
    have hmul : exp 1 * (π - 2) < 2.72 * (π - 2) := mul_lt_mul_of_pos_right he (by linarith)
    rw [hd_eq, inv_div, lt_div_iff₀ (by linarith)]; linarith
  have hgγ_neg : gγ < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hd_pos)
    (sub_neg.mpr ((lt_log_iff_exp_lt (inv_pos.mpr hd_pos)).mpr hinv_gt_e))
  have hsinh3 : sinh (2 / π * (π * log 3)) = 40 / 9 := by
    rw [show 2 / π * (π * log 3) = log 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; field_simp [pi_ne_zero]; ring,
      sinh_eq, exp_neg, exp_log (by norm_num)]
    norm_num
  have hgγ_lb : -(0.16 : ℝ) < gγ * sinh (2 / π * (π * log 3)) := by
    have hsub := log_le_sub_one_of_pos (div_pos (inv_pos.mpr hd_pos) (exp_pos 1))
    rw [log_div (inv_pos.mpr hd_pos).ne' (exp_pos 1).ne', log_exp] at hsub
    have hratio : d⁻¹ / exp 1 < 1.013 := by rw [div_lt_iff₀ (exp_pos 1)]; linarith [exp_one_gt_d9]
    have h1 : -(0.013 : ℝ) * d⁻¹ < d⁻¹ * (1 - log d⁻¹) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hd_pos)
    have hg_lb : -(0.036 : ℝ) < gγ := by dsimp [gγ]; linarith
    rw [hsinh3]; linarith
  have hterm1 : gγ * sinh (2 / π * (π * log 3)) ≤ (exp (d * t) - t) * sinh (2 / π * t) := by
    have hs_le := sinh_strictMono.monotone (mul_le_mul_of_nonneg_left ht2 hc_pos.le)
    have hs_nonneg : 0 ≤ sinh (2 / π * t) := sinh_nonneg_iff.mpr (mul_nonneg hc_pos.le
      (le_trans (mul_nonneg pi_pos.le (log_nonneg (by norm_num))) ht1))
    exact (mul_le_mul_of_nonpos_left hs_le hgγ_neg.le).trans
      (mul_le_mul_of_nonneg_right hg_ge hs_nonneg)
  have hterm2 := h_antitoneOn_Ici_pi_log_two ht1
    (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num)) pi_pos.le) ht2
  linarith [hh_pi_log_three_lb]

/-- Hyperbolic comparison inequality $\sinh t \ge t \sinh((2/\pi) t)$ for all $t \ge 0$. -/
theorem mul_sinh_two_div_pi_le_sinh {t : ℝ} (ht : 0 ≤ t) : t * sinh (2 / π * t) ≤ sinh t := by
  rw [← sub_nonneg, sinh_sub_mul_sinh_eq]
  set d : ℝ := 1 - 2 / π
  have hsinh_nonneg : 0 ≤ sinh (2 / π * t) :=
    sinh_nonneg_iff.mpr (mul_nonneg (div_pos zero_lt_two pi_pos).le ht)
  have hh_nonneg : 0 ≤ exp (-(2 / π) * t) * sinh (d * t) :=
    mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr (mul_nonneg one_sub_two_div_pi_pos.le ht))
  rcases le_or_gt t (π * log 2) with ht1 | ht1
  · have hlin := exp_mul_sub_ge d t (π * log 2)
    have hle := mul_le_mul_of_nonpos_right g_pi_log_two_bounds.2 (sub_nonpos.mpr ht1)
    have hg_nonneg : 0 ≤ exp (d * t) - t := by linarith [g_pi_log_two_bounds.1]
    exact add_nonneg (mul_nonneg hg_nonneg hsinh_nonneg) hh_nonneg
  · rcases le_or_gt t (π * log 3) with ht2 | ht2
    · exact (mid_interval_pos ht1.le ht2).le
    · have hlin := exp_mul_sub_ge d t (π * log 3)
      have hle := mul_le_mul_of_nonneg_right g_pi_log_three_bounds.2 (sub_nonneg.mpr ht2.le)
      have hg_nonneg : 0 ≤ exp (d * t) - t := by linarith [g_pi_log_three_bounds.1]
      exact add_nonneg (mul_nonneg hg_nonneg hsinh_nonneg) hh_nonneg

/-- Corollary of `Real.mul_sinh_two_div_pi_le_sinh`: for all $y > 0$,
$\mathrm{arsinh}(y) / \mathrm{arsinh}(q(y)) \le \pi / 2$. -/
theorem div_arsinh_arsinhRatio_le_pi_div_two {y : ℝ} (hy : 0 < y) :
    arsinh y / arsinh (arsinhRatio y) ≤ π / 2 := by
  set t : ℝ := arsinh y
  have ht_pos : 0 < t := arsinh_pos_iff.mpr hy
  have h1 : sinh (2 / π * t) ≤ sinh t / t :=
    (le_div_iff₀' ht_pos).mpr (mul_sinh_two_div_pi_le_sinh ht_pos.le)
  rw [← arsinhRatio_sinh ht_pos.ne', sinh_arsinh] at h1
  have h2 : 2 / π * t ≤ arsinh (arsinhRatio y) := by
    simpa [arsinh_sinh] using arsinh_le_arsinh.mpr h1
  rw [div_le_iff₀ (arsinh_arsinhRatio_pos y)]
  calc t = (π / 2) * (2 / π * t) := by field_simp [pi_ne_zero]
    _ ≤ (π / 2) * arsinh (arsinhRatio y) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Large-argument asymptotics of $\mathrm{arsinh}(x)$ -/

/-- For every $x > 0$, $\log(2x) \le \mathrm{arsinh}(x)$. -/
theorem arsinh_sub_log_two_mul_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ arsinh x - log (2 * x) := by
  have hx2 : 0 < 2 * x := by positivity
  have hsq : x < √(1 + x ^ 2) := lt_sqrt_of_sq_lt (by linarith)
  change 0 ≤ log (x + √(1 + x ^ 2)) - log (2 * x)
  rw [sub_nonneg]
  exact log_le_log hx2 (by linarith)

/-- Quantitative asymptotic upper bound $\mathrm{arsinh}(x) - \log(2x) \le \frac{1}{4x^2}$
for $x > 0$. -/
theorem arsinh_sub_log_two_mul_le {x : ℝ} (hx : 0 < x) :
    arsinh x - log (2 * x) ≤ 1 / (4 * x ^ 2) := by
  have hx2 : 0 < 2 * x := by positivity
  have hsq : x < √(1 + x ^ 2) := lt_sqrt_of_sq_lt (by linarith)
  have hsum : 0 < x + √(1 + x ^ 2) := by linarith
  change log (x + √(1 + x ^ 2)) - log (2 * x) ≤ 1 / (4 * x ^ 2)
  rw [← log_div hsum.ne' hx2.ne']
  have hdiv_pos : 0 < (x + √(1 + x ^ 2)) / (2 * x) := div_pos hsum hx2
  refine (log_le_sub_one_of_pos hdiv_pos).trans ?_
  have hdiff : √(1 + x ^ 2) - x = 1 / (√(1 + x ^ 2) + x) := by
    have hpos : √(1 + x ^ 2) + x ≠ 0 := by linarith
    have hmul : (√(1 + x ^ 2) - x) * (√(1 + x ^ 2) + x) = 1 := by
      have hsq2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)
      linarith [sq_sub_sq (√(1 + x ^ 2)) x]
    exact eq_div_of_mul_eq hpos hmul
  have hdiff_le : √(1 + x ^ 2) - x ≤ 1 / (2 * x) := by
    rw [hdiff]
    exact one_div_le_one_div_of_le hx2 (by linarith)
  calc (x + √(1 + x ^ 2)) / (2 * x) - 1
      = (√(1 + x ^ 2) - x) / (2 * x) := by field_simp [hx2.ne']; ring
    _ ≤ (1 / (2 * x)) / (2 * x) := div_le_div_of_nonneg_right hdiff_le hx2.le
    _ = 1 / (4 * x ^ 2) := by ring

/-- Asymptotic difference $\mathrm{arsinh}(x) - \log(2x) \to 0$ as $x \to \infty$. -/
theorem tendsto_arsinh_sub_log_two_mul :
    Tendsto (fun x : ℝ ↦ arsinh x - log (2 * x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 / (4 * x ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ ↦ 0)
    (h := fun x ↦ 1 / (4 * x ^ 2)) tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact arsinh_sub_log_two_mul_nonneg hx
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact arsinh_sub_log_two_mul_le hx

/-- Asymptotic equivalence $\mathrm{arsinh}(x) \sim \log(2x)$ as $x \to \infty$. -/
theorem tendsto_arsinh_div_log_two_mul :
    Tendsto (fun x : ℝ ↦ arsinh x / log (2 * x)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ log (2 * x)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hq : Tendsto (fun x : ℝ ↦ (arsinh x - log (2 * x)) / log (2 * x)) atTop (𝓝 0) :=
    tendsto_arsinh_sub_log_two_mul.div_atTop hlog
  have hsum := hq.const_add 1
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with x hx
  have hne : log (2 * x) ≠ 0 := hx.ne'
  field_simp [hne]
  ring

/-! ### Non-tautology and sharpness witnesses -/

/-- Non-tautology witness: $1 < q(1)$. -/
theorem one_lt_arsinhRatio_one : 1 < arsinhRatio 1 :=
  one_lt_arsinhRatio_of_pos zero_lt_one

/-- Non-tautology witness: $-1 < r(1)$. -/
theorem neg_one_lt_iterArsinhRatioSub_one : -1 < iterArsinhRatioSub 1 := by
  simpa [iterArsinhRatioSub_zero] using
    strictMonoOn_iterArsinhRatioSub_Ici (Set.mem_Ici.mpr le_rfl)
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one

/-- Sharpness witness for `Real.mul_sinh_two_div_pi_le_sinh`: the inequality fails at $t = -1$,
showing that the nonnegativity hypothesis $0 \le t$ cannot be omitted. -/
theorem sinh_neg_one_lt_neg_one_mul_sinh : sinh (-1) < (-1) * sinh (2 / π * (-1)) := by
  have h1 : sinh (-1) < 0 := sinh_neg_iff.mpr (by norm_num)
  have h2 : sinh (2 / π * (-1)) < 0 :=
    sinh_neg_iff.mpr (mul_neg_of_pos_of_neg (div_pos zero_lt_two pi_pos) (by norm_num))
  linarith

end Real
