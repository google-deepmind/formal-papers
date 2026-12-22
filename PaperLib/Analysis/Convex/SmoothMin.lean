/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Huber-Shifted Smooth Minimum, Exact Rational Evaluation, and Smooth Descent Bounds

Smooth approximation of the scalar absolute value and binary minimum via the shifted Huber
regularization, together with exact rational counterparts, $C^{1,1}$ derivative calculus,
composition Lipschitz-gradient bounds, and quadratic descent inequalities on convex subsets of
real normed spaces:

1. **Huber-shifted smooth absolute value and smooth minimum**: `Convex.smoothAbs`
   ($\phi_\delta(t) = t^2 / (2\delta) + \delta / 2$ for $|t| \le \delta$, $|t|$ otherwise) and
   `Convex.smoothMin` ($m_\delta(u, v) = (u + v - \phi_\delta(u - v)) / 2$), bridged to
   `VariationalAnalysis.huberLoss` via `Convex.smoothAbs_eq_huberLoss_add`, with sharp bounds
   $|t| \le \phi_\delta(t) \le |t| + \delta / 2$ and
   $\min(u, v) - \delta / 4 \le m_\delta(u, v) \le \min(u, v)$, and exact agreement when
   $|u - v| \ge \delta$.
2. **Derivatives, Lipschitz smoothness, monotonicity, and concavity**: clamped derivative
   `Convex.smoothAbsDeriv`, partial weights `Convex.smoothMinDerivLeft` and
   `Convex.smoothMinDerivRight` in $[0, 1]$ summing to $1$, $1/\delta$-Lipschitz derivative
   bounds, Fréchet differentiability `Convex.hasFDerivAt_smoothMin`, coordinatewise monotonicity
   `Convex.smoothMin_le_smoothMin`, global convexity `Convex.convexOn_smoothAbs`, joint concavity
   `Convex.concaveOn_smoothMin`, and concave composition `Convex.concaveOn_smoothMin_comp`.
3. **Exact rational arithmetic counterparts**: computable rational definitions
   `Convex.smoothAbsRat`, `Convex.smoothMinRat`, `Convex.smoothAbsDerivRat`,
   `Convex.smoothMinDerivLeftRat`, and `Convex.smoothMinDerivRightRat` with `@[simp]` coercions.
4. **Composition chain rule, Lipschitz-gradient bound, and $L$-smooth descent lemma**: on any
   convex subset $S$ of a real normed space, `Convex.hasFDerivAt_smoothMin_comp`, the composite
   Lipschitz-gradient bound $\max(L_f, L_g) + G^2 / (2\delta)$
   (`Convex.norm_fderiv_smoothMin_comp_sub_le`), and the $L$-smooth quadratic sandwich, lower, and
   upper bounds (`Convex.smooth_descent_of_lipschitz_fderiv`, `Convex.smooth_descent_lower_bound`,
   `Convex.smooth_descent_upper_bound`).
5. **Sharpness and separation examples**: exact approximation error $1/4$ at $(0, 0)$ and zero
   error at $(0, 2)$ for $\delta = 1$, together with non-concavity of `Convex.smoothAbs 1`.

## Main declarations

* `Convex.smoothAbs`, `Convex.smoothAbs_eq_huberLoss_add`, `Convex.abs_le_smoothAbs`,
  `Convex.smoothAbs_sub_abs_le`.
* `Convex.smoothMin`, `Convex.smoothMin_comm`, `Convex.smoothMin_self`,
  `Convex.smoothMin_le_min`, `Convex.min_sub_smoothMin_le`, `Convex.smoothMin_eq_min_of_le_abs`.
* `Convex.smoothAbsDeriv`, `Convex.abs_smoothAbsDeriv_le_one`, `Convex.monotone_smoothAbsDeriv`,
  `Convex.hasDerivAt_smoothAbs`, `Convex.abs_smoothAbsDeriv_sub_le`, `Convex.convexOn_smoothAbs`.
* `Convex.smoothMinDerivLeft`, `Convex.smoothMinDerivRight`,
  `Convex.abs_smoothMinDerivLeft_sub_le`, `Convex.abs_smoothMinDerivRight_sub_le`,
  `Convex.hasDerivAt_smoothMin_left`, `Convex.hasDerivAt_smoothMin_right`,
  `Convex.hasFDerivAt_smoothMin`, `Convex.smoothMin_le_smoothMin`, `Convex.concaveOn_smoothMin`,
  `Convex.concaveOn_smoothMin_comp`.
* `Convex.smoothAbsRat`, `Convex.smoothMinRat`, `Convex.smoothAbsDerivRat`,
  `Convex.smoothMinDerivLeftRat`, `Convex.smoothMinDerivRightRat`, `Convex.ratCast_smoothAbsRat`,
  `Convex.ratCast_smoothMinRat`, `Convex.ratCast_smoothAbsDerivRat`,
  `Convex.ratCast_smoothMinDerivLeftRat`, `Convex.ratCast_smoothMinDerivRightRat`.
* `Convex.hasFDerivAt_smoothMin_comp`, `Convex.norm_fderiv_smoothMin_comp_sub_le`,
  `Convex.smooth_descent_of_lipschitz_fderiv`, `Convex.smooth_descent_lower_bound`,
  `Convex.smooth_descent_upper_bound`.
* `Convex.min_sub_smoothMin_zero_zero`, `Convex.min_sub_smoothMin_zero_two`,
  `Convex.not_concaveOn_smoothAbs_one`.
-/

namespace Convex

/-! ### Huber-shifted smooth absolute value and smooth minimum -/

section SmoothAbsAndMin

/-- Huber-shifted smooth absolute value with smoothing parameter $\delta$:
$\frac{t^2}{2\delta} + \frac{\delta}{2}$ when $|t| \le \delta$, and $|t|$ otherwise. -/
@[expose] public noncomputable def smoothAbs (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then t ^ 2 / (2 * δ) + δ / 2 else |t|

/-- Definitional unfolding of `Convex.smoothAbs`. -/
public theorem smoothAbs_def (δ t : ℝ) :
    smoothAbs δ t = if |t| ≤ δ then t ^ 2 / (2 * δ) + δ / 2 else |t| := rfl

@[simp, grind =]
public theorem smoothAbs_of_abs_le {δ t : ℝ} (h : |t| ≤ δ) :
    smoothAbs δ t = t ^ 2 / (2 * δ) + δ / 2 := by simp [smoothAbs, h]

/-- Linear-regime formula for `Convex.smoothAbs` when $\delta < |t|$. -/
@[simp]
public theorem smoothAbs_of_lt_abs {δ t : ℝ} (h : δ < |t|) :
    smoothAbs δ t = |t| := by simp [smoothAbs, not_le.2 h]

@[simp]
public theorem smoothAbs_neg (δ t : ℝ) : smoothAbs δ (-t) = smoothAbs δ t := by simp [smoothAbs]

/-- Bridge between `Convex.smoothAbs` and `VariationalAnalysis.huberLoss`:
$\phi_\delta(t) = h_\delta(t) + \frac{\delta}{2}$. -/
public theorem smoothAbs_eq_huberLoss_add (δ t : ℝ) :
    smoothAbs δ t = VariationalAnalysis.huberLoss δ t + δ / 2 := by
  by_cases h : |t| ≤ δ
  · rw [smoothAbs_of_abs_le h, VariationalAnalysis.huberLoss_of_abs_le h]
  · rw [smoothAbs_of_lt_abs (lt_of_not_ge h), VariationalAnalysis.huberLoss_of_lt_abs
      (lt_of_not_ge h)]; ring

/-- For $\delta > 0$, `Convex.smoothAbs` majorizes $|t|$. -/
public theorem abs_le_smoothAbs {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |t| ≤ smoothAbs δ t := by
  by_cases h : |t| ≤ δ
  · rw [smoothAbs_of_abs_le h]
    have h2δ : (0 : ℝ) < 2 * δ := by positivity
    have hdiff : t ^ 2 / (2 * δ) + δ / 2 - |t| = (|t| - δ) ^ 2 / (2 * δ) := by
      rw [← sq_abs t]; field_simp [hδ.ne']; ring
    linarith [div_nonneg (sq_nonneg (|t| - δ)) h2δ.le]
  · rw [smoothAbs_of_lt_abs (lt_of_not_ge h)]

/-- For $\delta > 0$, `Convex.smoothAbs` exceeds $|t|$ by at most $\delta / 2$. -/
public theorem smoothAbs_sub_abs_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    smoothAbs δ t - |t| ≤ δ / 2 := by
  by_cases h : |t| ≤ δ
  · rw [smoothAbs_of_abs_le h]
    have h2δ : (0 : ℝ) < 2 * δ := by positivity
    have hdiv : t ^ 2 / (2 * δ) ≤ |t| := (div_le_iff₀ h2δ).2 (by
      rw [← sq_abs t]; nlinarith [abs_nonneg t])
    linarith
  · rw [smoothAbs_of_lt_abs (lt_of_not_ge h)]; linarith

/-- Huber-shifted smooth binary minimum:
$m_\delta(u, v) := \frac{u + v - \phi_\delta(u - v)}{2}$. -/
@[expose] public noncomputable def smoothMin (δ u v : ℝ) : ℝ :=
  (u + v - smoothAbs δ (u - v)) / 2

/-- Definitional unfolding of `Convex.smoothMin`. -/
public theorem smoothMin_def (δ u v : ℝ) :
    smoothMin δ u v = (u + v - smoothAbs δ (u - v)) / 2 := rfl

/-- Symmetry of `Convex.smoothMin`: $m_\delta(u, v) = m_\delta(v, u)$. -/
public theorem smoothMin_comm (δ u v : ℝ) : smoothMin δ u v = smoothMin δ v u := by
  rw [smoothMin_def, smoothMin_def, add_comm u v, ← neg_sub u v, smoothAbs_neg]

/-- Diagonal value of `Convex.smoothMin` for $\delta > 0$:
$m_\delta(u, u) = u - \frac{\delta}{4}$. -/
public theorem smoothMin_self {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : smoothMin δ u u = u - δ / 4 := by
  rw [smoothMin_def, sub_self, smoothAbs_of_abs_le (by simpa using hδ.le)]; ring

private lemma min_eq_half_add_sub_abs (u v : ℝ) : min u v = (u + v - |u - v|) / 2 := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- For $\delta > 0$, `Convex.smoothMin` minorizes the exact minimum:
$m_\delta(u, v) \le \min(u, v)$. -/
public theorem smoothMin_le_min {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) : smoothMin δ u v ≤ min u v := by
  rw [smoothMin_def, min_eq_half_add_sub_abs]
  linarith [abs_le_smoothAbs hδ (u - v)]

/-- For $\delta > 0$, the approximation gap $\min(u, v) - m_\delta(u, v)$ is at most
$\delta / 4$. -/
public theorem min_sub_smoothMin_le {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    min u v - smoothMin δ u v ≤ δ / 4 := by
  rw [smoothMin_def, min_eq_half_add_sub_abs]
  linarith [smoothAbs_sub_abs_le hδ (u - v)]

/-- Exact agreement of `Convex.smoothMin` with `min` whenever $\delta \le |u - v|$. -/
public theorem smoothMin_eq_min_of_le_abs {δ u v : ℝ} (h : δ ≤ |u - v|) :
    smoothMin δ u v = min u v := by
  rw [smoothMin_def, min_eq_half_add_sub_abs]
  rcases h.eq_or_lt with hEq | hLt
  · have habs : smoothAbs δ (u - v) = |u - v| := by
      rw [smoothAbs_of_abs_le hEq.symm.le]
      rcases eq_or_ne δ 0 with rfl | hδ0
      · simp [← hEq]
      · rw [← sq_abs (u - v), ← hEq]; field_simp [hδ0]; ring
    rw [habs]
  · rw [smoothAbs_of_lt_abs hLt]

end SmoothAbsAndMin

/-! ### Derivatives, Lipschitz smoothness, monotonicity, and concavity -/

section DerivativesAndConcavity

/-- Clamped derivative of `Convex.smoothAbs`: $\phi'_\delta(t) := \max(-1, \min(1, t / \delta))$. -/
@[expose] public noncomputable def smoothAbsDeriv (δ t : ℝ) : ℝ :=
  max (-1) (min 1 (t / δ))

/-- Definitional unfolding of `Convex.smoothAbsDeriv`. -/
public theorem smoothAbsDeriv_def (δ t : ℝ) :
    smoothAbsDeriv δ t = max (-1) (min 1 (t / δ)) := rfl

/-- In the quadratic regime $|t| \le \delta$ ($\delta > 0$), $\phi'_\delta(t) = t / \delta$. -/
public theorem smoothAbsDeriv_of_abs_le {δ t : ℝ} (hδ : 0 < δ) (h : |t| ≤ δ) :
    smoothAbsDeriv δ t = t / δ := by
  rw [smoothAbsDeriv_def]
  have ⟨hlo, hhi⟩ := abs_le.1 h
  rw [min_eq_right ((div_le_one hδ).2 hhi), max_eq_right ((le_div_iff₀ hδ).2 (by linarith))]

/-- For $t \le -\delta$ ($\delta > 0$), $\phi'_\delta(t) = -1$. -/
public theorem smoothAbsDeriv_of_le_neg {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ -δ) :
    smoothAbsDeriv δ t = -1 := by
  rw [smoothAbsDeriv_def]
  have h1 : t / δ ≤ -1 := (div_le_iff₀ hδ).2 (by linarith)
  rw [min_eq_right (by linarith : t / δ ≤ 1), max_eq_left h1]

/-- For $\delta \le t$ ($\delta > 0$), $\phi'_\delta(t) = 1$. -/
public theorem smoothAbsDeriv_of_le {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) :
    smoothAbsDeriv δ t = 1 := by
  rw [smoothAbsDeriv_def, min_eq_left ((one_le_div hδ).2 h), max_eq_right (by norm_num)]

@[simp]
public theorem smoothAbsDeriv_neg (δ t : ℝ) : smoothAbsDeriv δ (-t) = -smoothAbsDeriv δ t := by
  rw [smoothAbsDeriv_def, smoothAbsDeriv_def, neg_div]
  set r : ℝ := t / δ
  rcases le_total r (-1) with h1 | h1
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_right (by linarith),
      max_eq_left h1]; norm_num
  · rcases le_total r 1 with h2 | h2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h2, max_eq_right h1]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h2,
        max_eq_right (by norm_num)]

/-- Global unit bound on `Convex.smoothAbsDeriv`: $|\phi'_\delta(t)| \le 1$. -/
public theorem abs_smoothAbsDeriv_le_one (δ t : ℝ) : |smoothAbsDeriv δ t| ≤ 1 := by
  rw [smoothAbsDeriv_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- For $\delta > 0$, `Convex.smoothAbsDeriv δ` is monotone on $\mathbb{R}$. -/
public theorem monotone_smoothAbsDeriv {δ : ℝ} (hδ : 0 < δ) : Monotone (smoothAbsDeriv δ) :=
  fun _ _ h ↦ max_le_max_left (-1) (min_le_min_left 1 (div_le_div_of_nonneg_right h hδ.le))

private lemma hasDerivAt_quad_part {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * δ) + δ / 2) (t / δ) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 := (h1.div_const (2 * δ)).add_const (δ / 2)
  rwa [show 2 * t / (2 * δ) = t / δ by field_simp [hδ.ne']] at h2

private lemma hasDerivAt_smoothAbs_of_eq {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (smoothAbs δ) 1 δ := by
  have hleft : HasDerivWithinAt (smoothAbs δ) 1 (Set.Iic δ) δ := by
    have hq : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / (2 * δ) + δ / 2) 1 (Set.Iic δ) δ := by
      simpa [div_self hδ.ne'] using (hasDerivAt_quad_part hδ δ).hasDerivWithinAt
    refine hq.congr_of_eventuallyEq ?_ (smoothAbs_of_abs_le (by rw [abs_of_pos hδ]))
    have hmem : Set.Ioi (-δ) ∈ nhdsWithin δ (Set.Iic δ) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by linarith : -δ < δ))
    filter_upwards [self_mem_nhdsWithin, hmem] with s hs_le hs_gt
    exact smoothAbs_of_abs_le (abs_le.2 ⟨hs_gt.le, hs_le⟩)
  have hright : HasDerivWithinAt (smoothAbs δ) 1 (Set.Ici δ) δ := by
    refine (hasDerivAt_id δ).hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · rw [Set.mem_Ici] at hs
      rcases hs.eq_or_lt with rfl | hlt
      · rw [smoothAbs_of_abs_le (by rw [abs_of_pos hδ]), id]; field_simp [hδ.ne']; ring
      · rw [smoothAbs_of_lt_abs (by rwa [abs_of_pos (hδ.trans hlt)]), abs_of_pos (hδ.trans hlt), id]
    · rw [smoothAbs_of_abs_le (by rw [abs_of_pos hδ]), id]; field_simp [hδ.ne']; ring
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := δ)]
  exact hleft.union hright

/-- For $\delta > 0$, `Convex.smoothAbs δ` is everywhere differentiable on $\mathbb{R}$ with
derivative `Convex.smoothAbsDeriv δ`. -/
public theorem hasDerivAt_smoothAbs {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothAbs δ) (smoothAbsDeriv δ t) t := by
  rcases lt_trichotomy t (-δ) with hlt | rfl | hgt
  · rw [smoothAbsDeriv_of_le_neg hδ hlt.le]
    refine (hasDerivAt_neg t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
    rw [Set.mem_Iio] at hs
    have hs_neg : s < 0 := by linarith
    rw [smoothAbs_of_lt_abs (by rw [abs_of_neg hs_neg]; linarith), abs_of_neg hs_neg]
  · rw [smoothAbsDeriv_of_le_neg hδ le_rfl]
    have hd : HasDerivAt (smoothAbs δ) 1 (- -δ) := by
      rw [neg_neg]; exact hasDerivAt_smoothAbs_of_eq hδ
    have hfun : (fun s : ℝ ↦ smoothAbs δ (-s)) = smoothAbs δ := funext (smoothAbs_neg δ)
    simpa [Function.comp_def, hfun] using hd.comp (-δ) (hasDerivAt_neg (-δ))
  · rcases lt_trichotomy t δ with hlt' | rfl | hgt'
    · rw [smoothAbsDeriv_of_abs_le hδ (abs_le.2 ⟨hgt.le, hlt'.le⟩)]
      refine (hasDerivAt_quad_part hδ t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt'⟩] with s hs
      exact smoothAbs_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
    · rw [smoothAbsDeriv_of_le hδ le_rfl]; exact hasDerivAt_smoothAbs_of_eq hδ
    · rw [smoothAbsDeriv_of_le hδ hgt'.le]
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt'] with s hs
      rw [Set.mem_Ioi] at hs
      rw [smoothAbs_of_lt_abs (by rw [abs_of_pos (hδ.trans hs)]; exact hs),
        abs_of_pos (hδ.trans hs), id]

private lemma abs_clamp_sub_le (a b : ℝ) :
    |max (-1) (min 1 a) - max (-1) (min 1 b)| ≤ |a - b| := by
  have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_right hb]
  set x := min 1 a; set y := min 1 b
  have hmax : |max (-1) x - max (-1) y| ≤ |x - y| := by
    rcases le_total (-1) x with hx | hx <;> rcases le_total (-1) y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  exact hmax.trans hmin

/-- For $\delta > 0$, `Convex.smoothAbsDeriv δ` is $(1/\delta)$-Lipschitz on $\mathbb{R}$. -/
public theorem abs_smoothAbsDeriv_sub_le {δ : ℝ} (hδ : 0 < δ) (t₁ t₂ : ℝ) :
    |smoothAbsDeriv δ t₁ - smoothAbsDeriv δ t₂| ≤ |t₁ - t₂| / δ := by
  rw [smoothAbsDeriv_def, smoothAbsDeriv_def]
  exact (abs_clamp_sub_le (t₁ / δ) (t₂ / δ)).trans_eq
    (by rw [← sub_div, abs_div, abs_of_pos hδ])

/-- For $\delta > 0$, `Convex.smoothAbs δ` is globally convex on $\mathbb{R}$. -/
public theorem convexOn_smoothAbs {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ Set.univ (smoothAbs δ) := by
  refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hasDerivAt_smoothAbs hδ t).differentiableAt) ?_
  rw [show deriv (smoothAbs δ) = smoothAbsDeriv δ from
    funext fun t ↦ (hasDerivAt_smoothAbs hδ t).deriv]
  exact monotone_smoothAbsDeriv hδ

/-- Left partial derivative weight of `Convex.smoothMin`:
$\partial_1 m_\delta(u, v) = \frac{1 - \phi'_\delta(u - v)}{2}$. -/
@[expose] public noncomputable def smoothMinDerivLeft (δ u v : ℝ) : ℝ :=
  (1 - smoothAbsDeriv δ (u - v)) / 2

/-- Definitional unfolding of `Convex.smoothMinDerivLeft`. -/
public theorem smoothMinDerivLeft_def (δ u v : ℝ) :
    smoothMinDerivLeft δ u v = (1 - smoothAbsDeriv δ (u - v)) / 2 := rfl

/-- Right partial derivative weight of `Convex.smoothMin`:
$\partial_2 m_\delta(u, v) = \frac{1 + \phi'_\delta(u - v)}{2}$. -/
@[expose] public noncomputable def smoothMinDerivRight (δ u v : ℝ) : ℝ :=
  (1 + smoothAbsDeriv δ (u - v)) / 2

/-- Definitional unfolding of `Convex.smoothMinDerivRight`. -/
public theorem smoothMinDerivRight_def (δ u v : ℝ) :
    smoothMinDerivRight δ u v = (1 + smoothAbsDeriv δ (u - v)) / 2 := rfl

/-- Nonnegativity of `Convex.smoothMinDerivLeft`: $0 \le \partial_1 m_\delta(u, v)$. -/
public theorem smoothMinDerivLeft_nonneg (δ u v : ℝ) : 0 ≤ smoothMinDerivLeft δ u v := by
  rw [smoothMinDerivLeft_def]; linarith [(abs_le.1 (abs_smoothAbsDeriv_le_one δ (u - v))).2]

/-- Upper bound on `Convex.smoothMinDerivLeft`: $\partial_1 m_\delta(u, v) \le 1$. -/
public theorem smoothMinDerivLeft_le_one (δ u v : ℝ) : smoothMinDerivLeft δ u v ≤ 1 := by
  rw [smoothMinDerivLeft_def]; linarith [(abs_le.1 (abs_smoothAbsDeriv_le_one δ (u - v))).1]

/-- Nonnegativity of `Convex.smoothMinDerivRight`: $0 \le \partial_2 m_\delta(u, v)$. -/
public theorem smoothMinDerivRight_nonneg (δ u v : ℝ) : 0 ≤ smoothMinDerivRight δ u v := by
  rw [smoothMinDerivRight_def]; linarith [(abs_le.1 (abs_smoothAbsDeriv_le_one δ (u - v))).1]

/-- Upper bound on `Convex.smoothMinDerivRight`: $\partial_2 m_\delta(u, v) \le 1$. -/
public theorem smoothMinDerivRight_le_one (δ u v : ℝ) : smoothMinDerivRight δ u v ≤ 1 := by
  rw [smoothMinDerivRight_def]; linarith [(abs_le.1 (abs_smoothAbsDeriv_le_one δ (u - v))).2]

/-- Partition-of-unity identity: $\partial_1 m_\delta(u, v) + \partial_2 m_\delta(u, v) = 1$. -/
@[simp]
public theorem smoothMinDerivLeft_add_right (δ u v : ℝ) :
    smoothMinDerivLeft δ u v + smoothMinDerivRight δ u v = 1 := by
  rw [smoothMinDerivLeft_def, smoothMinDerivRight_def]; ring

/-- Swapping arguments exchanges the left and right partial derivatives of `Convex.smoothMin`. -/
public theorem smoothMinDerivLeft_comm (δ u v : ℝ) :
    smoothMinDerivLeft δ v u = smoothMinDerivRight δ u v := by
  rw [smoothMinDerivLeft_def, smoothMinDerivRight_def, ← neg_sub u v, smoothAbsDeriv_neg]; ring

/-- Lipschitz bound for `Convex.smoothMinDerivLeft` ($\delta > 0$). -/
public theorem abs_smoothMinDerivLeft_sub_le {δ : ℝ} (hδ : 0 < δ) (u₁ v₁ u₂ v₂ : ℝ) :
    |smoothMinDerivLeft δ u₁ v₁ - smoothMinDerivLeft δ u₂ v₂| ≤
      |(u₁ - v₁) - (u₂ - v₂)| / (2 * δ) := by
  rw [smoothMinDerivLeft_def, smoothMinDerivLeft_def]
  have hsub : (1 - smoothAbsDeriv δ (u₁ - v₁)) / 2 - (1 - smoothAbsDeriv δ (u₂ - v₂)) / 2 =
      -(smoothAbsDeriv δ (u₁ - v₁) - smoothAbsDeriv δ (u₂ - v₂)) / 2 := by ring
  rw [hsub, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (abs_smoothAbsDeriv_sub_le hδ (u₁ - v₁) (u₂ - v₂)) (by norm_num)

/-- Lipschitz bound for `Convex.smoothMinDerivRight` ($\delta > 0$). -/
public theorem abs_smoothMinDerivRight_sub_le {δ : ℝ} (hδ : 0 < δ) (u₁ v₁ u₂ v₂ : ℝ) :
    |smoothMinDerivRight δ u₁ v₁ - smoothMinDerivRight δ u₂ v₂| ≤
      |(u₁ - v₁) - (u₂ - v₂)| / (2 * δ) := by
  rw [smoothMinDerivRight_def, smoothMinDerivRight_def]
  have hsub : (1 + smoothAbsDeriv δ (u₁ - v₁)) / 2 - (1 + smoothAbsDeriv δ (u₂ - v₂)) / 2 =
      (smoothAbsDeriv δ (u₁ - v₁) - smoothAbsDeriv δ (u₂ - v₂)) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (abs_smoothAbsDeriv_sub_le hδ (u₁ - v₁) (u₂ - v₂)) (by norm_num)

/-- Partial derivative of `Convex.smoothMin` with respect to its first argument ($\delta > 0$). -/
public theorem hasDerivAt_smoothMin_left {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    HasDerivAt (fun x ↦ smoothMin δ x v) (smoothMinDerivLeft δ u v) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x + v) 1 u := (hasDerivAt_id u).add_const v
  have h2 : HasDerivAt (fun x : ℝ ↦ smoothAbs δ (x - v)) (smoothAbsDeriv δ (u - v)) u := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_smoothAbs hδ (u - v)).comp u ((hasDerivAt_id u).sub_const v)
  simpa [smoothMin_def, smoothMinDerivLeft_def] using (h1.sub h2).div_const 2

/-- Partial derivative of `Convex.smoothMin` with respect to its second argument ($\delta > 0$). -/
public theorem hasDerivAt_smoothMin_right {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    HasDerivAt (fun y ↦ smoothMin δ u y) (smoothMinDerivRight δ u v) v := by
  rw [show (fun y : ℝ ↦ smoothMin δ u y) = fun y ↦ smoothMin δ y u from
      funext fun y ↦ smoothMin_comm δ u y, ← smoothMinDerivLeft_comm δ u v]
  exact hasDerivAt_smoothMin_left hδ v u

/-- Joint Fréchet derivative of `Convex.smoothMin δ` on $\mathbb{R} \times \mathbb{R}$
($\delta > 0$). -/
public theorem hasFDerivAt_smoothMin {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ smoothMin δ q.1 q.2)
      (smoothMinDerivLeft δ p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        smoothMinDerivRight δ p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have habs_comp := (hasDerivAt_smoothAbs hδ (p.1 - p.2)).hasFDerivAt.comp p (hfst.sub hsnd)
  have habs : HasFDerivAt (fun q : ℝ × ℝ ↦ smoothAbs δ (q.1 - q.2))
      (smoothAbsDeriv δ (p.1 - p.2) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have hlin :
        (ContinuousLinearMap.toSpanSingleton ℝ (smoothAbsDeriv δ (p.1 - p.2))).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
        smoothAbsDeriv δ (p.1 - p.2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      refine ContinuousLinearMap.ext fun q ↦ ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
      ring
    simpa [Function.comp_def, hlin] using habs_comp
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2 - smoothAbs δ (q.1 - q.2))
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ -
        smoothAbsDeriv δ (p.1 - p.2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hfst.add hsnd).sub habs
  have hscale := hsum.const_smul ((1 / 2 : ℝ))
  have hlin2 :
      (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ -
        smoothAbsDeriv δ (p.1 - p.2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      smoothMinDerivLeft δ p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        smoothMinDerivRight δ p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, smoothMinDerivLeft_def, smoothMinDerivRight_def]
    ring
  have hfun : ((1 / 2 : ℝ) • fun q : ℝ × ℝ ↦ q.1 + q.2 - smoothAbs δ (q.1 - q.2)) =
      fun q : ℝ × ℝ ↦ smoothMin δ q.1 q.2 := by
    ext q; simp [smoothMin_def, div_eq_inv_mul]
  rwa [hfun, hlin2] at hscale

/-- Coordinatewise monotonicity of `Convex.smoothMin` ($\delta > 0$). -/
public theorem smoothMin_le_smoothMin {δ u₁ u₂ v₁ v₂ : ℝ} (hδ : 0 < δ)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    smoothMin δ u₁ v₁ ≤ smoothMin δ u₂ v₂ := by
  have hmonoL : Monotone (fun u ↦ smoothMin δ u v₁) :=
    monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_smoothMin_left hδ u v₁).differentiableAt)
      fun u ↦ by
        rw [(hasDerivAt_smoothMin_left hδ u v₁).deriv]; exact smoothMinDerivLeft_nonneg _ _ _
  have hmonoR : Monotone (fun v ↦ smoothMin δ u₂ v) :=
    monotone_of_deriv_nonneg (fun v ↦ (hasDerivAt_smoothMin_right hδ u₂ v).differentiableAt)
      fun v ↦ by
        rw [(hasDerivAt_smoothMin_right hδ u₂ v).deriv]; exact smoothMinDerivRight_nonneg _ _ _
  exact (hmonoL hu).trans (hmonoR hv)

/-- Joint concavity of `Convex.smoothMin δ` on $\mathbb{R} \times \mathbb{R}$ ($\delta > 0$). -/
public theorem concaveOn_smoothMin {δ : ℝ} (hδ : 0 < δ) :
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ smoothMin δ p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_smoothAbs hδ).2 (Set.mem_univ (p.1 - p.2)) (Set.mem_univ (q.1 - q.2))
    ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    smoothMin_def] at hconv ⊢
  rw [show a * p.1 + b * q.1 - (a * p.2 + b * q.2) = a * (p.1 - p.2) + b * (q.1 - q.2) by ring]
  linarith

/-- Composition of `Convex.smoothMin δ` ($\delta > 0$) with two concave functions on a convex set
is concave. -/
public theorem concaveOn_smoothMin_comp {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {S : Set E} {f g : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ConcaveOn ℝ S f) (hg : ConcaveOn ℝ S g) :
    ConcaveOn ℝ S (fun x ↦ smoothMin δ (f x) (g x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconc := (concaveOn_smoothMin hδ).2 (Set.mem_univ (f x, g x)) (Set.mem_univ (f y, g y))
    ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconc
  exact hconc.trans (smoothMin_le_smoothMin hδ (hf.2 hx hy ha hb hab) (hg.2 hx hy ha hb hab))

end DerivativesAndConcavity

/-! ### Exact rational arithmetic counterparts -/

section RationalCounterparts

/-- Computable rational counterpart of `Convex.smoothAbs`. -/
@[expose] public def smoothAbsRat (δ t : ℚ) : ℚ :=
  if |t| ≤ δ then t ^ 2 / (2 * δ) + δ / 2 else |t|

/-- Definitional unfolding of `Convex.smoothAbsRat`. -/
public theorem smoothAbsRat_def (δ t : ℚ) :
    smoothAbsRat δ t = if |t| ≤ δ then t ^ 2 / (2 * δ) + δ / 2 else |t| := rfl

/-- Computable rational counterpart of `Convex.smoothMin`. -/
@[expose] public def smoothMinRat (δ u v : ℚ) : ℚ :=
  (u + v - smoothAbsRat δ (u - v)) / 2

/-- Definitional unfolding of `Convex.smoothMinRat`. -/
public theorem smoothMinRat_def (δ u v : ℚ) :
    smoothMinRat δ u v = (u + v - smoothAbsRat δ (u - v)) / 2 := rfl

/-- Computable rational counterpart of `Convex.smoothAbsDeriv`. -/
@[expose] public def smoothAbsDerivRat (δ t : ℚ) : ℚ :=
  max (-1) (min 1 (t / δ))

/-- Definitional unfolding of `Convex.smoothAbsDerivRat`. -/
public theorem smoothAbsDerivRat_def (δ t : ℚ) :
    smoothAbsDerivRat δ t = max (-1) (min 1 (t / δ)) := rfl

/-- Computable rational counterpart of `Convex.smoothMinDerivLeft`. -/
@[expose] public def smoothMinDerivLeftRat (δ u v : ℚ) : ℚ :=
  (1 - smoothAbsDerivRat δ (u - v)) / 2

/-- Definitional unfolding of `Convex.smoothMinDerivLeftRat`. -/
public theorem smoothMinDerivLeftRat_def (δ u v : ℚ) :
    smoothMinDerivLeftRat δ u v = (1 - smoothAbsDerivRat δ (u - v)) / 2 := rfl

/-- Computable rational counterpart of `Convex.smoothMinDerivRight`. -/
@[expose] public def smoothMinDerivRightRat (δ u v : ℚ) : ℚ :=
  (1 + smoothAbsDerivRat δ (u - v)) / 2

/-- Definitional unfolding of `Convex.smoothMinDerivRightRat`. -/
public theorem smoothMinDerivRightRat_def (δ u v : ℚ) :
    smoothMinDerivRightRat δ u v = (1 + smoothAbsDerivRat δ (u - v)) / 2 := rfl

/-- Coercion from `Convex.smoothAbsRat` to `Convex.smoothAbs` over $\mathbb{R}$. -/
@[simp]
public theorem ratCast_smoothAbsRat (δ t : ℚ) :
    (smoothAbsRat δ t : ℝ) = smoothAbs (δ : ℝ) (t : ℝ) := by
  rw [smoothAbsRat_def, smoothAbs_def]
  have hiff : |t| ≤ δ ↔ |(t : ℝ)| ≤ (δ : ℝ) := by exact_mod_cast Iff.rfl
  by_cases h : |t| ≤ δ
  · have hR : |(t : ℝ)| ≤ (δ : ℝ) := hiff.1 h
    simp only [h, ↓reduceIte, hR]; push_cast; rfl
  · have hR : ¬ |(t : ℝ)| ≤ (δ : ℝ) := mt hiff.2 h
    simp only [h, ↓reduceIte, hR]; push_cast; rfl

/-- Coercion from `Convex.smoothMinRat` to `Convex.smoothMin` over $\mathbb{R}$. -/
@[simp]
public theorem ratCast_smoothMinRat (δ u v : ℚ) :
    (smoothMinRat δ u v : ℝ) = smoothMin (δ : ℝ) (u : ℝ) (v : ℝ) := by
  rw [smoothMinRat_def, smoothMin_def]; push_cast; rw [ratCast_smoothAbsRat]; push_cast; rfl

/-- Coercion from `Convex.smoothAbsDerivRat` to `Convex.smoothAbsDeriv` over $\mathbb{R}$. -/
@[simp]
public theorem ratCast_smoothAbsDerivRat (δ t : ℚ) :
    (smoothAbsDerivRat δ t : ℝ) = smoothAbsDeriv (δ : ℝ) (t : ℝ) := by
  rw [smoothAbsDerivRat_def, smoothAbsDeriv_def]; push_cast; rfl

/-- Coercion from `Convex.smoothMinDerivLeftRat` to `Convex.smoothMinDerivLeft` over
$\mathbb{R}$. -/
@[simp]
public theorem ratCast_smoothMinDerivLeftRat (δ u v : ℚ) :
    (smoothMinDerivLeftRat δ u v : ℝ) = smoothMinDerivLeft (δ : ℝ) (u : ℝ) (v : ℝ) := by
  rw [smoothMinDerivLeftRat_def, smoothMinDerivLeft_def]
  push_cast; rw [ratCast_smoothAbsDerivRat]; push_cast; rfl

/-- Coercion from `Convex.smoothMinDerivRightRat` to `Convex.smoothMinDerivRight` over
$\mathbb{R}$. -/
@[simp]
public theorem ratCast_smoothMinDerivRightRat (δ u v : ℚ) :
    (smoothMinDerivRightRat δ u v : ℝ) = smoothMinDerivRight (δ : ℝ) (u : ℝ) (v : ℝ) := by
  rw [smoothMinDerivRightRat_def, smoothMinDerivRight_def]
  push_cast; rw [ratCast_smoothAbsDerivRat]; push_cast; rfl

end RationalCounterparts

/-! ### Composition chain rule, Lipschitz gradient theorem, and `L`-smooth descent bounds -/

section CompositionAndDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain rule for `z ↦ Convex.smoothMin δ (f z) (g z)` ($\delta > 0$) on a real normed space. -/
public theorem hasFDerivAt_smoothMin_comp {f g : E → ℝ} {df dg : E →L[ℝ] ℝ} {x : E} {δ : ℝ}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hδ : 0 < δ) :
    HasFDerivAt (fun z ↦ smoothMin δ (f z) (g z))
      (smoothMinDerivLeft δ (f x) (g x) • df + smoothMinDerivRight δ (f x) (g x) • dg) x := by
  have hcomp := (hasFDerivAt_smoothMin hδ (f x, g x)).comp x (hf.prodMk hg)
  have hlin :
      (smoothMinDerivLeft δ (f x) (g x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          smoothMinDerivRight δ (f x) (g x) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (df.prod dg) =
      smoothMinDerivLeft δ (f x) (g x) • df + smoothMinDerivRight δ (f x) (g x) • dg := by
    ext v; simp
  simpa [Function.comp_def, hlin] using hcomp

/-- **Lipschitz-gradient composition bound for `Convex.smoothMin`**: on a convex subset $S$ of a
real normed space, if $f$ and $g$ have $L_f$- and $L_g$-Lipschitz Fréchet derivatives $df, dg$ on
$S$ with $\|df(z) - dg(z)\| \le G$ on $S$, then the composite derivative of
$z \mapsto m_\delta(f(z), g(z))$ is $(\max(L_f, L_g) + G^2 / (2\delta))$-Lipschitz on $S$. -/
public theorem norm_fderiv_smoothMin_comp_sub_le {S : Set E} {f g : E → ℝ}
    {df dg : E → (E →L[ℝ] ℝ)} {δ G Lf Lg : ℝ} (hS : Convex ℝ S)
    (hf : ∀ z ∈ S, HasFDerivAt f (df z) z)
    (hg : ∀ z ∈ S, HasFDerivAt g (dg z) z)
    (hδ : 0 < δ)
    (hG : ∀ z ∈ S, ‖df z - dg z‖ ≤ G)
    (hLf : ∀ x ∈ S, ∀ y ∈ S, ‖df x - df y‖ ≤ Lf * ‖x - y‖)
    (hLg : ∀ x ∈ S, ∀ y ∈ S, ‖dg x - dg y‖ ≤ Lg * ‖x - y‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖(smoothMinDerivLeft δ (f x) (g x) • df x + smoothMinDerivRight δ (f x) (g x) • dg x) -
      (smoothMinDerivLeft δ (f y) (g y) • df y + smoothMinDerivRight δ (f y) (g y) • dg y)‖ ≤
      (max Lf Lg + G ^ 2 / (2 * δ)) * ‖x - y‖ := by
  set αx := smoothMinDerivLeft δ (f x) (g x); set βx := smoothMinDerivRight δ (f x) (g x)
  set αy := smoothMinDerivLeft δ (f y) (g y); set βy := smoothMinDerivRight δ (f y) (g y)
  have hsum : αx + βx = 1 := smoothMinDerivLeft_add_right δ (f x) (g x)
  have hsum_y : αy + βy = 1 := smoothMinDerivLeft_add_right δ (f y) (g y)
  have hdecomp : (αx • df x + βx • dg x) - (αy • df y + βy • dg y) =
      αx • (df x - df y) + βx • (dg x - dg y) + (αx - αy) • (df y - dg y) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination (dg y v) * (hsum - hsum_y)
  have hG_nonneg : 0 ≤ G := (norm_nonneg _).trans (hG y hy)
  have hdiff_lip : |(f x - g x) - (f y - g y)| ≤ G * ‖x - y‖ := by
    have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z ↦ f z - g z)
      (f' := fun z ↦ df z - dg z) (C := G)
      (fun z hz ↦ ((hf z hz).sub (hg z hz)).hasFDerivWithinAt) hG hy hx
    simpa [Real.norm_eq_abs] using hmv
  have hα_lip : |αx - αy| ≤ G * ‖x - y‖ / (2 * δ) :=
    (abs_smoothMinDerivLeft_sub_le hδ (f x) (g x) (f y) (g y)).trans
      (div_le_div_of_nonneg_right hdiff_lip (by positivity))
  have hαx_nn : 0 ≤ αx := smoothMinDerivLeft_nonneg δ (f x) (g x)
  have hβx_nn : 0 ≤ βx := smoothMinDerivRight_nonneg δ (f x) (g x)
  have hnorm1 : ‖αx • (df x - df y)‖ ≤ αx * (max Lf Lg * ‖x - y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαx_nn]
    exact mul_le_mul_of_nonneg_left
      ((hLf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left Lf Lg) (norm_nonneg _)))
      hαx_nn
  have hnorm2 : ‖βx • (dg x - dg y)‖ ≤ βx * (max Lf Lg * ‖x - y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβx_nn]
    exact mul_le_mul_of_nonneg_left
      ((hLg x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right Lf Lg) (norm_nonneg _)))
      hβx_nn
  have hnorm3 : ‖(αx - αy) • (df y - dg y)‖ ≤ G ^ 2 / (2 * δ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul : |αx - αy| * ‖df y - dg y‖ ≤ (G * ‖x - y‖ / (2 * δ)) * G :=
      mul_le_mul hα_lip (hG y hy) (norm_nonneg _) (by positivity)
    linarith [show (G * ‖x - y‖ / (2 * δ)) * G = G ^ 2 / (2 * δ) * ‖x - y‖ by ring]
  have htri : ‖αx • (df x - df y) + βx • (dg x - dg y) + (αx - αy) • (df y - dg y)‖ ≤
      ‖αx • (df x - df y)‖ + ‖βx • (dg x - dg y)‖ + ‖(αx - αy) • (df y - dg y)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [hdecomp]
  linarith [show αx * (max Lf Lg * ‖x - y‖) + βx * (max Lf Lg * ‖x - y‖) =
      max Lf Lg * ‖x - y‖ by linear_combination (max Lf Lg * ‖x - y‖) * hsum]

/-- **$L$-smooth quadratic sandwich bound on a convex set**: if $\varphi : E \to \mathbb{R}$ has
an $L$-Lipschitz Fréchet derivative $d\varphi$ on a convex subset $S \subseteq E$, then for all
$x, y \in S$, $|\varphi(y) - \varphi(x) - d\varphi(x)(y - x)| \le \frac{L}{2}\|y - x\|^2$. -/
public theorem smooth_descent_of_lipschitz_fderiv {S : Set E} {φ : E → ℝ}
    {dφ : E → (E →L[ℝ] ℝ)} {L : ℝ}
    (hS : Convex ℝ S)
    (hφ : ∀ z ∈ S, HasFDerivAt φ (dφ z) z)
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖dφ x - dφ y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    |φ y - φ x - dφ x (y - x)| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let z : ℝ → E := fun t ↦ x + t • (y - x)
  have hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ S := fun t ht ↦ by
    rw [show z t = (1 - t) • x + t • y by simp only [z, sub_smul, one_smul, smul_sub]; abel]
    exact hS hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (y - x) t := fun t ↦ by
    simpa [z] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  let h₁ : ℝ → ℝ := fun t ↦ φ (z t) - φ x - t * dφ x (y - x)
  let h₂ : ℝ → ℝ := fun t ↦ (L / 2) * ‖y - x‖ ^ 2 * t ^ 2
  have hh₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h₁ ((dφ (z t) - dφ x) (y - x)) t := fun t ht ↦ by
    have hcomp : HasDerivAt (fun τ : ℝ ↦ φ (z τ)) (dφ (z t) (y - x)) t :=
      (hφ (z t) (hz_mem t ht)).comp_hasDerivAt t (hz_deriv t)
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * dφ x (y - x)) (dφ x (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (dφ x (y - x))
    simpa [h₁] using (hcomp.sub_const (φ x)).fun_sub hlin
  have hh₂ : ∀ t : ℝ, HasDerivAt h₂ (L * t * ‖y - x‖ ^ 2) t := fun t ↦ by
    have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hmul := hpow.const_mul ((L / 2) * ‖y - x‖ ^ 2)
    rwa [show (L / 2) * ‖y - x‖ ^ 2 * (2 * t) = L * t * ‖y - x‖ ^ 2 by ring] at hmul
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(dφ (z t) - dφ x) (y - x)| ≤ L * t * ‖y - x‖ ^ 2 := fun t ht ↦ by
    have h1 : |(dφ (z t) - dφ x) (y - x)| ≤ ‖dφ (z t) - dφ x‖ * ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using (dφ (z t) - dφ x).le_opNorm (y - x)
    have h2 : ‖dφ (z t) - dφ x‖ ≤ L * (t * ‖y - x‖) := by
      simpa [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using hL (z t) (hz_mem t ht) x hx
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (y - x))
    linarith [show L * (t * ‖y - x‖) * ‖y - x‖ = L * t * ‖y - x‖ ^ 2 by ring]
  have hmono_sub : MonotoneOn (fun t ↦ h₂ t - h₁ t) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hh₂ t).fun_sub (hh₁ t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦
        ((hh₂ t).fun_sub (hh₁ t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [((hh₂ t).fun_sub (hh₁ t ht')).deriv]; linarith [(abs_le.1 (hbound t ht')).2]
  have hmono_add : MonotoneOn (fun t ↦ h₂ t + h₁ t) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ ((hh₂ t).fun_add (hh₁ t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦
        ((hh₂ t).fun_add (hh₁ t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [((hh₂ t).fun_add (hh₁ t ht')).deriv]; linarith [(abs_le.1 (hbound t ht')).1]
  have hsub01 := hmono_sub (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    zero_le_one
  have hadd01 := hmono_add (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [h₁, h₂, z, zero_smul, add_zero, sub_self, zero_mul, one_smul, add_sub_cancel,
    one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_pow,
    mul_one] at hsub01 hadd01
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **$L$-smooth one-sided quadratic lower bound on a convex set**:
$\varphi(x) + d\varphi(x)(y - x) - \frac{L}{2}\|y - x\|^2 \le \varphi(y)$. -/
public theorem smooth_descent_lower_bound {S : Set E} {φ : E → ℝ}
    {dφ : E → (E →L[ℝ] ℝ)} {L : ℝ}
    (hS : Convex ℝ S)
    (hφ : ∀ z ∈ S, HasFDerivAt φ (dφ z) z)
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖dφ x - dφ y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    φ x + dφ x (y - x) - (L / 2) * ‖y - x‖ ^ 2 ≤ φ y := by
  linarith [(abs_le.1 (smooth_descent_of_lipschitz_fderiv hS hφ hL hx hy)).1]

/-- **$L$-smooth one-sided quadratic upper bound on a convex set**:
$\varphi(y) \le \varphi(x) + d\varphi(x)(y - x) + \frac{L}{2}\|y - x\|^2$. -/
public theorem smooth_descent_upper_bound {S : Set E} {φ : E → ℝ}
    {dφ : E → (E →L[ℝ] ℝ)} {L : ℝ}
    (hS : Convex ℝ S)
    (hφ : ∀ z ∈ S, HasFDerivAt φ (dφ z) z)
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖dφ x - dφ y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    φ y ≤ φ x + dφ x (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  linarith [(abs_le.1 (smooth_descent_of_lipschitz_fderiv hS hφ hL hx hy)).2]

end CompositionAndDescent

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness for `Convex.min_sub_smoothMin_le`: at $(0, 0)$ with $\delta = 1$, the
approximation gap attains $1 / 4$. -/
public theorem min_sub_smoothMin_zero_zero : min (0 : ℝ) 0 - smoothMin 1 0 0 = 1 / 4 := by
  rw [min_self, smoothMin_self zero_lt_one]; norm_num

/-- Exact-agreement witness for `Convex.smoothMin_eq_min_of_le_abs`: at $(0, 2)$ with $\delta = 1$,
the approximation gap vanishes. -/
public theorem min_sub_smoothMin_zero_two : min (0 : ℝ) 2 - smoothMin 1 0 2 = 0 := by
  rw [smoothMin_eq_min_of_le_abs (by norm_num), sub_self]

/-- Non-concavity witness: `Convex.smoothAbs 1` is convex but not concave on $\mathbb{R}$. -/
public theorem not_concaveOn_smoothAbs_one : ¬ ConcaveOn ℝ Set.univ (smoothAbs 1) := by
  intro hconc
  have h := hconc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : smoothAbs 1 0 = 1 / 2 := by rw [smoothAbs_of_abs_le (by norm_num)]; norm_num
  have h1 : smoothAbs 1 1 = 1 := by rw [smoothAbs_of_abs_le (by norm_num)]; norm_num
  have hm1 : smoothAbs 1 (-1) = 1 := by rw [smoothAbs_neg, h1]
  rw [show (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 by norm_num, h0, hm1, h1] at h
  norm_num at h

end Witnesses

end Convex
