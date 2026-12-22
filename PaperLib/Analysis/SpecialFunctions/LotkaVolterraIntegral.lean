module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lotka--Volterra Integral Equation Roots and Rational Approximations

This module develops the exact Lambert $W$ representation, monotonicity, rational enclosures, and
rescaling theory for the sub-unit root of the Lotka--Volterra integral equation
$x - \ln x = y - \ln y$ ($y > 1$, $0 < x < 1$), following Lundström and Söderbacka (2023).

Writing $Y(y) = y e^{-y} \in (0, e^{-1})$ for $y > 1$, the sub-unit solution is
$x = \mathrm{lvSubRoot}(y) := -W_0(-y e^{-y}) = z(y) Y(y)$, where the ratio
$z(y) = \mathrm{lvRatio}(y) = e^{\mathrm{lvSubRoot}(y)} \in (1, e)$ solves $\ln z / z = Y(y)$ and
is strictly decreasing on $[1, \infty)$. Rational lower and upper bounds
$f_0(z) < f_2(z) < \ln z < f_1(z)$ on $(1, e)$ for $f_i(z) = (z - 1)/(c_i z + d_i)$ yield
strictly decreasing algebraic approximations $1 < z_1(y) < z(y) < z_2(y) < z_0(y) < e$ and
corresponding rescaled enclosures for $x - H \ln x = u - H \ln u$ ($0 < H < u$, $0 < x < H$).

## Main declarations

* `Real.lvSubRoot`, `Real.lvSubRoot_def`, `Real.lvSubRoot_apply`, `Real.lvSubRoot_one`,
  `Real.lvSubRoot_of_le_one`, `Real.lvSubRoot_mul_exp_neg`, `Real.lvSubRoot_pos`,
  `Real.lvSubRoot_le_one`, `Real.lvSubRoot_lt_one`, `Real.lvSubRoot_mem_Ioo`,
  `Real.lvSubRoot_sub_log`, `Real.lvSubRoot_eq_iff_of_le`, `Real.lvSubRoot_eq_iff`,
  `Real.strictAntiOn_lvSubRoot_Ici`, `Real.strictAntiOn_lvSubRoot`: sub-unit root of
  $x - \ln x = y - \ln y$, uniqueness, and strict antitonicity on $[1, \infty)$ and $(1, \infty)$.
* `Real.mul_lvSubRoot_div_pos`, `Real.mul_lvSubRoot_div_lt`,
  `Real.mul_lvSubRoot_div_sub_mul_log`, `Real.sub_mul_log_eq_iff_eq_mul_lvSubRoot_div`: rescaled
  root $H \cdot \mathrm{lvSubRoot}(u / H)$ of $x - H \ln x = u - H \ln u$ for $0 < H < u$.
* `Real.strictAntiOn_mul_exp_neg_Ici`, `Real.strictMonoOn_log_div_Icc`,
  `Real.strictMonoOn_log_div_Ioo`: monotonicity of $y \mapsto y e^{-y}$ on $[1, \infty)$ and
  $z \mapsto \ln z / z$ on $[1, e]$.
* `Real.lvRatioApprox₀`, `Real.lvRatioApprox₀_def`, `Real.lvRatioApprox₀_apply`,
  `Real.lvRatioApprox₀_one`: linear rational upper approximation $z_0(y)$ and its unfolding
  identities.
* `Real.lvRatio`, `Real.lvRatio_def`, `Real.lvRatio_apply`, `Real.lvRatio_eq_exp_lvSubRoot`,
  `Real.lvRatio_one`, `Real.lvSubRoot_eq_lvRatio_mul`, `Real.lvRatio_pos`, `Real.one_lt_lvRatio`,
  `Real.lvRatio_lt_exp_one`, `Real.lvRatio_mem_Ioo`, `Real.log_lvRatio_div_lvRatio`,
  `Real.strictAntiOn_lvRatio_Ici`, `Real.strictAntiOn_lvRatio`: ratio $z(y) = x / (y e^{-y})$,
  exponential representation, bounds $1 < z(y) < e$, and strict antitonicity.
* `Real.lvRatioC0`, `Real.lvRatioC1`, `Real.lvRatioC2`, `Real.lvRatioD`,
  `Real.lvRatioApprox₀`, `Real.lvRatioApproxQuad`, `Real.lvRatioApprox₁`,
  `Real.lvRatioApprox₂`: coefficients and algebraic approximations $z_0, z_1, z_2$, with `_def`,
  `_apply`, and endpoint evaluations at $y = 1$.
* `Real.rat_log_bounds_on_Ioo`, `Real.lvRatio_chain_lt`: logarithmic rational bounds on $(1, e)$
  and full chain $1 < z_1(y) < z(y) < z_2(y) < z_0(y) < e$ for $y > 1$.
* `Real.strictAntiOn_lvRatioApprox₀_Ici`, `Real.strictAntiOn_lvRatioApprox₀`,
  `Real.strictAntiOn_lvRatioApprox₁_Ici`, `Real.strictAntiOn_lvRatioApprox₁`,
  `Real.strictAntiOn_lvRatioApprox₂_Ici`, `Real.strictAntiOn_lvRatioApprox₂`,
  `Real.strictAntiOn_lvRatioApprox₁_mul_Ici`, `Real.strictAntiOn_lvRatioApprox₁_mul`,
  `Real.strictAntiOn_lvRatioApprox₂_mul_Ici`, `Real.strictAntiOn_lvRatioApprox₂_mul`,
  `Real.strictAntiOn_lvRatioApprox₀_mul_Ici`, `Real.strictAntiOn_lvRatioApprox₀_mul`: strict
  antitonicity of $z_0, z_1, z_2$ and of $y \mapsto z_i(y) y e^{-y}$ ($i = 0, 1, 2$) on
  $[1, \infty)$ and $(1, \infty)$.
* `Real.lvSubRoot_mul_bounds`, `Real.sub_mul_log_eq_bounds`, `Real.tendsto_lvSubRoot_atTop`,
  `Real.tendsto_lvRatio_atTop`, `Real.tendsto_lvRatioApprox₁_atTop`,
  `Real.tendsto_lvRatioApprox₂_atTop`, `Real.tendsto_lvRatioApprox₀_atTop`,
  `Real.lvSubRoot_two_bounds`, `Real.lvRatio_chain_lt_two`, `Real.lvSubRoot_mul_bounds_two_four`,
  `Real.lvRatioApprox₁_one_lt_lvRatio_one`, `Real.not_strictAntiOn_lvSubRoot_Ioi_zero`,
  `Real.not_strictAntiOn_lvRatio_Ioi_zero`: rescaled bounds, asymptotic limits at $+\infty$,
  concrete numerical witnesses, and endpoint/domain sharpness results.

## References

* Niklas L. P. Lundström, Gunnar J. Söderbacka, *Estimates of size of cycle in a predator-prey
  system II*, arXiv:2311.16735 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private auxiliary bounds on $e$ and interval sign helpers -/

private lemma exp_one_gt_one : (1 : ℝ) < exp 1 :=
  one_lt_exp_iff.mpr zero_lt_one

private lemma exp_one_sub_one_pos : 0 < exp 1 - 1 :=
  sub_pos.mpr exp_one_gt_one

private lemma exp_one_sub_two_pos : 0 < exp 1 - 2 :=
  sub_pos.mpr exp_one_gt_two

private lemma lv_mul_exp_neg_le_exp_neg_one (y : ℝ) : y * exp (-y) ≤ exp (-1) := by
  calc
    y * exp (-y) = ((y - 1) + 1) * exp (-y) := by ring
    _ ≤ exp (y - 1) * exp (-y) :=
      mul_le_mul_of_nonneg_right (add_one_le_exp (y - 1)) (exp_pos (-y)).le
    _ = exp (-1) := by
      rw [← exp_add]
      ring_nf

private lemma neg_exp_neg_one_le_neg_mul_exp_neg (y : ℝ) : -exp (-1) ≤ -y * exp (-y) := by
  have h : y * exp (-y) ≤ exp (-1) := lv_mul_exp_neg_le_exp_neg_one y
  linarith

private lemma neg_mul_exp_neg_lt_zero {y : ℝ} (hy : 0 < y) : -y * exp (-y) < 0 := by
  have h : 0 < y * exp (-y) := mul_pos hy (exp_pos (-y))
  linarith

private lemma neg_on_Ioo_of_deriv_neg_pos {g : ℝ → ℝ} {a m b : ℝ}
    (ham : a < m) (hmb : m < b) (hg : ContinuousOn g (Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hdec : ∀ x ∈ Ioo a m, deriv g x < 0)
    (hinc : ∀ x ∈ Ioo m b, 0 < deriv g x) :
    ∀ z ∈ Ioo a b, g z < 0 := by
  have hanti : StrictAntiOn g (Icc a m) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a m)
      (hg.mono (Icc_subset_Icc_right hmb.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hdec x hx
  have hmono : StrictMonoOn g (Icc m b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc m b)
      (hg.mono (Icc_subset_Icc_left ham.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hinc x hx
  intro z hz
  rcases le_or_gt z m with hzm | hmz
  · calc
      g z < g a := hanti (left_mem_Icc.mpr ham.le) ⟨hz.1.le, hzm⟩ hz.1
      _ = 0 := hga
  · calc
      g z < g b := hmono ⟨hmz.le, hz.2.le⟩ (right_mem_Icc.mpr hmb.le) hz.2
      _ = 0 := hgb

private lemma pos_on_Ioo_of_deriv_pos_neg {g : ℝ → ℝ} {a m b : ℝ}
    (ham : a < m) (hmb : m < b) (hg : ContinuousOn g (Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hinc : ∀ x ∈ Ioo a m, 0 < deriv g x)
    (hdec : ∀ x ∈ Ioo m b, deriv g x < 0) :
    ∀ z ∈ Ioo a b, 0 < g z := by
  have hneg : ∀ z ∈ Ioo a b, (-g) z < 0 := by
    refine neg_on_Ioo_of_deriv_neg_pos ham hmb hg.neg (by simp [hga]) (by simp [hgb]) ?_ ?_
    · intro x hx
      rw [deriv.neg]
      exact neg_lt_zero.mpr (hinc x hx)
    · intro x hx
      rw [deriv.neg]
      exact neg_pos.mpr (hdec x hx)
  intro z hz
  exact neg_lt_zero.mp (hneg z hz)

/-! ### Monotonicity of $y \mapsto y e^{-y}$ and $z \mapsto \ln z / z$ -/

/-- The map $y \mapsto y e^{-y}$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_mul_exp_neg_Ici :
    StrictAntiOn (fun y : ℝ ↦ y * exp (-y)) (Ici (1 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (continuous_id.mul (continuous_exp.comp continuous_neg)).continuousOn fun y hy ↦ ?_
  rw [interior_Ici, mem_Ioi] at hy
  have hderiv : HasDerivAt (fun t : ℝ ↦ t * exp (-t)) ((1 - y) * exp (-y)) y := by
    have h := (hasDerivAt_id' y).mul ((hasDerivAt_neg y).exp)
    convert h using 1
    ring
  rw [hderiv.deriv]
  exact mul_neg_of_neg_of_pos (by linarith) (exp_pos (-y))

/-- The map $z \mapsto \ln z / z$ is strictly increasing on $[1, e]$. -/
theorem strictMonoOn_log_div_Icc :
    StrictMonoOn (fun z : ℝ ↦ log z / z) (Icc (1 : ℝ) (exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (exp 1)) ?_ ?_
  · exact (continuousOn_log.mono fun z hz ↦ (zero_lt_one.trans_le (mem_Icc.mp hz).1).ne').div
      continuousOn_id fun z hz ↦ (zero_lt_one.trans_le (mem_Icc.mp hz).1).ne'
  · intro z hz
    rw [interior_Icc] at hz
    have hz0 : 0 < z := zero_lt_one.trans hz.1
    have hderiv : HasDerivAt (fun t : ℝ ↦ log t / t) ((1 - log z) / z ^ 2) z := by
      have h := (hasDerivAt_log hz0.ne').div (hasDerivAt_id' z) hz0.ne'
      convert h using 1
      rw [inv_mul_cancel₀ hz0.ne', mul_one]
    rw [hderiv.deriv]
    have hlog : log z < 1 := by
      simpa [log_exp] using log_lt_log hz0 hz.2
    exact div_pos (sub_pos.mpr hlog) (sq_pos_of_pos hz0)

/-- The map $z \mapsto \ln z / z$ is strictly increasing on $(1, e)$. -/
theorem strictMonoOn_log_div_Ioo :
    StrictMonoOn (fun z : ℝ ↦ log z / z) (Ioo (1 : ℝ) (exp 1)) :=
  strictMonoOn_log_div_Icc.mono Ioo_subset_Icc_self

/-! ### Sub-unit root of $x - \ln x = y - \ln y$ -/

/-- The sub-unit root of the Lotka--Volterra integral equation $x - \ln x = y - \ln y$, defined
explicitly via the principal Lambert $W$ branch as $\mathrm{lvSubRoot}(y) = -W_0(-y e^{-y})$. -/
noncomputable def lvSubRoot (y : ℝ) : ℝ :=
  -lambertW (-y * exp (-y))

/-- Definitional unfolding of `Real.lvSubRoot`. -/
theorem lvSubRoot_def : lvSubRoot = fun y : ℝ ↦ -lambertW (-y * exp (-y)) :=
  rfl

/-- Pointwise unfolding of `Real.lvSubRoot`. -/
theorem lvSubRoot_apply (y : ℝ) : lvSubRoot y = -lambertW (-y * exp (-y)) :=
  rfl

/-- Endpoint evaluation $\mathrm{lvSubRoot}(1) = 1$. -/
@[simp, grind =]
theorem lvSubRoot_one : lvSubRoot 1 = 1 := by
  rw [lvSubRoot_apply]
  simp

/-- Identity branch on $(-\infty, 1]$: for every $y \le 1$, $\mathrm{lvSubRoot}(y) = y$. -/
theorem lvSubRoot_of_le_one {y : ℝ} (hy1 : y ≤ 1) : lvSubRoot y = y := by
  rw [lvSubRoot_apply]
  have hw : -1 ≤ -y := by linarith
  have hmul : -y * exp (-y) = (-y) * exp (-y) := rfl
  rw [hmul, lambertW_mul_exp_self hw, neg_neg]

/-- Defining exponential-product relation: $\mathrm{lvSubRoot}(y) e^{-\mathrm{lvSubRoot}(y)} =
y e^{-y}$ for every $y \in \mathbb{R}$. -/
theorem lvSubRoot_mul_exp_neg (y : ℝ) :
    lvSubRoot y * exp (-lvSubRoot y) = y * exp (-y) := by
  rw [lvSubRoot_apply, neg_neg]
  have hge : -exp (-1) ≤ -y * exp (-y) := neg_exp_neg_one_le_neg_mul_exp_neg y
  have hW := lambertW_mul_exp hge
  linarith

/-- Positivity of the sub-unit root: $\mathrm{lvSubRoot}(y) > 0$ for every $y > 0$. -/
theorem lvSubRoot_pos {y : ℝ} (hy : 0 < y) : 0 < lvSubRoot y := by
  rw [lvSubRoot_apply]
  have hlt : -y * exp (-y) < 0 := neg_mul_exp_neg_lt_zero hy
  have hge : -exp (-1) ≤ -y * exp (-y) := neg_exp_neg_one_le_neg_mul_exp_neg y
  have hzero : -exp (-1) ≤ (0 : ℝ) := (neg_lt_zero.mpr (exp_pos (-1))).le
  have hW : lambertW (-y * exp (-y)) < 0 := by
    simpa [lambertW_zero] using lambertW_strictMonoOn hge hzero hlt
  linarith

/-- Global upper bound $\mathrm{lvSubRoot}(y) \le 1$ for every $y \in \mathbb{R}$. -/
theorem lvSubRoot_le_one (y : ℝ) : lvSubRoot y ≤ 1 := by
  rw [lvSubRoot_apply]
  have hW : -1 ≤ lambertW (-y * exp (-y)) :=
    lambertW_ge_neg_one (neg_exp_neg_one_le_neg_mul_exp_neg y)
  linarith

/-- Strict sub-unit bound $\mathrm{lvSubRoot}(y) < 1$ for every $y > 1$. -/
theorem lvSubRoot_lt_one {y : ℝ} (hy : 1 < y) : lvSubRoot y < 1 := by
  rw [lvSubRoot_apply]
  have hlt : y * exp (-y) < exp (-1) := by
    simpa using strictAntiOn_mul_exp_neg_Ici self_mem_Ici hy.le hy
  have hW : -1 < lambertW (-y * exp (-y)) := lambertW_neg_one_lt (by linarith)
  linarith

/-- Open unit-interval membership $\mathrm{lvSubRoot}(y) \in (0, 1)$ for every $y > 1$. -/
theorem lvSubRoot_mem_Ioo {y : ℝ} (hy : 1 < y) : lvSubRoot y ∈ Ioo (0 : ℝ) 1 :=
  ⟨lvSubRoot_pos (zero_lt_one.trans hy), lvSubRoot_lt_one hy⟩

/-- Lotka--Volterra integral identity: $\mathrm{lvSubRoot}(y) - \ln(\mathrm{lvSubRoot}(y)) =
y - \ln y$ for every $y > 0$. -/
theorem lvSubRoot_sub_log {y : ℝ} (hy : 0 < y) :
    lvSubRoot y - log (lvSubRoot y) = y - log y := by
  have hxpos : 0 < lvSubRoot y := lvSubRoot_pos hy
  have hlog := congrArg log (lvSubRoot_mul_exp_neg y)
  rw [log_mul hxpos.ne' (exp_ne_zero _), log_mul hy.ne' (exp_ne_zero _),
    log_exp, log_exp] at hlog
  linarith

/-- Uniqueness on $(0, 1]$ for $y \ge 1$: for $y \ge 1$ and $0 < x \le 1$,
$x - \ln x = y - \ln y$ if and only if $x = \mathrm{lvSubRoot}(y)$. -/
theorem lvSubRoot_eq_iff_of_le {y x : ℝ} (hy : 1 ≤ y) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x - log x = y - log y ↔ x = lvSubRoot y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hge : -exp (-1) ≤ -y * exp (-y) := neg_exp_neg_one_le_neg_mul_exp_neg y
  have hwx : -1 ≤ -x := by linarith
  calc
    x - log x = y - log y ↔ log x - x = log y - y := by
      constructor <;> intro h <;> linarith
    _ ↔ exp (log x - x) = exp (log y - y) := exp_eq_exp.symm
    _ ↔ x * exp (-x) = y * exp (-y) := by
      rw [exp_sub, exp_sub, exp_log hx0, exp_log hy0, div_eq_mul_inv, div_eq_mul_inv,
        ← exp_neg, ← exp_neg]
    _ ↔ (-x) * exp (-x) = -y * exp (-y) := by
      constructor <;> intro h <;> linarith
    _ ↔ lambertW (-y * exp (-y)) = -x := (lambertW_eq_iff hge hwx).symm
    _ ↔ x = lvSubRoot y := by
      rw [lvSubRoot_apply]
      constructor <;> intro h <;> linarith

/-- Uniqueness of the sub-unit root: for $y > 1$ and $0 < x < 1$,
$x - \ln x = y - \ln y$ if and only if $x = \mathrm{lvSubRoot}(y)$. -/
theorem lvSubRoot_eq_iff {y x : ℝ} (hy : 1 < y) (hx0 : 0 < x) (hx1 : x < 1) :
    x - log x = y - log y ↔ x = lvSubRoot y :=
  lvSubRoot_eq_iff_of_le hy.le hx0 hx1.le

/-- `Real.lvSubRoot` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_lvSubRoot_Ici : StrictAntiOn lvSubRoot (Ici (1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hmul : y₂ * exp (-y₂) < y₁ * exp (-y₁) := strictAntiOn_mul_exp_neg_Ici hy₁ hy₂ hy
  have hge₁ : -exp (-1) ≤ -y₁ * exp (-y₁) := neg_exp_neg_one_le_neg_mul_exp_neg y₁
  have hge₂ : -exp (-1) ≤ -y₂ * exp (-y₂) := neg_exp_neg_one_le_neg_mul_exp_neg y₂
  have hW : lambertW (-y₁ * exp (-y₁)) < lambertW (-y₂ * exp (-y₂)) :=
    lambertW_strictMonoOn hge₁ hge₂ (by linarith)
  rw [lvSubRoot_apply, lvSubRoot_apply]
  linarith

/-- `Real.lvSubRoot` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_lvSubRoot : StrictAntiOn lvSubRoot (Ioi (1 : ℝ)) :=
  strictAntiOn_lvSubRoot_Ici.mono Ioi_subset_Ici_self

/-- Positivity of the rescaled root $H \cdot \mathrm{lvSubRoot}(u / H)$ for $H, u > 0$. -/
theorem mul_lvSubRoot_div_pos {H u : ℝ} (hH : 0 < H) (hu : 0 < u) :
    0 < H * lvSubRoot (u / H) :=
  mul_pos hH (lvSubRoot_pos (div_pos hu hH))

/-- Upper bound $H \cdot \mathrm{lvSubRoot}(u / H) < H$ for $0 < H < u$. -/
theorem mul_lvSubRoot_div_lt {H u : ℝ} (hH : 0 < H) (hu : H < u) :
    H * lvSubRoot (u / H) < H := by
  have hy : 1 < u / H := (one_lt_div hH).mpr hu
  calc
    H * lvSubRoot (u / H) < H * 1 := mul_lt_mul_of_pos_left (lvSubRoot_lt_one hy) hH
    _ = H := mul_one H

/-- Rescaled Lotka--Volterra identity: for $H, u > 0$, $x = H \cdot \mathrm{lvSubRoot}(u / H)$
solves $x - H \ln x = u - H \ln u$. -/
theorem mul_lvSubRoot_div_sub_mul_log {H u : ℝ} (hH : 0 < H) (hu : 0 < u) :
    H * lvSubRoot (u / H) - H * log (H * lvSubRoot (u / H)) = u - H * log u := by
  have hy : 0 < u / H := div_pos hu hH
  have hx : 0 < lvSubRoot (u / H) := lvSubRoot_pos hy
  have hsub := lvSubRoot_sub_log hy
  have hmul : H * (lvSubRoot (u / H) - log (lvSubRoot (u / H))) = H * (u / H - log (u / H)) :=
    congrArg (H * ·) hsub
  rw [log_mul hH.ne' hx.ne']
  rw [log_div hu.ne' hH.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hH.ne'] at hmul
  linarith

/-- Uniqueness of the rescaled sub-unit root: for $0 < H < u$ and $0 < x < H$,
$x - H \ln x = u - H \ln u$ if and only if $x = H \cdot \mathrm{lvSubRoot}(u / H)$. -/
theorem sub_mul_log_eq_iff_eq_mul_lvSubRoot_div {H u x : ℝ}
    (hH : 0 < H) (hu : H < u) (hx0 : 0 < x) (hxH : x < H) :
    x - H * log x = u - H * log u ↔ x = H * lvSubRoot (u / H) := by
  have hu0 : 0 < u := hH.trans hu
  have hy : 1 < u / H := (one_lt_div hH).mpr hu
  have hxr : 0 < x / H := div_pos hx0 hH
  have hxr1 : x / H < 1 := (div_lt_one hH).mpr hxH
  have hscale : x - H * log x = u - H * log u ↔
      x / H - log (x / H) = u / H - log (u / H) := by
    rw [log_div hx0.ne' hH.ne', log_div hu0.ne' hH.ne']
    constructor <;> intro h
    · have h' : (x - H * log x) / H = (u - H * log u) / H := congrArg (· / H) h
      field_simp [hH.ne'] at h' ⊢
      linarith
    · have h' : H * (x / H - (log x - log H)) = H * (u / H - (log u - log H)) :=
        congrArg (H * ·) h
      field_simp [hH.ne'] at h'
      linarith
  rw [hscale, lvSubRoot_eq_iff hy hxr hxr1]
  constructor <;> intro h
  · rw [← h, mul_div_cancel₀ _ hH.ne']
  · rw [h, mul_div_cancel_left₀ _ hH.ne']

/-! ### Ratio function `lvRatio` and relation to $\ln z / z$ -/

/-- The ratio $z(y) = \mathrm{lvSubRoot}(y) / (y e^{-y})$ normalizing the sub-unit root of
$x - \ln x = y - \ln y$. -/
noncomputable def lvRatio (y : ℝ) : ℝ :=
  lvSubRoot y / (y * exp (-y))

/-- Definitional unfolding of `Real.lvRatio`. -/
theorem lvRatio_def : lvRatio = fun y : ℝ ↦ lvSubRoot y / (y * exp (-y)) :=
  rfl

/-- Pointwise unfolding of `Real.lvRatio`. -/
theorem lvRatio_apply (y : ℝ) : lvRatio y = lvSubRoot y / (y * exp (-y)) :=
  rfl

/-- Exponential representation $\mathrm{lvRatio}(y) = e^{\mathrm{lvSubRoot}(y)}$ for $y > 0$. -/
theorem lvRatio_eq_exp_lvSubRoot {y : ℝ} (hy : 0 < y) :
    lvRatio y = exp (lvSubRoot y) := by
  have hx : 0 < lvSubRoot y := lvSubRoot_pos hy
  rw [lvRatio_apply, ← lvSubRoot_mul_exp_neg y, div_mul_cancel_left₀ hx.ne', exp_neg, inv_inv]

/-- Endpoint evaluation $\mathrm{lvRatio}(1) = e$. -/
@[simp, grind =]
theorem lvRatio_one : lvRatio 1 = exp 1 := by
  rw [lvRatio_eq_exp_lvSubRoot zero_lt_one, lvSubRoot_one]

/-- Factorization $\mathrm{lvSubRoot}(y) = \mathrm{lvRatio}(y) \cdot (y e^{-y})$ for $y > 0$. -/
theorem lvSubRoot_eq_lvRatio_mul {y : ℝ} (hy : 0 < y) :
    lvSubRoot y = lvRatio y * (y * exp (-y)) := by
  have hY : y * exp (-y) ≠ 0 := (mul_pos hy (exp_pos (-y))).ne'
  rw [lvRatio_apply, div_mul_cancel₀ _ hY]

/-- Positivity $\mathrm{lvRatio}(y) > 0$ for $y > 0$. -/
theorem lvRatio_pos {y : ℝ} (hy : 0 < y) : 0 < lvRatio y := by
  rw [lvRatio_eq_exp_lvSubRoot hy]
  exact exp_pos _

/-- Lower bound $\mathrm{lvRatio}(y) > 1$ for $y > 1$. -/
theorem one_lt_lvRatio {y : ℝ} (hy : 1 < y) : 1 < lvRatio y := by
  rw [lvRatio_eq_exp_lvSubRoot (zero_lt_one.trans hy), one_lt_exp_iff]
  exact lvSubRoot_pos (zero_lt_one.trans hy)

/-- Upper bound $\mathrm{lvRatio}(y) < e$ for $y > 1$. -/
theorem lvRatio_lt_exp_one {y : ℝ} (hy : 1 < y) : lvRatio y < exp 1 := by
  rw [lvRatio_eq_exp_lvSubRoot (zero_lt_one.trans hy), exp_lt_exp]
  exact lvSubRoot_lt_one hy

/-- Open-interval membership $\mathrm{lvRatio}(y) \in (1, e)$ for $y > 1$. -/
theorem lvRatio_mem_Ioo {y : ℝ} (hy : 1 < y) : lvRatio y ∈ Ioo (1 : ℝ) (exp 1) :=
  ⟨one_lt_lvRatio hy, lvRatio_lt_exp_one hy⟩

/-- Defining equation for the ratio: $\ln(\mathrm{lvRatio}(y)) / \mathrm{lvRatio}(y) = y e^{-y}$
for every $y > 0$. -/
theorem log_lvRatio_div_lvRatio {y : ℝ} (hy : 0 < y) :
    log (lvRatio y) / lvRatio y = y * exp (-y) := by
  rw [lvRatio_eq_exp_lvSubRoot hy, log_exp, div_eq_mul_inv, ← exp_neg]
  exact lvSubRoot_mul_exp_neg y

/-- `Real.lvRatio` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_lvRatio_Ici : StrictAntiOn lvRatio (Ici (1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hy₁_pos : 0 < y₁ := zero_lt_one.trans_le hy₁
  have hy₂_pos : 0 < y₂ := zero_lt_one.trans_le hy₂
  have hY : y₂ * exp (-y₂) < y₁ * exp (-y₁) := strictAntiOn_mul_exp_neg_Ici hy₁ hy₂ hy
  rw [← log_lvRatio_div_lvRatio hy₂_pos, ← log_lvRatio_div_lvRatio hy₁_pos] at hY
  have hz₁ : lvRatio y₁ ∈ Icc (1 : ℝ) (exp 1) := by
    rcases eq_or_lt_of_le (mem_Ici.mp hy₁) with rfl | hgt
    · rw [lvRatio_one]
      exact right_mem_Icc.mpr exp_one_gt_one.le
    · exact Ioo_subset_Icc_self (lvRatio_mem_Ioo hgt)
  have hz₂ : lvRatio y₂ ∈ Icc (1 : ℝ) (exp 1) := by
    have hgt : 1 < y₂ := lt_of_le_of_lt hy₁ hy
    exact Ioo_subset_Icc_self (lvRatio_mem_Ioo hgt)
  by_contra hle
  push Not at hle
  have hmono : log (lvRatio y₁) / lvRatio y₁ ≤ log (lvRatio y₂) / lvRatio y₂ :=
    strictMonoOn_log_div_Icc.monotoneOn hz₁ hz₂ hle
  linarith

/-- `Real.lvRatio` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_lvRatio : StrictAntiOn lvRatio (Ioi (1 : ℝ)) :=
  strictAntiOn_lvRatio_Ici.mono Ioi_subset_Ici_self

/-! ### Rational approximation coefficients and algebraic formulas -/

/-- Rational approximation coefficient $c_0 = 0$. -/
noncomputable def lvRatioC0 : ℝ := 0

/-- Definitional unfolding of `Real.lvRatioC0`. -/
theorem lvRatioC0_def : lvRatioC0 = 0 := rfl

/-- Rational approximation coefficient $c_1 = (e - 2) / (e - 1)$. -/
noncomputable def lvRatioC1 : ℝ := (exp 1 - 2) / (exp 1 - 1)

/-- Definitional unfolding of `Real.lvRatioC1`. -/
theorem lvRatioC1_def : lvRatioC1 = (exp 1 - 2) / (exp 1 - 1) := rfl

/-- Rational approximation coefficient $c_2 = 1 / e$. -/
noncomputable def lvRatioC2 : ℝ := 1 / exp 1

/-- Definitional unfolding of `Real.lvRatioC2`. -/
theorem lvRatioC2_def : lvRatioC2 = 1 / exp 1 := rfl

/-- Auxiliary coefficient $d(c) = e - 1 - c e$ ensuring $(e - 1) / (c e + d(c)) = 1$. -/
noncomputable def lvRatioD (c : ℝ) : ℝ := exp 1 - 1 - c * exp 1

/-- Definitional unfolding of `Real.lvRatioD`. -/
theorem lvRatioD_def : lvRatioD = fun c : ℝ ↦ exp 1 - 1 - c * exp 1 := rfl

/-- Pointwise unfolding of `Real.lvRatioD`. -/
theorem lvRatioD_apply (c : ℝ) : lvRatioD c = exp 1 - 1 - c * exp 1 := rfl

private lemma lvRatioD_lvRatioC1 : lvRatioD lvRatioC1 = 1 / (exp 1 - 1) := by
  rw [lvRatioD_apply, lvRatioC1_def]
  have he1 : exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
  field_simp [he1]
  ring

private lemma lvRatioD_lvRatioC2 : lvRatioD lvRatioC2 = exp 1 - 2 := by
  rw [lvRatioD_apply, lvRatioC2_def]
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp [he]
  ring

private lemma lvRatioC1_pos : 0 < lvRatioC1 := by
  rw [lvRatioC1_def]
  exact div_pos exp_one_sub_two_pos exp_one_sub_one_pos

private lemma lvRatioD_lvRatioC1_pos : 0 < lvRatioD lvRatioC1 := by
  rw [lvRatioD_lvRatioC1]
  exact div_pos zero_lt_one exp_one_sub_one_pos

private lemma lvRatioC2_pos : 0 < lvRatioC2 := by
  rw [lvRatioC2_def]
  exact div_pos zero_lt_one (exp_pos 1)

private lemma lvRatioD_lvRatioC2_pos : 0 < lvRatioD lvRatioC2 := by
  rw [lvRatioD_lvRatioC2]
  exact exp_one_sub_two_pos

/-- Linear rational upper approximation $z_0(y) = 1 / (1 - (e - 1) y e^{-y})$. -/
noncomputable def lvRatioApprox₀ (y : ℝ) : ℝ :=
  1 / (1 - (exp 1 - 1) * (y * exp (-y)))

/-- Definitional unfolding of `Real.lvRatioApprox₀`. -/
theorem lvRatioApprox₀_def :
    lvRatioApprox₀ = fun y : ℝ ↦ 1 / (1 - (exp 1 - 1) * (y * exp (-y))) := rfl

/-- Pointwise unfolding of `Real.lvRatioApprox₀`. -/
theorem lvRatioApprox₀_apply (y : ℝ) :
    lvRatioApprox₀ y = 1 / (1 - (exp 1 - 1) * (y * exp (-y))) := rfl

/-- Endpoint evaluation $\mathrm{lvRatioApprox}_0(1) = e$. -/
@[simp, grind =]
theorem lvRatioApprox₀_one : lvRatioApprox₀ 1 = exp 1 := by
  rw [lvRatioApprox₀_apply]
  have hden : 1 - (exp 1 - 1) * ((1 : ℝ) * exp (-1)) = (exp 1)⁻¹ := by
    rw [one_mul, exp_neg]
    have he : exp 1 ≠ 0 := (exp_pos 1).ne'
    field_simp [he]
    ring
  rw [hden, one_div, inv_inv]

/-- Quadratic root formula
$z_c(y) = \frac{1 - d(c) Y - \sqrt{(1 - d(c) Y)^2 - 4 c Y}}{2 c Y}$ for $Y = y e^{-y}$. -/
noncomputable def lvRatioApproxQuad (c y : ℝ) : ℝ :=
  (1 - lvRatioD c * (y * exp (-y)) -
    sqrt ((1 - lvRatioD c * (y * exp (-y))) ^ 2 - 4 * c * (y * exp (-y)))) /
    (2 * c * (y * exp (-y)))

/-- Definitional unfolding of `Real.lvRatioApproxQuad`. -/
theorem lvRatioApproxQuad_def :
    lvRatioApproxQuad = fun c y : ℝ ↦
      (1 - lvRatioD c * (y * exp (-y)) -
        sqrt ((1 - lvRatioD c * (y * exp (-y))) ^ 2 - 4 * c * (y * exp (-y)))) /
        (2 * c * (y * exp (-y))) := rfl

/-- Pointwise unfolding of `Real.lvRatioApproxQuad`. -/
theorem lvRatioApproxQuad_apply (c y : ℝ) :
    lvRatioApproxQuad c y =
      (1 - lvRatioD c * (y * exp (-y)) -
        sqrt ((1 - lvRatioD c * (y * exp (-y))) ^ 2 - 4 * c * (y * exp (-y)))) /
        (2 * c * (y * exp (-y))) := rfl

/-- Lower rational-quadratic approximation $z_1(y) = \mathrm{lvRatioApproxQuad}(c_1, y)$. -/
noncomputable def lvRatioApprox₁ (y : ℝ) : ℝ :=
  lvRatioApproxQuad lvRatioC1 y

/-- Definitional unfolding of `Real.lvRatioApprox₁`. -/
theorem lvRatioApprox₁_def : lvRatioApprox₁ = fun y : ℝ ↦ lvRatioApproxQuad lvRatioC1 y := rfl

/-- Pointwise unfolding of `Real.lvRatioApprox₁`. -/
theorem lvRatioApprox₁_apply (y : ℝ) : lvRatioApprox₁ y = lvRatioApproxQuad lvRatioC1 y := rfl

/-- Upper rational-quadratic approximation $z_2(y) = \mathrm{lvRatioApproxQuad}(c_2, y)$. -/
noncomputable def lvRatioApprox₂ (y : ℝ) : ℝ :=
  lvRatioApproxQuad lvRatioC2 y

/-- Definitional unfolding of `Real.lvRatioApprox₂`. -/
theorem lvRatioApprox₂_def : lvRatioApprox₂ = fun y : ℝ ↦ lvRatioApproxQuad lvRatioC2 y := rfl

/-- Pointwise unfolding of `Real.lvRatioApprox₂`. -/
theorem lvRatioApprox₂_apply (y : ℝ) : lvRatioApprox₂ y = lvRatioApproxQuad lvRatioC2 y := rfl

private lemma disc_lvRatioC1_one :
    (1 - lvRatioD lvRatioC1 * exp (-1)) ^ 2 - 4 * lvRatioC1 * exp (-1) =
      ((exp 1 ^ 2 - 3 * exp 1 + 1) / (exp 1 * (exp 1 - 1))) ^ 2 := by
  rw [lvRatioD_lvRatioC1, lvRatioC1_def, exp_neg]
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  have he1 : exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
  field_simp [he, he1]
  ring

private lemma disc_lvRatioC2_one :
    (1 - lvRatioD lvRatioC2 * exp (-1)) ^ 2 - 4 * lvRatioC2 * exp (-1) = 0 := by
  rw [lvRatioD_lvRatioC2, lvRatioC2_def, exp_neg]
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp [he]
  ring

private lemma disc_lvRatioC1_one_nonneg :
    0 ≤ (1 - lvRatioD lvRatioC1 * exp (-1)) ^ 2 - 4 * lvRatioC1 * exp (-1) := by
  rw [disc_lvRatioC1_one]
  exact sq_nonneg _

private lemma disc_lvRatioC2_one_nonneg :
    0 ≤ (1 - lvRatioD lvRatioC2 * exp (-1)) ^ 2 - 4 * lvRatioC2 * exp (-1) := by
  rw [disc_lvRatioC2_one]

/-- Endpoint evaluation $\mathrm{lvRatioApprox}_1(1) = (e - 1) / (e - 2)$. -/
@[simp, grind =]
theorem lvRatioApprox₁_one : lvRatioApprox₁ 1 = (exp 1 - 1) / (exp 1 - 2) := by
  rw [lvRatioApprox₁_apply, lvRatioApproxQuad_apply, one_mul]
  have hdisc := disc_lvRatioC1_one
  rw [hdisc]
  have hpoly : 0 < exp 1 ^ 2 - 3 * exp 1 + 1 := by
    have hgt : 2.7182818283 < exp 1 := exp_one_gt_d9
    nlinarith
  rw [sqrt_sq (div_nonneg hpoly.le (mul_pos (exp_pos 1) exp_one_sub_one_pos).le)]
  rw [lvRatioD_lvRatioC1, lvRatioC1_def, exp_neg]
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  have he1 : exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
  have he2 : exp 1 - 2 ≠ 0 := exp_one_sub_two_pos.ne'
  field_simp [he, he1, he2]
  ring

/-- Endpoint evaluation $\mathrm{lvRatioApprox}_2(1) = e$. -/
@[simp, grind =]
theorem lvRatioApprox₂_one : lvRatioApprox₂ 1 = exp 1 := by
  rw [lvRatioApprox₂_apply, lvRatioApproxQuad_apply, one_mul, disc_lvRatioC2_one, sqrt_zero,
    lvRatioD_lvRatioC2, lvRatioC2_def, exp_neg]
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp [he]
  ring

/-! ### Private parametric analysis of `lvRatioApproxQuad` -/

private lemma lvRatioD_lt_exp_one_sub_one {c : ℝ} (hc : 0 < c) :
    lvRatioD c < exp 1 - 1 := by
  rw [lvRatioD_apply]
  linarith [mul_pos hc (exp_pos 1)]

private lemma one_sub_lvRatioD_mul_pos {c y : ℝ} (hc : 0 < c) (hy : 1 ≤ y) :
    0 < 1 - lvRatioD c * (y * exp (-y)) := by
  have hd_lt : lvRatioD c < exp 1 - 1 := lvRatioD_lt_exp_one_sub_one hc
  have hY_nonneg : 0 ≤ y * exp (-y) := mul_nonneg (by linarith) (exp_pos (-y)).le
  have hY_le : y * exp (-y) ≤ exp (-1) := lv_mul_exp_neg_le_exp_neg_one y
  have h1 : lvRatioD c * (y * exp (-y)) ≤ (exp 1 - 1) * (y * exp (-y)) :=
    mul_le_mul_of_nonneg_right hd_lt.le hY_nonneg
  have h2 : (exp 1 - 1) * (y * exp (-y)) ≤ (exp 1 - 1) * exp (-1) :=
    mul_le_mul_of_nonneg_left hY_le exp_one_sub_one_pos.le
  have h3 : (exp 1 - 1) * exp (-1) = 1 - exp (-1) := by
    rw [exp_neg]
    field_simp [(exp_pos 1).ne']
  have hexp_neg_pos : 0 < exp (-1) := exp_pos (-1)
  linarith

private lemma lvRatioApproxQuad_disc_pos {c y : ℝ} (hc : 0 < c) (hy : 1 < y) :
    0 < (1 - lvRatioD c * (y * exp (-y))) ^ 2 - 4 * c * (y * exp (-y)) := by
  set Y : ℝ := y * exp (-y)
  set a : ℝ := c * Y
  set b : ℝ := 1 - lvRatioD c * Y
  have hY_pos : 0 < Y := mul_pos (zero_lt_one.trans hy) (exp_pos (-y))
  have ha_pos : 0 < a := mul_pos hc hY_pos
  have hY_lt : Y < exp (-1) := by
    simpa [Y] using strictAntiOn_mul_exp_neg_Ici self_mem_Ici hy.le hy
  have heY_lt : exp 1 * Y < 1 := by
    have hmul : exp 1 * Y < exp 1 * exp (-1) := mul_lt_mul_of_pos_left hY_lt (exp_pos 1)
    have hid : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linarith
  have hQe : a * exp 1 ^ 2 - b * exp 1 + 1 < 0 := by
    have hid : a * exp 1 ^ 2 - b * exp 1 + 1 = (exp 1 - 1) * (exp 1 * Y - 1) := by
      dsimp [a, b]
      rw [lvRatioD_apply]
      ring
    rw [hid]
    exact mul_neg_of_pos_of_neg exp_one_sub_one_pos (by linarith)
  have hid2 : b ^ 2 - 4 * a = (2 * a * exp 1 - b) ^ 2 - 4 * a * (a * exp 1 ^ 2 - b * exp 1 + 1) :=
    by ring
  have hsq : 0 ≤ (2 * a * exp 1 - b) ^ 2 := sq_nonneg _
  have hneg : 0 < -4 * a * (a * exp 1 ^ 2 - b * exp 1 + 1) := by nlinarith
  have hdisc : 0 < b ^ 2 - 4 * a := by linarith
  simpa [a, b, Y, mul_assoc] using hdisc

private lemma lvRatioApproxQuad_mem_Ioo {c y : ℝ}
    (hc : 0 < c) (hd : 0 < lvRatioD c) (hy : 1 < y) :
    lvRatioApproxQuad c y ∈ Ioo (1 : ℝ) (exp 1) := by
  set Y : ℝ := y * exp (-y)
  set d : ℝ := lvRatioD c
  set a : ℝ := c * Y
  set b : ℝ := 1 - d * Y
  set Δ : ℝ := b ^ 2 - 4 * a
  have hY_pos : 0 < Y := mul_pos (zero_lt_one.trans hy) (exp_pos (-y))
  have ha_pos : 0 < a := mul_pos hc hY_pos
  have hY_lt : Y < exp (-1) := by
    simpa [Y] using strictAntiOn_mul_exp_neg_Ici self_mem_Ici hy.le hy
  have hΔ_pos : 0 < Δ := by
    simpa [Δ, a, b, d, Y, mul_assoc] using lvRatioApproxQuad_disc_pos hc hy
  have hsqrt_sq : sqrt Δ ^ 2 = Δ := sq_sqrt hΔ_pos.le
  set zminus : ℝ := (b - sqrt Δ) / (2 * a)
  set zplus : ℝ := (b + sqrt Δ) / (2 * a)
  have hz_eq : lvRatioApproxQuad c y = zminus := by
    rw [lvRatioApproxQuad_apply]
    simp [zminus, Δ, a, b, d, Y, mul_assoc]
  rw [hz_eq]
  have hQe : a * exp 1 ^ 2 - b * exp 1 + 1 < 0 := by
    have heY_lt : exp 1 * Y < 1 := by
      have hmul : exp 1 * Y < exp 1 * exp (-1) := mul_lt_mul_of_pos_left hY_lt (exp_pos 1)
      have hid : exp 1 * exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      linarith
    have hid : a * exp 1 ^ 2 - b * exp 1 + 1 = (exp 1 - 1) * (exp 1 * Y - 1) := by
      dsimp [a, b, d]
      rw [lvRatioD_apply]
      ring
    rw [hid]
    exact mul_neg_of_pos_of_neg exp_one_sub_one_pos (by linarith)
  have hQ1 : 0 < a - b + 1 := by
    have hid : a - b + 1 = (c + d) * Y := by dsimp [a, b]; ring
    rw [hid]
    exact mul_pos (add_pos hc hd) hY_pos
  have hfact_e : a * (exp 1 - zminus) * (exp 1 - zplus) = a * exp 1 ^ 2 - b * exp 1 + 1 := by
    dsimp [zminus, zplus]
    field_simp [ha_pos.ne']
    nlinarith [hsqrt_sq]
  have hfact_1 : a * (1 - zminus) * (1 - zplus) = a - b + 1 := by
    dsimp [zminus, zplus]
    field_simp [ha_pos.ne']
    nlinarith [hsqrt_sq]
  have hz_lt : zminus < zplus := by
    have hs : 0 < sqrt Δ := sqrt_pos.mpr hΔ_pos
    dsimp [zminus, zplus]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hprod_e : (exp 1 - zminus) * (exp 1 - zplus) < 0 := by nlinarith
  have hbetween : zminus < exp 1 ∧ exp 1 < zplus := by
    rcases lt_or_ge (exp 1) zminus with h1 | h1
    · exfalso
      have h2 : exp 1 - zminus < 0 := by linarith
      have h3 : exp 1 - zplus < 0 := by linarith
      nlinarith [mul_pos_of_neg_of_neg h2 h3]
    · rcases le_or_gt zplus (exp 1) with h2 | h2
      · exfalso
        have h3 : 0 ≤ exp 1 - zminus := by linarith
        have h4 : 0 ≤ exp 1 - zplus := by linarith
        nlinarith [mul_nonneg h3 h4]
      · exact ⟨by
          rcases eq_or_lt_of_le h1 with heq | hlt
          · exfalso; rw [heq] at hprod_e; simp at hprod_e
          · exact hlt, h2⟩
  have h1_lt_zplus : 1 < zplus := exp_one_gt_one.trans hbetween.2
  have hprod_1 : 0 < (1 - zminus) * (1 - zplus) := by nlinarith
  have h1_lt_zminus : 1 < zminus := by
    have hneg : 1 - zplus < 0 := by linarith
    have hneg2 : 1 - zminus < 0 := by nlinarith
    linarith
  exact ⟨h1_lt_zminus, hbetween.1⟩

private lemma lvRatioApproxQuad_eq_rationalized {c y : ℝ}
    (hc : 0 < c) (hy : 1 ≤ y)
    (hdisc : 0 ≤ (1 - lvRatioD c * (y * exp (-y))) ^ 2 - 4 * c * (y * exp (-y))) :
    lvRatioApproxQuad c y =
      2 / (1 - lvRatioD c * (y * exp (-y)) +
        sqrt ((1 - lvRatioD c * (y * exp (-y))) ^ 2 - 4 * c * (y * exp (-y)))) := by
  set Y : ℝ := y * exp (-y)
  set d : ℝ := lvRatioD c
  set b : ℝ := 1 - d * Y
  set Δ : ℝ := b ^ 2 - 4 * c * Y
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hY0 : 0 < Y := mul_pos hy0 (exp_pos (-y))
  have hb0 : 0 < b := one_sub_lvRatioD_mul_pos hc hy
  have hΔ : 0 ≤ Δ := by simpa [Δ, b, d, Y, mul_assoc] using hdisc
  have hden_pos : 0 < b + sqrt Δ := add_pos_of_pos_of_nonneg hb0 (sqrt_nonneg _)
  have hcY0 : 2 * c * Y ≠ 0 := by positivity
  rw [lvRatioApproxQuad_apply]
  change (b - sqrt Δ) / (2 * c * Y) = 2 / (b + sqrt Δ)
  rw [div_eq_div_iff hcY0 hden_pos.ne']
  have hsq : sqrt Δ ^ 2 = Δ := sq_sqrt hΔ
  calc
    (b - sqrt Δ) * (b + sqrt Δ) = b ^ 2 - sqrt Δ ^ 2 := by ring
    _ = b ^ 2 - Δ := by rw [hsq]
    _ = 2 * (2 * c * Y) := by dsimp [Δ]; ring

private lemma lvRatioApproxQuad_spec {c y : ℝ}
    (hc : 0 < c) (hd : 0 < lvRatioD c) (hy : 1 < y) :
    (lvRatioApproxQuad c y - 1) /
        (lvRatioApproxQuad c y * (c * lvRatioApproxQuad c y + lvRatioD c)) =
      y * exp (-y) := by
  set Y : ℝ := y * exp (-y)
  set d : ℝ := lvRatioD c
  set z : ℝ := lvRatioApproxQuad c y
  have hz_mem : z ∈ Ioo (1 : ℝ) (exp 1) := lvRatioApproxQuad_mem_Ioo hc hd hy
  have hz1 : 1 < z := hz_mem.1
  have hz_pos : 0 < z := zero_lt_one.trans hz1
  have hden_pos : 0 < c * z + d := add_pos (mul_pos hc hz_pos) hd
  have hY_pos : 0 < Y := mul_pos (zero_lt_one.trans hy) (exp_pos (-y))
  have hΔ : 0 < (1 - d * Y) ^ 2 - 4 * c * Y := by
    simpa [d, Y, mul_assoc] using lvRatioApproxQuad_disc_pos hc hy
  have hquad : c * Y * z ^ 2 - (1 - d * Y) * z + 1 = 0 := by
    set s : ℝ := sqrt ((1 - d * Y) ^ 2 - 4 * c * Y)
    have hzc : z = (1 - d * Y - s) / (2 * c * Y) := by
      dsimp [z, s]
      rw [lvRatioApproxQuad_apply]
    rw [hzc]
    have hsq : s ^ 2 = (1 - d * Y) ^ 2 - 4 * c * Y := sq_sqrt hΔ.le
    calc
      c * Y * ((1 - d * Y - s) / (2 * c * Y)) ^ 2 -
          (1 - d * Y) * ((1 - d * Y - s) / (2 * c * Y)) + 1
        = (s ^ 2 - ((1 - d * Y) ^ 2 - 4 * c * Y)) / (4 * c * Y) := by
          field_simp [hc.ne', hY_pos.ne']
          ring
      _ = 0 := by rw [hsq, sub_self, zero_div]
  have hz_eq : z - 1 = Y * (z * (c * z + d)) := by linarith
  rw [hz_eq, mul_div_cancel_right₀ _ (mul_pos hz_pos hden_pos).ne']

private lemma lvRatioApproxQuad_disc_Ici {c y : ℝ}
    (hc : 0 < c) (hd : 0 < lvRatioD c)
    (hdisc1 : 0 ≤ (1 - lvRatioD c * exp (-1)) ^ 2 - 4 * c * exp (-1)) :
    0 ≤ (1 - lvRatioD c * (y * exp (-y))) ^ 2 - 4 * c * (y * exp (-y)) := by
  set Y : ℝ := y * exp (-y)
  set d : ℝ := lvRatioD c
  have hY_le : Y ≤ exp (-1) := lv_mul_exp_neg_le_exp_neg_one y
  have h0 : 0 < 1 - d * exp (-1) := by
    simpa using one_sub_lvRatioD_mul_pos hc (self_mem_Ici : (1 : ℝ) ∈ Ici 1)
  have h1 : 1 - d * exp (-1) ≤ 1 - d * Y := by nlinarith
  have hsq : (1 - d * exp (-1)) ^ 2 ≤ (1 - d * Y) ^ 2 := by nlinarith
  have h4 : -4 * c * exp (-1) ≤ -4 * c * Y := by nlinarith
  linarith

private lemma strictAntiOn_lvRatioApproxQuad_Ici {c : ℝ}
    (hc : 0 < c) (hd : 0 < lvRatioD c)
    (hdisc1 : 0 ≤ (1 - lvRatioD c * exp (-1)) ^ 2 - 4 * c * exp (-1)) :
    StrictAntiOn (lvRatioApproxQuad c) (Ici (1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hY_lt : y₂ * exp (-y₂) < y₁ * exp (-y₁) := strictAntiOn_mul_exp_neg_Ici hy₁ hy₂ hy
  set Y₁ : ℝ := y₁ * exp (-y₁)
  set Y₂ : ℝ := y₂ * exp (-y₂)
  set d : ℝ := lvRatioD c
  have hb₁ : 0 < 1 - d * Y₁ := one_sub_lvRatioD_mul_pos hc hy₁
  have hb₂ : 0 < 1 - d * Y₂ := one_sub_lvRatioD_mul_pos hc hy₂
  have hb_lt : 1 - d * Y₁ < 1 - d * Y₂ := by nlinarith
  have hΔ₁ : 0 ≤ (1 - d * Y₁) ^ 2 - 4 * c * Y₁ :=
    lvRatioApproxQuad_disc_Ici (y := y₁) hc hd hdisc1
  have hΔ₂ : 0 ≤ (1 - d * Y₂) ^ 2 - 4 * c * Y₂ :=
    lvRatioApproxQuad_disc_Ici (y := y₂) hc hd hdisc1
  have hΔ_lt : (1 - d * Y₁) ^ 2 - 4 * c * Y₁ < (1 - d * Y₂) ^ 2 - 4 * c * Y₂ := by
    have hsq : (1 - d * Y₁) ^ 2 < (1 - d * Y₂) ^ 2 := by nlinarith
    have h4 : -4 * c * Y₁ < -4 * c * Y₂ := by nlinarith
    linarith
  have hsqrt_lt :
      sqrt ((1 - d * Y₁) ^ 2 - 4 * c * Y₁) < sqrt ((1 - d * Y₂) ^ 2 - 4 * c * Y₂) :=
    sqrt_lt_sqrt hΔ₁ hΔ_lt
  have hden₁_pos : 0 < 1 - d * Y₁ + sqrt ((1 - d * Y₁) ^ 2 - 4 * c * Y₁) :=
    add_pos_of_pos_of_nonneg hb₁ (sqrt_nonneg _)
  have hden_lt :
      1 - d * Y₁ + sqrt ((1 - d * Y₁) ^ 2 - 4 * c * Y₁) <
        1 - d * Y₂ + sqrt ((1 - d * Y₂) ^ 2 - 4 * c * Y₂) := by linarith
  rw [lvRatioApproxQuad_eq_rationalized hc hy₁ hΔ₁, lvRatioApproxQuad_eq_rationalized hc hy₂ hΔ₂]
  exact div_lt_div_of_pos_left zero_lt_two hden₁_pos hden_lt

private lemma one_lt_lvRatioApproxQuad_Ici {c y : ℝ}
    (hc : 0 < c) (hd : 0 < lvRatioD c) (hy : 1 ≤ y)
    (hdisc1 : 0 ≤ (1 - lvRatioD c * exp (-1)) ^ 2 - 4 * c * exp (-1)) :
    1 < lvRatioApproxQuad c y := by
  set Y : ℝ := y * exp (-y)
  set d : ℝ := lvRatioD c
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hY0 : 0 < Y := mul_pos hy0 (exp_pos (-y))
  have hdisc : 0 ≤ (1 - d * Y) ^ 2 - 4 * c * Y := lvRatioApproxQuad_disc_Ici (y := y) hc hd hdisc1
  have hb0 : 0 < 1 - d * Y := one_sub_lvRatioD_mul_pos hc hy
  have hsq_lt : (1 - d * Y) ^ 2 - 4 * c * Y < (1 - d * Y) ^ 2 := by nlinarith
  have hsqrt_lt : sqrt ((1 - d * Y) ^ 2 - 4 * c * Y) < 1 - d * Y :=
    calc
      sqrt ((1 - d * Y) ^ 2 - 4 * c * Y) < sqrt ((1 - d * Y) ^ 2) :=
        sqrt_lt_sqrt hdisc hsq_lt
      _ = 1 - d * Y := sqrt_sq hb0.le
  have hb_lt : 1 - d * Y < 1 := by nlinarith
  have hden_lt : 1 - d * Y + sqrt ((1 - d * Y) ^ 2 - 4 * c * Y) < 2 := by linarith
  have hden_pos : 0 < 1 - d * Y + sqrt ((1 - d * Y) ^ 2 - 4 * c * Y) :=
    add_pos_of_pos_of_nonneg hb0 (sqrt_nonneg _)
  rw [lvRatioApproxQuad_eq_rationalized hc hy hdisc]
  exact (one_lt_div hden_pos).mpr hden_lt

/-! ### Rational-logarithmic bounds on $(1, e)$ and the chain `lvRatio_chain_lt` -/

private lemma hasDerivAt_sub_rat {c z : ℝ} (hz : z ≠ 0) (hden : c * z + lvRatioD c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ log t - (t - 1) / (c * t + lvRatioD c))
      (((c * z + lvRatioD c) ^ 2 - (c + lvRatioD c) * z) /
        (z * (c * z + lvRatioD c) ^ 2)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 z := (hasDerivAt_id' z).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ c * t + lvRatioD c) c z := by
    have hm : HasDerivAt (fun t : ℝ ↦ c * t) (c * 1) z := (hasDerivAt_id' z).const_mul c
    simpa [mul_one] using hm.add_const (lvRatioD c)
  have hq : HasDerivAt (fun t : ℝ ↦ (t - 1) / (c * t + lvRatioD c))
      ((1 * (c * z + lvRatioD c) - (z - 1) * c) / (c * z + lvRatioD c) ^ 2) z :=
    h1.div h2 hden
  have h := (hasDerivAt_log hz).sub hq
  convert h using 1
  field_simp [hz, hden]
  ring

private lemma continuousOn_sub_rat {c : ℝ} (hc : 0 < c) (hd : 0 < lvRatioD c) :
    ContinuousOn (fun t : ℝ ↦ log t - (t - 1) / (c * t + lvRatioD c)) (Icc (1 : ℝ) (exp 1)) := by
  have hlog : ContinuousOn log (Icc (1 : ℝ) (exp 1)) :=
    continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hden : ContinuousOn (fun t : ℝ ↦ c * t + lvRatioD c) (Icc (1 : ℝ) (exp 1)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hnz : ∀ t ∈ Icc (1 : ℝ) (exp 1), c * t + lvRatioD c ≠ 0 := fun t ht ↦
    (add_pos (mul_pos hc (zero_lt_one.trans_le ht.1)) hd).ne'
  exact hlog.sub ((continuous_id.sub continuous_const).continuousOn.div hden hnz)

private lemma sub_rat_one {c : ℝ} :
    log 1 - (1 - 1) / (c * 1 + lvRatioD c) = 0 := by
  simp

private lemma sub_rat_exp_one {c : ℝ} :
    log (exp 1) - (exp 1 - 1) / (c * exp 1 + lvRatioD c) = 0 := by
  rw [log_exp, lvRatioD_apply]
  have hid : c * exp 1 + (exp 1 - 1 - c * exp 1) = exp 1 - 1 := by ring
  rw [hid, div_self exp_one_sub_one_pos.ne', sub_self]

private lemma log_lt_rat_lvRatioC1 {z : ℝ} (hz : z ∈ Ioo (1 : ℝ) (exp 1)) :
    log z < (z - 1) / (lvRatioC1 * z + lvRatioD lvRatioC1) := by
  set m : ℝ := 1 / (exp 1 - 2) ^ 2
  have he2_pos : 0 < exp 1 - 2 := exp_one_sub_two_pos
  have hsq_pos : 0 < (exp 1 - 2) ^ 2 := sq_pos_of_pos he2_pos
  have hgt : 2.7182818283 < exp 1 := exp_one_gt_d9
  have hlt : exp 1 < 2.7182818286 := exp_one_lt_d9
  have hsq_lt_one : (exp 1 - 2) ^ 2 < 1 := by nlinarith
  have hm_gt_one : 1 < m := (one_lt_div hsq_pos).mpr hsq_lt_one
  have hm_lt_exp : m < exp 1 := by
    rw [div_lt_iff₀ hsq_pos]
    nlinarith
  have hderiv : ∀ x ∈ Ioo (1 : ℝ) (exp 1),
      deriv (fun t : ℝ ↦ log t - (t - 1) / (lvRatioC1 * t + lvRatioD lvRatioC1)) x =
        ((x - 1) * ((exp 1 - 2) ^ 2 * x - 1)) /
          ((exp 1 - 1) ^ 2 * x * (lvRatioC1 * x + lvRatioD lvRatioC1) ^ 2) := by
    intro x hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx.1).ne'
    have hden_pos : 0 < lvRatioC1 * x + lvRatioD lvRatioC1 :=
      add_pos (mul_pos lvRatioC1_pos (zero_lt_one.trans hx.1)) lvRatioD_lvRatioC1_pos
    rw [(hasDerivAt_sub_rat hx0 hden_pos.ne').deriv]
    rw [lvRatioD_lvRatioC1, lvRatioC1_def]
    have he1 : exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    field_simp [hx0, he1, hden_pos.ne']
    ring
  have hneg : log z - (z - 1) / (lvRatioC1 * z + lvRatioD lvRatioC1) < 0 := by
    refine neg_on_Ioo_of_deriv_neg_pos hm_gt_one hm_lt_exp
      (continuousOn_sub_rat lvRatioC1_pos lvRatioD_lvRatioC1_pos)
      sub_rat_one sub_rat_exp_one ?_ ?_ z hz
    · intro x hx
      have hxIoo : x ∈ Ioo (1 : ℝ) (exp 1) := ⟨hx.1, hx.2.trans hm_lt_exp⟩
      rw [hderiv x hxIoo]
      have hnum : (x - 1) * ((exp 1 - 2) ^ 2 * x - 1) < 0 := by
        have h1 : 0 < x - 1 := sub_pos.mpr hx.1
        have h2 : (exp 1 - 2) ^ 2 * x < 1 := by
          have := (lt_div_iff₀' hsq_pos).mp hx.2
          linarith
        exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr h2)
      have hden_pos :
          0 < (exp 1 - 1) ^ 2 * x * (lvRatioC1 * x + lvRatioD lvRatioC1) ^ 2 := by
        have hx0 : 0 < x := zero_lt_one.trans hx.1
        have hlin : 0 < lvRatioC1 * x + lvRatioD lvRatioC1 :=
          add_pos (mul_pos lvRatioC1_pos hx0) lvRatioD_lvRatioC1_pos
        exact mul_pos (mul_pos (sq_pos_of_pos exp_one_sub_one_pos) hx0) (sq_pos_of_pos hlin)
      exact div_neg_of_neg_of_pos hnum hden_pos
    · intro x hx
      have hxIoo : x ∈ Ioo (1 : ℝ) (exp 1) := ⟨hm_gt_one.trans hx.1, hx.2⟩
      rw [hderiv x hxIoo]
      have hnum : 0 < (x - 1) * ((exp 1 - 2) ^ 2 * x - 1) := by
        have h1 : 0 < x - 1 := sub_pos.mpr hxIoo.1
        have h2 : 1 < (exp 1 - 2) ^ 2 * x := by
          have := (div_lt_iff₀' hsq_pos).mp hx.1
          linarith
        exact mul_pos h1 (sub_pos.mpr h2)
      have hden_pos :
          0 < (exp 1 - 1) ^ 2 * x * (lvRatioC1 * x + lvRatioD lvRatioC1) ^ 2 := by
        have hx0 : 0 < x := zero_lt_one.trans hxIoo.1
        have hlin : 0 < lvRatioC1 * x + lvRatioD lvRatioC1 :=
          add_pos (mul_pos lvRatioC1_pos hx0) lvRatioD_lvRatioC1_pos
        exact mul_pos (mul_pos (sq_pos_of_pos exp_one_sub_one_pos) hx0) (sq_pos_of_pos hlin)
      exact div_pos hnum hden_pos
  linarith

private lemma rat_lvRatioC2_lt_log {z : ℝ} (hz : z ∈ Ioo (1 : ℝ) (exp 1)) :
    (z - 1) / (lvRatioC2 * z + lvRatioD lvRatioC2) < log z := by
  set m : ℝ := exp 1 * (exp 1 - 2) ^ 2
  have hgt : 2.7182818283 < exp 1 := exp_one_gt_d9
  have hlt : exp 1 < 2.7182818286 := exp_one_lt_d9
  have hm_gt_one : 1 < m := by
    dsimp [m]
    nlinarith
  have hm_lt_exp : m < exp 1 := by
    dsimp [m]
    nlinarith
  have hderiv : ∀ x ∈ Ioo (1 : ℝ) (exp 1),
      deriv (fun t : ℝ ↦ log t - (t - 1) / (lvRatioC2 * t + lvRatioD lvRatioC2)) x =
        ((x - exp 1) * (x - m)) /
          (exp 1 ^ 2 * x * (lvRatioC2 * x + lvRatioD lvRatioC2) ^ 2) := by
    intro x hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx.1).ne'
    have hden_pos : 0 < lvRatioC2 * x + lvRatioD lvRatioC2 :=
      add_pos (mul_pos lvRatioC2_pos (zero_lt_one.trans hx.1)) lvRatioD_lvRatioC2_pos
    rw [(hasDerivAt_sub_rat hx0 hden_pos.ne').deriv]
    rw [lvRatioD_lvRatioC2, lvRatioC2_def]
    have he : exp 1 ≠ 0 := (exp_pos 1).ne'
    dsimp [m]
    field_simp [hx0, he, hden_pos.ne']
    ring
  have hpos : 0 < log z - (z - 1) / (lvRatioC2 * z + lvRatioD lvRatioC2) := by
    refine pos_on_Ioo_of_deriv_pos_neg hm_gt_one hm_lt_exp
      (continuousOn_sub_rat lvRatioC2_pos lvRatioD_lvRatioC2_pos)
      sub_rat_one sub_rat_exp_one ?_ ?_ z hz
    · intro x hx
      have hxIoo : x ∈ Ioo (1 : ℝ) (exp 1) := ⟨hx.1, hx.2.trans hm_lt_exp⟩
      rw [hderiv x hxIoo]
      have hnum : 0 < (x - exp 1) * (x - m) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hxIoo.2) (sub_neg.mpr hx.2)
      have hden_pos : 0 < exp 1 ^ 2 * x * (lvRatioC2 * x + lvRatioD lvRatioC2) ^ 2 := by
        have hx0 : 0 < x := zero_lt_one.trans hx.1
        have hlin : 0 < lvRatioC2 * x + lvRatioD lvRatioC2 :=
          add_pos (mul_pos lvRatioC2_pos hx0) lvRatioD_lvRatioC2_pos
        exact mul_pos (mul_pos (sq_pos_of_pos (exp_pos 1)) hx0) (sq_pos_of_pos hlin)
      exact div_pos hnum hden_pos
    · intro x hx
      have hxIoo : x ∈ Ioo (1 : ℝ) (exp 1) := ⟨hm_gt_one.trans hx.1, hx.2⟩
      rw [hderiv x hxIoo]
      have hnum : (x - exp 1) * (x - m) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (sub_pos.mpr hx.1)
      have hden_pos : 0 < exp 1 ^ 2 * x * (lvRatioC2 * x + lvRatioD lvRatioC2) ^ 2 := by
        have hx0 : 0 < x := zero_lt_one.trans hxIoo.1
        have hlin : 0 < lvRatioC2 * x + lvRatioD lvRatioC2 :=
          add_pos (mul_pos lvRatioC2_pos hx0) lvRatioD_lvRatioC2_pos
        exact mul_pos (mul_pos (sq_pos_of_pos (exp_pos 1)) hx0) (sq_pos_of_pos hlin)
      exact div_neg_of_neg_of_pos hnum hden_pos
  linarith

/-- Rational-logarithmic bounds on $(1, e)$: for every $z \in (1, e)$,
$f_0(z) < f_2(z) < \ln z < f_1(z)$, where $f_i(z) = (z - 1) / (c_i z + d_i)$. -/
theorem rat_log_bounds_on_Ioo {z : ℝ} (hz : z ∈ Ioo (1 : ℝ) (exp 1)) :
    (z - 1) / (exp 1 - 1) < (z - 1) / (lvRatioC2 * z + lvRatioD lvRatioC2) ∧
      (z - 1) / (lvRatioC2 * z + lvRatioD lvRatioC2) < log z ∧
      log z < (z - 1) / (lvRatioC1 * z + lvRatioD lvRatioC1) := by
  have hz_sub : 0 < z - 1 := sub_pos.mpr hz.1
  have hden2_pos : 0 < lvRatioC2 * z + lvRatioD lvRatioC2 :=
    add_pos (mul_pos lvRatioC2_pos (zero_lt_one.trans hz.1)) lvRatioD_lvRatioC2_pos
  have hden2_lt : lvRatioC2 * z + lvRatioD lvRatioC2 < exp 1 - 1 := by
    rw [lvRatioD_lvRatioC2, lvRatioC2_def]
    have he : 0 < exp 1 := exp_pos 1
    have hmul : 1 / exp 1 * z < 1 / exp 1 * exp 1 :=
      mul_lt_mul_of_pos_left hz.2 (div_pos zero_lt_one he)
    have hid : 1 / exp 1 * exp 1 = 1 := by field_simp [he.ne']
    linarith
  have h02 : (z - 1) / (exp 1 - 1) < (z - 1) / (lvRatioC2 * z + lvRatioD lvRatioC2) :=
    div_lt_div_of_pos_left hz_sub hden2_pos hden2_lt
  exact ⟨h02, rat_lvRatioC2_lt_log hz, log_lt_rat_lvRatioC1 hz⟩

private lemma lvRatioApprox₀_mem_Ioo_Ici {y : ℝ} (hy : 1 < y) :
    lvRatioApprox₀ y ∈ Ioo (1 : ℝ) (exp 1) := by
  set Y : ℝ := y * exp (-y)
  have hY_pos : 0 < Y := mul_pos (zero_lt_one.trans hy) (exp_pos (-y))
  have hY_lt : Y < exp (-1) := by
    simpa [Y] using strictAntiOn_mul_exp_neg_Ici self_mem_Ici hy.le hy
  have he1 : 0 < exp 1 - 1 := exp_one_sub_one_pos
  have hden_lt : 1 - (exp 1 - 1) * Y < 1 := by nlinarith
  have hden_gt : (exp 1)⁻¹ < 1 - (exp 1 - 1) * Y := by
    have hmul : (exp 1 - 1) * Y < (exp 1 - 1) * exp (-1) := mul_lt_mul_of_pos_left hY_lt he1
    have hid : (exp 1 - 1) * exp (-1) = 1 - (exp 1)⁻¹ := by
      rw [exp_neg]
      field_simp [(exp_pos 1).ne']
    linarith
  have hden_pos : 0 < 1 - (exp 1 - 1) * Y := lt_trans (inv_pos.mpr (exp_pos 1)) hden_gt
  rw [lvRatioApprox₀_apply]
  refine ⟨(one_lt_div hden_pos).mpr hden_lt, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  have hmul : 1 < exp 1 * (1 - (exp 1 - 1) * Y) ↔ (exp 1)⁻¹ < 1 - (exp 1 - 1) * Y := by
    have he : 0 < exp 1 := exp_pos 1
    rw [mul_comm (exp 1)]
    exact (inv_lt_iff_one_lt_mul₀ he).symm
  exact hmul.mpr hden_gt

/-- Fundamental enclosure chain for $y > 1$:
$1 < z_1(y) < z(y) < z_2(y) < z_0(y) < e$. -/
theorem lvRatio_chain_lt {y : ℝ} (hy : 1 < y) :
    1 < lvRatioApprox₁ y ∧ lvRatioApprox₁ y < lvRatio y ∧ lvRatio y < lvRatioApprox₂ y ∧
      lvRatioApprox₂ y < lvRatioApprox₀ y ∧ lvRatioApprox₀ y < exp 1 := by
  have hz₁_mem : lvRatioApprox₁ y ∈ Ioo (1 : ℝ) (exp 1) := by
    rw [lvRatioApprox₁_apply]
    exact lvRatioApproxQuad_mem_Ioo lvRatioC1_pos lvRatioD_lvRatioC1_pos hy
  have hz₂_mem : lvRatioApprox₂ y ∈ Ioo (1 : ℝ) (exp 1) := by
    rw [lvRatioApprox₂_apply]
    exact lvRatioApproxQuad_mem_Ioo lvRatioC2_pos lvRatioD_lvRatioC2_pos hy
  have hz_mem : lvRatio y ∈ Ioo (1 : ℝ) (exp 1) := lvRatio_mem_Ioo hy
  have hz₀_mem : lvRatioApprox₀ y ∈ Ioo (1 : ℝ) (exp 1) := lvRatioApprox₀_mem_Ioo_Ici hy
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hz₁_lt_z : lvRatioApprox₁ y < lvRatio y := by
    have hz₁_pos : 0 < lvRatioApprox₁ y := zero_lt_one.trans hz₁_mem.1
    have hrat := (rat_log_bounds_on_Ioo hz₁_mem).2.2
    have hdiv : log (lvRatioApprox₁ y) / lvRatioApprox₁ y <
        ((lvRatioApprox₁ y - 1) / (lvRatioC1 * lvRatioApprox₁ y + lvRatioD lvRatioC1)) /
          lvRatioApprox₁ y := div_lt_div_of_pos_right hrat hz₁_pos
    have hspec :
        ((lvRatioApprox₁ y - 1) / (lvRatioC1 * lvRatioApprox₁ y + lvRatioD lvRatioC1)) /
            lvRatioApprox₁ y = y * exp (-y) := by
      rw [div_div, mul_comm (lvRatioC1 * lvRatioApprox₁ y + lvRatioD lvRatioC1) (lvRatioApprox₁ y)]
      exact lvRatioApproxQuad_spec lvRatioC1_pos lvRatioD_lvRatioC1_pos hy
    rw [hspec, ← log_lvRatio_div_lvRatio hy0] at hdiv
    by_contra hle
    push Not at hle
    have hmono : log (lvRatio y) / lvRatio y ≤ log (lvRatioApprox₁ y) / lvRatioApprox₁ y :=
      strictMonoOn_log_div_Ioo.monotoneOn hz_mem hz₁_mem hle
    linarith
  have hz_lt_z₂ : lvRatio y < lvRatioApprox₂ y := by
    have hz₂_pos : 0 < lvRatioApprox₂ y := zero_lt_one.trans hz₂_mem.1
    have hrat := (rat_log_bounds_on_Ioo hz₂_mem).2.1
    have hdiv : ((lvRatioApprox₂ y - 1) / (lvRatioC2 * lvRatioApprox₂ y + lvRatioD lvRatioC2)) /
          lvRatioApprox₂ y < log (lvRatioApprox₂ y) / lvRatioApprox₂ y :=
      div_lt_div_of_pos_right hrat hz₂_pos
    have hspec :
        ((lvRatioApprox₂ y - 1) / (lvRatioC2 * lvRatioApprox₂ y + lvRatioD lvRatioC2)) /
            lvRatioApprox₂ y = y * exp (-y) := by
      rw [div_div, mul_comm (lvRatioC2 * lvRatioApprox₂ y + lvRatioD lvRatioC2) (lvRatioApprox₂ y)]
      exact lvRatioApproxQuad_spec lvRatioC2_pos lvRatioD_lvRatioC2_pos hy
    rw [hspec, ← log_lvRatio_div_lvRatio hy0] at hdiv
    by_contra hle
    push Not at hle
    have hmono : log (lvRatioApprox₂ y) / lvRatioApprox₂ y ≤ log (lvRatio y) / lvRatio y :=
      strictMonoOn_log_div_Ioo.monotoneOn hz₂_mem hz_mem hle
    linarith
  have hz₂_lt_z₀ : lvRatioApprox₂ y < lvRatioApprox₀ y := by
    have hz₂_pos : 0 < lvRatioApprox₂ y := zero_lt_one.trans hz₂_mem.1
    have hz₀_pos : 0 < lvRatioApprox₀ y := zero_lt_one.trans hz₀_mem.1
    have hrat := (rat_log_bounds_on_Ioo hz₂_mem).1
    have hdiv : ((lvRatioApprox₂ y - 1) / (exp 1 - 1)) / lvRatioApprox₂ y <
        ((lvRatioApprox₂ y - 1) / (lvRatioC2 * lvRatioApprox₂ y + lvRatioD lvRatioC2)) /
          lvRatioApprox₂ y := div_lt_div_of_pos_right hrat hz₂_pos
    have hspec₂ :
        ((lvRatioApprox₂ y - 1) / (lvRatioC2 * lvRatioApprox₂ y + lvRatioD lvRatioC2)) /
            lvRatioApprox₂ y = y * exp (-y) := by
      rw [div_div, mul_comm (lvRatioC2 * lvRatioApprox₂ y + lvRatioD lvRatioC2) (lvRatioApprox₂ y)]
      exact lvRatioApproxQuad_spec lvRatioC2_pos lvRatioD_lvRatioC2_pos hy
    have hspec₀ : ((lvRatioApprox₀ y - 1) / (exp 1 - 1)) / lvRatioApprox₀ y = y * exp (-y) := by
      rw [lvRatioApprox₀_apply]
      set Y : ℝ := y * exp (-y)
      have hden_pos : 0 < 1 - (exp 1 - 1) * Y := by
        have hz0 : 0 < 1 / (1 - (exp 1 - 1) * Y) := by
          simpa [lvRatioApprox₀_apply, Y] using hz₀_pos
        exact (one_div_pos.mp (by simpa [one_div] using hz0))
      field_simp [hden_pos.ne', exp_one_sub_one_pos.ne']
      ring
    rw [hspec₂, ← hspec₀] at hdiv
    have he1 : 0 < exp 1 - 1 := exp_one_sub_one_pos
    have h1 : (lvRatioApprox₂ y - 1) / lvRatioApprox₂ y <
        (lvRatioApprox₀ y - 1) / lvRatioApprox₀ y := by
      rw [div_right_comm, div_right_comm (lvRatioApprox₀ y - 1)] at hdiv
      exact (div_lt_div_iff_of_pos_right he1).mp hdiv
    have h2 : 1 - (lvRatioApprox₂ y)⁻¹ < 1 - (lvRatioApprox₀ y)⁻¹ := by
      have hid₂ : (lvRatioApprox₂ y - 1) / lvRatioApprox₂ y = 1 - (lvRatioApprox₂ y)⁻¹ := by
        field_simp [hz₂_pos.ne']
      have hid₀ : (lvRatioApprox₀ y - 1) / lvRatioApprox₀ y = 1 - (lvRatioApprox₀ y)⁻¹ := by
        field_simp [hz₀_pos.ne']
      linarith
    have hinv : (lvRatioApprox₀ y)⁻¹ < (lvRatioApprox₂ y)⁻¹ := by linarith
    exact (inv_lt_inv₀ hz₀_pos hz₂_pos).mp hinv
  exact ⟨hz₁_mem.1, hz₁_lt_z, hz_lt_z₂, hz₂_lt_z₀, hz₀_mem.2⟩

/-! ### Strict antitonicity of rational approximations and products -/

/-- `Real.lvRatioApprox₀` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₀_Ici : StrictAntiOn lvRatioApprox₀ (Ici (1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hY : y₂ * exp (-y₂) < y₁ * exp (-y₁) := strictAntiOn_mul_exp_neg_Ici hy₁ hy₂ hy
  have hY_le : y₁ * exp (-y₁) ≤ exp (-1) := lv_mul_exp_neg_le_exp_neg_one y₁
  have hden₁ : 0 < 1 - (exp 1 - 1) * (y₁ * exp (-y₁)) := by
    have hmul : (exp 1 - 1) * (y₁ * exp (-y₁)) ≤ (exp 1 - 1) * exp (-1) :=
      mul_le_mul_of_nonneg_left hY_le exp_one_sub_one_pos.le
    have hid : (exp 1 - 1) * exp (-1) = 1 - exp (-1) := by
      rw [exp_neg]
      field_simp [(exp_pos 1).ne']
    have hexp_pos : 0 < exp (-1) := exp_pos (-1)
    linarith
  have hden_lt :
      1 - (exp 1 - 1) * (y₁ * exp (-y₁)) < 1 - (exp 1 - 1) * (y₂ * exp (-y₂)) := by
    have hmul : (exp 1 - 1) * (y₂ * exp (-y₂)) < (exp 1 - 1) * (y₁ * exp (-y₁)) :=
      mul_lt_mul_of_pos_left hY exp_one_sub_one_pos
    linarith
  rw [lvRatioApprox₀_apply, lvRatioApprox₀_apply]
  exact div_lt_div_of_pos_left zero_lt_one hden₁ hden_lt

/-- `Real.lvRatioApprox₀` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₀ : StrictAntiOn lvRatioApprox₀ (Ioi (1 : ℝ)) :=
  strictAntiOn_lvRatioApprox₀_Ici.mono Ioi_subset_Ici_self

/-- `Real.lvRatioApprox₁` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₁_Ici : StrictAntiOn lvRatioApprox₁ (Ici (1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rw [lvRatioApprox₁_apply, lvRatioApprox₁_apply]
  exact strictAntiOn_lvRatioApproxQuad_Ici lvRatioC1_pos lvRatioD_lvRatioC1_pos
    disc_lvRatioC1_one_nonneg hy₁ hy₂ hy

/-- `Real.lvRatioApprox₁` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₁ : StrictAntiOn lvRatioApprox₁ (Ioi (1 : ℝ)) :=
  strictAntiOn_lvRatioApprox₁_Ici.mono Ioi_subset_Ici_self

/-- `Real.lvRatioApprox₂` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₂_Ici : StrictAntiOn lvRatioApprox₂ (Ici (1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rw [lvRatioApprox₂_apply, lvRatioApprox₂_apply]
  exact strictAntiOn_lvRatioApproxQuad_Ici lvRatioC2_pos lvRatioD_lvRatioC2_pos
    disc_lvRatioC2_one_nonneg hy₁ hy₂ hy

/-- `Real.lvRatioApprox₂` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₂ : StrictAntiOn lvRatioApprox₂ (Ioi (1 : ℝ)) :=
  strictAntiOn_lvRatioApprox₂_Ici.mono Ioi_subset_Ici_self

private lemma strictAntiOn_mul_mul_exp_neg_Ici {f : ℝ → ℝ}
    (hf_anti : StrictAntiOn f (Ici (1 : ℝ))) (hf_pos : ∀ y ∈ Ici (1 : ℝ), 0 < f y) :
    StrictAntiOn (fun y : ℝ ↦ f y * (y * exp (-y))) (Ici (1 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hf_lt : f y₂ < f y₁ := hf_anti hy₁ hy₂ hy
  have hY_lt : y₂ * exp (-y₂) < y₁ * exp (-y₁) := strictAntiOn_mul_exp_neg_Ici hy₁ hy₂ hy
  have hf₂_pos : 0 < f y₂ := hf_pos y₂ hy₂
  have hY₂_pos : 0 < y₂ * exp (-y₂) := mul_pos (zero_lt_one.trans_le hy₂) (exp_pos (-y₂))
  exact mul_lt_mul'' hf_lt hY_lt hf₂_pos.le hY₂_pos.le

private lemma one_lt_lvRatioApprox₀_Ici {y : ℝ} (hy : 1 ≤ y) : 1 < lvRatioApprox₀ y := by
  rcases eq_or_lt_of_le hy with rfl | hgt
  · rw [lvRatioApprox₀_one]
    exact exp_one_gt_one
  · exact (lvRatio_chain_lt hgt).1.trans ((lvRatio_chain_lt hgt).2.1.trans
      ((lvRatio_chain_lt hgt).2.2.1.trans (lvRatio_chain_lt hgt).2.2.2.1))

/-- The scaled lower approximation $y \mapsto z_1(y) y e^{-y}$ is strictly decreasing on
$[1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₁_mul_Ici :
    StrictAntiOn (fun y : ℝ ↦ lvRatioApprox₁ y * (y * exp (-y))) (Ici (1 : ℝ)) := by
  refine strictAntiOn_mul_mul_exp_neg_Ici strictAntiOn_lvRatioApprox₁_Ici fun y hy ↦ ?_
  rw [lvRatioApprox₁_apply]
  exact zero_lt_one.trans (one_lt_lvRatioApproxQuad_Ici lvRatioC1_pos lvRatioD_lvRatioC1_pos
    hy disc_lvRatioC1_one_nonneg)

/-- The scaled lower approximation $y \mapsto z_1(y) y e^{-y}$ is strictly decreasing on
$(1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₁_mul :
    StrictAntiOn (fun y : ℝ ↦ lvRatioApprox₁ y * (y * exp (-y))) (Ioi (1 : ℝ)) :=
  strictAntiOn_lvRatioApprox₁_mul_Ici.mono Ioi_subset_Ici_self

/-- The scaled upper approximation $y \mapsto z_2(y) y e^{-y}$ is strictly decreasing on
$[1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₂_mul_Ici :
    StrictAntiOn (fun y : ℝ ↦ lvRatioApprox₂ y * (y * exp (-y))) (Ici (1 : ℝ)) := by
  refine strictAntiOn_mul_mul_exp_neg_Ici strictAntiOn_lvRatioApprox₂_Ici fun y hy ↦ ?_
  rw [lvRatioApprox₂_apply]
  exact zero_lt_one.trans (one_lt_lvRatioApproxQuad_Ici lvRatioC2_pos lvRatioD_lvRatioC2_pos
    hy disc_lvRatioC2_one_nonneg)

/-- The scaled upper approximation $y \mapsto z_2(y) y e^{-y}$ is strictly decreasing on
$(1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₂_mul :
    StrictAntiOn (fun y : ℝ ↦ lvRatioApprox₂ y * (y * exp (-y))) (Ioi (1 : ℝ)) :=
  strictAntiOn_lvRatioApprox₂_mul_Ici.mono Ioi_subset_Ici_self

/-- The scaled linear upper approximation $y \mapsto z_0(y) y e^{-y}$ is strictly decreasing on
$[1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₀_mul_Ici :
    StrictAntiOn (fun y : ℝ ↦ lvRatioApprox₀ y * (y * exp (-y))) (Ici (1 : ℝ)) :=
  strictAntiOn_mul_mul_exp_neg_Ici strictAntiOn_lvRatioApprox₀_Ici fun _ hy ↦
    zero_lt_one.trans (one_lt_lvRatioApprox₀_Ici hy)

/-- The scaled linear upper approximation $y \mapsto z_0(y) y e^{-y}$ is strictly decreasing on
$(1, \infty)$. -/
theorem strictAntiOn_lvRatioApprox₀_mul :
    StrictAntiOn (fun y : ℝ ↦ lvRatioApprox₀ y * (y * exp (-y))) (Ioi (1 : ℝ)) :=
  strictAntiOn_lvRatioApprox₀_mul_Ici.mono Ioi_subset_Ici_self

/-! ### Rescaled bounds, asymptotics, concrete witnesses, and sharpness -/

/-- Rescaled bounds for $H \cdot \mathrm{lvSubRoot}(u / H)$ when $0 < H < u$:
$u e^{-u/H} < z_1(u/H) u e^{-u/H} < H \cdot \mathrm{lvSubRoot}(u/H) <
z_2(u/H) u e^{-u/H} < z_0(u/H) u e^{-u/H} < e u e^{-u/H}$. -/
theorem lvSubRoot_mul_bounds {H u : ℝ} (hH : 0 < H) (hu : H < u) :
    u * exp (-u / H) < lvRatioApprox₁ (u / H) * (u * exp (-u / H)) ∧
      lvRatioApprox₁ (u / H) * (u * exp (-u / H)) < H * lvSubRoot (u / H) ∧
      H * lvSubRoot (u / H) < lvRatioApprox₂ (u / H) * (u * exp (-u / H)) ∧
      lvRatioApprox₂ (u / H) * (u * exp (-u / H)) <
        lvRatioApprox₀ (u / H) * (u * exp (-u / H)) ∧
      lvRatioApprox₀ (u / H) * (u * exp (-u / H)) < exp 1 * (u * exp (-u / H)) := by
  have hy : 1 < u / H := (one_lt_div hH).mpr hu
  have hy0 : 0 < u / H := zero_lt_one.trans hy
  have hu0 : 0 < u := hH.trans hu
  have hY : 0 < u * exp (-u / H) := mul_pos hu0 (exp_pos (-u / H))
  have hchain := lvRatio_chain_lt hy
  have hid : H * lvSubRoot (u / H) = lvRatio (u / H) * (u * exp (-u / H)) := by
    rw [lvSubRoot_eq_lvRatio_mul hy0]
    have hneg : -(u / H) = -u / H := by ring
    rw [hneg]
    field_simp [hH.ne']
  rw [hid]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using mul_lt_mul_of_pos_right hchain.1 hY
  · exact mul_lt_mul_of_pos_right hchain.2.1 hY
  · exact mul_lt_mul_of_pos_right hchain.2.2.1 hY
  · exact mul_lt_mul_of_pos_right hchain.2.2.2.1 hY
  · exact mul_lt_mul_of_pos_right hchain.2.2.2.2 hY

/-- Rescaled bounds directly on any solution $x \in (0, H)$ of $x - H \ln x = u - H \ln u$
for $0 < H < u$. -/
theorem sub_mul_log_eq_bounds {H u x : ℝ}
    (hH : 0 < H) (hu : H < u) (hx0 : 0 < x) (hxH : x < H) (heq : x - H * log x = u - H * log u) :
    u * exp (-u / H) < lvRatioApprox₁ (u / H) * (u * exp (-u / H)) ∧
      lvRatioApprox₁ (u / H) * (u * exp (-u / H)) < x ∧
      x < lvRatioApprox₂ (u / H) * (u * exp (-u / H)) ∧
      lvRatioApprox₂ (u / H) * (u * exp (-u / H)) <
        lvRatioApprox₀ (u / H) * (u * exp (-u / H)) ∧
      lvRatioApprox₀ (u / H) * (u * exp (-u / H)) < exp 1 * (u * exp (-u / H)) := by
  have hx : x = H * lvSubRoot (u / H) :=
    (sub_mul_log_eq_iff_eq_mul_lvSubRoot_div hH hu hx0 hxH).mp heq
  rw [hx]
  exact lvSubRoot_mul_bounds hH hu

private lemma tendsto_mul_exp_neg_atTop :
    Tendsto (fun y : ℝ ↦ y * exp (-y)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 1 zero_lt_one
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  rw [rpow_one, neg_one_mul]

/-- Asymptotic vanishing $\mathrm{lvSubRoot}(y) \to 0$ as $y \to +\infty$. -/
theorem tendsto_lvSubRoot_atTop : Tendsto lvSubRoot atTop (𝓝 0) := by
  have hneg : Tendsto (fun y : ℝ ↦ -y * exp (-y)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_mul_exp_neg_atTop.neg
  have hcont : ContinuousAt lambertW 0 :=
    continuousAt_lambertW (neg_lt_zero.mpr (exp_pos (-1)))
  have hW : Tendsto (fun y : ℝ ↦ lambertW (-y * exp (-y))) atTop (𝓝 0) := by
    simpa [Function.comp_def, lambertW_zero] using hcont.tendsto.comp hneg
  simpa [lvSubRoot_def] using hW.neg

/-- Asymptotic limit $\mathrm{lvRatio}(y) \to 1$ as $y \to +\infty$, showing sharpness of the
lower bound $1 < \mathrm{lvRatio}(y)$. -/
theorem tendsto_lvRatio_atTop : Tendsto lvRatio atTop (𝓝 1) := by
  have hexp : Tendsto (fun y : ℝ ↦ exp (lvSubRoot y)) atTop (𝓝 1) := by
    simpa [Function.comp_def, exp_zero] using
      continuous_exp.continuousAt.tendsto.comp tendsto_lvSubRoot_atTop
  refine hexp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
  exact (lvRatio_eq_exp_lvSubRoot hy).symm

/-- Asymptotic limit $\mathrm{lvRatioApprox}_0(y) \to 1$ as $y \to +\infty$. -/
theorem tendsto_lvRatioApprox₀_atTop : Tendsto lvRatioApprox₀ atTop (𝓝 1) := by
  have hden : Tendsto (fun y : ℝ ↦ 1 - (exp 1 - 1) * (y * exp (-y))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_mul_exp_neg_atTop)
  have hinv : Tendsto (fun y : ℝ ↦ (1 - (exp 1 - 1) * (y * exp (-y)))⁻¹) atTop (𝓝 1) := by
    simpa using hden.inv₀ one_ne_zero
  simpa [lvRatioApprox₀_def, one_div] using hinv

/-- Asymptotic limit $\mathrm{lvRatioApprox}_1(y) \to 1$ as $y \to +\infty$. -/
theorem tendsto_lvRatioApprox₁_atTop : Tendsto lvRatioApprox₁ atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_lvRatio_atTop ?_ ?_
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with y hy
    exact (lvRatio_chain_lt hy).1.le
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with y hy
    exact (lvRatio_chain_lt hy).2.1.le

/-- Asymptotic limit $\mathrm{lvRatioApprox}_2(y) \to 1$ as $y \to +\infty$. -/
theorem tendsto_lvRatioApprox₂_atTop : Tendsto lvRatioApprox₂ atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_lvRatio_atTop tendsto_lvRatioApprox₀_atTop ?_ ?_
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with y hy
    exact (lvRatio_chain_lt hy).2.2.1.le
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with y hy
    exact (lvRatio_chain_lt hy).2.2.2.1.le

/-- Concrete non-degenerate root witness at $y = 2$:
$0 < \mathrm{lvSubRoot}(2) < 1 / 2$ and $\mathrm{lvSubRoot}(2) - \ln(\mathrm{lvSubRoot}(2)) =
2 - \ln 2$. -/
theorem lvSubRoot_two_bounds :
    0 < lvSubRoot 2 ∧ lvSubRoot 2 < 1 / 2 ∧ lvSubRoot 2 - log (lvSubRoot 2) = 2 - log 2 := by
  have hpos : 0 < lvSubRoot 2 := lvSubRoot_pos (by norm_num)
  have hsub : lvSubRoot 2 - log (lvSubRoot 2) = 2 - log 2 := lvSubRoot_sub_log (by norm_num)
  have hge : -exp (-1) ≤ (-2 : ℝ) * exp (-2) := neg_exp_neg_one_le_neg_mul_exp_neg 2
  have hw : (-1 : ℝ) ≤ -(1 / 2 : ℝ) := by norm_num
  have hhexp : (4 : ℝ) < exp (3 / 2 : ℝ) := by
    have hgt : 2.7182818283 < exp 1 := exp_one_gt_d9
    have hsq : (4 : ℝ) ^ 2 < exp (3 / 2 : ℝ) ^ 2 := by
      have hid : exp (3 / 2 : ℝ) ^ 2 = exp 1 ^ 3 := by
        rw [← exp_natCast_mul, ← exp_natCast_mul]
        norm_num
      have hsq1 : (2.7 : ℝ) ^ 2 < exp 1 ^ 2 := by nlinarith
      have hcube : (2.7 : ℝ) ^ 3 < exp 1 ^ 3 := by nlinarith [exp_pos 1]
      rw [hid]
      linarith [show (4 : ℝ) ^ 2 < (2.7 : ℝ) ^ 3 by norm_num]
    have hexp_pos : 0 < exp (3 / 2 : ℝ) := exp_pos _
    nlinarith
  have hmul : (-2 : ℝ) * exp (-2) > (-1 / 2 : ℝ) * exp (-1 / 2 : ℝ) := by
    have hid1 : (-1 / 2 : ℝ) * exp (-1 / 2 : ℝ) = -(1 / 2) * exp (-2) * exp (3 / 2 : ℝ) := by
      rw [mul_assoc, ← exp_add]
      norm_num
    have he2_pos : 0 < exp (-2 : ℝ) := exp_pos _
    rw [hid1]
    nlinarith
  have hW_gt : -(1 / 2 : ℝ) < lambertW (-2 * exp (-2)) := by
    by_contra hle
    push Not at hle
    have := (lambertW_le_iff hge hw).mp hle
    linarith
  have hlt : lvSubRoot 2 < 1 / 2 := by
    rw [lvSubRoot_apply]
    linarith
  exact ⟨hpos, hlt, hsub⟩

/-- Concrete ratio-chain witness at $y = 2$:
$1 < z_1(2) < z(2) < z_2(2) < z_0(2) < e$. -/
theorem lvRatio_chain_lt_two :
    1 < lvRatioApprox₁ 2 ∧ lvRatioApprox₁ 2 < lvRatio 2 ∧ lvRatio 2 < lvRatioApprox₂ 2 ∧
      lvRatioApprox₂ 2 < lvRatioApprox₀ 2 ∧ lvRatioApprox₀ 2 < exp 1 :=
  lvRatio_chain_lt (by norm_num)

/-- Concrete rescaled enclosure witness at $H = 2$ and $u = 4$ (so $u / H = 2$). -/
theorem lvSubRoot_mul_bounds_two_four :
    4 * exp (-2) < lvRatioApprox₁ 2 * (4 * exp (-2)) ∧
      lvRatioApprox₁ 2 * (4 * exp (-2)) < 2 * lvSubRoot 2 ∧
      2 * lvSubRoot 2 < lvRatioApprox₂ 2 * (4 * exp (-2)) ∧
      lvRatioApprox₂ 2 * (4 * exp (-2)) < lvRatioApprox₀ 2 * (4 * exp (-2)) ∧
      lvRatioApprox₀ 2 * (4 * exp (-2)) < exp 1 * (4 * exp (-2)) := by
  simpa [show (4 : ℝ) / 2 = 2 by norm_num, show (-4 : ℝ) / 2 = -2 by norm_num] using
    lvSubRoot_mul_bounds (H := 2) (u := 4) (by norm_num) (by norm_num)

/-- Boundary separation at $y = 1$: while $\mathrm{lvRatio}(1) = z_2(1) = z_0(1) = e$, the lower
approximation remains strictly smaller: $z_1(1) = (e - 1)/(e - 2) < e$. -/
theorem lvRatioApprox₁_one_lt_lvRatio_one : lvRatioApprox₁ 1 < lvRatio 1 := by
  rw [lvRatioApprox₁_one, lvRatio_one, div_lt_iff₀ exp_one_sub_two_pos]
  have hgt : 2.7182818283 < exp 1 := exp_one_gt_d9
  nlinarith

/-- Sharpness of the lower domain endpoint $y > 1$ for antitonicity of `Real.lvSubRoot`:
on $(0, 1]$, $\mathrm{lvSubRoot}(y) = y$ is strictly increasing, so `Real.lvSubRoot` is not
strictly antitone on $(0, \infty)$. -/
theorem not_strictAntiOn_lvSubRoot_Ioi_zero : ¬ StrictAntiOn lvSubRoot (Ioi (0 : ℝ)) := by
  intro hanti
  have hlt : lvSubRoot 1 < lvSubRoot (1 / 2) :=
    hanti (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0) (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num)
  rw [lvSubRoot_one, lvSubRoot_of_le_one (by norm_num)] at hlt
  linarith

/-- Sharpness of the lower domain endpoint $y > 1$ for antitonicity of `Real.lvRatio`:
on $(0, 1]$, $\mathrm{lvRatio}(y) = e^y$ is strictly increasing, so `Real.lvRatio` is not
strictly antitone on $(0, \infty)$. -/
theorem not_strictAntiOn_lvRatio_Ioi_zero : ¬ StrictAntiOn lvRatio (Ioi (0 : ℝ)) := by
  intro hanti
  have hlt : lvRatio 1 < lvRatio (1 / 2) :=
    hanti (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0) (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num)
  rw [lvRatio_one, lvRatio_eq_exp_lvSubRoot (by norm_num),
    lvSubRoot_of_le_one (by norm_num), exp_lt_exp] at hlt
  linarith

end Real
