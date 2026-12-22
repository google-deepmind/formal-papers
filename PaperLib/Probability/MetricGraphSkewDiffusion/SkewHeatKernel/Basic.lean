module

public import PaperLib.Probability.Kernel.TransitionDensity
public import PaperLib.Probability.MetricGraphSkewDiffusion.KirchhoffOperator
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Skew Brownian and Walsh Spider Heat Kernels, Occupation Laws, and Detailed Balance

Image-charge transition densities, Markov kernels, operator semigroups, ray occupation laws,
radial folding projections, and reversible detailed balance for skew Brownian motion on `ℝ` and
Walsh's spider Brownian motion on single-vertex star metric graphs under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.heatKernel1D`, `PaperLib.ProbabilityTheory.heatKernel1D_abs`,
  `PaperLib.ProbabilityTheory.heatKernel1D_conv`,
  `PaperLib.ProbabilityTheory.dirichletHalfLineKernel`,
  `PaperLib.ProbabilityTheory.neumannHalfLineKernel`
- `PaperLib.ProbabilityTheory.skewHeatKernel`,
  `PaperLib.ProbabilityTheory.skewHeatKernel_eq_bool_walshSpiderDensity`,
  `PaperLib.ProbabilityTheory.skewBrownianKernel`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_skewBrownianKernel`,
  `PaperLib.ProbabilityTheory.skewBrownianSemigroup`
- `PaperLib.ProbabilityTheory.walshSpiderDensity`,
  `PaperLib.ProbabilityTheory.walshGraphDensity`,
  `PaperLib.ProbabilityTheory.walshSpiderSemigroup`
- `PaperLib.ProbabilityTheory.integral_Ioi_walshSpiderDensity`,
  `PaperLib.ProbabilityTheory.sum_integral_Ioi_walshGraphDensity`,
  `PaperLib.ProbabilityTheory.walshSpiderSemigroup_comp_starRadial`,
  `PaperLib.ProbabilityTheory.skewSpeedWeight`,
  `PaperLib.ProbabilityTheory.skewHeatKernel_detailed_balance`,
  `PaperLib.ProbabilityTheory.walshSpiderDensity_detailed_balance`,
  `PaperLib.ProbabilityTheory.walshGraphDensity_detailed_balance`

## References

- J. M. Harrison and L. A. Shepp, *On Skew Brownian Motion*, Ann. Probab. **9** (1981), no. 2,
  309–313, DOI `10.1214/aop/1176994472`.
- M. T. Barlow, J. Pitman, and M. Yor, *On Walsh's Brownian motions*, Séminaire de Probabilités
  XXIII, Springer, 1989, pp. 275–293, DOI `10.1007/bfb0083979`.
- A. Lejay, *On the constructions of the skew Brownian motion*, Probab. Surv. **3** (2006),
  413–466, DOI `10.1214/154957807000000013`.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  DOI `10.1007/978-3-662-06400-9`.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1998,
  DOI `10.1007/978-1-4612-0949-2`.
-/

public section

open MeasureTheory Filter ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology
open TauCeti.Real (erf erfc)

namespace PaperLib.ProbabilityTheory

/-- Centered 1D Gaussian heat kernel $\phi_t(z) = (2\pi t)^{-1/2} e^{-z^2/(2t)}$ for $t > 0$. -/
noncomputable def heatKernel1D (t z : ℝ) : ℝ :=
  if 0 < t then gaussianPDFReal 0 t.toNNReal z else 0

/-- Definitional unfolding of `heatKernel1D`. -/
lemma heatKernel1D_def (t z : ℝ) :
    heatKernel1D t z = if 0 < t then gaussianPDFReal 0 t.toNNReal z else 0 := by rfl

/-- `heatKernel1D` vanishes for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma heatKernel1D_of_nonpos {t : ℝ} (ht : t ≤ 0) (z : ℝ) : heatKernel1D t z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- `heatKernel1D` vanishes at $t = 0$. -/
@[grind =] lemma heatKernel1D_zero_time (z : ℝ) : heatKernel1D 0 z = 0 :=
  heatKernel1D_of_nonpos le_rfl z

/-- Explicit Gaussian formula for `heatKernel1D` when $t > 0$. -/
lemma heatKernel1D_of_pos {t : ℝ} (ht : 0 < t) (z : ℝ) :
    heatKernel1D t z = (√(2 * π * t))⁻¹ * rexp (-z ^ 2 / (2 * t)) := by
  simp [heatKernel1D, ht, gaussianPDFReal_def, Real.coe_toNNReal _ ht.le]

/-- Evenness $\phi_t(-z) = \phi_t(z)$ of `heatKernel1D`. -/
@[simp, grind =] lemma heatKernel1D_neg (t z : ℝ) : heatKernel1D t (-z) = heatKernel1D t z := by
  by_cases ht : 0 < t <;> simp [heatKernel1D, ht, gaussianPDFReal_def]

/-- `heatKernel1D` depends on $z$ only through $|z|$. -/
@[simp, grind =] lemma heatKernel1D_abs (t z : ℝ) : heatKernel1D t |z| = heatKernel1D t z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg hz, heatKernel1D_neg]

/-- Spatial symmetry $\phi_t(x - y) = \phi_t(y - x)$ of `heatKernel1D`. -/
lemma heatKernel1D_sub_comm (t x y : ℝ) : heatKernel1D t (x - y) = heatKernel1D t (y - x) := by
  rw [← heatKernel1D_neg, neg_sub]

/-- Pointwise nonnegativity of `heatKernel1D`. -/
theorem heatKernel1D_nonneg (t z : ℝ) : 0 ≤ heatKernel1D t z := by
  by_cases ht : 0 < t <;> simp [heatKernel1D, ht, gaussianPDFReal_nonneg]

/-- Strict positivity of `heatKernel1D` for $t > 0$. -/
theorem heatKernel1D_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < heatKernel1D t z := by
  simp only [heatKernel1D, ht, ↓reduceIte]
  exact gaussianPDFReal_pos 0 t.toNNReal z (by simpa [Real.toNNReal_eq_zero] using ht)

/-- Joint measurability of `heatKernel1D` in $(t, z)$. -/
lemma measurable_uncurry_heatKernel1D : Measurable (Function.uncurry heatKernel1D) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_uncurry_gaussianPDFReal.comp (measurable_const.prodMk
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)))
    measurable_const

/-- Spatial measurability of `heatKernel1D t`. -/
lemma measurable_heatKernel1D (t : ℝ) : Measurable (heatKernel1D t) :=
  measurable_uncurry_heatKernel1D.comp (measurable_const.prodMk measurable_id)

/-- Lebesgue integrability of `heatKernel1D t` on $\mathbb{R}$. -/
lemma integrable_heatKernel1D (t : ℝ) : Integrable (heatKernel1D t) volume := by
  by_cases ht : 0 < t
  · exact (integrable_gaussianPDFReal 0 t.toNNReal).congr (ae_of_all _ fun z ↦ by
      simp [heatKernel1D, ht])
  · exact (integrable_zero _ _ _).congr (ae_of_all _ fun z ↦
      (heatKernel1D_of_nonpos (not_lt.mp ht) z).symm)

/-- Unit Lebesgue normalization $\int_{\mathbb{R}} \phi_t(z)\,dz = 1$ for $t > 0$. -/
@[simp, grind =] theorem integral_heatKernel1D {t : ℝ} (ht : 0 < t) :
    ∫ z, heatKernel1D t z = 1 := by
  simpa [heatKernel1D, ht] using
    integral_gaussianPDFReal_eq_one 0 (v := t.toNNReal) (by simpa [Real.toNNReal_eq_zero] using ht)

/-- Convolution identity $\int_{\mathbb{R}} \phi_t(x - z)\,\phi_s(z - y)\,dz = \phi_{t + s}(x - y)$
for $t, s > 0$. -/
theorem heatKernel1D_conv {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    ∫ z, heatKernel1D t (x - z) * heatKernel1D s (z - y) = heatKernel1D (t + s) (x - y) := by
  simp only [heatKernel1D_of_pos ht, heatKernel1D_of_pos hs, heatKernel1D_of_pos (add_pos ht hs)]
  let a := (t + s) / (2 * t * s); let m := (s * x + t * y) / (t + s)
  simp_rw [show ∀ z : ℝ, (√(2 * π * t))⁻¹ * rexp (-(x - z) ^ 2 / (2 * t)) *
      ((√(2 * π * s))⁻¹ * rexp (-(z - y) ^ 2 / (2 * s))) =
      ((√(2 * π * t))⁻¹ * (√(2 * π * s))⁻¹ * rexp (-(x - y) ^ 2 / (2 * (t + s)))) *
        rexp (-a * (z - m) ^ 2) from fun z ↦ by
    rw [show (√(2 * π * t))⁻¹ * rexp (-(x - z) ^ 2 / (2 * t)) *
        ((√(2 * π * s))⁻¹ * rexp (-(z - y) ^ 2 / (2 * s))) = (√(2 * π * t))⁻¹ * (√(2 * π * s))⁻¹ *
        (rexp (-(x - z) ^ 2 / (2 * t)) * rexp (-(z - y) ^ 2 / (2 * s))) by ring, ← Real.exp_add,
      show -(x - z) ^ 2 / (2 * t) + -(z - y) ^ 2 / (2 * s) =
        -(x - y) ^ 2 / (2 * (t + s)) + -a * (z - m) ^ 2 by dsimp [a, m]; field_simp; ring,
      Real.exp_add]; ring]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ rexp (-a * u ^ 2)) m,
    integral_gaussian a, show (√(2 * π * t))⁻¹ * (√(2 * π * s))⁻¹ *
      rexp (-(x - y) ^ 2 / (2 * (t + s))) * √(π / a) = ((√(2 * π * t))⁻¹ * (√(2 * π * s))⁻¹ *
      √(π / a)) * rexp (-(x - y) ^ 2 / (2 * (t + s))) by ring]
  congr 1; refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
    sq_sqrt (div_nonneg pi_pos.le (by dsimp [a]; positivity)), sq_sqrt (by positivity)]
  dsimp [a]; field_simp

/-- Dirichlet half-line heat kernel $p_t^{\mathrm{D}}(x, y) = \phi_t(x - y) - \phi_t(x + y)$. -/
noncomputable def dirichletHalfLineKernel (t x y : ℝ) : ℝ :=
  heatKernel1D t (x - y) - heatKernel1D t (x + y)

/-- Definitional unfolding of `dirichletHalfLineKernel`. -/
lemma dirichletHalfLineKernel_def (t x y : ℝ) :
    dirichletHalfLineKernel t x y = heatKernel1D t (x - y) - heatKernel1D t (x + y) := by rfl

/-- `dirichletHalfLineKernel` vanishes for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma dirichletHalfLineKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    dirichletHalfLineKernel t x y = 0 := by simp [dirichletHalfLineKernel, ht]

/-- Spatial symmetry $p_t^{\mathrm{D}}(x, y) = p_t^{\mathrm{D}}(y, x)$. -/
lemma dirichletHalfLineKernel_symm (t x y : ℝ) :
    dirichletHalfLineKernel t x y = dirichletHalfLineKernel t y x := by
  simp [dirichletHalfLineKernel, heatKernel1D_sub_comm, add_comm]

/-- Left boundary vanishing $p_t^{\mathrm{D}}(0, y) = 0$. -/
@[simp, grind =] lemma dirichletHalfLineKernel_zero_left (t y : ℝ) :
    dirichletHalfLineKernel t 0 y = 0 := by simp [dirichletHalfLineKernel]

/-- Right boundary vanishing $p_t^{\mathrm{D}}(x, 0) = 0$. -/
@[simp, grind =] lemma dirichletHalfLineKernel_zero_right (t x : ℝ) :
    dirichletHalfLineKernel t x 0 = 0 := by simp [dirichletHalfLineKernel]

/-- Nonnegativity of `dirichletHalfLineKernel` on $[0, +\infty)^2$. -/
theorem dirichletHalfLineKernel_nonneg (t : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ dirichletHalfLineKernel t x y := by
  by_cases ht : 0 < t
  · rw [dirichletHalfLineKernel, sub_nonneg, heatKernel1D_of_pos ht, heatKernel1D_of_pos ht]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (by positivity)))
      (by positivity)
  · simp [dirichletHalfLineKernel_of_nonpos (not_lt.mp ht)]

/-- Strict positivity of `dirichletHalfLineKernel` on $(0, +\infty)^2$ ($t > 0$). -/
theorem dirichletHalfLineKernel_pos {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    0 < dirichletHalfLineKernel t x y := by
  rw [dirichletHalfLineKernel, sub_pos, heatKernel1D_of_pos ht, heatKernel1D_of_pos ht]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith) (by positivity))) (by positivity)

/-- Neumann half-line heat kernel $p_t^{\mathrm{N}}(x, y) = \phi_t(x - y) + \phi_t(x + y)$. -/
noncomputable def neumannHalfLineKernel (t x y : ℝ) : ℝ :=
  heatKernel1D t (x - y) + heatKernel1D t (x + y)

/-- Definitional unfolding of `neumannHalfLineKernel`. -/
lemma neumannHalfLineKernel_def (t x y : ℝ) :
    neumannHalfLineKernel t x y = heatKernel1D t (x - y) + heatKernel1D t (x + y) := by rfl

/-- `neumannHalfLineKernel` vanishes for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma neumannHalfLineKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    neumannHalfLineKernel t x y = 0 := by simp [neumannHalfLineKernel, ht]

/-- Spatial symmetry $p_t^{\mathrm{N}}(x, y) = p_t^{\mathrm{N}}(y, x)$. -/
lemma neumannHalfLineKernel_symm (t x y : ℝ) :
    neumannHalfLineKernel t x y = neumannHalfLineKernel t y x := by
  simp [neumannHalfLineKernel, heatKernel1D_sub_comm, add_comm]

/-- Left boundary value $p_t^{\mathrm{N}}(0, y) = 2\phi_t(y)$. -/
@[simp, grind =] lemma neumannHalfLineKernel_zero_left (t y : ℝ) :
    neumannHalfLineKernel t 0 y = 2 * heatKernel1D t y := by simp [neumannHalfLineKernel, two_mul]

/-- Right boundary value $p_t^{\mathrm{N}}(x, 0) = 2\phi_t(x)$. -/
@[simp, grind =] lemma neumannHalfLineKernel_zero_right (t x : ℝ) :
    neumannHalfLineKernel t x 0 = 2 * heatKernel1D t x := by simp [neumannHalfLineKernel, two_mul]

/-- Pointwise nonnegativity of `neumannHalfLineKernel`. -/
theorem neumannHalfLineKernel_nonneg (t x y : ℝ) : 0 ≤ neumannHalfLineKernel t x y :=
  add_nonneg (heatKernel1D_nonneg t _) (heatKernel1D_nonneg t _)

/-- Decomposition $p_t^{\mathrm{D}}(x, y) + 2\phi_t(x + y) = p_t^{\mathrm{N}}(x, y)$. -/
theorem dirichletHalfLineKernel_add_two_mul_heatKernel1D (t x y : ℝ) :
    dirichletHalfLineKernel t x y + 2 * heatKernel1D t (x + y) = neumannHalfLineKernel t x y := by
  rw [dirichletHalfLineKernel, neumannHalfLineKernel]; ring

/-- One-dimensional skew Brownian transition density $p_t^{(\beta)}(x, y)$. -/
noncomputable def skewHeatKernel (β t x y : ℝ) : ℝ :=
  if 0 < x then
    if 0 ≤ y then heatKernel1D t (x - y) + β * heatKernel1D t (x + y)
    else (1 - β) * heatKernel1D t (x - y)
  else if x = 0 then if 0 ≤ y then (1 + β) * heatKernel1D t y else (1 - β) * heatKernel1D t y
  else if 0 ≤ y then (1 + β) * heatKernel1D t (x - y)
    else heatKernel1D t (x - y) - β * heatKernel1D t (x + y)

/-- Definitional unfolding of `skewHeatKernel`. -/
lemma skewHeatKernel_def (β t x y : ℝ) : skewHeatKernel β t x y =
    if 0 < x then
      if 0 ≤ y then heatKernel1D t (x - y) + β * heatKernel1D t (x + y)
      else (1 - β) * heatKernel1D t (x - y)
    else if x = 0 then if 0 ≤ y then (1 + β) * heatKernel1D t y else (1 - β) * heatKernel1D t y
    else if 0 ≤ y then (1 + β) * heatKernel1D t (x - y)
      else heatKernel1D t (x - y) - β * heatKernel1D t (x + y) := by rfl

/-- `skewHeatKernel` vanishes for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma skewHeatKernel_of_nonpos_time {t : ℝ} (ht : t ≤ 0) (β x y : ℝ) :
    skewHeatKernel β t x y = 0 := by simp only [skewHeatKernel]; split_ifs <;> simp [ht]

/-- Evaluation of `skewHeatKernel` on the positive-to-nonnegative quadrant $x > 0, y \ge 0$. -/
lemma skewHeatKernel_of_pos_of_nonneg (β t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    skewHeatKernel β t x y = heatKernel1D t (x - y) + β * heatKernel1D t (x + y) := by
  simp [skewHeatKernel, hx, hy]

/-- Evaluation of `skewHeatKernel` for $x > 0$ and $y < 0$. -/
lemma skewHeatKernel_of_pos_of_neg (β t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : y < 0) :
    skewHeatKernel β t x y = (1 - β) * heatKernel1D t (x - y) := by
  simp [skewHeatKernel, hx, not_le.mpr hy]

/-- Evaluation of `skewHeatKernel` starting at $x = 0$ with $y \ge 0$. -/
lemma skewHeatKernel_zero_left_of_nonneg (β t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    skewHeatKernel β t 0 y = (1 + β) * heatKernel1D t y := by simp [skewHeatKernel, hy]

/-- Evaluation of `skewHeatKernel` starting at $x = 0$ with $y < 0$. -/
lemma skewHeatKernel_zero_left_of_neg (β t : ℝ) {y : ℝ} (hy : y < 0) :
    skewHeatKernel β t 0 y = (1 - β) * heatKernel1D t y := by simp [skewHeatKernel, not_le.mpr hy]

/-- Evaluation of `skewHeatKernel` for $x < 0$ and $y \ge 0$. -/
lemma skewHeatKernel_of_neg_of_nonneg (β t : ℝ) {x y : ℝ} (hx : x < 0) (hy : 0 ≤ y) :
    skewHeatKernel β t x y = (1 + β) * heatKernel1D t (x - y) := by
  simp [skewHeatKernel, not_lt.mpr hx.le, hx.ne, hy]

/-- Evaluation of `skewHeatKernel` on the negative quadrant $x < 0, y < 0$. -/
lemma skewHeatKernel_of_neg_of_neg (β t : ℝ) {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    skewHeatKernel β t x y = heatKernel1D t (x - y) - β * heatKernel1D t (x + y) := by
  simp [skewHeatKernel, not_lt.mpr hx.le, hx.ne, not_le.mpr hy]

/-- Coordinate Walsh spider transition density $q_t^{(p)}(\iota_i(r), \iota_j(s)) =
\delta_{i, j}\,p_t^{\mathrm{D}}(r, s) + 2 p_j\,\phi_t(r + s)$. -/
noncomputable def walshSpiderDensity {ι : Type*} (p : ι → ℝ) (t : ℝ)
    (i : ι) (r : ℝ) (j : ι) (s : ℝ) : ℝ := by
  classical
  exact (if i = j then dirichletHalfLineKernel t r s else 0) + 2 * p j * heatKernel1D t (r + s)

/-- Definitional unfolding of `walshSpiderDensity`. -/
lemma walshSpiderDensity_def {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (t : ℝ)
    (i : ι) (r : ℝ) (j : ι) (s : ℝ) : walshSpiderDensity p t i r j s =
      (if i = j then dirichletHalfLineKernel t r s else 0) + 2 * p j * heatKernel1D t (r + s) := by
  simp only [walshSpiderDensity]; split_ifs <;> rfl

/-- `walshSpiderDensity` vanishes for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma walshSpiderDensity_of_nonpos {ι : Type*} {t : ℝ} (ht : t ≤ 0) (p : ι → ℝ)
    (i : ι) (r : ℝ) (j : ι) (s : ℝ) : walshSpiderDensity p t i r j s = 0 := by
  classical simp [walshSpiderDensity, ht]

/-- Same-ray formula for `walshSpiderDensity` with reflection coefficient $2 p_i - 1$. -/
@[simp, grind =] lemma walshSpiderDensity_same {ι : Type*} (p : ι → ℝ) (t : ℝ) (i : ι) (r s : ℝ) :
    walshSpiderDensity p t i r i s =
      heatKernel1D t (r - s) + (2 * p i - 1) * heatKernel1D t (r + s) := by
  classical simp only [walshSpiderDensity, ↓reduceIte, dirichletHalfLineKernel]; ring

/-- Cross-ray formula for `walshSpiderDensity` when $i \ne j$. -/
lemma walshSpiderDensity_of_ne {ι : Type*} (p : ι → ℝ) (t : ℝ) {i j : ι} (hij : i ≠ j) (r s : ℝ) :
    walshSpiderDensity p t i r j s = 2 * p j * heatKernel1D t (r + s) := by
  classical simp [walshSpiderDensity, hij]

/-- Value of `walshSpiderDensity` starting at the junction $r = 0$. -/
@[simp, grind =] lemma walshSpiderDensity_zero_left {ι : Type*} (p : ι → ℝ) (t : ℝ) (i j : ι)
    (s : ℝ) : walshSpiderDensity p t i 0 j s = 2 * p j * heatKernel1D t s := by
  classical simp [walshSpiderDensity]

/-- Value of `walshSpiderDensity` ending at the junction $s = 0$. -/
@[simp, grind =] lemma walshSpiderDensity_zero_right {ι : Type*} (p : ι → ℝ) (t : ℝ) (i : ι)
    (r : ℝ) (j : ι) : walshSpiderDensity p t i r j 0 = 2 * p j * heatKernel1D t r := by
  classical simp [walshSpiderDensity]

/-- Two-ray Walsh spider representation of `skewHeatKernel` on the `Bool`-indexed star graph with
weights $(1 + \beta)/2$ and $(1 - \beta)/2$. -/
theorem skewHeatKernel_eq_bool_walshSpiderDensity (β t x y : ℝ) :
    let p : Bool → ℝ := fun b ↦ if b then (1 + β) / 2 else (1 - β) / 2
    skewHeatKernel β t x y = walshSpiderDensity p t (decide (0 ≤ x)) |x| (decide (0 ≤ y)) |y| := by
  intro p; classical dsimp only [skewHeatKernel, walshSpiderDensity, dirichletHalfLineKernel, p]
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> by_cases hy : 0 ≤ y
  · simp only [not_lt.mpr hx.le, not_le.mpr hx, hx.ne, hy, decide_false, decide_true, ↓reduceIte,
      Bool.false_eq_true, abs_of_neg hx, abs_of_nonneg hy]
    rw [show x - y = -(-x + y) by ring, heatKernel1D_neg]; ring
  · simp only [not_lt.mpr hx.le, not_le.mpr hx, hx.ne, hy, decide_false, Bool.false_eq_true,
      ↓reduceIte, abs_of_neg hx, abs_of_neg (not_le.mp hy)]
    rw [show -x - -y = -(x - y) by ring, show -x + -y = -(x + y) by ring,
      heatKernel1D_neg, heatKernel1D_neg]; ring
  · simp only [lt_irrefl, le_refl, hy, decide_true, ↓reduceIte, abs_zero, abs_of_nonneg hy,
      zero_sub, zero_add, heatKernel1D_neg]; ring
  · simp only [lt_irrefl, le_refl, hy, decide_true, decide_false, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, abs_zero, abs_of_neg (not_le.mp hy), zero_add, heatKernel1D_neg]; ring
  · simp only [hx, hx.le, hy, decide_true, ↓reduceIte, abs_of_pos hx, abs_of_nonneg hy]; ring
  · simp only [hx, hx.le, hy, decide_true, decide_false, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, abs_of_pos hx, abs_of_neg (not_le.mp hy)]
    rw [show x + -y = x - y by ring]; ring

/-- At zero skewness $\beta = 0$, `skewHeatKernel` reduces to $\phi_t(x - y)$. -/
@[simp, grind =] theorem skewHeatKernel_zero_skew (t x y : ℝ) :
    skewHeatKernel 0 t x y = heatKernel1D t (x - y) := by
  rw [skewHeatKernel_eq_bool_walshSpiderDensity]; classical rw [walshSpiderDensity_def]
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · simp [hx, hy, abs_of_nonneg, dirichletHalfLineKernel]
  · simp [hx, not_le.mpr hy, abs_of_nonneg hx, abs_of_neg hy, sub_eq_add_neg]
  · simp only [not_le.mpr hx, hy, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      abs_of_neg hx, abs_of_nonneg hy]; rw [show -x + y = -(x - y) by ring, heatKernel1D_neg]; ring
  · simp only [not_le.mpr hx, not_le.mpr hy, decide_false, Bool.false_eq_true, ↓reduceIte,
      abs_of_neg hx, abs_of_neg hy, dirichletHalfLineKernel]
    rw [show -x - -y = -(x - y) by ring, heatKernel1D_neg]; ring

/-- Compact image-charge formula for `skewHeatKernel` at all $x \in \mathbb{R}$ and $y \ne 0$. -/
theorem skewHeatKernel_eq_image_charge (β t x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    skewHeatKernel β t x y = if 0 < x * y then
      heatKernel1D t (x - y) + (if 0 < y then β else -β) * heatKernel1D t (|x| + |y|)
    else (1 + (if 0 < y then β else -β)) * heatKernel1D t (|x| + |y|) := by
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · have hny : ¬ 0 < y := not_lt.mpr hy_neg.le
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [mul_pos_of_neg_of_neg hx hy_neg, hny, ↓reduceIte,
        skewHeatKernel_of_neg_of_neg _ _ hx hy_neg, abs_of_neg hx, abs_of_neg hy_neg,
        show -x + -y = -(x + y) by ring, heatKernel1D_neg]; ring
    · simp only [zero_mul, lt_irrefl, hny, ↓reduceIte, skewHeatKernel_zero_left_of_neg _ _ hy_neg,
        abs_zero, zero_add, abs_of_neg hy_neg, heatKernel1D_neg]; ring
    · simp only [not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le hy_neg.le), hny, ↓reduceIte,
        skewHeatKernel_of_pos_of_neg _ _ hx hy_neg, abs_of_pos hx, abs_of_neg hy_neg,
        show x + -y = x - y by ring]; ring
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le hy_pos.le), hy_pos, ↓reduceIte,
        skewHeatKernel_of_neg_of_nonneg _ _ hx hy_pos.le, abs_of_neg hx, abs_of_pos hy_pos,
        show -x + y = -(x - y) by ring, heatKernel1D_neg]
    · simp [hy_pos, skewHeatKernel_zero_left_of_nonneg _ _ hy_pos.le, abs_of_pos hy_pos]
    · simp [mul_pos hx hy_pos, hy_pos, skewHeatKernel_of_pos_of_nonneg _ _ hx hy_pos.le,
        abs_of_pos hx, abs_of_pos hy_pos]

/-- Spatial reflection swaps skewness $\beta \mapsto -\beta$ at all $y \ne 0$. -/
theorem skewHeatKernel_neg_skew (β t x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    skewHeatKernel (-β) t (-x) (-y) = skewHeatKernel β t x y := by
  rw [skewHeatKernel_eq_image_charge (-β) t (-x) (neg_ne_zero.mpr hy),
    skewHeatKernel_eq_image_charge β t x hy, neg_mul_neg, abs_neg, abs_neg,
    show -x - -y = -(x - y) by ring, heatKernel1D_neg]
  rcases lt_or_gt_of_ne hy with h | h <;>
    simp [h, neg_pos.mpr, not_lt.mpr, (neg_neg_of_pos · |>.le), le_of_lt]

/-- Right-barrier skewness limit $\beta = 1$ starting from $x \ge 0$. -/
theorem skewHeatKernel_one_of_nonneg (t : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    skewHeatKernel 1 t x y = (Ici (0 : ℝ)).indicator (neumannHalfLineKernel t x) y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos <;> by_cases hy : 0 ≤ y
  · rw [skewHeatKernel_zero_left_of_nonneg _ _ hy, indicator_of_mem hy,
      neumannHalfLineKernel_zero_left]; ring
  · simp [skewHeatKernel_zero_left_of_neg _ _ (not_le.mp hy), hy]
  · simp [skewHeatKernel_of_pos_of_nonneg _ _ hx_pos hy, neumannHalfLineKernel, hy]
  · simp [skewHeatKernel_of_pos_of_neg _ _ hx_pos (not_le.mp hy), hy]

/-- Right-barrier skewness limit $\beta = 1$ starting from $x < 0$. -/
theorem skewHeatKernel_one_of_neg (t : ℝ) {x : ℝ} (hx : x < 0) (y : ℝ) : skewHeatKernel 1 t x y =
    if 0 ≤ y then 2 * heatKernel1D t (-x + y) else dirichletHalfLineKernel t (-x) (-y) := by
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte, skewHeatKernel_of_neg_of_nonneg _ _ hx hy,
      show x - y = -(-x + y) by ring, heatKernel1D_neg]; ring
  · simp only [hy, ↓reduceIte, skewHeatKernel_of_neg_of_neg _ _ hx (not_le.mp hy),
      dirichletHalfLineKernel, show -x - -y = -(x - y) by ring, show -x + -y = -(x + y) by ring,
      heatKernel1D_neg]; ring

/-- Left-barrier skewness limit $\beta = -1$ starting from $x \le 0$ at $y \ne 0$. -/
theorem skewHeatKernel_neg_one_of_nonpos (t : ℝ) {x y : ℝ} (hx : x ≤ 0) (hy : y ≠ 0) :
    skewHeatKernel (-1) t x y = if y < 0 then neumannHalfLineKernel t (-x) (-y) else 0 := by
  rw [← skewHeatKernel_neg_skew (-1) t x hy, neg_neg,
    skewHeatKernel_one_of_nonneg t (neg_nonneg.mpr hx) (-y)]
  rcases lt_or_gt_of_ne hy with h | h
  · simp [h, h.le]
  · simp [not_lt.mpr h.le, not_le.mpr (neg_neg_of_pos h)]

/-- Left-barrier skewness limit $\beta = -1$ starting from $x > 0$. -/
theorem skewHeatKernel_neg_one_of_pos (t : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    skewHeatKernel (-1) t x y =
      if 0 ≤ y then dirichletHalfLineKernel t x y else 2 * heatKernel1D t (x - y) := by
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte, skewHeatKernel_of_pos_of_nonneg _ _ hx hy,
      dirichletHalfLineKernel]; ring
  · simp only [hy, ↓reduceIte, skewHeatKernel_of_pos_of_neg _ _ hx (not_le.mp hy)]; ring

/-- Joint measurability of `skewHeatKernel β t` in $(x, y)$. -/
lemma measurable_uncurry_skewHeatKernel (β t : ℝ) :
    Measurable (Function.uncurry (skewHeatKernel β t)) := by
  have mh := measurable_heatKernel1D t
  have ms : Measurable (fun p : ℝ × ℝ ↦ heatKernel1D t (p.1 - p.2)) :=
    mh.comp (measurable_fst.sub measurable_snd)
  have ma : Measurable (fun p : ℝ × ℝ ↦ heatKernel1D t (p.1 + p.2)) :=
    mh.comp (measurable_fst.add measurable_snd)
  have m2 : Measurable (fun p : ℝ × ℝ ↦ heatKernel1D t p.2) := mh.comp measurable_snd
  have hy : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  change Measurable (fun p : ℝ × ℝ ↦ skewHeatKernel β t p.1 p.2); simp only [skewHeatKernel]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (Measurable.ite hy (ms.add (ma.const_mul β)) (ms.const_mul (1 - β)))
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (Measurable.ite hy (m2.const_mul (1 + β)) (m2.const_mul (1 - β)))
      (Measurable.ite hy (ms.const_mul (1 + β)) (ms.sub (ma.const_mul β))))

/-- Right-argument measurability of `skewHeatKernel β t x`. -/
lemma measurable_skewHeatKernel_right (β t x : ℝ) : Measurable (skewHeatKernel β t x) :=
  (measurable_uncurry_skewHeatKernel β t).comp (measurable_const.prodMk measurable_id)

/-- Pointwise Gaussian domination bound on $|p_t^{(\beta)}(x, y)|$. -/
lemma abs_skewHeatKernel_le_dom (β t x y : ℝ) : |skewHeatKernel β t x y| ≤
    (1 + |β|) * (heatKernel1D t (x - y) + heatKernel1D t (x + y) + heatKernel1D t y) := by
  have hsub := heatKernel1D_nonneg t (x - y); have hadd := heatKernel1D_nonneg t (x + y)
  have hid := heatKernel1D_nonneg t y
  have hb1 : |1 - β| ≤ 1 + |β| := (abs_sub_le 1 0 β).trans (by simp)
  have hb2 : |1 + β| ≤ 1 + |β| := (abs_add_le 1 β).trans (by simp)
  simp only [skewHeatKernel]; split_ifs
  · refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hsub, abs_mul, abs_of_nonneg hadd]; nlinarith [abs_nonneg β]
  · rw [abs_mul, abs_of_nonneg hsub]; nlinarith [abs_nonneg β]
  · rw [abs_mul, abs_of_nonneg hid]; nlinarith [abs_nonneg β]
  · rw [abs_mul, abs_of_nonneg hid]; nlinarith [abs_nonneg β]
  · rw [abs_mul, abs_of_nonneg hsub]; nlinarith [abs_nonneg β]
  · refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hsub, abs_mul, abs_of_nonneg hadd]
    nlinarith [abs_nonneg β]

/-- Lebesgue integrability of $y \mapsto p_t^{(\beta)}(x, y)$ on $\mathbb{R}$. -/
lemma integrable_skewHeatKernel_right (β t x : ℝ) : Integrable (skewHeatKernel β t x) volume :=
  (((((integrable_heatKernel1D t).comp_sub_left x).add
    ((integrable_heatKernel1D t).comp_add_left x)).add (integrable_heatKernel1D t)).const_mul
    (1 + |β|)).mono' (measurable_skewHeatKernel_right β t x).aestronglyMeasurable
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (abs_skewHeatKernel_le_dom β t x y))

/-- Skew Brownian transition kernel $\kappa_t^{(\beta)}$ on $\mathbb{R}$. -/
noncomputable def skewBrownianKernel (β : ℝ) (t : ℝ≥0) : Kernel ℝ ℝ :=
  if t = 0 then Kernel.id
  else (Kernel.const ℝ volume).withDensity (fun x y ↦ ENNReal.ofReal (skewHeatKernel β t x y))

/-- Definitional unfolding of `skewBrownianKernel`. -/
lemma skewBrownianKernel_def (β : ℝ) (t : ℝ≥0) : skewBrownianKernel β t = if t = 0 then Kernel.id
    else (Kernel.const ℝ volume).withDensity (fun x y ↦ ENNReal.ofReal (skewHeatKernel β t x y)) :=
  by rfl

/-- At time $t = 0$, `skewBrownianKernel` is the identity kernel. -/
@[simp, grind =] lemma skewBrownianKernel_zero (β : ℝ) : skewBrownianKernel β 0 = Kernel.id := by
  simp [skewBrownianKernel]

/-- For $t \ne 0$, `skewBrownianKernel β t x` has Lebesgue density `skewHeatKernel β t x`. -/
@[simp, grind =] lemma skewBrownianKernel_apply_of_pos (β : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ) :
    skewBrownianKernel β t x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (skewHeatKernel β t x y)) := by
  simp only [skewBrownianKernel, ht, ↓reduceIte]
  rw [Kernel.withDensity_apply _ (measurable_uncurry_skewHeatKernel β t).ennreal_ofReal x,
    Kernel.const_apply]

/-- Skew Brownian operator semigroup $(P_t^{(\beta)} f)(x)$. -/
noncomputable def skewBrownianSemigroup (β t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < t then ∫ y, skewHeatKernel β t x y * f y else f x

/-- Definitional unfolding of `skewBrownianSemigroup`. -/
lemma skewBrownianSemigroup_def (β t : ℝ) (f : ℝ → ℝ) : skewBrownianSemigroup β t f =
    fun x ↦ if 0 < t then ∫ y, skewHeatKernel β t x y * f y else f x := by rfl

/-- For nonpositive time $t \le 0$, `skewBrownianSemigroup` acts as the identity. -/
@[simp, grind =] lemma skewBrownianSemigroup_of_nonpos {t : ℝ} (ht : t ≤ 0) (β : ℝ) (f : ℝ → ℝ)
    (x : ℝ) : skewBrownianSemigroup β t f x = f x := by simp [skewBrownianSemigroup, not_lt.mpr ht]

/-- At $t = 0$, `skewBrownianSemigroup` acts as the identity. -/
@[grind =] lemma skewBrownianSemigroup_zero (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    skewBrownianSemigroup β 0 f x = f x := skewBrownianSemigroup_of_nonpos le_rfl β f x

/-- Integral representation of `skewBrownianSemigroup` for $t > 0$. -/
lemma skewBrownianSemigroup_of_pos {t : ℝ} (ht : 0 < t) (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    skewBrownianSemigroup β t f x = ∫ y, skewHeatKernel β t x y * f y := by
  simp [skewBrownianSemigroup, ht]

section StarGraph

variable {V BEdge ι : Type*} [IsEmpty BEdge]

/-- Walsh spider transition density $q_t^{(p)}(x, y)$ on `G.Point` for a ray-only metric
multigraph, restricted within each star component sharing the same incident vertex. -/
noncomputable def walshGraphDensity (G : MetricGraph V BEdge ι) (p : ι → ℝ) (t : ℝ)
    (x y : G.Point) : ℝ := by
  classical
  exact match y with
    | .vertex _ => 0
    | .edge e _ => (IsEmpty.false e).elim
    | .ray j s => match x with
      | .vertex v => if v = G.rayOrigin j then 2 * p j * heatKernel1D t s.val else 0
      | .edge e _ => (IsEmpty.false e).elim
      | .ray i r =>
        if G.rayOrigin i = G.rayOrigin j then walshSpiderDensity p t i r.val j s.val else 0

/-- Casewise unfolding of `walshGraphDensity`. -/
lemma walshGraphDensity_def [DecidableEq V] (G : MetricGraph V BEdge ι) (p : ι → ℝ) (t : ℝ)
    (x y : G.Point) :
    walshGraphDensity G p t x y = match y with
      | .vertex _ => 0 | .edge e _ => (IsEmpty.false e).elim
      | .ray j s => match x with
        | .vertex v => if v = G.rayOrigin j then 2 * p j * heatKernel1D t s.val else 0
        | .edge e _ => (IsEmpty.false e).elim
        | .ray i r =>
          if G.rayOrigin i = G.rayOrigin j then walshSpiderDensity p t i r.val j s.val else 0 := by
  classical
  cases y with
  | vertex _ => simp [walshGraphDensity]
  | edge e _ => exact (IsEmpty.false e).elim
  | ray j s =>
    cases x with
    | vertex v => simp only [walshGraphDensity]; split_ifs <;> rfl
    | edge e _ => exact (IsEmpty.false e).elim
    | ray i r => simp only [walshGraphDensity]; split_ifs <;> rfl

/-- `walshGraphDensity` vanishes when the target point is a vertex. -/
@[simp, grind =] lemma walshGraphDensity_vertex_right (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (t : ℝ) (x : G.Point) (v : V) :
    walshGraphDensity G p t x (.vertex v) = 0 := by simp [walshGraphDensity]

/-- Evaluation of `walshGraphDensity` on ray coordinates sharing the same incident vertex
($r \ge 0$, $s > 0$). -/
lemma walshGraphDensity_rayMap_of_pos_of_rayOrigin_eq (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (t : ℝ) {i j : ι} (hij : G.rayOrigin i = G.rayOrigin j) {r : ℝ} (hr : 0 ≤ r)
    {s : ℝ} (hs : 0 < s) :
    walshGraphDensity G p t (G.rayMap i r) (G.rayMap j s) = walshSpiderDensity p t i r j s := by
  classical
  rw [G.rayMap_of_pos j hs]; rcases eq_or_lt_of_le hr with rfl | h
  · rw [G.rayMap_zero]; simp [walshGraphDensity, hij]
  · rw [G.rayMap_of_pos i h]; simp [walshGraphDensity, hij]

/-- `walshGraphDensity` vanishes between rays with distinct incident vertices ($r \ge 0$,
$s > 0$). -/
lemma walshGraphDensity_rayMap_of_rayOrigin_ne (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (t : ℝ) {i j : ι} (hij : G.rayOrigin i ≠ G.rayOrigin j) {r : ℝ} (hr : 0 ≤ r)
    {s : ℝ} (hs : 0 < s) :
    walshGraphDensity G p t (G.rayMap i r) (G.rayMap j s) = 0 := by
  classical
  rw [G.rayMap_of_pos j hs]; rcases eq_or_lt_of_le hr with rfl | h
  · rw [G.rayMap_zero]; simp [walshGraphDensity, hij]
  · rw [G.rayMap_of_pos i h]; simp [walshGraphDensity, hij]

/-- Evaluation of `walshGraphDensity` on ray coordinates with $r \ge 0$ and $s > 0$ on a
single-vertex star metric graph. -/
@[simp, grind =] lemma walshGraphDensity_rayMap_of_pos [Unique V] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (t : ℝ) (i : ι) {r : ℝ} (hr : 0 ≤ r) (j : ι) {s : ℝ} (hs : 0 < s) :
    walshGraphDensity G p t (G.rayMap i r) (G.rayMap j s) = walshSpiderDensity p t i r j s :=
  walshGraphDensity_rayMap_of_pos_of_rayOrigin_eq G p t (Subsingleton.elim _ _) hr hs

/-- Evaluation of `walshGraphDensity` from a vertex to an open-ray point ($s > 0$) on a
single-vertex star metric graph. -/
lemma walshGraphDensity_vertex_left_rayMap_of_pos [Unique V] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (t : ℝ) (v : V) (j : ι) {s : ℝ} (hs : 0 < s) :
    walshGraphDensity G p t (.vertex v) (G.rayMap j s) = 2 * p j * heatKernel1D t s := by
  classical
  rw [G.rayMap_of_pos j hs]
  simp [walshGraphDensity, Subsingleton.elim v (G.rayOrigin j)]

/-- Walsh spider operator semigroup $(Q_t^{(p)} f)(x)$ on `G.Point` for a ray-only metric
multigraph. -/
noncomputable def walshSpiderSemigroup [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (t : ℝ) (f : G.Point → ℝ) (x : G.Point) : ℝ :=
  if 0 < t then
    ∑ j : ι, ∫ s in Ioi (0 : ℝ), walshGraphDensity G p t x (G.rayMap j s) * f (G.rayMap j s)
  else f x

/-- Definitional unfolding of `walshSpiderSemigroup`. -/
lemma walshSpiderSemigroup_def [Fintype ι] (G : MetricGraph V BEdge ι) (p : ι → ℝ)
    (t : ℝ) (f : G.Point → ℝ) (x : G.Point) : walshSpiderSemigroup G p t f x = if 0 < t then
      ∑ j : ι, ∫ s in Ioi (0 : ℝ), walshGraphDensity G p t x (G.rayMap j s) * f (G.rayMap j s)
    else f x := by rfl

/-- For nonpositive time $t \le 0$, `walshSpiderSemigroup` acts as the identity. -/
@[simp, grind =] lemma walshSpiderSemigroup_of_nonpos [Fintype ι]
    (G : MetricGraph V BEdge ι) (p : ι → ℝ) {t : ℝ} (ht : t ≤ 0) (f : G.Point → ℝ)
    (x : G.Point) : walshSpiderSemigroup G p t f x = f x := by
  simp [walshSpiderSemigroup, not_lt.mpr ht]

/-- At $t = 0$, `walshSpiderSemigroup` acts as the identity. -/
@[grind =] lemma walshSpiderSemigroup_zero [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) (f : G.Point → ℝ) (x : G.Point) :
    walshSpiderSemigroup G p 0 f x = f x := walshSpiderSemigroup_of_nonpos G p le_rfl f x

/-- Coordinate integral representation of `walshSpiderSemigroup` along ray `i` ($t > 0$,
$r \ge 0$) on a single-vertex star metric graph. -/
lemma walshSpiderSemigroup_rayMap_of_pos [Unique V] [Fintype ι] (G : MetricGraph V BEdge ι)
    (p : ι → ℝ) {t : ℝ} (ht : 0 < t) (f : G.Point → ℝ) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    walshSpiderSemigroup G p t f (G.rayMap i r) =
      ∑ j : ι, ∫ s in Ioi (0 : ℝ), walshSpiderDensity p t i r j s * f (G.rayMap j s) := by
  simp only [walshSpiderSemigroup, ht, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
    rw [walshGraphDensity_rayMap_of_pos G p t i hr j hs]

end StarGraph

/-- Pointwise nonnegativity of `walshSpiderDensity` for nonnegative weights $p$ and $r, s \ge 0$. -/
theorem walshSpiderDensity_nonneg {ι : Type*} {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (t : ℝ)
    (i : ι) {r : ℝ} (hr : 0 ≤ r) (j : ι) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ walshSpiderDensity p t i r j s := by
  classical rw [walshSpiderDensity_def]
  refine add_nonneg ?_ (mul_nonneg (mul_nonneg zero_le_two (hp j)) (heatKernel1D_nonneg t _))
  split_ifs; · exact dirichletHalfLineKernel_nonneg t hr hs
  · exact le_rfl

/-- Pointwise nonnegativity of `walshGraphDensity` on any ray-only metric multigraph. -/
theorem walshGraphDensity_nonneg {V BEdge ι : Type*} [IsEmpty BEdge]
    (G : MetricGraph V BEdge ι) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (t : ℝ) (x y : G.Point) :
    0 ≤ walshGraphDensity G p t x y := by
  classical rw [walshGraphDensity_def]; cases y with
  | vertex _ => exact le_rfl | edge e _ => exact (IsEmpty.false e).elim
  | ray j s => cases x with
    | vertex v =>
      dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg zero_le_two (hp j)) (heatKernel1D_nonneg t s.val)
      · exact le_rfl
    | edge e _ => exact (IsEmpty.false e).elim
    | ray i r =>
      dsimp only; split_ifs
      · exact walshSpiderDensity_nonneg hp t i r.property.le j s.property.le
      · exact le_rfl

/-- Pointwise nonnegativity of `skewHeatKernel` when $\beta \in [-1, 1]$. -/
theorem skewHeatKernel_nonneg {β : ℝ} (hβ : β ∈ Icc (-1) 1) (t x y : ℝ) :
    0 ≤ skewHeatKernel β t x y := by
  rw [skewHeatKernel_eq_bool_walshSpiderDensity]
  exact walshSpiderDensity_nonneg (fun b ↦ by cases b <;> simp <;> linarith [hβ.1, hβ.2])
    t _ (abs_nonneg x) _ (abs_nonneg y)

/-- Strict positivity of `skewHeatKernel` when $|\beta| < 1$ and $t > 0$. -/
theorem skewHeatKernel_pos {β t : ℝ} (hβ : |β| < 1) (ht : 0 < t) (x y : ℝ) :
    0 < skewHeatKernel β t x y := by
  rcases abs_lt.mp hβ with ⟨h1, h2⟩
  rw [skewHeatKernel_eq_bool_walshSpiderDensity]; classical rw [walshSpiderDensity_def]
  refine add_pos_of_nonneg_of_pos ?_
    (mul_pos (mul_pos two_pos (by cases decide (0 ≤ y) <;> simp <;> linarith))
      (heatKernel1D_pos ht _))
  split_ifs; · exact dirichletHalfLineKernel_nonneg t (abs_nonneg x) (abs_nonneg y)
  · exact le_rfl

/-- Half-line Gaussian integral $\int_0^{+\infty} \phi_t(r + u)\,du =
\frac{1}{2}\,\mathrm{erfc}(r / \sqrt{2t})$ for $t > 0$. -/
theorem integral_Ioi_heatKernel1D_add {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ∫ u in Ioi (0 : ℝ), heatKernel1D t (r + u) = erfc (r / √(2 * t)) / 2 := by
  set c := √(2 * t); let F : ℝ → ℝ := fun u ↦ -erfc ((r + u) / c) / 2
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (heatKernel1D t (r + u)) u := fun u _ ↦ by
    have ha : HasDerivAt (fun w ↦ (r + w) / c) (1 / c) u := by
      simpa using ((hasDerivAt_id u).const_add r).div_const c
    refine (((TauCeti.Real.hasDerivAt_erfc ((r + u) / c)).comp u ha).neg.div_const 2).congr_deriv ?_
    rw [heatKernel1D_of_pos ht, div_pow, sq_sqrt (by positivity : 0 ≤ 2 * t),
      show 2 * π * t = π * (2 * t) by ring, sqrt_mul pi_pos.le, ← show c = √(2 * t) from rfl]
    field_simp
  have hlim : Tendsto F atTop (𝓝 0) := by
    have ha : Tendsto (fun u : ℝ ↦ (r + u) / c) atTop atTop :=
      (tendsto_const_nhds.add_atTop tendsto_id).atTop_div_const (by positivity)
    simpa [F] using ((TauCeti.Real.tendsto_erfc_atTop.comp ha).neg).div_const 2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun u _ ↦ heatKernel1D_nonneg t _) hlim]
  dsimp only [F]; rw [add_zero]; ring

/-- Half-line Gaussian integral $\int_0^{+\infty} \phi_t(r - u)\,du =
\frac{1}{2}(1 + \mathrm{erf}(r / \sqrt{2t}))$ for $t > 0$. -/
theorem integral_Ioi_heatKernel1D_sub {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ∫ u in Ioi (0 : ℝ), heatKernel1D t (r - u) = (1 + erf (r / √(2 * t))) / 2 := by
  simp_rw [show ∀ u : ℝ, heatKernel1D t (r - u) = heatKernel1D t (-r + u) from fun u ↦ by
    rw [← heatKernel1D_neg, show -(r - u) = -r + u by ring]]
  rw [integral_Ioi_heatKernel1D_add ht (-r), neg_div, TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]
  ring

/-- Half-line Dirichlet Gaussian integral $\int_0^{+\infty} p_t^{\mathrm{D}}(r, u)\,du =
\mathrm{erf}(r / \sqrt{2t})$ for $t > 0$. -/
theorem integral_Ioi_dirichletHalfLineKernel {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ∫ u in Ioi (0 : ℝ), dirichletHalfLineKernel t r u = erf (r / √(2 * t)) := by
  simp_rw [dirichletHalfLineKernel_def]
  rw [integral_sub (((integrable_heatKernel1D t).comp_sub_left r).integrableOn)
    (((integrable_heatKernel1D t).comp_add_left r).integrableOn),
    integral_Ioi_heatKernel1D_sub ht r, integral_Ioi_heatKernel1D_add ht r, TauCeti.Real.erfc_def]
  ring

/-- Half-line mass conservation $\int_0^{+\infty} p_t^{\mathrm{N}}(r, u)\,du = 1$ ($t > 0$). -/
@[simp, grind =] theorem integral_Ioi_neumannHalfLineKernel {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ∫ u in Ioi (0 : ℝ), neumannHalfLineKernel t r u = 1 := by
  simp_rw [neumannHalfLineKernel_def]
  rw [integral_add (((integrable_heatKernel1D t).comp_sub_left r).integrableOn)
    (((integrable_heatKernel1D t).comp_add_left r).integrableOn),
    integral_Ioi_heatKernel1D_sub ht r, integral_Ioi_heatKernel1D_add ht r, TauCeti.Real.erfc_def]
  ring

/-- Exact $\mathrm{erf}$/$\mathrm{erfc}$ ray occupation probability for Walsh spider Brownian
motion at time $t > 0$. -/
theorem integral_Ioi_walshSpiderDensity {ι : Type*} (p : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (i : ι) (r : ℝ) (j : ι) : ∫ u in Ioi (0 : ℝ), walshSpiderDensity p t i r j u =
      (by classical exact if i = j then erf (r / √(2 * t)) else 0) + p j * erfc (r / √(2 * t)) := by
  classical
  have hd : IntegrableOn (fun u ↦ if i = j then dirichletHalfLineKernel t r u else 0) (Ioi 0) := by
    split_ifs
    · exact (((integrable_heatKernel1D t).comp_sub_left r).sub
        ((integrable_heatKernel1D t).comp_add_left r)).integrableOn
    · exact integrableOn_zero
  simp_rw [walshSpiderDensity_def]
  rw [integral_add hd (((integrable_heatKernel1D t).comp_add_left r |>.const_mul _).integrableOn),
    integral_const_mul, integral_Ioi_heatKernel1D_add ht r]; congr 1
  · split_ifs; · exact integral_Ioi_dirichletHalfLineKernel ht r
    · simp
  · ring

/-- At the junction $r = 0$, the probability of occupying ray $j$ at time $t > 0$ equals $p_j$. -/
theorem integral_Ioi_walshSpiderDensity_zero {ι : Type*} (p : ι → ℝ) {t : ℝ}
    (ht : 0 < t) (i j : ι) : ∫ u in Ioi (0 : ℝ), walshSpiderDensity p t i 0 j u = p j := by
  rw [integral_Ioi_walshSpiderDensity p ht i 0 j]; classical simp

/-- As $r \to +\infty$ along ray $i$, the ray-$j$ occupation probability converges to
$\delta_{i, j}$. -/
theorem tendsto_integral_Ioi_walshSpiderDensity_atTop {ι : Type*} [DecidableEq ι]
    (p : ι → ℝ) {t : ℝ} (ht : 0 < t) (i j : ι) :
    Tendsto (fun r ↦ ∫ u in Ioi (0 : ℝ), walshSpiderDensity p t i r j u)
      atTop (𝓝 (if i = j then 1 else 0)) := by
  have harg : Tendsto (fun r : ℝ ↦ r / √(2 * t)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have herfc := (TauCeti.Real.tendsto_erfc_atTop.comp harg).const_mul (p j); rw [mul_zero] at herfc
  have hsum : Tendsto (fun r ↦ (if i = j then erf (r / √(2 * t)) else 0) +
      p j * erfc (r / √(2 * t))) atTop (𝓝 ((if i = j then 1 else 0) + 0)) := by
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
    · exact (TauCeti.Real.tendsto_erf_atTop.comp harg).add herfc
    · exact tendsto_const_nhds.add herfc
  rw [add_zero] at hsum
  exact hsum.congr fun r ↦ by
    rw [integral_Ioi_walshSpiderDensity p ht i r j]; congr 1; split_ifs <;> rfl

/-- Total mass conservation $\sum_{j \in \iota} \int_0^{+\infty} q_t^{(p)}(x, \iota_j(u))\,du = 1$
when $\sum_{j \in \iota} p_j = 1$ and $t > 0$. -/
theorem sum_integral_Ioi_walshGraphDensity {V BEdge ι : Type*} [Unique V] [IsEmpty BEdge]
    [Fintype ι] (G : MetricGraph V BEdge ι) {p : ι → ℝ} (hp_sum : ∑ j : ι, p j = 1)
    {t : ℝ} (ht : 0 < t) (x : G.Point) :
    ∑ j : ι, ∫ u in Ioi (0 : ℝ), walshGraphDensity G p t x (G.rayMap j u) = 1 := by
  classical
  have hray : ∀ (i : ι) {r : ℝ}, 0 ≤ r →
      ∑ j : ι, ∫ u in Ioi (0 : ℝ), walshGraphDensity G p t (G.rayMap i r) (G.rayMap j u) = 1 :=
    fun i {r} hr ↦ by
      simp_rw [show ∀ j : ι,
          ∫ u in Ioi (0 : ℝ), walshGraphDensity G p t (G.rayMap i r) (G.rayMap j u) =
            (if i = j then erf (r / √(2 * t)) else 0) + p j * erfc (r / √(2 * t)) from fun j ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
          walshGraphDensity_rayMap_of_pos G p t i hr j hu,
          integral_Ioi_walshSpiderDensity p ht i r j]]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul, hp_sum, one_mul, TauCeti.Real.erfc_def]; ring
  cases x with
  | vertex v =>
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      rw [show MetricGraph.Point.vertex v = G.rayMap i₀ 0 by
        rw [G.rayMap_zero, Unique.eq_default v, Unique.eq_default (G.rayOrigin i₀)]]
      exact hray i₀ le_rfl
    · rw [not_nonempty_iff] at hι; simp at hp_sum
  | edge e _ => exact (IsEmpty.false e).elim
  | ray i r => rw [← G.rayMap_coe_Ioi i r]; exact hray i r.property.le

/-- Total Lebesgue mass conservation $\int_{\mathbb{R}} p_t^{(\beta)}(x, y)\,dy = 1$ ($t > 0$). -/
@[simp, grind =] theorem integral_skewHeatKernel {t : ℝ} (ht : 0 < t) (β x : ℝ) :
    ∫ y, skewHeatKernel β t x y = 1 := by
  let p : Bool → ℝ := fun b ↦ if b then (1 + β) / 2 else (1 - β) / 2
  rw [← integral_add_compl measurableSet_Ioi (integrable_skewHeatKernel_right β t x), compl_Ioi,
    ← integral_comp_neg_Ioi 0 (skewHeatKernel β t x), neg_zero,
    setIntegral_congr_fun measurableSet_Ioi (f := skewHeatKernel β t x) (g := fun y ↦
      walshSpiderDensity p t (decide (0 ≤ x)) |x| true y) (fun y (hy : 0 < y) ↦ by
        rw [skewHeatKernel_eq_bool_walshSpiderDensity β t x y, decide_eq_true hy.le,
          abs_of_pos hy]),
    setIntegral_congr_fun measurableSet_Ioi (f := fun y ↦ skewHeatKernel β t x (-y)) (g := fun y ↦
      walshSpiderDensity p t (decide (0 ≤ x)) |x| false y) (fun y (hy : 0 < y) ↦ by
        have hny := neg_neg_of_pos hy; dsimp only
        rw [skewHeatKernel_eq_bool_walshSpiderDensity β t x (-y),
          decide_eq_false (not_le.mpr hny), abs_of_neg hny,
          neg_neg]),
    integral_Ioi_walshSpiderDensity p ht _ _ true, integral_Ioi_walshSpiderDensity p ht _ _ false]
  dsimp only [p]; cases decide (0 ≤ x) <;> simp [TauCeti.Real.erfc_def] <;> ring

/-- The flipped skew Brownian density is a Markov transition density ($\beta \in [-1, 1]$,
$t > 0$). -/
theorem isMarkovTransitionDensity_flip_skewHeatKernel {β t : ℝ} (hβ : β ∈ Icc (-1) 1)
    (ht : 0 < t) : IsMarkovTransitionDensity volume (fun y x ↦ skewHeatKernel β t x y) :=
  ⟨(measurable_uncurry_skewHeatKernel β t).comp measurable_swap,
   fun y x ↦ skewHeatKernel_nonneg hβ t x y, integrable_skewHeatKernel_right β t,
   integral_skewHeatKernel ht β⟩

/-- For every $\beta \in [-1, 1]$ and $t \ge 0$, `skewBrownianKernel β t` is a Markov kernel. -/
theorem isMarkovKernel_skewBrownianKernel {β : ℝ} (hβ : β ∈ Icc (-1) 1) (t : ℝ≥0) :
    IsMarkovKernel (skewBrownianKernel β t) := by
  by_cases ht : t = 0
  · rw [ht, skewBrownianKernel_zero]; infer_instance
  · have hK := isMarkovTransitionDensity_flip_skewHeatKernel hβ
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
    rw [show skewBrownianKernel β t =
      IsMarkovTransitionDensity.toKernel volume (fun y x ↦ skewHeatKernel β t x y) by
      ext x s; rw [skewBrownianKernel_apply_of_pos β ht x, hK.toKernel_apply x]]
    exact hK.isMarkovKernel_toKernel

/-- Radial folding projection: on any single-vertex star metric graph `G` with
$\sum_{j \in \iota} p_j = 1$, applying `walshSpiderSemigroup` to `g ∘ G.starRadial` recovers the
Neumann half-line semigroup. -/
theorem walshSpiderSemigroup_comp_starRadial {V BEdge ι : Type*} [Unique V] [IsEmpty BEdge]
    [Fintype ι] (G : MetricGraph V BEdge ι) {p : ι → ℝ} (hp_sum : ∑ j : ι, p j = 1)
    {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ} (i : ι) {r : ℝ} (hr : 0 ≤ r)
    (hg_sub : IntegrableOn (fun u ↦ heatKernel1D t (r - u) * g u) (Ioi 0))
    (hg_add : IntegrableOn (fun u ↦ heatKernel1D t (r + u) * g u) (Ioi 0)) :
    walshSpiderSemigroup G p t (g ∘ G.starRadial) (G.rayMap i r) =
      ∫ u in Ioi (0 : ℝ), neumannHalfLineKernel t r u * g u := by
  classical
  rw [walshSpiderSemigroup_rayMap_of_pos G p ht _ i hr]
  have hd_int : IntegrableOn (fun u ↦ dirichletHalfLineKernel t r u * g u) (Ioi 0) :=
    (hg_sub.sub hg_add).congr_fun
      (fun u _ ↦ by simp [dirichletHalfLineKernel_def, sub_mul]) measurableSet_Ioi
  have hterm : ∀ j : ι,
      ∫ u in Ioi (0 : ℝ), walshSpiderDensity p t i r j u * (g ∘ G.starRadial) (G.rayMap j u) =
        (if i = j then ∫ u in Ioi (0 : ℝ), dirichletHalfLineKernel t r u * g u else 0) +
          p j * (2 * ∫ u in Ioi (0 : ℝ), heatKernel1D t (r + u) * g u) := fun j ↦ by
    have hd_j : IntegrableOn
        (fun u ↦ if i = j then dirichletHalfLineKernel t r u * g u else 0) (Ioi 0) := by
      by_cases h : i = j <;> simp only [h, ↓reduceIte]; · exact hd_int
      · exact integrableOn_zero
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u ↦
        (if i = j then dirichletHalfLineKernel t r u * g u else 0) +
          (2 * p j) * (heatKernel1D t (r + u) * g u)) (fun u (hu : 0 < u) ↦ by
          dsimp only [Function.comp_apply]
          rw [G.starRadial_rayMap j hu.le, walshSpiderDensity_def]; split_ifs <;> ring),
      integral_add hd_j (hg_add.const_mul (2 * p j)), integral_const_mul]
    congr 1; · (split_ifs <;> simp)
    · ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul, hp_sum, one_mul]
  rw [← integral_const_mul, ← integral_add hd_int (hg_add.const_mul 2)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    change dirichletHalfLineKernel t r u * g u + 2 * (heatKernel1D t (r + u) * g u) = _
    rw [← dirichletHalfLineKernel_add_two_mul_heatKernel1D t r u]; ring

/-- Speed weight $m_\beta(y) = 1 + \beta$ for $y \ge 0$ and $1 - \beta$ for $y < 0$. -/
noncomputable def skewSpeedWeight (β y : ℝ) : ℝ := if 0 ≤ y then 1 + β else 1 - β

/-- Definitional unfolding of `skewSpeedWeight`. -/
lemma skewSpeedWeight_def (β y : ℝ) :
    skewSpeedWeight β y = if 0 ≤ y then 1 + β else 1 - β := by rfl

/-- On $y \ge 0$, `skewSpeedWeight β y` equals $1 + \beta$. -/
@[simp, grind =] lemma skewSpeedWeight_of_nonneg (β : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    skewSpeedWeight β y = 1 + β := by simp [skewSpeedWeight, hy]

/-- On $y < 0$, `skewSpeedWeight β y` equals $1 - \beta$. -/
@[simp, grind =] lemma skewSpeedWeight_of_neg (β : ℝ) {y : ℝ} (hy : y < 0) :
    skewSpeedWeight β y = 1 - β := by simp [skewSpeedWeight, not_le.mpr hy]

/-- Detailed-balance symmetry of `walshSpiderDensity` with respect to the ray weights $p$. -/
theorem walshSpiderDensity_detailed_balance {ι : Type*} (p : ι → ℝ) (t : ℝ)
    (i : ι) (r : ℝ) (j : ι) (u : ℝ) :
    p i * walshSpiderDensity p t i r j u = p j * walshSpiderDensity p t j u i r := by
  classical by_cases hij : i = j
  · subst hij
    rw [walshSpiderDensity_same, walshSpiderDensity_same, heatKernel1D_sub_comm, add_comm r u]
  · rw [walshSpiderDensity_of_ne p t hij, walshSpiderDensity_of_ne p t (Ne.symm hij), add_comm r u]
    ring

/-- Point-carrier detailed-balance symmetry of `walshGraphDensity` along open rays ($r, u > 0$). -/
theorem walshGraphDensity_detailed_balance {V BEdge ι : Type*} [IsEmpty BEdge]
    (G : MetricGraph V BEdge ι) (p : ι → ℝ) (t : ℝ)
    (i : ι) {r : ℝ} (hr : 0 < r) (j : ι) {u : ℝ} (hu : 0 < u) :
    p i * walshGraphDensity G p t (G.rayMap i r) (G.rayMap j u) =
      p j * walshGraphDensity G p t (G.rayMap j u) (G.rayMap i r) := by
  classical by_cases hij : G.rayOrigin i = G.rayOrigin j
  · rw [walshGraphDensity_rayMap_of_pos_of_rayOrigin_eq G p t hij hr.le hu,
      walshGraphDensity_rayMap_of_pos_of_rayOrigin_eq G p t hij.symm hu.le hr]
    exact walshSpiderDensity_detailed_balance p t i r j u
  · rw [walshGraphDensity_rayMap_of_rayOrigin_ne G p t hij hr.le hu,
      walshGraphDensity_rayMap_of_rayOrigin_ne G p t (Ne.symm hij) hu.le hr, mul_zero, mul_zero]

/-- Detailed-balance symmetry of `skewHeatKernel` with respect to `skewSpeedWeight`
($x, y \ne 0$). -/
theorem skewHeatKernel_detailed_balance (β t : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    skewSpeedWeight β x * skewHeatKernel β t x y =
      skewSpeedWeight β y * skewHeatKernel β t y x := by
  let p : Bool → ℝ := fun b ↦ if b then (1 + β) / 2 else (1 - β) / 2
  have hw : ∀ z ≠ 0, skewSpeedWeight β z = 2 * p (decide (0 ≤ z)) := fun z hz ↦ by
    rcases lt_or_gt_of_ne hz with h | h <;> simp [skewSpeedWeight, p, not_le.mpr, h, h.le] <;> ring
  rw [hw x hx, hw y hy, skewHeatKernel_eq_bool_walshSpiderDensity β t x y,
    skewHeatKernel_eq_bool_walshSpiderDensity β t y x,
    mul_assoc, mul_assoc, walshSpiderDensity_detailed_balance p t]

end PaperLib.ProbabilityTheory
