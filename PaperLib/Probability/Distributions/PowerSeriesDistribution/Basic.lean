module

public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Power Series Distributions: Probability Mass Functions, Generating Functions, and Moments

This module develops reusable infrastructure for univariate power series distributions on
$\mathbb{N}$. Given a nonnegative coefficient sequence $a : \mathbb{N} \to \mathbb{R}$ and a
parameter $y \ge 0$ such that $w(y) = \sum_{k=0}^\infty a_k y^k$ converges with $0 < w(y)$, the
associated power series probability mass function assigns mass $a_k y^k / w(y)$ to each
$k \in \mathbb{N}$ (defaulting to `PMF.pure 0` outside the valid parameter domain).

When $w$ admits a scalar power series representation `FormalMultilinearSeries.ofScalars ℝ a` on a
ball of radius $R > 0$ about $0$, termwise differentiation yields power series representations of
all weighted sums $\sum_{k=0}^\infty k^m a_k y^k$, closed-form probability-, moment-, and
cumulant-generating functions (`pgf`, `mgf`, `cgf`), raw moments of every order, the mean identity
$\mathbb{E}_y[X] = y w'(y) / w(y)$, and the variance identity
$\mathrm{Var}_y(X) = y \frac{d}{dy}\bigl(y w'(y) / w(y)\bigr)$. Under non-degeneracy
($\exists j \ne k,\, a_j > 0 \land a_k > 0$), the variance and mean derivative are strictly
positive and the mean function is strictly increasing on $\{u \in \mathbb{R} \mid 0 < u \land
\mathrm{ENNReal.ofReal}\,u < R\}$.

## Main declarations

- `PaperLib.ProbabilityTheory.powerSeriesSum`, `PaperLib.ProbabilityTheory.powerSeriesSum_def`,
  `PaperLib.ProbabilityTheory.powerSeriesSum_zero`,
  `PaperLib.ProbabilityTheory.powerSeriesSum_nonneg`,
  `PaperLib.ProbabilityTheory.powerSeriesSum_pos_of_exists_pos`,
  `PaperLib.ProbabilityTheory.powerSeriesSum_pos_of_pos_zero`: defining power series sum and basic
  evaluation, nonnegativity, and positivity properties.
- `PaperLib.ProbabilityTheory.powerSeriesPMF`, `PaperLib.ProbabilityTheory.powerSeriesPMF_apply`,
  `PaperLib.ProbabilityTheory.powerSeriesPMF_of_not`,
  `PaperLib.ProbabilityTheory.powerSeriesPMF_toReal_apply`,
  `PaperLib.ProbabilityTheory.powerSeriesPMF_zero`,
  `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure`,
  `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_scalarPowerSeriesMeasure`,
  `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure_singleton`,
  `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure_real_singleton`,
  `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure_zero`: normalized discrete PMF and
  probability measure on `ℕ` with point-mass evaluation formulas.
- `PaperLib.ProbabilityTheory.powerSeriesSum_eq_of_hasFPowerSeriesOnBall`,
  `PaperLib.ProbabilityTheory.summable_natCast_pow_mul_of_hasFPowerSeriesOnBall`,
  `PaperLib.ProbabilityTheory.hasFPowerSeriesOnBall_natCast_pow_mul`,
  `PaperLib.ProbabilityTheory.tsum_natCast_pow_mul_succ`: summability, analyticity on the ball of
  convergence, and termwise derivative recurrence for weighted moment series.
- `PaperLib.ProbabilityTheory.pgf_id_scalarPowerSeriesMeasure_eq`,
  `PaperLib.ProbabilityTheory.integrable_exp_mul_natCast_scalarPowerSeriesMeasure`,
  `PaperLib.ProbabilityTheory.zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure`,
  `PaperLib.ProbabilityTheory.mgf_natCast_scalarPowerSeriesMeasure_eq`,
  `PaperLib.ProbabilityTheory.cgf_natCast_scalarPowerSeriesMeasure_eq`: probability-, moment-, and
  cumulant-generating functions and interior exponential-integrability domain at $0$.
- `PaperLib.ProbabilityTheory.integrable_natCast_pow_scalarPowerSeriesMeasure`,
  `PaperLib.ProbabilityTheory.moment_natCast_scalarPowerSeriesMeasure_eq`,
  `PaperLib.ProbabilityTheory.integral_natCast_scalarPowerSeriesMeasure_eq`,
  `PaperLib.ProbabilityTheory.variance_natCast_scalarPowerSeriesMeasure_eq`,
  `PaperLib.ProbabilityTheory.variance_natCast_scalarPowerSeriesMeasure_pos`,
  `PaperLib.ProbabilityTheory.deriv_powerSeriesMean_pos`,
  `PaperLib.ProbabilityTheory.strictMonoOn_powerSeriesMean`: raw moments, mean, variance, strict
  positivity of variance and mean derivative, and strict monotonicity of the mean under
  non-degeneracy.
- `PaperLib.ProbabilityTheory.exists_degenerate_scalarPowerSeriesMeasure_sharpness`: sharpness
  witness for non-degeneracy.

## References

* Oleksandr Volkov, Nataliia Voinalovych, *On a power series distribution with mean
  parameterization*, arXiv:2511.00069 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Power series sums -/

section PowerSeriesSum

/-- The power series sum $\sum_{k=0}^\infty a_k y^k$ associated with a real sequence
$a : \mathbb{N} \to \mathbb{R}$ and parameter $y \in \mathbb{R}$. -/
@[expose] def powerSeriesSum (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, a k * y ^ k

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.powerSeriesSum`. -/
theorem powerSeriesSum_def (a : ℕ → ℝ) (y : ℝ) :
    powerSeriesSum a y = ∑' k : ℕ, a k * y ^ k :=
  rfl

/-- Evaluating `PaperLib.ProbabilityTheory.powerSeriesSum` at $y = 0$ recovers $a_0$. -/
@[simp, grind =]
theorem powerSeriesSum_zero (a : ℕ → ℝ) : powerSeriesSum a 0 = a 0 := by
  rw [powerSeriesSum_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-- If $a_k \ge 0$ for all $k \in \mathbb{N}$ and $y \ge 0$, then
`PaperLib.ProbabilityTheory.powerSeriesSum a y` is nonnegative. -/
theorem powerSeriesSum_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ powerSeriesSum a y :=
  tsum_nonneg fun k ↦ mul_nonneg (ha k) (pow_nonneg hy k)

/-- If $a_k \ge 0$ for all $k \in \mathbb{N}$, $y > 0$, the series $\sum_{k=0}^\infty a_k y^k$
is summable, and $a_k > 0$ for at least one $k$, then
`PaperLib.ProbabilityTheory.powerSeriesSum a y` is strictly positive. -/
theorem powerSeriesSum_pos_of_exists_pos {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy : 0 < y) (hsum : Summable fun k : ℕ ↦ a k * y ^ k) (hex : ∃ k, 0 < a k) :
    0 < powerSeriesSum a y := by
  obtain ⟨k, hk⟩ := hex
  exact hsum.tsum_pos (fun j ↦ mul_nonneg (ha j) (pow_nonneg hy.le j)) k
    (mul_pos hk (pow_pos hy k))

/-- If $a_k \ge 0$ for all $k \in \mathbb{N}$, $a_0 > 0$, $y \ge 0$, and the series
$\sum_{k=0}^\infty a_k y^k$ is summable, then `PaperLib.ProbabilityTheory.powerSeriesSum a y` is
strictly positive. -/
theorem powerSeriesSum_pos_of_pos_zero {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0)
    {y : ℝ} (hy : 0 ≤ y) (hsum : Summable fun k : ℕ ↦ a k * y ^ k) :
    0 < powerSeriesSum a y :=
  hsum.tsum_pos (fun j ↦ mul_nonneg (ha j) (pow_nonneg hy j)) 0 (by simpa using ha0)

end PowerSeriesSum

/-! ### Power series PMF and probability measure -/

section PowerSeriesMeasure

/-- The power series probability mass function on $\mathbb{N}$ with weight sequence
$a : \mathbb{N} \to \mathbb{R}$ and parameter $y \in \mathbb{R}$, assigning mass
$a_k y^k / \sum_{j=0}^\infty a_j y^j$ when $a \ge 0$, $y \ge 0$, the series is summable, and its
sum is strictly positive, and defaulting to `PMF.pure 0` outside this domain. -/
@[expose] def powerSeriesPMF (a : ℕ → ℝ) (y : ℝ) : PMF ℕ := by
  classical
  exact if h : (∀ k, 0 ≤ a k) ∧ 0 ≤ y ∧ Summable (fun k : ℕ ↦ a k * y ^ k) ∧
      0 < ∑' k : ℕ, a k * y ^ k then
    @id (PMF ℕ) ⟨fun k ↦ ENNReal.ofReal (a k * y ^ k / ∑' j : ℕ, a j * y ^ j), by
      have hnonneg : ∀ k : ℕ, 0 ≤ a k * y ^ k / ∑' j : ℕ, a j * y ^ j := fun k ↦
        div_nonneg (mul_nonneg (h.1 k) (pow_nonneg h.2.1 k)) h.2.2.2.le
      have hsum : Summable (fun k : ℕ ↦ a k * y ^ k / ∑' j : ℕ, a j * y ^ j) :=
        h.2.2.1.div_const _
      have htsum : (∑' k : ℕ, ENNReal.ofReal (a k * y ^ k / ∑' j : ℕ, a j * y ^ j)) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, tsum_div_const, div_self h.2.2.2.ne',
          ENNReal.ofReal_one]
      exact htsum ▸ CompleteLattice.summable.hasSum⟩
  else
    PMF.pure 0

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.powerSeriesPMF` in the valid parameter
domain. -/
theorem powerSeriesPMF_apply {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {y : ℝ} (hy : 0 ≤ y)
    (hsum : Summable fun k : ℕ ↦ a k * y ^ k) (hpos : 0 < powerSeriesSum a y) (k : ℕ) :
    powerSeriesPMF a y k = ENNReal.ofReal (a k * y ^ k / powerSeriesSum a y) := by
  have h : (∀ k, 0 ≤ a k) ∧ 0 ≤ y ∧ Summable (fun k : ℕ ↦ a k * y ^ k) ∧
      0 < ∑' k : ℕ, a k * y ^ k := ⟨ha, hy, hsum, hpos⟩
  rw [powerSeriesPMF, dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- Outside the valid parameter domain, `PaperLib.ProbabilityTheory.powerSeriesPMF` defaults to
`PMF.pure 0`. -/
theorem powerSeriesPMF_of_not {a : ℕ → ℝ} {y : ℝ}
    (h : ¬ ((∀ k, 0 ≤ a k) ∧ 0 ≤ y ∧ Summable (fun k : ℕ ↦ a k * y ^ k) ∧
      0 < ∑' k : ℕ, a k * y ^ k)) :
    powerSeriesPMF a y = PMF.pure 0 := by
  rw [powerSeriesPMF, dite_eq_right_of_eq_false (eq_false h)]

/-- Real-valued point-mass evaluation of `PaperLib.ProbabilityTheory.powerSeriesPMF` in the valid
parameter domain. -/
theorem powerSeriesPMF_toReal_apply {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {y : ℝ} (hy : 0 ≤ y)
    (hsum : Summable fun k : ℕ ↦ a k * y ^ k) (hpos : 0 < powerSeriesSum a y) (k : ℕ) :
    (powerSeriesPMF a y k).toReal = a k * y ^ k / powerSeriesSum a y := by
  rw [powerSeriesPMF_apply ha hy hsum hpos k,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (ha k) (pow_nonneg hy k)) hpos.le)]

/-- The power series probability measure on $\mathbb{N}$ induced by `powerSeriesPMF a y`. -/
@[expose] def scalarPowerSeriesMeasure (a : ℕ → ℝ) (y : ℝ) : Measure ℕ :=
  (powerSeriesPMF a y).toMeasure

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure`. -/
theorem scalarPowerSeriesMeasure_def (a : ℕ → ℝ) (y : ℝ) :
    scalarPowerSeriesMeasure a y = (powerSeriesPMF a y).toMeasure :=
  rfl

/-- Every `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure a y` is a probability measure. -/
scoped instance isProbabilityMeasure_scalarPowerSeriesMeasure (a : ℕ → ℝ) (y : ℝ) :
    IsProbabilityMeasure (scalarPowerSeriesMeasure a y) :=
  PMF.toMeasure.isProbabilityMeasure (powerSeriesPMF a y)

/-- Extended-nonnegative singleton mass of
`PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure` in the valid parameter domain. -/
theorem scalarPowerSeriesMeasure_singleton {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {y : ℝ} (hy : 0 ≤ y)
    (hsum : Summable fun k : ℕ ↦ a k * y ^ k) (hpos : 0 < powerSeriesSum a y) (k : ℕ) :
    scalarPowerSeriesMeasure a y {k} = ENNReal.ofReal (a k * y ^ k / powerSeriesSum a y) := by
  rw [scalarPowerSeriesMeasure_def,
    (powerSeriesPMF a y).toMeasure_apply_singleton k (measurableSet_singleton k),
    powerSeriesPMF_apply ha hy hsum hpos k]

/-- Real-valued singleton mass of `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure` in the
valid parameter domain. -/
theorem scalarPowerSeriesMeasure_real_singleton {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {y : ℝ}
    (hy : 0 ≤ y) (hsum : Summable fun k : ℕ ↦ a k * y ^ k) (hpos : 0 < powerSeriesSum a y)
    (k : ℕ) :
    (scalarPowerSeriesMeasure a y).real {k} = a k * y ^ k / powerSeriesSum a y := by
  rw [measureReal_def, scalarPowerSeriesMeasure_singleton ha hy hsum hpos k,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (ha k) (pow_nonneg hy k)) hpos.le)]

/-- Evaluating `PaperLib.ProbabilityTheory.powerSeriesPMF` at $y = 0$ always yields
`PMF.pure 0`. -/
@[simp]
theorem powerSeriesPMF_zero (a : ℕ → ℝ) : powerSeriesPMF a 0 = PMF.pure 0 := by
  by_cases h : (∀ k, 0 ≤ a k) ∧ 0 ≤ (0 : ℝ) ∧ Summable (fun k : ℕ ↦ a k * (0 : ℝ) ^ k) ∧
      0 < ∑' k : ℕ, a k * (0 : ℝ) ^ k
  · ext k
    rw [powerSeriesPMF_apply h.1 h.2.1 h.2.2.1 h.2.2.2 k, powerSeriesSum_zero]
    rcases eq_or_ne k 0 with rfl | hk
    · have ha0 : 0 < a 0 := by simpa [← powerSeriesSum_def] using h.2.2.2
      simp [div_self ha0.ne']
    · simp [hk]
  · exact powerSeriesPMF_of_not h

/-- Evaluating `PaperLib.ProbabilityTheory.scalarPowerSeriesMeasure` at $y = 0$ always yields
`Measure.dirac 0`. -/
@[simp]
theorem scalarPowerSeriesMeasure_zero (a : ℕ → ℝ) :
    scalarPowerSeriesMeasure a 0 = Measure.dirac 0 := by
  rw [scalarPowerSeriesMeasure_def, powerSeriesPMF_zero, PMF.toMeasure_pure]

end PowerSeriesMeasure

/-! ### Analytic series calculus -/

section AnalyticCalculus

open FormalMultilinearSeries (ofScalars ofScalarsSum ofScalars_apply_eq ofScalars_norm)

/-- Inside its ball of convergence about $0$, `powerSeriesSum a y` agrees with the analytic sum
$w(y)$. -/
theorem powerSeriesSum_eq_of_hasFPowerSeriesOnBall
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) {y : ℝ} (hy : ‖y‖ₑ < R) :
    powerSeriesSum a y = w y := by
  have hs := hw.hasSum (mem_eball_zero_iff.mpr hy)
  simp only [ofScalars_apply_eq, smul_eq_mul, zero_add] at hs
  exact hs.tsum_eq

/-- For every $m \in \mathbb{N}$ and every point $y$ inside the ball of convergence of $w$, both
$k \mapsto k^m a_k y^k$ and its norm series are summable. -/
theorem summable_natCast_pow_mul_of_hasFPowerSeriesOnBall
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) {y : ℝ} (hy : ‖y‖ₑ < R) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * a k * y ^ k) ∧
      Summable (fun k : ℕ ↦ ‖(k : ℝ) ^ m * a k * y ^ k‖) := by
  have hnorm : Summable (fun k : ℕ ↦ ‖(k : ℝ) ^ m * a k * y ^ k‖) := by
    obtain ⟨r, hyr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
    have hyr_real : ‖y‖ < (r : ℝ) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hyr
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hyr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := (norm_nonneg y).trans_lt hyr_real
    obtain ⟨C, -, hC⟩ := (ofScalars ℝ a).norm_mul_pow_le_of_lt_radius (hrR.trans_le hw.r_le)
    let q : ℝ := ‖y‖ / (r : ℝ)
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg y) hr_pos.le
    have hq1 : q < 1 := (div_lt_one hr_pos).mpr hyr_real
    have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
    have hgeom : Summable (fun k : ℕ ↦ C * ((k : ℝ) ^ m * q ^ k)) :=
      (summable_pow_mul_geometric_of_norm_lt_one m hq_norm).mul_left C
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    have hkC : ‖a k‖ * (r : ℝ) ^ k ≤ C := by simpa [ofScalars_norm] using hC k
    have hy_eq : ‖y‖ = q * (r : ℝ) := by
      dsimp [q]
      field_simp
    calc
      ‖(k : ℝ) ^ m * a k * y ^ k‖ = (k : ℝ) ^ m * ‖a k‖ * ‖y‖ ^ k := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      _ = (k : ℝ) ^ m * ‖a k‖ * (q * (r : ℝ)) ^ k := by rw [hy_eq]
      _ = (‖a k‖ * (r : ℝ) ^ k) * ((k : ℝ) ^ m * q ^ k) := by
        rw [mul_pow]
        ring
      _ ≤ C * ((k : ℝ) ^ m * q ^ k) :=
        mul_le_mul_of_nonneg_right hkC (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m)
          (pow_nonneg hq0 k))
  exact ⟨hnorm.of_norm, hnorm⟩

/-- For every $m \in \mathbb{N}$, the weighted power series
$y \mapsto \sum_{k=0}^\infty k^m a_k y^k$ admits the scalar formal power series
`FormalMultilinearSeries.ofScalars ℝ (fun k ↦ k^m * a k)` on the open ball of radius $R$ about
$0$. -/
theorem hasFPowerSeriesOnBall_natCast_pow_mul
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (m : ℕ) :
    HasFPowerSeriesOnBall (fun y ↦ ∑' k : ℕ, (k : ℝ) ^ m * a k * y ^ k)
      (ofScalars ℝ fun k ↦ (k : ℝ) ^ m * a k) 0 R := by
  let p := ofScalars ℝ fun k ↦ (k : ℝ) ^ m * a k
  have hp_radius : R ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_enorm : ‖(r : ℝ)‖ₑ < R := by
      simpa [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg r.coe_nonneg] using hr
    have hsum := (summable_natCast_pow_mul_of_hasFPowerSeriesOnBall hw hr_enorm m).2
    refine p.le_radius_of_summable_norm (hsum.congr fun k ↦ ?_)
    simp only [p, ofScalars_norm, norm_mul, norm_pow, Real.norm_of_nonneg r.coe_nonneg]
  have hfps := (p.hasFPowerSeriesOnBall (hw.r_pos.trans_le hp_radius)).mono hw.r_pos hp_radius
  refine hfps.congr fun {y} _ ↦ tsum_congr fun k ↦ ?_
  simp [p, mul_comm]

/-- Termwise derivative recurrence for the weighted moment series inside the ball of convergence:
$\sum_{k=0}^\infty k^{m+1} a_k y^k = y \frac{d}{dy}\left(\sum_{k=0}^\infty k^m a_k y^k\right)$. -/
theorem tsum_natCast_pow_mul_succ
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R)
    {y : ℝ} (hy : ‖y‖ₑ < R) (m : ℕ) :
    ∑' k : ℕ, (k : ℝ) ^ (m + 1) * a k * y ^ k =
      y * deriv (fun u ↦ ∑' k : ℕ, (k : ℝ) ^ m * a k * u ^ k) y := by
  have hm := hasFPowerSeriesOnBall_natCast_pow_mul hw m
  have hderiv := hm.iteratedDeriv_eq_tsum_descFactorial_mul_pow hy 1
  rw [iteratedDeriv_one] at hderiv
  rw [hderiv, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.descFactorial_one, Nat.add_sub_cancel, pow_succ]
    ring

end AnalyticCalculus

/-! ### Generating functions of power series distributions -/

section GeneratingFunctions

open FormalMultilinearSeries (ofScalars)

private lemma integrable_scalarPowerSeriesMeasure_iff {a : ℕ → ℝ} {y : ℝ} {f : ℕ → ℝ} :
    Integrable f (scalarPowerSeriesMeasure a y) ↔
      Summable (fun k : ℕ ↦ (scalarPowerSeriesMeasure a y).real {k} * ‖f k‖) := by
  refine ⟨summable_measureReal_mul_norm_of_integrable, fun hsum ↦ ?_⟩
  rw [← Measure.sum_smul_dirac (scalarPowerSeriesMeasure a y)]
  refine (integrable_sum_dirac_iff (fun k ↦ measure_ne_top _ {k})).mpr ?_
  simpa only [measureReal_def] using hsum

private lemma integral_scalarPowerSeriesMeasure_eq_tsum {a : ℕ → ℝ} {y : ℝ} {f : ℕ → ℝ}
    (hf : Integrable f (scalarPowerSeriesMeasure a y)) :
    ∫ k : ℕ, f k ∂(scalarPowerSeriesMeasure a y) =
      ∑' k : ℕ, (scalarPowerSeriesMeasure a y).real {k} * f k := by
  have h := integral_countable (μ := scalarPowerSeriesMeasure a y) hf
  simpa only [smul_eq_mul] using h

private lemma scalarPowerSeriesMeasure_real_singleton_of_hasFPowerSeriesOnBall
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y) (k : ℕ) :
    (scalarPowerSeriesMeasure a y).real {k} = a k * y ^ k / w y := by
  have hy_ball : ‖y‖ₑ < R := by simpa [Real.eNorm_of_nonneg hy0.le] using hyR
  have hw_eq : powerSeriesSum a y = w y := powerSeriesSum_eq_of_hasFPowerSeriesOnBall hw hy_ball
  have hsum : Summable (fun j : ℕ ↦ a j * y ^ j) := by
    simpa using (summable_natCast_pow_mul_of_hasFPowerSeriesOnBall hw hy_ball 0).1
  have hpos : 0 < powerSeriesSum a y := hw_eq.symm ▸ hwy
  rw [scalarPowerSeriesMeasure_real_singleton ha hy0.le hsum hpos k, hw_eq]

/-- The probability-generating function of `scalarPowerSeriesMeasure a y` evaluated at $z$ equals
$w(y z) / w(y)$ whenever $\|y z\| < R$. -/
theorem pgf_id_scalarPowerSeriesMeasure_eq
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y)
    {z : ℝ} (hyz : ‖y * z‖ₑ < R) :
    TauCeti.Probability.pgf id (scalarPowerSeriesMeasure a y) z = w (y * z) / w y := by
  have hsing : ∀ k : ℕ, (scalarPowerSeriesMeasure a y).real {k} = a k * y ^ k / w y :=
    scalarPowerSeriesMeasure_real_singleton_of_hasFPowerSeriesOnBall hw ha hy0 hyR hwy
  have hsum_norm : Summable (fun k : ℕ ↦ ‖a k * (y * z) ^ k‖) := by
    simpa using (summable_natCast_pow_mul_of_hasFPowerSeriesOnBall hw hyz 0).2
  have hint : Integrable (fun k : ℕ ↦ z ^ k) (scalarPowerSeriesMeasure a y) := by
    rw [integrable_scalarPowerSeriesMeasure_iff]
    refine (hsum_norm.mul_left (w y)⁻¹).congr fun k ↦ ?_
    rw [hsing k, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_mul,
      abs_of_nonneg (ha k), abs_of_nonneg hy0.le, mul_pow, abs_pow]
    ring
  rw [← (TauCeti.Probability.hasSum_pgf_of_integrable (scalarPowerSeriesMeasure a y) hint).tsum_eq]
  have hterm : (fun k : ℕ ↦ (scalarPowerSeriesMeasure a y).real {k} * z ^ k) =
      fun k : ℕ ↦ (a k * (y * z) ^ k) / w y := by
    ext k
    rw [hsing k, mul_pow]
    ring
  rw [hterm, tsum_div_const, ← powerSeriesSum_def,
    powerSeriesSum_eq_of_hasFPowerSeriesOnBall hw hyz]

/-- If $\mathrm{ENNReal.ofReal}(y e^z) < R$, then $k \mapsto e^{z k}$ is integrable with respect to
`scalarPowerSeriesMeasure a y`. -/
theorem integrable_exp_mul_natCast_scalarPowerSeriesMeasure
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y)
    {z : ℝ} (hyz : ENNReal.ofReal (y * Real.exp z) < R) :
    Integrable (fun k : ℕ ↦ Real.exp (z * (k : ℝ))) (scalarPowerSeriesMeasure a y) := by
  have hyz_ball : ‖y * Real.exp z‖ₑ < R := by
    simpa [Real.eNorm_of_nonneg (mul_pos hy0 (Real.exp_pos z)).le] using hyz
  have hsing : ∀ k : ℕ, (scalarPowerSeriesMeasure a y).real {k} = a k * y ^ k / w y :=
    scalarPowerSeriesMeasure_real_singleton_of_hasFPowerSeriesOnBall hw ha hy0 hyR hwy
  have hsum_norm : Summable (fun k : ℕ ↦ ‖a k * (y * Real.exp z) ^ k‖) := by
    simpa using (summable_natCast_pow_mul_of_hasFPowerSeriesOnBall hw hyz_ball 0).2
  rw [integrable_scalarPowerSeriesMeasure_iff]
  refine (hsum_norm.mul_left (w y)⁻¹).congr fun k ↦ ?_
  rw [hsing k, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm z (k : ℝ), exp_natCast_mul,
    norm_mul, norm_pow, Real.norm_of_nonneg (ha k),
    Real.norm_of_nonneg (mul_pos hy0 (Real.exp_pos z)).le, mul_pow]
  ring

/-- For $0 < y$ with $\mathrm{ENNReal.ofReal}\,y < R$ and $0 < w(y)$, $0$ lies in the open interior
of `integrableExpSet (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y)`. -/
theorem zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y) :
    (0 : ℝ) ∈ interior (integrableExpSet (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y)) := by
  let U : Set ℝ := {z : ℝ | ENNReal.ofReal (y * Real.exp z) < R}
  have hU_open : IsOpen U :=
    isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp (by fun_prop))
  have h0_mem : (0 : ℝ) ∈ U := by simpa [U] using hyR
  have hU_sub : U ⊆ integrableExpSet (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) :=
    fun z hz ↦ integrable_exp_mul_natCast_scalarPowerSeriesMeasure hw ha hy0 hyR hwy hz
  exact interior_maximal hU_sub hU_open h0_mem

/-- The moment-generating function of the real cast under `scalarPowerSeriesMeasure a y` at $z$
equals $w(y e^z) / w(y)$ whenever $\mathrm{ENNReal.ofReal}(y e^z) < R$. -/
theorem mgf_natCast_scalarPowerSeriesMeasure_eq
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y)
    {z : ℝ} (hyz : ENNReal.ofReal (y * Real.exp z) < R) :
    mgf (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) z = w (y * Real.exp z) / w y := by
  have hyz_ball : ‖y * Real.exp z‖ₑ < R := by
    simpa [Real.eNorm_of_nonneg (mul_pos hy0 (Real.exp_pos z)).le] using hyz
  have hpgf := TauCeti.Probability.pgf_exp id (scalarPowerSeriesMeasure a y) z
  simp only [id_eq] at hpgf
  rw [← hpgf]
  exact pgf_id_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy hyz_ball

/-- The cumulant-generating function of the real cast under `scalarPowerSeriesMeasure a y` at $z$
equals $\log(w(y e^z) / w(y))$ whenever $\mathrm{ENNReal.ofReal}(y e^z) < R$. -/
theorem cgf_natCast_scalarPowerSeriesMeasure_eq
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y)
    {z : ℝ} (hyz : ENNReal.ofReal (y * Real.exp z) < R) :
    cgf (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) z =
      Real.log (w (y * Real.exp z) / w y) := by
  rw [cgf, mgf_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy hyz]

end GeneratingFunctions

/-! ### Moments, mean, variance, and strict monotonicity -/

section MomentsAndVariance

open FormalMultilinearSeries (ofScalars)

/-- Every natural power $k \mapsto k^m$ is integrable with respect to
`scalarPowerSeriesMeasure a y` when $0 < y$, $\mathrm{ENNReal.ofReal}\,y < R$, and
$0 < w(y)$. -/
theorem integrable_natCast_pow_scalarPowerSeriesMeasure
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (scalarPowerSeriesMeasure a y) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure hw ha hy0 hyR hwy) m

/-- The $m$-th raw moment of the real cast under `scalarPowerSeriesMeasure a y` equals
$\bigl(\sum_{k=0}^\infty k^m a_k y^k\bigr) / w(y)$. -/
theorem moment_natCast_scalarPowerSeriesMeasure_eq
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y) (m : ℕ) :
    moment (Nat.cast : ℕ → ℝ) m (scalarPowerSeriesMeasure a y) =
      (∑' k : ℕ, (k : ℝ) ^ m * a k * y ^ k) / w y := by
  have hint := integrable_natCast_pow_scalarPowerSeriesMeasure hw ha hy0 hyR hwy m
  have hsing := scalarPowerSeriesMeasure_real_singleton_of_hasFPowerSeriesOnBall hw ha hy0 hyR hwy
  rw [moment_def]
  simp only [Pi.pow_apply]
  rw [integral_scalarPowerSeriesMeasure_eq_tsum hint]
  have hterm : (fun k : ℕ ↦ (scalarPowerSeriesMeasure a y).real {k} * (k : ℝ) ^ m) =
      fun k : ℕ ↦ ((k : ℝ) ^ m * a k * y ^ k) / w y := by
    ext k
    rw [hsing k]
    ring
  rw [hterm, tsum_div_const]

private lemma tsum_natCast_mul_eq_mul_deriv
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) {u : ℝ} (hu : ‖u‖ₑ < R) :
    ∑' k : ℕ, (k : ℝ) ^ 1 * a k * u ^ k = u * deriv w u := by
  have hev : (fun v : ℝ ↦ ∑' k : ℕ, (k : ℝ) ^ 0 * a k * v ^ k) =ᶠ[𝓝 u] w := by
    filter_upwards [Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hu)] with v hv
    have hv' : ‖v‖ₑ < R := mem_eball_zero_iff.mp hv
    simpa [powerSeriesSum_def] using powerSeriesSum_eq_of_hasFPowerSeriesOnBall hw hv'
  rw [tsum_natCast_pow_mul_succ hw hu 0, hev.deriv_eq]

/-- The mean of the real cast under `scalarPowerSeriesMeasure a y` equals $y w'(y) / w(y)$. -/
theorem integral_natCast_scalarPowerSeriesMeasure_eq
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y) :
    ∫ k : ℕ, (k : ℝ) ∂(scalarPowerSeriesMeasure a y) = y * deriv w y / w y := by
  have hy_ball : ‖y‖ₑ < R := by simpa [Real.eNorm_of_nonneg hy0.le] using hyR
  have hm1 := moment_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy 1
  rw [moment_one] at hm1
  rw [hm1, tsum_natCast_mul_eq_mul_deriv hw hy_ball]

/-- The variance of the real cast under `scalarPowerSeriesMeasure a y` equals
$y \frac{d}{dy}\bigl(y w'(y) / w(y)\bigr)$. -/
theorem variance_natCast_scalarPowerSeriesMeasure_eq
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) (hwy : 0 < w y) :
    variance (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) =
      y * deriv (fun u ↦ u * deriv w u / w u) y := by
  have hy_ball : ‖y‖ₑ < R := by simpa [Real.eNorm_of_nonneg hy0.le] using hyR
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a y) :=
    memLp_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure hw ha hy0 hyR hwy) 2
  have hvar : variance (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) =
      moment (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a y) -
        (∫ k : ℕ, (k : ℝ) ∂(scalarPowerSeriesMeasure a y)) ^ 2 := by
    rw [variance_eq_sub hmem, moment_def]
  let S₁ : ℝ → ℝ := fun u ↦ ∑' k : ℕ, (k : ℝ) ^ 1 * a k * u ^ k
  have hS₁_eq : (fun u ↦ u * deriv w u / w u) =ᶠ[𝓝 y] fun u ↦ S₁ u / w u := by
    filter_upwards [Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hy_ball)] with u hu
    rw [← tsum_natCast_mul_eq_mul_deriv hw (mem_eball_zero_iff.mp hu)]
  have hS₁_diff : DifferentiableAt ℝ S₁ y :=
    ((hasFPowerSeriesOnBall_natCast_pow_mul hw 1).analyticOnNhd y
      (mem_eball_zero_iff.mpr hy_ball)).differentiableAt
  have hw_diff : DifferentiableAt ℝ w y :=
    (hw.analyticOnNhd y (mem_eball_zero_iff.mpr hy_ball)).differentiableAt
  have hderiv : deriv (fun u ↦ u * deriv w u / w u) y =
      (deriv S₁ y * w y - S₁ y * deriv w y) / w y ^ 2 := by
    rw [hS₁_eq.deriv_eq]
    exact deriv_div hS₁_diff hw_diff hwy.ne'
  have hS₁_y : S₁ y = y * deriv w y := tsum_natCast_mul_eq_mul_deriv hw hy_ball
  have hm2 : moment (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a y) = y * deriv S₁ y / w y := by
    rw [moment_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy 2,
      tsum_natCast_pow_mul_succ hw hy_ball 1]
  rw [hvar, hm2, integral_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy, hderiv, hS₁_y]
  have hwy0 : w y ≠ 0 := hwy.ne'
  field_simp

private lemma w_pos_of_exists_pos
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hex : ∃ k, 0 < a k) {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) :
    0 < w y := by
  have hy_ball : ‖y‖ₑ < R := by simpa [Real.eNorm_of_nonneg hy0.le] using hyR
  have hsum : Summable (fun k : ℕ ↦ a k * y ^ k) := by
    simpa using (summable_natCast_pow_mul_of_hasFPowerSeriesOnBall hw hy_ball 0).1
  rw [← powerSeriesSum_eq_of_hasFPowerSeriesOnBall hw hy_ball]
  exact powerSeriesSum_pos_of_exists_pos ha hy0 hsum hex

/-- Under non-degeneracy ($\exists j \ne k,\, a_j > 0 \land a_k > 0$), the variance of
`scalarPowerSeriesMeasure a y` is strictly positive whenever $0 < y$ and
$\mathrm{ENNReal.ofReal}\,y < R$. -/
theorem variance_natCast_scalarPowerSeriesMeasure_pos
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) :
    0 < variance (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) := by
  obtain ⟨j, k, hjk, haj, hak⟩ := hnd
  have hwy : 0 < w y := w_pos_of_exists_pos hw ha ⟨j, haj⟩ hy0 hyR
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (scalarPowerSeriesMeasure a y) :=
    memLp_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_scalarPowerSeriesMeasure hw ha hy0 hyR hwy) 2
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 ↦ ?_
  have hae : ∀ᵐ n : ℕ ∂(scalarPowerSeriesMeasure a y),
      (n : ℝ) = ∫ i : ℕ, (i : ℝ) ∂(scalarPowerSeriesMeasure a y) :=
    ae_eq_integral_of_variance_eq_zero hmem h0.symm
  have hsing_ne_zero : ∀ n : ℕ, 0 < a n → scalarPowerSeriesMeasure a y {n} ≠ 0 := by
    intro n han hzero
    have hreal : (scalarPowerSeriesMeasure a y).real {n} = 0 := by simp [measureReal_def, hzero]
    rw [scalarPowerSeriesMeasure_real_singleton_of_hasFPowerSeriesOnBall
      hw ha hy0 hyR hwy n] at hreal
    exact (div_pos (mul_pos han (pow_pos hy0 n)) hwy).ne' hreal
  have hpoint : ∀ n : ℕ, scalarPowerSeriesMeasure a y {n} ≠ 0 →
      (n : ℝ) = ∫ i : ℕ, (i : ℝ) ∂(scalarPowerSeriesMeasure a y) := by
    intro n hn
    by_contra hne
    apply hn
    rw [ae_iff] at hae
    exact measure_mono_null (fun x (hx : x = n) ↦ hx ▸ hne) hae
  have hj_eq := hpoint j (hsing_ne_zero j haj)
  have hk_eq := hpoint k (hsing_ne_zero k hak)
  exact hjk (Nat.cast_injective (hj_eq.trans hk_eq.symm))

/-- Under non-degeneracy, the derivative of the mean function $u \mapsto u w'(u) / w(u)$ is
strictly positive at every $y > 0$ with $\mathrm{ENNReal.ofReal}\,y < R$. -/
theorem deriv_powerSeriesMean_pos
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k)
    {y : ℝ} (hy0 : 0 < y) (hyR : ENNReal.ofReal y < R) :
    0 < deriv (fun u ↦ u * deriv w u / w u) y := by
  have ⟨j, _, _, haj, _⟩ := hnd
  have hwy : 0 < w y := w_pos_of_exists_pos hw ha ⟨j, haj⟩ hy0 hyR
  have hvar_pos := variance_natCast_scalarPowerSeriesMeasure_pos hw ha hnd hy0 hyR
  rw [variance_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy] at hvar_pos
  exact pos_of_mul_pos_right hvar_pos hy0.le

/-- Under non-degeneracy ($\exists j \ne k,\, a_j > 0 \land a_k > 0$), the mean function
$u \mapsto u w'(u) / w(u)$ is strictly increasing on
$\{u \in \mathbb{R} \mid 0 < u \land \mathrm{ENNReal.ofReal}\,u < R\}$. -/
theorem strictMonoOn_powerSeriesMean
    {w : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ≥0∞}
    (hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R) (ha : ∀ k, 0 ≤ a k)
    (hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) :
    StrictMonoOn (fun u ↦ u * deriv w u / w u) {u : ℝ | 0 < u ∧ ENNReal.ofReal u < R} := by
  let D : Set ℝ := {u : ℝ | 0 < u ∧ ENNReal.ofReal u < R}
  have hD_conv : Convex ℝ D := by
    refine convex_iff_forall_pos.mpr fun x hx y hy c d hc hd hcd ↦ ?_
    obtain ⟨hx0, hxR⟩ := hx
    obtain ⟨hy0, hyR⟩ := hy
    refine ⟨by positivity, ?_⟩
    have hle : c * x + d * y ≤ max x y := by
      calc
        c * x + d * y ≤ c * max x y + d * max x y :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) hc.le)
            (mul_le_mul_of_nonneg_left (le_max_right x y) hd.le)
        _ = (c + d) * max x y := by ring
        _ = max x y := by rw [hcd, one_mul]
    calc
      ENNReal.ofReal (c * x + d * y) ≤ ENNReal.ofReal (max x y) := ENNReal.ofReal_le_ofReal hle
      _ = max (ENNReal.ofReal x) (ENNReal.ofReal y) := ENNReal.ofReal_max x y
      _ < R := max_lt hxR hyR
  have hdiff : DifferentiableOn ℝ (fun u ↦ u * deriv w u / w u) D := by
    intro u hu
    have hu_ball : ‖u‖ₑ < R := by simpa [Real.eNorm_of_nonneg hu.1.le] using hu.2
    obtain ⟨j, _, _, haj, _⟩ := hnd
    have hwu : 0 < w u := w_pos_of_exists_pos hw ha ⟨j, haj⟩ hu.1 hu.2
    have haw : AnalyticAt ℝ w u := hw.analyticOnNhd u (mem_eball_zero_iff.mpr hu_ball)
    exact ((differentiableAt_id.mul haw.deriv.differentiableAt).div
      haw.differentiableAt hwu.ne').differentiableWithinAt
  refine strictMonoOn_of_deriv_pos hD_conv hdiff.continuousOn fun u hu ↦ ?_
  have huD : u ∈ D := interior_subset hu
  exact deriv_powerSeriesMean_pos hw ha hnd huD.1 huD.2

end MomentsAndVariance

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open FormalMultilinearSeries (ofScalars ofScalars_norm)

/-- Non-vacuity benchmark witness on the geometric series $a_k = 1$ with $w(y) = (1 - y)^{-1}$
and radius $R = 1$: all hypotheses of the power series distribution machinery hold jointly for
every $y \in (0, 1)$, yielding mean $y / (1 - y)$, variance $y / (1 - y)^2 > 0$, and strictly
increasing mean on $(0, 1)$. -/
private theorem exists_nondegenerate_scalarPowerSeriesMeasure_witness :
    ∃ (w : ℝ → ℝ) (a : ℕ → ℝ) (R : ℝ≥0∞),
      HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R ∧
      (∀ k, 0 ≤ a k) ∧
      (∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) ∧
      (∀ y : ℝ, 0 < y → ENNReal.ofReal y < R →
        0 < w y ∧
        ∫ k : ℕ, (k : ℝ) ∂(scalarPowerSeriesMeasure a y) = y / (1 - y) ∧
        variance (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) = y / (1 - y) ^ 2 ∧
        0 < variance (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y)) ∧
      StrictMonoOn (fun u ↦ u * deriv w u / w u) {u : ℝ | 0 < u ∧ ENNReal.ofReal u < R} := by
  let a : ℕ → ℝ := fun _ ↦ 1
  let w : ℝ → ℝ := fun y ↦ (1 - y)⁻¹
  have hw_rad : (1 : ℝ≥0∞) ≤ (ofScalars ℝ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦
      (ofScalars ℝ a).le_radius_of_summable_norm ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    simpa [a, ofScalars_norm, Real.norm_of_nonneg r.coe_nonneg] using
      summable_geometric_of_lt_one r.coe_nonneg hr1
  have hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 1 := by
    refine ⟨hw_rad, zero_lt_one, fun {y} hy ↦ ?_⟩
    have hy1 : ‖y‖ < 1 := by
      simpa [← ofReal_norm, ENNReal.ofReal_lt_one] using mem_eball_zero_iff.mp hy
    simpa [w, a] using hasSum_geometric_of_norm_lt_one hy1
  have ha : ∀ k, 0 ≤ a k := fun _ ↦ zero_le_one
  have hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k :=
    ⟨0, 1, Nat.zero_ne_one, zero_lt_one, zero_lt_one⟩
  refine ⟨w, a, 1, hw, ha, hnd, fun y hy0 hyR ↦ ?_,
    strictMonoOn_powerSeriesMean hw ha hnd⟩
  have hy1 : y < 1 := by simpa [ENNReal.ofReal_lt_one] using hyR
  have hwy : 0 < w y := inv_pos.mpr (sub_pos.mpr hy1)
  have hdw : ∀ u : ℝ, u < 1 → HasDerivAt w ((1 - u)⁻¹ ^ 2) u := fun u hu ↦ by
    simpa [w] using ((hasDerivAt_id' u).const_sub 1).fun_inv (sub_ne_zero.mpr hu.ne')
  have hmean_eq : (fun u ↦ u * deriv w u / w u) =ᶠ[𝓝 y] fun u ↦ u / (1 - u) := by
    filter_upwards [Iio_mem_nhds hy1] with u hu
    rw [(hdw u hu).deriv]
    simp only [w]
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.ne'
    field_simp
  have hmean_deriv : HasDerivAt (fun u ↦ u / (1 - u)) ((1 - y)⁻¹ ^ 2) y := by
    convert (hasDerivAt_id' y).div ((hasDerivAt_id' y).const_sub 1)
      (sub_ne_zero.mpr hy1.ne') using 1
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
    field_simp
    ring
  refine ⟨hwy, ?_, ?_, variance_natCast_scalarPowerSeriesMeasure_pos hw ha hnd hy0 hyR⟩
  · rw [integral_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy, (hdw y hy1).deriv]
    simp only [w]
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
    field_simp
  · rw [variance_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR hwy, hmean_eq.deriv_eq,
      hmean_deriv.deriv]
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
    field_simp

/-- Sharpness witness for non-degeneracy: when $a_0 = 1$ and $a_k = 0$ for all $k \ge 1$
($w(y) = 1$, $R = \infty$), all series and positivity hypotheses hold for every $y > 0$, yet
non-degeneracy fails and the variance vanishes identically. -/
theorem exists_degenerate_scalarPowerSeriesMeasure_sharpness :
    ∃ (w : ℝ → ℝ) (a : ℕ → ℝ) (R : ℝ≥0∞),
      HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 R ∧
      (∀ k, 0 ≤ a k) ∧
      ¬ (∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) ∧
      ∀ y : ℝ, 0 < y → ENNReal.ofReal y < R →
        0 < w y ∧ variance (Nat.cast : ℕ → ℝ) (scalarPowerSeriesMeasure a y) = 0 := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let w : ℝ → ℝ := fun _ ↦ 1
  have hw_rad : ⊤ ≤ (ofScalars ℝ a).radius := by
    rw [top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦
      (ofScalars ℝ a).le_radius_of_summable_norm ?_
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp [a, Finset.mem_singleton.not.mp hk]
  have hw : HasFPowerSeriesOnBall w (ofScalars ℝ a) 0 ⊤ := by
    refine ⟨hw_rad, ENNReal.zero_lt_top, fun {y} _ ↦ ?_⟩
    have hs : HasSum (fun k : ℕ ↦ a k * y ^ k) 1 := by
      simpa [a] using hasSum_single (0 : ℕ) (f := fun k : ℕ ↦ a k * y ^ k) fun k hk ↦ by
        simp [a, hk]
    simpa [w, mul_comm] using hs
  have ha : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp [hk0]
  have hnot : ¬ (∃ j k : ℕ, j ≠ k ∧ 0 < a j ∧ 0 < a k) := by
    rintro ⟨j, k, hjk, haj, hak⟩
    have hj0 : j = 0 := by
      by_contra h
      simp [a, h] at haj
    have hk0 : k = 0 := by
      by_contra h
      simp [a, h] at hak
    exact hjk (hj0.trans hk0.symm)
  refine ⟨w, a, ⊤, hw, ha, hnot, fun y hy0 hyR ↦ ⟨by norm_num [w], ?_⟩⟩
  rw [variance_natCast_scalarPowerSeriesMeasure_eq hw ha hy0 hyR (by norm_num [w])]
  simp [w]

end Witnesses

end PaperLib.ProbabilityTheory
