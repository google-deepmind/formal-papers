module

public import PaperLib.Combinatorics.Analytic.SaddlePoint
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Khinchin Families of Power Series, Tilted Laws, and the Fulcrum

A real formal power series `f = ∑ aₙ Xⁿ` defines a **Khinchin family** on `[0, R)` (`R > 0`) when
`f` converges on the open disc of radius `R`, all coefficients `aₙ` are nonnegative with `a₀ > 0`,
and at least one positive-index coefficient is strictly positive (`PowerSeries.IsKhinchin`). For
each `t ∈ [0, R)`, exponential tilting produces a discrete probability mass function on `ℕ`,
`PowerSeries.khinchinPMF f R t n = aₙ tⁿ / f(t)`, together with its pushforward Borel probability
measure `PowerSeries.khinchinMeasure f R t` on `ℝ`, its standardized counterpart
`PowerSeries.khinchinNormMeasure f R t` (for `t ∈ (0, R)`), and the logarithmic fulcrum
`PowerSeries.fulcrum f s = log f(exp s)` on `(-∞, log R)`.

## Main declarations

* `PowerSeries.IsKhinchin`, `PowerSeries.isKhinchin_def`, `PowerSeries.isKhinchin_iff`: predicate
  class for Khinchin power series on `[0, R)` and its structural characterizations.
* `PowerSeries.IsKhinchin.evalAt_pos`, `PowerSeries.IsKhinchin.tiltedVar_pos`,
  `PowerSeries.IsKhinchin.tiltedMean_pos`, `PowerSeries.IsKhinchin.strictMonoOn_tiltedMean`,
  `PowerSeries.IsKhinchin.onOpenDisc_map_complex`, `PowerSeries.IsKhinchin.continuousOn_evalAt`,
  `PowerSeries.IsKhinchin.contDiffOn_evalAt`, `PowerSeries.IsKhinchin.continuousOn_tiltedMean`,
  `PowerSeries.IsKhinchin.continuousOn_tiltedVar`: positivity, strict monotonicity, complex
  open-disc convergence, continuity, and smoothness of tilted moments.
* `PowerSeries.khinchinPMF`, `PowerSeries.khinchinPMF_zero`, `PowerSeries.khinchinPMF_apply`,
  `PowerSeries.khinchinMeasure`, `PowerSeries.khinchinProbMeasure`, `PowerSeries.khinchinStd`,
  `PowerSeries.khinchinNormalize`, `PowerSeries.khinchinNormMeasure`,
  `PowerSeries.khinchinNormProbMeasure`: Khinchin probability mass functions, measures, and
  standardized laws.
* `PowerSeries.integral_id_khinchinMeasure`, `PowerSeries.integral_sq_sub_khinchinMeasure`,
  `PowerSeries.integral_id_khinchinNormMeasure`, `PowerSeries.integral_sq_khinchinNormMeasure`,
  `PowerSeries.charFun_khinchinNormMeasure`, `PowerSeries.norm_charFun_khinchinNormMeasure`:
  exact mean, variance, and characteristic-function identities for Khinchin families.
* `PowerSeries.fulcrum`, `PowerSeries.fulcrum_def`, `PowerSeries.contDiffOn_fulcrum`,
  `PowerSeries.hasDerivAt_fulcrum`, `PowerSeries.deriv_fulcrum_eq_tiltedMean`,
  `PowerSeries.iteratedDeriv_two_fulcrum_eq_tiltedVar`: logarithmic fulcrum, smoothness, and first
  and second derivative identifications with tilted mean and variance.
* `PowerSeries.exists_isKhinchin` and `PowerSeries.exists_not_isKhinchin`: non-vacuity and
  non-tautology witnesses.

## References

* José L. Fernández, Víctor J. Maciá, *Power Partitions and Hayman Functions*, arXiv:2602.18575
  (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

namespace PowerSeries

/-! ### Khinchin Power Series Class -/

/-- A real formal power series `f` belongs to the **Khinchin class** with radius bound `R` when
`0 < R`, `f` converges on the open disc of radius `R`, `coeff 0 f > 0`, and `f` has nonnegative
coefficients with at least two strictly positive coefficients. -/
class IsKhinchin (f : ℝ⟦X⟧) (R : ℝ) : Prop where
  /-- The open-disc radius bound `R` is strictly positive. -/
  radius_pos : 0 < R
  /-- The power series `f` converges on the open disc of radius `R`. -/
  onOpenDisc : f.OnOpenDisc R
  /-- The constant coefficient `coeff 0 f` is strictly positive. -/
  coeff_zero_pos : 0 < coeff 0 f
  /-- The series `f` has nonnegative coefficients and at least two positive coefficients. -/
  hasTwoPosCoeffs : HasTwoPosCoeffs f

/-- Unfolding characterization of `PowerSeries.IsKhinchin` in terms of its four fields. -/
theorem isKhinchin_def {f : ℝ⟦X⟧} {R : ℝ} :
    IsKhinchin f R ↔
      0 < R ∧ f.OnOpenDisc R ∧ 0 < coeff 0 f ∧ HasTwoPosCoeffs f :=
  ⟨fun h ↦ ⟨h.radius_pos, h.onOpenDisc, h.coeff_zero_pos, h.hasTwoPosCoeffs⟩,
    fun ⟨hR, hf, h0, h2⟩ ↦
      { radius_pos := hR, onOpenDisc := hf, coeff_zero_pos := h0, hasTwoPosCoeffs := h2 }⟩

/-- Characterization of `PowerSeries.IsKhinchin` via `HasNonnegCoeffs`, `0 < coeff 0 f`, and an
explicit strictly positive higher-order coefficient. -/
@[simp, grind =]
theorem isKhinchin_iff {f : ℝ⟦X⟧} {R : ℝ} :
    IsKhinchin f R ↔
      0 < R ∧ f.OnOpenDisc R ∧ HasNonnegCoeffs f ∧ 0 < coeff 0 f ∧
        ∃ n : ℕ, 0 < n ∧ 0 < coeff n f := by
  rw [isKhinchin_def, hasTwoPosCoeffs_iff]
  refine ⟨fun ⟨hR, hf, h0, hnn, i, j, hij, hi, hj⟩ ↦ ⟨hR, hf, hnn, h0, ?_⟩,
    fun ⟨hR, hf, hnn, h0, n, hn, hcn⟩ ↦ ⟨hR, hf, h0, hnn, 0, n, hn.ne, h0, hcn⟩⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · exact ⟨j, Nat.pos_of_ne_zero hij.symm, hj⟩
  · exact ⟨i, Nat.pos_of_ne_zero hi0, hi⟩

/-- Every Khinchin power series has nonnegative coefficients. -/
theorem IsKhinchin.hasNonnegCoeffs {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    HasNonnegCoeffs f :=
  hf.hasTwoPosCoeffs.toHasNonnegCoeffs

/-- Every coefficient of a Khinchin power series is nonnegative. -/
theorem IsKhinchin.coeff_nonneg {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) (n : ℕ) :
    0 ≤ coeff n f :=
  hf.hasNonnegCoeffs.coeff_nonneg n

/-! ### Positivity, Monotonicity, Continuity, and Smoothness -/

/-- A real power series on the open disc of radius `R > 0` defines a real-analytic function
`f.evalAt` on `Set.Ioo (-R) R`. -/
theorem OnOpenDisc.analyticOnNhd_evalAt {f : ℝ⟦X⟧} {R : ℝ} (hf : f.OnOpenDisc R)
    (hR : 0 < R) : AnalyticOnNhd ℝ f.evalAt (Set.Ioo (-R) R) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n f
  have hrad : f.radius = p.radius := radius_eq_radius_ofScalars ℝ f
  have hR_le : ENNReal.ofReal R ≤ f.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
      simpa using le_radius_of_isRestricted (onOpenDisc_iff.mp hf r hr_pos hr)
  have hR_pos : (0 : ℝ≥0∞) < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR
  have hp_pos : 0 < p.radius := hR_pos.trans_le (hrad ▸ hR_le)
  have hfps : HasFPowerSeriesOnBall f.evalAt p 0 (ENNReal.ofReal R) := by
    have hsum : p.sum = f.evalAt := (funext (evalAt_eq_ofScalarsSum f)).symm
    exact hsum ▸ (p.hasFPowerSeriesOnBall hp_pos).mono hR_pos (hrad ▸ hR_le)
  have han := hfps.analyticOnNhd
  have hball : {x : ℝ | ‖x‖ < R} = Set.Ioo (-R) R := by
    ext x
    simp [Real.norm_eq_abs, abs_lt]
  rwa [Metric.eball_ofReal, ball_zero_eq, hball] at han

/-- A real power series on the open disc of radius `R > 0` has continuous evaluation `f.evalAt`
on `Set.Ioo (-R) R`. -/
theorem OnOpenDisc.continuousOn_evalAt {f : ℝ⟦X⟧} {R : ℝ} (hf : f.OnOpenDisc R)
    (hR : 0 < R) : ContinuousOn f.evalAt (Set.Ioo (-R) R) :=
  (hf.analyticOnNhd_evalAt hR).continuousOn

/-- A real power series on the open disc of radius `R > 0` has smooth (`C^∞`) evaluation
`f.evalAt` on `Set.Ioo (-R) R`. -/
theorem OnOpenDisc.contDiffOn_evalAt {f : ℝ⟦X⟧} {R : ℝ} (hf : f.OnOpenDisc R)
    (hR : 0 < R) : ContDiffOn ℝ ⊤ f.evalAt (Set.Ioo (-R) R) :=
  (hf.analyticOnNhd_evalAt hR).contDiffOn isOpen_Ioo.uniqueDiffOn

/-- For a Khinchin series `f` on `[0, R)`, `f.evalAt t` is strictly positive for all
`0 ≤ t < R`. -/
theorem IsKhinchin.evalAt_pos {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht0 : 0 ≤ t) (htR : t < R) : 0 < f.evalAt t := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simpa [coeff_zero_eq_constantCoeff] using hf.coeff_zero_pos
  · have h2 : HasTwoPosCoeffs f := hf.hasTwoPosCoeffs
    exact evalAt_pos_of_hasTwoPosCoeffs hf.onOpenDisc ht_pos htR

/-- For a Khinchin series `f` on `[0, R)`, the tilted variance `f.tiltedVar t` is strictly
positive for all `0 < t < R`. -/
theorem IsKhinchin.tiltedVar_pos {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht0 : 0 < t) (htR : t < R) : 0 < f.tiltedVar t := by
  have h2 : HasTwoPosCoeffs f := hf.hasTwoPosCoeffs
  exact tiltedVar_pos_of_hasTwoPosCoeffs hf.onOpenDisc ht0 htR

/-- For a Khinchin series `f` on `[0, R)`, the tilted mean `f.tiltedMean t` is strictly positive
for all `0 < t < R`. -/
theorem IsKhinchin.tiltedMean_pos {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht0 : 0 < t) (htR : t < R) : 0 < f.tiltedMean t := by
  obtain ⟨_, _, _, _, n, hn, hcn⟩ := isKhinchin_iff.mp hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hnn : HasNonnegCoeffs (d⁄dX f) := by
    have hfn : HasNonnegCoeffs f := hf.hasNonnegCoeffs
    infer_instance
  have hderiv_pos : 0 < (d⁄dX f).evalAt t := by
    have hcoeff : 0 < coeff m (d⁄dX f) := by
      rw [coeff_derivative]
      positivity
    exact (mul_pos hcoeff (pow_pos ht0 m)).trans_le
      (coeff_mul_pow_le_evalAt hf.onOpenDisc.derivative ht0.le htR m)
  rw [tiltedMean_def]
  exact div_pos (mul_pos ht0 hderiv_pos) (hf.evalAt_pos ht0.le htR)

/-- For a Khinchin series `f` on `[0, R)`, `f.tiltedMean` is strictly increasing on
`Set.Ico 0 R`. -/
theorem IsKhinchin.strictMonoOn_tiltedMean {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    StrictMonoOn f.tiltedMean (Set.Ico 0 R) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [tiltedMean_zero_right]
    exact hf.tiltedMean_pos hxy hy.2
  · have h2 : HasTwoPosCoeffs f := hf.hasTwoPosCoeffs
    exact _root_.PowerSeries.strictMonoOn_tiltedMean hf.onOpenDisc
      ⟨hx_pos, hx.2⟩ ⟨hx_pos.trans hxy, hy.2⟩ hxy

/-- The complexification `f.map (algebraMap ℝ ℂ)` of a Khinchin series on `[0, R)` converges on
the open complex disc of radius `R`. -/
theorem IsKhinchin.onOpenDisc_map_complex {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    (f.map (algebraMap ℝ ℂ)).OnOpenDisc R :=
  hf.onOpenDisc.map_ofReal

/-- For a Khinchin series `f` on `[0, R)`, `f.evalAt` is continuous on `Set.Ioo (-R) R`. -/
theorem IsKhinchin.continuousOn_evalAt {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    ContinuousOn f.evalAt (Set.Ioo (-R) R) :=
  hf.onOpenDisc.continuousOn_evalAt hf.radius_pos

/-- For a Khinchin series `f` on `[0, R)`, `f.evalAt` is smooth (`C^∞`) on `Set.Ioo (-R) R`. -/
theorem IsKhinchin.contDiffOn_evalAt {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    ContDiffOn ℝ ⊤ f.evalAt (Set.Ioo (-R) R) :=
  hf.onOpenDisc.contDiffOn_evalAt hf.radius_pos

/-- For a Khinchin series `f` on `[0, R)`, `f.tiltedMean` is continuous on `Set.Ico 0 R`. -/
theorem IsKhinchin.continuousOn_tiltedMean {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    ContinuousOn f.tiltedMean (Set.Ico 0 R) := by
  have hsub : Set.Ico 0 R ⊆ Set.Ioo (-R) R :=
    fun _ ht ↦ ⟨by linarith [hf.radius_pos, ht.1], ht.2⟩
  have heq : f.tiltedMean = fun t ↦ t * (d⁄dX f).evalAt t / f.evalAt t :=
    funext (tiltedMean_def f)
  rw [heq]
  refine ContinuousOn.div
    (continuousOn_id.mul ((hf.onOpenDisc.derivative.continuousOn_evalAt hf.radius_pos).mono hsub))
    (hf.continuousOn_evalAt.mono hsub) fun t ht ↦ (hf.evalAt_pos ht.1 ht.2).ne'

/-- For a Khinchin series `f` on `[0, R)`, `f.tiltedVar` is continuous on `Set.Ico 0 R`. -/
theorem IsKhinchin.continuousOn_tiltedVar {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    ContinuousOn f.tiltedVar (Set.Ico 0 R) := by
  have hsub : Set.Ico 0 R ⊆ Set.Ioo (-R) R :=
    fun _ ht ↦ ⟨by linarith [hf.radius_pos, ht.1], ht.2⟩
  have heq : f.tiltedVar = fun t ↦
      (t ^ 2 * (d⁄dX (d⁄dX f)).evalAt t + t * (d⁄dX f).evalAt t) / f.evalAt t -
        f.tiltedMean t ^ 2 :=
    funext (tiltedVar_def f)
  rw [heq]
  have hd1 : ContinuousOn (d⁄dX f).evalAt (Set.Ico 0 R) :=
    (hf.onOpenDisc.derivative.continuousOn_evalAt hf.radius_pos).mono hsub
  have hd2 : ContinuousOn (d⁄dX (d⁄dX f)).evalAt (Set.Ico 0 R) :=
    (hf.onOpenDisc.derivative.derivative.continuousOn_evalAt hf.radius_pos).mono hsub
  refine ContinuousOn.sub (ContinuousOn.div ?_ (hf.continuousOn_evalAt.mono hsub)
    fun t ht ↦ (hf.evalAt_pos ht.1 ht.2).ne') (hf.continuousOn_tiltedMean.pow 2)
  exact ((continuousOn_id.pow 2).mul hd2).add (continuousOn_id.mul hd1)

/-! ### Khinchin Probability Family, Standardization, Moments, and Characteristic Function -/

private lemma hasSum_khinchinPMF {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    HasSum (fun n : ℕ ↦ ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t)) 1 := by
  have hfr : 0 < f.evalAt t := hf.evalAt_pos ht.1 ht.2
  have hnorm : ‖t‖ < R := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
  have hsum := (hf.onOpenDisc.hasSum_evalAt hnorm).div_const (f.evalAt t)
  rw [div_self hfr.ne'] at hsum
  have hsum' : HasSum (fun n : ℕ ↦ coeff n f * t ^ n / f.evalAt t) 1 := by
    simpa only [smul_eq_mul] using hsum
  have hnn : ∀ n : ℕ, 0 ≤ coeff n f * t ^ n / f.evalAt t := fun n ↦
    div_nonneg (mul_nonneg (hf.coeff_nonneg n) (pow_nonneg ht.1 n)) hfr.le
  rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum'.summable,
    hsum'.tsum_eq, ENNReal.ofReal_one]

private noncomputable def khinchinPMFOf {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t), hasSum_khinchinPMF hf ht⟩

/-- The Khinchin tilted probability mass function on `ℕ` at parameter `t`, assigning mass
`coeff n f * t ^ n / f.evalAt t` to `n : ℕ` when `IsKhinchin f R` and `t ∈ [0, R)` (and `PMF.pure 0`
otherwise). -/
noncomputable def khinchinPMF (f : ℝ⟦X⟧) (R t : ℝ) : PMF ℕ := by
  classical
  exact if h : IsKhinchin f R ∧ t ∈ Set.Ico 0 R then khinchinPMFOf h.1 h.2 else PMF.pure 0

/-- For `IsKhinchin f R` and `t ∈ Set.Ico 0 R`, `khinchinPMF f R t n` equals
`ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t)`. -/
@[simp, grind =]
theorem khinchinPMF_apply {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) (n : ℕ) :
    khinchinPMF f R t n = ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t) := by
  classical
  have hpmf : khinchinPMF f R t = khinchinPMFOf hf ht := by
    rw [khinchinPMF, dite_eq_left_of_eq_true (eq_true ⟨hf, ht⟩)]
  rw [hpmf]
  rfl

/-- At `n = 0`, `khinchinPMF f R t 0` equals `ENNReal.ofReal (coeff 0 f / f.evalAt t)` for
`IsKhinchin f R` and `t ∈ Set.Ico 0 R`. -/
theorem khinchinPMF_apply_zero {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    khinchinPMF f R t 0 = ENNReal.ofReal (coeff 0 f / f.evalAt t) := by
  rw [khinchinPMF_apply hf ht 0, pow_zero, mul_one]

/-- At `t = 0`, the Khinchin probability mass function of a Khinchin series is `PMF.pure 0`. -/
@[simp, grind =]
theorem khinchinPMF_zero {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    khinchinPMF f R 0 = PMF.pure 0 := by
  ext n
  rw [khinchinPMF_apply hf ⟨le_rfl, hf.radius_pos⟩ n]
  cases n with
  | zero =>
    have hc0 : constantCoeff f ≠ 0 := by
      simpa [coeff_zero_eq_constantCoeff] using hf.coeff_zero_pos.ne'
    simp [hc0]
  | succ n =>
    simp

/-- The Khinchin probability measure on `ℝ` at parameter `t`, defined as the pushforward of
`(khinchinPMF f R t).toMeasure` along `Nat.cast : ℕ → ℝ`. -/
noncomputable def khinchinMeasure (f : ℝ⟦X⟧) (R t : ℝ) : Measure ℝ :=
  (khinchinPMF f R t).toMeasure.map (Nat.cast : ℕ → ℝ)

/-- Unfolding formula for `PowerSeries.khinchinMeasure`. -/
theorem khinchinMeasure_def (f : ℝ⟦X⟧) (R t : ℝ) :
    khinchinMeasure f R t = (khinchinPMF f R t).toMeasure.map (Nat.cast : ℕ → ℝ) :=
  (rfl)

/-- `khinchinMeasure f R t` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureKhinchinMeasure (f : ℝ⟦X⟧) (R t : ℝ) :
    IsProbabilityMeasure (khinchinMeasure f R t) := by
  rw [khinchinMeasure_def]
  infer_instance

/-- At `t = 0`, `khinchinMeasure f R 0` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem khinchinMeasure_zero {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    khinchinMeasure f R 0 = Measure.dirac 0 := by
  rw [khinchinMeasure_def, khinchinPMF_zero hf, PMF.toMeasure_pure, Measure.map_dirac,
    Nat.cast_zero]

/-- Bundled `ProbabilityMeasure ℝ` associated to `khinchinMeasure f R t`. -/
noncomputable def khinchinProbMeasure (f : ℝ⟦X⟧) (R t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨khinchinMeasure f R t, inferInstance⟩

/-- Unfolding formula for `PowerSeries.khinchinProbMeasure`. -/
theorem khinchinProbMeasure_def (f : ℝ⟦X⟧) (R t : ℝ) :
    khinchinProbMeasure f R t = ⟨khinchinMeasure f R t, inferInstance⟩ :=
  (rfl)

/-- Coercing `khinchinProbMeasure f R t` to `Measure ℝ` recovers `khinchinMeasure f R t`. -/
@[simp, grind =]
theorem coe_khinchinProbMeasure (f : ℝ⟦X⟧) (R t : ℝ) :
    (khinchinProbMeasure f R t : Measure ℝ) = khinchinMeasure f R t :=
  (rfl)

/-- The Khinchin standard deviation `√(f.tiltedVar t)` at parameter `t`. -/
noncomputable def khinchinStd (f : ℝ⟦X⟧) (t : ℝ) : ℝ :=
  √(f.tiltedVar t)

/-- Unfolding formula for `PowerSeries.khinchinStd`. -/
theorem khinchinStd_def (f : ℝ⟦X⟧) (t : ℝ) : f.khinchinStd t = √(f.tiltedVar t) :=
  (rfl)

/-- At `t = 0`, the Khinchin standard deviation vanishes. -/
@[simp, grind =]
theorem khinchinStd_zero (f : ℝ⟦X⟧) : f.khinchinStd 0 = 0 := by
  simp [khinchinStd_def]

/-- For a Khinchin series `f` on `[0, R)` and `t ∈ (0, R)`, `f.khinchinStd t` is strictly
positive. -/
theorem khinchinStd_pos {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R) (ht : t ∈ Set.Ioo 0 R) :
    0 < f.khinchinStd t :=
  Real.sqrt_pos.mpr (hf.tiltedVar_pos ht.1 ht.2)

/-- For a Khinchin series `f` on `[0, R)` and `t ∈ [0, R)`, `(f.khinchinStd t) ^ 2` equals
`f.tiltedVar t`. -/
theorem sq_khinchinStd {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R) (ht : t ∈ Set.Ico 0 R) :
    f.khinchinStd t ^ 2 = f.tiltedVar t := by
  have hnn : HasNonnegCoeffs f := hf.hasNonnegCoeffs
  exact Real.sq_sqrt (tiltedVar_nonneg hf.onOpenDisc ht.1 ht.2)

/-- Affine standardization map `x ↦ (x - f.tiltedMean t) / f.khinchinStd t` for the Khinchin
family at parameter `t`. -/
noncomputable def khinchinNormalize (f : ℝ⟦X⟧) (t x : ℝ) : ℝ :=
  (x - f.tiltedMean t) / f.khinchinStd t

/-- Unfolding formula for `PowerSeries.khinchinNormalize`. -/
theorem khinchinNormalize_def (f : ℝ⟦X⟧) (t x : ℝ) :
    f.khinchinNormalize t x = (x - f.tiltedMean t) / f.khinchinStd t :=
  (rfl)

/-- At `t = 0`, `f.khinchinNormalize 0 x` evaluates to `0`. -/
@[simp, grind =]
theorem khinchinNormalize_zero (f : ℝ⟦X⟧) (x : ℝ) : f.khinchinNormalize 0 x = 0 := by
  simp [khinchinNormalize_def]

/-- The standardized Khinchin probability measure on `ℝ`, defined as the pushforward of
`khinchinMeasure f R t` along `f.khinchinNormalize t`. -/
noncomputable def khinchinNormMeasure (f : ℝ⟦X⟧) (R t : ℝ) : Measure ℝ :=
  (khinchinMeasure f R t).map (f.khinchinNormalize t)

/-- Unfolding formula for `PowerSeries.khinchinNormMeasure`. -/
theorem khinchinNormMeasure_def (f : ℝ⟦X⟧) (R t : ℝ) :
    khinchinNormMeasure f R t = (khinchinMeasure f R t).map (f.khinchinNormalize t) :=
  (rfl)

/-- `khinchinNormMeasure f R t` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureKhinchinNormMeasure (f : ℝ⟦X⟧) (R t : ℝ) :
    IsProbabilityMeasure (khinchinNormMeasure f R t) := by
  rw [khinchinNormMeasure_def]
  infer_instance

/-- At `t = 0`, `khinchinNormMeasure f R 0` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem khinchinNormMeasure_zero {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    khinchinNormMeasure f R 0 = Measure.dirac 0 := by
  rw [khinchinNormMeasure_def, khinchinMeasure_zero hf, Measure.map_dirac,
    khinchinNormalize_zero]

/-- Bundled `ProbabilityMeasure ℝ` associated to `khinchinNormMeasure f R t`. -/
noncomputable def khinchinNormProbMeasure (f : ℝ⟦X⟧) (R t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨khinchinNormMeasure f R t, inferInstance⟩

/-- Unfolding formula for `PowerSeries.khinchinNormProbMeasure`. -/
theorem khinchinNormProbMeasure_def (f : ℝ⟦X⟧) (R t : ℝ) :
    khinchinNormProbMeasure f R t = ⟨khinchinNormMeasure f R t, inferInstance⟩ :=
  (rfl)

/-- Coercing `khinchinNormProbMeasure f R t` to `Measure ℝ` recovers `khinchinNormMeasure f R t`. -/
@[simp, grind =]
theorem coe_khinchinNormProbMeasure (f : ℝ⟦X⟧) (R t : ℝ) :
    (khinchinNormProbMeasure f R t : Measure ℝ) = khinchinNormMeasure f R t :=
  (rfl)

private lemma integrable_of_summable_toReal_mul_norm {E : Type*} [NormedAddCommGroup E]
    (p : PMF ℕ) {g : ℕ → E} (hg : Summable fun n : ℕ ↦ (p n).toReal * ‖g n‖) :
    Integrable g p.toMeasure := by
  refine ⟨continuous_of_discreteTopology.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hcongr : (fun n : ℕ ↦ ‖g n‖ₑ * p.toMeasure {n}) =
      fun n : ℕ ↦ ENNReal.ofReal ((p n).toReal * ‖g n‖) := by
    ext n
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal (p.apply_ne_top n),
      p.toMeasure_apply_singleton n (measurableSet_singleton n), mul_comm]
  rw [hcongr]
  exact hg.tsum_ofReal_lt_top

private lemma integral_pmf_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF ℕ) {g : ℕ → E}
    (hg : Summable fun n : ℕ ↦ (p n).toReal * ‖g n‖) :
    ∫ n, g n ∂p.toMeasure = ∑' n : ℕ, (p n).toReal • g n :=
  PMF.integral_eq_tsum p g (integrable_of_summable_toReal_mul_norm p hg)

private lemma toReal_khinchinPMF_apply {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) (n : ℕ) :
    (khinchinPMF f R t n).toReal = coeff n f * t ^ n / f.evalAt t := by
  rw [khinchinPMF_apply hf ht n, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (hf.coeff_nonneg n) (pow_nonneg ht.1 n))
    (hf.evalAt_pos ht.1 ht.2).le

private lemma hasSum_khinchin_first_moment {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    HasSum (fun n : ℕ ↦ (khinchinPMF f R t n).toReal * (n : ℝ)) (f.tiltedMean t) := by
  have habs : |t| < R := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hsum := (hf.onOpenDisc.hasSum_mul_evalAt_derivative habs).div_const (f.evalAt t)
  rw [← tiltedMean_def f t] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [toReal_khinchinPMF_apply hf ht n]
  ring

private lemma hasSum_khinchin_second_central_moment {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    HasSum (fun n : ℕ ↦ (khinchinPMF f R t n).toReal * ((n : ℝ) - f.tiltedMean t) ^ 2)
      (f.tiltedVar t) := by
  have habs : |t| < R := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hfr : 0 < f.evalAt t := hf.evalAt_pos ht.1 ht.2
  have hsum := (hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow hf.onOpenDisc habs hfr.ne').div_const
    (f.evalAt t)
  rw [mul_div_cancel_left₀ _ hfr.ne'] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [toReal_khinchinPMF_apply hf ht n]
  ring

/-- The identity map `x ↦ x` is integrable against `khinchinMeasure f R t` for `IsKhinchin f R`
and `t ∈ Set.Ico 0 R`. -/
theorem integrable_id_khinchinMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) : Integrable (fun x : ℝ ↦ x) (khinchinMeasure f R t) := by
  rw [khinchinMeasure_def, integrable_map_measure (by fun_prop) measurable_from_top.aemeasurable]
  refine integrable_of_summable_toReal_mul_norm (khinchinPMF f R t) ?_
  simpa [Real.norm_natCast] using (hasSum_khinchin_first_moment hf ht).summable

/-- The expectation of `khinchinMeasure f R t` equals `f.tiltedMean t` for `IsKhinchin f R` and
`t ∈ Set.Ico 0 R`. -/
theorem integral_id_khinchinMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) : ∫ x, x ∂khinchinMeasure f R t = f.tiltedMean t := by
  have hsum := hasSum_khinchin_first_moment hf ht
  have hnorm : Summable fun n : ℕ ↦ (khinchinPMF f R t n).toReal * ‖(n : ℝ)‖ := by
    simpa [Real.norm_natCast] using hsum.summable
  rw [khinchinMeasure_def, integral_map measurable_from_top.aemeasurable (by fun_prop),
    integral_pmf_eq_tsum (khinchinPMF f R t) hnorm]
  simpa only [smul_eq_mul] using hsum.tsum_eq

/-- The centered square `x ↦ (x - f.tiltedMean t) ^ 2` is integrable against
`khinchinMeasure f R t` for `IsKhinchin f R` and `t ∈ Set.Ico 0 R`. -/
theorem integrable_sq_sub_khinchinMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    Integrable (fun x : ℝ ↦ (x - f.tiltedMean t) ^ 2) (khinchinMeasure f R t) := by
  rw [khinchinMeasure_def, integrable_map_measure (by fun_prop) measurable_from_top.aemeasurable]
  refine integrable_of_summable_toReal_mul_norm (khinchinPMF f R t) ?_
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using
    (hasSum_khinchin_second_central_moment hf ht).summable

/-- The variance of `khinchinMeasure f R t` equals `f.tiltedVar t` for `IsKhinchin f R` and
`t ∈ Set.Ico 0 R`. -/
theorem integral_sq_sub_khinchinMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    ∫ x, (x - f.tiltedMean t) ^ 2 ∂khinchinMeasure f R t = f.tiltedVar t := by
  have hsum := hasSum_khinchin_second_central_moment hf ht
  have hnorm : Summable fun n : ℕ ↦
      (khinchinPMF f R t n).toReal * ‖((n : ℝ) - f.tiltedMean t) ^ 2‖ := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsum.summable
  rw [khinchinMeasure_def, integral_map measurable_from_top.aemeasurable (by fun_prop),
    integral_pmf_eq_tsum (khinchinPMF f R t) hnorm]
  simpa only [smul_eq_mul] using hsum.tsum_eq

/-- The standardized Khinchin measure `khinchinNormMeasure f R t` has mean zero for
`IsKhinchin f R` and `t ∈ Set.Ico 0 R`. -/
theorem integral_id_khinchinNormMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) : ∫ x, x ∂khinchinNormMeasure f R t = 0 := by
  rw [khinchinNormMeasure_def,
    integral_map (by unfold khinchinNormalize; fun_prop) (by fun_prop)]
  simp_rw [khinchinNormalize_def]
  rw [integral_div, integral_sub (integrable_id_khinchinMeasure hf ht) (integrable_const _),
    integral_id_khinchinMeasure hf ht, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self, zero_div]

/-- The standardized Khinchin measure `khinchinNormMeasure f R t` has unit variance
(`∫ x, x ^ 2 = 1`) for `IsKhinchin f R` and `t ∈ Set.Ioo 0 R`. -/
theorem integral_sq_khinchinNormMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ioo 0 R) : ∫ x, x ^ 2 ∂khinchinNormMeasure f R t = 1 := by
  have ht_ico : t ∈ Set.Ico 0 R := Set.Ioo_subset_Ico_self ht
  rw [khinchinNormMeasure_def,
    integral_map (by unfold khinchinNormalize; fun_prop) (by fun_prop)]
  simp_rw [khinchinNormalize_def, div_pow]
  rw [integral_div, integral_sq_sub_khinchinMeasure hf ht_ico, sq_khinchinStd hf ht_ico]
  exact div_self (hf.tiltedVar_pos ht.1 ht.2).ne'

/-- Characteristic function of the standardized Khinchin measure `khinchinNormMeasure f R t` for
`IsKhinchin f R` and `t ∈ Set.Ico 0 R`. -/
theorem charFun_khinchinNormMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) (u : ℝ) :
    charFun (khinchinNormMeasure f R t) u =
      Complex.exp (-(u * f.tiltedMean t / f.khinchinStd t) * Complex.I) *
        (f.map (algebraMap ℝ ℂ)).evalAt (t * Complex.exp ((u / f.khinchinStd t) * Complex.I)) /
        ((f.evalAt t : ℝ) : ℂ) := by
  have hmap : khinchinNormMeasure f R t =
      (khinchinPMF f R t).toMeasure.map (fun n : ℕ ↦ f.khinchinNormalize t n) := by
    rw [khinchinNormMeasure_def, khinchinMeasure_def,
      Measure.map_map (by unfold khinchinNormalize; fun_prop) measurable_from_top]
    rfl
  rw [charFun_apply_real, hmap, integral_map measurable_from_top.aemeasurable (by fun_prop)]
  have hnorm_one : ∀ n : ℕ, ‖Complex.exp ((u * f.khinchinNormalize t n) * Complex.I)‖ = 1 :=
    fun n ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hsummable_p : Summable fun n : ℕ ↦ (khinchinPMF f R t n).toReal *
      ‖Complex.exp ((u * f.khinchinNormalize t n) * Complex.I)‖ := by
    simp_rw [hnorm_one, mul_one]
    have hnorm_t : ‖t‖ < R := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
    have hsum := ((hf.onOpenDisc.hasSum_evalAt hnorm_t).div_const (f.evalAt t)).summable
    refine hsum.congr fun n ↦ ?_
    rw [toReal_khinchinPMF_apply hf ht n, smul_eq_mul]
  rw [integral_pmf_eq_tsum (khinchinPMF f R t) hsummable_p]
  let z : ℂ := t * Complex.exp ((u / f.khinchinStd t) * Complex.I)
  have hz_norm : ‖z‖ < R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, ← Complex.ofReal_div,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ht.2
  have hsum_z := ((hf.onOpenDisc.hasSum_evalAt hz_norm).mul_left
    (Complex.exp (-(u * f.tiltedMean t / f.khinchinStd t) * Complex.I))).div_const
    ((f.evalAt t : ℝ) : ℂ)
  rw [← evalAt_map_algebraMap (S := ℂ) f z] at hsum_z
  refine (tsum_congr fun n ↦ ?_).trans hsum_z.tsum_eq
  rw [toReal_khinchinPMF_apply hf ht n, Complex.real_smul]
  have hexp_split : Complex.exp ((u * f.khinchinNormalize t n) * Complex.I) =
      Complex.exp (-(u * f.tiltedMean t / f.khinchinStd t) * Complex.I) *
        (Complex.exp ((u / f.khinchinStd t) * Complex.I)) ^ n := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    rw [khinchinNormalize_def]
    push_cast
    ring
  rw [hexp_split]
  simp only [z, mul_pow, ← Complex.ofReal_pow, Algebra.smul_def, Complex.coe_algebraMap]
  push_cast
  ring

/-- Modulus of the characteristic function of `khinchinNormMeasure f R t` for `IsKhinchin f R` and
`t ∈ Set.Ico 0 R`. -/
theorem norm_charFun_khinchinNormMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) (u : ℝ) :
    ‖charFun (khinchinNormMeasure f R t) u‖ =
      ‖(f.map (algebraMap ℝ ℂ)).evalAt (t * Complex.exp ((u / f.khinchinStd t) * Complex.I))‖ /
        f.evalAt t := by
  rw [charFun_khinchinNormMeasure hf ht u, norm_div, norm_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (hf.evalAt_pos ht.1 ht.2).le]

/-! ### The Logarithmic Fulcrum -/

/-- The logarithmic fulcrum `s ↦ Real.log (f.evalAt (Real.exp s))` associated to a real formal
power series `f`. -/
noncomputable def fulcrum (f : ℝ⟦X⟧) (s : ℝ) : ℝ :=
  Real.log (f.evalAt (Real.exp s))

/-- Unfolding formula for `PowerSeries.fulcrum`. -/
theorem fulcrum_def (f : ℝ⟦X⟧) (s : ℝ) :
    f.fulcrum s = Real.log (f.evalAt (Real.exp s)) :=
  (rfl)

/-- For a Khinchin series `f` on `[0, R)`, `f.fulcrum` is smooth (`C^∞`) at every `s < Real.log R`.
-/
theorem contDiffAt_fulcrum {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) : ContDiffAt ℝ ⊤ f.fulcrum s := by
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_lt : Real.exp s < R := (Real.exp_lt_exp.mpr hs).trans_eq (Real.exp_log hf.radius_pos)
  have hexp_mem : Real.exp s ∈ Set.Ioo (-R) R := ⟨by linarith [hf.radius_pos], hexp_lt⟩
  have hfr : 0 < f.evalAt (Real.exp s) := hf.evalAt_pos hexp_pos.le hexp_lt
  have heval : ContDiffAt ℝ ⊤ f.evalAt (Real.exp s) :=
    (hf.contDiffOn_evalAt (Real.exp s) hexp_mem).contDiffAt (isOpen_Ioo.mem_nhds hexp_mem)
  exact (heval.comp s Real.contDiff_exp.contDiffAt).log hfr.ne'

/-- For a Khinchin series `f` on `[0, R)`, `f.fulcrum` is smooth (`C^∞`) on `Set.Iio (Real.log R)`.
-/
theorem contDiffOn_fulcrum {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    ContDiffOn ℝ ⊤ f.fulcrum (Set.Iio (Real.log R)) :=
  fun _ hs ↦ (contDiffAt_fulcrum hf hs).contDiffWithinAt

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, `f.fulcrum` has derivative
`f.tiltedMean (Real.exp s)` at `s`. -/
theorem hasDerivAt_fulcrum {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) :
    HasDerivAt f.fulcrum (f.tiltedMean (Real.exp s)) s := by
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_lt : Real.exp s < R := (Real.exp_lt_exp.mpr hs).trans_eq (Real.exp_log hf.radius_pos)
  have hexp_abs : |Real.exp s| < R := by rwa [abs_of_pos hexp_pos]
  have hfr : 0 < f.evalAt (Real.exp s) := hf.evalAt_pos hexp_pos.le hexp_lt
  have hd := ((hf.onOpenDisc.hasDerivAt_evalAt hexp_abs).comp s (Real.hasDerivAt_exp s)).log
    hfr.ne'
  refine hd.congr_deriv ?_
  dsimp only [Function.comp_def]
  rw [tiltedMean_def, mul_comm]

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, `deriv f.fulcrum s` equals
`f.tiltedMean (Real.exp s)`. -/
theorem deriv_fulcrum_eq_tiltedMean {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) :
    deriv f.fulcrum s = f.tiltedMean (Real.exp s) :=
  (hasDerivAt_fulcrum hf hs).deriv

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, `iteratedDeriv 2 f.fulcrum s`
equals `f.tiltedVar (Real.exp s)`. -/
theorem iteratedDeriv_two_fulcrum_eq_tiltedVar {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) :
    iteratedDeriv 2 f.fulcrum s = f.tiltedVar (Real.exp s) := by
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_lt : Real.exp s < R := (Real.exp_lt_exp.mpr hs).trans_eq (Real.exp_log hf.radius_pos)
  have hfr : 0 < f.evalAt (Real.exp s) := hf.evalAt_pos hexp_pos.le hexp_lt
  have hev : deriv f.fulcrum =ᶠ[𝓝 s] fun y ↦ f.tiltedMean (Real.exp y) :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs) fun y hy ↦
      deriv_fulcrum_eq_tiltedMean hf hy
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
  exact ((hasDerivAt_tiltedMean hf.onOpenDisc hexp_pos hexp_lt hfr.ne').comp s
    (Real.hasDerivAt_exp s)).deriv.trans (div_mul_cancel₀ _ hexp_pos.ne')

/-- For a Khinchin series `f` on `[0, R)`, `f.fulcrum` is strictly convex on `Set.Iio (Real.log R)`.
-/
theorem strictConvexOn_fulcrum {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    StrictConvexOn ℝ (Set.Iio (Real.log R)) f.fulcrum := by
  have hset : Set.Iio (Real.log R) = {s : ℝ | Real.exp s < R} := by
    ext s
    rw [Set.mem_Iio, Set.mem_ofPred_eq, ← Real.exp_lt_exp, Real.exp_log hf.radius_pos]
  rw [hset]
  have h2 : HasTwoPosCoeffs f := hf.hasTwoPosCoeffs
  exact strictConvexOn_log_evalAt_exp hf.onOpenDisc

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- Canonical benchmark instance: `exp ℝ` is a Khinchin power series on `[0, 1)`. -/
instance instIsKhinchinExpReal : IsKhinchin (exp ℝ) 1 where
  radius_pos := zero_lt_one
  onOpenDisc := isEntire_exp_real.onOpenDisc 1
  coeff_zero_pos := by simp
  hasTwoPosCoeffs :=
    hasTwoPosCoeffs_iff.mpr ⟨inferInstance, 0, 1, Nat.zero_ne_one, by simp, by simp⟩

/-- Polynomial benchmark witness: `1 + X : ℝ⟦X⟧` is a Khinchin power series on `[0, 1)`. -/
theorem isKhinchin_one_add_X : IsKhinchin (1 + X : ℝ⟦X⟧) 1 := by
  rw [isKhinchin_iff]
  refine ⟨zero_lt_one, onOpenDisc_one.add onOpenDisc_X, inferInstance, ?_, 1, zero_lt_one, ?_⟩
  · simp
  · simp

/-- Non-vacuity witness: there exists a real formal power series `f` and `R > 0` satisfying
`PowerSeries.IsKhinchin f R`. -/
theorem exists_isKhinchin : ∃ (f : ℝ⟦X⟧) (R : ℝ), IsKhinchin f R :=
  ⟨1 + X, 1, isKhinchin_one_add_X⟩

/-- Non-tautology witness: `(1 : ℝ⟦X⟧)` with `R = 1` fails `PowerSeries.IsKhinchin` since it
lacks a second positive coefficient. -/
theorem exists_not_isKhinchin : ∃ (f : ℝ⟦X⟧) (R : ℝ), ¬IsKhinchin f R :=
  ⟨1, 1, fun h ↦ not_hasTwoPosCoeffs_one h.hasTwoPosCoeffs⟩

end PowerSeries
