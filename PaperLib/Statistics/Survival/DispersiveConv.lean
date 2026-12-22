module

public import PaperLib.Statistics.Survival.Orderings
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.PartialSums
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Log-Concave Dispersive Convolution, Di Crescenzo's Theorem, and Exponential Spacings

Dispersive-order preservation under convolution with a log-concave probability density (via
Bobkov's quantile-density concavity theorem and Shaked--Shanthikumar Theorem 3.B.7), usual
stochastic dominance from dispersive order on `[0, ∞)` (Shaked--Shanthikumar Theorem 3.B.13) with
uniform sharpness counterexamples, Di Crescenzo's (1999) probabilistic mean value theorem, and
Rényi's (1953) joint law of consecutive exponential order-statistic spacings.

## Main declarations

- `ProbabilityTheory.IsLogConcavePDF`: nonnegative unit-integral log-concave densities on `ℝ`
  (with uniform, exponential, and Beta/power instances).
- `ProbabilityTheory.concaveOn_quantile_pdf_of_isLogConcavePDF`,
  `ProbabilityTheory.dispersiveLe_conv_of_logConcave`,
  `ProbabilityTheory.dispersiveLe_add_of_indepFun_isLogConcavePDF`: Bobkov's concavity of
  $I_f = f \circ Q_\mu$ on `[0, 1]` and dispersive dilation under convolution.
- `ProbabilityTheory.stochOrderLe_of_dispersiveLe`,
  `ProbabilityTheory.exists_dispersiveLe_nonneg_not_stochOrderLe`: dispersive-to-stochastic bridge
  and sharpness.
- `ProbabilityTheory.diCrescenzoPDF`, `ProbabilityTheory.diCrescenzoMeasure`,
  `ProbabilityTheory.integral_lt_integral_of_stochOrderLe_of_ne`,
  `ProbabilityTheory.isProbabilityMeasure_diCrescenzoMeasure`,
  `ProbabilityTheory.diCrescenzoMeasure_Iio_zero`,
  `ProbabilityTheory.integral_sub_integral_eq_diCrescenzo`: Di Crescenzo's distortion law and
  probabilistic mean value theorem.
- `ProbabilityTheory.consecutiveSpacings`,
  `ProbabilityTheory.map_consecutiveSpacings_pi_expMeasure`,
  `ProbabilityTheory.map_consecutiveSpacings_apply_pi_expMeasure`,
  `ProbabilityTheory.iIndepFun_consecutiveSpacings_pi_expMeasure`,
  `ProbabilityTheory.integral_consecutiveSpacings_pi_expMeasure`,
  `ProbabilityTheory.variance_consecutiveSpacings_pi_expMeasure`: Rényi's joint product law,
  independence, marginals, means, and variances for exponential spacings.

## References

* Suchandan Kayal, *Failure extropy, dynamic failure extropy and their weighted versions*,
  arXiv:2104.13705 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Log-concave probability densities and dispersive convolution -/

section LogConcavePDF

/-- A function `f : ℝ → ℝ` is a log-concave probability density if `0 ≤ f`, `Integrable f`,
`∫ f = 1`, and `x ↦ ENNReal.ofReal (f x)` is `TauCeti.LogConcave`. -/
def IsLogConcavePDF (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 ∧
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional expansion of `IsLogConcavePDF`. -/
theorem isLogConcavePDF_def (f : ℝ → ℝ) : IsLogConcavePDF f ↔
    (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) := by rfl

@[simp, grind =]
theorem isLogConcavePDF_iff {f : ℝ → ℝ} : IsLogConcavePDF f ↔
    (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- Pointwise nonnegativity of an `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.nonneg {f : ℝ → ℝ} (hf : IsLogConcavePDF f) (x : ℝ) : 0 ≤ f x := hf.1 x

/-- Lebesgue integrability of an `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.integrable {f : ℝ → ℝ} (hf : IsLogConcavePDF f) : Integrable f volume :=
  hf.2.1

/-- Unit Lebesgue integral of an `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.integral_eq_one {f : ℝ → ℝ} (hf : IsLogConcavePDF f) : ∫ x, f x = 1 :=
  hf.2.2.1

/-- `ℝ≥0∞`-lifted log-concavity of an `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.logConcave {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) := hf.2.2.2

/-- Weighting Lebesgue measure by an `IsLogConcavePDF` yields a Borel probability measure on `ℝ`. -/
theorem IsLogConcavePDF.isProbabilityMeasure_withDensity {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
      hf.integral_eq_one, ENNReal.ofReal_one]

private theorem isLogConcavePDF_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hmeas : Measurable f)
    (hnn : ∀ x, 0 ≤ f x) (hlc : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (f x)) :
    IsLogConcavePDF f := by
  have hint := TauCeti.MeasureTheory.integrable_of_eq_withDensity hμ hmeas.aemeasurable
    (ae_of_all _ hnn)
  have hm := TauCeti.MeasureTheory.measureReal_withDensity_ofReal (μ := volume) (s := Set.univ)
    (ae_of_all _ hnn) MeasurableSet.univ hmeas.aemeasurable.restrict
  rw [Measure.restrict_univ, ← hμ, probReal_univ] at hm; exact ⟨hnn, hint, hm.symm, hlc⟩

/-- Presentation of `uniformMeasure a b` via its real-valued density `uniformPDFReal a b`. -/
theorem uniformMeasure_eq_withDensity_uniformPDFReal (a b : ℝ) :
    TauCeti.Probability.uniformMeasure a b =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal a b x) :=
  TauCeti.Probability.uniformMeasure_eq_withDensity.trans
    (withDensity_congr_ae (ae_of_all _ TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal))

/-- The real-valued uniform density `uniformPDFReal a b` satisfies `IsLogConcavePDF` for `a < b`. -/
theorem isLogConcavePDF_uniformPDFReal {a b : ℝ} (hab : a < b) :
    IsLogConcavePDF (TauCeti.Probability.uniformPDFReal a b) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hind : (fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal a b x)) =
      (Set.Ioc a b).indicator (fun _ ↦ ENNReal.ofReal (b - a)⁻¹) := by
    ext x; by_cases hx : x ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx, Set.indicator_of_mem hx]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, Set.indicator_of_notMem hx,
        ENNReal.ofReal_zero]
  refine isLogConcavePDF_of_eq_withDensity (uniformMeasure_eq_withDensity_uniformPDFReal a b)
    TauCeti.Probability.measurable_uniformPDFReal (fun x ↦ ?_)
    (hind ▸ (convex_Ioc a b).logConcave_indicator _)
  by_cases hx : x ∈ Set.Ioc a b
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]; positivity
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]

/-- Presentation of `uniformMeasure a b` via the open-interval uniform density on `(a, b)`. -/
theorem uniformMeasure_eq_withDensity_indicator_Ioo (a b : ℝ) :
    TauCeti.Probability.uniformMeasure a b =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((Set.Ioo a b).indicator (fun _ ↦ (b - a)⁻¹) x) := by
  rw [uniformMeasure_eq_withDensity_uniformPDFReal]
  refine withDensity_congr_ae (((volume : Measure ℝ).ae_ne b).mono fun x hxb ↦ ?_)
  dsimp only; by_cases hx : x ∈ Set.Ioo a b
  · rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩, Set.indicator_of_mem hx]
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem (fun hm ↦ hx ⟨hm.1, hm.2.lt_of_ne hxb⟩),
      Set.indicator_of_notMem hx]

/-- The uniform density `(b - a)⁻¹` on `(a, b)` satisfies `IsLogConcavePDF` for `a < b`. -/
theorem isLogConcavePDF_indicator_Ioo_uniform {a b : ℝ} (hab : a < b) :
    IsLogConcavePDF ((Set.Ioo a b).indicator (fun _ ↦ (b - a)⁻¹)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hind : (fun x ↦ ENNReal.ofReal ((Set.Ioo a b).indicator (fun _ ↦ (b - a)⁻¹) x)) =
      (Set.Ioo a b).indicator (fun _ ↦ ENNReal.ofReal (b - a)⁻¹) := by
    ext x; by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
  exact isLogConcavePDF_of_eq_withDensity (uniformMeasure_eq_withDensity_indicator_Ioo a b)
    (measurable_const.indicator measurableSet_Ioo)
    (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
    (hind ▸ (convex_Ioo a b).logConcave_indicator _)

private theorem logConcave_exp_log_sub_mul {r : ℝ} :
    TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (Real.log r - r * x))) := by
  refine TauCeti.logConcave_ofReal_exp_iff.mpr ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : a * (Real.log r - r * x) + b * (Real.log r - r * y) =
      (a + b) * Real.log r - r * (a * x + b * y) := by ring
  rw [hlin, hab, one_mul]

/-- The exponential density `exponentialPDFReal r` satisfies `IsLogConcavePDF` for `0 < r`. -/
theorem isLogConcavePDF_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    IsLogConcavePDF (exponentialPDFReal r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hprod : (fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) =
      (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) *
        (fun x ↦ ENNReal.ofReal (Real.exp (Real.log r - r * x))) := by
    ext x; change exponentialPDF r x = _; rw [exponentialPDF_eq, Pi.mul_apply]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem hx, one_mul, Real.exp_sub, Real.exp_log hr,
        div_eq_mul_inv, ← Real.exp_neg]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero, zero_mul]
  exact isLogConcavePDF_of_eq_withDensity (μ := expMeasure r) rfl (measurable_exponentialPDFReal r)
    (exponentialPDFReal_nonneg hr)
    (hprod ▸ ((convex_Ici 0).logConcave_indicator 1).mul logConcave_exp_log_sub_mul)

/-- Presentation of `expMeasure r` via the open-ray exponential density on `(0, ∞)`. -/
theorem expMeasure_eq_withDensity_indicator_Ioi (r : ℝ) :
    expMeasure r = volume.withDensity fun x ↦
      ENNReal.ofReal ((Set.Ioi 0).indicator (fun x ↦ r * Real.exp (-(r * x))) x) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae (((volume : Measure ℝ).ae_ne 0).mono fun x hx0 ↦ ?_)
  dsimp only; rw [exponentialPDF_eq]; by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · rw [ite_eq_left (le_of_lt hx), Set.indicator_of_mem hx]
  · rw [ite_eq_right (fun h ↦ hx (h.lt_of_ne hx0.symm)), Set.indicator_of_notMem hx]

/-- The open-ray exponential density `(Set.Ioi 0).indicator (fun x ↦ r * Real.exp (-(r * x)))`
satisfies `IsLogConcavePDF` whenever `0 < r`. -/
theorem isLogConcavePDF_indicator_Ioi_exp {r : ℝ} (hr : 0 < r) :
    IsLogConcavePDF ((Set.Ioi 0).indicator (fun x ↦ r * Real.exp (-(r * x)))) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hprod : (fun x ↦ ENNReal.ofReal
      ((Set.Ioi 0).indicator (fun x ↦ r * Real.exp (-(r * x))) x)) =
      (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) *
        (fun x ↦ ENNReal.ofReal (Real.exp (Real.log r - r * x))) := by
    ext x; rw [Pi.mul_apply]; by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul, Real.exp_sub,
        Real.exp_log hr, div_eq_mul_inv, ← Real.exp_neg]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero, zero_mul]
  exact isLogConcavePDF_of_eq_withDensity (expMeasure_eq_withDensity_indicator_Ioi r)
    ((by fun_prop : Measurable fun x : ℝ ↦ r * Real.exp (-(r * x))).indicator measurableSet_Ioi)
    (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
    (hprod ▸ ((convex_Ioi 0).logConcave_indicator 1).mul logConcave_exp_log_sub_mul)

/-- Explicit power-density formula for `betaPDFReal a 1` when `0 < a`. -/
theorem betaPDFReal_one_right {a : ℝ} (ha : 0 < a) (x : ℝ) :
    betaPDFReal a 1 x = (Set.Ioo 0 1).indicator (fun y ↦ a * y ^ (a - 1)) x := by
  have hbeta : beta a 1 = a⁻¹ := by
    unfold beta
    have hposG := (Real.Gamma_pos_of_pos ha).ne'
    rw [Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']; field_simp
  unfold betaPDFReal; by_cases hx : 0 < x ∧ x < 1
  · rw [ite_eq_left hx, Set.indicator_of_mem (hx : x ∈ Set.Ioo 0 1), hbeta, one_div, inv_inv,
      sub_self, Real.rpow_zero, mul_one]
  · rw [ite_eq_right hx, Set.indicator_of_notMem (hx : x ∉ Set.Ioo 0 1)]

/-- The power density `a * x ^ (a - 1)` on `(0, 1)` satisfies `IsLogConcavePDF` for `1 ≤ a`. -/
theorem isLogConcavePDF_indicator_Ioo_rpow {a : ℝ} (ha : 1 ≤ a) :
    IsLogConcavePDF ((Set.Ioo 0 1).indicator (fun x ↦ a * x ^ (a - 1))) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let _ : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha0 zero_lt_one
  have heq : (Set.Ioo 0 1).indicator (fun x ↦ a * x ^ (a - 1)) = betaPDFReal a 1 :=
    funext fun x ↦ (betaPDFReal_one_right ha0 x).symm
  refine isLogConcavePDF_of_eq_withDensity (μ := betaMeasure a 1)
    (by rw [heq]; exact TauCeti.Probability.betaMeasure_eq_withDensity_ofReal a 1)
    (by rw [heq]; exact measurable_betaPDFReal a 1)
    (fun x ↦ by rw [heq]; exact TauCeti.Probability.betaPDFReal_nonneg ha0 zero_lt_one x)
    (TauCeti.logConcave_def.mpr fun x y u v hu hv huv ↦ ?_)
  rcases hu.eq_or_lt with rfl | hu_pos
  · obtain rfl : v = 1 := by linarith
    simp
  rcases hv.eq_or_lt with rfl | hv_pos
  · obtain rfl : u = 1 := by linarith
    simp
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · have hz : u • x + v • y ∈ Set.Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hx hy hu hv huv
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz]
      have hfx : 0 < a * x ^ (a - 1) := mul_pos ha0 (Real.rpow_pos_of_pos hx.1 _)
      have hfy : 0 < a * y ^ (a - 1) := mul_pos ha0 (Real.rpow_pos_of_pos hy.1 _)
      rw [ENNReal.ofReal_rpow_of_pos hfx, ENNReal.ofReal_rpow_of_pos hfy,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hfx.le u)]
      refine ENNReal.ofReal_le_ofReal ?_
      have halg : (a * x ^ (a - 1)) ^ u * (a * y ^ (a - 1)) ^ v =
          a * (x ^ u * y ^ v) ^ (a - 1) := by
        rw [Real.mul_rpow ha0.le (Real.rpow_nonneg hx.1.le _),
          Real.mul_rpow ha0.le (Real.rpow_nonneg hy.1.le _), ← Real.rpow_mul hx.1.le,
          ← Real.rpow_mul hy.1.le, Real.mul_rpow (Real.rpow_nonneg hx.1.le _)
          (Real.rpow_nonneg hy.1.le _), ← Real.rpow_mul hx.1.le, ← Real.rpow_mul hy.1.le,
          show (a - 1) * u = u * (a - 1) by ring, show (a - 1) * v = v * (a - 1) by ring,
          show a ^ u * x ^ (u * (a - 1)) * (a ^ v * y ^ (v * (a - 1))) =
            (a ^ u * a ^ v) * (x ^ (u * (a - 1)) * y ^ (v * (a - 1))) by ring,
          ← Real.rpow_add ha0, huv, Real.rpow_one]
      rw [halg]
      have hamgm : x ^ u * y ^ v ≤ u • x + v • y := by
        simpa only [smul_eq_mul] using
          Real.geom_mean_le_arith_mean2_weighted hu hv hx.1.le hy.1.le huv
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg hy.1.le _)) hamgm (sub_nonneg.mpr ha)) ha0.le
    · rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hv_pos,
        mul_zero]; simp
  · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hu_pos,
      zero_mul]; simp

/-- The `Beta(a, 1)` density `betaPDFReal a 1` satisfies `IsLogConcavePDF` for `1 ≤ a`. -/
theorem isLogConcavePDF_betaPDFReal_one_right {a : ℝ} (ha : 1 ≤ a) :
    IsLogConcavePDF (betaPDFReal a 1) := by
  have heq : betaPDFReal a 1 = (Set.Ioo 0 1).indicator (fun x ↦ a * x ^ (a - 1)) :=
    funext (betaPDFReal_one_right (zero_lt_one.trans_le ha))
  exact heq ▸ isLogConcavePDF_indicator_Ioo_rpow ha

/-! #### Private analytic helpers for Bobkov quantile-density concavity -/

private theorem finite_sdiff_interior_of_convex {S : Set ℝ} (hS : Convex ℝ S) :
    (S \ interior S).Finite := by
  by_cases hsub : (S \ interior S).Subsingleton
  · exact hsub.finite
  · obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hsub
    have hmid : ∀ {u v w : ℝ}, u ∈ S → w ∈ S → u < v → v < w → v ∈ interior S :=
      fun {u v w} hu hw huv hvw ↦ mem_interior.mpr
        ⟨Set.Ioo u w, Set.Ioo_subset_Icc_self.trans (hS.ordConnected.out hu hw),
          isOpen_Ioo, ⟨huv, hvw⟩⟩
    set a := min x y; set b := max x y
    have ha : a ∈ S \ interior S := by rcases min_cases x y with ⟨h, -⟩ | ⟨h, -⟩ <;> simpa [a, h]
    have hb : b ∈ S \ interior S := by rcases max_cases x y with ⟨h, -⟩ | ⟨h, -⟩ <;> simpa [b, h]
    have hab : a < b := min_lt_max.mpr hxy
    refine ({a, b} : Set ℝ).toFinite.subset fun c hc ↦ ?_
    rcases lt_trichotomy c a with hca | rfl | hac
    · exact (ha.2 (hmid hc.1 hb.1 hca hab)).elim
    · exact Or.inl rfl
    · rcases lt_trichotomy c b with hcb | rfl | hbc
      · exact (hc.2 (hmid ha.1 hb.1 hac hcb)).elim
      · exact Or.inr rfl
      · exact (hb.2 (hmid ha.1 hc.1 hab hbc)).elim

private theorem convexOn_neg_log_of_isLogConcavePDF {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    ConvexOn ℝ {x : ℝ | 0 < f x} (fun x ↦ -Real.log (f x)) := by
  have hsupp : Function.support (fun x ↦ ENNReal.ofReal (f x)) = {x : ℝ | 0 < f x} := by
    ext x; simp [Function.mem_support, ENNReal.ofReal_eq_zero, not_le]
  have hconv : Convex ℝ {x : ℝ | 0 < f x} := hsupp ▸ hf.logConcave.convex_support
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  have hz : 0 < f (a • x + b • y) := hconv hx hy ha hb hab
  have hle := hf.logConcave.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
  rw [ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_rpow_of_pos hy,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le a), ENNReal.ofReal_le_ofReal_iff hz.le] at hle
  have hlog := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy b)) hle
  rw [Real.log_mul (Real.rpow_pos_of_pos hx a).ne' (Real.rpow_pos_of_pos hy b).ne',
    Real.log_rpow hx, Real.log_rpow hy] at hlog
  simp only [smul_eq_mul] at hlog ⊢; linarith

private theorem concaveOn_of_hasDerivWithinAt_Ioi_antitone {s : Set ℝ} {g g' : ℝ → ℝ}
    (hs : Convex ℝ s) (hg_cont : ContinuousOn g s)
    (hg' : ∀ u ∈ s, HasDerivWithinAt g (g' u) (Set.Ioi u) u) (hanti : AntitoneOn g' s) :
    ConcaveOn ℝ s g := by
  refine concaveOn_of_slope_anti_adjacent hs fun {x y z} hx hz hxy hyz ↦ ?_
  have hxz_sub : Set.Icc x z ⊆ s := hs.ordConnected.out hx hz
  have hxy_sub : Set.Icc x y ⊆ s := (Set.Icc_subset_Icc_right hyz.le).trans hxz_sub
  have hyz_sub : Set.Icc y z ⊆ s := (Set.Icc_subset_Icc_left hxy.le).trans hxz_sub
  have hy : y ∈ s := hxz_sub ⟨hxy.le, hyz.le⟩
  have h1 : g x + g' y * (y - x) ≤ g y :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun u ↦ g x + g' y * (u - x)) (f' := fun _ ↦ g' y) (B := g) (B' := g') (by fun_prop)
      (fun u _ ↦ (((hasDerivAt_id u).sub_const x).const_mul (g' y) |>.const_add (g x)
        |>.congr_deriv (by ring)).hasDerivWithinAt) (by simp) (hg_cont.mono hxy_sub)
      (fun u hu ↦ hasDerivWithinAt_Ioi_iff_Ici.mp (hg' u (hxy_sub (Set.Ico_subset_Icc_self hu))))
      (fun u hu ↦ hanti (hxy_sub (Set.Ico_subset_Icc_self hu)) hy hu.2.le) ⟨hxy.le, le_rfl⟩
  have h2 : g z ≤ g y + g' y * (z - y) :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := g) (f' := g') (B := fun u ↦ g y + g' y * (u - y)) (B' := fun _ ↦ g' y)
      (hg_cont.mono hyz_sub)
      (fun u hu ↦ hasDerivWithinAt_Ioi_iff_Ici.mp (hg' u (hyz_sub (Set.Ico_subset_Icc_self hu))))
      (by simp) (by fun_prop)
      (fun u _ ↦ (((hasDerivAt_id u).sub_const y).const_mul (g' y) |>.const_add (g y)
        |>.congr_deriv (by ring)).hasDerivWithinAt)
      (fun u hu ↦ hanti hy (hyz_sub (Set.Ico_subset_Icc_self hu)) hu.1) ⟨hyz.le, le_rfl⟩
  have h1' : g' y ≤ (g y - g x) / (y - x) := (le_div_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)
  have h2' : (g z - g y) / (z - y) ≤ g' y := (div_le_iff₀ (sub_pos.mpr hyz)).mpr (by linarith)
  exact h2'.trans h1'

private theorem concaveOn_Icc_of_concaveOn_Ioo {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Ioo 0 1) g) (hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g u)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) : ConcaveOn ℝ (Set.Icc 0 1) g := by
  refine concaveOn_of_slope_anti_adjacent (convex_Icc 0 1) fun {x y z} hx hz hxy hyz ↦ ?_
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · rcases hz.2.eq_or_lt with rfl | hz1
    · rw [hg0, hg1, sub_zero, sub_zero, zero_sub, neg_div]
      exact (neg_nonpos.mpr (div_nonneg (hnn y hy) (by linarith [hy.2]))).trans
        (div_nonneg (hnn y hy) hy.1.le)
    · have htend : Tendsto (fun w : ℝ ↦ g y / (y - w)) (𝓝[>] 0) (𝓝 ((g y - g 0) / (y - 0))) := by
        rw [hg0, sub_zero, sub_zero]
        have hc : ContinuousAt (fun w : ℝ ↦ g y / (y - w)) 0 :=
          continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith [hy.1])
        simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with w hw
      exact (hg.slope_anti_adjacent ⟨hw.1, hw.2.trans hy.2⟩ ⟨hy.1.trans hyz, hz1⟩ hw.2 hyz).trans
        (div_le_div_of_nonneg_right (by linarith [hnn w ⟨hw.1, hw.2.trans hy.2⟩])
          (by linarith [hw.2]))
  · rcases hz.2.eq_or_lt with rfl | hz1
    · have htend : Tendsto (fun w : ℝ ↦ -g y / (w - y)) (𝓝[<] 1) (𝓝 ((g 1 - g y) / (1 - y))) := by
        rw [hg1, zero_sub]
        have hc : ContinuousAt (fun w : ℝ ↦ -g y / (w - y)) 1 :=
          continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by linarith [hy.2])
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto htend tendsto_const_nhds ?_
      filter_upwards [Ioo_mem_nhdsLT hy.2] with w hw
      exact (div_le_div_of_nonneg_right (by linarith [hnn w ⟨hy.1.trans hw.1, hw.2⟩])
        (by linarith [hw.1])).trans
        (hg.slope_anti_adjacent ⟨hx0, hxy.trans hy.2⟩ ⟨hy.1.trans hw.1, hw.2⟩ hxy hw.1)
    · exact hg.slope_anti_adjacent ⟨hx0, hxy.trans hy.2⟩ ⟨hy.1.trans hyz, hz1⟩ hxy hyz

private theorem integral_comp_le_of_concaveOn_Icc {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc 0 1) g) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    {u : α → ℝ} (hu_mem : ∀ y, u y ∈ Set.Icc (0 : ℝ) 1)
    (hu_int : Integrable u ν) (hgu_int : Integrable (fun y ↦ g (u y)) ν) :
    ∫ y, g (u y) ∂ν ≤ g (∫ y, u y ∂ν) := by
  set m : ℝ := ∫ y, u y ∂ν
  have hm0 : 0 ≤ m := integral_nonneg fun y ↦ (hu_mem y).1
  have hm1 : m ≤ 1 :=
    (integral_mono hu_int (integrable_const 1) fun y ↦ (hu_mem y).2).trans_eq (by simp)
  rcases hm0.eq_or_lt with hm_eq0 | hm_pos
  · have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ (hu_mem y).1) hu_int).mp hm_eq0.symm
    have hgae : (fun y ↦ g (u y)) =ᵐ[ν] fun _ ↦ (0 : ℝ) :=
      hae.mono fun y (hy : u y = 0) ↦ by dsimp only; rw [hy, hg0]
    rw [integral_congr_ae hgae, integral_zero, ← hm_eq0, hg0]
  rcases hm1.eq_or_lt with hm_eq1 | hm_lt1
  · have hsub_int : Integrable (fun y ↦ 1 - u y) ν := (integrable_const 1).sub hu_int
    have hsub_zero : ∫ y, (1 - u y) ∂ν = 0 := by
      rw [integral_sub (integrable_const 1) hu_int, integral_const]; simp [m, hm_eq1]
    have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.mpr (hu_mem y).2)
      hsub_int).mp hsub_zero
    have hgae : (fun y ↦ g (u y)) =ᵐ[ν] fun _ ↦ (0 : ℝ) :=
      hae.mono fun y (hy : 1 - u y = 0) ↦ by dsimp only; rw [show u y = 1 by linarith, hg1]
    rw [integral_congr_ae hgae, integral_zero, hm_eq1, hg1]
  · have hm_int : m ∈ interior (Set.Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ⟨hm_pos, hm_lt1⟩
    have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hm_pos.le, hm_lt1.le⟩
    set c : ℝ := derivWithin g (Set.Ioi m) m
    have hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ g m + c * (t - m) := fun t ht ↦ by
      rcases lt_trichotomy t m with htm | rfl | hmt
      · have hlr := hg.neg.leftDeriv_le_rightDeriv_of_mem_interior hm_int
        rw [derivWithin.neg, derivWithin.neg, neg_le_neg_iff] at hlr
        have hlt := hlr.trans (hg.leftDeriv_le_slope ht hm_Icc htm
          (by simpa using (hg.neg.differentiableWithinAt_Iio_of_mem_interior hm_int).neg))
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htm)] at hlt; linarith
      · simp
      · have hsl := hg.slope_le_rightDeriv hm_Icc ht hmt
          (by simpa using (hg.neg.differentiableWithinAt_Ioi_of_mem_interior hm_int).neg)
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hmt)] at hsl; linarith
    have hsub_u : Integrable (fun y ↦ u y - m) ν := hu_int.sub (integrable_const m)
    calc ∫ y, g (u y) ∂ν ≤ ∫ y, (g m + c * (u y - m)) ∂ν :=
          integral_mono hgu_int ((integrable_const (g m)).add (hsub_u.const_mul c))
            fun y ↦ hsupp (u y) (hu_mem y)
      _ = g m := by
          rw [integral_add (integrable_const (g m)) (hsub_u.const_mul c),
            integral_const_mul, integral_sub hu_int (integrable_const m)]; simp [m]

private theorem mul_exp_le_one_of_Ioc_sub {U : Set ℝ} {f₀ φ : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hsub : Set.Ioc a b ⊆ U) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₀_exp : ∀ x ∈ U, f₀ x = Real.exp (-φ x)) (hf₀_int : Integrable f₀ volume)
    (hf₀_one : ∫ x, f₀ x = 1) (hbound : ∀ t ∈ Set.Ioc a b, Real.exp (-φ t) ≥ c) :
    (b - a) * c ≤ 1 := by
  have hc_le : ∀ t ∈ Set.Ioc a b, c ≤ f₀ t := fun t ht ↦ hf₀_exp t (hsub ht) ▸ hbound t ht
  have hint_le := (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    hf₀_int.integrableOn measurableSet_Ioc hc_le).trans
    (setIntegral_le_integral hf₀_int (ae_of_all _ hf₀_nn))
  rw [hf₀_one, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le] at hint_le
  linarith

private theorem exists_upperBound_of_convexOn_neg_log {U : Set ℝ} {f₀ φ : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty) (hφU : ConvexOn ℝ U φ)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_pos : ∀ x ∈ U, 0 < f₀ x)
    (hf₀_zero : ∀ x ∉ U, f₀ x = 0) (hf₀_exp : ∀ x ∈ U, f₀ x = Real.exp (-φ x))
    (hf₀_cont : ContinuousOn f₀ U) (hf₀_int : Integrable f₀ volume) (hf₀_one : ∫ x, f₀ x = 1) :
    ∃ M, ∀ x, f₀ x ≤ M := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  set δ : ℝ := ε / 2; have hδ_def : δ = ε / 2 := rfl; have hδ : 0 < δ := half_pos hε
  have hK_sub : Set.Icc (x₀ - δ) (x₀ + δ) ⊆ U := fun x hx ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ_def])
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf₀_cont.mono hK_sub)
  refine ⟨max (max M₁ (f₀ x₀)) ((2 / δ) ^ 2 / f₀ x₀), fun x ↦ ?_⟩
  by_cases hxU : x ∈ U
  · by_cases hxK : x ∈ Set.Icc (x₀ - δ) (x₀ + δ)
    · exact (le_of_abs_le (hM₁ x hxK)).trans ((le_max_left M₁ _).trans (le_max_left _ _))
    · by_cases hle0 : f₀ x ≤ f₀ x₀
      · exact hle0.trans ((le_max_right M₁ _).trans (le_max_left _ _))
      · push Not at hle0
        have hφ_le : φ x ≤ φ x₀ := by
          have h := Real.log_le_log (hf₀_pos x₀ hx₀) hle0.le
          rw [hf₀_exp x₀ hx₀, hf₀_exp x hxU, Real.log_exp, Real.log_exp] at h; linarith
        set c : ℝ := Real.exp (-(φ x₀ + φ x) / 2)
        have hc_pos : 0 < c := Real.exp_pos _
        have hc_sq : c ^ 2 = f₀ x₀ * f₀ x := by
          rw [sq, ← Real.exp_add, hf₀_exp x₀ hx₀, hf₀_exp x hxU, ← Real.exp_add]; congr 1; ring
        have hmul_le : (δ / 2) * c ≤ 1 := by
          rcases lt_or_gt_of_ne (fun h : x = x₀ ↦ hxK (by rw [h]; constructor <;> linarith))
            with hlt | hgt
          · have hxδ : x < x₀ - δ := by
              by_contra hge; exact hxK ⟨not_lt.mp hge, hlt.le.trans (by linarith)⟩
            have hhalf := mul_exp_le_one_of_Ioc_sub (a := x) (b := (x + x₀) / 2) (c := c)
              (by linarith) ((Set.Ioc_subset_Icc_self.trans
                (Set.Icc_subset_Icc_right (by linarith))).trans
                (hU_conv.ordConnected.out hxU hx₀)) hf₀_nn hf₀_exp hf₀_int hf₀_one
              fun t ht ↦ Real.exp_le_exp.mpr (by
                have hlen : 0 < x₀ - x := by linarith
                have hθ0 : 0 ≤ (x₀ - t) / (x₀ - x) := div_nonneg (by linarith [ht.2]) hlen.le
                have hθ1 : 0 ≤ (t - x) / (x₀ - x) := div_nonneg (by linarith [ht.1]) hlen.le
                have hcomb := hφU.2 hxU hx₀ hθ0 hθ1 (by field_simp; ring)
                have hpt : ((x₀ - t) / (x₀ - x)) • x + ((t - x) / (x₀ - x)) • x₀ = t := by
                  simp only [smul_eq_mul]; field_simp; ring
                rw [hpt] at hcomb; simp only [smul_eq_mul] at hcomb
                have hge : 1 / 2 ≤ (x₀ - t) / (x₀ - x) :=
                  (le_div_iff₀ hlen).mpr (by linarith [ht.2])
                rw [show (t - x) / (x₀ - x) = 1 - (x₀ - t) / (x₀ - x) by field_simp; ring] at hcomb
                nlinarith)
            nlinarith
          · have hxδ : x₀ + δ < x := by
              by_contra hle; exact hxK ⟨(by linarith : x₀ - δ ≤ x₀).trans hgt.le, not_lt.mp hle⟩
            have hhalf := mul_exp_le_one_of_Ioc_sub (a := (x₀ + x) / 2) (b := x) (c := c)
              (by linarith) ((Set.Ioc_subset_Icc_self.trans
                (Set.Icc_subset_Icc_left (by linarith))).trans
                (hU_conv.ordConnected.out hx₀ hxU)) hf₀_nn hf₀_exp hf₀_int hf₀_one
              fun t ht ↦ Real.exp_le_exp.mpr (by
                have hlen : 0 < x - x₀ := by linarith
                have hθ0 : 0 ≤ (x - t) / (x - x₀) := div_nonneg (by linarith [ht.2]) hlen.le
                have hθ1 : 0 ≤ (t - x₀) / (x - x₀) := div_nonneg (by linarith [ht.1]) hlen.le
                have hcomb := hφU.2 hx₀ hxU hθ0 hθ1 (by field_simp; ring)
                have hpt : ((x - t) / (x - x₀)) • x₀ + ((t - x₀) / (x - x₀)) • x = t := by
                  simp only [smul_eq_mul]; field_simp; ring
                rw [hpt] at hcomb; simp only [smul_eq_mul] at hcomb
                have hge : 1 / 2 ≤ (t - x₀) / (x - x₀) :=
                  (le_div_iff₀ hlen).mpr (by linarith [ht.1])
                rw [show (x - t) / (x - x₀) = 1 - (t - x₀) / (x - x₀) by field_simp; ring] at hcomb
                nlinarith)
            nlinarith
        have hsq_le : ((δ / 2) * c) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hδ.le hc_pos.le]
        have hprod_le : f₀ x₀ * f₀ x ≤ (2 / δ) ^ 2 := by
          have h1 : (δ / 2) ^ 2 * (f₀ x₀ * f₀ x) ≤ 1 := by
            linear_combination hsq_le - (δ / 2) ^ 2 * hc_sq
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos hδ)]
          have h2 : f₀ x₀ * f₀ x * δ ^ 2 = (2 : ℝ) ^ 2 * ((δ / 2) ^ 2 * (f₀ x₀ * f₀ x)) := by ring
          linarith
        exact ((le_div_iff₀' (hf₀_pos x₀ hx₀)).mpr hprod_le).trans (le_max_right _ _)
  · rw [hf₀_zero x hxU]; exact (hf₀_nn x₀).trans ((le_max_right M₁ _).trans (le_max_left _ _))

private theorem cdf_strictMonoOn_and_mem_Ioo_iff {U : Set ℝ} {f₀ : ℝ → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty)
    (hf₀_meas : Measurable f₀) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_pos : ∀ x ∈ U, 0 < f₀ x)
    (hf₀_zero : ∀ x ∉ U, f₀ x = 0) (hf₀_cont : ContinuousOn f₀ U) (hf₀_int : Integrable f₀ volume)
    (hμ_eq : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :
    StrictMonoOn (cdf μ) U ∧ ∀ x, cdf μ x ∈ Set.Ioo (0 : ℝ) 1 ↔ x ∈ U := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  have hcdf_inc : ∀ {a b : ℝ}, a ∈ U → b ∈ U → a < b → cdf μ a < cdf μ b := fun {a b} ha hb hab ↦ by
    rw [← sub_pos, TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ_eq
      hf₀_meas.aemeasurable (ae_of_all _ hf₀_nn), intervalIntegral.integral_of_le hab.le]
    obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
      (hf₀_cont.mono (hU_conv.ordConnected.out ha hb))
    have hpos : 0 < ∫ _ in Set.Ioc a b, f₀ x_min := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]
      exact mul_pos (sub_pos.mpr hab) (hf₀_pos x_min (hU_conv.ordConnected.out ha hb hx_min))
    exact hpos.trans_le (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf₀_int.integrableOn measurableSet_Ioc fun t ht ↦ hmin (Set.Ioc_subset_Icc_self ht))
  refine ⟨fun _ ha _ hb hab ↦ hcdf_inc ha hb hab, fun x ↦ ⟨fun hx ↦ by_contra fun hxU ↦ ?_,
    fun hxU ↦ ?_⟩⟩
  · rcases lt_or_gt_of_ne (fun h : x = x₀ ↦ hxU (h ▸ hx₀)) with hlt | hgt
    · have hzero : μ (Set.Iic x) = 0 := by
        rw [hμ_eq, withDensity_apply _ measurableSet_Iic]
        exact setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ by
          rw [hf₀_zero t (fun htU ↦ hxU (hU_conv.ordConnected.out htU hx₀ ⟨ht, hlt.le⟩)),
            ENNReal.ofReal_zero]; rfl
      rw [cdf_eq_real, measureReal_def, hzero, ENNReal.toReal_zero] at hx; exact hx.1.false
    · have hzero : μ (Set.Ioi x) = 0 := by
        rw [hμ_eq, withDensity_apply _ measurableSet_Ioi]
        exact setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ by
          rw [hf₀_zero t (fun htU ↦ hxU (hU_conv.ordConnected.out hx₀ htU ⟨hgt.le, ht.le⟩)),
            ENNReal.ofReal_zero]; rfl
      have hone := Measure.measureReal_Ioi_eq_one_sub_cdf μ x
      rw [measureReal_def, hzero, ENNReal.toReal_zero] at hone; linarith [hx.2]
  · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have hx1 : x - r / 2 ∈ U := hrU (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hx2 : x + r / 2 ∈ U := hrU (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨(cdf_nonneg μ (x - r / 2)).trans_lt (hcdf_inc hx1 hxU (by linarith)),
      (hcdf_inc hxU hx2 (by linarith)).trans_le (cdf_le_one μ (x + r / 2))⟩

private theorem exists_logConcaveRep {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : IsLogConcavePDF f) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    ∃ U f₀ I_f M, IsOpen U ∧ Convex ℝ U ∧ Measurable f₀ ∧ (∀ x, 0 ≤ f₀ x) ∧ (∀ x, f₀ x ≤ M) ∧
      (∀ x ∈ U, 0 < f₀ x) ∧ (∀ x ∈ U, f₀ x = f x) ∧
      (μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u ∈ U) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt μ.quantile (1 / I_f u) u) ∧
      (∀ u, I_f u = if u ∈ Set.Ioo (0 : ℝ) 1 then f (μ.quantile u) else 0) ∧
      ContinuousOn I_f (Set.Ioo 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) I_f ∧
      (∀ x, I_f (cdf μ x) = f₀ x) := by
  let _ : IsProbabilityMeasure μ := hμ ▸ hf.isProbabilityMeasure_withDensity
  let _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  set S : Set ℝ := {x : ℝ | 0 < f x}
  have hφS : ConvexOn ℝ S (fun x ↦ -Real.log (f x)) := convexOn_neg_log_of_isLogConcavePDF hf
  set U : Set ℝ := interior S; have hU_open : IsOpen U := isOpen_interior
  have hU_conv : Convex ℝ U := hφS.1.interior; have hU_int : interior U = U := hU_open.interior_eq
  set φ : ℝ → ℝ := fun x ↦ -Real.log (f x)
  have hφU : ConvexOn ℝ U φ := hφS.subset interior_subset hU_conv
  have hφ_cont : ContinuousOn φ U := by simpa only [hU_int] using ConvexOn.continuousOn_interior hφU
  set f₀ : ℝ → ℝ := U.indicator f
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun x ↦ Set.indicator_nonneg (fun y _ ↦ hf.nonneg y) x
  have hf₀_eq_f : ∀ x ∈ U, f₀ x = f x := fun x hx ↦ Set.indicator_of_mem hx f
  have hf₀_eq_zero : ∀ x ∉ U, f₀ x = 0 := fun x hx ↦ Set.indicator_of_notMem hx f
  have hf₀_pos : ∀ x ∈ U, 0 < f₀ x := fun x hx ↦ by rw [hf₀_eq_f x hx]; exact interior_subset hx
  have hf₀_exp : ∀ x ∈ U, f₀ x = Real.exp (-φ x) := fun x hx ↦ by
    rw [hf₀_eq_f x hx, neg_neg, Real.exp_log (interior_subset hx)]
  have hf₀_cont : ContinuousOn f₀ U :=
    (Real.continuous_exp.comp_continuousOn hφ_cont.neg).congr fun x hx ↦ hf₀_exp x hx
  have hf₀_meas : Measurable f₀ := measurable_of_Ioi fun a ↦ by
    rcases lt_or_ge a 0 with ha | ha
    · rw [show f₀ ⁻¹' Set.Ioi a = Set.univ from
        Set.eq_univ_of_forall fun x ↦ ha.trans_le (hf₀_nn x)]; exact MeasurableSet.univ
    · rw [show f₀ ⁻¹' Set.Ioi a = U ∩ f₀ ⁻¹' Set.Ioi a by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
        exact ⟨fun h ↦ ⟨by_contra fun hx ↦ by rw [hf₀_eq_zero x hx] at h; linarith, h⟩, And.right⟩]
      exact (hf₀_cont.isOpen_inter_preimage hU_open isOpen_Ioi).measurableSet
  have hf₀_ae : f₀ =ᵐ[volume] f := by
    have hnull : volume {x : ℝ | ¬ x ∉ S \ U} = 0 := by
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using
        (finite_sdiff_interior_of_convex hφS.1).measure_zero volume
    filter_upwards [ae_iff.mpr hnull] with x hx
    by_cases hxU : x ∈ U
    · exact hf₀_eq_f x hxU
    · rw [hf₀_eq_zero x hxU]
      exact (le_antisymm (not_lt.mp fun hs ↦ hx ⟨hs, hxU⟩) (hf.nonneg x)).symm
  have hf₀_int : Integrable f₀ volume := hf.integrable.congr hf₀_ae.symm
  have hf₀_one : ∫ x, f₀ x = 1 := (integral_congr_ae hf₀_ae).trans hf.integral_eq_one
  have hμ_eq : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x) :=
    hμ.trans (withDensity_congr_ae (hf₀_ae.symm.mono fun _ hx ↦ congrArg ENNReal.ofReal hx))
  have hU_ne : U.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp only [fun x ↦ hf₀_eq_zero x (by simp [hemp]), integral_zero] at hf₀_one
    exact zero_ne_one hf₀_one
  obtain ⟨M, hf₀_bound⟩ := exists_upperBound_of_convexOn_neg_log hU_open hU_conv hU_ne hφU
    hf₀_nn hf₀_pos hf₀_eq_zero hf₀_exp hf₀_cont hf₀_int hf₀_one
  obtain ⟨hcdf_strict, hcdf_mem_iff⟩ := cdf_strictMonoOn_and_mem_Ioo_iff hU_open hU_conv hU_ne
    hf₀_meas hf₀_nn hf₀_pos hf₀_eq_zero hf₀_cont hf₀_int hμ_eq
  have hcdf_deriv : ∀ x ∈ U, HasDerivAt (cdf μ) (f₀ x) x := fun x hxU ↦
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ_eq hf₀_meas.aemeasurable
      (ae_of_all _ hf₀_nn) (hf₀_cont.continuousAt (hU_open.mem_nhds hxU))
  have hQ_mem : ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u ∈ U := fun u hu ↦
    (hcdf_mem_iff (μ.quantile u)).mp (by rwa [Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2])
  have hpre_eq : cdf μ ⁻¹' Set.Ioo (0 : ℝ) 1 = U := Set.ext hcdf_mem_iff
  have hQ_cont : ContinuousOn μ.quantile (Set.Ioo 0 1) :=
    Measure.continuousOn_quantile μ (hpre_eq ▸ hcdf_strict)
  set I_f : ℝ → ℝ := fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then f (μ.quantile u) else 0
  have hI_eq_f₀ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, I_f u = f₀ (μ.quantile u) := fun u hu ↦ by
    dsimp only [I_f]; rw [ite_eq_left hu, (hf₀_eq_f _ (hQ_mem u hu)).symm]
  have hI_cont : ContinuousOn I_f (Set.Ioo 0 1) :=
    (hf₀_cont.comp hQ_cont hQ_mem).congr fun u hu ↦ hI_eq_f₀ u hu
  have hQ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt μ.quantile (1 / I_f u) u := fun u hu ↦ by
    rw [hI_eq_f₀ u hu, one_div]
    exact HasDerivAt.of_local_left_inverse (hQ_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
      (hcdf_deriv _ (hQ_mem u hu)) (hf₀_pos _ (hQ_mem u hu)).ne'
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ hv ↦
        Measure.cdf_quantile_of_noAtoms μ hv.1 hv.2)
  have hI_rderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt I_f (-derivWithin φ (Set.Ioi (μ.quantile u)) (μ.quantile u))
        (Set.Ioi u) u := fun u hu ↦ by
    have he := (hφU.hasDerivWithinAt_rightDeriv_of_mem_interior (hU_int.symm ▸ hQ_mem u hu)).neg.exp
    rw [show ((-φ) (μ.quantile u)) = -φ (μ.quantile u) from rfl,
      ← hf₀_exp _ (hQ_mem u hu), mul_comm (f₀ (μ.quantile u))] at he
    have hf₀_rd := he.congr_of_eventuallyEq
      (nhdsWithin_le_nhds (Filter.eventually_of_mem (hU_open.mem_nhds (hQ_mem u hu)) hf₀_exp))
      (hf₀_exp _ (hQ_mem u hu))
    have hcomp : HasDerivWithinAt (f₀ ∘ μ.quantile)
        (-derivWithin φ (Set.Ioi (μ.quantile u)) (μ.quantile u)) (Set.Ioi u ∩ Set.Ioo 0 1) u :=
      (hf₀_rd.comp u (hI_eq_f₀ u hu ▸ (hQ_deriv u hu).hasDerivWithinAt)
        fun v (hv : v ∈ Set.Ioi u ∩ Set.Ioo 0 1) ↦
          Measure.strictMonoOn_quantile_of_noAtoms μ hu hv.2 hv.1).congr_deriv
        (by have hpos := (hf₀_pos _ (hQ_mem u hu)).ne'; field_simp)
    refine (hcomp.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
      (nhdsWithin_le_nhds (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hI_eq_f₀))
      (hI_eq_f₀ u hu)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hu)]
      with v hv1 hv2 using ⟨hv1, hv2⟩
  have hI_conc : ConcaveOn ℝ (Set.Icc 0 1) I_f :=
    concaveOn_Icc_of_concaveOn_Ioo
      (concaveOn_of_hasDerivWithinAt_Ioi_antitone (convex_Ioo 0 1) hI_cont hI_rderiv
        fun u hu v hv huv ↦ neg_le_neg (hφU.monotoneOn_rightDeriv (hU_int.symm ▸ hQ_mem u hu)
          (hU_int.symm ▸ hQ_mem v hv) (Measure.monotoneOn_quantile μ hu hv huv)))
      (fun u hu ↦ by rw [hI_eq_f₀ u hu]; exact (hf₀_pos _ (hQ_mem u hu)).le)
      (by simp [I_f]) (by simp [I_f])
  have hI_cdf : ∀ x, I_f (cdf μ x) = f₀ x := fun x ↦ by
    by_cases hxU : x ∈ U
    · have hmem : cdf μ x ∈ Set.Ioo (0 : ℝ) 1 := (hcdf_mem_iff x).mpr hxU
      rw [hI_eq_f₀ _ hmem, Measure.quantile_cdf μ (hpre_eq ▸ hcdf_strict) hmem]
    · dsimp only [I_f]; rw [ite_eq_right (fun hm ↦ hxU ((hcdf_mem_iff x).mp hm)), hf₀_eq_zero x hxU]
  exact ⟨U, f₀, I_f, M, hU_open, hU_conv, hf₀_meas, hf₀_nn, hf₀_bound, hf₀_pos, hf₀_eq_f,
    hμ_eq, hQ_mem, hQ_deriv, fun _ ↦ rfl, hI_cont, hI_conc, hI_cdf⟩

/-- **Bobkov's quantile-density concavity theorem:** if `f : ℝ → ℝ` satisfies `IsLogConcavePDF f`
and `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`, then the quantile-density function
`u ↦ if u ∈ Ioo 0 1 then f (μ.quantile u) else 0` is concave on `[0, 1]`. -/
theorem concaveOn_quantile_pdf_of_isLogConcavePDF {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : IsLogConcavePDF f) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then f (μ.quantile u) else 0) := by
  obtain ⟨_, _, I_f, _, _, _, _, _, _, _, _, _, _, _, hI_def, _, hI_conc, _⟩ :=
    exists_logConcaveRep hf hμ
  simpa only [funext hI_def] using hI_conc

/-- **Dispersive dilation under left convolution with a log-concave density:** if `f : ℝ → ℝ`
satisfies `IsLogConcavePDF f`, `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`, and `ν` is
any Borel probability measure on `ℝ`, then `DispersiveLe μ (ν ∗ μ)`. -/
theorem dispersiveLe_conv_left_of_isLogConcavePDF {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : IsLogConcavePDF f) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    DispersiveLe μ (ν ∗ μ) := by
  let _ : IsProbabilityMeasure μ := hμ ▸ hf.isProbabilityMeasure_withDensity
  obtain ⟨U, f₀, I_f, M, _, _, hf₀_meas, hf₀_nn, hf₀_bound, hf₀_pos, hf₀_eq_f,
    hμ_eq, hQ_mem, hQ_deriv, hI_def, hI_cont, hI_conc, hI_cdf⟩ := exists_logConcaveRep hf hμ
  have hM_nn : 0 ≤ M := (hf₀_nn 0).trans (hf₀_bound 0)
  set H : ℝ → ℝ := fun z ↦ cdf (ν ∗ μ) z
  set h : ℝ → ℝ := fun z ↦ ∫ y, f₀ (z - y) ∂ν
  have hh_int_param : ∀ z, Integrable (fun y ↦ f₀ (z - y)) ν := fun z ↦
    Integrable.of_bound ((hf₀_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      M (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hf₀_nn _)]; exact hf₀_bound _)
  have hh_nn : ∀ z, 0 ≤ h z := fun z ↦ integral_nonneg fun y ↦ hf₀_nn (z - y)
  have hh_bound : ∀ z, h z ≤ M := fun z ↦
    (integral_mono (hh_int_param z) (integrable_const M) fun y ↦
      hf₀_bound (z - y)).trans_eq (by simp)
  have hh_meas : Measurable h :=
    (hf₀_meas.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hh_int_on : ∀ {a b : ℝ}, IntegrableOn h (Set.Ioc a b) := fun {a b} ↦
    Integrable.of_bound hh_meas.aestronglyMeasurable M
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hh_nn t)]; exact hh_bound t)
  have hF_int : ∀ x : ℝ, Integrable (fun y ↦ cdf μ (x - y)) ν := fun x ↦
    (Measure.memLp_cdf_comp μ (measurable_const.sub measurable_id).aemeasurable 1).integrable
      le_rfl
  have hH_sub : ∀ a b : ℝ, a ≤ b → H b - H a = ∫ t in Set.Ioc a b, h t := fun a b hab ↦ by
    have hdiff : H b - H a = ∫ y, (cdf μ (b - y) - cdf μ (a - y)) ∂ν := by
      simp only [H, Measure.cdf_conv ν μ, ← integral_sub (hF_int b) (hF_int a)]
    have hshift : ∀ y : ℝ, cdf μ (b - y) - cdf μ (a - y) = ∫ t in Set.Ioc a b, f₀ (t - y) :=
      fun y ↦ by
        rw [TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ_eq
          hf₀_meas.aemeasurable (ae_of_all _ hf₀_nn),
          intervalIntegral.integral_of_le (sub_le_sub_right hab y),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
          ← integral_add_right_eq_self (fun s ↦ (Set.Ioc (a - y) (b - y)).indicator f₀ s) (-y)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
        by_cases ht : t ∈ Set.Ioc a b
        · have ht' : t + -y ∈ Set.Ioc (a - y) (b - y) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht, sub_eq_add_neg]
        · have ht' : t + -y ∉ Set.Ioc (a - y) (b - y) :=
            fun hm ↦ ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
          rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    rw [hdiff]; simp_rw [hshift]
    refine integral_integral_swap (Integrable.of_bound
      ((hf₀_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable) M
      (ae_of_all _ fun p ↦ ?_))
    dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (hf₀_nn _)]; exact hf₀_bound _
  set M_nn : ℝ≥0 := ⟨M, hM_nn⟩
  have hH_lip : LipschitzWith M_nn H := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm x y, dist_comm (H x) (H y)]; exact this y x (le_of_not_ge hxy)
    have hsub := hH_sub x y hxy
    have hnn_diff : 0 ≤ H y - H x := hsub ▸ setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hh_nn t
    have hle_M : H y - H x ≤ M * (y - x) := hsub ▸ (setIntegral_mono_on hh_int_on
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun t _ ↦ hh_bound t).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxy, mul_comm])
    rwa [dist_comm (H x) (H y), dist_comm x y, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg hnn_diff]
  have hjensen : ∀ z : ℝ, h z ≤ I_f (H z) := fun z ↦ by
    have hgu_eq : (fun y ↦ I_f (cdf μ (z - y))) = fun y ↦ f₀ (z - y) :=
      funext fun y ↦ hI_cdf (z - y)
    have hle := integral_comp_le_of_concaveOn_Icc hI_conc (by rw [hI_def]; simp)
      (by rw [hI_def]; simp) (fun y ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)
      (hF_int z) (hgu_eq ▸ hh_int_param z)
    rwa [hgu_eq, ← Measure.cdf_conv ν μ z] at hle
  rw [dispersiveLe_iff]; intro p q hp hpq hq
  have hp1 : p < 1 := hpq.trans hq
  let _ : NullSingletonClass (ν ∗ μ) :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff (ν ∗ μ) x).mp hH_lip.continuous.continuousAt⟩
  set z₁ : ℝ := (ν ∗ μ).upperQuantile p; set z₂ : ℝ := (ν ∗ μ).quantile q
  have hz_le : z₁ ≤ z₂ := Measure.upperQuantile_le_quantile (ν ∗ μ) hp hpq hq
  have hHz₁ : H z₁ = p := Measure.cdf_upperQuantile (ν ∗ μ) hp hp1
  have hHz₂ : H z₂ = q := Measure.cdf_quantile_of_noAtoms (ν ∗ μ) (hp.trans hpq) hq
  have hH_maps : MapsTo H (Set.Icc z₁ z₂) (Set.Icc p q) := fun z hz ↦
    ⟨hHz₁ ▸ monotone_cdf (ν ∗ μ) hz.1, hHz₂ ▸ monotone_cdf (ν ∗ μ) hz.2⟩
  have hI_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < I_f u := fun u hu ↦ by
    rw [hI_def, ite_eq_left hu, ← hf₀_eq_f _ (hQ_mem u hu)]; exact hf₀_pos _ (hQ_mem u hu)
  have hinv_cont : ContinuousOn (fun u ↦ 1 / I_f u) (Set.Icc p q) :=
    continuousOn_const.div (hI_cont.mono fun u hu ↦ ⟨hp.trans_le hu.1, hu.2.trans_lt hq⟩)
      fun u hu ↦ (hI_pos u ⟨hp.trans_le hu.1, hu.2.trans_lt hq⟩).ne'
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_cont
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL p ⟨le_rfl, hpq.le⟩)
  set L_nn : ℝ≥0 := ⟨L, hL_nn⟩
  have hQ_lip : LipschitzOnWith L_nn μ.quantile (Set.Icc p q) :=
    (convex_Icc p q).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun u hu ↦ (hQ_deriv u ⟨hp.trans_le hu.1, hu.2.trans_lt hq⟩).hasDerivWithinAt)
      fun u hu ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hL u hu
  have hQH_ac : AbsolutelyContinuousOnInterval (μ.quantile ∘ H) z₁ z₂ := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := L_nn * M_nn) ?_
    rw [Set.uIcc_of_le hz_le]; exact hQ_lip.comp hH_lip.lipschitzOnWith hH_maps
  have hh_ivl : IntervalIntegrable h volume z₁ z₂ := ⟨hh_int_on, hh_int_on⟩
  have hderiv_le : ∀ᵐ z ∂volume.restrict (Set.Ioc z₁ z₂), deriv (μ.quantile ∘ H) z ≤ 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hh_ivl.ae_hasDerivAt_integral] with z hz hmem
    have hz_uIcc : z ∈ Set.uIcc z₁ z₂ := Set.uIcc_of_le hz_le ▸ Set.Ioc_subset_Icc_self hmem
    have hH_eq : H = fun s ↦ H z₁ + ∫ t in z₁..s, h t := by
      ext s; rcases le_total z₁ s with hs | hs
      · rw [intervalIntegral.integral_of_le hs, ← hH_sub z₁ s hs]; ring
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs,
          ← hH_sub s z₁ hs]; ring
    have hHz_deriv : HasDerivAt H (h z) z := hH_eq ▸ (hz hz_uIcc z₁ left_mem_uIcc).const_add (H z₁)
    have hHz_Icc : H z ∈ Set.Icc p q := hH_maps (Set.Ioc_subset_Icc_self hmem)
    have hHz_Ioo : H z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.trans_le hHz_Icc.1, hHz_Icc.2.trans_lt hq⟩
    rw [((hQ_deriv (H z) hHz_Ioo).comp z hHz_deriv).deriv, one_div_mul_eq_div,
      div_le_one (hI_pos (H z) hHz_Ioo)]
    exact hjensen z
  have hint_le : ∫ z in z₁..z₂, deriv (μ.quantile ∘ H) z ≤ z₂ - z₁ := by
    rw [intervalIntegral.integral_of_le hz_le]
    exact (setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz_le).mp hQH_ac.intervalIntegrable_deriv)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hderiv_le).trans_eq
      (by simp [Real.volume_real_Ioc_of_le hz_le])
  have hQH_ftc := hQH_ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, hHz₁, hHz₂] at hQH_ftc
  linarith [Measure.quantile_le_upperQuantile (ν ∗ μ) hp hp1]

/-- **Dispersive dilation under right convolution with a log-concave density.** -/
theorem dispersiveLe_conv_right_of_isLogConcavePDF {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : IsLogConcavePDF f) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] : DispersiveLe μ (μ ∗ ν) := by
  let _ : IsProbabilityMeasure μ := hμ ▸ hf.isProbabilityMeasure_withDensity
  rw [Measure.conv_comm μ ν]; exact dispersiveLe_conv_left_of_isLogConcavePDF hf hμ ν

/-- **Dispersive dilation of log-concave densities under convolution:** convolving a law admitting
an `IsLogConcavePDF` with any Borel probability measure `ν` increases dispersion. -/
theorem dispersiveLe_conv_of_logConcave {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : IsLogConcavePDF f) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] : DispersiveLe μ (μ ∗ ν) ∧ DispersiveLe μ (ν ∗ μ) :=
  ⟨dispersiveLe_conv_right_of_isLogConcavePDF hf hμ ν,
    dispersiveLe_conv_left_of_isLogConcavePDF hf hμ ν⟩

/-- Random-variable corollary of `dispersiveLe_conv_of_logConcave` under `IndepFun`. -/
theorem dispersiveLe_add_of_indepFun_isLogConcavePDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : IsLogConcavePDF f) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hIndep : IndepFun X Y P) (hX : HasLaw X μ P) (hY : AEMeasurable Y P) :
    DispersiveLe μ (P.map fun ω ↦ X ω + Y ω) ∧ DispersiveLe μ (P.map fun ω ↦ Y ω + X ω) := by
  let _ : IsProbabilityMeasure μ := hμ ▸ hf.isProbabilityMeasure_withDensity
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hY_law : HasLaw Y (P.map Y) P := ⟨hY, rfl⟩
  rw [(hIndep.hasLaw_fun_add hX hY_law).map_eq, (hIndep.symm.hasLaw_fun_add hY_law hX).map_eq]
  exact dispersiveLe_conv_of_logConcave hf hμ (P.map Y)
end LogConcavePDF

/-! ### Dispersive-to-stochastic dominance on `[0, ∞)` and sharpness -/

section DispersiveImpliesStoch

private theorem ae_nonneg_of_Iio_zero_eq_zero {η : Measure ℝ} (h0 : η (Set.Iio 0) = 0) :
    ∀ᵐ x ∂η, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
  rw [ae_iff, hset]; exact h0

/-- **Stochastic dominance from dispersive order:** if `DispersiveLe μ ν`, the dominating
probability measure `ν` puts no mass on `(-∞, 0)`, and `cdf μ ε > 0` for every `ε > 0`, then
`StochOrderLe μ ν`. -/
theorem stochOrderLe_of_dispersiveLe {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdisp : DispersiveLe μ ν) (hν0 : ν (Set.Iio 0) = 0)
    (hpos : ∀ ε > 0, 0 < cdf μ ε) : StochOrderLe μ ν := by
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Ici (0 : ℝ) := ae_nonneg_of_Iio_zero_eq_zero hν0
  rw [stochOrderLe_iff_quantile_le]; intro q hq0 hq1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set p : ℝ := min (q / 2) (cdf μ ε)
  have hp0 : 0 < p := lt_min (half_pos hq0) (hpos ε hε)
  have hpq : p < q := (min_le_left _ _).trans_lt (half_lt_self hq0)
  have hp1 : p < 1 := hpq.trans hq1
  have hμp : μ.quantile p ≤ ε := (Measure.quantile_le_iff μ hp0 hp1).mpr (min_le_right _ _)
  have hνp : 0 ≤ ν.quantile p := ordConnected_Ici.quantile_mem hν_ae hp0 hp1
  linarith [dispersiveLe_iff.mp hdisp hp0 hpq hq1]

/-- For a probability measure `μ` carried on `[0, ∞)`, `0` belongs to the topological support
`μ.support` if and only if `0 < cdf μ ε` for all `ε > 0`. -/
theorem mem_support_zero_iff_forall_cdf_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) : (0 : ℝ) ∈ μ.support ↔ ∀ ε > 0, 0 < cdf μ ε := by
  refine ⟨fun h0 _ hε ↦ Measure.cdf_pos_of_mem_support_of_lt μ h0 hε, fun hpos ↦ ?_⟩
  rw [Measure.mem_support_iff_forall]; intro V hV
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  set ε : ℝ := b / 2; have hε : 0 < ε := half_pos hab.2
  have hcdf := hpos ε hε; rw [cdf_eq_real, measureReal_def] at hcdf
  have hne : μ (Set.Iic ε) ≠ 0 := fun h ↦ by simp [h] at hcdf
  have hdiff : μ (Set.Icc 0 ε) = μ (Set.Iic ε) := by
    have heq : Set.Iic ε = Set.Iio 0 ∪ Set.Icc 0 ε := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      exact ⟨fun h ↦ (lt_or_ge x 0).imp_right fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.le.trans hε.le) And.right⟩
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 ε) :=
      Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : _ ∈ Set.Icc 0 ε) ↦ h1.not_ge h2.1
    rw [heq, measure_union hdisj measurableSet_Icc, hμ0, zero_add]
  exact (pos_iff_ne_zero.mpr (hdiff.trans_ne hne)).trans_le (measure_mono fun x hx ↦
    hsub ⟨hab.1.trans_le hx.1, hx.2.trans_lt (half_lt_self hab.2)⟩)

/-- Support-at-zero specialization of `stochOrderLe_of_dispersiveLe`: if `DispersiveLe μ ν`,
`ν (Set.Iio 0) = 0`, and `(0 : ℝ) ∈ μ.support`, then `StochOrderLe μ ν`. -/
theorem stochOrderLe_of_dispersiveLe_of_mem_support_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdisp : DispersiveLe μ ν) (hν0 : ν (Set.Iio 0) = 0) (h0 : (0 : ℝ) ∈ μ.support) :
    StochOrderLe μ ν :=
  stochOrderLe_of_dispersiveLe hdisp hν0 fun _ hε ↦ Measure.cdf_pos_of_mem_support_of_lt μ h0 hε

/-- Explicit characterization of dispersive ordering on nondegenerate uniform laws:
`DispersiveLe (uniformMeasure a₁ b₁) (uniformMeasure a₂ b₂) ↔ b₁ - a₁ ≤ b₂ - a₂`. -/
theorem dispersiveLe_uniformMeasure_iff {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    DispersiveLe (TauCeti.Probability.uniformMeasure a₁ b₁)
      (TauCeti.Probability.uniformMeasure a₂ b₂) ↔ b₁ - a₁ ≤ b₂ - a₂ := by
  rw [dispersiveLe_iff]; constructor
  · intro h
    have hle := @h (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    rw [TauCeti.Probability.quantile_uniformMeasure h₁ ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure h₁ ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure h₂ ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure h₂ ⟨by norm_num, by norm_num⟩] at hle; linarith
  · intro hlen p q hp hpq hq
    rw [TauCeti.Probability.quantile_uniformMeasure h₁ ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure h₁ ⟨hp, hpq.trans hq⟩,
      TauCeti.Probability.quantile_uniformMeasure h₂ ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure h₂ ⟨hp, hpq.trans hq⟩]; nlinarith

/-- Sharpness of the origin-support condition in `stochOrderLe_of_dispersiveLe`: the atomless
nonnegative laws `μ = uniformMeasure 2 3` and `ν = uniformMeasure 0 2` satisfy `DispersiveLe μ ν`,
yet fail `StochOrderLe μ ν`. -/
theorem exists_dispersiveLe_nonneg_not_stochOrderLe :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      NullSingletonClass μ ∧ NullSingletonClass ν ∧ μ (Set.Iio 0) = 0 ∧ ν (Set.Iio 0) = 0 ∧
      DispersiveLe μ ν ∧ ¬ StochOrderLe μ ν := by
  set μ := TauCeti.Probability.uniformMeasure 2 3; set ν := TauCeti.Probability.uniformMeasure 0 2
  have h23 : (2 : ℝ) < 3 := by norm_num
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hns_μ : NullSingletonClass μ := by
    rw [show μ = _ from TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  have hns_ν : NullSingletonClass ν := by
    rw [show ν = _ from TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  have hμ0 : μ (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio h23 (by norm_num)]
    exact ENNReal.ofReal_eq_zero.mpr (by norm_num)
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio h02 (by norm_num)]; simp
  have hnot_st : ¬ StochOrderLe μ ν := fun hst ↦ by
    have hq := stochOrderLe_iff_quantile_le.mp hst (1 / 2) (by norm_num) (by norm_num)
    rw [TauCeti.Probability.quantile_uniformMeasure h23 ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure h02 ⟨by norm_num, by norm_num⟩] at hq; linarith
  exact ⟨μ, ν, TauCeti.Probability.isProbabilityMeasure_uniformMeasure h23,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h02, hns_μ, hns_ν, hμ0, hν0,
    (dispersiveLe_uniformMeasure_iff h23 h02).mpr (by norm_num), hnot_st⟩

end DispersiveImpliesStoch

/-! ### Di Crescenzo's probabilistic mean value theorem -/

section DiCrescenzo

/-- Di Crescenzo's normalized survival-difference density on `(0, ∞)`:
`diCrescenzoPDF μ ν v = (survivalFun ν v - survivalFun μ v) / (∫ x, x ∂ν - ∫ x, x ∂μ)` for `0 < v`,
and `0` for `v ≤ 0`. -/
noncomputable def diCrescenzoPDF (μ ν : Measure ℝ) (v : ℝ) : ℝ :=
  if 0 < v then (survivalFun ν v - survivalFun μ v) / (∫ x, x ∂ν - ∫ x, x ∂μ) else 0

/-- Definitional expansion of `diCrescenzoPDF`. -/
theorem diCrescenzoPDF_def (μ ν : Measure ℝ) (v : ℝ) :
    diCrescenzoPDF μ ν v =
      if 0 < v then (survivalFun ν v - survivalFun μ v) / (∫ x, x ∂ν - ∫ x, x ∂μ) else 0 := by rfl

@[simp, grind =]
theorem diCrescenzoPDF_of_pos (μ ν : Measure ℝ) {v : ℝ} (hv : 0 < v) :
    diCrescenzoPDF μ ν v = (survivalFun ν v - survivalFun μ v) / (∫ x, x ∂ν - ∫ x, x ∂μ) := by
  rw [diCrescenzoPDF_def, ite_eq_left hv]

@[simp, grind =]
theorem diCrescenzoPDF_of_nonpos (μ ν : Measure ℝ) {v : ℝ} (hv : v ≤ 0) :
    diCrescenzoPDF μ ν v = 0 := by rw [diCrescenzoPDF_def, ite_eq_right (not_lt.mpr hv)]

/-- `diCrescenzoPDF μ ν` is Borel measurable for all measures `μ, ν`. -/
@[fun_prop]
theorem measurable_diCrescenzoPDF (μ ν : Measure ℝ) : Measurable (diCrescenzoPDF μ ν) := by
  rw [funext (diCrescenzoPDF_def μ ν)]
  exact Measurable.ite measurableSet_Ioi
    (((measurable_survivalFun ν).sub (measurable_survivalFun μ)).div_const _) measurable_const

/-- Di Crescenzo's auxiliary measure weighted by `diCrescenzoPDF μ ν` against Lebesgue measure. -/
noncomputable def diCrescenzoMeasure (μ ν : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun v ↦ ENNReal.ofReal (diCrescenzoPDF μ ν v))

/-- Definitional expansion of `diCrescenzoMeasure`. -/
theorem diCrescenzoMeasure_def (μ ν : Measure ℝ) : diCrescenzoMeasure μ ν =
    volume.withDensity (fun v ↦ ENNReal.ofReal (diCrescenzoPDF μ ν v)) := by rfl

/-- `diCrescenzoMeasure μ ν` is atomless (`NullSingletonClass`) for all `μ, ν`. -/
instance nullSingletonClass_diCrescenzoMeasure (μ ν : Measure ℝ) :
    NullSingletonClass (diCrescenzoMeasure μ ν) := by rw [diCrescenzoMeasure_def]; infer_instance

/-- `diCrescenzoMeasure μ ν` puts zero mass on `(-∞, 0)`. -/
@[simp, grind =]
theorem diCrescenzoMeasure_Iio_zero (μ ν : Measure ℝ) :
    diCrescenzoMeasure μ ν (Set.Iio 0) = 0 := by
  rw [diCrescenzoMeasure_def, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun v (hv : v < 0) ↦ by
    rw [diCrescenzoPDF_of_nonpos μ ν hv.le, ENNReal.ofReal_zero]; rfl

/-- First-order stochastic dominance on `[0, ∞)` preserves expectation inequality. -/
theorem integral_le_integral_of_stochOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hst : StochOrderLe μ ν) : ∫ x, x ∂μ ≤ ∫ x, x ∂ν := by
  rw [← integral_survivalFun_Ioi_zero_eq_integral hμ0 hμ,
    ← integral_survivalFun_Ioi_zero_eq_integral hν0 hν]
  exact setIntegral_mono_on (integrableOn_survivalFun_Ioi_zero hμ)
    (integrableOn_survivalFun_Ioi_zero hν) measurableSet_Ioi fun t _ ↦ stochOrderLe_iff.mp hst t

/-- Under `StochOrderLe μ ν` on `[0, ∞)` with distinct finite means, `∫ x, x ∂μ < ∫ x, x ∂ν`. -/
theorem integral_lt_integral_of_stochOrderLe_of_ne {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hst : StochOrderLe μ ν) (hne : ∫ x, x ∂μ ≠ ∫ x, x ∂ν) : ∫ x, x ∂μ < ∫ x, x ∂ν :=
  (integral_le_integral_of_stochOrderLe hμ0 hν0 hμ hν hst).lt_of_ne hne

/-- Pointwise nonnegativity of `diCrescenzoPDF μ ν` under `StochOrderLe μ ν` on `[0, ∞)`. -/
theorem diCrescenzoPDF_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hst : StochOrderLe μ ν) (v : ℝ) : 0 ≤ diCrescenzoPDF μ ν v := by
  rcases lt_or_ge 0 v with hv | hv
  · rw [diCrescenzoPDF_of_pos μ ν hv]
    exact div_nonneg (sub_nonneg.mpr (stochOrderLe_iff.mp hst v))
      (sub_nonneg.mpr (integral_le_integral_of_stochOrderLe hμ0 hν0 hμ hν hst))
  · rw [diCrescenzoPDF_of_nonpos μ ν hv]

/-- `diCrescenzoMeasure μ ν` is a Borel probability measure under `StochOrderLe μ ν` on `[0, ∞)`
with distinct finite means. -/
theorem isProbabilityMeasure_diCrescenzoMeasure {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hst : StochOrderLe μ ν) (hne : ∫ x, x ∂μ ≠ ∫ x, x ∂ν) :
    IsProbabilityMeasure (diCrescenzoMeasure μ ν) where
  measure_univ := by
    have hΔ : 0 < ∫ x, x ∂ν - ∫ x, x ∂μ :=
      sub_pos.mpr (integral_lt_integral_of_stochOrderLe_of_ne hμ0 hν0 hμ hν hst hne)
    have hnn := diCrescenzoPDF_nonneg hμ0 hν0 hμ hν hst
    have hind : diCrescenzoPDF μ ν = (Set.Ioi (0 : ℝ)).indicator
        (fun v ↦ (survivalFun ν v - survivalFun μ v) / (∫ x, x ∂ν - ∫ x, x ∂μ)) := by
      ext v; rcases lt_or_ge 0 v with hv | hv
      · rw [diCrescenzoPDF_of_pos μ ν hv, Set.indicator_of_mem hv]
      · rw [diCrescenzoPDF_of_nonpos μ ν hv, Set.indicator_of_notMem (not_lt.mpr hv)]
    have hint : Integrable (diCrescenzoPDF μ ν) volume := by
      rw [hind, integrable_indicator_iff measurableSet_Ioi]
      exact ((integrableOn_survivalFun_Ioi_zero hν).sub
        (integrableOn_survivalFun_Ioi_zero hμ)).div_const _
    have hone : ∫ v, diCrescenzoPDF μ ν v = 1 := by
      rw [hind, integral_indicator measurableSet_Ioi, integral_div,
        integral_sub (integrableOn_survivalFun_Ioi_zero hν) (integrableOn_survivalFun_Ioi_zero hμ),
        integral_survivalFun_Ioi_zero_eq_integral hν0 hν,
        integral_survivalFun_Ioi_zero_eq_integral hμ0 hμ, div_self hΔ.ne']
    rw [diCrescenzoMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hone, ENNReal.ofReal_one]

private theorem lintegral_enorm_indicator_Ioo_eq_survivalFun {η : Measure ℝ}
    [IsProbabilityMeasure η] {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ v in Set.Ioi (0 : ℝ), (Set.Ioo 0 x).indicator (fun v ↦ ‖g v‖ₑ) v) ∂η =
      ∫⁻ v in Set.Ioi (0 : ℝ), ‖g v * survivalFun η v‖ₑ := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun x v ↦ if v < x then ‖g v‖ₑ else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (hg.comp measurable_snd).eNorm measurable_const
  have hswap := lintegral_lintegral_swap (μ := η) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    hK_meas.aemeasurable
  have hlhs : (∫⁻ x, (∫⁻ v in Set.Ioi (0 : ℝ), K x v) ∂η) =
      ∫⁻ x, (∫⁻ v in Set.Ioi (0 : ℝ), (Set.Ioo 0 x).indicator (fun v ↦ ‖g v‖ₑ) v) ∂η := by
    refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    dsimp only [K]; by_cases hvx : v < x
    · rw [ite_eq_left hvx, Set.indicator_of_mem (⟨hv, hvx⟩ : v ∈ Set.Ioo 0 x)]
    · rw [ite_eq_right hvx, Set.indicator_of_notMem fun (hm : v ∈ Set.Ioo 0 x) ↦ hvx hm.2]
  have hrhs : (∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ x, K x v ∂η) =
      ∫⁻ v in Set.Ioi (0 : ℝ), ‖g v * survivalFun η v‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    have hind : (fun x ↦ K x v) = (Set.Ioi v).indicator (fun _ ↦ ‖g v‖ₑ) := by
      ext x; dsimp only [K]; by_cases hvx : v < x
      · rw [ite_eq_left hvx, Set.indicator_of_mem hvx]
      · rw [ite_eq_right hvx, Set.indicator_of_notMem hvx]
    have hreal := Measure.measureReal_Ioi_eq_one_sub_cdf η v
    rw [← survivalFun_def, measureReal_def] at hreal
    rw [hind, lintegral_indicator measurableSet_Ioi, lintegral_const, Measure.restrict_apply_univ,
      ← ENNReal.ofReal_toReal (measure_ne_top η (Set.Ioi v)), hreal,
      ← Real.eNorm_eq_ofReal (survivalFun_nonneg η v), eNorm_mul]
  rw [← hlhs, hswap, hrhs]

/-- **General Fubini probabilistic mean value theorem** (signed derivative form). -/
theorem integral_sub_integral_eq_diCrescenzo_of_integrableOn {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hst : StochOrderLe μ ν) (hne : ∫ x, x ∂μ ≠ ∫ x, x ∂ν) {R R' : ℝ → ℝ}
    (hR'_meas : Measurable R') (hftc : ∀ x ≥ 0, R x - R 0 = ∫ v in Set.Ioc 0 x, R' v)
    (hμ_int : IntegrableOn (fun v ↦ R' v * survivalFun μ v) (Set.Ioi 0))
    (hν_int : IntegrableOn (fun v ↦ R' v * survivalFun ν v) (Set.Ioi 0)) :
    Integrable R μ ∧ Integrable R ν ∧ Integrable R' (diCrescenzoMeasure μ ν) ∧
      ∫ x, R x ∂ν - ∫ x, R x ∂μ =
        (∫ v, R' v ∂(diCrescenzoMeasure μ ν)) * (∫ x, x ∂ν - ∫ x, x ∂μ) := by
  have hsingle : ∀ (η : Measure ℝ) [IsProbabilityMeasure η], η (Set.Iio 0) = 0 →
      IntegrableOn (fun v ↦ R' v * survivalFun η v) (Set.Ioi 0) →
      Integrable R η ∧ ∫ x, R x ∂η - R 0 = ∫ v in Set.Ioi (0 : ℝ), R' v * survivalFun η v :=
    fun η _ hη0 hη_int ↦ by
      let F : ℝ → ℝ → ℝ := fun x v ↦ if v ∈ Set.Ioo 0 x then R' v else 0
      have hF_meas : Measurable (Function.uncurry F) :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
          (hR'_meas.comp measurable_snd) measurable_const
      have hF_int : Integrable (Function.uncurry F)
          (η.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm.aemeasurable]
        dsimp only [Function.uncurry]
        have heq : (∫⁻ x, (∫⁻ v in Set.Ioi (0 : ℝ), ‖F x v‖ₑ) ∂η) =
            ∫⁻ x, (∫⁻ v in Set.Ioi (0 : ℝ), (Set.Ioo 0 x).indicator (fun v ↦ ‖R' v‖ₑ) v) ∂η := by
          refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
          dsimp only [F]; by_cases hvx : v ∈ Set.Ioo 0 x
          · rw [ite_eq_left hvx, Set.indicator_of_mem hvx]
          · rw [ite_eq_right hvx, Set.indicator_of_notMem hvx, eNorm_zero]
        rw [heq, lintegral_enorm_indicator_Ioo_eq_survivalFun hR'_meas]
        exact hη_int.hasFiniteIntegral
      have hslice_x : (fun x ↦ ∫ v in Set.Ioi (0 : ℝ), F x v) =ᵐ[η] fun x ↦ R x - R 0 := by
        filter_upwards [ae_nonneg_of_Iio_zero_eq_zero hη0] with x hx
        have hind : ∀ v ∈ Set.Ioi (0 : ℝ), F x v = (Set.Ioo 0 x).indicator R' v := fun v _ ↦ by
          dsimp only [F]; by_cases hv : v ∈ Set.Ioo 0 x
          · rw [ite_eq_left hv, Set.indicator_of_mem hv]
          · rw [ite_eq_right hv, Set.indicator_of_notMem hv]
        rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (fun v (hv : v ∈ Set.Ioo 0 x) ↦ hv.1),
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← hftc x hx]
      have hR_int : Integrable R η :=
        ((hF_int.integral_prod_left.congr hslice_x).add (integrable_const (R 0))).congr
          (ae_of_all _ fun x ↦ by simp)
      have hlhs : ∫ x, (∫ v in Set.Ioi (0 : ℝ), F x v) ∂η = ∫ x, R x ∂η - R 0 := by
        rw [integral_congr_ae hslice_x, integral_sub hR_int (integrable_const (R 0))]; simp
      have hrhs : (∫ v in Set.Ioi (0 : ℝ), ∫ x, F x v ∂η) =
          ∫ v in Set.Ioi (0 : ℝ), R' v * survivalFun η v := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
        have hind : (fun x ↦ F x v) = (Set.Ioi v).indicator (fun _ ↦ R' v) := by
          ext x; dsimp only [F]; by_cases hvx : v < x
          · simp only [Set.mem_Ioo, hv, hvx, and_self, ↓reduceIte]
            rw [Set.indicator_of_mem (hvx : x ∈ Set.Ioi v)]
          · simp only [Set.mem_Ioo, hvx, and_false, ↓reduceIte]
            rw [Set.indicator_of_notMem (hvx : x ∉ Set.Ioi v)]
        rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
          Measure.measureReal_Ioi_eq_one_sub_cdf η v, ← survivalFun_def, mul_comm]
      exact ⟨hR_int, hlhs.symm.trans ((integral_integral_swap hF_int).trans hrhs)⟩
  obtain ⟨hRμ, heq_μ⟩ := hsingle μ hμ0 hμ_int
  obtain ⟨hRν, heq_ν⟩ := hsingle ν hν0 hν_int
  have hΔ : (∫ x, x ∂ν - ∫ x, x ∂μ) ≠ 0 :=
    (sub_pos.mpr (integral_lt_integral_of_stochOrderLe_of_ne hμ0 hν0 hμ hν hst hne)).ne'
  have hnn := diCrescenzoPDF_nonneg hμ0 hν0 hμ hν hst
  have hprod_eq : (fun v ↦ diCrescenzoPDF μ ν v • R' v) = (Set.Ioi (0 : ℝ)).indicator
      (fun v ↦ (R' v * survivalFun ν v - R' v * survivalFun μ v) / (∫ x, x ∂ν - ∫ x, x ∂μ)) := by
    ext v; simp only [smul_eq_mul]; rcases lt_or_ge 0 v with hv | hv
    · rw [diCrescenzoPDF_of_pos μ ν hv, Set.indicator_of_mem hv]; ring
    · rw [diCrescenzoPDF_of_nonpos μ ν hv, Set.indicator_of_notMem (not_lt.mpr hv), zero_mul]
  have hdi_int : Integrable R' (diCrescenzoMeasure μ ν) := by
    rw [diCrescenzoMeasure_def, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_diCrescenzoPDF μ ν).aemeasurable (ae_of_all _ hnn),
      hprod_eq, integrable_indicator_iff measurableSet_Ioi]
    exact (hν_int.sub hμ_int).div_const _
  have hdi_val : (∫ v, R' v ∂(diCrescenzoMeasure μ ν)) * (∫ x, x ∂ν - ∫ x, x ∂μ) =
      ∫ x, R x ∂ν - ∫ x, R x ∂μ := by
    rw [diCrescenzoMeasure_def, TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_diCrescenzoPDF μ ν).aemeasurable (ae_of_all _ hnn),
      hprod_eq, integral_indicator measurableSet_Ioi, integral_div,
      div_mul_cancel₀ _ hΔ, integral_sub hν_int hμ_int, ← heq_ν, ← heq_μ]; ring
  exact ⟨hRμ, hRν, hdi_int, hdi_val.symm⟩

/-- **Di Crescenzo's probabilistic mean value theorem** (nonnegative derivative form). -/
theorem integral_sub_integral_eq_diCrescenzo {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hst : StochOrderLe μ ν) (hne : ∫ x, x ∂μ ≠ ∫ x, x ∂ν) {R R' : ℝ → ℝ}
    (hR'_meas : Measurable R') (hR'_nn : ∀ v ∈ Set.Ioi (0 : ℝ), 0 ≤ R' v)
    (hR'_loc : ∀ x ≥ 0, IntegrableOn R' (Set.Ioc 0 x))
    (hftc : ∀ x ≥ 0, R x - R 0 = ∫ v in Set.Ioc 0 x, R' v)
    (hRμ : Integrable R μ) (hRν : Integrable R ν) :
    Integrable R' (diCrescenzoMeasure μ ν) ∧
      ∫ x, R x ∂ν - ∫ x, R x ∂μ =
        (∫ v, R' v ∂(diCrescenzoMeasure μ ν)) * (∫ x, x ∂ν - ∫ x, x ∂μ) := by
  have htonelli : ∀ (η : Measure ℝ) [IsProbabilityMeasure η], η (Set.Iio 0) = 0 →
      Integrable R η → IntegrableOn (fun v ↦ R' v * survivalFun η v) (Set.Ioi 0) :=
    fun η _ hη0 hRη ↦ by
      refine ⟨(hR'_meas.mul (measurable_survivalFun η)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, ← lintegral_enorm_indicator_Ioo_eq_survivalFun hR'_meas]
      have hcongr : (fun x ↦ ∫⁻ v in Set.Ioi (0 : ℝ),
          (Set.Ioo 0 x).indicator (fun v ↦ ‖R' v‖ₑ) v) =ᵐ[η] fun x ↦ ‖R x - R 0‖ₑ := by
        filter_upwards [ae_nonneg_of_Iio_zero_eq_zero hη0] with x hx
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr (fun v (hv : v ∈ Set.Ioo 0 x) ↦ hv.1),
          setLIntegral_congr Ioo_ae_eq_Ioc]
        have hnn_loc : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 x)] R' :=
          ae_restrict_of_forall_mem measurableSet_Ioc fun v (hv : v ∈ Set.Ioc 0 x) ↦ hR'_nn v hv.1
        have henorm : ∫⁻ v in Set.Ioc 0 x, ‖R' v‖ₑ = ∫⁻ v in Set.Ioc 0 x, ENNReal.ofReal (R' v) :=
          setLIntegral_congr_fun measurableSet_Ioc fun v (hv : v ∈ Set.Ioc 0 x) ↦
            Real.eNorm_eq_ofReal (hR'_nn v hv.1)
        rw [henorm, ← ofReal_integral_eq_lintegral_ofReal (hR'_loc x hx) hnn_loc, ← hftc x hx,
          Real.eNorm_eq_ofReal (hftc x hx ▸ setIntegral_nonneg measurableSet_Ioc
            fun v (hv : v ∈ Set.Ioc 0 x) ↦ hR'_nn v hv.1)]
      rw [lintegral_congr_ae hcongr]
      exact (hRη.sub (integrable_const (R 0))).hasFiniteIntegral
  obtain ⟨_, _, hdi_int, heq⟩ := integral_sub_integral_eq_diCrescenzo_of_integrableOn
    hμ0 hν0 hμ hν hst hne hR'_meas hftc (htonelli μ hμ0 hRμ) (htonelli ν hν0 hRν)
  exact ⟨hdi_int, heq⟩

/-- Nonpositive-derivative counterpart of `integral_sub_integral_eq_diCrescenzo`. -/
theorem integral_sub_integral_eq_diCrescenzo_of_nonpos {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hst : StochOrderLe μ ν) (hne : ∫ x, x ∂μ ≠ ∫ x, x ∂ν) {R R' : ℝ → ℝ}
    (hR'_meas : Measurable R') (hR'_np : ∀ v ∈ Set.Ioi (0 : ℝ), R' v ≤ 0)
    (hR'_loc : ∀ x ≥ 0, IntegrableOn R' (Set.Ioc 0 x))
    (hftc : ∀ x ≥ 0, R x - R 0 = ∫ v in Set.Ioc 0 x, R' v)
    (hRμ : Integrable R μ) (hRν : Integrable R ν) :
    Integrable R' (diCrescenzoMeasure μ ν) ∧
      ∫ x, R x ∂ν - ∫ x, R x ∂μ =
        (∫ v, R' v ∂(diCrescenzoMeasure μ ν)) * (∫ x, x ∂ν - ∫ x, x ∂μ) := by
  have hftc_neg : ∀ x ≥ 0, (-R) x - (-R) 0 = ∫ v in Set.Ioc 0 x, (-R') v := fun x hx ↦ by
    simp only [Pi.neg_apply, integral_neg]; linarith [hftc x hx]
  obtain ⟨hint_neg, heq_neg⟩ := integral_sub_integral_eq_diCrescenzo hμ0 hν0 hμ hν hst hne
    hR'_meas.neg (fun v hv ↦ neg_nonneg.mpr (hR'_np v hv))
    (fun x hx ↦ (hR'_loc x hx).neg) hftc_neg hRμ.neg hRν.neg
  refine ⟨by simpa using hint_neg.neg, ?_⟩
  simp only [Pi.neg_apply, integral_neg] at heq_neg; linarith

end DiCrescenzo

/-! ### Rényi's full exponential order-statistic spacing theorem -/

section RenyiSpacings

/-- Consecutive order-statistic spacings of a sample `x : Fin n → ℝ`. -/
noncomputable def consecutiveSpacings (n : ℕ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.val = 0 then TauCeti.orderStatistic j x
  else TauCeti.orderStatistic j x - TauCeti.orderStatistic ⟨j.val - 1, by omega⟩ x

/-- Definitional expansion of `consecutiveSpacings`. -/
theorem consecutiveSpacings_def (n : ℕ) (x : Fin n → ℝ) (j : Fin n) :
    consecutiveSpacings n x j = if j.val = 0 then TauCeti.orderStatistic j x
      else TauCeti.orderStatistic j x - TauCeti.orderStatistic ⟨j.val - 1, by omega⟩ x := by rfl

@[simp, grind =]
theorem consecutiveSpacings_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    consecutiveSpacings n x 0 = TauCeti.orderStatistic 0 x := by simp [consecutiveSpacings_def]

@[simp, grind =]
theorem consecutiveSpacings_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    consecutiveSpacings (n + 1) x i.succ =
      TauCeti.orderStatistic i.succ x - TauCeti.orderStatistic i.castSucc x := by
  simp only [consecutiveSpacings_def, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel]; rfl

/-- Coordinatewise measurability of `consecutiveSpacings n`. -/
@[fun_prop]
theorem measurable_consecutiveSpacings_apply (n : ℕ) (j : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ consecutiveSpacings n x j) := by
  by_cases hj : j.val = 0
  · rw [show (fun x ↦ consecutiveSpacings n x j) = TauCeti.orderStatistic j from
      funext fun x ↦ by simp [consecutiveSpacings_def, hj]]
    exact TauCeti.measurable_orderStatistic j
  · rw [show (fun x ↦ consecutiveSpacings n x j) =
      fun x ↦ TauCeti.orderStatistic j x - TauCeti.orderStatistic ⟨j.val - 1, by omega⟩ x from
      funext fun x ↦ by simp [consecutiveSpacings_def, hj]]
    exact (TauCeti.measurable_orderStatistic j).sub
      (TauCeti.measurable_orderStatistic ⟨j.val - 1, by omega⟩)

/-- Joint measurability of `consecutiveSpacings n : (Fin n → ℝ) → (Fin n → ℝ)`. -/
@[fun_prop]
theorem measurable_consecutiveSpacings (n : ℕ) : Measurable (consecutiveSpacings n) :=
  Measurable.of_eval (measurable_consecutiveSpacings_apply n)

private theorem partialSumsLinearEquiv_apply_eq_sum_Iic {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    TauCeti.partialSumsLinearEquiv ℝ n z i = ∑ j ∈ Finset.Iic i, z j := by
  rw [TauCeti.partialSumsLinearEquiv_apply]
  have hs : ({j : Fin n | j.val < i.succ.val} : Finset (Fin n)) = Finset.Iic i := by ext j; simp
  simp only [Fin.partialSum, List.sum_take_ofFn, hs]

private theorem consecutiveSpacings_eq_partialSumsLinearEquiv_symm (n : ℕ) (x : Fin n → ℝ) :
    consecutiveSpacings n x =
      (TauCeti.partialSumsLinearEquiv ℝ n).symm (fun i ↦ TauCeti.orderStatistic i x) := by
  ext j; rw [TauCeti.partialSumsLinearEquiv_symm_apply, Fin.cons_succ, consecutiveSpacings_def]
  split_ifs with hj
  · rw [show j.castSucc = 0 from Fin.ext (by simp [hj]), Fin.cons_zero, sub_zero]
  · rw [show j.castSucc = (⟨j.val - 1, by omega⟩ : Fin n).succ from Fin.ext (by simp; omega),
      Fin.cons_succ]

/-- Telescoping partial-sum recovery of the `j`-th order statistic from `consecutiveSpacings`. -/
theorem sum_Iic_consecutiveSpacings (n : ℕ) (x : Fin n → ℝ) (j : Fin n) :
    ∑ i ∈ Finset.Iic j, consecutiveSpacings n x i = TauCeti.orderStatistic j x := by
  have happ := congrFun ((TauCeti.partialSumsLinearEquiv ℝ n).apply_symm_apply
    (fun i ↦ TauCeti.orderStatistic i x)) j
  rwa [← consecutiveSpacings_eq_partialSumsLinearEquiv_symm,
    partialSumsLinearEquiv_apply_eq_sum_Iic] at happ

private theorem prod_sub_val_eq_factorial (n : ℕ) :
    (∏ j : Fin n, ((n - j.val : ℕ) : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    have htail : (∏ i : Fin m, ((m + 1 - (i.succ).val : ℕ) : ℝ)) =
        ∏ i : Fin m, ((m - i.val : ℕ) : ℝ) := Finset.prod_congr rfl fun i _ ↦ by simp
    rw [htail, ih]; simp [Nat.cast_mul, mul_comm]

private theorem sum_partialSums_eq_weighted_sum (n : ℕ) (z : Fin n → ℝ) :
    (∑ i : Fin n, TauCeti.partialSumsLinearEquiv ℝ n z i) =
      ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) * z j := by
  simp_rw [partialSumsLinearEquiv_apply_eq_sum_Iic]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Iic i, z j) = ∑ j : Fin n, ∑ _i ∈ Finset.Ici j, z j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (by rintro ⟨i, j⟩ hp; simpa using hp)
      (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl)
      (by rintro ⟨j, i⟩ hp; exact ⟨⟨i, j⟩, by simpa using hp, rfl⟩) (fun _ _ ↦ rfl)
  rw [hswap]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.card_Ici]

private theorem spacing_rate_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (j : Fin n) :
    0 < ((n - j.val : ℕ) : ℝ) * r := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt)) hr

/-- **Rényi's full exponential order-statistic spacing theorem:** for an i.i.d. `expMeasure r`
sample (`0 < r`), `consecutiveSpacings n` has joint law `∏ j, expMeasure ((n - j.val) * r)`. -/
theorem map_consecutiveSpacings_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (consecutiveSpacings n) =
      Measure.pi (fun j : Fin n ↦ expMeasure (((n - j.val : ℕ) : ℝ) * r)) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpi_dens : ∀ {c : Fin n → ℝ}, (∀ j, 0 < c j) →
      Measure.pi (fun j : Fin n ↦ expMeasure (c j)) =
        (volume : Measure (Fin n → ℝ)).withDensity
          (fun z : Fin n → ℝ ↦ ∏ j : Fin n, exponentialPDF (c j) (z j)) := fun {c} hc ↦ by
    let _ : ∀ j : Fin n, IsProbabilityMeasure (volume.withDensity (exponentialPDF (c j))) :=
      fun j ↦ TauCeti.Probability.expMeasure_eq_withDensity (c j) ▸
        isProbabilityMeasure_expMeasure (hc j)
    have hpi := TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (f := fun j ↦ exponentialPDF (c j))
      (fun j ↦ (measurable_exponentialPDFReal (c j)).ennreal_ofReal)
    rw [funext fun j ↦ TauCeti.Probability.expMeasure_eq_withDensity (c j), hpi, ← volume_pi]
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  have hS_meas : Measurable S := Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (TauCeti.partialSumsLinearEquiv ℝ n).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hcomp : consecutiveSpacings n = ⇑e.symm ∘ S :=
    funext (consecutiveSpacings_eq_partialSumsLinearEquiv_symm n)
  have hvol_symm : (volume : Measure (Fin n → ℝ)).map e.symm = volume := by
    nth_rw 1 [← (TauCeti.measurePreserving_partialSumsLinearEquiv n).map_eq]
    exact MeasurableEquiv.map_map_symm e.symm
  rw [hcomp, ← Measure.map_map e.symm.measurable hS_meas,
    TauCeti.Probability.map_orderStatistics_pi, hpi_dens (fun _ ↦ hr),
    hpi_dens (spacing_rate_pos hr),
    restrict_withDensity TauCeti.measurableSet_setOf_strictMono,
    ← withDensity_indicator TauCeti.measurableSet_setOf_strictMono]
  have hsmul : n.factorial • (volume : Measure (Fin n → ℝ)).withDensity
      ({x : Fin n → ℝ | StrictMono x}.indicator fun y ↦ ∏ j : Fin n, exponentialPDF r (y j)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y : Fin n → ℝ ↦ (n.factorial : ℝ≥0∞) *
        {x | StrictMono x}.indicator (fun y ↦ ∏ j : Fin n, exponentialPDF r (y j)) y) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]; rfl
  rw [hsmul, MeasurableEquiv.map_withDensity e.symm, hvol_symm]
  have hae_nz : ∀ᵐ z : Fin n → ℝ ∂volume, ∀ j : Fin n, z j ≠ 0 := by
    rw [ae_all_iff]; intro j
    have hset : {z : Fin n → ℝ | ¬ z j ≠ 0} =
        Set.univ.pi fun i : Fin n ↦ if i = j then ({(0 : ℝ)} : Set ℝ) else Set.univ := by
      ext z; simp only [Classical.not_not, Set.mem_ofPred_eq, Set.mem_univ_pi]
      exact ⟨fun h i ↦ by split_ifs with hij <;> simp [hij, h], fun h ↦ by simpa using h j⟩
    rw [ae_iff, hset, volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  refine withDensity_congr_ae (hae_nz.mono fun z hz ↦ ?_)
  simp only [MeasurableEquiv.symm_symm]
  have he_apply : ∀ i : Fin n, e z i = ∑ j ∈ Finset.Iic i, z j :=
    partialSumsLinearEquiv_apply_eq_sum_Iic z
  by_cases hpos : ∀ j : Fin n, 0 < z j
  · have he_pos : ∀ i : Fin n, 0 < e z i := fun i ↦ by
      rw [he_apply i]; exact Finset.sum_pos (fun j _ ↦ hpos j) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
    have he_strict : StrictMono (e z) := fun i₁ i₂ hi ↦ by
      rw [he_apply i₁, he_apply i₂]
      exact Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.mpr hi.le)
        (Finset.mem_Iic.mpr le_rfl) (by simp [hi.not_ge]) (hpos i₂) fun j _ _ ↦ (hpos j).le
    rw [Set.indicator_of_mem he_strict]
    have hlhs : (n.factorial : ℝ≥0∞) * (∏ j : Fin n, exponentialPDF r (e z j)) =
        ENNReal.ofReal ((n.factorial : ℝ) * ∏ j : Fin n, (r * Real.exp (-(r * e z j)))) := by
      rw [show (∏ j : Fin n, exponentialPDF r (e z j)) =
          ENNReal.ofReal (∏ j : Fin n, (r * Real.exp (-(r * e z j)))) by
          rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
          exact Finset.prod_congr rfl fun j _ ↦ exponentialPDF_of_nonneg (he_pos j).le,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hrhs : (∏ j : Fin n, exponentialPDF (((n - j.val : ℕ) : ℝ) * r) (z j)) =
        ENNReal.ofReal (∏ j : Fin n,
          ((((n - j.val : ℕ) : ℝ) * r) * Real.exp (-((((n - j.val : ℕ) : ℝ) * r) * z j)))) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le) (Real.exp_nonneg _)]
      exact Finset.prod_congr rfl fun j _ ↦ exponentialPDF_of_nonneg (hpos j).le
    rw [hlhs, hrhs]; congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_sub_val_eq_factorial n, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hsum_eq : (∑ j : Fin n, -(r * e z j)) =
        ∑ j : Fin n, -((((n - j.val : ℕ) : ℝ) * r) * z j) := by
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_inj, ← Finset.mul_sum]
      change r * (∑ i : Fin n, TauCeti.partialSumsLinearEquiv ℝ n z i) = _
      rw [sum_partialSums_eq_weighted_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, ← mul_assoc]
  · push Not at hpos; obtain ⟨j₀, hj₀⟩ := hpos
    have hj₀_neg : z j₀ < 0 := hj₀.lt_of_ne (hz j₀)
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (exponentialPDF_of_neg hj₀_neg)]
    by_cases hj0 : j₀.val = 0
    · have he0 : e z j₀ = z j₀ := by
        rw [he_apply j₀, show Finset.Iic j₀ = {j₀} by
          ext k; simp only [Finset.mem_Iic, Finset.mem_singleton]
          exact ⟨fun hk ↦ Fin.ext (by have := Fin.le_def.mp hk; omega), fun h ↦ h ▸ le_rfl⟩,
          Finset.sum_singleton]
      have hp0 : (∏ j : Fin n, exponentialPDF r (e z j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (he0 ▸ exponentialPDF_of_neg hj₀_neg)
      by_cases hmem : StrictMono (e z) <;> simp [hmem, hp0]
    · have hnmem : ¬ StrictMono (e z) := fun hstrict ↦ by
        let j' : Fin n := ⟨j₀.val - 1, by omega⟩
        have hlt_j : j' < j₀ := Fin.lt_def.mpr (by dsimp [j']; omega)
        have hsymm := TauCeti.partialSumsLinearEquiv_symm_apply (e z) j₀
        have hj_cast : j₀.castSucc = j'.succ := Fin.ext (by simp [j']; omega)
        rw [show (TauCeti.partialSumsLinearEquiv ℝ n).symm (e z) = z from
          (TauCeti.partialSumsLinearEquiv ℝ n).symm_apply_apply z,
          Fin.cons_succ, hj_cast, Fin.cons_succ] at hsymm
        linarith [hstrict hlt_j]
      rw [Set.indicator_of_notMem hnmem, mul_zero]

/-- Marginal law of the `j`-th consecutive spacing of an i.i.d. `expMeasure r` sample (`0 < r`). -/
theorem map_consecutiveSpacings_apply_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (j : Fin n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun x ↦ consecutiveSpacings n x j) =
      expMeasure (((n - j.val : ℕ) : ℝ) * r) := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (((n - i.val : ℕ) : ℝ) * r)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (spacing_rate_pos hr i)
  rw [show (fun x : Fin n → ℝ ↦ consecutiveSpacings n x j) =
      (Function.eval j) ∘ consecutiveSpacings n from rfl,
    ← Measure.map_map (measurable_pi_apply j) (measurable_consecutiveSpacings n),
    map_consecutiveSpacings_pi_expMeasure n hr]
  exact (measurePreserving_eval (fun i : Fin n ↦ expMeasure (((n - i.val : ℕ) : ℝ) * r)) j).map_eq

/-- Mutual independence of all `n` consecutive order-statistic spacings under `expMeasure r`. -/
theorem iIndepFun_consecutiveSpacings_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    iIndepFun (fun (j : Fin n) (x : Fin n → ℝ) ↦ consecutiveSpacings n x j)
      (Measure.pi fun _ : Fin n ↦ expMeasure r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (measurable_consecutiveSpacings_apply n j).aemeasurable)]
  change (Measure.pi fun _ : Fin n ↦ expMeasure r).map (consecutiveSpacings n) = _
  rw [map_consecutiveSpacings_pi_expMeasure n hr]
  exact congrArg Measure.pi
    (funext fun j ↦ (map_consecutiveSpacings_apply_pi_expMeasure n hr j).symm)

/-- Integrability of the `j`-th consecutive spacing under an i.i.d. `expMeasure r` sample. -/
theorem integrable_consecutiveSpacings_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (j : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ consecutiveSpacings n x j)
      (Measure.pi fun _ : Fin n ↦ expMeasure r) := by
  have hid : Integrable id (expMeasure (((n - j.val : ℕ) : ℝ) * r)) :=
    (TauCeti.Probability.integrable_pow_expMeasure (spacing_rate_pos hr j) 1).congr
      (ae_of_all _ pow_one)
  rw [← map_consecutiveSpacings_apply_pi_expMeasure n hr j] at hid
  exact (integrable_map_measure hid.aestronglyMeasurable
    (measurable_consecutiveSpacings_apply n j).aemeasurable).mp hid

/-- Expectation of the `j`-th consecutive spacing of an i.i.d. `expMeasure r` sample (`0 < r`). -/
theorem integral_consecutiveSpacings_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (j : Fin n) :
    ∫ x, consecutiveSpacings n x j ∂(Measure.pi fun _ : Fin n ↦ expMeasure r) =
      1 / (((n - j.val : ℕ) : ℝ) * r) := by
  have hmap := integral_map (measurable_consecutiveSpacings_apply n j).aemeasurable
    (aestronglyMeasurable_id (μ := (Measure.pi fun _ : Fin n ↦ expMeasure r).map _))
  dsimp only [id_eq] at hmap; rw [← hmap, map_consecutiveSpacings_apply_pi_expMeasure n hr j,
    TauCeti.Probability.integral_id_expMeasure (spacing_rate_pos hr j), one_div]

/-- Variance of the `j`-th consecutive spacing of an i.i.d. `expMeasure r` sample (`0 < r`). -/
theorem variance_consecutiveSpacings_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (j : Fin n) :
    Var[fun x ↦ consecutiveSpacings n x j; Measure.pi fun _ : Fin n ↦ expMeasure r] =
      1 / (((n - j.val : ℕ) : ℝ) * r) ^ 2 := by
  have hvar := variance_map (μ := Measure.pi fun _ : Fin n ↦ expMeasure r) (X := id)
    aemeasurable_id (measurable_consecutiveSpacings_apply n j).aemeasurable
  rw [Function.id_comp] at hvar; rw [← hvar, map_consecutiveSpacings_apply_pi_expMeasure n hr j,
    TauCeti.Probability.variance_id_expMeasure (spacing_rate_pos hr j), one_div]
end RenyiSpacings
end ProbabilityTheory
